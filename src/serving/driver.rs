use std::collections::{BTreeMap, BTreeSet};

use super::batch::{Instance, Job};
use super::config::BLOCK_TOKENS;
use super::fragment::Emitter;
use super::pages::prefixes;
use super::{
    Config, Fabric, Fragment, Marker, Outcome, Placement, PrefillRouting, Request, WorkKind, trace,
};

/// The decision log is in graft order. Outcomes are in (arrival, request ID)
/// order and include all requests that arrived before the exclusive stop.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Run {
    pub fragments: Vec<Fragment>,
    pub outcomes: Vec<Outcome>,
}

struct Transfer {
    index: usize,
    bytes: u64,
}

struct Driver<'a> {
    cfg: &'a Config,
    instances: Vec<Instance>,
    prefixes: Vec<Vec<usize>>,
    transferring: BTreeMap<u64, Transfer>,
    emitter: Emitter,
    log: Run,
}

impl Driver<'_> {
    fn arrive(&mut self, request: Request) -> usize {
        let split = self.cfg.prefill.ranks.len();
        let (p, d) = self.instances.split_at_mut(split);
        let index = self.log.outcomes.len();
        let prefill = match self.cfg.routing {
            PrefillRouting::RoundRobin => index % split,
            PrefillRouting::LeastTokens => {
                (0..split).min_by_key(|&i| p[i].outstanding_tokens).unwrap()
            }
        };
        let replica = match &self.cfg.placement {
            Placement::RoundRobin => index % d.len(),
            placement => (0..d.len())
                .min_by_key(|&i| match placement {
                    Placement::LeastTokens => (d[i].outstanding_tokens, 0),
                    Placement::LeastBlocks => (d[i].outstanding_blocks, 0),
                    Placement::FewestHops(hops) => {
                        (u128::from(hops[prefill][i]), d[i].outstanding_blocks)
                    }
                    Placement::LeastInboundBytes => (d[i].inbound_bytes, d[i].outstanding_blocks),
                    Placement::RoundRobin => unreachable!(),
                })
                .unwrap(),
        };
        p[prefill].outstanding_tokens += u128::from(request.prompt_tokens);
        p[prefill].waiting.push_back(Job { index, cached: 0 });
        d[replica].outstanding_tokens += u128::from(request.output_tokens - 1);
        d[replica].outstanding_blocks += footprint(request);
        self.log.outcomes.push(Outcome {
            request,
            prefill,
            decode: split + replica,
            token_times_ns: Vec::new(),
        });
        prefill
    }

    fn finish_step(
        &mut self,
        id: usize,
        time: u64,
        ready: &mut BTreeSet<usize>,
    ) -> Result<(), String> {
        let f = &self.log.fragments[id];
        // Decode instances follow all prefill instances. A prefill can release
        // a one-token request's reservation on its decoder here.
        let next = f.instance + 1;
        let (instances, later) = self.instances.split_at_mut(next);
        let instance = &mut instances[f.instance];
        if instance.busy != id + 1 || time.saturating_sub(f.start_ns) < f.compute_ns {
            return Err(format!("unexpected step completion for fragment {id}"));
        }
        instance.busy = 0;
        let mut work = f.batch.iter();
        instance.active.retain_mut(|job| {
            let Some(w) = work.next() else {
                return true;
            };
            let outcome = &mut self.log.outcomes[job.index];
            let r = outcome.request;
            debug_assert_eq!(w.request_id, r.id);
            let previous = job.cached;
            job.cached = w.context + w.tokens;
            match w.kind {
                WorkKind::Prefill => {
                    instance.outstanding_tokens -= u128::from(job.cached - previous);
                    if job.cached == r.prompt_tokens {
                        outcome.token_times_ns.push(time);
                        let d = &mut later[outcome.decode - next];
                        if r.output_tokens == 1 {
                            d.outstanding_blocks -= footprint(r);
                        } else if let Some(transfer) = self.transferring.get(&r.id) {
                            d.inbound_bytes += u128::from(transfer.bytes);
                            return false;
                        } else {
                            d.waiting.push_back(*job);
                            ready.insert(outcome.decode);
                        }
                        instance.pages.release(job.index, job.cached);
                        return false;
                    }
                }
                WorkKind::Decode => {
                    instance.outstanding_tokens -= 1;
                    outcome.token_times_ns.push(time);
                    if outcome.token_times_ns.len() as u64 == r.output_tokens {
                        instance.outstanding_blocks -= footprint(r);
                        instance.pages.release(job.index, job.cached);
                        return false;
                    }
                }
                WorkKind::Recompute => {}
            }
            true
        });
        Ok(())
    }

    fn deliver(&mut self, request: u64, time: u64) -> Result<usize, String> {
        let transfer = self
            .transferring
            .remove(&request)
            .ok_or("unknown KV marker")?;
        let index = transfer.index;
        let o = &self.log.outcomes[index];
        // The first token marks prefill completion, when the send starts.
        if o.token_times_ns.first().is_none_or(|&sent| sent >= time) {
            return Err(format!("unexpected KV completion for request {request}"));
        }
        let prompt = o.request.prompt_tokens;
        self.instances[o.prefill].pages.release(index, prompt);
        let d = &mut self.instances[o.decode];
        d.inbound_bytes -= u128::from(transfer.bytes);
        d.waiting.push_back(Job {
            index,
            cached: prompt,
        });
        Ok(o.prefill)
    }

    fn schedule(
        &mut self,
        instance: usize,
        time: u64,
        fabric: &mut dyn Fabric,
    ) -> Result<(), String> {
        let (instances, later) = self.instances.split_at_mut(instance + 1);
        let state = &mut instances[instance];
        if state.busy != 0 {
            return Ok(());
        }
        let prefill = instance < self.cfg.prefill.ranks.len();
        let batch = state.batch(
            self.cfg.instance(instance).0,
            prefill,
            &self.log.outcomes,
            &self.prefixes,
        );
        if batch.is_empty() {
            return Ok(());
        }
        let start = time
            .checked_add(self.cfg.decision_ns)
            .ok_or("decision time overflow")?;
        let id = self.log.fragments.len();
        let mut f = self.emitter.step(self.cfg, id, instance, start, batch)?;
        if prefill {
            for (i, job) in state.active.iter().take(f.batch.len()).enumerate() {
                let o = &self.log.outcomes[job.index];
                let prompt = o.request.prompt_tokens;
                let w = &f.batch[i];
                if o.request.output_tokens > 1 && w.context + w.tokens == prompt {
                    let local = self
                        .prefixes
                        .get(job.index)
                        .map_or(0, |names| later[o.decode - instance - 1].pages.stage(names));
                    let bytes = (prompt - local) * self.cfg.kv_bytes_per_token;
                    if bytes != 0 {
                        self.emitter
                            .transfer(self.cfg, &mut f, o.request.id, o.decode, bytes)?;
                        self.transferring.insert(
                            o.request.id,
                            Transfer {
                                index: job.index,
                                bytes,
                            },
                        );
                    }
                }
            }
        }
        fabric.graft(&f)?;
        self.log.fragments.push(f);
        state.busy = id + 1;
        Ok(())
    }
}

fn footprint(r: Request) -> u128 {
    u128::from((r.prompt_tokens + r.output_tokens).div_ceil(BLOCK_TOKENS))
}

/// Run a trace on a fresh fabric. All observations at a timestamp are applied
/// before scheduling the next batches. Arrivals have no instance yet and sort
/// after all instance observations, in request ID order.
pub fn run(cfg: &Config, trace: &[Request], fabric: &mut dyn Fabric) -> Result<Run, String> {
    run_with_prefixes(cfg, trace, &BTreeMap::new(), fabric)
}

/// Like [`run`], with a sequence of 512-token IDs keyed by request ID. Only
/// equal leading IDs share text. The final ID may cover a shorter piece.
/// Missing IDs leave the rest of the prompt private. Unknown requests and
/// IDs past the end of a prompt are rejected before advancing the fabric.
pub fn run_with_prefixes(
    cfg: &Config,
    trace: &[Request],
    hash_ids: &BTreeMap<u64, Vec<u64>>,
    fabric: &mut dyn Fabric,
) -> Result<Run, String> {
    trace::validate_trace(trace)?;
    cfg.validate(trace)?;
    let mut arrivals = trace.to_vec();
    arrivals.sort_unstable_by_key(|r| (r.arrival_ns, r.id));
    let prefixes = prefixes(&arrivals, hash_ids)?;
    let arrivals_in_window = arrivals.partition_point(|r| r.arrival_ns < cfg.stop_ns);
    let mut arrivals = arrivals.into_iter().peekable();
    let count = cfg.prefill.ranks.len() + cfg.decode.ranks.len();
    let mut driver = Driver {
        cfg,
        instances: (0..count).map(|_| Instance::default()).collect(),
        prefixes,
        transferring: BTreeMap::new(),
        emitter: Emitter::default(),
        log: Run {
            outcomes: Vec::with_capacity(arrivals_in_window),
            fragments: Vec::new(),
        },
    };
    let mut from = 0;
    while from < cfg.stop_ns {
        let stop = from.saturating_add(cfg.decision_ns).min(cfg.stop_ns);
        let mut events = Vec::new();
        for obs in fabric.advance(stop)? {
            if !(from..stop).contains(&obs.time_ns) {
                return Err("fabric returned a marker outside the observation interval".into());
            }
            let (instance, request) = match obs.marker {
                Marker::Step(id) => {
                    let f = driver.log.fragments.get(id).ok_or("unknown step marker")?;
                    (f.instance, f.batch[0].request_id)
                }
                Marker::Kv(id) => {
                    let transfer = driver.transferring.get(&id).ok_or("unknown KV marker")?;
                    (driver.log.outcomes[transfer.index].decode, id)
                }
            };
            events.push((obs.time_ns, instance, request, obs.marker));
        }
        events.sort_unstable_by_key(|&(time, instance, request, _)| (time, instance, request));
        let mut events = events.into_iter().peekable();
        let mut ready = BTreeSet::new();
        loop {
            let event = events.peek().map_or(stop, |e| e.0);
            let arrival = arrivals.peek().map_or(stop, |r| r.arrival_ns);
            let time = event.min(arrival);
            if time >= stop {
                break;
            }
            while let Some((_, instance, _, marker)) = events.next_if(|e| e.0 == time) {
                match marker {
                    Marker::Step(id) => driver.finish_step(id, time, &mut ready)?,
                    Marker::Kv(id) => {
                        ready.insert(driver.deliver(id, time)?);
                    }
                }
                ready.insert(instance);
            }
            while let Some(r) = arrivals.next_if(|r| r.arrival_ns == time) {
                ready.insert(driver.arrive(r));
            }
            while let Some(instance) = ready.pop_first() {
                driver.schedule(instance, time, fabric)?;
            }
        }
        from = stop;
    }
    Ok(driver.log)
}
