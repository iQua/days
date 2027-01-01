use std::collections::{BTreeMap, BTreeSet};

use super::batch::{Instance, Job};
use super::config::BLOCK_TOKENS;
use super::fragment::Emitter;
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

struct Driver<'a> {
    cfg: &'a Config,
    instances: Vec<Instance>,
    by_id: BTreeMap<u64, usize>,
    /// Request ID to observed prefill completion.
    transferring: BTreeMap<u64, u64>,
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
        self.by_id.insert(request.id, index);
        self.log.outcomes.push(Outcome {
            request,
            prefill,
            decode: split + replica,
            token_times_ns: Vec::new(),
        });
        prefill
    }

    fn finish_step(&mut self, id: usize, time: u64) -> Result<(), String> {
        let f = &self.log.fragments[id];
        // Decode instances follow all prefill instances. A prefill can release
        // a one-token request's reservation on its decoder here.
        let next = f.instance + 1;
        let (instances, later) = self.instances.split_at_mut(next);
        let instance = &mut instances[f.instance];
        if instance.busy != Some(id) || time.saturating_sub(f.start_ns) < f.compute_ns {
            return Err(format!("unexpected step completion for fragment {id}"));
        }
        instance.busy = None;
        let mut work = f.batch.iter();
        instance.active.retain_mut(|job| {
            let Some(w) = work.next() else {
                return true;
            };
            let outcome = &mut self.log.outcomes[job.index];
            let r = outcome.request;
            debug_assert_eq!(w.request_id, r.id);
            job.cached += w.tokens;
            match w.kind {
                WorkKind::Prefill => {
                    instance.outstanding_tokens -= u128::from(w.tokens);
                    if job.cached == r.prompt_tokens {
                        outcome.token_times_ns.push(time);
                        if r.output_tokens == 1 {
                            later[outcome.decode - next].outstanding_blocks -= footprint(r);
                        } else {
                            instance.pinned += job.cached.div_ceil(BLOCK_TOKENS);
                        }
                        return false;
                    }
                }
                WorkKind::Decode => {
                    instance.outstanding_tokens -= 1;
                    outcome.token_times_ns.push(time);
                    if outcome.token_times_ns.len() as u64 == r.output_tokens {
                        instance.outstanding_blocks -= footprint(r);
                        return false;
                    }
                }
                WorkKind::Recompute => {}
            }
            true
        });
        for &(request, _) in &f.kv_markers {
            let o = &self.log.outcomes[self.by_id[&request]];
            self.transferring.insert(request, time);
            self.instances[o.decode].inbound_bytes +=
                u128::from(o.request.prompt_tokens * self.cfg.kv_bytes_per_token);
        }
        Ok(())
    }

    fn deliver(&mut self, request: u64, time: u64) -> Result<usize, String> {
        if self
            .transferring
            .remove(&request)
            .is_none_or(|sent| sent >= time)
        {
            return Err(format!("unexpected KV completion for request {request}"));
        }
        let index = self.by_id[&request];
        let o = &self.log.outcomes[index];
        let prompt = o.request.prompt_tokens;
        self.instances[o.prefill].pinned -= prompt.div_ceil(BLOCK_TOKENS);
        let d = &mut self.instances[o.decode];
        d.inbound_bytes -= u128::from(prompt * self.cfg.kv_bytes_per_token);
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
        let state = &mut self.instances[instance];
        if state.busy.is_some() {
            return Ok(());
        }
        let prefill = instance < self.cfg.prefill.ranks.len();
        let batch = state.batch(self.cfg.instance(instance).0, prefill, &self.log.outcomes);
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
                if o.request.output_tokens > 1 && job.cached + w.tokens == prompt {
                    self.emitter.transfer(
                        self.cfg,
                        &mut f,
                        o.request.id,
                        o.decode,
                        prompt * self.cfg.kv_bytes_per_token,
                    )?;
                }
            }
        }
        fabric.graft(&f)?;
        self.log.fragments.push(f);
        state.busy = Some(id);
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
    trace::validate_trace(trace)?;
    cfg.validate(trace)?;
    let mut arrivals = trace.to_vec();
    arrivals.sort_unstable_by_key(|r| (r.arrival_ns, r.id));
    let mut arrivals = arrivals.into_iter().peekable();
    let count = cfg.prefill.ranks.len() + cfg.decode.ranks.len();
    let mut driver = Driver {
        cfg,
        instances: (0..count).map(|_| Instance::default()).collect(),
        by_id: BTreeMap::new(),
        transferring: BTreeMap::new(),
        emitter: Emitter::default(),
        log: Run::default(),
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
                    let &index = driver.by_id.get(&id).ok_or("unknown KV marker")?;
                    (driver.log.outcomes[index].decode, id)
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
                    Marker::Step(id) => driver.finish_step(id, time)?,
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
