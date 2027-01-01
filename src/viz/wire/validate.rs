use super::*;

pub const OFFSET: u64 = 0xcbf29ce484222325;

pub fn feed(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h = (h ^ u64::from(b)).wrapping_mul(0x100000001b3);
    }
    h
}

impl Round {
    /// Canonical display projection. No padding, partition or envelope data.
    pub fn digest_from(&self, mut h: u64) -> u64 {
        h = feed(h, &self.round.to_le_bytes());
        h = feed(h, &self.f.to_le_bytes());
        h = feed(h, &self.h.to_le_bytes());
        h = feed(h, &self.events.to_le_bytes());
        h = feed(h, &self.messages.to_le_bytes());
        for row in &self.rows {
            h = feed(h, &row.busy.to_le_bytes());
            h = feed(h, &row.wait.to_le_bytes());
            h = feed(h, &row.marks.to_le_bytes());
            h = feed(h, &row.xoff.to_le_bytes());
            h = feed(h, &row.xon.to_le_bytes());
            h = feed(h, &[row.paused]);
        }
        h
    }
}

impl Link {
    pub fn byte_limit(&self) -> u64 {
        if self.limit_unit == 2 {
            self.limit
        } else {
            u64::MAX
        }
    }
}

fn ordered<T, K: Ord>(items: &[T], key: impl Fn(&T) -> K) -> Result<()> {
    check(
        items.windows(2).all(|p| key(&p[0]) < key(&p[1])),
        "unsorted or duplicate key",
    )
}

impl Dict {
    fn path(&self, hops: &[u32], src: u32, dst: u32) -> Result<()> {
        let mut hw = self.lps[src as usize].hw;
        for (i, &hop) in hops.iter().enumerate() {
            let link = self
                .links
                .get(hop as usize)
                .ok_or(Error::Invalid("unknown hop"))?;
            check(
                (i > 0 || link.sender == src) && self.lps[link.sender as usize].hw == hw,
                "broken path",
            )?;
            hw = link.to;
        }
        check(
            hops.is_empty() || hw == self.lps[dst as usize].hw,
            "wrong path destination",
        )
    }

    fn validate(&self) -> Result<usize> {
        let counts = self.counts();
        if counts.iter().sum::<usize>() > MAX_TABLES {
            return Err(Error::Resource("dictionary tables"));
        }
        check(
            self.image_bytes > 0 && self.end <= u128::from(self.stop) + 1,
            "invalid image or cut",
        )?;
        check(
            (self.time_unit, self.size_unit, self.rate_unit) == (1, 1, 1),
            "invalid units",
        )?;
        check(
            self.backend <= 5 && self.mode == u8::from(!self.groups.is_empty()),
            "invalid backend or mode",
        )?;
        ordered(&self.hardware, |h| (h.kind, h.id))?;
        for h in &self.hardware {
            check(h.kind <= 1 && h.tier <= 2 * h.kind, "invalid hardware")?;
            check(
                h.has_server <= 1 - h.kind && (h.has_server == 1 || h.server == 0),
                "invalid server",
            )?;
        }
        ordered(&self.lps, |lp| lp.id)?;
        check(self.k as usize <= self.lps.len(), "too many partitions")?;
        let mut owners = reserved(self.k as usize)?;
        owners.resize(self.k as usize, false);
        for lp in &self.lps {
            check(
                (lp.hw as usize) < self.hardware.len() && lp.partition < self.k.max(1),
                "invalid LP",
            )?;
            if self.k > 0 {
                owners[lp.partition as usize] = true;
            }
        }
        check(owners.into_iter().all(|v| v), "empty partition")?;
        ordered(&self.links, |l| l.id)?;
        for l in &self.links {
            let lp = self
                .lps
                .get(l.sender as usize)
                .ok_or(Error::Invalid("invalid sender"))?;
            check(
                (l.to as usize) < self.hardware.len() && l.rate > 0,
                "invalid link",
            )?;
            check(
                l.limit_unit <= 2 * self.hardware[lp.hw as usize].kind
                    && (l.limit_unit == 0) == (l.limit == 0),
                "invalid queue limit",
            )?;
        }
        if self.mode == 1 {
            let mut used = reserved(self.links.len())?;
            used.resize(self.links.len(), false);
            for g in &self.groups {
                check(!g.is_empty(), "empty group")?;
                ordered(g, |i| *i)?;
                for &i in g {
                    let seen = used
                        .get_mut(i as usize)
                        .ok_or(Error::Invalid("unknown group member"))?;
                    check(!*seen, "duplicate group member")?;
                    *seen = true;
                }
            }
            ordered(&self.groups, |g| g[0])?;
            check(used.into_iter().all(|v| v), "incomplete group cover")?;
        }
        ordered(&self.routes, |r| r.flow)?;
        let mut hops = 0;
        for r in &self.routes {
            hops += r.forward.len() + r.reverse.len();
            if hops > MAX_HOPS {
                return Err(Error::Resource("route hops"));
            }
            check(
                (r.source.max(r.target) as usize) < self.lps.len(),
                "invalid route endpoint",
            )?;
            check(
                r.priority < 8 && r.feedback_priority < 8,
                "invalid priority",
            )?;
            self.path(&r.forward, r.source, r.target)?;
            self.path(&r.reverse, r.target, r.source)?;
        }
        let members = if self.mode == 1 { self.links.len() } else { 0 };
        let suffix = self
            .placement
            .as_ref()
            .map_or(Ok(0), |p| p.checked_size(&self.hardware))?;
        let bytes = 116 + table_bytes(counts, members) + 4 * hops as u64 + suffix;
        if bytes > MAX_RECORD as u64 {
            return Err(Error::Resource("16 MiB record"));
        }
        ordered(&self.stages, |s| s.flow)?;
        for s in &self.stages {
            let idx = self
                .routes
                .binary_search_by_key(&s.flow, |r| r.flow)
                .map_err(|_| Error::Invalid("unknown stage route"))?;
            let r = &self.routes[idx];
            match s.role {
                0 => check(
                    (s.algorithm <= 10 && matches!(s.phase, 6 | 7) && s.channel == 0)
                        || s.step != 0
                            && matches!(
                                (s.algorithm, s.phase),
                                (0..=4, 0..=3)
                                    | (5, 4 | 5)
                                    | (6 | 9, 0 | 1)
                                    | (7, 0)
                                    | (8, 1)
                                    | (10, 5)
                                    | (11, 4 | 5)
                            ),
                    "invalid collective",
                )?,
                1 => check(
                    r.forward.is_empty()
                        && r.reverse.is_empty()
                        && (s.algorithm, s.phase, s.channel, s.step) == (0, 0, 0, 0),
                    "invalid compute",
                )?,
                _ => return Err(Error::Invalid("unknown role")),
            }
        }
        Ok(bytes as usize)
    }

    // Compute D0 and row limits together, once per validated dictionary.
    fn projection(&self, windows: bool) -> Result<(u64, Vec<u64>)> {
        let n = if self.mode == 0 {
            self.links.len()
        } else {
            self.groups.len()
        };
        let mut hash = feed(OFFSET, if windows { b"DVIZ2" } else { b"DVIZ1" });
        hash = feed(hash, &self.lookahead.to_le_bytes());
        hash = feed(hash, &self.end.to_le_bytes());
        hash = feed(hash, &[self.mode]);
        hash = feed(hash, &(n as u32).to_le_bytes());
        let mut limits = reserved(n)?;
        for i in 0..n {
            let singleton = [i as u32];
            let members = self
                .groups
                .get(i)
                .map_or(singleton.as_slice(), Vec::as_slice);
            hash = feed(hash, &(members.len() as u32).to_le_bytes());
            let mut max = 0;
            for &index in members {
                let link = &self.links[index as usize];
                hash = feed(hash, &link.id.to_le_bytes());
                max = max.max(link.byte_limit());
            }
            limits.push(max);
        }
        Ok((hash, limits))
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Identity {
    image_bytes: u64,
    image_fnv: u64,
    stop: u64,
    end: u128,
    lookahead: u64,
}

#[derive(Default)]
pub(super) struct Stream {
    header: Option<Header>,
    identity: Identity,
    backend: u8,
    pub(super) windows: bool,
    completed: Vec<u128>,
    pub(super) prefix: Snapshot,
    limits: Vec<u64>,
    pub(super) k: usize,
    gap: Option<u64>,
    invalidated: bool,
    pub(super) ended: bool,
}

impl Stream {
    pub(super) fn version(&mut self, version: u16) -> Result<()> {
        check(matches!(version, 1 | 2), "bad version")?;
        let windows = version == 2;
        check(
            self.header.is_none() || self.windows == windows,
            "mixed versions",
        )?;
        self.windows = windows;
        Ok(())
    }

    pub(super) fn rows(&self) -> usize {
        self.limits.len()
    }

    pub(super) fn finish(&self) -> Result<()> {
        check(self.gap.is_none(), "missing SNAPSHOT")?;
        check(self.ended, "missing END")
    }

    /// Return the validated frame size so an encoder can reserve before writing.
    pub(super) fn accept(&mut self, r: &Record) -> Result<usize> {
        check(!self.ended, "bytes after END")?;
        let h = r.header;
        let end = matches!(r.body, Body::End(_));
        let seq = self.header.map_or(0, |p| p.seq + 1);
        check(h.seq == seq && (seq < u64::MAX || end), "invalid sequence")?;
        check(h.flags <= 1, "invalid flags")?;
        if let Some(prev) = self.header {
            check(h.run_id == prev.run_id, "changed run ID")?;
            if self.invalidated {
                check(h.attempt > prev.attempt, "non-increasing attempt ID")?;
            } else {
                check(h.attempt == prev.attempt, "wrong attempt")?;
                check(
                    h.flags == if end { 0 } else { prev.flags },
                    "inconsistent flags",
                )?;
            }
        }
        let need_dict = self.header.is_none() || self.invalidated;
        check(
            need_dict == matches!(r.body, Body::Dict(_)),
            "expected initial or replacement DICT",
        )?;
        check(
            self.gap.is_none() || matches!(r.body, Body::Snapshot(_)),
            "missing SNAPSHOT",
        )?;

        let p = &self.prefix;
        let bytes = match &r.body {
            Body::Dict(d) => {
                check(
                    !self.windows || (matches!(d.backend, 2 | 3) && d.k == 0),
                    "WINDOW requires multicore or Metal",
                )?;
                let bytes = d.validate()?;
                let id = Identity {
                    image_bytes: d.image_bytes,
                    image_fnv: d.image_fnv,
                    stop: d.stop,
                    end: d.end,
                    lookahead: d.lookahead,
                };
                check(
                    !self.invalidated || self.identity == id,
                    "changed retry image or clock",
                )?;
                self.identity = id;
                self.backend = d.backend;
                self.invalidated = false;
                self.k = d.k as usize;
                let (digest, limits) = d.projection(self.windows)?;
                let mut rows = Vec::new();
                if self.windows {
                    self.completed = reserved(limits.len())?;
                    self.completed.resize(limits.len(), 0);
                } else {
                    rows = reserved(limits.len())?;
                    rows.resize(limits.len(), State::default());
                }
                self.prefix = Snapshot {
                    digest,
                    rows,
                    ..Default::default()
                };
                self.limits = limits;
                bytes
            }
            Body::Round(round) => {
                check(!self.windows, "ROUND in v2")?;
                self.round(round)?;
                88 + 32 * (round.rows.len() + self.k)
            }
            Body::Window(window) => {
                check(self.windows, "WINDOW in v1")?;
                self.window(window)?;
                Window::frame_size(window.rows.len())
            }
            Body::Gap(g) => {
                check(!self.windows, "GAP in v2")?;
                check(g.first == p.resume && g.next > g.first, "invalid gap")?;
                check(
                    matches!(g.reason, 1 | 2) || (g.reason == 3 && g.first == 0),
                    "invalid gap reason",
                )?;
                self.gap = Some(g.next);
                52
            }
            Body::Snapshot(s) => {
                check(!self.windows, "SNAPSHOT in v2")?;
                if s.rows.len() > (MAX_RECORD - 96) / 80 {
                    return Err(Error::Resource("16 MiB record"));
                }
                check(
                    s.resume > 0 && s.rows.len() == p.rows.len(),
                    "invalid snapshot",
                )?;
                if let Some(next) = self.gap {
                    check(s.resume == next, "wrong resume")?;
                    self.anchor(s)?;
                    let mut rows = std::mem::take(&mut self.prefix.rows);
                    rows.copy_from_slice(&s.rows);
                    self.prefix = Snapshot { rows, ..*s };
                    self.gap = None;
                } else {
                    check(s == p, "periodic snapshot mismatch")?;
                }
                96 + 80 * s.rows.len()
            }
            Body::Invalidate(i) => {
                check(
                    h.flags == 1 && (1..=3).contains(&i.reason),
                    "invalid INVALIDATE",
                )?;
                self.invalidated = true;
                self.prefix = Snapshot::default();
                self.completed = Vec::new();
                self.limits = Vec::new();
                self.k = 0;
                36
            }
            Body::End(e) => {
                check(
                    e.rounds == p.resume
                        && e.events_total == p.events_total
                        && e.messages_total == p.messages_total
                        && e.digest == p.digest
                        && e.result_bytes > 0,
                    "inconsistent END",
                )?;
                self.ended = true;
                96
            }
        };
        self.header = Some(h);
        Ok(bytes)
    }

    // Only terminal INVALIDATE can follow a rollback. Its validation is
    // independent of the prefix and clears the whole attempt.
    pub(super) fn discard(&mut self, sent: u64) -> Result<Header> {
        let h = self.header.as_mut().ok_or(Error::Invalid("missing DICT"))?;
        check(sent > 0 && sent - 1 <= h.seq, "invalid discard sequence")?;
        h.seq = sent - 1;
        Ok(Header { seq: sent, ..*h })
    }

    fn window(&mut self, w: &Window) -> Result<()> {
        let p = &mut self.prefix;
        check(
            w.first == p.resume
                && w.first < w.next
                && (self.backend != 2 || w.first != 0 || w.next == 1),
            "invalid WINDOW range",
        )?;
        let span = w.next - w.first;
        check(
            w.skipped < span && w.events >= u128::from(span),
            "invalid WINDOW counts",
        )?;
        let f = u128::from(w.f);
        check(
            p.prev_h <= f && f < w.h && w.h <= self.identity.end,
            "invalid WINDOW cut",
        )?;
        // Frontier gaps can lengthen a range. Only the last round can
        // be clipped at the endpoint. With no channels there is one cut.
        let step = u128::from(self.identity.lookahead);
        let end = self.identity.end;
        let last = f + u128::from(span - 1) * step;
        let earliest = end.min(last + step);
        check(
            if step == 0 {
                span == 1 && w.h == end && w.messages == 0
            } else {
                last < end && w.h >= earliest && (span > 1 || w.h == earliest)
            },
            "impossible WINDOW horizon",
        )?;
        check(w.rows.len() == self.limits.len(), "wrong WINDOW row count")?;
        check(w.digest == w.digest_from(p.digest), "digest mismatch")?;
        let add = |a: u128, b| {
            a.checked_add(b)
                .ok_or(Error::Invalid("WINDOW total overflow"))
        };
        for ((row, &limit), &total) in w.rows.iter().zip(&self.limits).zip(&self.completed) {
            check(row.in_service <= 1, "invalid in-service bit")?;
            check(
                limit == u64::MAX || row.wait <= u128::from(limit),
                "wait exceeds byte limit",
            )?;
            add(total, row.completed_bytes)?;
        }
        // Publish the prefix only after checking every counter.
        (p.events_total, p.messages_total) = (
            add(p.events_total, w.events)?,
            add(p.messages_total, w.messages)?,
        );
        for (total, row) in self.completed.iter_mut().zip(&w.rows) {
            *total += row.completed_bytes;
        }
        p.resume = w.next;
        p.digest = w.digest;
        p.prev_h = w.h;
        Ok(())
    }

    fn round(&mut self, r: &Round) -> Result<()> {
        let p = &mut self.prefix;
        let f = u128::from(r.f);
        let Identity { lookahead, end, .. } = self.identity;
        check(
            r.round == p.resume && r.round < u64::MAX && r.events > 0,
            "invalid round or event count",
        )?;
        let expected = if lookahead == 0 {
            end
        } else {
            end.min(f + u128::from(lookahead))
        };
        check(
            f >= p.prev_h && f < r.h && r.h == expected,
            "invalid horizon",
        )?;
        check(
            lookahead != 0 || r.messages == 0,
            "message without a channel",
        )?;
        check(
            r.rows.len() == p.rows.len() && r.partitions.len() == self.k,
            "invalid round counts",
        )?;
        if self.k > 0 {
            let (mut first, mut events, mut sending) = (None::<u64>, 0u128, 0u64);
            for rank in &r.partitions {
                let active = rank.valid & 1 != 0 && u128::from(rank.local) < r.h;
                check(
                    rank.valid <= 3 && active == (rank.events != 0),
                    "invalid partition activity",
                )?;
                if rank.valid & 1 != 0 {
                    first = Some(first.map_or(rank.local, |old| old.min(rank.local)));
                } else {
                    check(rank.local == 0, "absent local")?;
                }
                if rank.valid & 2 != 0 {
                    check(
                        self.k > 1 && active && u128::from(rank.sent) >= r.h,
                        "invalid sent minimum",
                    )?;
                    sending += 1;
                } else {
                    check(rank.sent == 0, "absent sent")?;
                }
                events += u128::from(rank.events);
            }
            check(
                first == Some(r.f) && events == u128::from(r.events),
                "partition totals or frontier",
            )?;
            check(sending <= r.messages, "too many sending ranks")?;
        }
        let mut commands = 0u128;
        for (row, &limit) in r.rows.iter().zip(&self.limits) {
            check(row.wait <= limit, "wait exceeds byte limit")?;
            check(u128::from(row.busy) <= r.h - f, "busy exceeds interval")?;
            commands += u128::from(row.xoff) + u128::from(row.xon);
        }
        check(
            commands <= u128::from(r.messages),
            "round commands exceed messages",
        )?;
        check(r.digest == r.digest_from(p.digest), "digest mismatch")?;

        // A u64 number of increments, each at most u64::MAX, fits u128.
        // An installed anchor is subject to these same per-round bounds.
        p.resume += 1;
        p.digest = r.digest;
        p.prev_h = r.h;
        p.events_total += u128::from(r.events);
        p.messages_total += u128::from(r.messages);
        for (total, row) in p.rows.iter_mut().zip(&r.rows) {
            total.busy_total += u128::from(row.busy);
            total.marks_total += u128::from(row.marks);
            total.xoff_total += u128::from(row.xoff);
            total.xon_total += u128::from(row.xon);
            total.wait = row.wait;
            total.paused = row.paused;
        }
        Ok(())
    }

    fn anchor(&self, s: &Snapshot) -> Result<()> {
        fn delta(new: u128, old: u128, cap: u128) -> Result<u128> {
            new.checked_sub(old)
                .filter(|v| *v <= cap)
                .ok_or(Error::Invalid("snapshot delta out of range"))
        }
        let p = &self.prefix;
        let q = u128::from(s.resume - p.resume);
        let span = delta(s.prev_h, p.prev_h, self.identity.end - p.prev_h)?;
        let l = u128::from(self.identity.lookahead);
        let busy_cap = if l == 0 {
            check(
                q == 1 && p.resume == 0 && s.prev_h == self.identity.end && s.messages_total == 0,
                "invalid channel-free snapshot",
            )?;
            span
        } else {
            let last = if s.prev_h == self.identity.end { 1 } else { l };
            check(span >= (q - 1) * l + last, "snapshot horizon too early")?;
            span.min(q * l)
        };
        let cap = q * u128::from(u64::MAX);
        check(
            span >= q && delta(s.events_total, p.events_total, cap)? >= q,
            "empty missing rounds",
        )?;
        let messages = delta(s.messages_total, p.messages_total, cap)?;
        let mut commands = 0u128;
        let max = q * u128::from(u32::MAX);
        for ((row, old), &limit) in s.rows.iter().zip(&p.rows).zip(&self.limits) {
            check(row.wait <= limit, "wait exceeds byte limit")?;
            delta(row.busy_total, old.busy_total, busy_cap)?;
            delta(row.marks_total, old.marks_total, max)?;
            commands += delta(row.xoff_total, old.xoff_total, max)?
                + delta(row.xon_total, old.xon_total, max)?;
        }
        check(commands <= messages, "snapshot commands exceed messages")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_windows_enforce_gauges_and_wide_totals() {
        // Re-sign each mutation so failures exercise validation after hashing.
        let mut stream = Stream {
            windows: true,
            identity: Identity {
                end: 10,
                lookahead: 1,
                ..Default::default()
            },
            limits: vec![u64::MAX, 32],
            completed: vec![0, 0],
            ..Default::default()
        };
        let mut w = Window {
            next: 1,
            h: 1,
            events: 1,
            messages: 1,
            rows: vec![WindowSample::default(); 2],
            ..Default::default()
        };
        let mut accept = |w: &mut Window| {
            w.digest = w.digest_from(stream.prefix.digest);
            stream.window(w)
        };
        w.h = 2;
        assert!(accept(&mut w).is_err());
        w.h = 1;
        w.rows[0].wait = 1 << 100;
        w.rows[0].in_service = 2;
        assert!(accept(&mut w).is_err());
        w.rows[0].in_service = 1;
        w.rows[1].wait = 33;
        assert!(accept(&mut w).is_err());
        w.rows[1].wait = 32;
        w.rows[0].completed_bytes = u128::MAX;
        accept(&mut w).unwrap();

        w.first = 1;
        w.next = 4;
        w.f = 1;
        w.h = 4;
        w.skipped = 2;
        w.events = 3;
        w.rows[0].completed_bytes = 1;
        assert!(accept(&mut w).is_err());
        w.rows[0].completed_bytes = 0;
        w.events = u128::MAX;
        assert!(accept(&mut w).is_err());
        w.events = 3;
        w.messages = u128::MAX;
        assert!(accept(&mut w).is_err());
        w.messages = 1;
        w.h = 3;
        assert!(accept(&mut w).is_err());
        w.h = 4;
        accept(&mut w).unwrap();
        assert_eq!(stream.prefix.events_total, 4);
    }
}
