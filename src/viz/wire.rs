//! DVIZ v1 rounds and v2 windows. File and WebSocket decoders share one per-stream
//! validator with the encoder. A record is published only after validation.
mod placement;
mod validate;

pub use days_executor::viz::WindowSample;
pub use placement::{Placement, PlacementNode};

use validate::Stream;
pub use validate::{OFFSET, feed};

const HEADER: usize = 32;
const MAX_RECORD: usize = 16 << 20;
const MAX_TABLES: usize = 262_144;
const MAX_HOPS: usize = 1 << 20;

#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error("invalid DVIZ stream: {0}")]
    Invalid(&'static str),
    #[error("DVIZ reader limit exceeded: {0}")]
    Resource(&'static str),
}

type Result<T> = std::result::Result<T, Error>;

pub(super) fn reserved<T>(count: usize) -> Result<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(count)
        .map_err(|_| Error::Resource("buffer allocation"))?;
    Ok(v)
}

fn check(ok: bool, reason: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(Error::Invalid(reason))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Record {
    pub header: Header,
    pub body: Body,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Body {
    Dict(Dict),
    Round(Round),
    Window(Window),
    Gap(Gap),
    Snapshot(Snapshot),
    End(End),
    Invalidate(Invalidate),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(test, derive(serde::Deserialize))]
pub struct Header {
    pub flags: u8,
    pub attempt: u32,
    pub run_id: u64,
    pub seq: u64,
}

// Declare each fixed layout once, in wire order. A trailing "+ N" denotes
// reserved zero bytes immediately after that field, never native alignment.
macro_rules! fixed {
    ($name:ident { $($field:ident : $ty:ident $(+ $pad:literal)?),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
        #[cfg_attr(test, derive(serde::Deserialize))]
        pub struct $name { $(pub $field: $ty),* }

        impl $name {
            fn read(input: &mut Input<'_>) -> Result<Self> {
                $(
                    let $field = $ty::from_le_bytes(input.take()?);
                    $(input.zero::<$pad>()?;)?
                )*
                Ok(Self { $($field),* })
            }

            fn write(&self, out: &mut Vec<u8>) {
                $(
                    out.extend(self.$field.to_le_bytes());
                    $(out.extend([0; $pad]);)?
                )*
            }
        }
    };
}

fixed!(Hardware {
    id: u64,
    kind: u8,
    tier: u8,
    has_server: u8 + 5,
    server: u64
});
fixed!(Lp {
    id: u64,
    hw: u32,
    partition: u32
});
fixed!(Link {
    id: u64,
    sender: u32,
    to: u32,
    rate: u64,
    propagation: u64,
    limit: u64,
    limit_unit: u8 + 7,
});
fixed!(Stage {
    flow: u64,
    op: u64,
    role: u8,
    algorithm: u8,
    phase: u8 + 1,
    rank: u32,
    channel: u32,
    step: u32,
    stream: u32,
});
fixed!(Sample {
    busy: u64,
    wait: u64,
    marks: u32,
    xoff: u32,
    xon: u32,
    paused: u8 + 3
});
fixed!(Partition {
    local: u64,
    sent: u64,
    events: u64,
    valid: u8 + 7
});
fixed!(State {
    busy_total: u128,
    wait: u64,
    paused: u8 + 7,
    marks_total: u128,
    xoff_total: u128,
    xon_total: u128,
});
fixed!(Gap {
    first: u64,
    next: u64,
    reason: u32
});
fixed!(End {
    rounds: u64,
    events_total: u128,
    messages_total: u128,
    digest: u64,
    result_bytes: u64,
    result_fnv: u64,
});
fixed!(Invalidate { reason: u32 });

#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[cfg_attr(test, derive(serde::Deserialize))]
pub struct Route {
    pub flow: u64,
    pub source: u32,
    pub target: u32,
    pub priority: u8,
    pub feedback_priority: u8,
    pub forward: Vec<u32>,
    pub reverse: Vec<u32>,
}

#[derive(Clone, Debug, Default, PartialEq)]
#[cfg_attr(test, derive(serde::Deserialize))]
pub struct Dict {
    pub image_bytes: u64,
    pub image_fnv: u64,
    pub stop: u64,
    pub end: u128,
    pub lookahead: u64,
    pub time_unit: u8,
    pub size_unit: u8,
    pub rate_unit: u8,
    pub mode: u8,
    pub backend: u8,
    pub k: u32,
    pub hardware: Vec<Hardware>,
    pub lps: Vec<Lp>,
    pub links: Vec<Link>,
    pub groups: Vec<Vec<u32>>,
    pub routes: Vec<Route>,
    pub stages: Vec<Stage>,
    pub placement: Option<Placement>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[cfg_attr(test, derive(serde::Deserialize))]
pub struct Round {
    pub round: u64,
    pub f: u64,
    pub h: u128,
    pub events: u64,
    pub messages: u64,
    pub digest: u64,
    pub rows: Vec<Sample>,
    pub partitions: Vec<Partition>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Window {
    pub first: u64,
    pub next: u64,
    pub f: u64,
    pub h: u128,
    pub events: u128,
    pub messages: u128,
    pub skipped: u64,
    pub digest: u64,
    pub rows: Vec<WindowSample>,
}

impl Window {
    pub(super) fn frame_size(rows: usize) -> usize {
        120 + 48 * rows
    }

    pub fn digest_from(&self, seed: u64) -> u64 {
        days_executor::viz::window_digest(
            seed,
            self.first,
            self.next,
            self.f,
            self.h,
            self.events,
            self.messages,
            self.skipped,
            &self.rows,
        )
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[cfg_attr(test, derive(serde::Deserialize))]
pub struct Snapshot {
    pub resume: u64,
    pub prev_h: u128,
    pub events_total: u128,
    pub messages_total: u128,
    pub digest: u64,
    pub rows: Vec<State>,
}

struct Input<'a>(&'a [u8]);

impl Input<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (head, tail) = self
            .0
            .split_first_chunk()
            .ok_or(Error::Invalid("truncated record"))?;
        self.0 = tail;
        Ok(*head)
    }

    fn zero<const N: usize>(&mut self) -> Result<()> {
        check(self.take::<N>()? == [0; N], "nonzero reserved bytes")
    }

    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take()?))
    }
    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take()?))
    }
    fn u128(&mut self) -> Result<u128> {
        Ok(u128::from_le_bytes(self.take()?))
    }

    fn table<T>(
        &mut self,
        n: usize,
        mut read: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        (0..n).map(|_| read(self)).collect()
    }

    fn dict(&mut self) -> Result<Dict> {
        let image_bytes = self.u64()?;
        let image_fnv = self.u64()?;
        let stop = self.u64()?;
        let end = self.u128()?;
        let lookahead = self.u64()?;
        let [time_unit, size_unit, rate_unit, mode, backend] = self.take()?;
        self.zero::<3>()?;
        let mut counts = [0; 6];
        for n in &mut counts {
            *n = self.u32()? as usize;
        }
        let k = self.u32()?;
        let [nh, nl, nd, ng, nr, ns] = counts;
        check(
            mode == u8::from(ng != 0) && ng <= nd && k as usize <= nl,
            "invalid dictionary counts",
        )?;

        // Reserve every fixed table, including one membership per link.
        // Counts are u32, so these products and their sum fit in u64.
        let mut members = if mode == 1 { nd } else { 0 };
        let fixed = table_bytes(counts, members);
        let extra = (self.0.len() as u64)
            .checked_sub(fixed)
            .ok_or(Error::Invalid("dictionary counts exceed length"))?;
        // Only route hops and an optional placement may occupy this space.
        // Reserve all fixed entries before reading any variable-length array.
        let mut remaining = (extra / 4) as usize;
        let mut hops = 0;
        if counts.iter().sum::<usize>() > MAX_TABLES {
            return Err(Error::Resource("dictionary tables"));
        }
        let hardware = self.table(nh, Hardware::read)?;
        let lps = self.table(nl, Lp::read)?;
        let links = self.table(nd, Link::read)?;
        let groups = self.table(ng, |r| {
            let n = r.u32()? as usize;
            check(n > 0 && n <= members, "invalid group size")?;
            members -= n;
            r.table(n, Self::u32)
        })?;
        check(members == 0, "incomplete group cover")?;
        let routes = self.table(nr, |r| {
            let flow = r.u64()?;
            let source = r.u32()?;
            let target = r.u32()?;
            let [priority, feedback_priority] = r.take()?;
            r.zero::<2>()?;
            let nf = r.u32()? as usize;
            let nr = r.u32()? as usize;
            check(
                nf <= remaining && nr <= remaining - nf,
                "route exceeds remaining hops",
            )?;
            remaining -= nf + nr;
            hops += nf + nr;
            if hops > MAX_HOPS {
                return Err(Error::Resource("route hops"));
            }
            Ok(Route {
                flow,
                source,
                target,
                priority,
                feedback_priority,
                forward: r.table(nf, Self::u32)?,
                reverse: r.table(nr, Self::u32)?,
            })
        })?;
        let stages = self.table(ns, Stage::read)?;
        Ok(Dict {
            image_bytes,
            image_fnv,
            stop,
            end,
            lookahead,
            time_unit,
            size_unit,
            rate_unit,
            mode,
            backend,
            k,
            hardware,
            lps,
            links,
            groups,
            routes,
            stages,
            placement: Placement::read(self, nh)?,
        })
    }

    fn body(&mut self, tag: u8, rows: usize, k: usize) -> Result<Body> {
        Ok(match tag {
            1 => Body::Dict(self.dict()?),
            2 => Body::Round(Round {
                round: self.u64()?,
                f: self.u64()?,
                h: self.u128()?,
                events: self.u64()?,
                messages: self.u64()?,
                digest: self.u64()?,
                rows: self.table(rows, Sample::read)?,
                partitions: self.table(k, Partition::read)?,
            }),
            3 => Body::Gap(Gap::read(self)?),
            4 => Body::Snapshot(Snapshot {
                resume: self.u64()?,
                prev_h: self.u128()?,
                events_total: self.u128()?,
                messages_total: self.u128()?,
                digest: self.u64()?,
                rows: self.table(rows, State::read)?,
            }),
            5 => Body::End(End::read(self)?),
            6 => Body::Invalidate(Invalidate::read(self)?),
            7 => Body::Window(Window {
                first: self.u64()?,
                next: self.u64()?,
                f: self.u64()?,
                h: self.u128()?,
                events: self.u128()?,
                messages: self.u128()?,
                skipped: self.u64()?,
                digest: self.u64()?,
                rows: self.table(rows, |r| {
                    let completed_bytes = r.u128()?;
                    let wait = r.u128()?;
                    let waiting = r.u64()?;
                    let [in_service, paused] = r.take()?;
                    r.zero::<6>()?;
                    Ok(WindowSample {
                        completed_bytes,
                        wait,
                        waiting,
                        in_service,
                        paused,
                    })
                })?,
            }),
            _ => return Err(Error::Invalid("unknown tag")),
        })
    }
}

// Hardware, LP, Link, Group header, Route header and Stage, in wire order.
fn table_bytes(counts: [usize; 6], members: usize) -> u64 {
    counts
        .into_iter()
        .zip([24, 16, 48, 4, 28, 36])
        .map(|(n, width)| n as u64 * width)
        .sum::<u64>()
        + members as u64 * 4
}

impl Dict {
    // Routes and stages describe selected flows. Keep the complete direction
    // projection even when a staged workload exceeds the reader table budget.
    pub(super) fn select_window_routes(&mut self, focus: Option<u64>) {
        if self.counts().iter().sum::<usize>() <= MAX_TABLES {
            return;
        }
        let selected = focus.or_else(|| {
            self.routes
                .iter()
                .find(|r| !r.forward.is_empty())
                .map(|r| r.flow)
        });
        self.routes.retain(|r| Some(r.flow) == selected);
        self.stages.retain(|s| Some(s.flow) == selected);
    }

    fn counts(&self) -> [usize; 6] {
        [
            self.hardware.len(),
            self.lps.len(),
            self.links.len(),
            self.groups.len(),
            self.routes.len(),
            self.stages.len(),
        ]
    }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.image_bytes.to_le_bytes());
        out.extend(self.image_fnv.to_le_bytes());
        out.extend(self.stop.to_le_bytes());
        out.extend(self.end.to_le_bytes());
        out.extend(self.lookahead.to_le_bytes());
        out.extend([
            self.time_unit,
            self.size_unit,
            self.rate_unit,
            self.mode,
            self.backend,
            0,
            0,
            0,
        ]);
        // The validator bounds every table and path by MAX_TABLES or MAX_HOPS.
        for n in self.counts() {
            out.extend((n as u32).to_le_bytes());
        }
        out.extend(self.k.to_le_bytes());
        for h in &self.hardware {
            h.write(out);
        }
        for lp in &self.lps {
            lp.write(out);
        }
        for link in &self.links {
            link.write(out);
        }
        for g in &self.groups {
            out.extend((g.len() as u32).to_le_bytes());
            for i in g {
                out.extend(i.to_le_bytes());
            }
        }
        for r in &self.routes {
            out.extend(r.flow.to_le_bytes());
            out.extend(r.source.to_le_bytes());
            out.extend(r.target.to_le_bytes());
            out.extend([r.priority, r.feedback_priority, 0, 0]);
            out.extend((r.forward.len() as u32).to_le_bytes());
            out.extend((r.reverse.len() as u32).to_le_bytes());
            for i in r.forward.iter().chain(&r.reverse) {
                out.extend(i.to_le_bytes());
            }
        }
        for s in &self.stages {
            s.write(out);
        }
        if let Some(placement) = &self.placement {
            placement.write(out);
        }
    }
}

impl Body {
    fn write(&self, out: &mut Vec<u8>) -> u8 {
        match self {
            Self::Dict(d) => {
                d.write(out);
                1
            }
            Self::Round(r) => {
                out.extend(r.round.to_le_bytes());
                out.extend(r.f.to_le_bytes());
                out.extend(r.h.to_le_bytes());
                out.extend(r.events.to_le_bytes());
                out.extend(r.messages.to_le_bytes());
                out.extend(r.digest.to_le_bytes());
                for row in &r.rows {
                    row.write(out);
                }
                for p in &r.partitions {
                    p.write(out);
                }
                2
            }
            Self::Gap(g) => {
                g.write(out);
                3
            }
            Self::Snapshot(s) => {
                out.extend(s.resume.to_le_bytes());
                out.extend(s.prev_h.to_le_bytes());
                out.extend(s.events_total.to_le_bytes());
                out.extend(s.messages_total.to_le_bytes());
                out.extend(s.digest.to_le_bytes());
                for row in &s.rows {
                    row.write(out);
                }
                4
            }
            Self::End(e) => {
                e.write(out);
                5
            }
            Self::Invalidate(i) => {
                i.write(out);
                6
            }
            Self::Window(w) => {
                out.extend(w.first.to_le_bytes());
                out.extend(w.next.to_le_bytes());
                out.extend(w.f.to_le_bytes());
                out.extend(w.h.to_le_bytes());
                out.extend(w.events.to_le_bytes());
                out.extend(w.messages.to_le_bytes());
                out.extend(w.skipped.to_le_bytes());
                out.extend(w.digest.to_le_bytes());
                for row in &w.rows {
                    out.extend(row.completed_bytes.to_le_bytes());
                    out.extend(row.wait.to_le_bytes());
                    out.extend(row.waiting.to_le_bytes());
                    out.extend([row.in_service, row.paused]);
                    out.extend([0; 6]);
                }
                7
            }
        }
    }
}

#[derive(Default)]
pub struct Encoder(Stream);

impl Encoder {
    pub fn windows() -> Self {
        let mut encoder = Self::default();
        encoder.0.windows = true;
        encoder
    }

    pub fn encode(&mut self, record: &Record) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        self.append(record, &mut bytes)?;
        Ok(bytes)
    }

    pub(super) fn append(&mut self, record: &Record, bytes: &mut Vec<u8>) -> Result<()> {
        let len = self.0.accept(record)?;
        bytes
            .try_reserve_exact(len)
            .map_err(|_| Error::Resource("encoded batch"))?;
        let start = bytes.len();
        bytes.extend_from_slice(b"DVIZ");
        bytes.extend([1 + u8::from(self.0.windows), 0, 0, 0, 0, 0, 0, 0]);
        let h = record.header;
        bytes[start + 7] = h.flags;
        bytes.extend(h.attempt.to_le_bytes());
        bytes.extend(h.run_id.to_le_bytes());
        bytes.extend(h.seq.to_le_bytes());
        let tag = record.body.write(bytes);
        debug_assert_eq!(bytes.len() - start, len);
        debug_assert!(len <= MAX_RECORD);
        bytes[start + 6] = tag;
        bytes[start + 8..start + 12].copy_from_slice(&(len as u32).to_le_bytes());
        Ok(())
    }

    /// Throw away the unhanded tail. The caller closes this CPU stream
    /// immediately after handing off the terminal control.
    pub(super) fn invalidate(&mut self, sent: u64, reason: u32, bytes: &mut Vec<u8>) -> Result<()> {
        bytes.clear();
        let header = self.0.discard(sent)?;
        self.append(
            &Record {
                header,
                body: Body::Invalidate(Invalidate { reason }),
            },
            bytes,
        )
    }

    pub fn prefix(&self) -> &Snapshot {
        &self.0.prefix
    }
    pub fn finish(&self) -> Result<()> {
        self.0.finish()
    }
}

fn header(bytes: &[u8], stream: &mut Stream) -> Result<(Header, u8, usize)> {
    let mut input = Input(bytes);
    check(input.take()? == *b"DVIZ", "bad magic")?;
    stream.version(u16::from_le_bytes(input.take()?))?;
    let [tag, flags] = input.take()?;
    let len = input.u32()? as usize;
    let h = Header {
        flags,
        attempt: input.u32()?,
        run_id: input.u64()?,
        seq: input.u64()?,
    };
    // Counts here come from a validated dictionary with a bounded table size.
    let rows = stream.rows();
    let valid = match tag {
        1 => len >= 116,
        2 => len == 88 + 32 * (rows + stream.k),
        3 => len == 52,
        4 => len == 96 + 80 * rows,
        5 => len == 96,
        6 => len == 36,
        7 => len == Window::frame_size(rows),
        _ => return Err(Error::Invalid("unknown tag")),
    };
    check(valid, "bad length")?;
    if len > MAX_RECORD {
        return Err(Error::Resource("16 MiB record"));
    }
    Ok((h, tag, len))
}

/// Buffers at most one record. A framing or validation error ends this stream.
#[derive(Default)]
pub struct Decoder {
    stream: Stream,
    bytes: Vec<u8>,
    failed: bool,
}

impl Decoder {
    pub fn push(&mut self, mut chunk: &[u8], mut publish: impl FnMut(Record)) -> Result<()> {
        check(!self.failed, "failed stream")?;
        self.failed = true;
        while !chunk.is_empty() {
            check(!self.stream.ended, "bytes after END")?;
            if self.bytes.len() < HEADER {
                let n = (HEADER - self.bytes.len()).min(chunk.len());
                self.bytes.extend_from_slice(&chunk[..n]);
                chunk = &chunk[n..];
                if self.bytes.len() < HEADER {
                    break;
                }
            }
            let (header, tag, len) = header(&self.bytes, &mut self.stream)?;
            let n = (len - self.bytes.len()).min(chunk.len());
            self.bytes.extend_from_slice(&chunk[..n]);
            chunk = &chunk[n..];
            if self.bytes.len() == len {
                let mut input = Input(&self.bytes[HEADER..]);
                let body = input.body(tag, self.stream.rows(), self.stream.k)?;
                check(input.0.is_empty(), "payload length mismatch")?;
                let record = Record { header, body };
                self.stream.accept(&record)?;
                check(!self.stream.ended || chunk.is_empty(), "bytes after END")?;
                publish(record);
                self.bytes.clear();
            }
        }
        self.failed = false;
        Ok(())
    }

    /// Unlike a file chunk, a binary message must contain whole records.
    pub fn message(&mut self, bytes: &[u8], publish: impl FnMut(Record)) -> Result<()> {
        if !self.bytes.is_empty() || bytes.is_empty() {
            self.failed = true;
            return Err(Error::Invalid("invalid message boundary"));
        }
        self.push(bytes, publish)?;
        self.failed = !self.bytes.is_empty();
        check(!self.failed, "truncated message")
    }

    pub fn finish(&mut self) -> Result<()> {
        let status = check(
            !self.failed && self.bytes.is_empty(),
            "failed or truncated stream",
        )
        .and_then(|()| self.stream.finish());
        self.failed = status.is_err();
        status
    }
}
