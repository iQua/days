// A GAP is one selectable unknown range, never a run of fabricated samples.
// Keep a ring per attempt so a slow display cannot grow history without bound.
export class Store {
  constructor({ live = false, provisional = false, capacity = 16384 } = {}) {
    this.live = live
    this.provisional = provisional
    this.capacity = capacity
    this.invalidated = null
    this.reset()
  }

  reset(dict = null) {
    this.dictionary = dict
    this.pending = !!dict?.flags
    this.snapshot = this.end = this.latest = null
    this.missing = 0n
    this.lastGap = null
    this.frames = []
    this.cursor = this.evicted = 0
    this.following = this.live
    const rows = dict ? (dict.n_groups || dict.n_links) + dict.k : 0
    this.limit = Math.min(this.capacity, Math.max(1, Math.floor(1048576 / (rows + 1))))
  }

  get visible() {
    return !this.pending || this.provisional
  }
  get dict() {
    return this.visible ? this.dictionary : null
  }
  get committed() {
    return this.pending ? null : this.latest
  }
  get length() {
    return this.visible ? this.frames.length : 0
  }
  at(i) {
    return i >= 0 && i < this.length ? this.frames[(i + this.evicted) % this.limit] : null
  }
  get current() {
    return this.at(this.cursor)
  }

  get breakBefore() {
    const prev = this.at(this.cursor - 1)
    return prev?.type === 'round' && this.current?.type === 'round' ? this.current.f - prev.h : null
  }

  seek(index) {
    this.following = false
    this.cursor = Math.max(0, Math.min(index, this.length - 1))
  }

  follow() {
    this.following = true
    this.cursor = Math.max(0, this.length - 1)
  }

  abort() {
    if (this.pending || this.dictionary?.flags) this.reset()
    this.end = null
  }

  accept(r) {
    switch (r.type) {
      case 'dict':
        return this.reset(r)
      case 'invalidate':
        this.invalidated = r
        return this.reset()
      case 'snapshot':
        this.snapshot = r
        this.latest = r.resume - 1n
        return
      case 'end':
        this.pending = false
        this.end = r
        return
      case 'gap':
        this.lastGap = r
        this.missing += r.next - r.first
        break
      case 'round':
        this.latest = r.round
        break
    }

    if (this.frames.length < this.limit) this.frames.push(r)
    else {
      this.frames[this.evicted++ % this.limit] = r
      this.cursor = Math.max(0, this.cursor - 1)
    }
    if (this.following) this.cursor = this.frames.length - 1
  }
}

export function tier(hardware) {
  return hardware.kind ? ['Switch', 'Leaf', 'Spine'][hardware.tier] : 'GPU'
}

// The local overview uses fixed directed tier pairs. Wire groups cannot
// be expanded to recover their members' individual measurements.
export function projection(d, overview) {
  if (d.mode) return d.groups
  if (!overview) return d.links.map((_, i) => [i])
  const byPair = new Map()
  d.links.forEach(({ sender, to }, i) => {
    const key = tier(d.hardware[d.lps[sender].hw]) + '→' + tier(d.hardware[to])
    if (!byPair.has(key)) byPair.set(key, [])
    byPair.get(key).push(i)
  })
  return [...byPair.values()]
}

export function reduceRows(rows, groups) {
  return groups.map(members => {
    const out = { busy: 0n, wait: 0n, marks: 0, xoff: 0, xon: 0, paused: 0 }
    for (const i of members) {
      const r = rows[i]
      if (r.busy > out.busy) out.busy = r.busy
      if (r.wait > out.wait) out.wait = r.wait
      out.paused |= r.paused
      out.marks += r.marks
      out.xoff += r.xoff
      out.xon += r.xon
    }
    return out
  })
}
