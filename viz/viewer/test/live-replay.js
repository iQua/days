// Headless Node verifier comparing three viewer views using decoder.js + store.js:
//   (a) the live stream as received (provisional=true),
//   (b) the confirmed .dvz recording replayed (file and optional WebSocket replay),
//   (c) the committed state (committed-only viewer store provisional=false + Scalar oracle).
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Decoder } from '../decoder.js'
import { Store } from '../store.js'

function parseArgs(argv) {
  const args = {}
  for (let i = 0; i < argv.length; i++) {
    const key = argv[i]
    if (!key.startsWith('--')) throw Error('Unexpected argument: ' + key)
    const name = key.slice(2)
    const value = argv[++i]
    if (value == null) throw Error('Missing value for ' + key)
    args[name] = value
  }
  if (!args.live || !args.replay) {
    throw Error(
      'Usage: node test/live-replay.js --live <trace|ws://...> --replay <winner.dvz> ' +
        '[--replay-ws <ws://...>] [--expect-retry N] ' +
        '[--scalar-bytes N --scalar-fnv 0x... --scalar-departed N ' +
        '--scalar-rounds N --scalar-events N --scalar-messages N]',
    )
  }
  return args
}

// Strip only transport framing fields that differ by design between a live
// tentative stream (flags=1 before END, monotonic seq across INVALIDATE) and
// a committed-only recording (flags=0, seq starting at 0 for the winner).
function stripTransport(record) {
  const { flags: _flags, seq: _seq, ...semantic } = record
  return semantic
}

function feedSocket(url, decoder, onChunk) {
  return new Promise((resolve, reject) => {
    const ws = new WebSocket(url)
    ws.binaryType = 'arraybuffer'
    let done = false
    const fail = err => {
      if (done) return
      done = true
      ws.close()
      reject(err)
    }
    ws.onmessage = event => {
      try {
        assert.notEqual(typeof event.data, 'string', 'expected binary WebSocket message')
        const bytes = new Uint8Array(event.data)
        onChunk?.(bytes)
        decoder.message(bytes)
      } catch (err) {
        fail(err)
      }
    }
    ws.onerror = () => fail(Error('WebSocket connection failed: ' + url))
    ws.onclose = event => {
      if (done) return
      done = true
      if (event.code !== 1000) reject(Error(`WebSocket closed with code ${event.code}`))
      else resolve()
    }
  })
}

function feedChunked(bytes, decoder, chunkSize) {
  for (let off = 0; off < bytes.length; off += chunkSize) {
    decoder.push(bytes.subarray(off, Math.min(off + chunkSize, bytes.length)))
  }
}

function parseHex64(value) {
  return BigInt(value.startsWith('0x') || value.startsWith('0X') ? value : '0x' + value)
}

function sumCompletedBytes(frames) {
  let total = 0n
  for (const frame of frames) {
    if (frame.type !== 'window') return null
    for (const row of frame.rows) total += row.completed_bytes
  }
  return total
}

function assertFrameEqual(labelA, fa, labelB, fb, i) {
  assert.equal(fa.type, fb.type, `${labelA} vs ${labelB} frame ${i} type mismatch`)
  assert.equal(fa.attempt, fb.attempt, `${labelA} vs ${labelB} frame ${i} attempt mismatch`)
  if ('digest' in fa || 'digest' in fb) {
    assert.equal(fa.digest, fb.digest, `${labelA} vs ${labelB} frame ${i} digest mismatch`)
  }
  if (fa.rows || fb.rows) {
    assert.equal(
      fa.rows.length,
      fb.rows.length,
      `${labelA} vs ${labelB} frame ${i} row count mismatch`,
    )
    for (let j = 0; j < fa.rows.length; j++) {
      assert.deepEqual(
        fa.rows[j],
        fb.rows[j],
        `${labelA} vs ${labelB} frame ${i} row ${j} mismatch`,
      )
    }
  }
  assert.deepEqual(
    stripTransport(fa),
    stripTransport(fb),
    `${labelA} vs ${labelB} frame ${i} payload mismatch`,
  )
}

function assertStoresEqual(labelA, a, labelB, b) {
  assert.equal(
    a.evicted,
    b.evicted,
    `${labelA} evicted (${a.evicted}) differs from ${labelB} (${b.evicted})`,
  )
  assert.equal(a.pending, false, `${labelA} still pending after END`)
  assert.equal(b.pending, false, `${labelB} still pending after END`)
  assert.ok(a.dict && b.dict, 'missing dictionary')
  assert.ok(a.end && b.end, 'missing END')
  assert.deepEqual(
    stripTransport(a.dict),
    stripTransport(b.dict),
    `${labelA} dict differs from ${labelB}`,
  )
  assert.equal(
    a.dict.payloadDigest,
    b.dict.payloadDigest,
    `${labelA} dict payloadDigest differs from ${labelB}`,
  )
  assert.equal(
    a.length,
    b.length,
    `${labelA} frame count (${a.length}) differs from ${labelB} (${b.length})`,
  )
  assert.ok(a.length >= 1, 'expected at least one committed window/round')
  for (let i = 0; i < a.length; i++) {
    assertFrameEqual(labelA, a.at(i), labelB, b.at(i), i)
  }
  assert.deepEqual(
    stripTransport(a.end),
    stripTransport(b.end),
    `${labelA} END differs from ${labelB}`,
  )
}

async function main() {
  const args = parseArgs(process.argv.slice(2))
  const expectRetry = Number(args['expect-retry'] ?? 0)

  // View (a): live stream as received (tentative visible before END).
  // View (c1): committed-only viewer state (provisional=false) on the same live stream.
  const liveStore = new Store({ live: true, provisional: true })
  const committedStore = new Store({ live: true, provisional: false })
  const seenFramesByAttempt = new Map()
  const invalidations = []
  const discardedAttempts = new Set()
  let liveWinningFrames = []
  let liveSeq = 0n

  const liveDecoder = new Decoder(record => {
    assert.equal(record.seq, liveSeq++, 'live stream sequence gap')
    if (record.type === 'end') assert.equal(record.flags, 0, 'END must have flags=0')
    else assert.equal(record.flags, 1, `live ${record.type} must be provisional (flags=1)`)

    liveStore.accept(record)
    committedStore.accept(record)

    switch (record.type) {
      case 'dict':
        liveWinningFrames = []
        assert.equal(liveStore.pending, true)
        assert.equal(liveStore.visible, true)
        assert.equal(liveStore.dict, record)
        assert.equal(liveStore.committed, null)
        // Committed-only view (c1) must stay hidden before END.
        assert.equal(committedStore.visible, false)
        assert.equal(committedStore.dict, null)
        assert.equal(committedStore.length, 0)
        assert.equal(committedStore.committed, null)
        break
      case 'window':
      case 'round':
      case 'gap':
      case 'snapshot':
        if (record.type === 'window' || record.type === 'round') {
          seenFramesByAttempt.set(record.attempt, (seenFramesByAttempt.get(record.attempt) ?? 0) + 1)
        }
        liveWinningFrames.push(record)
        assert.equal(liveStore.pending, true)
        assert.equal(liveStore.visible, true)
        assert.equal(liveStore.committed, null)
        if (record.type !== 'snapshot') {
          assert.equal(liveStore.current, record)
          assert.ok(liveStore.length >= 1)
        }
        // Committed-only view (c1) must not expose tentative updates before END.
        assert.equal(committedStore.visible, false)
        assert.equal(committedStore.length, 0)
        assert.equal(committedStore.current, null)
        assert.equal(committedStore.committed, null)
        break
      case 'invalidate':
        assert.equal(record.reason, 1, 'expected capacity restart (reason=1)')
        discardedAttempts.add(record.attempt)
        invalidations.push({
          attempt: record.attempt,
          reason: record.reason,
          retracted_frames: seenFramesByAttempt.get(record.attempt) ?? 0,
        })
        liveWinningFrames = []
        // Every window from the discarded attempt must be retracted immediately.
        assert.equal(liveStore.dict, null, 'INVALIDATE did not clear live dict')
        assert.equal(liveStore.length, 0, 'INVALIDATE did not clear live frames')
        assert.equal(liveStore.current, null, 'INVALIDATE did not clear live cursor')
        assert.equal(liveStore.latest, null, 'INVALIDATE did not clear live latest')
        assert.equal(liveStore.committed, null, 'INVALIDATE left committed state')
        assert.equal(liveStore.invalidated, record)
        assert.equal(committedStore.dict, null)
        assert.equal(committedStore.length, 0)
        assert.equal(committedStore.invalidated, record)
        break
      case 'end':
        assert.equal(liveStore.pending, false)
        assert.equal(liveStore.end, record)
        assert.equal(committedStore.pending, false)
        assert.equal(committedStore.visible, true)
        assert.equal(committedStore.end, record)
        break
    }
  })

  if (/^wss?:/i.test(args.live)) {
    await feedSocket(args.live, liveDecoder)
  } else {
    feedChunked(readFileSync(args.live), liveDecoder, 257)
  }
  liveDecoder.finish()

  const winnerAttempt = liveStore.dict.attempt
  assert.equal(liveStore.end.attempt, winnerAttempt)
  assert.ok(!discardedAttempts.has(winnerAttempt), 'winning attempt was invalidated')
  for (let i = 0; i < liveStore.length; i++) {
    const f = liveStore.at(i)
    assert.equal(f.attempt, winnerAttempt, `surviving live frame ${i} came from attempt ${f.attempt}`)
    assert.ok(!discardedAttempts.has(f.attempt), 'discarded attempt leaked into live store')
  }

  // Retry expectations (when testing a forced producer retry).
  assert.ok(
    invalidations.length >= expectRetry,
    `expected at least ${expectRetry} INVALIDATE record(s), got ${invalidations.length}`,
  )
  assert.ok(
    winnerAttempt >= expectRetry,
    `expected winning attempt >= ${expectRetry}, got ${winnerAttempt}`,
  )
  const totalRetracted = invalidations.reduce((sum, x) => sum + x.retracted_frames, 0)
  if (expectRetry > 0) {
    assert.ok(
      totalRetracted >= 1,
      'discarded attempt emitted 0 visible windows before INVALIDATE',
    )
  }

  // View (b): confirmed .dvz file replayed (chunked file read).
  const replayBytes = readFileSync(args.replay)
  const replayStore = new Store({ live: false })
  const replayFrames = []
  let replaySeq = 0n
  const replayDecoder = new Decoder(record => {
    assert.equal(record.seq, replaySeq++, 'replay sequence must start at 0')
    assert.equal(record.flags, 0, `committed .dvz ${record.type} must have flags=0`)
    assert.notEqual(record.type, 'invalidate', 'committed .dvz must never contain INVALIDATE')
    assert.ok(
      !discardedAttempts.has(record.attempt),
      `discarded attempt ${record.attempt} appeared in committed .dvz`,
    )
    assert.equal(record.attempt, winnerAttempt, 'committed .dvz attempt differs from winner')
    assert.equal(record.run_id, liveStore.dict.run_id, 'committed .dvz run_id differs from live')
    if (record.type !== 'dict' && record.type !== 'end') replayFrames.push(record)
    replayStore.accept(record)
  })
  feedChunked(replayBytes, replayDecoder, 137)
  replayDecoder.finish()

  // Compare EVERY winning frame decoded from (a) and (b), even if the stream
  // exceeds Store's 16,384-entry rolling display ring.
  assert.equal(
    liveWinningFrames.length,
    replayFrames.length,
    `full winning frame count mismatch: live=${liveWinningFrames.length} replay=${replayFrames.length}`,
  )
  for (let i = 0; i < liveWinningFrames.length; i++) {
    assertFrameEqual('live-all(a)', liveWinningFrames[i], 'replay-all(b)', replayFrames[i], i)
  }

  // Compare all three Store views: (a) live, (b) replay file, (c1) committed-only store.
  assertStoresEqual('live(a)', liveStore, 'replay(b)', replayStore)
  assertStoresEqual('live(a)', liveStore, 'committed(c1)', committedStore)

  // Optional WebSocket replay verification via `days-viz serve winner.dvz`.
  let replayWsVerified = false
  if (args['replay-ws']) {
    const wsStore = new Store({ live: true })
    const wsChunks = []
    const wsDecoder = new Decoder(record => {
      assert.equal(record.flags, 0, 'replayed WebSocket record must have flags=0')
      assert.notEqual(record.type, 'invalidate', 'replayed WebSocket must not have INVALIDATE')
      wsStore.accept(record)
    })
    await feedSocket(args['replay-ws'], wsDecoder, chunk => wsChunks.push(chunk))
    wsDecoder.finish()
    assert.ok(
      Buffer.concat(wsChunks).equals(replayBytes),
      'WebSocket replay bytes differ from .dvz file',
    )
    assertStoresEqual('live(a)', liveStore, 'replay-ws(b)', wsStore)
    replayWsVerified = true
  }

  // View (c2): check END fingerprint and cumulative totals against Scalar oracle.
  const end = liveStore.end
  const completedBytes = sumCompletedBytes(liveWinningFrames)
  if (args['scalar-bytes'] != null) {
    assert.equal(end.result_bytes, BigInt(args['scalar-bytes']), 'END result_bytes != Scalar')
  }
  if (args['scalar-fnv'] != null) {
    assert.equal(end.result_fnv, parseHex64(args['scalar-fnv']), 'END result_fnv != Scalar')
  }
  if (args['scalar-departed'] != null && completedBytes !== null) {
    assert.equal(completedBytes, BigInt(args['scalar-departed']), 'window completed_bytes != Scalar')
  }
  if (args['scalar-rounds'] != null) {
    assert.equal(end.rounds, BigInt(args['scalar-rounds']), 'END rounds != Scalar')
  }
  if (args['scalar-events'] != null) {
    assert.equal(end.events_total, BigInt(args['scalar-events']), 'END events_total != Scalar')
  }
  if (args['scalar-messages'] != null) {
    assert.equal(
      end.messages_total,
      BigInt(args['scalar-messages']),
      'END messages_total != Scalar',
    )
  }

  const summary = {
    version: liveStore.dict.version,
    backend: liveStore.dict.backend,
    run_id: liveStore.dict.run_id.toString(),
    winner_attempt: winnerAttempt,
    invalidations,
    retracted_frames: totalRetracted,
    committed_frames: liveWinningFrames.length,
    store_frames: liveStore.length,
    store_evicted: liveStore.evicted,
    rounds: end.rounds.toString(),
    events_total: end.events_total.toString(),
    messages_total: end.messages_total.toString(),
    completed_bytes: completedBytes === null ? null : completedBytes.toString(),
    end_digest: '0x' + end.digest.toString(16).padStart(16, '0'),
    result_bytes: end.result_bytes.toString(),
    result_fnv: '0x' + end.result_fnv.toString(16).padStart(16, '0'),
    replay_ws_verified: replayWsVerified,
    views_equal: true,
  }
  console.log(JSON.stringify(summary))
}

await main()
