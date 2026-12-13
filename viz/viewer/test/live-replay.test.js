import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'

const script = fileURLToPath(new URL('./live-replay.js', import.meta.url))
const goldenRetry = readFileSync(new URL('../../golden/retry.bin', import.meta.url))

// Split a DVIZ byte buffer into raw frame slices.
function splitFrames(buf) {
  const out = []
  let off = 0
  while (off < buf.length) {
    const len = buf.readUInt32LE(off + 8)
    out.push(buf.subarray(off, off + len))
    off += len
  }
  return out
}

// Build a committed-only .dvz from the winning attempt of a provisional trace.
function committedWinner(buf) {
  const frames = splitFrames(buf)
  const invIdx = frames.findLastIndex(f => f[6] === 6)
  const winner = frames.slice(invIdx + 1).map((f, seq) => {
    const copy = Buffer.from(f)
    copy[7] = 0
    copy.writeBigUInt64LE(BigInt(seq), 24)
    return copy
  })
  return Buffer.concat(winner)
}

test('live-replay.js verifies live vs committed replay and rejects mismatches', () => {
  const dir = mkdtempSync(join(tmpdir(), 'days-live-replay-'))
  try {
    const livePath = join(dir, 'retry.trace')
    const dvzPath = join(dir, 'winner.dvz')
    writeFileSync(livePath, goldenRetry)
    const winnerBytes = committedWinner(goldenRetry)
    writeFileSync(dvzPath, winnerBytes)

    // Positive: golden retry.bin (attempt 0 retracted -> attempt 1 winner) matches its committed .dvz.
    const out = execFileSync(
      process.execPath,
      [
        script,
        '--live',
        livePath,
        '--replay',
        dvzPath,
        '--expect-retry',
        '1',
        '--scalar-bytes',
        '10',
        '--scalar-fnv',
        '0x395f55c0a2944b77',
        '--scalar-rounds',
        '2',
        '--scalar-events',
        '24',
        '--scalar-messages',
        '12',
      ],
      { encoding: 'utf8' },
    )
    const summary = JSON.parse(out)
    assert.equal(summary.views_equal, true)
    assert.equal(summary.winner_attempt, 1)
    assert.equal(summary.retracted_frames, 1)
    assert.equal(summary.committed_frames, 2)

    // Negative 1: passing the raw provisional trace (with attempt 0 + INVALIDATE) as --replay fails.
    assert.throws(() =>
      execFileSync(process.execPath, [script, '--live', livePath, '--replay', livePath, '--expect-retry', '1'], {
        stdio: 'pipe',
      }),
    )

    // Negative 2: wrong Scalar fingerprint fails.
    assert.throws(() =>
      execFileSync(
        process.execPath,
        [
          script,
          '--live',
          livePath,
          '--replay',
          dvzPath,
          '--expect-retry',
          '1',
          '--scalar-bytes',
          '10',
          '--scalar-fnv',
          '0x0000000000000001',
        ],
        { stdio: 'pipe' },
      ),
    )

    // Negative 3: mutating a row / digest in the replay file fails.
    const bad = Buffer.from(winnerBytes)
    const frames = splitFrames(bad)
    // Flip a byte in the first ROUND's busy field; Decoder rejects BadDigest immediately.
    frames[1][88] ^= 1
    const badPath = join(dir, 'bad.dvz')
    writeFileSync(badPath, bad)
    assert.throws(() =>
      execFileSync(process.execPath, [script, '--live', livePath, '--replay', badPath, '--expect-retry', '1'], {
        stdio: 'pipe',
      }),
    )
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
})
