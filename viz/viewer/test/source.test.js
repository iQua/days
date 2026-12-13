import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { WebSocketServer } from 'ws'
import { connect } from '../source.js'
import { serve } from '../server.js'

const pulse = readFileSync(new URL('../../golden/pulse.bin', import.meta.url))

function open(source) {
  return new Promise((resolve, reject) => {
    const session = connect(source, { done: () => resolve(session.store), error: reject })
  })
}

test('Blob, URL and whole-record WebSocket batches install the same history', async t => {
  const server = await serve()
  const ws = new WebSocketServer({ server })
  t.after(() => {
    ws.close()
    server.close()
  })
  ws.on('connection', client => {
    client.send(pulse.subarray(0, 648))
    client.send(pulse.subarray(648))
    client.close()
  })
  const host = '127.0.0.1:' + server.address().port
  const file = await open(new Blob([pulse]))
  const url = await open('http://' + host + '/golden/pulse.bin')
  const live = await open('ws://' + host)
  assert.deepEqual(file.frames, url.frames)
  assert.deepEqual(live.frames, file.frames)
  assert.equal(file.current.round, 0n)
  assert.equal(live.current.round, 4n)
  assert.deepEqual(live.end, file.end)
  await assert.rejects(open(new Blob([pulse.subarray(0, -1)])), { name: 'WireError' })
})

test('WebSocket text, split records and an incomplete close cannot finish', async t => {
  const ws = new WebSocketServer({ host: '127.0.0.1', port: 0 })
  t.after(() => ws.close())
  await new Promise(resolve => ws.once('listening', resolve))
  for (const message of ['text', pulse.subarray(0, 100), pulse.subarray(0, -96)]) {
    ws.once('connection', client => {
      client.send(message)
      client.close()
    })
    await assert.rejects(open('ws://127.0.0.1:' + ws.address().port), { name: 'WireError' })
  }
})

test('explicit close discards the tentative scene even if the session is retained', async t => {
  const ws = new WebSocketServer({ host: '127.0.0.1', port: 0 })
  t.after(() => ws.close())
  await new Promise(resolve => ws.once('listening', resolve))
  const retry = readFileSync(new URL('../../golden/retry.bin', import.meta.url))
  ws.on('connection', client => client.send(retry.subarray(0, 716 + 152)))
  const session = await new Promise((resolve, reject) => {
    const feed = connect('ws://127.0.0.1:' + ws.address().port, {
      changed(record) {
        if (record.type === 'round') resolve(feed)
      },
      error: reject,
    })
  })
  const visible = session.store.current
  session.close()
  assert.equal(visible?.round, 0n)
  assert.equal(session.store.current, null)
})

test('file and HTTP replay publish only the confirmed trace, even with live preferences', async t => {
  const server = await serve()
  t.after(() => server.close())
  const retry = readFileSync(new URL('../../golden/retry.bin', import.meta.url))
  for (const source of [new Blob([retry]), 'http://127.0.0.1:' + server.address().port + '/golden/retry.bin']) {
    const published = []
    await new Promise((resolve, reject) => {
      const session = connect(source, {
        provisional: true,
        changed(record) {
          const { current } = session.store
          if (current) published.push([record.type, current.attempt, current.round])
        },
        done: resolve,
        error: reject,
      })
    })
    assert.deepEqual(published, [['end', 1, 0n]])
  }
})
