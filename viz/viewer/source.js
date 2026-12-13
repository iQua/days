import { Decoder, WireError } from './decoder.js'
import { Store } from './store.js'

async function replay(source, decoder, signal) {
  let body
  if (source instanceof Blob) body = source.stream()
  else {
    const response = await fetch(source, { signal })
    if (!response.ok) throw Error('Recording request failed (HTTP ' + response.status + ')')
    body = response.body
  }
  for await (const chunk of body) {
    if (signal.aborted) return
    decoder.push(chunk)
  }
}

function socket(url, decoder, signal, message) {
  return new Promise((resolve, reject) => {
    const client = new WebSocket(url)
    client.binaryType = 'arraybuffer'
    signal.addEventListener('abort', () => client.close(), { once: true })
    client.onmessage = event => {
      if (signal.aborted) return
      try {
        message(performance.now())
        if (typeof event.data === 'string') throw new WireError('TextMessage', 'Expected binary WebSocket data')
        decoder.message(new Uint8Array(event.data))
      } catch (error) {
        reject(error)
      }
    }
    client.onerror = () => reject(Error('WebSocket connection failed'))
    client.onclose = resolve
  })
}

export function connect(source, { provisional, changed, done, error, measured } = {}) {
  const live = typeof source === 'string' && /^wss?:/i.test(source)
  const store = new Store({ live, provisional })
  const controller = new AbortController()
  const { signal } = controller
  let received
  const decoder = new Decoder(record => {
    store.accept(record)
    if (live) measured?.(record, received, performance.now())
    changed?.(record)
  })
  const reading = live
    ? socket(source, decoder, signal, time => {
        received = time
      })
    : replay(source, decoder, signal)
  reading
    .then(() => {
      if (signal.aborted) return
      decoder.finish()
      done?.()
    })
    .catch(reason => {
      if (signal.aborted) return
      controller.abort()
      store.abort()
      error?.(reason)
    })
  return {
    store,
    close() {
      controller.abort()
      if (!store.end) store.abort()
    },
  }
}
