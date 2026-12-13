// Injected by Playwright only. Keep query handles in the page and export
// numeric results after display feedback, without waiting on the GPU.
export function installGpu(target = window) {
  const log = { frames: [] }
  const pending = []
  let gl, ext, query, latest
  let done = false

  target.collectGpu = () => {
    if (!pending.length) return log
    const disjoint = gl.getParameter(ext.GPU_DISJOINT_EXT)
    while (pending.length) {
      const { query, frame } = pending[0]
      if (disjoint) frame.disjoint = true
      else {
        if (!gl.getQueryParameter(query, gl.QUERY_RESULT_AVAILABLE)) break
        const ns = gl.getQueryParameter(query, gl.QUERY_RESULT)
        if (Number.isFinite(ns) && ns >= 0) frame.ms = ns / 1e6
        else frame.invalid = true
      }
      gl.deleteQuery(query)
      pending.shift()
    }
    return log
  }

  target.onVizGpuBegin = context => {
    latest = undefined
    if (!gl) {
      gl = context
      const debug = gl.getExtension('WEBGL_debug_renderer_info')
      log.renderer = gl.getParameter(debug?.UNMASKED_RENDERER_WEBGL ?? gl.RENDERER)
      ext = gl.getExtension('EXT_disjoint_timer_query_webgl2')
      log.bits = ext ? gl.getQuery(ext.TIME_ELAPSED_EXT, ext.QUERY_COUNTER_BITS_EXT) : 0
    }
    target.collectGpu()
    if (!log.bits || done || !target.samples.length) return
    query = gl.createQuery()
    if (query) gl.beginQuery(ext.TIME_ELAPSED_EXT, query)
  }

  target.onVizGpuEnd = () => {
    if (!query) return
    gl.endQuery(ext.TIME_ELAPSED_EXT)
    const frame = {}
    latest = log.frames.push(frame) - 1
    pending.push({ frame, query })
    query = null
  }

  target.tagGpu = sample => {
    sample.gpuFrame = latest
    latest = undefined
    done = sample.type === 'end'
  }
}
