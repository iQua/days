// Keep glyph lookup and SDF generation local.
// Avoid requesting remote fallback fonts for names supplied by a stream.
let loaded
export function localFonts() {
  return (loaded ??= load())
}
async function load() {
  const { default: typr } = await import('./node_modules/troika-three-text/libs/typr.factory.js')
  const { default: converter } = await import('./node_modules/troika-three-text/libs/woff2otf.factory.js')
  const reader = typr()
  const fonts = await Promise.all(
    ['latin', 'latin-ext'].map(async subset => {
      const path = './node_modules/@fontsource/ibm-plex-sans/files/ibm-plex-sans-' + subset + '-500-normal.woff'
      const response = await fetch(new URL(path, import.meta.url))
      if (!response.ok) throw Error('Missing font ' + subset)
      return reader.parse(converter()(await response.arrayBuffer()))[0]
    }),
  )

  function localLabel(text) {
    if (/^[ -~]*$/.test(text)) return text
    return Array.from(text, c => {
      const n = c.codePointAt(0)
      return fonts.some(f => reader.U.codeToGlyph(f, n)) ? c : '[U+' + n.toString(16).toUpperCase() + ']'
    }).join('')
  }
  return { reader, fonts, localLabel }
}
