import assert from 'node:assert/strict'
import { once } from 'node:events'
import { resolve } from 'node:path'
import { WebSocketServer } from 'ws'
import { recording } from '../server.js'
import { generate } from './generate.js'

export async function reviewHud(browser, base, out) {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: 1.5 })
  page.setDefaultTimeout(6000)
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  const el = id => page.locator('#' + id)
  const shot = name => page.screenshot({ path: resolve(out, 'hud-' + name + '.png') })
  const wait = (id, value) =>
    page.waitForFunction(([id, value]) => document.getElementById(id).textContent === value, [id, value])
  async function inspect() {
    await el('menu').click()
    await el('tableToggle').click()
    await el('panel').waitFor()
  }
  async function check(label, expected) {
    const actual = (await el('telemetry').isVisible()) ? await el('telemetry').innerText() : '(hidden)'
    console.log(label, actual)
    if (!expected.test(actual)) errors.push(label + ' expected ' + expected + ', got ' + actual)
  }
  async function resize(width, height) {
    await page.setViewportSize({ width, height })
    // Wait for Chrome to present the resized surface before capturing it.
    await page.evaluate(() => new Promise(done => requestAnimationFrame(() => requestAnimationFrame(done))))
  }
  async function warnings(name, notice, empty) {
    await el('panel').waitFor()
    assert.match(await el('notice').textContent(), notice)
    assert.equal(await el('empty').textContent(), empty)
    await shot(name)
    for (const id of ['notice', 'empty']) {
      await el(id).waitFor()
      // These labels ignore pointer events, so elementFromPoint would miss them.
      const result = await el(id).evaluate(el => {
        const r = el.getBoundingClientRect()
        const rect = id => document.getElementById(id).getBoundingClientRect()
        const inside = r.left >= 0 && r.top >= 0 && r.right <= innerWidth && r.bottom <= innerHeight
        const clear = ['tools', 'clock', 'notice', 'empty'].every(id => {
          const b = rect(id)
          return (
            id === el.id || r.left >= b.right || r.right <= b.left || r.bottom <= b.top || r.top >= b.bottom
          )
        })
        return {
          text: el.textContent,
          left: r.left,
          top: r.top,
          toolsRight: rect('tools').right,
          inside,
          clear,
        }
      })
      console.log(name, id, result)
      if (!result.inside || !result.clear) errors.push(name + ' ' + id + ' clipped or behind inspector')
    }
  }
  const ws = new WebSocketServer({ host: '127.0.0.1', port: 0 })
  try {
    await once(ws, 'listening')
    if (recording) {
      await page.goto('http://' + base + '/?demo=abilene')
      await wait('round', '62')
      await inspect()
      // Include both sides of the rounding thresholds and the exact endpoints.
      for (const [round, index, busy, label, capture] of [
        [62, 33, '1,996', '<1%', true],
        [103, 14, '1,314,337', '>99%', true],
        [62, 0, '0', '0%'],
        [62, 1, '12,800', '<1%'],
        [77, 14, '1,307,937', '>99%'],
        [149, 34, '1,317,537', '100%'],
      ]) {
        await el('seek').fill(String(round))
        await wait('round', String(round))
        const row = page.locator('#rows tr').nth(index)
        await row.click()
        await page
          .locator('#inspect')
          .filter({ hasText: '· ' + busy + ' ns busy' })
          .waitFor()
        const actual = await row.locator('td').first().textContent()
        console.log('round', round, 'L' + index, busy + ' ns', actual)
        if (actual !== label) errors.push(busy + ' ns expected ' + label + ', got ' + actual)
        await el('menu').click()
        await wait('selection', 'Link L' + index)
        await check('round ' + round + ' L' + index, new RegExp('^' + label + ' busy'))
        if (capture) {
          await page.waitForTimeout(2000)
          if (index === 33) {
            await page.mouse.move(720, 450)
            await el('tooltip').filter({ hasText: 'Link 33 / <1%' }).waitFor()
            console.log('hover', await el('tooltip').innerText())
          }
          await shot('L' + index)
        }
        await el('menu').click()
      }
      await el('closeTable').click()
      for (const [round, city, host, routerWait, hostWait] of [
        [62, 'Houston', 8, '0', '3,600'],
        [96, 'Atlanta', 9, '0', '1,200'],
        [149, 'Chicago', 1, '14,400', '0'],
      ]) {
        await el('seek').fill(String(round))
        await wait('round', String(round))
        await el('query').fill(city)
        await el('query').press('Enter')
        await wait('selection', city)
        await page.waitForTimeout(1800)
        await check(
          city,
          new RegExp('Router.* ' + routerWait + ' B queued.*Host L' + host + ' · ' + hostWait + ' B queued'),
        )
        await shot(city)
        await el('menu').click()
        await el('node').selectOption(String(host))
        await el('menu').click()
        await el('telemetry')
          .filter({ hasText: /^Host / })
          .waitFor()
        await check(city + ' host', new RegExp('^Host L' + host + ' · ' + hostWait + ' B queued'))
        if (host === 8) {
          await page.waitForTimeout(1800)
          await shot('Houston-host')
        }
        await el('menu').click()
      }
    } else console.log('Real Abilene HUD checks skipped. Set DAYS_VIZ_ABILENE to the Scalar recording.')

    await page.goto('http://' + base + '/?demo=recovery')
    await wait('round', '0')
    await inspect()
    await el('next').click()
    await wait('round', 'Unknown')
    await warnings('gap', /3 rounds missing · Latest gap \[1, 4\)/, 'Unknown history · [1, 4)')
    await resize(900, 700)
    await warnings('gap-narrow', /3 rounds missing · Latest gap \[1, 4\)/, 'Unknown history · [1, 4)')
    await resize(1440, 900)

    const connection = once(ws, 'connection')
    await page.goto('http://' + base + '/?source=ws://127.0.0.1:' + ws.address().port)
    const [client] = await connection
    await inspect()
    const [dict, round, invalidate] = generate({ retry: true, provisional: true })
    client.send(Buffer.concat([dict, round]))
    await wait('round', '0')
    await wait('status', 'Tentative')
    client.send(invalidate)
    await wait('round', '—')
    await warnings('invalidated', /Attempt 0 invalidated · capacity restart/, 'Waiting for a visible round')
    await resize(900, 700)
    await warnings(
      'invalidated-narrow',
      /Attempt 0 invalidated · capacity restart/,
      'Waiting for a visible round',
    )
    assert.deepEqual(errors, [])
  } finally {
    await page.close()
    for (const client of ws.clients) client.terminate()
    ws.close()
  }
}
