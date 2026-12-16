import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { retryXYZ, torusGroups } from './aggregate-fixtures.js'

export async function aggregateView(browser, base, out) {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 } })
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  await page.addInitScript(() => {
    window.onVizLayout = plan => (window.strips = plan.edges.filter(e => e.peak).length)
  })
  const counts = []
  try {
    for (const [name, bytes, marks] of [
      ['xyz', retryXYZ(), [0, 3]],
      ['torus', torusGroups(), [0, 2, 2, 0, 0, 2]],
    ]) {
      const path = '/' + name + '.dvz'
      await page.route('http://' + base + path, r =>
        r.fulfill({ body: bytes, contentType: 'application/octet-stream' }),
      )
      const pose = name === 'xyz' ? '#camera=24.9794,2,7,24.9794,-3.44,0' : ''
      await page.goto('http://' + base + '/?source=' + path + pose)
      await page.locator('#diagram[data-settled=true]').waitFor()
      assert.equal(await page.locator('#status').textContent(), 'Complete')
      assert.equal(await page.locator('#round').textContent(), '0')
      counts.push(await page.evaluate(() => window.strips))
      if (name === 'xyz') {
        for (const x of [647, 684, 720, 756, 793]) {
          await page.mouse.move(x, 450)
          await page.locator('#tooltip').filter({ hasText: 'c2' }).waitFor({ timeout: 1500 })
        }
        await page.screenshot({ path: resolve(out, 'xyz-lid.png') })
        await page.click('#menu')
        await page.selectOption('#node', '2')
        await page.click('#closeTools')
        await page.waitForTimeout(1700)
        assert.equal(await page.locator('#selection').textContent(), 'c2')
        await page.screenshot({ path: resolve(out, 'xyz-c2.png') })
      }
      await page.click('#menu')
      await page.click('#tableToggle')
      await page.locator('#rows .aggregate').first().waitFor()
      const rows = await page.locator('#rows tr').evaluateAll(rows =>
        rows.map(tr => ({
          group: tr.cells[0].firstChild.textContent,
          marks: Number(tr.cells[3].textContent),
          lit: tr.querySelector('.aggregate i:nth-child(2)').classList.contains('lit'),
        })),
      )
      console.log('aggregate_clearance', name, 'strips', counts.at(-1), 'inspector', rows)
      assert.deepEqual(
        rows.map(r => r.marks),
        marks,
      )
      assert.deepEqual(
        rows.map(r => r.lit),
        marks.map(Boolean),
      )
      assert.equal(rows[0].group, 'G0')
      if (name === 'xyz') {
        const row = page.locator('#rows tr').first()
        assert.equal(await row.locator('td').nth(1).textContent(), '600')
        assert.equal(await row.locator('td').last().textContent(), '0x88')
      } else assert.equal(rows[2].group, 'G2')
      await page.screenshot({ path: resolve(out, name + '-groups.png') })
    }
    assert.deepEqual(errors, [])
    assert.deepEqual(counts, [0, 0])
  } finally {
    await page.close()
  }
}
