// The finished page in headless Chrome: node page.mjs INDEX.html [OUT.json]
// What the browser stores, and what the page says when the browser does not store it. OUT.json gets the stored disk and
// root key, for tools/cow_format.py (check.py).
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { chrome, check } from './chrome.mjs';

const page = path.resolve(process.argv[2]), out = process.argv[3];
await chrome(pathToFileURL(page).href, 240, async ({ visitor, problems }) => {
  // The page's own variables are visible to scripts of the page, so also here.
  async function tab(context, before) {
    const v = await visitor(context, before), text = s => `document.querySelector('${s}')?.textContent ?? ''`;
    v.stored = () => v.run(`const o = {}; for (const k of ['disk', 'nvram', 'token', 'iid']) { const x = db && await load(k); o[k] = x === undefined || !db ? null : typeof x === 'string' ? x : hex(x); } return o`);
    v.keys = () => v.run(`return db ? await new Promise(r => { const q = db.transaction('host').objectStore('host').getAllKeys(); q.onsuccess = () => r(q.result) }) : []`);
    v.change = js => v.run(`const d = await load('disk'), n = await load('nvram'); ${js}; await new Promise((r, no) => { const t = db.transaction('host', 'readwrite'), s = t.objectStore('host'); d ? s.put(d, 'disk') : s.delete('disk'); n ? s.put(n, 'nvram') : s.delete('nvram'); t.oncomplete = r; t.onerror = no })`);
    v.reg = n => v.run(`return Number(ex.os_reg(state, ${n}n))`);
    v.send = f => v.run(`await ui(new URLSearchParams(${JSON.stringify(f)}).toString())`);
    v.put = (name, content) => v.send({ do: 'put', path: name, content });
    v.commit = () => v.send({ do: 'commit' });
    v.see = async () => ({ notice: await v.run(`return ${text('.notice')}`), fault: await v.run(`return ${text('#fault')}`), files: await v.run(`return ${text('.panel')}`), refused: await v.run(`return ${text('.refused')}`), generation: await v.reg(288) });
    v.api = (method, target, body = '', bearer = true) => v.run(`return await turn(async () => text(await request(${JSON.stringify(`${method} ${target} HTTP/1.1\r\nHost: x\r\n`)} + (${bearer !== false} ? 'Authorization: Bearer ' + ${typeof bearer === 'string' ? JSON.stringify(bearer) : 'token'} + '\\r\\n' : '') + ${JSON.stringify(`Content-Length: ${body.length}\r\n\r\n${body}`)})))`);
    return v;
  }
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

  // A new machine.
  const a = await tab();
  check('a new page boots a machine', await a.load(), await a.see());
  const first = await a.stored();
  check('it is claimed, and disk, root key, floor and owner token are stored', /^[0-9a-f]{48}$/.test(first.token) && first.nvram.length === 144 && first.disk.startsWith(Buffer.from('ADMNTDS2').toString('hex')) && await a.reg(24) === 3, [first.token?.length, await a.see()]);
  check('the stored floor names the volume on the stored disk', first.nvram && Number(Buffer.from(first.nvram, 'hex').readBigUInt64LE(32)) === await a.reg(288) && first.disk.includes(first.nvram.slice(80)));
  await a.put('/kept.html', 'kept text');
  check('a staged file is not stored', same(await a.stored(), first));
  await a.commit();
  const second = await a.stored(), said = await a.see();
  check('a commit is stored', second.disk !== first.disk && second.nvram !== first.nvram && /Done: HTTP 200/.test(said.notice) && !said.fault, said);
  check('the machine is the same after a reload', await a.reload() && (await a.see()).files.includes('/kept.html') && same(await a.stored(), second) && await a.reg(24) === 3, await a.see());
  check('the console still has the rights of the owner', await a.put('/more.html', 'x') || /Done/.test((await a.see()).notice), await a.see());
  await a.commit();

  // The browser does not store: nothing may be reported as committed.
  const before = await a.stored(), generation = await a.reg(288), commits = await a.reg(200);
  const breakers = {
    'put throws': `window.real = IDBObjectStore.prototype.put; IDBObjectStore.prototype.put = () => { throw new DOMException('quota', 'QuotaExceededError') }; window.mend = () => { IDBObjectStore.prototype.put = real }`,
    'the transaction is undone at its end': `window.real = IDBObjectStore.prototype.put; IDBObjectStore.prototype.put = function (...x) { const q = real.apply(this, x); q.addEventListener('success', () => { try { this.transaction.abort() } catch {} }); return q }; window.mend = () => { IDBObjectStore.prototype.put = real }`,
  };
  for (const [name, js] of Object.entries(breakers)) {
    await a.run(js);
    await a.put('/lost.html', 'never stored');
    await a.commit();
    const s = await a.see();
    check(`${name}: the console says that the commit failed`, /Refused: HTTP 507/.test(s.notice) && /did not store/.test(s.fault), s);
    const rest = await a.api('POST', '/_adamant/commit');
    check(`${name}: REST answers 507`, rest.startsWith('HTTP/1.1 507'), rest.slice(0, 300));
    const mcp = await a.api('POST', '/mcp', JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name: 'adamant_kv_put', arguments: { key: 'lost', value: 'v', commit: true } } }));
    check(`${name}: MCP reports no commit`, /507/.test(mcp) && !/\\"committed\\":true/.test(mcp), mcp.slice(0, 600));
    check(`${name}: storage, generation and commit counter are unchanged`, same(await a.stored(), before) && await a.reg(288) === generation && await a.reg(200) === commits, [await a.reg(288), generation]);
    await a.run('mend()');
  }
  check('a public page still shows the last commit', (await a.api('GET', '/lost.html', '', false)).startsWith('HTTP/1.1 404'));
  await a.commit();
  check('the same change can be committed when the browser stores again', /Done: HTTP 200/.test((await a.see()).notice) && !(await a.see()).fault && await a.reg(288) === generation + 1 && (await a.api('GET', '/lost.html', '', false)).includes('never stored'), await a.see());

  // The reserved record versions are used up: the disk gets a new volume, but nobody has committed anything.
  await a.put('/draft.html', 'draft');
  const old = await a.stored(), counted = await a.reg(200);
  await a.run(`const [p] = span(state); new DataView(ex.memory.buffer).setBigUint64(p + 88 + 312, ex.os_reg(state, 944n), true)`);
  await a.send({ do: 'kv', key: 'k', value: 'v', ver: '' });
  check('reserving versions stores a disk without a commit', /Done: HTTP 200/.test((await a.see()).notice) && (await a.stored()).disk !== old.disk && await a.reg(200) === counted && /not live yet/.test(await a.run(`return document.querySelector('.state.dirty')?.textContent`)), await a.see());
  check('and the drafts are not in it', await a.reload() && !(await a.see()).files.includes('/draft.html') && await a.reg(112) === 0 && await a.reg(24) === 3 && await a.reg(32) === 1, await a.see());

  // Drafts of an agent: the console shows whose they are, and the owner can publish or drop them.
  const tool = async (name, args, token) => JSON.parse(JSON.parse((await a.api('POST', '/mcp', JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name: 'adamant_' + name, arguments: args } }), token ?? true)).split('\r\n\r\n')[1]).result.content[0].text);
  const seal = (await tool('factotum', { op: 'mint_cap', ns_mask: 1, rights: 3 })).token, agent = parseInt(seal.slice(20, 28), 16);
  for (const n of [1, 2]) await tool('put_file', { path: `/agent-${n}.html`, content: `<p>agent ${n}` }, seal);
  await a.put('/mine.html', 'mine');
  const buttons = () => a.run(`return [...document.querySelectorAll('tr.other form')].map(f => new URLSearchParams(new FormData(f, f.querySelector('button'))).toString())`);
  const shown = (await buttons()).map(q => Object.fromEntries(new URLSearchParams(q)));
  check('the console shows the drafts of an agent with what the owner can do', same(shown, [1, 2].flatMap(n => [{ do: 'theirs', of: `${agent}` }, { do: 'drop', of: `${agent}/agent-${n}.html` }])), shown);
  await a.send(shown[1]);
  const dropped = await tool('list_files', { source: 'staged' });
  check('the owner drops one draft of an agent', /Done: HTTP 200/.test((await a.see()).notice) && dropped.count === 2 && !dropped.files.some(f => f.path === '/agent-1.html'), [shown, await a.see(), dropped]);
  await a.send(shown[2]);
  const left = await tool('list_files', { source: 'staged' });
  check('and publishes the others, but not its own', /Done: HTTP 200/.test((await a.see()).notice) && left.count === 1 && left.files[0].path === '/mine.html' && (await a.api('GET', '/agent-2.html', '', false)).includes('agent 2') && (await a.api('GET', '/mine.html', '', false)).startsWith('HTTP/1.1 404'), [await a.see(), left]);
  await a.commit();

  // Two tabs share one stored machine.
  const b = await tab(a.browserContextId);
  check('a second tab starts the same machine', await b.load() && (await b.see()).files.includes('/lost.html'));
  await b.put('/from-b.html', 'b'); await b.commit();
  const byB = await a.stored();
  await a.put('/from-a.html', 'a'); await a.commit();
  const late = await a.see();
  check('a commit on top of an older disk is refused instead of undoing the other tab', /507/.test(late.notice) && /another tab/.test(late.fault) && same(await a.stored(), byB), late);
  check('after a reload the tab has the commit of the other one', await a.reload() && (await a.see()).files.includes('/from-b.html') && !(await a.see()).files.includes('/from-a.html'));
  await b.close();

  // Power.
  await a.press('Shut down');
  check('shutting down stops the machine', await a.until(`document.querySelector('main.off')`) && await a.run('return state === null'));
  await a.press('Power on');
  check('it starts again from the disk', await a.until(`document.querySelector('#os header')`) && (await a.see()).files.includes('/from-b.html'));
  await a.put('/staged.html', 'x');
  await a.run(breakers['put throws']);
  const kept = await a.stored(), epoch = await a.run('return started'); await a.press('Reboot'); await a.press('Shut down');
  check('power commits first: when that cannot be stored the machine keeps running', /Refused: HTTP 507/.test((await a.see()).notice) && await a.run('return state !== null && started') === epoch && same(await a.stored(), kept), await a.see());
  await a.run('mend()'); await a.press('Reboot');
  check('a reboot commits what was staged and starts again', await a.until(`started !== ${epoch} && document.querySelector('.panel')?.textContent.includes('/staged.html')`) && (await a.stored()).disk !== kept.disk, await a.see());

  // A token that somebody changed is typed in once and then kept.
  const fresh = 'f'.repeat(16) + '0123456789abcdef';
  const rot = await a.api('POST', '/_adamant/config', JSON.stringify({ rotate_token: fresh, rotate_token_confirm: fresh }));
  await a.commit();
  check('after a rotation the old token of the console is refused', rot.startsWith('HTTP/1.1 200') && /Refused: HTTP 40[13]/.test((await a.see()).notice), [rot.slice(0, 200), await a.see()]);
  await a.press('MCP');
  await a.run(`document.querySelector('#mt').value = '${fresh}'; [...document.querySelectorAll('button')].find(b => b.textContent === 'Send to /mcp').click(); await turn(() => {})`);
  await a.commit();
  check('the new one works in the console, also after a reload', /Done: HTTP 200/.test((await a.see()).notice) && await a.reload() && (await a.commit(), /Done: HTTP 200/.test((await a.see()).notice)), await a.see());
  const good = await a.stored();
  if (out) fs.writeFileSync(out, JSON.stringify({ disk: good.disk, nvram: good.nvram, image: await a.run('return hex(image)') }));

  // A disk that is not what this machine wrote last.
  const cases = [
    ['a changed disk', `const v = new DataView(d.buffer); let at = 52; for (let i = 0; i < 11; i++) { const n = v.getUint32(8 + 4 * i, true); if (i < 2 && n) d[at + 100] ^= 1; at += n }`, /its seal is wrong/],
    ['a disk under another root key', 'n[3] ^= 1', /its seal is wrong/],
    ['a disk older than the last commit', 'new DataView(n.buffer).setBigUint64(32, 999n, true)', /not the one that this browser committed last/],
    ['another disk with the number of the last commit', 'n[50] ^= 1', /not the one that this browser committed last/],
    ['a disk of the first format', `d.set(new TextEncoder().encode('ADMNTDSK')); n = undefined`, /a format that this version does not read/],
  ];
  for (const [name, js, why] of cases) {
    await a.change(js.replace('n = undefined', ''));
    if (js.includes('n = undefined')) await a.run(`await save({ nvram: undefined, token: undefined })`);
    const damaged = await a.stored();
    const up = await a.reload(), s = await a.see();
    check(`${name} is refused with the reason`, up && why.test(s.refused) && await a.reg(24) === 0, s);
    await a.put('/x.html', 'x'); await a.commit();
    const api = await a.api('POST', '/_adamant/commit', '', false);
    check(`${name}: nobody can commit, and what is stored stays as it is`, /Refused/.test((await a.see()).notice) && /^HTTP\/1.1 (401|403|5)/.test(api) && same(await a.stored(), damaged), [await a.see(), api.slice(0, 100)]);
    await a.press('Start fresh, keep the old disk aside');
    check(`${name}: a fresh start keeps the old disk aside`, await a.until(`!document.querySelector('.refused') && document.querySelector('#os header')`) && await a.reg(24) === 3 && !(await a.see()).files.includes('/from-b.html') &&
      await a.run(`const k = Object.keys(kept).filter(k => k.startsWith('old.')).sort().pop(); return hex((await load(k)).disk)`) === damaged.disk, await a.keys());
    if (cases.at(-1)[0] !== name) await a.run(`await save({ disk: Uint8Array.from('${good.disk}'.match(/../g), x => parseInt(x, 16)), nvram: Uint8Array.from('${good.nvram}'.match(/../g), x => parseInt(x, 16)), token: '${good.token}' })`);
  }

  await a.put('/erase-me.html', 'x'); await a.commit(); await a.press('Boot log');
  const owned = await a.stored(); await a.press('Erase disk');
  check('erasing starts a new machine with new keys', await a.until(`token && token !== '${owned.token}'`) && (await a.stored()).nvram.slice(0, 64) !== owned.nvram.slice(0, 64) && !(await a.see()).files.includes('/erase-me.html'), await a.see());

  // Browsers that store nothing.
  const c = await tab(null, `indexedDB.open = () => { throw new DOMException('blocked', 'SecurityError') }`);
  check('without IndexedDB the machine runs in memory and says so', await c.load() && /blocks storage/.test((await c.see()).fault) && await c.reg(32) === 0 && await c.reg(24) === 3, await c.see());
  await c.put('/m.html', 'x');
  const volatile = await c.api('POST', '/_adamant/commit');
  check('its commits are reported as not durable', volatile.startsWith('HTTP/1.1 200') && /"durable":false/.test(volatile), volatile.slice(0, 400));
  const d = await tab(null, `IDBObjectStore.prototype.put = () => { throw new DOMException('quota', 'QuotaExceededError') }`);
  check('a browser that refuses the first save gets a machine in memory', await d.load() && await d.until(`ex && state !== null && db === null`) && /refuses to store/.test((await d.see()).fault) && await d.reg(32) === 0 && await d.reg(24) === 3, await d.see());

  check('no page errors in the whole run', problems.length === 0, problems);
});
