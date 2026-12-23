// Headless Chrome for the page tests (CHROME=path to override). `visitor` opens tabs; one browser context has one storage.
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

export const wait = ms => new Promise(r => setTimeout(r, ms));
export const count = { passed: 0, failed: 0 };
export const check = (name, ok, seen) => {
  count[ok ? 'passed' : 'failed']++;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${name}${ok ? '' : '  saw: ' + JSON.stringify(seen)?.slice(0, 500)}`);
};

// Runs body({ visitor, problems }) and always ends the browser and removes its profile.
export async function chrome(base, seconds, body) {
  const program = process.env.CHROME ?? '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
  const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'adamant-page-'));
  const proc = spawn(program, ['--headless=new', '--no-first-run', `--user-data-dir=${profile}`, '--window-size=1440,900', '--remote-debugging-port=0', 'about:blank'], { stdio: 'ignore' });
  const gone = new Promise(r => proc.on('exit', r));
  const limit = setTimeout(() => { console.log(`FAIL the tests did not finish in ${seconds} seconds`); proc.kill('SIGKILL'); process.exit(1); }, seconds * 1000);
  try {
    let port; for (let i = 0; i < 200 && !port; i++) { await wait(150); try { port = fs.readFileSync(path.join(profile, 'DevToolsActivePort'), 'utf8').split('\n')[0]; } catch {} }
    const cdp = new WebSocket((await (await fetch(`http://127.0.0.1:${port}/json/version`)).json()).webSocketDebuggerUrl);
    await new Promise(r => cdp.onopen = r);
    let n = 0; const pending = {}, problems = [];
    const send = (method, params = {}, sessionId) => new Promise(r => { pending[++n] = r; cdp.send(JSON.stringify({ id: n, method, params, sessionId })); });
    cdp.onmessage = m => {
      const d = JSON.parse(m.data);
      if (d.id) pending[d.id]?.(d.result ?? d.error);
      else if (d.method === 'Page.javascriptDialogOpening') send('Page.handleJavaScriptDialog', { accept: true }, d.sessionId);
      else if (d.method === 'Runtime.exceptionThrown' || d.method === 'Log.entryAdded' && d.params.entry.level === 'error') problems.push(JSON.stringify(d.params).slice(0, 400));
    };
    // `before` runs in the page before its own scripts.
    async function visitor(browserContextId, before) {
      browserContextId ??= (await send('Target.createBrowserContext')).browserContextId;
      const { targetId } = await send('Target.createTarget', { url: 'about:blank', browserContextId });
      const { sessionId } = await send('Target.attachToTarget', { targetId, flatten: true });
      for (const d of ['Runtime', 'Log', 'Page']) await send(d + '.enable', {}, sessionId);
      if (before) await send('Page.addScriptToEvaluateOnNewDocument', { source: before }, sessionId);
      const v = { browserContextId };
      v.run = async e => { const r = await send('Runtime.evaluate', { expression: `(async()=>{${e}})()`, awaitPromise: true, returnByValue: true }, sessionId); return r.result?.value ?? r.exceptionDetails; };
      v.until = async (e, ms = 20000) => { for (const t = Date.now(); Date.now() - t < ms; await wait(50)) if (await v.run(`return !!(${e})`) === true) return true; return false; };
      v.load = async (url = base) => { await send('Page.navigate', { url }, sessionId); return v.until(`document.querySelector('#os header')`); };
      v.reload = async () => { await v.run('window.old = 1'); await send('Page.reload', {}, sessionId); return v.until(`!window.old && document.querySelector('#os header')`); };
      v.shot = async () => (await send('Page.captureScreenshot', {}, sessionId)).data;   // PNG, base64
      v.close = () => send('Target.closeTarget', { targetId });
      v.press = t => v.run(`const b = [...document.querySelectorAll('button')].find(b => b.textContent.trim() === ${JSON.stringify(t)}); b?.click(); await new Promise(r => setTimeout(r, 150)); return !!b`);
      return v;
    }
    await body({ visitor, problems });
  } finally {
    clearTimeout(limit);
    proc.kill();
    await gone;
    fs.rmSync(profile, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
  }
  console.log(`${count.passed} passed, ${count.failed} failed`);
  process.exitCode = count.failed ? 1 : 0;
}
