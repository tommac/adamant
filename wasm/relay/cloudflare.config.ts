import { bindings, defineConfig, exports } from 'cf/config';
import * as entrypoint from './src/index.js' with { type: 'cf-worker' };

export default defineConfig({
  worker: {
    name: 'adamant-os',
    entrypoint,
    compatibilityDate: '2026-12-01',
    domains: ['adamant-wasm.baifai.dev'],
    workersDev: false,
    previewUrls: false,
    observability: { enabled: false },
    env: {
      // Per visitor address: page connections and MCP requests together.
      LIMIT: bindings.rateLimit({ namespace: '7301', simple: { limit: 240, period: 60 } }),
    },
    exports: { Tab: exports.durableObject({ storage: 'sqlite' }) },
  },
});
