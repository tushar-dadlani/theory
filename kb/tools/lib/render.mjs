// Build-time renderers: Lean via Shiki (inline styles, light+dark), math via KaTeX (static HTML).
import { createHighlighter } from 'shiki';
import katex from 'katex';

let hl;
export async function initRender() {
  hl = await createHighlighter({ themes: ['github-light', 'github-dark'], langs: ['lean4'] });
}

export const esc = (s) => String(s ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

/** Lean code → <pre> with both themes; CSS (or the mail client's dark mode query) picks one. */
export function lean(code, { inlineDarkSwap = true } = {}) {
  const tidy = String(code).replace(/TDLean\./g, '');
  return hl.codeToHtml(tidy, {
    lang: 'lean4',
    themes: { light: 'github-light', dark: 'github-dark' },
    defaultColor: inlineDarkSwap ? 'light' : 'light',
  });
}

export function tex(src, display = false) {
  try {
    return katex.renderToString(src, { displayMode: display, throwOnError: false, output: 'html' });
  } catch {
    return esc(src);
  }
}

/** `code` spans in prose → <code>; **bold** → <strong>. Enough markdown for record bodies. */
export function inlineMd(s) {
  return esc(s)
    .replace(/`([^`]+)`/g, '<code>$1</code>')
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
}
export function paraMd(s) {
  return String(s).trim().split(/\n\s*\n/).map((p) => `<p>${inlineMd(p.replace(/\n/g, ' '))}</p>`).join('\n');
}

const TRUST = {
  'kernel-checked': ['✓', 'kernel-checked', 'good'],
  sorry: ['✕', 'sorry', 'critical'],
  'extra-axioms': ['!', 'extra axioms', 'warning'],
  evidence: ['≈', 'evidence', 'serious'],
  error: ['✕', 'error', 'critical'],
  open: ['○', 'open', 'muted'],
};
/** Trust badge: icon + label + status colour; never colour alone. */
export function trustBadge(t) {
  const [i, l, c] = TRUST[t] || ['?', t, 'critical'];
  return `<span class="badge trust-${c}"><span aria-hidden="true">${i}</span> ${esc(l)}</span>`;
}
export function statusBadge(s) {
  const icon = { exact: '═', cond: '╌', 'one-way': '→' }[s] || '';
  return `<span class="badge status status-${s}" title="bridge status: ${s}"><span aria-hidden="true">${icon}</span> ${esc(s)}</span>`;
}
export const sampleBadge = () => `<span class="badge sample" title="Illustrative: not produced by a factory run">SAMPLE</span>`;
