// A small, safe evaluator for integer arithmetic, used to check every number the editor prints in a
// worked example or puzzle. Exact (BigInt); no variables except those bound by sum/prod; no eval.
//   evaluate("sum(k, 1, 7, k^6) % 7")  → 6n
// Grammar: expr := term (('+'|'-') term)* ; term := power (('*'|'/'|'%'|'mod') power)* ;
//          power := unary ('^' power)? ; unary := '-' unary | primary ;
//          primary := integer | name | name '(' args ')' | '(' expr ')'
// Functions: gcd lcm min max abs fact binom phi isPrime divides(a,b) eq(a,b) lt(a,b) (the last four → 1/0) sum prod.

const LIMIT_STEPS = 200000;
const LIMIT_DIGITS = 2000;

export class EvalError extends Error {}

function tokenize(src) {
  const toks = [];
  const re = /\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_]*)|(\*\*|[-+*/%^(),]))/y;
  let i = 0;
  while (i < src.length) {
    if (/\s/.test(src[i])) { i++; continue; }
    re.lastIndex = i;
    const m = re.exec(src);
    if (!m) throw new EvalError(`cannot read "${src.slice(i, i + 10)}"`);
    toks.push(m[1] ? { t: 'num', v: BigInt(m[1]) } : m[2] ? { t: 'name', v: m[2] } : { t: 'op', v: m[3] === '**' ? '^' : m[3] });
    i = re.lastIndex;
  }
  return toks;
}

const isPrime = (n) => {
  if (n < 2n) return false;
  if (n % 2n === 0n) return n === 2n;
  for (let d = 3n; d * d <= n; d += 2n) if (n % d === 0n) return false;
  return true;
};
const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
const mod = (a, b) => { if (b === 0n) throw new EvalError('mod by zero'); const r = a % b; return r < 0n ? r + (b < 0n ? -b : b) : r; };

export function evaluate(src) {
  const toks = tokenize(String(src));
  let p = 0, steps = 0;
  const env = [];
  const peek = () => toks[p];
  const eat = (v) => { const t = toks[p]; if (!t || (v && t.v !== v)) throw new EvalError(`expected ${v || 'more input'}`); p++; return t; };
  const tick = () => { if (++steps > LIMIT_STEPS) throw new EvalError('too much work'); };
  const guard = (x) => { if (x.toString().length > LIMIT_DIGITS) throw new EvalError('number too large'); return x; };

  // Parse to closures so sum/prod can re-evaluate their body.
  function expr() {
    let f = term();
    while (peek()?.t === 'op' && (peek().v === '+' || peek().v === '-')) {
      const op = eat().v, g = term(), a = f;
      f = op === '+' ? () => guard(a() + g()) : () => a() - g();
    }
    return f;
  }
  function term() {
    let f = power();
    while (peek() && ((peek().t === 'op' && '*/%'.includes(peek().v)) || (peek().t === 'name' && peek().v === 'mod'))) {
      const op = eat().v, g = power(), a = f;
      if (op === '*') f = () => guard(a() * g());
      else if (op === '/') f = () => { const x = a(), y = g(); if (y === 0n || x % y !== 0n) throw new EvalError(`${x}/${y} is not a whole number`); return x / y; };
      else f = () => mod(a(), g());
    }
    return f;
  }
  function power() {
    const b = unary();
    if (peek()?.t === 'op' && peek().v === '^') {
      eat();
      const e = power();
      return () => { const x = b(), y = e(); if (y < 0n) throw new EvalError('negative exponent'); if (y > 100000n) throw new EvalError('exponent too large'); return guard(x ** y); };
    }
    return b;
  }
  function unary() {
    if (peek()?.t === 'op' && peek().v === '-') { eat(); const f = unary(); return () => -f(); }
    return primary();
  }
  function primary() {
    const t = eat();
    if (t.t === 'num') return () => t.v;
    if (t.t === 'op' && t.v === '(') { const f = expr(); eat(')'); return f; }
    if (t.t !== 'name') throw new EvalError(`unexpected "${t.v}"`);
    if (peek()?.v !== '(') {
      return () => { for (let i = env.length - 1; i >= 0; i--) if (env[i][0] === t.v) return env[i][1]; throw new EvalError(`unknown name "${t.v}"`); };
    }
    eat('(');
    if (t.v === 'sum' || t.v === 'prod') {
      const v = eat().v; eat(',');
      const lo = expr(); eat(','); const hi = expr(); eat(',');
      const body = expr(); eat(')');
      return () => {
        let acc = t.v === 'sum' ? 0n : 1n;
        const a = lo(), b = hi();
        if (b - a > 100000n) throw new EvalError('range too long');
        for (let k = a; k <= b; k++) { tick(); env.push([v, k]); try { acc = guard(t.v === 'sum' ? acc + body() : acc * body()); } finally { env.pop(); } }
        return acc;
      };
    }
    const args = [];
    if (peek()?.v !== ')') { args.push(expr()); while (peek()?.v === ',') { eat(','); args.push(expr()); } }
    eat(')');
    const fn = {
      gcd: (a, b) => gcd(a, b),
      lcm: (a, b) => (a === 0n || b === 0n ? 0n : (a * b < 0n ? -a * b : a * b) / gcd(a, b)),
      min: (...xs) => xs.reduce((m, x) => (x < m ? x : m)),
      max: (...xs) => xs.reduce((m, x) => (x > m ? x : m)),
      abs: (a) => (a < 0n ? -a : a),
      fact: (n) => { if (n < 0n || n > 1000n) throw new EvalError('fact range'); let r = 1n; for (let k = 2n; k <= n; k++) r *= k; return r; },
      binom: (n, k) => { if (k < 0n || k > n) return 0n; let r = 1n; for (let i = 1n; i <= k; i++) { tick(); r = (r * (n - k + i)) / i; } return r; },
      phi: (n) => { let c = 0n; for (let k = 1n; k <= n; k++) { tick(); if (gcd(k, n) === 1n) c++; } return c; },
      isPrime: (n) => (isPrime(n) ? 1n : 0n),
      divides: (a, b) => (a !== 0n && b % a === 0n ? 1n : 0n),
      eq: (a, b) => (a === b ? 1n : 0n),
      lt: (a, b) => (a < b ? 1n : 0n),
    }[t.v];
    if (!fn) throw new EvalError(`unknown function "${t.v}"`);
    return () => fn(...args.map((g) => g()));
  }

  const f = expr();
  if (p !== toks.length) throw new EvalError(`unexpected "${toks[p].v}"`);
  return f();
}

/** Check {expression, expected} pairs; returns a list of problems (empty when all hold). */
export function checkComputations(checks, where) {
  const problems = [];
  for (const c of checks || []) {
    try {
      const v = evaluate(c.expression);
      if (String(v) !== String(c.expected).trim()) problems.push(`${where}: ${c.expression} = ${v}, not ${c.expected}`);
    } catch (e) {
      problems.push(`${where}: cannot evaluate "${c.expression}": ${e.message}`);
    }
  }
  return problems;
}
