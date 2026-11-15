#!/usr/bin/env python3
"""W758: tile covers -- kernel-checked instances of the band bound of a box of the RH target
(TDLean.Constructive.CxRHTile, on top of the W757 tile evaluator CxZetaTile / gentile.py).

usage:
  genband.py N [--out DIR] [--KB k] [--pole zeta --pole-depth d] [--check]
      the band bound `Cx.BandBound N N KB` of box N and the test `rhTest N K = true`, K >= 3*modKbox KB + 2:
      an adaptive quadtree of tiles for G(s) = (s-1) zeta(s) on [s1, 5/4] x [0, N + 4 - s1], s1 = 1/2 + 2^-j the
      largest such value <= 1/2 + 1/(2N+2). A tile that fails its lower bound is cut in four (or its
      Euler-Maclaurin cut N0 is raised when the error term, not the width, is the obstacle).
      --pole zeta : the cells of the quadtree that contain s = 1 are cut down to side <= 2^-d, their siblings are
                    certified as tiles for zeta itself (`Cx.ztLow`) and converted by |G| >= |s-1| |zeta| / 2
                    (`Cx.bt_leafZG`); the last cell containing s = 1 is a G tile. The plain mode needs none of
                    this (one G tile may contain s = 1); the flag exists to measure the quadtree toward the pole.
  genband.py --zpole D [--out DIR] [--check]
      the quadtree of zeta tiles toward the pole alone: a lower bound for |zeta(s)| on
      [7/8, 9/8] x [0, 1/8] minus the hole [1 - 2^-D, 1 + 2^-D] x [0, 2^-D]; one module per level (6 tiles).

  --out DIR   : where the modules are written (default lean/.lake/gen/band, NOT the source tree)
  --KB k      : the bound index, all tile bounds are >= 1/(k+1) (default: ceil(1.6/m) - 1 with m a floating
                estimate of min |G| on the region, at least 1; 15 with --pole zeta, whose conversion loses a
                factor: the converted bound of a zeta tile at distance rho from 1 is q_zeta * rho / 2)
  --check     : kernel-check the modules one at a time (compile lock, optional FULLBUILD wait and memory watchdog
                from THEORY_LOCK / THEORY_FULLBUILD / THEORY_WATCH, see lib/paths.py) into a
                scratch root DIR/.chk (the imports of the generated modules are rewritten to that root; the
                files in DIR keep their final names TDLean.Constructive.<module>), and print the cost; a tile
                module that was checked before and is unchanged is not checked again. The cost (seconds and
                peak resident memory per Lean process) is written to DIR/<base>_cost.json
  --batch c   : cost budget of one tile module, in units (N0+2)*(K+1) summed over its tiles (default 4000)

Output: tile modules `<base>T<i>.lean` (import only CxZetaTile; per tile: the data, one `decide +kernel` per term,
one per tile check) and the assembly module `<base>.lean` (imports them and CxRHTile; the tree `Cx.BT`, one
structural lemma per node, the headline theorems; --check appends `#print axioms` to its scratch copy).
Install order: the tile modules in any order, then the assembly module.

Lean is run (a) to evaluate the tile data (`#eval`, not the kernel) in rounds while the tree is refined, and
(b) with --check for the kernel check. Nothing is evaluated in the kernel beyond the per-term and per-tile checks;
the constants `pfxKA`, `etaB` stay symbolic (the radius excluded in `BandBound` is only computed here, in
Python, for the report). The plain cover has no hole: one G tile contains s = 1, so nothing is refined toward
the pole; what forces refinement is a zero of zeta near the left edge (from N = 10 on, the zero at 14.13...).
Nothing here proves RH: an instance is one box of bounded height."""
import sys, math, os, subprocess, argparse, json, time, fcntl, re
from fractions import Fraction as F
from decimal import Decimal, getcontext
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gentile import rdn, rup, dec2frac, qlit, PI, HDR, FTR
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
import paths
getcontext().prec = 60

REPO = os.environ.get('GENBAND_REPO', paths.LEAN_DIR)
LOCK = paths.LOCK      # machine-local build orchestration: see lib/paths.py (THEORY_LOCK, THEORY_FULLBUILD,
FULL = paths.FULL      # THEORY_WATCH); without them a lock in lean/.lake, no full-build wait, no watchdog
WATCH = paths.WATCH
_env = None

def lean_env():
    global _env
    if _env is None:
        e = dict(os.environ); e['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + e.get('PATH', '')
        o = subprocess.run(['lake', 'env', 'env', '-0'], cwd=REPO, capture_output=True, env=e).stdout.decode()
        _env = dict(kv.split('=', 1) for kv in o.split('\0') if '=' in kv)
    return dict(_env)

def run_lean(src, olean=None, chk=None, timeout=3000):
    """One Lean process on `src` under the compile lock and the memory watchdog.
    Returns (output, seconds, peak RSS in GB, exit code)."""
    while FULL and os.path.exists(FULL): time.sleep(30)
    env = lean_env()
    if chk: env['LEAN_PATH'] = chk + ':' + env['LEAN_PATH']
    cmd = ['lean'] + (['-R', chk] if chk else []) + [src] + (['-o', olean] if olean else [])
    os.makedirs(os.path.dirname(LOCK), exist_ok=True)
    with open(LOCK, 'a') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        w = subprocess.Popen([WATCH]) if WATCH and os.path.exists(WATCH) else None
        t = time.time()
        with open(src + '.log', 'w') as lg:
            p = subprocess.Popen(cmd, cwd=REPO, env=env, stdout=lg, stderr=subprocess.STDOUT)
            while True:
                pid, st, ru = os.wait4(p.pid, os.WNOHANG)
                if pid: break
                if time.time() - t > timeout: p.kill()
                time.sleep(0.2)
            p.returncode = os.waitstatus_to_exitcode(st)
        dt = time.time() - t
        if w: w.kill(); w.wait()
        fcntl.flock(lk, fcntl.LOCK_UN)
    return open(src + '.log').read(), dt, ru.ru_maxrss / 1048576, p.returncode

# ---------------------------------------------------------------------------------------------------------------
# floating zeta (only to choose KB and to report; nothing is proved from it)

def zeta_f(s):
    N = int(25 + abs(s.imag))
    z = sum(k ** (-s) for k in range(1, N))
    return z + N ** (1 - s) / (s - 1) + N ** (-s) / 2 + s * N ** (-s - 1) / 12 - s * (s + 1) * (s + 2) * N ** (-s - 3) / 720

def G_f(s):
    return 1.0 + 0j if abs(s - 1) < 1e-9 else (s - 1) * zeta_f(s)

def n1(z): return abs(z.real) + abs(z.imag)

def etaB_levels(n):
    """log2 of 4*(2*etaB 1 (n+4)) + 4 (the reciprocal of the radius excluded in BandBound n n), in Python."""
    def tm(q, k):
        r = F(1)
        for i in range(k): r = r * q * F(1, i + 1)
        return r
    def tay(q, K): return sum(tm(q, k) for k in range(K + 1))
    def ceilQ(a): return abs(a.numerator) // a.denominator + 1
    def Cbd(M): return ceilQ(tay(F(M), 2 * M) + tm(F(M), 2 * M))
    def Kb(S): return 1 + (Cbd(S + 1) + 2) * (S + 1)
    def etaB(j, S): return 2 * Kb(S) + 2 * Kb(S) * (j + 1) + 2
    v = 4 * (2 * etaB(1, n + 4)) + 4
    return v, math.log2(v)

# ---------------------------------------------------------------------------------------------------------------
# one tile (the data of gentile.py)

def low(q):
    """A dyadic rational with 8 significant bits just below q (0 if q <= 0)."""
    if q <= 0: return F(0)
    e = math.floor(math.log2(float(q))) - 8
    return F(math.floor(q * F(2) ** (-e))) * F(2) ** e

class Tile:
    def __init__(self, nm, s1, s2, t1, t2, N0=None, K=None, rtol=0.02):
        self.nm, self.s1, self.s2, self.t1, self.t2 = nm, F(s1), F(s2), F(t1), F(t2)
        s1, s2, t1, t2 = self.s1, self.s2, self.t1, self.t2
        assert 0 <= s1 < s2 and 0 <= t1 < t2
        self.c1 = c1 = (s1 + s2) / 2; self.c2 = c2 = (t1 + t2) / 2
        self.S = S = max(1, math.ceil(s2 + t2))
        self.N0 = N0 = N0 if N0 is not None else max(S, 3 * math.ceil(t2) + 3, 4)
        assert N0 >= S
        qpiU2 = F(1570796326794896620, 10**18); qpiL2 = F(1570796326794896619, 10**18)
        tpU = 4 * qpiU2; tpL = 4 * qpiL2
        eps = F(1, 10**15); epsp = F(1, 10**14)
        rows = []
        for n in range(N0 + 2):
            if n == 0: l = Decimal(0); l1 = F(0); l2 = rup(eps)
            else:
                l = Decimal(n + 1).ln(); lf = dec2frac(l); l1 = rdn(lf - eps); l2 = rup(lf + eps)
            k = math.floor(c2 * dec2frac(l) / dec2frac(2 * PI))
            if c2 * l1 - k * tpU < 0: k -= 1
            k = max(k, 0)
            y1 = c2 * l1 - k * tpU; y2 = c2 * l2 - k * tpL
            assert 0 <= y1 <= y2 <= 7, (n, float(y1), float(y2))
            pw = dec2frac((-l * Decimal(c1.numerator) / Decimal(c1.denominator)).exp())
            rows.append((l1, l2, k, rdn(pw * (1 - epsp)), rup(pw * (1 + epsp))))
        self.rows = rows
        l2top = rows[N0 + 1][1]
        dd = (s2 - s1) / 2 + (t2 - t1) / 2
        x = dd * l2top
        m = max(0, -math.floor(math.log2(float(x)))) + 8
        self.xm = xm = F(-math.floor(-x * 2**m), 2**m)
        hs = sum(2 * (n + 1) ** (-float(c1)) for n in range(N0 + 2)) * (abs(float(s2) - 1) + float(t2) + 1) + (N0 + 2)
        if K is None:
            tol = rtol * float(dd) * (1 + abs(float(c1) - 1) + float(c2))
            K = 1
            while hs * float(xm) ** (K + 1) / math.factorial(K + 1) * math.exp(float(xm)) > tol and K < 40: K += 1
        self.K = K
        self.R = None; self.bs = None; self.hl = None; self.kind = None; self.q = None

    @property
    def cost(self): return (self.N0 + 2) * (self.K + 1)
    @property
    def args(self): nm = self.nm; return f"sa{nm} sb{nm} ta{nm} tb{nm} zt{nm}"
    def rect(self): return (self.s1, self.s2, self.t1, self.t2)

    def pre(self):
        nm = self.nm
        return (f"abbrev sa{nm} : Q := {qlit(self.s1)}\nabbrev sb{nm} : Q := {qlit(self.s2)}\n"
                f"abbrev ta{nm} : Q := {qlit(self.t1)}\nabbrev tb{nm} : Q := {qlit(self.t2)}\n"
                f"abbrev ca{nm} : Q := {qlit(self.c1)}\nabbrev cb{nm} : Q := {qlit(self.c2)}\n\n"
                f"def ds{nm} : List TD := [\n"
                + ",\n".join(f"  ⟨{qlit(l1)}, {qlit(l2)}, {k}, {qlit(p1)}, {qlit(p2)}⟩" for (l1, l2, k, p1, p2) in self.rows)
                + "]\n")

    def eval_text(self):
        nm, N0, K, S = self.nm, self.N0, self.K, self.S
        show = "(fun b : ZBox => s!\"{b.1.1.num} {b.1.1.den} {b.1.2.num} {b.1.2.den} {b.2.1.num} {b.2.1.den} {b.2.2.num} {b.2.2.den}\")"
        showq = "(fun q : Q => s!\"{q.num} {q.den}\")"
        a = self.args
        return (self.pre()
            + f"def bs{nm} : List ZBox := (List.range {N0+2}).map fun n => tdBox cb{nm} (ds{nm}.getD n td0)\n"
            + f"def zd{nm} : ZD := ⟨{N0}, {S}, 1, ((0 : Q), (0 : Q)), ds{nm}, bs{nm}⟩\n"
            + f"def rndB{nm} (b : ZBox) : ZBox := ((rdn PRC b.1.1, rup PRC b.1.2), (rdn PRC b.2.1, rup PRC b.2.2))\n"
            + f"def tkRow{nm} (n : Nat) : List ZBox := (List.range {K+1}).map fun k => tkB zd{nm} n k\n"
            + f"def hs{nm} : List (List ZBox) := ((List.range {N0+1}).foldl (fun (acc : List (List ZBox) × List ZBox) n =>\n"
            + f"  let r := if n = 0 then (tkRow{nm} 0).map rndB{nm} else List.zipWith zbAdd acc.2 (tkRow{nm} n); (acc.1 ++ [r], r)) ([], [])).1\n"
            + f"def zt{nm} : ZT := ⟨zd{nm}, (ca{nm}, cb{nm}), {K}, {qlit(self.xm)}, hs{nm}⟩\n"
            + f"#eval do\n"
            + f"  bs{nm}.forM fun b => IO.println (\"B {nm} \" ++ {show} b)\n"
            + f"  hs{nm}.forM fun r => r.forM fun b => IO.println (\"H {nm} \" ++ {show} b)\n"
            + f"  IO.println s!\"OKG {nm} {{zgOK3 {a}}}\"\n"
            + f"  IO.println s!\"OKI {nm} {{zbInvOKX (sm1Box3 sa{nm} sb{nm} ta{nm} tb{nm})}}\"\n"
            + f"  IO.println s!\"TERMS {nm} {{(List.range {N0+2}).all (fun n => tchk3 zt{nm} n)}}\"\n"
            + f"  let g := zgBox3 {a}\n"
            + f"  IO.println (\"GBOX {nm} \" ++ {show} g)\n"
            + f"  IO.println (\"ERR {nm} \" ++ {showq} (ztErr {a}))\n"
            + f"  IO.println (\"GLOW {nm} \" ++ {showq} (boxLow g))\n"
            + f"  IO.println (\"ZLOW {nm} \" ++ {showq} (boxLow (zbMul g (zbInvX (sm1Box3 sa{nm} sb{nm} ta{nm} tb{nm})))))\n")

    def absorb(self, lines):
        """Parse the evaluation output of this tile."""
        R = {}; bs = []; hl = []
        for w in lines:
            tag = w[0]; v = w[2:]
            if tag in ('B', 'H'):
                x = [int(u) for u in v]
                (bs if tag == 'B' else hl).append(tuple(F(x[2 * i], x[2 * i + 1]) for i in range(4)))
            elif tag in ('OKG', 'OKI', 'TERMS'): R[tag] = (v[0] == 'true')
            elif tag == 'GBOX': R[tag] = [F(int(v[2*i]), int(v[2*i+1])) for i in range(4)]
            elif tag in ('ERR', 'GLOW', 'ZLOW'): R[tag] = F(int(v[0]), int(v[1]))
        ok = (len(bs) == self.N0 + 2 and len(hl) == (self.N0 + 1) * (self.K + 1)
              and all(k in R for k in ('OKG', 'OKI', 'TERMS', 'GBOX', 'ERR', 'GLOW', 'ZLOW')))
        self.R = R if ok else None; self.bs = bs; self.hl = hl
        return ok

    def final_text(self):
        """The data and the kernel checks of an accepted tile (kind 'G' or 'Z', bound self.q)."""
        nm, N0, K, S = self.nm, self.N0, self.K, self.S
        blit = lambda b: f"(({qlit(b[0])}, {qlit(b[1])}), ({qlit(b[2])}, {qlit(b[3])}))"
        L = [f"/-! ### Tile `{nm}`: `[{self.s1}, {self.s2}] × [{self.t1}, {self.t2}]`, `N₀ = {N0}`, `K = {K}`, "
             f"`{'‖(s−1)ζ(s)‖' if self.kind == 'G' else '‖ζ(s)‖'} ≥ {self.q}` -/\n", self.pre(),
             f"def bs{nm} : List ZBox := [\n" + ",\n".join("  " + blit(b) for b in self.bs) + "]\n",
             "\n".join(f"def hs{nm}_{n} : List ZBox := [" + ", ".join(blit(self.hl[n * (K + 1) + k]) for k in range(K + 1)) + "]"
                       for n in range(N0 + 1))
             + f"\n\ndef hs{nm} : List (List ZBox) := [" + ", ".join(f"hs{nm}_{n}" for n in range(N0 + 1)) + "]\n",
             f"def zd{nm} : ZD := ⟨{N0}, {S}, 1, ((0 : Q), (0 : Q)), ds{nm}, bs{nm}⟩\n\n"
             f"def zt{nm} : ZT := ⟨zd{nm}, (ca{nm}, cb{nm}), {K}, {qlit(self.xm)}, hs{nm}⟩\n",
             "\n".join(f"theorem tc{nm}_{n} : tchk3 zt{nm} {n} = true := by decide +kernel" for n in range(N0 + 2)) + "\n",
             f"theorem tcs{nm} : ZTTerms zt{nm}\n" + "\n".join(f"  | {n}, _ => tc{nm}_{n}" for n in range(N0 + 2))
             + f"\n  | n + {N0+2}, h => absurd (show n + {N0+2} ≤ {N0} + 1 from h) (by omega)\n",
             f"abbrev q{nm} : Q := {qlit(self.q)}\n\n"
             f"theorem {'gl' if self.kind == 'G' else 'zl'}{nm} : {'zgLow' if self.kind == 'G' else 'ztLow'} {self.args} q{nm} = true := by decide +kernel\n"]
        return "\n".join(L)

def qa(x):
    """A rational literal in argument position."""
    l = qlit(x)
    return f"({l})" if l.startswith('dy') else l

def evaluate(tiles, out, tag, chunk=4000):
    """Evaluate the data of the tiles (Lean `#eval`, in chunks of bounded cost). Fills tile.R / bs / hl."""
    groups = [[]]; c = 0
    for t in tiles:
        if groups[-1] and c + t.cost > chunk: groups.append([]); c = 0
        groups[-1].append(t); c += t.cost
    for gi, g in enumerate(groups):
        p = os.path.join(out, f"_eval_{tag}_{gi}.lean")
        open(p, 'w').write(HDR + "\n".join(t.eval_text() for t in g) + FTR)
        o, dt, rss, rc = run_lean(p)
        by = {}
        for l in o.split('\n'):
            w = l.split()
            if len(w) >= 3 and w[0] in ('B', 'H', 'OKG', 'OKI', 'TERMS', 'GBOX', 'ERR', 'GLOW', 'ZLOW'):
                by.setdefault(w[1], []).append(w)
        bad = [t.nm for t in g if not t.absorb(by.get(t.nm, []))]
        print(f"  eval {tag}.{gi}: {len(g)} tiles, {dt:.0f} s, {rss:.2f} GB" + (f"  UNPARSED {bad}" if bad else ""), flush=True)
        if bad: print(o[:2000])
        os.remove(p)

# ---------------------------------------------------------------------------------------------------------------
# the tree

class Node:
    """A rectangle of the partition. kind: 'cell' (to be decided), 'leaf' (tile), 'hole', 'h' / 'v' (split at c)."""
    def __init__(self, nm, s1, s2, t1, t2, mode='G'):
        self.nm, self.s1, self.s2, self.t1, self.t2, self.mode = nm, F(s1), F(s2), F(t1), F(t2), mode
        self.kind = 'cell'; self.c = None; self.l = None; self.r = None; self.tile = None; self.tries = 0; self.N0 = None
    def rect(self): return (self.s1, self.s2, self.t1, self.t2)
    def has_pole(self): return self.s1 <= 1 <= self.s2 and self.t1 <= 0 <= self.t2
    def side(self): return max(self.s2 - self.s1, self.t2 - self.t1)
    def quad(self, modes=None):
        """Cut in four: `vs e (hs m sw se) (hs m nw ne)`. Returns the four cells."""
        m = (self.s1 + self.s2) / 2; e = (self.t1 + self.t2) / 2
        md = modes or {}
        dm = 'G' if self.mode in ('G', 'ZG') else self.mode
        S = Node(self.nm + 's', self.s1, self.s2, self.t1, e); N = Node(self.nm + 'n', self.s1, self.s2, e, self.t2)
        sw = Node(self.nm + 'sw', self.s1, m, self.t1, e, md.get('sw', dm)); se = Node(self.nm + 'se', m, self.s2, self.t1, e, md.get('se', dm))
        nw = Node(self.nm + 'nw', self.s1, m, e, self.t2, md.get('nw', dm)); ne = Node(self.nm + 'ne', m, self.s2, e, self.t2, md.get('ne', dm))
        self.kind, self.c, self.l, self.r = 'v', e, S, N
        S.kind, S.c, S.l, S.r = 'h', m, sw, se
        N.kind, N.c, N.l, N.r = 'h', m, nw, ne
        return [sw, se, nw, ne]
    def leaves(self):
        if self.kind in ('h', 'v'): return self.l.leaves() + self.r.leaves()
        return [self]
    def depth(self):
        return 1 + max(self.l.depth(), self.r.depth()) if self.kind in ('h', 'v') else 0

def rho(s1, s2, t1):
    return (s1 - 1 if s1 >= 1 else (1 - s2 if s2 <= 1 else F(0))) + t1

def refine(cells, q0, out, tag, pole_side=None, qz0=None, max_rounds=14, chunk=4000):
    """Decide every cell: accept its tile, raise N0, or cut in four. Modes:
       'G'  : a G tile with bound >= q0;
       'ZG' : a zeta tile whose converted bound q*rho/2 is >= q0, else as 'G';
       'Z'  : a zeta tile with bound >= qz0;
       'P'  : a cell containing s = 1: cut while its side is > pole_side, then 'G' (if q0) or a hole."""
    pending = list(cells); rnd = 0; log = []
    while pending:
        rnd += 1
        assert rnd <= max_rounds, "too many refinement rounds"
        todo = []; nxt = []
        work = list(pending)
        while work:
            c = work.pop(0)
            if c.mode == 'P':
                if c.side() > pole_side:
                    ch = c.quad()
                    for x in ch: x.mode = 'P' if x.has_pole() else ('ZG' if q0 is not None else 'Z')
                    work += ch
                    continue
                if q0 is None: c.kind = 'hole'; continue
                c.mode = 'G'
            c.tile = Tile(c.nm, *c.rect(), N0=c.N0)
            todo.append(c)
        if todo:
            evaluate([c.tile for c in todo], out, f"{tag}r{rnd}", chunk)
        for c in todo:
            t = c.tile; R = t.R
            if R is None or not (R['OKG'] and R['TERMS']):
                nxt += c.quad(); log.append((c.nm, 'bad')); continue
            qG = low(R['GLOW']); qZ = low(R['ZLOW']) if R['OKI'] else F(0)
            if c.mode == 'Z':
                if qZ >= qz0: c.kind = 'leaf'; t.kind = 'Z'; t.q = qZ; continue
            else:
                r = rho(*c.rect()[:3])
                if c.mode == 'ZG' and r >= 0 and q0 <= F(1, 2) * (qZ * r): c.kind = 'leaf'; t.kind = 'Z'; t.q = qZ; continue
                if qG >= q0: c.kind = 'leaf'; t.kind = 'G'; t.q = qG; continue
            gb = R['GBOX']; gm = abs(float(gb[0] + gb[1]) / 2) + abs(float(gb[2] + gb[3]) / 2)
            if float(R['ERR']) > 0.15 * max(gm, float(q0 or 0)) and c.tries < 2 and c.mode != 'Z':
                c.tries += 1; c.N0 = t.N0 * 3 // 2 + 2; nxt.append(c); log.append((c.nm, f'N0->{c.N0}')); continue
            nxt += c.quad()
        acc = sum(1 for c in todo if c.kind == 'leaf')
        print(f" round {rnd}: {len(todo)} tiles evaluated, {acc} accepted, {len(nxt)} cells pending", flush=True)
        pending = nxt
    return log

# ---------------------------------------------------------------------------------------------------------------
# emission

def emit_tiles(base, leaves, out, budget, doc):
    """The tile modules. Returns [(module, [tiles])]."""
    groups = [[]]; c = 0
    for t in leaves:
        if groups[-1] and c + t.cost > budget: groups.append([]); c = 0
        groups[-1].append(t); c += t.cost
    mods = []
    for i, g in enumerate(groups):
        mod = f"{base}T{i}"
        calls = sum(t.N0 + 3 for t in g)
        head = (f"/-\n  TDLean.Constructive.{mod} -- tile data of {doc} (W758 instance, generated by\n"
                f"  `scripts/genband.py`): {len(g)} tiles, {calls} kernel calls (one per term of each tile, one per tile).\n"
                f"  Each tile is a W757 certificate (`Cx.ZT`) with its term checks (`Cx.ZTTerms`) and one lower-bound check\n"
                f"  (`Cx.zgLow` for `(s − 1) ζ(s)`, `Cx.ztLow` for `ζ(s)`).\n\n  Nothing here uses `Classical.choice`.\n-/\n")
        open(os.path.join(out, mod + '.lean'), 'w').write(head + HDR + "\n" + "\n".join(t.final_text() for t in g) + FTR)
        mods.append((mod, g))
    return mods

class Emit:
    """The tree and its check in the assembly module: one definition and one structural lemma per node."""
    def __init__(self, cover, q0lit, sfx=''):
        self.cover, self.q0, self.sfx = cover, q0lit, sfx   # cover: 'G' or 'Z'
        self.chk = 'bt_chkG' if cover == 'G' else 'bt_chkZ'
        self.L = []
    def rl(self, n): return " ".join(qa(x) for x in n.rect())
    def term(self, n, hole=None):
        """The BT term of a node (leaves inline, inner nodes by name)."""
        if hole and hole(n): return ".hole"
        if n.kind == 'leaf': return f"(.leaf{n.tile.kind} zt{n.nm} q{n.nm})"
        if n.kind == 'hole': return ".hole"
        return f"tr{self.sfx}{n.nm}"
    def go(self, n, hole=None):
        """Emit the subtree of `n`; returns the name of the theorem `chk q0 <term n> rect = true`."""
        nm = n.nm; th = f"tk{self.sfx}{nm}"
        st = f"{self.chk} {self.q0} {self.term(n, hole)} {self.rl(n)} = true"
        if (hole and hole(n)) or n.kind == 'hole':
            self.L.append(f"theorem {th} : {st} := bt_hole{self.cover} _ _ _ _ _")
        elif n.kind == 'leaf':
            t = n.tile
            if self.cover == 'Z':
                assert t.kind == 'Z'
                self.L.append(f"theorem {th} : {st} := bt_leafZ zl{nm} (by decide +kernel) tcs{nm}")
            elif t.kind == 'G':
                self.L.append(f"theorem {th} : {st} := bt_leafG gl{nm} (by decide +kernel) tcs{nm}")
            else:
                self.L.append(f"theorem {th} : {st} := bt_leafZG zl{nm} (by decide +kernel) (by decide +kernel) tcs{nm}")
        else:
            a = self.go(n.l, hole); b = self.go(n.r, hole)
            con = 'hs' if n.kind == 'h' else 'vs'
            self.L.append(f"def tr{self.sfx}{nm} : BT := .{con} {qa(n.c)} {self.term(n.l, hole)} {self.term(n.r, hole)}")
            self.L.append(f"theorem {th} : {st} := bt_{con}{self.cover} {a} {b}")
        return th

AHDR = ("namespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\nset_option Elab.async false\n"
        "set_option linter.style.longLine false\nset_option maxRecDepth 20000\n\n")

def check(out, mods, asm, tiles_of, ax=''):
    """Kernel-check the modules, one Lean process at a time, into the scratch root out/.chk/BandChk.
    `ax`: the `#print axioms` lines, appended to the scratch copy of the assembly module only."""
    chk = os.path.join(out, '.chk'); os.makedirs(os.path.join(chk, 'BandChk'), exist_ok=True)
    names = [m for m, _ in mods] + [asm]
    rows = []; ok = True
    old = {}
    try: old = {r['module']: r for r in json.load(open(os.path.join(out, asm + '_cost.json')))['rows']}
    except Exception: pass
    for m in names:
        s = open(os.path.join(out, m + '.lean')).read()
        for x in names: s = s.replace(f"import TDLean.Constructive.{x}\n", f"import BandChk.{x}\n")
        if m == asm: s += "\n" + ax
        src = os.path.join(chk, 'BandChk', m + '.lean'); ol = os.path.join(chk, 'BandChk', m + '.olean')
        if (m != asm and m in old and old[m]['exit'] == 0 and old[m]['errors'] == 0 and os.path.exists(ol)
                and os.path.exists(src) and open(src).read() == s):
            rows.append(old[m]); print(f"  CHECK {m}: unchanged, checked before ({old[m]['seconds']} s, {old[m]['rss_gb']} GB)", flush=True)
            continue
        if os.path.exists(ol): os.remove(ol)
        open(src, 'w').write(s)
        o, dt, rss, rc = run_lean(src, olean=ol, chk=chk)
        errs = [l for l in o.split('\n') if 'error' in l]
        axl = [l for l in o.split('\n') if 'depends on axioms' in l or 'does not depend' in l]
        rows.append(dict(module=m, seconds=round(dt, 1), rss_gb=round(rss, 2), exit=rc, errors=len(errs),
                         tiles=len(tiles_of.get(m, [])), calls=sum(t.N0 + 3 for t in tiles_of.get(m, []))))
        print(f"  CHECK {m}: exit {rc} errors {len(errs)} {dt:.0f} s peakRSS {rss:.2f} GB", flush=True)
        for l in errs[:10]: print("    ", l)
        for l in axl: print("    ", l)
        if rc != 0 or errs: ok = False; break
    return ok, rows

def summary(rows, leaves, root_depth, extra):
    tot = sum(r['seconds'] for r in rows); pk = max(r['rss_gb'] for r in rows) if rows else 0
    d = dict(tiles=len(leaves), kernel_calls=sum(t.N0 + 3 for t in leaves), depth=root_depth,
             modules=len(rows), wall_seconds=round(tot, 1), peak_rss_gb=pk, rows=rows)
    d.update(extra)
    return d

# ---------------------------------------------------------------------------------------------------------------
# the band of box n

def band(a):
    n = a.n; out = a.out
    # s1 = 1/2 + 2^-j <= 1/2 + 1/(2n+2), the largest such (j >= 1)
    j = 1
    while F(1, 2 ** j) > F(1, 2 * n + 2): j += 1
    s1 = F(1, 2) + F(1, 2 ** j); s2 = F(5, 4); W = s2 - s1; H = n + 4 - s1
    zp = (a.pole == 'zeta'); pre = ('BZ' if zp else 'B') + str(n); base = ('CxBandZ' if zp else 'CxBand') + str(n)
    # floating estimate of the minimum of |G| (1-norm) on the region
    mn = min(n1(G_f(complex(float(s1) + float(W) * i / 48, float(H) * k / (64 * (n + 4))))) for i in range(49) for k in range(64 * (n + 4) + 1))
    KB = a.KB if a.KB is not None else (15 if zp else max(1, math.ceil(1.6 / mn) - 1))
    q0 = F(1, KB + 1)
    ex, lv = etaB_levels(n)
    print(f"band {n}: region [{s1}, {s2}] x [0, {H}], min |G|_1 ~ {mn:.4f} (float), KB = {KB};"
          f" excluded radius 1/{ex} = 2^-{lv:.2f}", flush=True)
    roots = []; i = 0
    while i * W < H:
        r = Node(f"{pre}r{i}", s1, s2, i * W, min((i + 1) * W, H)); roots.append(r); i += 1
    if zp:
        for r in roots:
            if r.has_pole(): r.mode = 'P'
    t0 = time.time()
    log = refine(roots, q0, out, pre, pole_side=F(1, 2 ** a.pole_depth), chunk=a.evalchunk)
    tev = time.time() - t0
    def build(i, k):
        if k - i == 1: return roots[i]
        m = (i + k) // 2
        v = Node(f"{pre}v{i}_{k}", s1, s2, roots[i].t1, roots[k - 1].t2); v.kind = 'v'; v.c = roots[m].t1
        v.l = build(i, m); v.r = build(m, k); return v
    top = build(0, len(roots))
    leaves = [x.tile for x in top.leaves()]
    nz = sum(1 for t in leaves if t.kind == 'Z')
    mods = emit_tiles(base, leaves, out, a.batch, f"the band of box {n}")
    E = Emit('G', f"(invSucc {KB})"); th = E.go(top)
    tr = E.term(top); rl = E.rl(top)
    small = "(by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)"
    minq = min((t.q if t.kind == 'G' else F(1, 2) * t.q * rho(t.s1, t.s2, t.t1)) for t in leaves)
    doc = (f"/-\n  TDLean.Constructive.{base} -- **the band bound of box {n} of the target from a tile cover** (W758 instance,\n"
           f"  generated by `scripts/genband.py`{' --pole zeta' if zp else ''}): `{len(leaves)}` tiles ({nz} of them tiles for `ζ` near `s = 1`, converted by\n"
           f"  `‖G‖ ≥ ½‖s − 1‖‖ζ‖`) on `[{s1}, {s2}] × [0, {top.t2}]`, a tree of depth `{top.depth()}`, every bound `≥ 1/{KB+1}`\n"
           f"  (the least is `{float(minq):.4g}`). Hence `Cx.BandBound {n} {n} {KB}` and the test `rhTest {n} K = true` for every\n"
           f"  `K ≥ 3·modKbox {KB} + 2`; the constants `pfxKA`, `etaB` are not evaluated.\n\n"
           f"  This is one box of bounded height (`‖s‖ ≤ {n+4}`, `Re s ≥ 1/2 + 1/{2*n+2}`), not the Riemann hypothesis.\n"
           f"  Nothing here uses `Classical.choice`.\n-/\n")
    body = ("\n".join(E.L) + "\n\n"
            f"/-- **The band bound of box {n}**: `‖(s − 1) ζ(s)‖ ≥ 1/{KB+1}` for `1/2 + 1/{2*n+2} ≤ Re s ≤ 5/4`, `‖s‖ ≤ {n+4}`. -/\n"
            f"theorem band_tiles{pre[1:] if not zp else pre[1:]} : BandBound {n} {n} {KB} :=\n  band_of_tiles {tr} {th} {small}\n\n"
            f"/-- **The test of box {n} passes** at every level `K ≥ 3·modKbox {KB} + 2`. -/\n"
            f"theorem rhTest_tiles{pre[1:]} {{K : Nat}} (hK : 3 * modKbox {KB} + 2 ≤ K) : rhTest {n} K = true :=\n"
            f"  rhTest_of_tiles {tr} {th} {small} hK\n\n"
            f"/-- The tile cover is a passing certificate of instance {n} of the system `Cx.tileSys`. -/\n"
            f"theorem tileSys_passes{pre[1:]} : tileSys.Passes {n} :=\n  tileSys_passes (KB := {KB}) {tr} {th} {small}\n")
    ax = "".join(f"open TDLean.Constructive.Cx in\n#print axioms {x}{pre[1:]}\n" for x in ('band_tiles', 'rhTest_tiles', 'tileSys_passes'))
    open(os.path.join(out, base + '.lean'), 'w').write(
        doc + "".join(f"import TDLean.Constructive.{m}\n" for m, _ in mods) + "import TDLean.Constructive.CxRHTile\n\n"
        + AHDR + body + FTR)
    print(f" {len(leaves)} tiles ({nz} zeta), depth {top.depth()}, {sum(t.N0 + 3 for t in leaves)} kernel calls, "
          f"{len(mods)} tile modules + {base}; least bound {float(minq):.4g}; evaluation {tev:.0f} s; N0 raised: {log}", flush=True)
    qd = max(len(re.sub(r'^.*r[0-9]+', '', t.nm)) // 2 for t in leaves)
    info = dict(n=n, KB=KB, region=[str(s1), str(s2), "0", str(top.t2)], min_bound=float(minq), zeta_tiles=nz, quad_depth=qd, roots=len(roots),
                eval_seconds=round(tev), excluded_log2=lv, base=base,
                N0=[min(t.N0 for t in leaves), max(t.N0 for t in leaves)], K=[min(t.K for t in leaves), max(t.K for t in leaves)])
    rows = []
    if a.check:
        ok, rows = check(out, mods, base, dict(mods), ax)
        info['ok'] = ok
    d = summary(rows, leaves, top.depth(), info)
    json.dump(d, open(os.path.join(out, base + '_cost.json'), 'w'), indent=1)
    print("COST", json.dumps({k: v for k, v in d.items() if k != 'rows'}), flush=True)

# ---------------------------------------------------------------------------------------------------------------
# the zeta quadtree toward the pole

def zpole(a):
    D = a.zpole; out = a.out; pre = f"PZ{D}"; base = f"CxPoleZ{D}"
    k0 = 3
    L = Node(pre + 'l', F(7, 8), 1, 0, F(1, 8), 'P'); Rt = Node(pre + 'r', 1, F(9, 8), 0, F(1, 8), 'P')
    top = Node(pre, F(7, 8), F(9, 8), 0, F(1, 8)); top.kind = 'h'; top.c = F(1); top.l = L; top.r = Rt
    t0 = time.time()
    refine([L, Rt], None, out, pre, pole_side=F(1, 2 ** D), qz0=F(1), chunk=a.evalchunk)
    tev = time.time() - t0
    leaves = [x.tile for x in top.leaves() if x.kind == 'leaf']
    # the level of a tile: the pole cell of side 2^-k it was cut from
    def level(t): return max(k for k in range(k0, D) if max(abs(t.s1 - 1), abs(t.s2 - 1), t.t2) <= F(1, 2 ** k))
    bylev = {}
    for t in leaves: bylev.setdefault(level(t), []).append(t)
    mods = []
    for k in sorted(bylev):
        mods += emit_tiles(f"{base}L{k}", bylev[k], out, 10**9, f"level {k} of the quadtree of `ζ` toward the pole")
    # the pole cells by level
    def cells(k):
        r = F(1, 2 ** k); return [x for x in allnodes(top) if x.has_pole() and x.side() == r and x.kind in ('v', 'hole', 'cell') and x.nm != pre]
    def allnodes(x): return [x] + (allnodes(x.l) + allnodes(x.r) if x.kind in ('h', 'v') else [])
    out_l = []
    E = Emit('Z', "(1 : Q)"); th = E.go(top); out_l += E.L
    hr = F(1, 2 ** D)
    body = [("/-- **`‖ζ(s)‖ ≥ 1` on the half-square `[7/8, 9/8] × [0, 1/8]` punctured at `1`**: for every `s` in it that is not in the\n"
             f"closed hole `[1 − 2^-{D}, 1 + 2^-{D}] × [0, 2^-{D}]`. -/\n"
             f"theorem zpole_low{D} {{s : Cx}} (hin : bt_In {E.rl(top)} s)\n"
             f"    (hout : ¬ bt_In {qa(1 - hr)} {qa(1 + hr)} (0 : Q) {qa(hr)} s) : bt_ZLow (1 : Q) s :=\n"
             f"  bt_coverZ {E.term(top)} {th} hin (bt_holes_avoid hout {E.term(top)} {E.rl(top)} (by decide +kernel))\n"),
            ("/-- **The same in the norm of the library**: `‖ζ(s)‖ ≥ 1` for `7/8 ≤ Re s ≤ 9/8`, `0 ≤ Im s ≤ 1/8`,\n"
             f"`‖s − 1‖ ≥ 3·2^-{D}` (the norm is `|Re| + |Im|`; the hole has radius `2^-{D-1}` in it). -/\n"
             f"theorem zpole_norm{D} {{s : Cx}} (hin : bt_In {E.rl(top)} s) {{j S : Nat}} (hs : ZStrip j s)\n"
             f"    (hS : R.Le (norm s) (R.ofQ (mq S))) (ap : Apart s (ofR (R.ofQ 1)))\n"
             f"    (h : R.Le (R.ofQ {qa(3 * hr)}) (norm (s + -ofR (R.ofQ 1)))) : R.Le (R.ofQ (1 : Q)) (norm (zetaC j S s hs hS ap)) :=\n"
             f"  zcover_norm (a := {qa(1 - hr)}) (b := {qa(1 + hr)}) (d := {qa(hr)}) (r := {qa(hr)}) {E.term(top)} {th}\n"
             f"    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hin hs hS ap h\n")]
    # one statement per level: the ring between two consecutive half-squares, with its own bound
    ring = []
    for k in range(k0, D):
        r = F(1, 2 ** k); qk = min(t.q for t in bylev[k])
        sub = Node(f"{pre}h{k}", 1 - r, 1 + r, 0, r); sub.kind = 'h'; sub.c = F(1)
        cs = sorted(cells(k), key=lambda x: x.s1); assert len(cs) == 2, (k, [x.nm for x in cs])
        sub.l, sub.r = cs
        inner = lambda x, r=r: x.has_pole() and x.side() == r / 2
        Ek = Emit('Z', qa(qk), sfx=f"R{k}_"); thk = Ek.go(sub, inner); out_l += Ek.L
        ring.append((k, qk, len(bylev[k])))
        body.append(f"/-- Level {k}: **`‖ζ(s)‖ ≥ {qk}`** on `[1 − 2^-{k}, 1 + 2^-{k}] × [0, 2^-{k}]` outside the closed half-square of radius `2^-{k+1}`. -/\n"
                    f"theorem zpole_ring{D}_{k} {{s : Cx}} (hin : bt_In {Ek.rl(sub)} s)\n"
                    f"    (hout : ¬ bt_In {qa(1 - r / 2)} {qa(1 + r / 2)} (0 : Q) {qa(r / 2)} s) : bt_ZLow {qa(qk)} s :=\n"
                    f"  bt_coverZ {Ek.term(sub)} {thk} hin (bt_holes_avoid hout {Ek.term(sub)} {Ek.rl(sub)} (by decide +kernel))\n")
    doc = (f"/-\n  TDLean.Constructive.{base} -- **a quadtree of tiles for `ζ` toward the pole** (W758 instance, generated by\n"
           f"  `scripts/genband.py --zpole {D}`): `{len(leaves)}` tiles of `Cx.ztLow`, `{len(bylev[k0])}` per level, levels `{k0}` to `{D-1}`; the tiles of\n"
           f"  level `k` have side `2^-(k+1)` and lie in the half-square of radius `2^-k` around `1`, outside the one of radius\n"
           f"  `2^-(k+1)`. `zpole_low{D}`: `‖ζ(s)‖ ≥ 1` on `[7/8, 9/8] × [0, 1/8]` outside the closed hole of radius `2^-{D}`;\n"
           f"  `zpole_ring{D}_k`: the bound of level `k`, which grows like `2^k`.\n\n  Nothing here uses `Classical.choice`.\n-/\n")
    names = [f"zpole_low{D}", f"zpole_norm{D}"] + [f"zpole_ring{D}_{k}" for k in (k0, D - 1)]
    ax = "".join(f"open TDLean.Constructive.Cx in\n#print axioms {x}\n" for x in names)
    open(os.path.join(out, base + '.lean'), 'w').write(
        doc + "".join(f"import TDLean.Constructive.{m}\n" for m, _ in mods) + "import TDLean.Constructive.CxRHTile\n\n"
        + AHDR + "\n".join(out_l) + "\n\n" + "\n".join(body) + FTR)
    print(f" {len(leaves)} tiles, levels {k0}..{D-1}; bounds per level: "
          + ", ".join(f"{k}: {float(q):.4g} ({c} tiles)" for k, q, c in ring) + f"; evaluation {tev:.0f} s", flush=True)
    rows = []
    info = dict(D=D, base=base, eval_seconds=round(tev), ring=[(k, float(q), c) for k, q, c in ring])
    if a.check:
        ok, rows = check(out, mods, base, dict(mods), ax)
        info['ok'] = ok
    d = summary(rows, leaves, top.depth(), info)
    json.dump(d, open(os.path.join(out, base + '_cost.json'), 'w'), indent=1)
    print("COST", json.dumps({k: v for k, v in d.items() if k != 'rows'}), flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', nargs='?', type=int)
    ap.add_argument('--out', default=paths.scratch('band'))
    ap.add_argument('--KB', type=int, default=None)
    ap.add_argument('--pole', choices=['G', 'zeta'], default='G'); ap.add_argument('--pole-depth', type=int, default=8)
    ap.add_argument('--zpole', type=int, default=None)
    ap.add_argument('--batch', type=int, default=4000); ap.add_argument('--evalchunk', type=int, default=6000)
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    if a.zpole is not None: zpole(a)
    else:
        assert a.n is not None, "give the box N or --zpole D"
        band(a)

if __name__ == '__main__':
    main()
