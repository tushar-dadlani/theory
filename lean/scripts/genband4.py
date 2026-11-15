#!/usr/bin/env python3
"""W760: tile covers with shared expansions -- kernel-checked instances of the band bound of a box of the RH
target on top of TDLean.Constructive.CxZetaTile4 / CxRHTile4 (compare genband.py, W758: one expansion per tile).

usage:
  genband4.py N [N ...] [--out DIR] [--KB k] [--check] [--mul m] [--group g] [--n0mul x] [--err e]
      for each box N: the band bound `Cx.BandBound N N KB` and the test `rhTest N K = true`,
      K >= 3*modKbox KB + 2, on [s1, 5/4] x [0, N + 4 - s1], s1 = 1/2 + 2^-j the largest such value
      <= 1/2 + 1/(2N+2) (the region and the rule for KB are those of genband.py).
  genband4.py --calib I --j J [--N0 n] [--K k] [--check]
      one expansion (root I of the family J): its error terms, and with --check the cost of its term checks.

The strip [s1, 5/4] is cut into root rectangles of height mul*(5/4 - s1) (default mul = 2). Each root carries ONE
expansion of (s-1) zeta(s) about its centre (`Cx.ZT`: N0 + 2 kernel calls, one per term, and one for the row of
coefficient boxes of its Taylor polynomial, `Cx.gsChk`, carried as data). Every leaf of the cover
inside a root is a rectangle checked against that expansion by one kernel call (`Cx.zgLow4`); the leaves are found
by bisection (the longer side is halved until the lower bound of `Cx.zgBox4` is >= 1/(KB+1)), by Lean `#eval` on
the data. The roots depend only on j (not on N): boxes with the same s1 share their expansion modules.

Output (DIR, default lean/.lake/gen/band4, NOT the source tree):
  CxZExpD<j>m<mul>_<g>.lean : the data of the roots g*group .. g*group + group - 1 (no theorem)
  CxZExp<j>m<mul>_<g>.lean  : their term checks (`Cx.ZTTerms`), one `decide +kernel` per term, and coefficient checks
  CxBandS<N>.lean           : the leaves of box N (one `decide +kernel` each), the tree, the headline theorems
  CxBandS<N>_cost.json      : with --check, seconds and peak resident memory per Lean process
--check kernel-checks the modules one at a time into the scratch root DIR/.chk (compile lock, FULLBUILD wait,
8 GB watchdog); a module that was checked before and is unchanged is not checked again.
Nothing here proves RH: an instance is one box of bounded height."""
import sys, math, os, argparse, json, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gentile import qlit, FTR
from genband import Tile, Node, run_lean, low, qa, G_f, n1, etaB_levels, AHDR
import paths   # lib/paths.py, put on sys.path by genband

D80 = 2 ** 80
sys.set_int_max_str_digits(0)
HDR4 = ("import TDLean.Constructive.CxZetaTile4\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
        "set_option Elab.async false\nset_option linter.style.longLine false\nset_option maxRecDepth 20000\n")
HDRD = ("import TDLean.Constructive.CxZetaTile\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
        "set_option linter.style.longLine false\nset_option maxRecDepth 20000\n")

def geom(j, mul):
    s1 = F(1, 2) + F(1, 2 ** j); s2 = F(5, 4); return s1, s2, mul * (s2 - s1)

class Exp(Tile):
    """The expansion of root i of the family (j, mul)."""
    def __init__(self, j, mul, i, a, N0=None, K=None):
        s1, s2, hR = geom(j, mul)
        t1 = i * hR; t2 = (i + 1) * hR
        if N0 is None: N0 = max(math.ceil(s2 + t2), math.ceil(a.n0mul * math.ceil(t2)) + 3, 4)
        super().__init__(f"X{j}m{mul}_{i}", s1, s2, t1, t2, N0=N0, K=1)
        self.i = i
        if K is None:
            xm = float(self.xm); c1 = float(self.c1)
            hs = sum(2 * (n + 1) ** (-c1) for n in range(N0 + 2)) * (abs(float(s2) - 1) + float(t2) + 1) + (N0 + 2)
            K = 1
            while hs * xm ** (K + 1) / math.factorial(K + 1) * math.exp(xm) > a.err / 4 and K < 60: K += 1
        self.K = K
        self.P = None

    def defs(self):
        nm, N0, K, S = self.nm, self.N0, self.K, self.S
        return (self.pre()
            + f"def bs{nm} : List ZBox := (List.range {N0+2}).map fun n => tdBox cb{nm} (ds{nm}.getD n td0)\n"
            + f"def zd{nm} : ZD := ⟨{N0}, {S}, 1, ((0 : Q), (0 : Q)), ds{nm}, bs{nm}⟩\n"
            + f"def rndB{nm} (b : ZBox) : ZBox := ((rdn PRC b.1.1, rup PRC b.1.2), (rdn PRC b.2.1, rup PRC b.2.2))\n"
            + f"def tkRow{nm} (n : Nat) : List ZBox := (List.range {K+1}).map fun k => tkB zd{nm} n k\n"
            + f"def hs0{nm} : List (List ZBox) := ((List.range {N0+1}).foldl (fun (acc : List (List ZBox) × List ZBox) n =>\n"
            + f"  let r := if n = 0 then (tkRow{nm} 0).map rndB{nm} else List.zipWith zbAdd acc.2 (tkRow{nm} n); (acc.1 ++ [r], r)) ([], [])).1\n"
            + f"def zt0{nm} : ZT := ⟨zd{nm}, (ca{nm}, cb{nm}), {K}, {qlit(self.xm)}, hs0{nm}⟩\n"
            + f"def gs{nm} : List ZBox := (List.range {K+1}).map fun k => g4B zt0{nm} k\n"
            + f"def hs{nm} : List (List ZBox) := hs0{nm} ++ [gs{nm}]\n"
            + f"def zt{nm} : ZT := ⟨zd{nm}, (ca{nm}, cb{nm}), {K}, {qlit(self.xm)}, hs{nm}⟩\n")

    def eval_text(self):
        nm, N0 = self.nm, self.N0
        show = "(fun b : ZBox => s!\"{b.1.1.num} {b.1.1.den} {b.1.2.num} {b.1.2.den} {b.2.1.num} {b.2.1.den} {b.2.2.num} {b.2.2.den}\")"
        showq = "(fun q : Q => s!\"{q.num} {q.den}\")"
        a = self.args; r = f"sa{nm} sb{nm} ta{nm} tb{nm}"; T = f"zt{nm}"
        return (self.defs()
            + f"#eval do\n"
            + f"  bs{nm}.forM fun b => IO.println (\"B {nm} \" ++ {show} b)\n"
            + f"  hs0{nm}.forM fun r => r.forM fun b => IO.println (\"H {nm} \" ++ {show} b)\n"
            + f"  gs{nm}.forM fun b => IO.println (\"G {nm} \" ++ {show} b)\n"
            + f"  IO.println s!\"COEF {nm} {{gsChk {T} {T}.K}}\"\n"
            + f"  IO.println s!\"OK4 {nm} {{zgOK4 {a}}}\"\n"
            + f"  IO.println s!\"TERMS {nm} {{(List.range {N0+2}).all (fun n => tchk3 {T} n)}}\"\n"
            + f"  IO.println (\"PTOP {nm} \" ++ {showq} (bxNrm (qkB {T} {T}.K) * qpw (ztDd {r} {T}.c) ({T}.K + 1)))\n"
            + f"  IO.println (\"PER {nm} \" ++ {showq} (bxNrm (sm1Box3 {r}) * (ztHerr {T} + Q.abs (invSucc 1) * ztPerr {T}) + qcNrm (qcR (mq ({T}.D.N0 + 1 + 1))) * ztPerr {T}))\n"
            + f"  IO.println (\"PT3 {nm} \" ++ {showq} (zt3Err {a}))\n"
            + f"  IO.println (\"PTAIL {nm} \" ++ {showq} (2 * Q.abs (ztTail4 sa{nm} sb{nm} tb{nm} {T})))\n"
            + f"  IO.println (\"ERR {nm} \" ++ {showq} (ztErr4 {a}))\n"
            + f"  IO.println (\"GLOW {nm} \" ++ {showq} (boxLow (zgBox4 {a})))\n")

    TAGS = ('B', 'H', 'G', 'COEF', 'OK4', 'TERMS', 'PTOP', 'PER', 'PT3', 'PTAIL', 'ERR', 'GLOW')
    def absorb(self, lines):
        R = {}; bs = []; hl = []; gl = []
        for w in lines:
            tag = w[0]; v = w[2:]
            if tag in ('B', 'H', 'G'):
                x = [int(u) for u in v]
                {'B': bs, 'H': hl, 'G': gl}[tag].append(tuple(F(x[2 * i], x[2 * i + 1]) for i in range(4)))
            elif tag in ('OK4', 'TERMS', 'COEF'): R[tag] = (v[0] == 'true')
            else: R[tag] = F(int(v[0]), int(v[1]))
        ok = (len(bs) == self.N0 + 2 and len(hl) == (self.N0 + 1) * (self.K + 1) and len(gl) == self.K + 1
              and all(k in R for k in self.TAGS[3:]))
        self.P = R if ok else None; self.bs = bs; self.hl = hl; self.gl = gl
        return ok

    def data_text(self):
        nm, N0, K, S = self.nm, self.N0, self.K, self.S
        blit = lambda b: f"(({qlit(b[0])}, {qlit(b[1])}), ({qlit(b[2])}, {qlit(b[3])}))"
        return "\n".join([
            f"/-! ### Expansion `{nm}`: centre `{self.c1} + {self.c2} i`, for `[{self.s1}, {self.s2}] × [{self.t1}, {self.t2}]`, "
            f"`N₀ = {N0}`, `K = {K}` -/\n", self.pre(),
            f"def bs{nm} : List ZBox := [\n" + ",\n".join("  " + blit(b) for b in self.bs) + "]\n",
            "\n".join(f"def hs{nm}_{n} : List ZBox := [" + ", ".join(blit(self.hl[n * (K + 1) + k]) for k in range(K + 1)) + "]"
                      for n in range(N0 + 1))
            + f"\n\n/-- The coefficient boxes of the Taylor polynomial of `(s − 1) ζ(s)` (row `N₀ + 1`, read by `Cx.gsK`). -/\n"
            + f"def hs{nm}_{N0 + 1} : List ZBox := [" + ", ".join(blit(b) for b in self.gl) + "]"
            + f"\n\ndef hs{nm} : List (List ZBox) := [" + ", ".join(f"hs{nm}_{n}" for n in range(N0 + 2)) + "]\n",
            f"def zd{nm} : ZD := ⟨{N0}, {S}, 1, ((0 : Q), (0 : Q)), ds{nm}, bs{nm}⟩\n\n"
            f"def zt{nm} : ZT := ⟨zd{nm}, (ca{nm}, cb{nm}), {K}, {qlit(self.xm)}, hs{nm}⟩\n"])

    def terms_text(self):
        nm, N0 = self.nm, self.N0
        return ("\n".join(f"theorem tc{nm}_{n} : tchk3 zt{nm} {n} = true := by decide +kernel" for n in range(N0 + 2)) + "\n\n"
                + f"theorem tcs{nm} : ZTTerms zt{nm}\n" + "\n".join(f"  | {n}, _ => tc{nm}_{n}" for n in range(N0 + 2))
                + f"\n  | n + {N0+2}, h => absurd (show n + {N0+2} ≤ {N0} + 1 from h) (by omega)\n\n"
                + f"theorem gc{nm} : gsChk zt{nm} zt{nm}.K = true := by decide +kernel\n")

    def parts(self):
        return {k: float(self.P[k]) for k in ('PTOP', 'PER', 'PT3', 'PTAIL', 'ERR', 'GLOW')}

def eval_exps(exps, out, tag, chunk=9000):
    groups = [[]]; c = 0
    for t in exps:
        if groups[-1] and c + t.cost > chunk: groups.append([]); c = 0
        groups[-1].append(t); c += t.cost
    for gi, g in enumerate(groups):
        p = os.path.join(out, f"_eval_{tag}_{gi}.lean")
        open(p, 'w').write(HDR4 + "\n".join(t.eval_text() for t in g) + FTR)
        o, dt, rss, rc = run_lean(p)
        by = {}
        for l in o.split('\n'):
            w = l.split()
            if len(w) >= 3 and w[0] in Exp.TAGS: by.setdefault(w[1], []).append(w)
        bad = [t.nm for t in g if not t.absorb(by.get(t.nm, []))]
        print(f"  eval {tag}.{gi}: {len(g)} expansions, {dt:.0f} s, {rss:.2f} GB" + (f"  UNPARSED {bad}" if bad else ""), flush=True)
        if bad: print(o[:3000]); raise SystemExit(1)
        os.remove(p)

# ---------------------------------------------------------------------------------------------------------------
# the scratch root and the cache of checked modules

class Chk:
    def __init__(self, out):
        self.out = out; self.root = os.path.join(out, '.chk'); os.makedirs(os.path.join(self.root, 'BandChk'), exist_ok=True)
        self.cache = os.path.join(out, '_checked.json')
        try: self.rows = json.load(open(self.cache))
        except Exception: self.rows = {}
    def scratch(self, m, extra=''):
        s = open(os.path.join(self.out, m + '.lean')).read()
        return s.replace("import TDLean.Constructive.CxZExp", "import BandChk.CxZExp").replace(
            "import TDLean.Constructive.CxBandS", "import BandChk.CxBandS") + extra
    def run(self, m, extra='', info=None, force=False):
        """Compile module m into the scratch root. Returns its cost row."""
        s = self.scratch(m, extra)
        src = os.path.join(self.root, 'BandChk', m + '.lean'); ol = os.path.join(self.root, 'BandChk', m + '.olean')
        r = self.rows.get(m)
        if (not force and r and r['exit'] == 0 and r['errors'] == 0 and os.path.exists(ol) and os.path.exists(src)
                and open(src).read() == s):
            print(f"  CHECK {m}: unchanged, checked before ({r['seconds']} s, {r['rss_gb']} GB)", flush=True)
            return r
        if os.path.exists(ol): os.remove(ol)
        open(src, 'w').write(s)
        o, dt, rss, rc = run_lean(src, olean=ol, chk=self.root, timeout=6000)
        errs = [l for l in o.split('\n') if 'error' in l]
        axl = [l for l in o.split('\n') if 'depends on axioms' in l or 'does not depend' in l]
        r = dict(module=m, seconds=round(dt, 1), rss_gb=round(rss, 2), exit=rc, errors=len(errs), axioms=axl)
        r.update(info or {})
        print(f"  CHECK {m}: exit {rc} errors {len(errs)} {dt:.0f} s peakRSS {rss:.2f} GB", flush=True)
        for l in errs[:10]: print("    ", l)
        for l in axl: print("    ", l)
        self.rows[m] = r; json.dump(self.rows, open(self.cache, 'w'), indent=1)
        return r

# ---------------------------------------------------------------------------------------------------------------
# the expansion modules of a family

class Family:
    def __init__(self, j, a):
        self.j, self.mul, self.G, self.a = j, a.mul, a.group, a
        self.s1, self.s2, self.hR = geom(j, a.mul)
        self.out = a.out; self.chk = Chk(a.out)
        self.meta = os.path.join(a.out, f"_fam{j}m{a.mul}.json")
        try: self.done = json.load(open(self.meta))
        except Exception: self.done = {}
    def dmod(self, g): return f"CxZExpD{self.j}m{self.mul}_{g}"
    def emod(self, g): return f"CxZExp{self.j}m{self.mul}_{g}"
    def ensure(self, nroots):
        """Write (and compile the data of) the modules of the groups that cover roots 0 .. nroots-1."""
        ng = -(-nroots // self.G)
        for g in range(ng):
            if str(g) in self.done and os.path.exists(os.path.join(self.out, self.emod(g) + '.lean')): continue
            exps = [Exp(self.j, self.mul, i, self.a) for i in range(g * self.G, (g + 1) * self.G)]
            t0 = time.time()
            eval_exps(exps, self.out, f"X{self.j}g{g}")
            for e in exps:
                assert e.P['TERMS'] and e.P['OK4'] and e.P['COEF'], (e.nm, e.P['TERMS'], e.P['OK4'], e.P['COEF'])
                print(f"   {e.nm}: N0 {e.N0} K {e.K} xm {float(e.xm):.2f} " + " ".join(f"{k} {v:.3g}" for k, v in e.parts().items()), flush=True)
            rng = f"`{exps[0].t1} ≤ Im s ≤ {exps[-1].t2}`"
            open(os.path.join(self.out, self.dmod(g) + '.lean'), 'w').write(
                f"/-\n  TDLean.Constructive.{self.dmod(g)} -- data of {len(exps)} expansions of `(s − 1) ζ(s)` (W760, generated by\n"
                f"  `scripts/genband4.py`): the strip `{self.s1} ≤ Re s ≤ {self.s2}`, {rng}. No theorem here; the term checks are in\n"
                f"  `{self.emod(g)}`.\n-/\n" + HDRD + "\n" + "\n".join(e.data_text() for e in exps) + FTR)
            calls = sum(e.N0 + 3 for e in exps)
            open(os.path.join(self.out, self.emod(g) + '.lean'), 'w').write(
                f"/-\n  TDLean.Constructive.{self.emod(g)} -- term checks of {len(exps)} expansions of `(s − 1) ζ(s)` (W760, generated by\n"
                f"  `scripts/genband4.py`): {calls} kernel calls, one per term (`Cx.tchk3`) and one for the coefficient row of each\n  expansion (`Cx.gsChk`), giving `Cx.ZTTerms` and `Cx.ZTCoef` for each expansion of\n"
                f"  `{self.dmod(g)}` (the strip `{self.s1} ≤ Re s ≤ {self.s2}`, {rng}). Every rectangle inside the disc\n"
                f"  of an expansion is then checked by one call (`Cx.zgLow4`).\n\n  Nothing here uses `Classical.choice`.\n-/\n"
                + f"import TDLean.Constructive.{self.dmod(g)}\nimport TDLean.Constructive.CxZetaTile4\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
                "-- One kernel call per term; synchronous elaboration.\nset_option Elab.async false\n"
                "set_option linter.style.longLine false\nset_option maxRecDepth 20000\n\n"
                + "\n".join(e.terms_text() for e in exps) + FTR)
            self.done[str(g)] = dict(roots=[dict(i=e.i, nm=e.nm, N0=e.N0, K=e.K, S=e.S, xm=float(e.xm), parts=e.parts()) for e in exps],
                                     calls=calls, eval_seconds=round(time.time() - t0))
            json.dump(self.done, open(self.meta, 'w'), indent=1)
        rows = [self.chk.run(self.dmod(g)) for g in range(ng)]
        assert all(r['exit'] == 0 and r['errors'] == 0 for r in rows), "data module failed"
        return ng
    def root(self, i): return self.done[str(i // self.G)]['roots'][i % self.G]
    def check_terms(self, ng):
        return [self.chk.run(self.emod(g), info=dict(calls=self.done[str(g)]['calls'], kind='terms')) for g in range(ng)]

# ---------------------------------------------------------------------------------------------------------------
# the leaves of a box

SRCH = """
def qd (a : Int) : Q := ⟨a, 2 ^ 80, by decide⟩

partial def srch4 (nm : String) (T : ZT) (q0 : Q) (minw : Int) (a b c d : Int) (path : String) : IO Unit := do
  let lo := boxLow (zgBox4 (qd a) (qd b) (qd c) (qd d) T)
  if zgOK4 (qd a) (qd b) (qd c) (qd d) T && decide (Q.Le q0 lo) then
    IO.println s!"L {nm} [{path}] {lo.num} {lo.den}"
  else if b - a ≤ minw && d - c ≤ minw then
    IO.println s!"F {nm} [{path}] {lo.num} {lo.den}"
  else if d - c ≤ b - a then
    srch4 nm T q0 minw a ((a + b) / 2) c d (path ++ "w")
    srch4 nm T q0 minw ((a + b) / 2) b c d (path ++ "e")
  else
    srch4 nm T q0 minw a b c ((c + d) / 2) (path ++ "s")
    srch4 nm T q0 minw a b ((c + d) / 2) d (path ++ "n")
"""

def dyn(x):
    x = F(x); assert D80 % x.denominator == 0; return x.numerator * (D80 // x.denominator)

def search(fam, n, KB, H, out):
    """The leaves of box n in every root: {root index: [(path, GLOW)]}."""
    s1, s2, hR = fam.s1, fam.s2, fam.hR
    nr = 0
    while nr * hR < H: nr += 1
    ng = fam.ensure(nr)
    p = os.path.join(fam.chk.root, f"_srch{n}.lean")
    L = ["".join(f"import BandChk.{fam.dmod(g)}\n" for g in range(ng)) + HDR4.replace("set_option Elab.async false\n", "") + SRCH]
    q0 = f"(invSucc {KB})"
    for i in range(nr):
        nm = fam.root(i)['nm']; t2 = min((i + 1) * hR, H)
        L.append(f"#eval srch4 \"{nm}\" zt{nm} {q0} {dyn(F(1, 2 ** 12))} {dyn(s1)} {dyn(s2)} {dyn(i * hR)} {dyn(t2)} \"\"")
    open(p, 'w').write("\n".join(L) + "\n" + FTR)
    o, dt, rss, rc = run_lean(p, chk=fam.chk.root)
    res = {i: [] for i in range(nr)}; byname = {fam.root(i)['nm']: i for i in range(nr)}
    fail = [l for l in o.split('\n') if l.startswith('F ') or 'error' in l]
    for l in o.split('\n'):
        w = l.split()
        if len(w) == 5 and w[0] == 'L': res[byname[w[1]]].append((w[2][1:-1], F(int(w[3]), int(w[4]))))
    print(f"  search box {n}: {sum(len(v) for v in res.values())} leaves in {nr} roots, {dt:.0f} s, {rss:.2f} GB", flush=True)
    if fail or rc != 0: print("  SEARCH FAILED", fail[:5], o[:1500]); raise SystemExit(1)
    return res, nr, ng, dt

def subtree(nm, rect, leaves):
    """The Node tree of a root from the paths of its leaves."""
    nd = Node(nm, *rect)
    if len(leaves) == 1 and leaves[0][0] == '':
        nd.kind = 'leaf'; nd.glow = leaves[0][1]; return nd
    k = leaves[0][0][0]
    s1, s2, t1, t2 = nd.rect()
    if k in 'we':
        m = (s1 + s2) / 2; nd.kind = 'h'; nd.c = m
        nd.l = subtree(nm + 'w', (s1, m, t1, t2), [(p[1:], g) for p, g in leaves if p[0] == 'w'])
        nd.r = subtree(nm + 'e', (m, s2, t1, t2), [(p[1:], g) for p, g in leaves if p[0] == 'e'])
    else:
        m = (t1 + t2) / 2; nd.kind = 'v'; nd.c = m
        nd.l = subtree(nm + 's', (s1, s2, t1, m), [(p[1:], g) for p, g in leaves if p[0] == 's'])
        nd.r = subtree(nm + 'n', (s1, s2, m, t2), [(p[1:], g) for p, g in leaves if p[0] == 'n'])
    assert len(nd.l.leaves()) + len(nd.r.leaves()) == len(leaves)
    return nd

def box(n, a, fams):
    out = a.out
    j = 1
    while F(1, 2 ** j) > F(1, 2 * n + 2): j += 1
    if j not in fams: fams[j] = Family(j, a)
    fam = fams[j]; s1, s2, hR = fam.s1, fam.s2, fam.hR; W = s2 - s1; H = n + 4 - s1
    mn = min(n1(G_f(complex(float(s1) + float(W) * i / 48, float(H) * k / (64 * (n + 4))))) for i in range(49) for k in range(64 * (n + 4) + 1))
    KB = a.KB if a.KB is not None else max(1, math.ceil(1.6 / mn) - 1)
    q0 = F(1, KB + 1); ex, lv = etaB_levels(n)
    print(f"box {n}: region [{s1}, {s2}] x [0, {H}], min |G|_1 ~ {mn:.4f} (float), KB = {KB}; excluded radius 2^-{lv:.2f}", flush=True)
    res, nr, ng, tsearch = search(fam, n, KB, H, out)
    pre = f"S{n}"
    roots = []
    for i in range(nr):
        r = subtree(f"{pre}_{i}", (s1, s2, i * hR, min((i + 1) * hR, H)), res[i])
        for lf in r.leaves(): lf.exp = fam.root(i)['nm']; lf.q = max(low(lf.glow), q0); assert lf.q <= lf.glow
        roots.append(r)
    def build(i, k):
        if k - i == 1: return roots[i]
        m = (i + k) // 2
        v = Node(f"{pre}v{i}_{k}", s1, s2, roots[i].t1, roots[k - 1].t2); v.kind = 'v'; v.c = roots[m].t1
        v.l = build(i, m); v.r = build(m, k); return v
    top = build(0, nr)
    leaves = top.leaves(); minq = min(l.q for l in leaves); ming = min(l.glow for l in leaves)
    q0l = f"(invSucc {KB})"
    rl = lambda x: " ".join(qa(v) for v in x.rect())
    L = []
    for lf in leaves:
        L.append(f"abbrev q{lf.nm} : Q := {qlit(lf.q)}")
        L.append(f"theorem gl{lf.nm} : zgLow4 {rl(lf)} zt{lf.exp} q{lf.nm} = true := by decide +kernel")
    L.append("")
    def term(x): return f"(.leafG zt{x.exp} q{x.nm})" if x.kind == 'leaf' else f"tr{x.nm}"
    def go(x):
        th = f"tk{x.nm}"; st = f"bt_chk4 {q0l} {term(x)} {rl(x)} = true"
        if x.kind == 'leaf':
            L.append(f"theorem {th} : {st} := bt_leafG4 gl{x.nm} (by decide +kernel) tcs{x.exp} gc{x.exp}")
        else:
            u = go(x.l); v = go(x.r); con = 'hs' if x.kind == 'h' else 'vs'
            L.append(f"def tr{x.nm} : BT := .{con} {qa(x.c)} {term(x.l)} {term(x.r)}")
            L.append(f"theorem {th} : {st} := bt_{con}4 {u} {v}")
        return th
    th = go(top); tr = term(top)
    small = "(by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)"
    base = f"CxBandS{n}"
    ecalls = sum(fam.root(i)['N0'] + 3 for i in range(nr))
    doc = (f"/-\n  TDLean.Constructive.{base} -- **the band bound of box {n} of the target from a cover with shared expansions**\n"
           f"  (W760 instance, generated by `scripts/genband4.py`): `{len(leaves)}` rectangles on `[{s1}, {s2}] × [0, {top.t2}]`, each\n"
           f"  checked by one kernel call (`Cx.zgLow4`) against one of `{nr}` expansions of `(s − 1) ζ(s)` (`{ecalls}` term and coefficient checks,\n"
           f"  in the modules `{fam.emod(0)}` … `{fam.emod(ng - 1)}`, shared with the other boxes of the same strip); a tree of\n"
           f"  depth `{top.depth()}`, every bound `≥ 1/{KB+1}` (the least box bound is `{float(ming):.4g}`). Hence\n"
           f"  `Cx.BandBound {n} {n} {KB}` and the test `rhTest {n} K = true` for every `K ≥ 3·modKbox {KB} + 2`; the constants\n"
           f"  `pfxKA`, `etaB` are not evaluated.\n\n"
           f"  This is one box of bounded height (`‖s‖ ≤ {n+4}`, `Re s ≥ 1/2 + 1/{2*n+2}`), not the Riemann hypothesis.\n"
           f"  Nothing here uses `Classical.choice`.\n-/\n")
    body = ("\n".join(L) + "\n\n"
            f"/-- **The band bound of box {n}**: `‖(s − 1) ζ(s)‖ ≥ 1/{KB+1}` for `1/2 + 1/{2*n+2} ≤ Re s ≤ 5/4`, `‖s‖ ≤ {n+4}`. -/\n"
            f"theorem band_tiles{pre} : BandBound {n} {n} {KB} :=\n  band_of_tiles4 {tr} {th} {small}\n\n"
            f"/-- **The test of box {n} passes** at every level `K ≥ 3·modKbox {KB} + 2`. -/\n"
            f"theorem rhTest_tiles{pre} {{K : Nat}} (hK : 3 * modKbox {KB} + 2 ≤ K) : rhTest {n} K = true :=\n"
            f"  rhTest_of_tiles4 {tr} {th} {small} hK\n\n"
            f"/-- The cover is a passing certificate of instance {n} of the system `Cx.tileSys4`. -/\n"
            f"theorem tileSys4_passes{pre} : tileSys4.Passes {n} :=\n  tileSys4_passes (KB := {KB}) {tr} {th} {small}\n")
    open(os.path.join(out, base + '.lean'), 'w').write(
        doc + "".join(f"import TDLean.Constructive.{fam.emod(g)}\n" for g in range(ng)) + "import TDLean.Constructive.CxRHTile4\n\n"
        + AHDR + body + FTR)
    info = dict(n=n, KB=KB, j=j, region=[str(s1), str(s2), "0", str(top.t2)], leaves=len(leaves), expansions=nr, depth=top.depth(),
                term_calls=ecalls, kernel_calls=ecalls + len(leaves), min_bound=float(minq), min_glow=float(ming),
                search_seconds=round(tsearch), excluded_log2=lv, base=base, emods=[fam.emod(g) for g in range(ng)],
                leaves_per_root=[len(r.leaves()) for r in roots])
    print(f" {len(leaves)} leaves on {nr} expansions, depth {top.depth()}, {ecalls} + {len(leaves)} kernel calls; least box bound "
          f"{float(ming):.4g}; leaves per root {info['leaves_per_root']}", flush=True)
    if a.check:
        rows = fam.check_terms(ng)
        ok = all(r['exit'] == 0 and r['errors'] == 0 for r in rows)
        if ok:
            ax = "".join(f"open TDLean.Constructive.Cx in\n#print axioms {x}{pre}\n" for x in ('band_tiles', 'rhTest_tiles', 'tileSys4_passes'))
            rb = fam.chk.run(base, extra="\n" + ax, info=dict(calls=len(leaves), kind='box'), force=True)
            ok = rb['exit'] == 0 and rb['errors'] == 0; rows = rows + [rb]
        info.update(ok=ok, terms_seconds=round(sum(r['seconds'] for r in rows if r.get('kind') == 'terms'), 1),
                    box_seconds=rows[-1]['seconds'] if ok else None,
                    wall_seconds=round(sum(r['seconds'] for r in rows), 1), peak_rss_gb=max(r['rss_gb'] for r in rows), rows=rows)
    json.dump(info, open(os.path.join(out, base + '_cost.json'), 'w'), indent=1)
    print("COST", json.dumps({k: v for k, v in info.items() if k != 'rows'}), flush=True)
    return info

def calib(a):
    e = Exp(a.j, a.mul, a.calib, a, N0=a.N0, K=a.K)
    eval_exps([e], a.out, f"cal{a.calib}")
    print(f"CALIB {e.nm}: rect t in [{float(e.t1):.3f}, {float(e.t2):.3f}] N0 {e.N0} K {e.K} xm {float(e.xm):.3f} OK4 {e.P['OK4']} TERMS {e.P['TERMS']} "
          + " ".join(f"{k} {v:.4g}" for k, v in e.parts().items()), flush=True)
    if a.check:
        nm = f"CxZCal{a.calib}_{e.N0}_{e.K}"
        open(os.path.join(a.out, nm + 'D.lean'), 'w').write(HDRD + "\n" + e.data_text() + FTR)
        c = Chk(a.out)
        s = HDRD.replace("import TDLean.Constructive.CxZetaTile\n", "import TDLean.Constructive.CxZetaTile\n") + "\nset_option Elab.async false\n" + e.data_text() + "\n" + e.terms_text() + FTR
        open(os.path.join(a.out, nm + '.lean'), 'w').write(s)
        r = c.run(nm, info=dict(calls=e.N0 + 2))
        print(f"CALIB terms: {r['seconds']} s for {e.N0 + 2} calls, {r['rss_gb']} GB")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', nargs='*', type=int)
    ap.add_argument('--out', default=paths.scratch('band4'))
    ap.add_argument('--KB', type=int, default=None)
    ap.add_argument('--mul', type=int, default=2); ap.add_argument('--group', type=int, default=2)
    ap.add_argument('--n0mul', type=float, default=3.0); ap.add_argument('--err', type=float, default=0.004)
    ap.add_argument('--calib', type=int, default=None); ap.add_argument('--j', type=int, default=6)
    ap.add_argument('--N0', type=int, default=None); ap.add_argument('--K', type=int, default=None)
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    if a.calib is not None: calib(a); return
    fams = {}
    for n in a.n: box(n, a, fams)

if __name__ == '__main__':
    main()
