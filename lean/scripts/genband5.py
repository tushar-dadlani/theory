#!/usr/bin/env python3
"""W762: ONE cover of a whole strip, shared by every box of the RH target that the strip serves (on top of
TDLean.Constructive.CxZetaTile4 / CxRHTile4; compare genband4.py, W760: one set of leaves per box).

usage:
  genband5.py --top H [--j J] [--nmin n] [--out DIR] [--check] [--cap e] [--floor x] [--bud cells]
      the strip [s1, 5/4], s1 = 1/2 + 2^-J (default J = 8), is covered root by root from height 0 up to the first
      root boundary >= H - s1, and every box N with nmin <= N <= 2^(J-1) - 1, N + 4 <= that boundary + s1, gets
      `Cx.BandBound N N KB`, `rhTest N K = true` (K >= 3*modKbox KB + 2) and `tileSys4.Passes N`.
      A later run with a larger H extends the cover; nothing that was written before is changed.

Why one cover is enough: the side conditions of `Cx.band_of_tiles4` are inequalities (s1 <= 1/2 + 1/(2N+2) and
N + 4 - s1 <= top of the cover), so a prefix of the cover of the strip s1 proves the band bound of every box N
with 1/(2N+2) >= 2^-J that fits below its top. KB is one constant for the whole strip (from the least value of
|(s-1) zeta(s)|_1 on the strip, attained next to the first zero), fixed at the first run.

The length N0 of the Euler-Maclaurin sum of a root is chosen from the measured model of the tail bound of
`Cx.tailQ`, PTAIL ~ 0.0065 S^5 / N0^3.5 (S = ceil(5/4 + top of the root)): the target error of a root is a
quarter of its float slack (least |G|_1 on the root minus 1/(KB+1)), at most --cap (default 0.3), and N0 is at
least --floor * S (default 2.2); the evaluated error is then read back from Lean and N0 is raised if it is too
large. (genband4.py used N0 = 3 * height with one KB per box, which stops working near height 35.)

Output (DIR, default lean/.lake/gen/band5, NOT the source tree); a group is a run of consecutive roots
whose data have at most --bud cells (N0 + 2) * (K + 1) in total (a single root may exceed it):
  CxZExpD<J>m2_<g>.lean : the data of the expansions of group g (no theorem; `noncomputable` literals: no compiled code)
  CxZExp<J>m2_<g>.lean  : their term checks (`Cx.ZTTerms`), one `decide +kernel` per term, and coefficient checks
  CxBandC<J>_<g>.lean   : the leaves inside the roots of group g (one `decide +kernel` each), the prefix of the
                          cover up to the top of the group, and the theorems of the boxes that this prefix reaches
  _fam<J>m2.json        : the state (KB, roots, groups) and, with --check, seconds and peak resident memory per module
--check kernel-checks the modules one at a time into the scratch root DIR/.chk (compile lock, FULLBUILD wait,
8 GB watchdog); a module that was checked before and is unchanged is not checked again.

W763 (a strip closer to the line; the defaults above are those of W762):
  genband5.py --j 10 --nmin 98 --minw 22 --tmin 0.000001 --errfrac 0.25 --strip --refine --wave W763 --top 104.5 --out DIR
      --strip    also states the bound on the whole rectangle (`Cx.StripBound`, TDLean.Constructive.CxRHStrip) at the
                 top of each group: below height 100 the strip 1/2 + 1/1024 reaches no box that W762 did not reach
      --minw m   the search for leaves stops splitting at width 2^-m (12 is too coarse next to a zero at distance 2^-10)
      --tmin, --errfrac   the error target of a root may fall below 0.0035, and the Taylor part of the error (the
                 order K) follows it
      --refine   the float minimum on the left edge is refined around its smallest samples
      --survey   plan, evaluate and search only (untrusted Lean evaluation, nothing kernel-checked): leaf counts and
                 series lengths for other distances (--j 4 … 14), to measure how the cover grows as the strip
                 approaches the line
Nothing here proves RH: an instance is one box of bounded height."""
import sys, math, os, argparse, json, time, re
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gentile import qlit, FTR
from genband import run_lean, low, qa, G_f, n1, etaB_levels, AHDR
from genband4 import Exp, eval_exps, Chk, SRCH, dyn, subtree, geom, HDR4, HDRD
import paths   # lib/paths.py, put on sys.path by genband

sys.set_int_max_str_digits(0)
CMODEL = 0.0065 * 1.06      # PTAIL ~ CMODEL * S^5 / N0^3.5 (measured at (N0, S) = (66, 22), (111, 37), (420, 102))

def NC(s):
    """The literal tables are marked `noncomputable`: no executable code is generated for them (the compiled code
    was 92 % of an `.olean` of W760); the kernel evaluates them as before."""
    return re.sub(r'^def ', 'noncomputable def ', s, flags=re.M)

class Chk5(Chk):
    def scratch(self, m, extra=''):
        s = open(os.path.join(self.out, m + '.lean')).read()
        return s.replace("import TDLean.Constructive.CxZExp", "import BandChk.CxZExp").replace(
            "import TDLean.Constructive.CxBandC", "import BandChk.CxBandC") + extra

def edge_min(s1, s2, t1, t2, per=1100, refine=False):
    """Float least |G|_1 on a rectangle: its left edge finely, the interior coarsely.
    refine (W763): the left edge is sampled again, twice, around its four smallest samples (a strip at distance
    below 1/per from a zero has its minimum between two samples)."""
    s1, s2, t1, t2 = float(s1), float(s2), float(t1), float(t2)
    nt = max(8, int(per * (t2 - t1)))
    f = lambda t: n1(G_f(complex(s1, t)))
    v = [f(t1 + (t2 - t1) * k / nt) for k in range(nt + 1)]
    m = min(v)
    if refine:
        h = (t2 - t1) / nt
        for k in sorted(range(nt + 1), key=lambda k: v[k])[:4]:
            c = t1 + h * k; w = h
            for _ in range(2):
                pts = [min(t2, max(t1, c + w * (u - 32) / 32)) for u in range(65)]
                vals = [f(t) for t in pts]; u = min(range(65), key=lambda u: vals[u])
                m = min(m, vals[u]); c = pts[u]; w = w / 16
    ni = max(8, int(per * (t2 - t1) / 8))
    for i in range(1, 13):
        m = min(m, min(n1(G_f(complex(s1 + (s2 - s1) * i / 12, t1 + (t2 - t1) * k / ni))) for k in range(ni + 1)))
    return m

class Fam:
    def __init__(self, a):
        self.a = a; self.j, self.mul = a.j, a.mul
        self.s1, self.s2, self.hR = geom(a.j, a.mul)
        self.out = a.out; self.chk = Chk5(a.out)
        self.meta = os.path.join(a.out, f"_fam{a.j}m{a.mul}.json")
        try: self.st = json.load(open(self.meta))
        except Exception: self.st = dict(roots=[], groups=[])
        if 'KB' not in self.st:
            mn = edge_min(self.s1, self.s2, 0, 30, refine=a.refine)
            self.st['mn'] = mn; self.st['KB'] = a.KB if a.KB is not None else max(1, math.ceil(1.6 / mn) - 1)
            self.save()
        self.KB = self.st['KB']; self.q0 = F(1, self.KB + 1)
        self.nmax = 2 ** (a.j - 1) - 1
    def save(self): json.dump(self.st, open(self.meta, 'w'), indent=1)
    def dmod(self, g): return f"CxZExpD{self.j}m{self.mul}_{g}"
    def emod(self, g): return f"CxZExp{self.j}m{self.mul}_{g}"
    def cmod(self, g): return f"CxBandC{self.j}_{g}"
    def rect(self, i): return (self.s1, self.s2, i * self.hR, (i + 1) * self.hR)

    # ---- the expansions --------------------------------------------------------------------------------------
    def plan(self, i):
        """The target error and the expansion of root i."""
        a = self.a; s1, s2, t1, t2 = self.rect(i)
        mn = edge_min(s1, s2, t1, t2, refine=a.refine)
        assert mn > 1.2 * float(self.q0), f"root {i}: least |G|_1 ~ {mn:.4g} is too close to 1/(KB+1) = {float(self.q0):.4g}"
        tgt = min(a.cap, max(a.tmin, 0.25 * (mn - float(self.q0))))
        if a.errfrac is not None:       # W763: the Taylor part of the error follows the target of the root
            a = argparse.Namespace(**vars(a)); a.err = min(a.err, a.errfrac * tgt)
        S = max(1, math.ceil(s2 + t2))
        N0 = max(math.ceil((CMODEL * S ** 5 / (0.85 * tgt)) ** (1 / 3.5)), math.ceil(a.floor * S) + 3, 3 * math.ceil(t2) + 3 if t2 <= 12 else 0, 4)
        e = Exp(self.j, self.mul, i, a, N0=N0); e.mn = mn; e.tgt = tgt; e.a = a
        return e
    def new_group(self, i0, nroots):
        """Plan, evaluate and write the group that starts at root i0."""
        a = self.a; g = len(self.st['groups']); exps = []; cells = 0
        i = i0
        while i < nroots:
            e = self.plan(i)
            if exps and cells + e.cost > a.bud: break
            exps.append(e); cells += e.cost; i += 1
        t0 = time.time()
        todo = exps
        for rnd in range(4):
            eval_exps(todo, self.out, f"X{self.j}g{g}r{rnd}", chunk=16000)
            nxt = []
            for e in todo:
                assert e.P['TERMS'] and e.P['OK4'] and e.P['COEF'], (e.nm, e.P['TERMS'], e.P['OK4'], e.P['COEF'])
                err = float(e.P['ERR'])
                print(f"   {e.nm}: t in [{float(e.t1):.3f}, {float(e.t2):.3f}] min|G| {e.mn:.4g} target {e.tgt:.4g} N0 {e.N0} K {e.K} xm {float(e.xm):.2f} "
                      + " ".join(f"{k} {v:.3g}" for k, v in e.parts().items()), flush=True)
                if err > 1.25 * e.tgt:
                    N0 = math.ceil(e.N0 * max(1.06, (err / e.tgt) ** (1 / 3.5) * 1.03))
                    print(f"   {e.nm}: error {err:.4g} above the target, N0 {e.N0} -> {N0}", flush=True)
                    e2 = Exp(self.j, self.mul, e.i, e.a, N0=N0); e2.mn = e.mn; e2.tgt = e.tgt; e2.a = e.a
                    exps[exps.index(e)] = e2; nxt.append(e2)
            todo = nxt
            if not todo: break
        assert not todo, "the error target was not reached"
        rng = f"`{exps[0].t1} ≤ Im s ≤ {exps[-1].t2}`"
        open(os.path.join(self.out, self.dmod(g) + '.lean'), 'w').write(
            f"/-\n  TDLean.Constructive.{self.dmod(g)} -- data of {len(exps)} expansions of `(s − 1) ζ(s)` ({a.wave}, generated by\n"
            f"  `scripts/genband5.py`): the strip `{self.s1} ≤ Re s ≤ {self.s2}`, {rng}. No theorem here; the term checks are in\n"
            f"  `{self.emod(g)}`.\n\n  The tables are marked `noncomputable` only so that Lean generates no executable code for them (that code\n"
            f"  was most of the compiled size of the W760 modules); they are literals, the kernel evaluates them, and nothing\n"
            f"  here uses `Classical.choice`.\n-/\n" + HDRD + "\n" + "\n".join(NC(e.data_text()) for e in exps) + FTR)
        calls = sum(e.N0 + 3 for e in exps)
        open(os.path.join(self.out, self.emod(g) + '.lean'), 'w').write(
            f"/-\n  TDLean.Constructive.{self.emod(g)} -- term checks of {len(exps)} expansions of `(s − 1) ζ(s)` ({a.wave}, generated by\n"
            f"  `scripts/genband5.py`): {calls} kernel calls, one per term (`Cx.tchk3`) and one for the coefficient row of each\n  expansion (`Cx.gsChk`), giving `Cx.ZTTerms` and `Cx.ZTCoef` for each expansion of\n"
            f"  `{self.dmod(g)}` (the strip `{self.s1} ≤ Re s ≤ {self.s2}`, {rng}). Every rectangle inside the disc\n"
            f"  of an expansion is then checked by one call (`Cx.zgLow4`).\n\n  Nothing here uses `Classical.choice`.\n-/\n"
            + f"import TDLean.Constructive.{self.dmod(g)}\nimport TDLean.Constructive.CxZetaTile4\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
            "-- One kernel call per term; synchronous elaboration.\nset_option Elab.async false\n"
            "set_option linter.style.longLine false\nset_option maxRecDepth 20000\n\n"
            + "\n".join(e.terms_text() for e in exps) + FTR)
        for e in exps:
            self.st['roots'].append(dict(i=e.i, g=g, nm=e.nm, N0=e.N0, K=e.K, S=e.S, xm=float(e.xm), mn=e.mn, tgt=e.tgt, parts=e.parts()))
        self.st['groups'].append(dict(g=g, roots=[e.i for e in exps], calls=calls, cells=sum(e.cost for e in exps),
                                      eval_seconds=round(time.time() - t0)))
        self.save()
        return g

    # ---- the leaves and the cover ----------------------------------------------------------------------------
    def search(self, g):
        G = self.st['groups'][g]
        p = os.path.join(self.chk.root, f"_srch{self.j}_{g}.lean")
        # the search runs on the tables as Lean computes them (the same values as the literals of the data module)
        L = [HDR4.replace("set_option Elab.async false\n", "") + SRCH]
        for i in G['roots']:
            R = self.st['roots'][i]
            L.append(Exp(self.j, self.mul, i, self.a, N0=R['N0'], K=R['K']).defs())
        for i in G['roots']:
            nm = self.st['roots'][i]['nm']; s1, s2, t1, t2 = self.rect(i)
            L.append(f"#eval srch4 \"{nm}\" zt{nm} (invSucc {self.KB}) {dyn(F(1, 2 ** self.a.minw))} {dyn(s1)} {dyn(s2)} {dyn(t1)} {dyn(t2)} \"\"")
        open(p, 'w').write("\n".join(L) + "\n" + FTR)
        o, dt, rss, rc = run_lean(p)
        byname = {self.st['roots'][i]['nm']: i for i in G['roots']}; res = {i: [] for i in G['roots']}
        fail = [l for l in o.split('\n') if l.startswith('F ') or 'error' in l]
        for l in o.split('\n'):
            w = l.split()
            if len(w) == 5 and w[0] == 'L': res[byname[w[1]]].append((w[2][1:-1], F(int(w[3]), int(w[4]))))
        print(f"  search group {g}: {sum(len(v) for v in res.values())} leaves in {len(res)} roots, {dt:.0f} s, {rss:.2f} GB", flush=True)
        if fail or rc != 0 or any(not v for v in res.values()): print("  SEARCH FAILED", fail[:5], o[:1500]); raise SystemExit(1)
        return res, dt

    def boxes_of(self, m):
        """The boxes whose least prefix is the one of m roots."""
        top = lambda k: k * self.hR
        return [n for n in range(self.a.nmin, self.nmax + 1) if top(m - 1) < n + 4 - self.s1 <= top(m)]

    def cover(self, g):
        """Write the cover module of group g. Returns its info."""
        G = self.st['groups'][g]; j = self.j; KB = self.KB; q0 = self.q0; s1, s2, hR = self.s1, self.s2, self.hR
        res, tsearch = self.search(g)
        q0l = f"(invSucc {KB})"
        rl = lambda x: " ".join(qa(v) for v in x.rect())
        L = []; nleaves = 0; ming = None; lpr = []; boxes = []
        def term(x): return f"(.leafG zt{x.exp} q{x.nm})" if x.kind == 'leaf' else f"tr{x.nm}"
        def go(x):
            th = f"tk{x.nm}"; st = f"bt_chk4 {q0l} {term(x)} {rl(x)} = true"
            if x.kind == 'leaf':
                L.append(f"theorem {th} : {st} := bt_leafG4 gl{x.nm} (by decide +kernel) tcs{x.exp} gc{x.exp}")
            else:
                u = go(x.l); v = go(x.r); con = 'hs' if x.kind == 'h' else 'vs'
                L.append(f"noncomputable def tr{x.nm} : BT := .{con} {qa(x.c)} {term(x.l)} {term(x.r)}")
                L.append(f"theorem {th} : {st} := bt_{con}4 {u} {v}")
            return th
        small = "(by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)"
        B = []
        for i in G['roots']:
            R = self.st['roots'][i]
            r = subtree(f"R{j}_{i}", self.rect(i), res[i])
            lv = r.leaves()
            for lf in lv: lf.exp = R['nm']; lf.q = max(low(lf.glow), q0); assert lf.q <= lf.glow
            L.append(f"/-! ### Root {i}: `{r.t1} ≤ Im s ≤ {r.t2}`, {len(lv)} rectangles on the expansion `{R['nm']}` -/\n")
            for lf in lv:
                L.append(f"abbrev q{lf.nm} : Q := {qlit(lf.q)}")
                L.append(f"theorem gl{lf.nm} : zgLow4 {rl(lf)} zt{lf.exp} q{lf.nm} = true := by decide +kernel")
            th = go(r)
            nleaves += len(lv); lpr.append(len(lv)); mg = min(l.glow for l in lv); ming = mg if ming is None else min(ming, mg)
            R['leaves'] = len(lv); R['depth'] = r.depth(); R['min_glow'] = float(mg)
            # the prefix of i + 1 roots
            m = i + 1
            if m == 1:
                L.append(f"\nnoncomputable def trP{j}_1 : BT := {term(r)}")
                L.append(f"theorem tkP{j}_1 : bt_chk4 {q0l} trP{j}_1 {qa(s1)} {qa(s2)} {qa(F(0))} {qa(hR)} = true := {th}\n")
            else:
                L.append(f"\n/-- The cover of `[{s1}, {s2}] × [0, {m * hR}]` ({m} roots). -/")
                L.append(f"noncomputable def trP{j}_{m} : BT := .vs {qa(i * hR)} trP{j}_{i} {term(r)}")
                L.append(f"theorem tkP{j}_{m} : bt_chk4 {q0l} trP{j}_{m} {qa(s1)} {qa(s2)} {qa(F(0))} {qa(m * hR)} = true := bt_vs4 tkP{j}_{i} {th}\n")
            for n in self.boxes_of(m):
                boxes.append(n)
                B.append(
                    f"/-- **The band bound of box {n}**: `‖(s − 1) ζ(s)‖ ≥ 1/{KB+1}` for `1/2 + 1/{2*n+2} ≤ Re s ≤ 5/4`, `‖s‖ ≤ {n+4}`\n"
                    f"(the cover of the strip `Re s ≥ {s1}` up to height `{m * hR}`). -/\n"
                    f"theorem band_tilesS{n} : BandBound {n} {n} {KB} :=\n  band_of_tiles4 trP{j}_{m} tkP{j}_{m} {small}\n\n"
                    f"/-- **The test of box {n} passes** at every level `K ≥ 3·modKbox {KB} + 2`. -/\n"
                    f"theorem rhTest_tilesS{n} {{K : Nat}} (hK : 3 * modKbox {KB} + 2 ≤ K) : rhTest {n} K = true :=\n"
                    f"  rhTest_of_tiles4 trP{j}_{m} tkP{j}_{m} {small} hK\n\n"
                    f"/-- The cover is a passing certificate of instance {n} of the system `Cx.tileSys4`. -/\n"
                    f"theorem tileSys4_passesS{n} : tileSys4.Passes {n} :=\n  tileSys4_passes (KB := {KB}) trP{j}_{m} tkP{j}_{m} {small}\n")
        i0, i1 = G['roots'][0], G['roots'][-1]; top = (i1 + 1) * hR
        if self.a.strip:
            B.append(
                f"/-- **The strip bound up to height {top}**: `‖(s − 1) ζ(s)‖ ≥ 1/{KB+1}` for `{s1} ≤ Re s ≤ 5/4`, `|Im s| ≤ {top}`\n"
                f"(the cover of {i1 + 1} roots; a bounded rectangle, not the Riemann hypothesis). -/\n"
                f"theorem strip_tiles{j}_{i1 + 1} : StripBound {qa(s1)} {qa(top)} {KB} :=\n"
                f"  strip_of_tiles4 trP{j}_{i1 + 1} tkP{j}_{i1 + 1} (by decide +kernel) (by decide +kernel)\n")
        bx = (f"the boxes `n = {boxes[0]} … {boxes[-1]}`" if len(boxes) > 1 else f"the box `n = {boxes[0]}`") if boxes else "no new box"
        doc = (f"/-\n  TDLean.Constructive.{self.cmod(g)} -- **the cover of the strip `Re s ≥ {s1}` of the target, part {g}** ({self.a.wave} instance,\n"
               f"  generated by `scripts/genband5.py`): `{nleaves}` rectangles on `[{s1}, {s2}] × [{i0 * hR}, {top}]` (roots {i0} … {i1}),\n"
               f"  each checked by one kernel call (`Cx.zgLow4`) against the expansion of `(s − 1) ζ(s)` of its root (`{self.emod(g)}`,\n"
               f"  `{G['calls']}` term and coefficient checks), every bound `≥ 1/{KB+1}` (the least box bound here is `{float(ming):.4g}`).\n"
               f"  The parts `0 … {g}` together cover `[{s1}, {s2}] × [0, {top}]` (`trP{j}_{i1 + 1}`), and one cover serves every box\n"
               f"  below its top: the side conditions of `Cx.band_of_tiles4` are inequalities. This part reaches {bx}:\n"
               f"  `Cx.BandBound n n {KB}` and the test `rhTest n K = true` for every `K ≥ 3·modKbox {KB} + 2`; the constants\n"
               f"  `pfxKA`, `etaB` are not evaluated.\n"
               + (f"  `Cx.strip_tiles{j}_{i1 + 1}` is the bound on the whole rectangle `|Im s| ≤ {top}` (`Cx.StripBound`).\n" if self.a.strip else "")
               + f"\n"
               f"  These are boxes of bounded height (`‖s‖ ≤ n + 4`, `Re s ≥ 1/2 + 1/(2n+2)`), not the Riemann hypothesis.\n"
               f"  Nothing here uses `Classical.choice`.\n-/\n")
        imp = (f"import TDLean.Constructive.{self.cmod(g - 1)}\n" if g > 0 else "") + f"import TDLean.Constructive.{self.emod(g)}\nimport TDLean.Constructive.{'CxRHStrip' if self.a.strip else 'CxRHTile4'}\n\n"
        open(os.path.join(self.out, self.cmod(g) + '.lean'), 'w').write(doc + imp + AHDR + "\n".join(L) + "\n" + "\n".join(B) + FTR)
        G.update(leaves=nleaves, leaves_per_root=lpr, min_glow=float(ming), boxes=boxes, search_seconds=round(tsearch), top=float(top))
        self.save()
        print(f" group {g}: roots {i0}..{i1} (top {float(top):.3f}), {G['calls']} + {nleaves} kernel calls, leaves per root {lpr}, "
              f"least box bound {float(ming):.4g}, boxes {boxes}", flush=True)
        return G

    def run(self, top):
        a = self.a; nroots = 0
        while nroots * self.hR < top - self.s1: nroots += 1
        print(f"family {self.j}: strip [{self.s1}, {self.s2}], roots of height {self.hR}, KB = {self.KB} (least |G|_1 ~ {self.st['mn']:.4g}), "
              f"{nroots} roots up to {float(nroots * self.hR):.3f}", flush=True)
        g = 0
        while True:
            if g == len(self.st['groups']):
                i0 = len(self.st['roots'])
                if i0 >= nroots: break
                self.new_group(i0, nroots)
            G = self.st['groups'][g]
            if not a.survey:
                rd = self.chk.run(self.dmod(g))
                assert rd['exit'] == 0 and rd['errors'] == 0, "data module failed"
            if 'leaves' not in G or not os.path.exists(os.path.join(self.out, self.cmod(g) + '.lean')): self.cover(g)
            if a.check:
                re_ = self.chk.run(self.emod(g), info=dict(calls=G['calls'], kind='terms'))
                assert re_['exit'] == 0 and re_['errors'] == 0, "term module failed"
                ax = "".join(f"open TDLean.Constructive.Cx in\n#print axioms {x}S{n}\n" for n in G['boxes'][-1:] for x in ('band_tiles', 'rhTest_tiles', 'tileSys4_passes'))
                if a.strip: ax += f"open TDLean.Constructive.Cx in\n#print axioms strip_tiles{self.j}_{G['roots'][-1] + 1}\n"
                rc = self.chk.run(self.cmod(g), extra="\n" + ax, info=dict(calls=G['leaves'], kind='cover'))
                assert rc['exit'] == 0 and rc['errors'] == 0, "cover module failed"
                G['cost'] = dict(data_seconds=rd['seconds'], data_rss=rd['rss_gb'], terms_seconds=re_['seconds'], terms_rss=re_['rss_gb'],
                                 cover_seconds=rc['seconds'], cover_rss=rc['rss_gb'])
                self.save()
                print("COST", json.dumps(dict(g=g, top=G['top'], calls=G['calls'], leaves=G['leaves'], boxes=G['boxes'], **G['cost'])), flush=True)
            g += 1

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--top', type=float, required=True)
    ap.add_argument('--out', default=paths.scratch('band5'))
    ap.add_argument('--j', type=int, default=8); ap.add_argument('--mul', type=int, default=2)
    ap.add_argument('--nmin', type=int, default=32)
    ap.add_argument('--KB', type=int, default=None)
    ap.add_argument('--cap', type=float, default=0.3); ap.add_argument('--bud', type=int, default=12000)
    ap.add_argument('--floor', type=float, default=2.2)
    ap.add_argument('--err', type=float, default=0.004); ap.add_argument('--n0mul', type=float, default=3.0)
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--survey', action='store_true', help='plan, evaluate and search only: nothing is compiled or kernel-checked')
    ap.add_argument('--strip', action='store_true', help='also state the bound on the whole rectangle (Cx.StripBound) at the top of each group')
    ap.add_argument('--minw', type=int, default=12, help='the search stops splitting at width 2^-minw')
    ap.add_argument('--tmin', type=float, default=0.0035, help='floor of the error target of a root')
    ap.add_argument('--errfrac', type=float, default=None, help='Taylor error budget of a root as a fraction of its target (default: --err alone)')
    ap.add_argument('--wave', default='W762')
    ap.add_argument('--refine', action='store_true', help='refine the float minimum on the left edge (strips closer than about 1/1024)')
    a = ap.parse_args()
    assert not (a.survey and a.check)
    os.makedirs(a.out, exist_ok=True)
    Fam(a).run(a.top)

if __name__ == '__main__':
    main()
