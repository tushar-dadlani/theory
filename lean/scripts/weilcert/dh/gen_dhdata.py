"""Generate CxDHData.lean, CxDHLag{1,2,3}.lean, CxDHNeg.lean (W1192-W1196): the DH control certificate.
Python simulates the Lean interval recursion for c(n) exactly (Fractions); other tables carry slack."""
import sys, json, math
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 40
OUTDIR = sys.argv[1]
NTAB = 148          # n <= 148, m' = n-1 < 148
H = 36; MAXLAG = 108
D20 = 10 ** 20

def rdn(P, q): return Fr(math.floor(q * 2 ** P), 2 ** P)
def rup(P, q): return Fr(math.ceil(q * 2 ** P), 2 ** P)
def ivAdd(a, b): return (rdn(80, a[0] + b[0]), rup(80, a[1] + b[1]))
def ivS(c, i): return (c * i[0], c * i[1]) if c >= 0 else (c * i[1], c * i[0])
def ivMulR(i, j):
    return ivAdd(ivAdd(ivAdd((i[0] * j[0], i[0] * j[0]), ivS(i[0], (0, j[1] - j[0]))), ivS(j[0], (0, i[1] - i[0]))),
                 (0, (i[1] - i[0]) * (j[1] - j[0])))
def geRnd(I): return (rdn(60, I[0]), rup(60, I[1]))
def iva(a, b): return (a[0] + b[0], a[1] + b[1])
def ivNeg(a): return (-a[1], -a[0])

D22 = 10 ** 22
KI = (Fr(2840790438404122960271, D22), Fr(2840790438404122960294, D22))
def dhAI(n):
    r = n % 5
    return {1: (Fr(1), Fr(1)), 2: KI, 3: ivNeg(KI), 4: (Fr(-1), Fr(-1)), 0: (Fr(0), Fr(0))}[r]

# log brackets UI[k] for log(k+1), k = 0..148
UI = [(Fr(0), Fr(0))]
for k in range(1, NTAB + 1):
    L = mp.log(k + 1)
    UI.append((Fr(int(mp.floor(L * D20)) - 100, D20), Fr(int(mp.ceil(L * D20)) + 100, D20)))
def LB(n): return UI[n - 1]

# c table, exact simulation, outward rounded to 2^-50
Tc = [(Fr(0), Fr(0))] * (NTAB + 1)
def cStepI(n):
    acc = (Fr(0), Fr(0))
    for k in range(n):
        t = ivMulR(Tc[k], dhAI(n // k)) if (1 < k and n % k == 0) else (Fr(0), Fr(0))
        acc = geRnd(iva(acc, t))
    return geRnd(iva(geRnd(ivMulR(dhAI(n), LB(n))), ivNeg(acc)))
for n in range(1, NTAB + 1):
    I = cStepI(n)
    Tc[n] = (rdn(50, I[0]), rup(50, I[1]))
# check against float c(n)
sys.path.insert(0, '/home/dev/pureport/port308/dh/py')
import arith
cf = arith.coeffs(200)
for n in range(2, NTAB + 1):
    assert Tc[n][0] <= Fr(cf[n]) + Fr(1, 10 ** 9) and Fr(cf[n]) - Fr(1, 10 ** 9) <= Tc[n][1], n
print('max c width', float(max(t[1] - t[0] for t in Tc)), file=sys.stderr)

# PI[k] for c(k+1) (k+1)^{-1/2}, k = 0..147
PI = []
for k in range(NTAB):
    c = (Tc[k + 1][0] + Tc[k + 1][1]) / 2
    v = mp.mpf(c.numerator) / c.denominator / mp.sqrt(k + 1)
    d = mp.mpf(3) * mp.mpf(10) ** -14 + mp.mpf(10) ** -15 * abs(v)
    PI.append((Fr(int(mp.floor((v - d) * D20)), D20), Fr(int(mp.ceil((v + d) * D20)), D20)))

# lag values (Lean units = pi * python q), from the mp recomputation
nv = json.load(open('/home/dev/pureport/port308/dh/py/negvec_36_3.json'))
qs = [mp.mpf(x) for x in nv['q']]
D12 = 10 ** 12
DEL = mp.mpf(2) * mp.mpf(10) ** -9
TQ = []
for m in range(MAXLAG + 1):
    v = mp.pi * qs[m]
    TQ.append((Fr(int(mp.floor((v - DEL) * D12)), D12), Fr(int(mp.ceil((v + DEL) * D12)), D12)))

def lam(m):
    u = Fr(m, H)
    return [(u, 3), (u + 1, -2), (abs(u - 1), -2), (u + 2, Fr(1, 2)), (abs(u - 2), Fr(1, 2))]
def mG_of(m):
    for K in [20, 40, 80, 160, 320, 640, 1000, 1500]:
        S = sum(abs(c) * mp.e ** (-float(l) * (2 * (K + 1) + 1.5)) for l, c in lam(m) if l != 0)
        tail = S / (3 * (K + 0.75) ** 3)
        if mp.pi / 8 * tail < mp.mpf(2) * mp.mpf(10) ** -10:
            return K - 20
    raise Exception(m)
MG = [mG_of(m) for m in range(MAXLAG + 1)]
def cut(m): return 3 ** ((m + H - 1) // H + 2)
NU = [cut(m) if cut(m) <= NTAB else NTAB for m in range(MAXLAG + 1)]

# the vector and the final bound
cs = nv['c_times_1e6']; n = len(cs)
lo = hi = 0
for i in range(n):
    for j in range(n):
        a, b = TQ[abs(i - j)]
        p = cs[i] * cs[j]
        hi += p * (b if p >= 0 else a)
print('upper bound of <F,F> (Lean units, integer coefficients):', float(hi), file=sys.stderr)
BOUND = -130000000
assert hi < BOUND

def q(x):
    x = Fr(x)
    return f'⟨{x.numerator}, {x.denominator}, by decide⟩'
def pair(p): return f'({q(p[0])}, {q(p[1])})'
def qlist(name, L, doc):
    s = [f'/-- {doc} -/', f'def {name} : List (Q × Q) :=', '  [' + ',\n   '.join(pair(p) for p in L) + ']', '']
    return '\n'.join(s)

CTRL = '''  CONTROL, NOT PROGRESS ON RH. The Davenport–Heilbronn function is a function KNOWN TO VIOLATE ITS OWN Riemann
  hypothesis (zeros off the line); it has a functional equation of ζ's kind but no Euler product. The control
  (W1188–W1199) shows that the Weil-positivity criterion of moves 16–18 is a real constraint which the functional
  equation alone does not imply. Nothing here says anything about ζ; RH stays open.'''

# ---------------- CxDHData ----------------
L = []
L.append(f'''/-
  TDLean.Constructive.CxDHData -- **W1192: the shared data of the Davenport–Heilbronn certificate — brackets of
  `log n`, the table of `c(n)` and of `c(n) n^{{−½}}` for `n ≤ 148`, and the per-lag check lemma (the DH control, step 5)**.

{CTRL}

  * **`Cx.dhU_in`**: `log(k+1) ∈ dhUI k` for `k ≤ 148` (one `lnatOK` kernel check per entry, width `2·10⁻¹⁸`);
  * **`Cx.dhTc_in`**: `c(n) ∈ dhTc n` for `1 ≤ n ≤ 148` (`Cx.cDH_tab`; the table is the rounded interval recursion,
    simulated exactly by the generator and checked by the kernel);
  * **`Cx.dhPI_in`**: `c(n)·n^{{−½}} ∈ dhPIt (n−1)` for `n ≤ 148`;
  * **`Cx.dhq_cert`**, **`Cx.dhq_lag`**: per lag, certified prime-sum segments and one Boolean check give
    `q_DH(m/36) ∈ T` (`Cx.dhW_in`, `Cx.dhGt_in`, `Cx.dhChunks_in`, `Cx.dhPS_stop`).
  Generator: `/home/dev/pureport/port308/dh/gen/gen_dhdata.py`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHPair

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

theorem dh36 : 0 < 36 := by decide

/-! ## Tables -/
''')
L.append(qlist('dhUL', UI, 'Brackets of `log(k+1)`, `k = 0, …, 148`.'))
L.append('def dhUI (k : Nat) : Q × Q := dhUL.getD k (0, 0)\n')
L.append(qlist('dhTcL', Tc, 'The table of `c(n)`, `n = 0, …, 148` (entry 0 unused).'))
L.append('def dhTc (n : Nat) : Q × Q := dhTcL.getD n (0, 0)\n')
L.append(qlist('dhPIL', PI, 'Brackets of `c(k+1)·(k+1)^{−½}`, `k = 0, …, 147`.'))
L.append('def dhPIt (k : Nat) : Q × Q := dhPIL.getD k (0, 0)\n')
L.append('/-! ## Brackets of `log n` -/\n')
for k in range(1, NTAB + 1):
    L.append(f'theorem dhU_{k} : InIv (R.lnat {k}) (dhUI {k}) := lnat_in (by decide +kernel)')
L.append('')
L.append('theorem dhU_0 : InIv (R.lnat 0) (dhUI 0) :=\n  ⟨R.le_of_eqv (R.eqv_symm R.lnat_zero), R.le_of_eqv R.lnat_zero⟩\n')
L.append('/-- **`log(k+1) ∈ dhUI k`** for `k ≤ 148`. -/')
L.append('theorem dhU_in : ∀ k, k ≤ 148 → InIv (R.lnat k) (dhUI k)')
for k in range(NTAB + 1):
    L.append(f'  | {k}, _ => dhU_{k}')
L.append(f'  | n + {NTAB + 1}, h => absurd (Nat.le_trans (Nat.le_add_left {NTAB + 1} n) h) (by decide)')
L.append('')
L.append('/-! ## The table of `c(n)` -/\n')
L.append('theorem dhTc_ok : (List.range 147).all (fun i => cOKB dhTc (fun n => dhUI (n - 1)) (i + 2)) = true := by\n  decide +kernel\n')
L.append('''theorem dhTc_ge2 : ∀ n, 2 ≤ n → n ≤ 148 → InIv (cDH n) (dhTc n) :=
  cDH_tab dhTc (fun n => dhUI (n - 1)) 148 (fun n h2 hN => dhU_in (n - 1) (Nat.le_trans (Nat.sub_le n 1) hN))
    (fun n h2 hN => by
      have h := List.all_eq_true.1 dhTc_ok (n - 2) (List.mem_range.2 (by omega))
      rw [show n - 2 + 2 = n by omega] at h; exact h)

theorem dhTc_1 : InIv (cDH 1) (dhTc 1) :=
  dh_subB (cDH_step 1 dhTc (fun _ => (0, 0)) dhU_0 (fun d hd h1 _ => absurd (Nat.lt_trans h1 hd) (by decide)))
    (by decide +kernel)

/-- **`c(n) ∈ dhTc n`** for `1 ≤ n ≤ 148`. -/
theorem dhTc_in : ∀ n, 1 ≤ n → n ≤ 148 → InIv (cDH n) (dhTc n)
  | 0, h, _ => absurd h (by decide)
  | 1, _, _ => dhTc_1
  | n + 2, _, hN => dhTc_ge2 (n + 2) (Nat.le_add_left 2 n) hN

/-! ## The brackets of `c(n) n^{−½}` -/

def dhPIOK (k : Nat) : Bool :=
  negLoOK (invSucc 1 * (dhUI k).2) && negHiOK (invSucc 1 * (dhUI k).1) &&
    dhSubB (geRnd (ivMulR (dhTc (k + 1)) (negLo (invSucc 1 * (dhUI k).2), negHi (invSucc 1 * (dhUI k).1)))) (dhPIt k)

theorem dhPI_of (k : Nat) (hk : k < 148) (h : dhPIOK k = true) :
    InIv (cDH (k + 1) * R.exp (-(R.lnat k * R.ofQ (invSucc 1)))) (dhPIt k) := by
  simp only [dhPIOK, Bool.and_eq_true] at h
  exact dh_subB (geRnd_in (ivMulR_spec (dhTc_in (k + 1) (Nat.le_add_left 1 k) hk)
    (isq_in (dhU_in k (Nat.le_of_lt hk)) h.1.1 h.1.2))) h.2
''')
CH = 16
for a in range(0, NTAB, CH):
    b = min(a + CH, NTAB)
    L.append(f'theorem dhPI_ok{a} : (List.range {b - a}).all (fun i => dhPIOK (i + {a})) = true := by decide +kernel')
L.append('')
L.append('theorem dhPI_ok (k : Nat) (hk : k < 148) : dhPIOK k = true := by')
L.append('  ' + '\n  '.join(
    (f'rcases Nat.lt_or_ge k {min(a + CH, NTAB)} with h{a} | h{a}\n  · exact (by have h := List.all_eq_true.1 dhPI_ok{a} (k - {a}) (List.mem_range.2 (by omega)); rw [show k - {a} + {a} = k by omega] at h; exact h)')
    for a in range(0, NTAB, CH)))
L.append('  · exact absurd hk (by omega)')
L.append('')
L.append('''/-- **The shared facts** for `k < 148`: `c(k+1)(k+1)^{−½} ∈ dhPIt k` and `log(k+1) ∈ dhUI k`. -/
theorem dhShared (k : Nat) (hk : k < 148) :
    InIv (cDH (k + 1) * R.exp (-(R.lnat k * R.ofQ (invSucc 1)))) (dhPIt k) ∧ InIv (R.lnat k) (dhUI k) :=
  ⟨dhPI_of k hk (dhPI_ok k hk), dhU_in k (Nat.le_of_lt hk)⟩

/-- `log 149 ≥ 5`. -/
theorem dh_ln149 : R.Le (R.ofQ 5) (R.lnat 148) := R.le_trans (R.ofQ_le (by decide +kernel)) (dhU_in 148 (Nat.le_refl _)).1

/-! ## One lag -/

/-- **The per-lag check**: `q_DH(m/h) ∈ T` from one Boolean check (prime sum to `Nu`, digamma run of `20 + mG`). -/
theorem dhq_cert (h : Nat) (hh : 0 < h) (m : Nat) (PI UI : Nat → Q × Q) (Nu mG : Nat)
    (hS : R.Eqv (dhPS (cosL h hh m) (dhCutN h m)) (dhPS (cosL h hh m) Nu))
    (hsh : ∀ k, k < Nu → InIv (cDH (k + 1) * R.exp (-(R.lnat k * R.ofQ (invSucc 1)))) (PI k) ∧ InIv (R.lnat k) (UI k))
    {T : Q × Q}
    (hc : (ge3OK (cosL h hh m) && dhPSOK (cosL h hh m) UI Nu &&
      dhSubB (dhWI (cosL h hh m) (ge3GtI (cosL h hh m) mG) (dhPSI (cosL h hh m) PI UI Nu)) T) = true) :
    InIv (dhqN h hh m) T := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have hG := dhGt_in (cosL_pos h hh m) (cosL_abs h hh m) h1 mG
  have hP := dhPS_in (cosL h hh m) PI UI Nu hsh h2
  exact dh_subB (dhW_in (cosL h hh m) (cosL_pos h hh m) (cosL_abs h hh m) (dhCutN h m) hG
    (inIv_respects (R.eqv_symm hS) hP)) h3

/-- **One lag**: `q_DH(m/36) ∈ T` from the literal frequency list `L = cosL 36 m`, the prime sum in certified
  segments up to `Nw` (all frequencies `≤ λmax ≤ log(Nw+1)`, later terms vanish) and one Boolean check. -/
theorem dhq_lag (m : Nat) (L : List (Q × Q)) (hL : cosL 36 dh36 m = L) (Nw d mG : Nat) (lmax : Q)
    (hN : dhCutN 36 m = Nw + d) (hNw : Nw ≤ 148) (hk : dhKnotB L lmax = true) (hlm : Q.Le lmax (dhUI Nw).1)
    (cs : List (Nat × (Q × Q))) (hcN : dhCN cs = Nw) (hcs : dhChunksOK L 0 cs) {T : Q × Q}
    (hc : (ge3OK L && dhSubB (dhWI L (ge3GtI L mG) (dhCI (0, 0) cs)) T) = true) : InIv (dhqN 36 dh36 m) T := by
  subst hL
  simp only [Bool.and_eq_true] at hc
  have hG := dhGt_in (cosL_pos 36 dh36 m) (cosL_abs 36 dh36 m) hc.1 mG
  have hS0 := dhChunks_in (cosL 36 dh36 m) cs 0 (0, 0) (const_in 0) hcs
  rw [Nat.zero_add, hcN] at hS0
  have hstop : R.Eqv (dhPS (cosL 36 dh36 m) (dhCutN 36 m)) (dhPS (cosL 36 dh36 m) Nw) := by
    rw [hN]; exact dhPS_stop _ hk Nw (R.le_trans (R.ofQ_le hlm) (dhU_in Nw hNw).1) d
  exact dh_subB (dhW_in (cosL 36 dh36 m) (cosL_pos 36 dh36 m) (cosL_abs 36 dh36 m) (dhCutN 36 m) hG
    (inIv_respects (R.eqv_symm hstop) hS0)) hc.2
''')
L.append(qlist('dhTqL', TQ, 'Enclosures of `q_DH(m/36)` (Lean units), `m = 0, …, 108` (value `± 2·10⁻⁹`).'))
L.append('def dhTq (m : Nat) : Q × Q := dhTqL.getD m (0, 0)\n')
L.append('end Cx\n\nend TDLean.Constructive\n')
open(OUTDIR + '/CxDHData.lean', 'w').write('\n'.join(L))

# ---------------- lag files ----------------
# high-precision c(n) and prime terms
mp.mp.dps = 40
KK = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
AA = [0, mp.mpf(1), KK, -KK, mp.mpf(-1)]
cc = [mp.mpf(0)] * (NTAB + 2)
for nn in range(2, NTAB + 1):
    v = AA[nn % 5] * mp.log(nn)
    for dd in range(2, nn // 2 + 1):
        if nn % dd == 0: v -= cc[dd] * AA[(nn // dd) % 5]
    cc[nn] = v
def term(mm, mp1):  # Lean-units prime term pTDH for lag m (u = m/36), index m' (n = m'+1)
    n_ = mp1 + 1
    if n_ == 1: return mp.mpf(0)
    x = mp.log(n_)
    G = sum(mp.mpf(c.numerator) / c.denominator * max(mp.mpf(l.numerator) / l.denominator - x, 0) ** 3 / 6
            for l, c in [(Fr(l_), Fr(c_)) for l_, c_ in lam(mm)])
    return mp.pi * cc[n_] / mp.sqrt(n_) * G
CS = 6
DC = mp.mpf(2) * mp.mpf(10) ** -12
def lmax(mm): return Fr(mm + 72, 36)
def Nw_of(mm):
    lm = lmax(mm)
    for N_ in range(1, NTAB + 1):
        if UI[N_][0] >= lm: return N_
    raise Exception(mm)
def qe(x):
    x = Fr(x); return f'⟨{x.numerator}, {x.denominator}, by decide⟩'
def lamlean(mm):
    out = []
    for l, c in lam(mm):
        l = Fr(l); c = Fr(c)
        cq = {Fr(3): 'mq 3', Fr(-2): '-mq 2', Fr(1, 2): 'invSucc 1'}[c]
        out.append(f'(⟨{l.numerator * (36 // l.denominator)}, 36, by decide⟩, {cq})')
    return '[' + ', '.join(out) + ']'
groups = [(0, 18), (18, 36), (36, 54), (54, 72), (72, 90), (90, MAXLAG + 1)]
NCH = 0
for gi, (a, b) in enumerate(groups):
    w = 1193 + gi; name = f'CxDHLag{gi + 1}'
    P = [f'''/-
  TDLean.Constructive.{name} -- **W{w}: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = {a}, …, {b - 1}`
  (the DH control)**.

{CTRL}

  Per lag `m`: the literal frequency list `dhL_m = cosL 36 m` (`rfl`), the prime sum over `n ≤ Nw` in certified
  segments of at most {CS} terms (one kernel check each, `Cx.dhSeg_cert`), and one check for the conductor and
  digamma terms (`Cx.dhq_lag`). Generator: `/home/dev/pureport/port308/dh/gen/gen_dhdata.py`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHData

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx
''']
    for mm in range(a, b):
        Nw = Nw_of(mm); dd = cut(mm) - Nw
        assert dd >= 0 and Nw <= NTAB
        P.append(f'def dhL_{mm} : List (Q × Q) := {lamlean(mm)}\n')
        P.append(f'theorem dhL_{mm}_eq : cosL 36 dh36 {mm} = dhL_{mm} := rfl\n')
        chunks = []
        st = 0; j = 0
        while st < Nw:
            bsz = min(CS, Nw - st)
            v = sum(term(mm, k) for k in range(st, st + bsz))
            C = (Fr(int(mp.floor((v - DC) * 10 ** 15)), 10 ** 15), Fr(int(mp.ceil((v + DC) * 10 ** 15)), 10 ** 15))
            P.append(f'theorem dhC_{mm}_{j} : InIv (dhPSseg dhL_{mm} {st} {bsz}) {pair(C)} :=\n'
                     f'  dhSeg_cert dhL_{mm} dhPIt dhUI {st} {bsz} (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)\n')
            chunks.append((bsz, C)); st += bsz; j += 1; NCH += 1
        P.append(f'def dhCS_{mm} : List (Nat × (Q × Q)) :=\n  [' + ',\n   '.join(f'({bsz}, {pair(C)})' for bsz, C in chunks) + ']\n')
        hcs = '⟨' + ', '.join(f'dhC_{mm}_{j}' for j in range(len(chunks))) + ', trivial⟩'
        P.append(f'theorem dhLag_{mm} : InIv (dhqN 36 dh36 {mm}) (dhTq {mm}) :=\n'
                 f'  dhq_lag {mm} dhL_{mm} dhL_{mm}_eq {Nw} {dd} {MG[mm]} {qe(lmax(mm))} (by decide) (by decide) (by decide +kernel)\n'
                 f'    (by decide +kernel) dhCS_{mm} rfl {hcs} (by decide +kernel)\n')
    P.append('end Cx\n\nend TDLean.Constructive\n')
    open(OUTDIR + f'/{name}.lean', 'w').write('\n'.join(P))
print('chunks', NCH, file=sys.stderr)

# ---------------- final ----------------
# rows: exact simulation of dhRowI dhTq i dhF, widened by 1e-6
def rowI(i):
    acc = (Fr(0), Fr(0))
    for j in reversed(range(n)):
        a_, b_ = TQ[abs(i - j)]
        acc = geRnd(iva(ivMulR((Fr(cs[j]), Fr(cs[j])), (a_, b_)), acc))
    return acc
SL = Fr(1, 10 ** 6)
ROWS = []
for i in range(n):
    r = rowI(i)
    ROWS.append((Fr(math.floor((r[0] - SL) * 10 ** 6), 10 ** 6), Fr(math.ceil((r[1] + SL) * 10 ** 6), 10 ** 6)))
acc = (Fr(0), Fr(0))
for i in reversed(range(n)):
    acc = geRnd(iva(ivMulR((Fr(cs[i]), Fr(cs[i])), ROWS[i]), acc))
print('rows upper bound', float(acc[1]), file=sys.stderr)
assert acc[1] <= BOUND
Fq = ',\n   '.join(f'({j}, {c})' for j, c in enumerate(cs))
N = [f'''/-
  TDLean.Constructive.CxDHNeg -- **W1199: a certified NEGATIVE value of the Davenport–Heilbronn Weil pairing —
  `⟨F, F⟩_DH < 0` for an explicit 109-shift vector (the DH control, final step)**.

{CTRL}

  * **`Cx.dhF`**: the vector `F = Σ_{{j=0}}^{{108}} c_j δ_{{j/36}}` (integer coefficients `c_j = 10⁶·c̃_j`, `|c̃_j| ≤ 1`,
    the rounded minimal eigenvector of the Gram matrix of `q_DH` on the lattice `j/36`, span 3; it oscillates at
    the frequency `≈ 85.7` of the off-line zero `0.8085 + 85.699i` of the DH function);
  * **`Cx.dhTq_in`**: `q_DH(m/36) ∈ dhTq m` for `m ≤ 108` (W1193–W1198); rows `Cx.dhR_i` (one kernel check each)
    and `Cx.dhRows_in`;
  * **`Cx.dh_wflow_neg`**: **`dhP 36 F F ≤ −130000000`** (Lean units `π·⟨F, F⟩`; numerically
    `π·(−4.3223·10⁻⁵)·10¹² ≈ −1.358·10⁸`; `Σ c_j² ≈ 3.28·10¹³`, so `⟨F,F⟩/(q(0)Σc²) ≈ −1.34·10⁻⁴`);
  * **`Cx.dh_not_pos`**: hence `¬ ∀ G, 0 ≤ dhP 36 G G` — the DH analogue of the positivity side of
    `rh_iff_wflow_pos` FAILS. By the classical explicit formula for the DH function (not formalised) this pairing
    equals `Σ_ρ H(γ) A(γ) A(−γ)` over the DH zeros, and the negative value comes from its off-line zeros.

  Meaning: positivity of the arithmetic Weil pairing is a real constraint; it does not follow from the shape of the
  data (functional equation, Γ-factor, conductor, Dirichlet coefficients of `−f′/f`). For ζ it is equivalent to RH
  (`rh_iff_wflow_pos`), which stays OPEN; this module says nothing about ζ.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHLag1
import TDLean.Constructive.CxDHLag2
import TDLean.Constructive.CxDHLag3
import TDLean.Constructive.CxDHLag4
import TDLean.Constructive.CxDHLag5
import TDLean.Constructive.CxDHLag6

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-- **The vector** `F = Σ_j c_j δ_{{j/36}}` (shift index `j`, integer coefficient `c_j`). -/
def dhF : List (Int × Q) :=
  [{Fq}]

/-- **`q_DH(m/36) ∈ dhTq m`** for `m ≤ 108`. -/
theorem dhTq_in : ∀ m, m ≤ 108 → InIv (dhqN 36 dh36 m) (dhTq m)''']
for m in range(MAXLAG + 1):
    N.append(f'  | {m}, _ => dhLag_{m}')
N.append(f'  | n + {MAXLAG + 1}, h => absurd (Nat.le_trans (Nat.le_add_left {MAXLAG + 1} n) h) (by decide)')
N.append('''
/-! ## Rows -/

/-- Row facts `⟨δ_{n_i}, G⟩ ∈ R_i` along `F`. -/
def dhRowsOK (G : List (Int × Q)) : List (Int × Q) → List (Q × Q) → Prop
  | [], _ => True
  | (n, _) :: F, R :: Rs => InIv (dhRow 36 dh36 n (dhVQ G)) R ∧ dhRowsOK G F Rs
  | _ :: _, [] => False

def dhRowsI : List (Int × Q) → List (Q × Q) → Q × Q
  | (_, c) :: F, R :: Rs => geRnd (iva (ivMulR (c, c) R) (dhRowsI F Rs))
  | _, _ => (0, 0)

theorem dhRows_in (G : List (Int × Q)) :
    ∀ (F : List (Int × Q)) (Rs : List (Q × Q)), dhRowsOK G F Rs → InIv (dhP 36 dh36 (dhVQ F) (dhVQ G)) (dhRowsI F Rs)
  | [], _, _ => const_in 0
  | (_, c) :: F, R :: Rs, ⟨hR, hRs⟩ => geRnd_in (iva_spec (ivMulR_spec (const_in c) hR) (dhRows_in G F Rs hRs))
  | _ :: _, [], h => h.elim
''')
for i in range(n):
    N.append(f'theorem dhR_{i} : InIv (dhRow 36 dh36 {i} (dhVQ dhF)) {pair(ROWS[i])} :=\n'
             f'  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in {i} dhF (by decide +kernel)) (by decide +kernel)\n')
N.append('/-- The row enclosures. -/\ndef dhRs : List (Q × Q) :=\n  [' + ',\n   '.join(pair(r) for r in ROWS) + ']\n')
hr = '⟨' + ', '.join(f'dhR_{i}' for i in range(n)) + ', trivial⟩'
N.append(f'''theorem dhRs_ok : dhRowsOK dhF dhF dhRs := {hr}

theorem dhF_val : Q.Le (dhRowsI dhF dhRs).2 ({BOUND}) := by decide +kernel

/-- **The DH pairing is negative at `F`**: `⟨F, F⟩_DH ≤ −130000000` (Lean units). A control; RH stays open. -/
theorem dh_wflow_neg : R.Le (dhP 36 dh36 (dhVQ dhF) (dhVQ dhF)) (R.ofQ ({BOUND})) :=
  R.le_trans (dhRows_in dhF dhF dhRs dhRs_ok).2 (R.ofQ_le dhF_val)

/-- **The DH analogue of Weil positivity fails**: not every vector has a nonnegative DH pairing. -/
theorem dh_not_pos : ¬ (∀ G : DHV, R.Le (R.ofQ 0) (dhP 36 dh36 G G)) := fun h =>
  absurd (R.ofQ_le_reflect (R.le_trans (h (dhVQ dhF)) dh_wflow_neg)) (by decide)

end Cx

end TDLean.Constructive
''')
open(OUTDIR + '/CxDHNeg.lean', 'w').write('\n'.join(N))
print('MG', MG, file=sys.stderr)
print('NU', NU, file=sys.stderr)
