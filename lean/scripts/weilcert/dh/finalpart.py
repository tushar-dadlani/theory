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
