/-
  TDLean.Constructive.CxLExpl4 -- **W1367: `L′(s, χ) = −Σ χ(n) log n · n^{−s}` and `−L′/L(s, χ) = Σ χ(n)Λ(n)n^{−s}`**
  (move 21, explicit formula, step E3b).

  UNCONDITIONAL. For coefficients with `‖a(n)‖ ≤ 1`, on the half-plane `Re s ≥ 1 + 1/(j+1)`:
  * `Cx.ltw_rem`: the per-term second-order remainder of `a(n)n^{−s}` is `a(n)` times that of `n^{−s}`
    (`Cx.zterm_rem`), so it has the same bound;
  * **`Cx.lch_hasDeriv`**: `s ↦ Σ a(n)n^{−s}` (`Cx.lchS`) is differentiable with derivative
    `Cx.lchS' = Σ a(n)·(−log n · n^{−s})`, by term-by-term differentiation (`Cx.series_hasDeriv`);
  * `Cx.lchS'_eq`: `L′ = −Σ a(n) log n · n^{−s}`; with W1366, **`Cx.lamChi_logd`**: `(Σ a(n)Λ(n)n^{−s})·L = −L′`,
    and **`Cx.lamChi_logd_div`**: `Σ a(n)Λ(n)n^{−s} = −L′/L` wherever `L` is apart from `0` (for a character, `L` is
    apart from `0` on the whole half-plane by `Cx.lchChar_lower`).
  The right edge of the explicit-formula contour is therefore a Dirichlet series in the arithmetic data `χΛ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl3
import TDLean.Constructive.CxTermwise
import TDLean.Constructive.CxLineSeries
import TDLean.Constructive.CxZetaDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem negL_alg (x : Cx) : Eqv (- -x) x :=
  CE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem ltw_alg (A P1 P0 G h : Cx) : Eqv (A * P1 + -(A * P0) + -((A * G) * h)) (A * (P1 + -P0 + -(G * h))) :=
  CE.eqv [A, P1, P0, G, h]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

section
variable {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (j : Nat)

/-- The twisted terms `a(n) n^{−s}` and their derivatives `a(n)·(−log n · n^{−s})`. -/
abbrev ltf (a : Nat → Cx) : Nat → Cx → Cx := fun n s => a n * npow s n
abbrev ltf' (a : Nat → Cx) : Nat → Cx → Cx := fun n s => a n * gterm s n

include ha in
theorem ltf_bd : ∀ s, ZHalf j s → DBound (fun n => ltf a n s) (1 * 2) (2 * j + 1) :=
  fun _ hs => lchT_bound2 ha hs

include ha in
theorem ltf'_bd : ∀ s, ZHalf j s → DBound (fun n => ltf' a n s) (2 * (8 * j + 8)) (2 * j + 1) :=
  fun _ hs => dbound_cmul1 (c := a) (f := gterm _) ha (gterm_bound hs)

include ha in
/-- **The per-term remainder** of `a(n) n^{−s}`. -/
theorem ltw_rem : ∀ n s h, ZHalf j s → ZHalf j (s + h) → R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))) →
    R.Le (norm (ltf a n (s + h) + -ltf a n s + -(ltf' a n s * h)))
      ((norm h * norm h * R.ofQ (mq (zC0 j))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) := by
  intro n s h hs _ hh
  refine R.le_of_eqv_of_le (norm_respects (ltw_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of (ha n))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (zterm_rem hs hh n)) (R.le_of_eqv ?_)))
  generalize norm h = η
  generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n = ρ
  exact RE.eqv [η, ρ] (e1 := .mul (.const (mq 1)) (.mul (.mul (.const (mq (zC0 j))) (.mul (.var 0) (.var 0)))
      (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (zC0 j)))) (.var 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- `L(s) = Σ a(n) n^{−s}` on `Re s ≥ 1 + 1/(j+1)`. -/
def lchS (s : Cx) (hs : ZHalf j s) : Cx := sF (ltf a) (ltf_bd ha j) s hs

/-- `L′(s) = Σ a(n)·(−log n · n^{−s})`. -/
def lchS' (s : Cx) (hs : ZHalf j s) : Cx := sF' (ltf' a) (ltf'_bd ha j) s hs

/-- **`L(s, a)` is differentiable on `Re s ≥ 1 + 1/(j+1)`**, with the termwise derivative. -/
theorem lch_hasDeriv :
    HasDerivOnD (ZHalf j) (fun s hs => lchS ha j s hs) (fun s hs => lchS' ha j s hs)
      (fun k => zC0 j * (2 * j + 1 + 2) * (k + 1) + (4 * j + 3)) :=
  series_hasDeriv (D := ZHalf j) (ltf a) (ltf' a) (ltf_bd ha j) (ltf'_bd ha j) (ltw_rem ha j)

theorem lchS_eq {s : Cx} (hs : ZHalf j s) : Eqv (lchS ha j s hs) (lchD ha hs) :=
  dLim_congr _ _ fun _ => eqv_refl _

theorem ltf'_neg (s : Cx) (n : Nat) : Eqv (ltf' a n s) (-logTa a s n) :=
  CE.eqv [a n, ofR (R.lnat n), npow s n] (e1 := .mul (.var 0) (.neg (.mul (.var 1) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **`L′(s) = −Σ a(n) log n · n^{−s}`.** -/
theorem lchS'_eq {s : Cx} (hs : ZHalf j s) : Eqv (lchS' ha j s hs) (-dLim (logTa a s) (logTa_bound ha hs)) := by
  have hn : DBound (fun n => -logTa a s n) (2 * (8 * j + 8)) (2 * j + 1) := fun n =>
    R.le_of_eqv_of_le (norm_neg _) (logTa_bound ha hs n)
  exact eqv_trans (dLim_congr _ hn (ltf'_neg s)) (dLim_neg (logTa_bound ha hs) hn)

end

/-- **`(Σ a(n)Λ(n)n^{−s}) · L(s) = −L′(s)`** for completely multiplicative `a`, `‖a‖ ≤ 1`. -/
theorem lamChi_logd {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a) {j : Nat}
    {s : Cx} (hs : ZHalf j s) :
    Eqv (dLim (lamTa a s) (lamTa_bound ha hs) * lchS ha j s hs) (-lchS' ha j s hs) :=
  eqv_trans (mul_respects (eqv_refl _) (lchS_eq ha j hs)) (eqv_trans (lamChi_series ha hcm hs)
    (eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_symm (lchS'_eq ha j hs)))))

theorem solve_mulL {X L Y : Cx} (h : Eqv (X * L) Y) (a : Apart0 L) : Eqv X (Y * inv L a) :=
  eqv_trans (eqv_symm (mul_one_eqv X)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (mul_inv L a)))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects h (eqv_refl _))))

/-- **`Σ a(n)Λ(n)n^{−s} = −L′(s)/L(s)`** wherever `L(s)` is apart from `0`. -/
theorem lamChi_logd_div {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a) {j : Nat}
    {s : Cx} (hs : ZHalf j s) (aL : Apart0 (lchS ha j s hs)) :
    Eqv (dLim (lamTa a s) (lamTa_bound ha hs)) (-lchS' ha j s hs * inv _ aL) :=
  solve_mulL (lamChi_logd ha hcm hs) aL

end Cx

end TDLean.Constructive
