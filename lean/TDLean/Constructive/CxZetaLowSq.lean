/-
  TDLean.Constructive.CxZetaLowSq -- **`|ζ(s)|² ≥ 1/(j + 2)²` on `Re s ≥ 1 + 1/(j+1)`** (W736).

  The modulus form of `Cx.zeta_lower_mu`: from `ζ(s) · Σ μ(n) n^{−s} = 1` (`Cx.zeta_muSer`) and the triangle
  inequality in `normSq` form with real bounds (`Cx.normSq_add_leR`), `|Σ_{n ≤ N} μ(n) n^{−s}| ≤ Σ_{n ≤ N} n^{−σ₀}
  ≤ j + 2` (`σ₀ = 1 + 1/(j+1)`), so `|Σ μ(n) n^{−s}|² ≤ (j + 2)²` (`Cx.normSq_muSer_le`) and
  **`|ζ(s)|² ≥ 1/(j + 2)²`** (`Cx.zeta_lower_sq`). At `σ = 11/10` this is `|ζ| ≥ 1/11`, against `‖ζ‖₁ ≥ 1/24` from
  the `ℓ¹` bound (`Cx.zeta_lower`), which also loses a factor `2` in `|·|² ≥ ‖·‖₁²/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMuSeries
import TDLean.Constructive.CxGammaHolo
import TDLean.Constructive.CxRSDisk
import TDLean.Constructive.CxLowPt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `a·b ≤ x y` for `|a| ≤ x`, `|b| ≤ y` (real bounds). -/
theorem dot_leR {a b : Cx} {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y)
    (ha : R.Le (normSq a) (x * x)) (hb : R.Le (normSq b) (y * y)) :
    R.Le (a.re * b.re + a.im * b.im) (x * y) := by
  have h1 : R.Le ((a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im)) (normSq a * normSq b) :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [(a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))) (R.eqv_symm (lagrange_id a b))
  have h2 : R.Le (normSq a * normSq b) ((x * y) * (x * y)) :=
    R.le_trans (rmul_le2 ha hb (R.mul_self_nonneg _) (normSq_nonneg b))
      (R.le_of_eqv (RE.eqv [x, y] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun _ => by qringc))
  exact R.le_trans (R.le_abs_self' _) (le_of_sq_le_nn (R.mul_nonneg hx hy) (R.abs_nonneg _)
    (R.le_of_eqv_of_le (st_abs_sq _) (R.le_trans h1 h2)))

/-- **The triangle inequality in `normSq` form, real bounds.** -/
theorem normSq_add_leR {a b : Cx} {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y)
    (ha : R.Le (normSq a) (x * x)) (hb : R.Le (normSq b) (y * y)) :
    R.Le (normSq (a + b)) ((x + y) * (x + y)) := by
  have hd := dot_leR hx hy ha hb
  have e1 : R.Eqv (normSq (a + b))
      (normSq a + normSq b + ((a.re * b.re + a.im * b.im) + (a.re * b.re + a.im * b.im))) :=
    RE.eqv [a.re, a.im, b.re, b.im]
      (e1 := .add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
        (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))))
      fun v => by qringc
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add (R.add_le_add ha hb) (R.add_le_add hd hd)) (R.le_of_eqv ?_))
  exact RE.eqv [x, y] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by qringc

section Ser
variable {j : Nat} {s : Cx} (hs : ZHalf j s)

/-- `σ₀ = 1 + 1/(j+1)`. -/
abbrev sg0 (j : Nat) : R := R.ofQ 1 + R.ofQ (invSucc j)

include hs in
/-- `|μ(n) n^{−s}|² ≤ (n^{−σ₀})²`. -/
theorem normSq_muT_le (m : Nat) :
    R.Le (normSq (muT s m)) (R.rpowNeg (sg0 j) m * R.rpowNeg (sg0 j) m) := by
  have hA : R.Le (normSq (cxInt (TDLean.Factor.FactorGraph.muNat (m + 1)))) (R.ofQ 1) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 (norm_cxInt_mu (m + 1)) (norm_cxInt_mu (m + 1))
      (R.ofQ_le (by decide)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
        (e2 := .const 1) fun v => by simp only [RE.ev]; exact qmul_one _)))
  have ea : R.Eqv (-(s * ofR (R.lnat m))).re (-(s.re * R.lnat m)) :=
    RE.eqv [s.re, s.im, R.lnat m] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  have hB : R.Le (normSq (npow s m)) (R.rpowNeg (sg0 j) m * R.rpowNeg (sg0 j) m) := by
    refine R.le_of_eqv_of_le (normSq_exp _) (R.le_trans (R.exp_mono (R.add_le_add
      (R.le_of_eqv_of_le ea (R.neg_le_neg (R.mul_le_mul_nonneg hs (R.lnat_nonneg m))))
      (R.le_of_eqv_of_le ea (R.neg_le_neg (R.mul_le_mul_nonneg hs (R.lnat_nonneg m)))))) (R.le_of_eqv (R.exp_add _ _)))
  refine R.le_of_eqv_of_le (normSq_mul _ _) (R.le_trans (rmul_le2 hA hB (R.ofQ_le (by decide)) (normSq_nonneg _))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (sg0 j) m * R.rpowNeg (sg0 j) m] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun v => by qringc)))

/-- The real partial sums `P N = Σ_{n ≤ N} n^{−σ₀}`. -/
def rP (j : Nat) (N : Nat) : R := (dsum (fun n => ofR (R.rpowNeg (sg0 j) n)) N).re

theorem rP_nonneg (j : Nat) : ∀ N, R.Le (R.ofQ 0) (rP j N)
  | 0 => R.rpow_nonneg _ 0
  | N + 1 => R.add_nn (rP_nonneg j N) (R.rpow_nonneg _ (N + 1))

/-- `P N ≤ j + 2`. -/
theorem rP_le (j N : Nat) : R.Le (rP j N) (R.ofQ (mq (j + 2))) := by
  have hg : ∀ n, R.Le (norm (ofR (R.rpowNeg (sg0 j) n))) (R.ofQ 1 * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) := fun n =>
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.rpow_nonneg _ n)))
      (R.le_of_eqv (RE.eqv [R.rpowNeg (sg0 j) n] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc))
  have h := dsum_le_real' (R.ofQ_le (by decide)) hg N
  refine R.le_trans (re_le_norm _) (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (mq (j + 2)))) (e2 := .const (mq (j + 2))) fun v => by qringc

include hs in
/-- `|Σ_{n ≤ N} μ(n) n^{−s}|² ≤ P N²`. -/
theorem normSq_dsum_muT : ∀ N, R.Le (normSq (dsum (muT s) N)) (rP j N * rP j N)
  | 0 => normSq_muT_le hs 0
  | N + 1 => normSq_add_leR (rP_nonneg j N) (R.rpow_nonneg _ (N + 1)) (normSq_dsum_muT N) (normSq_muT_le hs (N + 1))

include hs in
/-- **`|Σ μ(n) n^{−s}|² ≤ (j + 2)²`**. -/
theorem normSq_muSer_le : R.Le (normSq (muSer j s hs)) (R.ofQ (mq (j + 2) * mq (j + 2))) := by
  refine R.le_of_le_add_small (c := 4 * (j + 2) + 4) fun k => ?_
  have e := dLim_spec (muT_dbound hs) k (dμ 2 j k) (Nat.le_refl _)
  change R.Le (norm (dsum (muT s) (dμ 2 j k) + -muSer j s hs)) _ at e
  have hS := normSq_dsum_muT hs (dμ 2 j k)
  generalize dsum (muT s) (dμ 2 j k) = S at e hS
  have hP := rP_le j (dμ 2 j k)
  have hP0 := rP_nonneg j (dμ 2 j k)
  generalize rP j (dμ 2 j k) = P at hS hP hP0
  have hS' : R.Le (normSq S) (R.ofQ (mq (j + 2)) * R.ofQ (mq (j + 2))) :=
    R.le_trans hS (rmul_le2 hP hP (R.le_trans hP0 hP) hP0)
  have he0 : Q.Le 0 (invSucc k + invSucc k) := Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k)
  have hD : R.Le (normSq (-(S + -muSer j s hs))) (R.ofQ (invSucc k + invSucc k) * R.ofQ (invSucc k + invSucc k)) := by
    have en := norm_neg (S + -muSer j s hs)
    exact R.le_trans (normSq_le_norm_sq _) (rmul_le2 (R.le_of_eqv_of_le en e) (R.le_of_eqv_of_le en e)
      (R.ofQ_le he0) (norm_nonneg _))
  have hsum := normSq_add_leR (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le he0) hS' hD
  have eM : Eqv (S + -(S + -muSer j s hs)) (muSer j s hs) :=
    ⟨RE.eqv [S.re, (muSer j s hs).re] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
      fun v => by qringc,
     RE.eqv [S.im, (muSer j s hs).im] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
      fun v => by qringc⟩
  refine R.le_of_eqv_of_le (normSq_respects (eqv_symm eM)) (R.le_trans hsum ?_)
  -- `(B + e)² = B² + e(2B + e) ≤ B² + e(2B + 2) = B² + (4B + 4)/(k + 1)`
  have he2 : Q.Le (invSucc k + invSucc k) (mq 2) := by
    have h1 := invSucc_le_one k
    refine Q.le_trans (Q.add_le_add h1 h1) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt; decide
  have hm : R.Le (R.ofQ (invSucc k + invSucc k) * (R.ofQ (mq (j + 2)) + R.ofQ (mq (j + 2)) + R.ofQ (invSucc k + invSucc k)))
      (R.ofQ (invSucc k + invSucc k) * (R.ofQ (mq (j + 2)) + R.ofQ (mq (j + 2)) + R.ofQ (mq 2))) :=
    R.mul_le_mul_left' (R.ofQ_le he0) (R.add_le_add (R.le_refl _) (R.ofQ_le he2))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (mq (j + 2) * mq (j + 2)))) hm)
    (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .mul (.add (.const (mq (j + 2))) (.const (invSucc k + invSucc k)))
        (.add (.const (mq (j + 2))) (.const (invSucc k + invSucc k))))
      (e2 := .add (.const (mq (j + 2) * mq (j + 2))) (.mul (.const (invSucc k + invSucc k))
        (.add (.add (.const (mq (j + 2))) (.const (mq (j + 2)))) (.const (invSucc k + invSucc k))))) fun v => by qringc
  · refine RE.eqv [] (e1 := .add (.const (mq (j + 2) * mq (j + 2))) (.mul (.const (invSucc k + invSucc k))
        (.add (.add (.const (mq (j + 2))) (.const (mq (j + 2)))) (.const (mq 2)))))
      (e2 := .add (.const (mq (j + 2) * mq (j + 2))) (.const (ofInt ((4 * (j + 2) + 4 : Nat) : Int) * invSucc k))) fun v => ?_
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

include hs in
/-- **`|ζ(s)|² ≥ 1/(j + 2)²`** on `Re s ≥ 1 + 1/(j+1)`. -/
theorem zeta_lower_sq : R.Le (R.ofQ (invSucc ((j + 2) * (j + 2) - 1))) (normSq (zeta j s hs)) := by
  have h1 : R.Eqv (normSq (zeta j s hs) * normSq (muSer j s hs)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects (zeta_muSer hs)) (R.eqv_trans (normSq_ofR _)
      (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; exact qmul_one _)))
  have hB : R.Le (R.ofQ 1) (normSq (zeta j s hs) * R.ofQ (mq (j + 2) * mq (j + 2))) :=
    R.le_of_eqv_of_le (R.eqv_symm h1) (R.mul_le_mul_left' (normSq_nonneg _) (normSq_muSer_le hs))
  have hk : (j + 2) * (j + 2) - 1 + 1 = (j + 2) * (j + 2) := by
    have : 1 ≤ (j + 2) * (j + 2) := Nat.mul_pos (by omega) (by omega)
    omega
  generalize normSq (zeta j s hs) = Z at hB ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc ((j + 2) * (j + 2) - 1)))
    (e2 := .mul (.const (invSucc ((j + 2) * (j + 2) - 1))) (.const 1)) fun v => by qringc))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) hB) (R.le_of_eqv ?_))
  refine RE.eqv [Z] (e1 := .mul (.const (invSucc ((j + 2) * (j + 2) - 1)))
    (.mul (.var 0) (.const (mq (j + 2) * mq (j + 2))))) (e2 := .var 0) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  rw [Int.natCast_sub (Nat.mul_pos (by omega : 0 < j + 2) (by omega : 0 < j + 2))]; push_cast; iring

end Ser

end Cx

end TDLean.Constructive
