/-
  TDLean.Constructive.CxWire1 -- **F3 (Selberg): moving the kernel between boxes, and truncating its range**.

  `K(x) = Σ c_{ab}H(x − θ_{ab} + iy)` is the same on two boxes wherever both contain the shifted line (`Cx.Kmol_box`, from
  `Cx.HT_box`). With the box-free decay `|H| ≤ b_HD e^{1/4}e^{−|x|/4}` (`Cx.Hline_bd`), the transform integral over
  `[−(U+D), U+D]` is within **`4·2Σ|c|·b_line e^{−c₀/4}·D`** of the one over `[−U, U]`, `U = c₀ + R_b` (`Cx.Fsum_trunc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDgen

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The kernel does not depend on the box.** -/
theorem Kmol_box (A₁ A₂ : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
    (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
    (hy : Q.Le y0 2) {A₁' A₂' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA₁ : A₁' + 1 ≤ A₁) (hA₂ : A₂' + 1 ≤ A₂)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (c θ : Nat → Nat → R) (N : Nat) {Rb X : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq X)))
    (h1 : X + Rb ≤ A₁') (h2 : X + Rb ≤ A₂') :
    Eqv (Kmol A₁ hy0 hcos yq c θ N x) (Kmol A₂ hy0 hcos yq c θ N x) :=
  dsum_congr_le N fun a ha => dsum_congr_le N fun b hb => mul_respects (eqv_refl _)
    (HT_box hy0 hcos hy0 hcos (line_box A₁ hy hm hA₁ hy1 yq hyq (rabsdiff_le hx (hθ a b ha hb) h1))
      (line_box A₂ hy hm hA₂ hy1 yq hyq (rabsdiff_le hx (hθ a b ha hb) h2)))

section Tr
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (c θ : Nat → Nat → R) (N : Nat)

include hy hm hA hy1 hyq in
/-- `|K(x)| ≤ Σ|c|·b_line e^{−c₀/4}` for `c₀ + R_b ≤ |x| ≤ M`. -/
theorem Kmol_tail {Rb M : Nat} (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (hM : M + Rb ≤ A')
    {c0 : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hc : R.Le (R.ofQ (mq (c0 + Rb))) (R.abs x)) :
    R.Le (norm (Kmol A hy0 hcos yq c θ N x))
      (R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0))))) N) N) := by
  refine R.le_trans (norm_dsum_le _ N) (R.sumR_le fun a ha => R.le_trans (norm_dsum_le _ N) (R.sumR_le fun b hb => ?_))
  refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.mul_le_mul_left' (R.abs_nonneg _) ?_)
  exact Hline_bd A hy0 hcos hy hm hA hy1 yq hyq (θ a b) (hθ a b ha hb) (rabsdiff_le hx (hθ a b ha hb) hM) hc

include hy hH hm hA hy1 hyq in
/-- **Truncating the transform's range**: `[−(U+D), U+D]` versus `[−U, U]`, `U = c₀ + R_b`. -/
theorem Fsum_trunc {Rb M : Nat} (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (hM : M + Rb ≤ A')
    (t : R) {T : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T))) {U D c0 : Nat} (hU1 : 1 ≤ U) (hD : 1 ≤ D) (hUD : U + D ≤ M)
    (hcU : c0 + Rb = U) :
    R.Le (norm (intI (Fsum A hy0 hcos yq c θ N t) (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hM t hT)
        (negmq_abs_le' hUD) (mq_abs_le' hUD) +
      -intI (Fsum A hy0 hcos yq c θ N t) (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hM t hT)
        (negmq_abs_le' (show U ≤ M by omega)) (mq_abs_le' (show U ≤ M by omega))))
      (R.ofQ (mq 4) * ((R.ofQ (mq 2) * R.sumR (fun a => R.sumR (fun b => R.abs (c a b) *
        (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0))))) N) N) * R.ofQ (mq D))) := by
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.sumR (fun a => R.sumR (fun b => R.abs (c a b) *
      (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0))))) N) N) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (sumR_nonneg' (fun a => sumR_nonneg' (fun b => R.mul_nonneg (R.abs_nonneg _)
      (R.mul_nonneg (bline_nonneg A C0) (R.exp_nonneg _))) N) N)
  refine intI_ext_close _ (fun x y h => eqv_trans (Fsum_eq A hy0 hcos yq c θ N t x) (eqv_trans (mul_respects
    (Kmol_resp A hy0 hcos yq c θ N h) (phH_resp2 t h)) (eqv_symm (Fsum_eq A hy0 hcos yq c θ N t y)))) hU1 hD hUD hB0 fun y h1 h2 => ?_
  have hyM : R.Le (R.abs y) (R.ofQ (mq M)) := R.le_trans h2 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hUD)))
  have hK := Kmol_tail A hy0 hcos hy hm hA hy1 yq hyq c θ N hθ hM hyM (c0 := c0) (by rw [hcU]; exact h1)
  refine R.le_of_eqv_of_le (norm_respects (Fsum_eq A hy0 hcos yq c θ N t y)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 hK (phH_norm _ _) (sumR_nonneg' (fun a => sumR_nonneg' (fun b => R.mul_nonneg (R.abs_nonneg _)
      (R.mul_nonneg (bline_nonneg A C0) (R.exp_nonneg _))) N) N) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0))))) N) N]
    (e1 := .mul (.var 0) (.const (mq 2))) (e2 := .mul (.const (mq 2)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA

end Tr

end Cx

end TDLean.Constructive
