/-
  TDLean.Constructive.CxBk -- **D34 (Selberg): the bound `‖K₁‖ + ‖K₃‖ ≤ B` on `[0, S₀]`**.

  From W517 (`K1_bd`, `K3_bd`) and the line box (W498): for `0 ≤ x ≤ S₀` with `S₀ + R_b ≤ A′`,
  **`‖K₁(x)‖ + ‖K₃(x)‖ ≤ Σ|c|e^{θ/4} + Σ|c|·2e^{(S₀+R_b)/4}·(K+1)/(N₁+1)`** (`Cx.Bk_bd`), discharging the `B`
  hypothesis of W532–W534.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxM2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Bk
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hm hA hy1 in
/-- **`‖K₁‖ + ‖K₃‖ ≤ B` on `[0, S₀]`.** -/
theorem Bk_bd (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (c θ : Nat → Nat → R) (N N1 : Nat) {Rb S0 : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (hSA : S0 + Rb ≤ A') (x : R) (h0 : R.Le (R.ofQ 0) x)
    (h2 : R.Le x (R.ofQ (mq S0))) :
    R.Le (norm (K1f yq c θ N x) + norm (K3T A hy0 hcos yq c θ N N1 x))
      (R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * R.exp (R.ofQ (invSucc 3) * θ a b)) N) N +
        R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * R.ofQ (mq (S0 + Rb)))))
          N) N * (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1))) := by
  have hx : R.Le (R.abs x) (R.ofQ (mq S0)) := R.le_of_eqv_of_le (R.abs_of_nonneg h0) h2
  have hC1 : R.Le (R.ofQ 0) (R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * R.exp (R.ofQ (invSucc 3) * θ a b)) N) N) :=
    sumR_nonneg' (fun a => sumR_nonneg' (fun b => R.mul_nonneg (R.abs_nonneg _) (R.exp_nonneg _)) N) N
  have k1 := K1_bd yq c θ N x
  have e1 : R.Le (R.exp (-(R.ofQ (invSucc 3) * x))) (R.ofQ 1) :=
    R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) h0))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))) (R.le_of_eqv R.exp_zero)
  have k1' := R.le_trans k1 (R.le_trans (R.mul_le_mul_left' hC1 e1) (R.le_of_eqv (RE.eqv
    [R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * R.exp (R.ofQ (invSucc 3) * θ a b)) N) N]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)))
  have hbox : ∀ a b, a ≤ N → b ≤ N → sBox A y0 ⟨x + -θ a b, R.ofQ yq⟩ := fun a b ha hb =>
    line_box A hy hm hA hy1 yq hyq (rabsdiff_le hx (hθ a b ha hb) (by omega))
  have k3 := K3_bd A hy0 hcos yq c θ N N1 x hbox
  have k3' := R.le_trans k3 (R.mul_le_mul_nonneg (R.sumR_le fun a ha => R.sumR_le fun b hb =>
    R.mul_le_mul_left' (R.abs_nonneg _) (R.mul_le_mul_left' (mq_nn 2) (R.exp_mono (R.mul_le_mul_left'
      (R.ofQ_le (invSucc_nonneg 3)) (R.le_trans (R.le_abs_self' _) (rabsdiff_le hx (hθ a b ha hb) (Nat.le_refl _)))))))
    (R.mul_nonneg (mq_nn _) (R.ofQ_le (invSucc_nonneg _))))
  exact R.add_le_add k1' k3'

end Bk

end Cx

end TDLean.Constructive
