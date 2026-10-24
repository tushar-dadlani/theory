/-
  TDLean.Constructive.CxEFDecay -- **W342: EF11a, the test function decays like `1/|Im s|²`**.

  * `Cx.kern_bd_farM`: `‖kern p q m z‖ ≤ 2/D` for any clamp `m ≥ 1` when `|Im z − q| ≥ D ≥ 1`;
  * **`Cx.gm_decay`**: `‖g_m(s)‖ ≤ X · 2X^c · (2/D)²` for `Re s ≤ c` and `|Im s| ≥ D`, `g_m(s) = X·X^s/(s(s+1))`.

  This is the factor that makes the boundary pieces of the explicit formula at height `T` small: the top and
  bottom edges carry `X^{c+1}/T²`, and the left edge sums `Σ_k sup_k |G′/G| / y_k²`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFGm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖kern p q m z‖ ≤ 2/D`** when `|Im z − q| ≥ D ≥ 1`, for any clamp `m = E′ + 1`. -/
theorem kern_bd_farM {px py : Q} {D E' : Nat} (hD : 1 ≤ D) {z : Cx}
    (h : R.Le (R.ofQ (mq D)) (R.abs (z.im + -R.ofQ py))) :
    R.Le (norm (kern px py (E' + 1) z)) (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD))) := by
  have h1 : Q.Le (invSucc 0) (mq D) := by unfold Q.Le invSucc mq ofInt; push_cast; omega
  have hfar : Far px py 0 z := Or.inr (R.le_trans (R.ofQ_le h1) h)
  have hm := kern_mul (far_dsq (Nat.zero_le E') hfar)
  have hd : R.Le (R.ofQ (mq D)) (norm (z + -ctr px py)) := by
    change R.Le _ (R.abs (z.re + -R.ofQ px) + R.abs (z.im + -R.ofQ py))
    exact R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (z.im + -R.ofQ py)] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))
  exact norm_invW_le hm (mq_pos D hD) hd

theorem abs_im0 {z : Cx} {D : Nat} (h : R.Le (R.ofQ (mq D)) (R.abs z.im)) :
    R.Le (R.ofQ (mq D)) (R.abs (z.im + -R.ofQ 0)) :=
  R.le_trans h (R.le_of_eqv (R.abs_respects (RE.eqv [z.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
    fun v => by qr2)))

/-- **The decay of the test function**: `‖g_m(s)‖ ≤ X · 2X^c · (2/D)²` for `Re s ≤ c`, `|Im s| ≥ D ≥ 1`. -/
theorem gm_decay (N E' : Nat) {D : Nat} (hD : 1 ≤ D) {c : Q} {s : Cx} (hre : R.Le s.re (R.ofQ c))
    (him : R.Le (R.ofQ (mq D)) (R.abs s.im)) :
    R.Le (norm (gm N (E' + 1) s))
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.exp (R.ofQ c * R.lnat N)) *
        (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD)) * R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD)))) := by
  have hA : R.Le (norm (ofR (R.ofQ (mq (N + 1))))) (R.ofQ (mq (N + 1))) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
  have hE := ePow_bd (reℓ_le_pos (R.lnat_nonneg N) hre)
  have k0 := kern_bd_farM (px := 0) (E' := E') hD (abs_im0 him)
  have k1 := kern_bd_farM (px := -1) (E' := E') hD (abs_im0 him)
  have hk0 : R.Le (R.ofQ 0) (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD))) :=
    R.le_trans (norm_nonneg _) k0
  unfold gm pkm
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hA hE (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _))) (R.le_trans (norm_mul_le _ _) (rmul_le2 k0 k1 hk0 (norm_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (norm_nonneg _))

end Cx

end TDLean.Constructive
