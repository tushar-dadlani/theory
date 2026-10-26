/-
  TDLean.Constructive.CxPlanch4 -- **P1d (Selberg): the truncated Gaussian kernel is a Gaussian of width `1/W`**.

  With `E + 1 = W²` and `N + 1 = (q+1)W`: the constant `C = ∫_ℝ e^{−t²/W²}` has `|C| ≤ 16W + ε_N` (`gCst_bdW`, from
  `gauss_window` at frequency `0` and W492's `gauss_int_le`), so the kernel
  **`|∫_{−(N+1)}^{N+1} e^{−t²/W²}e^{itx/2} dt| ≤ e^{−aY²}(16W + ε_N) + ε_N`** with `Y = −x(E+1)/4` (`gker_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section GKer
variable {E W q N : Nat} (hE : E + 1 = W * W) (hW : 1 ≤ W) (hN : N + 1 = q * W + W) (hEN : E ≤ N)

theorem rabs0_mq0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
  R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))

theorem gPh0_eq (u : R) : Eqv (gPh E (R.ofQ 0) u) (gWt E u) := by
  show Eqv (gEa (R.ofQ (invSucc E)) u * exp (cHt u * ofR (R.ofQ 0))) (gEa (R.ofQ (invSucc E)) u)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects ⟨?_, ?_⟩) exp_zero)) (Cx.mul_one _)
  · exact RE.eqv [(cHt u).re, (cHt u).im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .const 0) fun _ => by simp only [RE.ev]; qeq
  · exact RE.eqv [(cHt u).re, (cHt u).im] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
      (e2 := .const 0) fun _ => by simp only [RE.ev]; qeq

include hE hW hN in
/-- `|∫_{−(N+1)}^{N+1} e^{−t²/W²}| ≤ 16W`. -/
theorem gI0_bd : R.Le (norm (intI (gPh E (R.ofQ 0)) (gPh_loc E _ rabs0_mq0 (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))))
    (R.ofQ (mq (16 * W))) := by
  have hM : q * W + W ≤ N + 1 := by omega
  have h := gauss_int_le hE hW q (N + 1) hM
  rw [intI_eq_of_eq _ _ _ (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) (by rw [hN]) (by rw [hN])] at h
  exact R.le_of_eqv_of_le (norm_respects (intI_congr _ _ _ _ _ _ gPh0_eq)) h

include hE hW hN hEN in
/-- **`|C| ≤ 16W + ε_N`** for the Gaussian constant `C = ∫_ℝ e^{−t²/W²}`. -/
theorem gCst_bdW : R.Le (norm (gCst E)) (R.ofQ (mq (16 * W)) + gw8 E N) := by
  have hY : R.Le (R.abs (gY E (R.ofQ 0))) (R.ofQ (mq ((0 + 1) * (E + 1)))) :=
    gY_bd E 0 _ (R.le_trans rabs0_mq0 (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
  have gw := gauss_window hEN hY (gPh_loc E _ rabs0_mq0) (gPh_tdecay E _)
  have he : Eqv (ofR (R.exp (-(R.ofQ (invSucc E) * (gY E (R.ofQ 0) * gY E (R.ofQ 0)))))) (ofR (R.ofQ 1)) := by
    refine ofR_respects' (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
    exact RE.eqv [] (e1 := .neg (.mul (.const (invSucc E)) (.mul (.neg (.mul (.const 0) (.const (mq (E + 1) * invSucc 3))))
      (.neg (.mul (.const 0) (.const (mq (E + 1) * invSucc 3))))))) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA
  have hL : Eqv (ofR (R.exp (-(R.ofQ (invSucc E) * (gY E (R.ofQ 0) * gY E (R.ofQ 0))))) * gCst E) (gCst E) :=
    eqv_trans (mul_respects he (eqv_refl _)) (one_mulC _)
  have hI := gI0_bd hE hW hN
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm hL)) (R.le_trans (tri_norm _ (intI (gPh E (R.ofQ 0))
    (gPh_loc E _ rabs0_mq0 (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)))) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (negsub_alg _ _)) (norm_neg _)) gw) hI) ?_
  exact R.le_of_eqv (RE.eqv [gw8 E N] (e1 := .add (.var 0) (.const (mq (16 * W)))) (e2 := .add (.const (mq (16 * W))) (.var 0))
    fun _ => by simp only [RE.ev]; qeqA)

include hE hW hN hEN in
/-- **The kernel**: `|∫_{−(N+1)}^{N+1} e^{−t²/W²}e^{itx/2} dt| ≤ e^{−aY²}(16W + ε_N) + ε_N`. -/
theorem gker_bd (x : R) {X : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq X))) {Yb : Nat} (hY : R.Le (R.abs (gY E x)) (R.ofQ (mq Yb)))
    {M : Nat} (hM : N + 1 ≤ M) :
    R.Le (norm (intI (gPh E x) (gPh_loc E x hx M) (negmq_abs_le' hM) (mq_abs_le' hM)))
      (R.exp (-(R.ofQ (invSucc E) * (gY E x * gY E x))) * (R.ofQ (mq (16 * W)) + gw8 E N) + gw8 E N) := by
  have gw := gauss_window hEN hY (gPh_loc E x hx) (gPh_tdecay E x)
  have e : Eqv (intI (gPh E x) (gPh_loc E x hx M) (negmq_abs_le' hM) (mq_abs_le' hM))
      (intI (gPh E x) (gPh_loc E x hx (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) :=
    intI_congr _ _ _ _ _ _ fun _ => eqv_refl _
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (tri_norm _ (ofR (R.exp (-(R.ofQ (invSucc E) * (gY E x * gY E x)))) *
    gCst E)) ?_)
  refine R.le_trans (R.add_le_add gw (R.le_of_eqv (norm_ofR_mul _ _))) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _))
    (R.eqv_refl _))) (R.mul_le_mul_left' (R.exp_nonneg _) (gCst_bdW hE hW hN hEN)))) ?_
  exact R.le_of_eqv (RE.eqv [gw8 E N, R.exp (-(R.ofQ (invSucc E) * (gY E x * gY E x))) * (R.ofQ (mq (16 * W)) + gw8 E N)]
    (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)

end GKer

end Cx

end TDLean.Constructive
