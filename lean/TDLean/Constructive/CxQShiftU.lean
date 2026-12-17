/-
  TDLean.Constructive.CxQShiftU -- **W1121: a lower bound for `s⁴·κ·ĝ(z(w))` on `Re s ≥ 1/(K+1)`** (move 16, option B,
  step 2, T7 of route T, part 4).

  With `z = z(w) = −2iw + i/2` and `s = 2w − 1/2` (`iz = s`):
  * `z⁴ĝ(z) = 6 − 4(e^{iz} + e^{−iz}) + e^{2iz} + e^{−2iz}` (`Cx.spH_S0_closed`) `= e^{2s}(1 − e^{−s})⁴` (`Cx.qlb_hat`);
  * `‖e^s‖ ≥ 1/(2eB(B)+1)` (`Cx.exp_neg_low`), `Re e^{−s} ≤ e^{−σ} ≤ 1 − σ₀/2` (`Cx.normSq_exp`,
    `Cx.one_sub_ge_exp`), so `‖1 − e^{−s}‖ ≥ σ₀/2`;
  * `κ = −i·2πi·¼ = π/2`, `‖κ‖ ≥ 1` (`Cx.pi_ge_cert`);
  * **`Cx.qlb_u4`**: `‖s⁴·(κ·ĝ(z(w)))‖ ≥ 1/(qlbK K B + 1)` for `1/(K+1) ≤ Re s ≤ 1`, `‖s‖ ≤ B`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftQ
import TDLean.Constructive.CxWeilEdgeLow
import TDLean.Constructive.CxPiCert
import TDLean.Constructive.CxHardyNum
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem qlb_zs (w : Cx) : Eqv (cI * (wC * w + wD)) (qns w) := by
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (mul_respects qz_wC (eqv_refl _)) qz_wD)) ?_
  exact CE.eqv [w] (e1 := .mul .ci (.add (.mul (.mul (.const (-mq 2)) .ci) (.var 0)) (.mul (.const (invSucc 1)) .ci)))
    (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.const (-invSucc 1))) (fun v => by cering) (fun v => by cering)

theorem qlb_four {z s : Cx} (h : Eqv (cI * z) s) : Eqv (z * z * z * z) (s * s * s * s) := by
  have e : Eqv z (-(cI * (cI * z))) :=
    CE.eqv [z] (e1 := .var 0) (e2 := .neg (.mul .ci (.mul .ci (.var 0)))) (fun v => by cering) (fun v => by cering)
  have e2 : Eqv z (-(cI * s)) := eqv_trans e (neg_respects (mul_respects (eqv_refl _) h))
  refine eqv_trans (mul_respects (mul_respects (mul_respects e2 e2) e2) e2) ?_
  exact CE.eqv [s] (e1 := .mul (.mul (.mul (.neg (.mul .ci (.var 0))) (.neg (.mul .ci (.var 0)))) (.neg (.mul .ci (.var 0))))
      (.neg (.mul .ci (.var 0))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (fun v => by cering) (fun v => by cering)

theorem qlb_hat_alg (u v : Cx) :
    Eqv (u * u * ((ofR (R.ofQ 1) + -v) * (ofR (R.ofQ 1) + -v) * (ofR (R.ofQ 1) + -v) * (ofR (R.ofQ 1) + -v)))
      (hatP u v + (v * u + -ofR (R.ofQ 1)) * ((v * u + ofR (R.ofQ 1)) * (v * v + ofR (R.ofQ (-mq 4)) * v +
        ofR (R.ofQ (mq 6))) + ofR (R.ofQ (-mq 4)) * u)) :=
  CE.eqv [u, v]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.add (.const 1) (.neg (.var 1))) (.add (.const 1) (.neg (.var 1))))
      (.add (.const 1) (.neg (.var 1)))) (.add (.const 1) (.neg (.var 1)))))
    (e2 := .add (.add (.add (.const (mq 6)) (.mul (.const (-mq 4)) (.add (.var 0) (.var 1))))
        (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.mul (.add (.mul (.var 1) (.var 0)) (.neg (.const 1))) (.add (.mul (.add (.mul (.var 1) (.var 0)) (.const 1))
        (.add (.add (.mul (.var 1) (.var 1)) (.mul (.const (-mq 4)) (.var 1))) (.const (mq 6))))
        (.mul (.const (-mq 4)) (.var 0)))))
    (fun v => by cering) (fun v => by cering)

/-- `hatP(u, v) = u²(1 − v)⁴` when `vu = 1`. -/
theorem qlb_hat {u v : Cx} (h : Eqv (v * u) (ofR (R.ofQ 1))) :
    Eqv (hatP u v) (u * u * ((ofR (R.ofQ 1) + -v) * (ofR (R.ofQ 1) + -v) * (ofR (R.ofQ 1) + -v) * (ofR (R.ofQ 1) + -v))) := by
  refine eqv_symm (eqv_trans (qlb_hat_alg u v) ?_)
  have z : Eqv (v * u + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects h (eqv_refl _)) (show Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) from
      ⟨RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
       RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩)
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects z (eqv_refl _))) ?_
  exact eqv_trans (add_respects (eqv_refl _) (CE.eqv [(v * u + ofR (R.ofQ 1)) * (v * v + ofR (R.ofQ (-mq 4)) * v +
      ofR (R.ofQ (mq 6))) + ofR (R.ofQ (-mq 4)) * u] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
      (fun v => by cering) (fun v => by cering))) (CE.eqv [hatP u v] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))

/-- **`s⁴·ĝ(z(w)) = e^{2s}(1 − e^{−s})⁴`.** -/
theorem qlb_s4 (w : Cx) :
    Eqv (qns w * qns w * qns w * qns w * adW S0.adm w)
      (exp (qns w) * exp (qns w) * ((ofR (R.ofQ 1) + -exp (-qns w)) * (ofR (R.ofQ 1) + -exp (-qns w)) *
        (ofR (R.ofQ 1) + -exp (-qns w)) * (ofR (R.ofQ 1) + -exp (-qns w)))) := by
  have hz := qlb_zs w
  show Eqv (qns w * qns w * qns w * qns w * spH S0.L (wC * w + wD)) _
  refine eqv_trans (mul_respects (eqv_symm (qlb_four hz)) (eqv_refl _)) (eqv_trans (spH_S0_closed _) ?_)
  have e1 : Eqv (exp (cI * (wC * w + wD))) (exp (qns w)) := exp_respects hz
  have e2 : Eqv (exp (-cI * (wC * w + wD))) (exp (-qns w)) :=
    exp_respects (eqv_trans (CE.eqv [wC * w + wD] (e1 := .mul (.neg .ci) (.var 0)) (e2 := .neg (.mul .ci (.var 0)))
      (fun v => by cering) (fun v => by cering)) (neg_respects hz))
  refine eqv_trans (show Eqv (hatP (exp (cI * (wC * w + wD))) (exp (-cI * (wC * w + wD)))) (hatP (exp (qns w)) (exp (-qns w)))
    from add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects e1 e2)))
      (add_respects (mul_respects e1 e1) (mul_respects e2 e2))) ?_
  exact qlb_hat (exp_neg_mul _)

/-! ## The factors -/

theorem qlb_mul {a b : Cx} {ca cb : Nat} (ha : R.Le (R.ofQ (invSucc ca)) (norm a)) (hb : R.Le (R.ofQ (invSucc cb)) (norm b)) :
    R.Le (R.ofQ (invSucc (cmW 1 (cmW ca cb)))) (norm (a * b)) :=
  R.le_trans (R.ofQ_le (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (Q.le_refl _)))) (R.le_trans (R.le_of_eqv (R.eqv_trans
    (R.eqv_symm (ofQ_mulE _ _)) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mulE _ _))))) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 ha hb (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))))
      (norm_mul_ge a b)))

theorem qlb_exp {s : Cx} {B : Nat} (hB : R.Le (norm s) (R.ofQ (mq B))) :
    R.Le (R.ofQ (invSucc (2 * eB B))) (norm (exp s)) :=
  R.le_of_le_of_eqv (exp_neg_low (R.le_of_eqv_of_le (norm_neg s) hB))
    (norm_respects (exp_respects (CE.eqv [s] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by cering)
      (fun v => by cering))))

/-- **`‖1 − e^{−s}‖ ≥ 1/(2K+2)`** for `Re s ≥ 1/(K+1)`. -/
theorem qlb_one_sub {s : Cx} {K : Nat} (hre : R.Le (R.ofQ (invSucc K)) s.re) :
    R.Le (R.ofQ (invSucc (2 * K + 1))) (norm (ofR (R.ofQ 1) + -exp (-s))) := by
  have hn : R.Eqv (normSq (exp (-s))) (R.exp (-s.re) * R.exp (-s.re)) :=
    R.eqv_trans (normSq_exp (-s)) (R.exp_add _ _)
  have hsq : R.Le ((exp (-s)).re * (exp (-s)).re) (normSq (exp (-s))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [(exp (-s)).re * (exp (-s)).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))
  have hab : R.Le (R.abs (exp (-s)).re) (R.exp (-s.re)) :=
    le_of_sq_le_nn (R.exp_nonneg _) (R.abs_nonneg _) (R.le_trans (R.le_of_eqv (abs_sq_eqv _))
      (R.le_trans hsq (R.le_of_eqv hn)))
  have h2 : R.Eqv (R.ofQ 2 * R.ofQ (invSucc (2 * K + 1))) (R.ofQ (invSucc K)) :=
    RE.eqv [] (e1 := .mul (.const 2) (.const (invSucc (2 * K + 1)))) (e2 := .const (invSucc K)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; push_cast; iring
  have he1 : R.Le (R.exp (-s.re)) (R.exp (-(R.ofQ 2 * R.ofQ (invSucc (2 * K + 1))))) :=
    R.exp_mono (R.neg_le_neg (R.le_trans (R.le_of_eqv h2) hre))
  have he2 : R.Le (R.exp (-(R.ofQ 2 * R.ofQ (invSucc (2 * K + 1))))) (R.ofQ 1 + -R.ofQ (invSucc (2 * K + 1))) :=
    one_sub_ge_exp (c := 2) (θ := invSucc 1) (by decide) (R.ofQ_le (invSucc_anti (by omega))) (invSucc_le_one 1)
      (by decide) (R.ofQ_le (invSucc_nonneg _)) (R.le_refl _)
  have hv : R.Le (exp (-s)).re (R.ofQ 1 + -R.ofQ (invSucc (2 * K + 1))) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans hab (R.le_trans he1 he2))
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (Cx.abs_re_le _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * K + 1)))
    (e2 := .add (.const 1) (.neg (.add (.const 1) (.neg (.const (invSucc (2 * K + 1))))))) fun v => by
      simp only [RE.ev]; generalize invSucc (2 * K + 1) = a; qk_ring)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hv))

/-- `κ = π/2`, `‖κ‖ ≥ 1`. -/
theorem qlb_kappa : R.Le (R.ofQ (invSucc 0)) (norm qnκ) := by
  have e : R.Eqv qnκ.re (R.pi * R.ofQ (invSucc 1)) :=
    RE.eqv [R.pi] (e1 := .neg (.add (.mul (.const 0) (.add (.mul (.const 0) (.const (invSucc 3)))
        (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))) (.neg (.mul (.const 1) (.add (.mul (.const 0) (.const 0))
        (.mul (.mul (.const 2) (.var 0)) (.const (invSucc 3))))))))
      (e2 := .mul (.var 0) (.const (invSucc 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (Cx.abs_re_le _))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  refine R.le_trans ?_ (R.mul_le_mul_nonneg pi_ge_cert (R.ofQ_le (invSucc_nonneg 1)))
  exact R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) ((qpiL + qpiL) * invSucc 1))) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))

/-- The constant of the lower bound. -/
def qlbK (K B : Nat) : Nat :=
  cmW 1 (cmW 0 (cmW 1 (cmW (cmW 1 (cmW (2 * eB B) (2 * eB B)))
    (cmW 1 (cmW (cmW 1 (cmW (cmW 1 (cmW (2 * K + 1) (2 * K + 1))) (2 * K + 1))) (2 * K + 1))))))

theorem qlb_u4_alg (s κ a : Cx) : Eqv (s * s * s * s * (κ * a)) (κ * (s * s * s * s * a)) :=
  CE.eqv [s, κ, a] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **`‖s⁴·(κ·ĝ(z(w)))‖ ≥ 1/(qlbK K B + 1)`** for `Re s ≥ 1/(K+1)`, `‖s‖ ≤ B`. -/
theorem qlb_u4 {w : Cx} {K B : Nat} (hre : R.Le (R.ofQ (invSucc K)) (qns w).re) (hB : R.Le (norm (qns w)) (R.ofQ (mq B))) :
    R.Le (R.ofQ (invSucc (qlbK K B))) (norm (qns w * qns w * qns w * qns w * (qnκ * adW S0.adm w))) := by
  have hu := qlb_exp hB
  have h1 := qlb_one_sub hre
  have hA := qlb_mul hu hu
  have hW := qlb_mul (qlb_mul (qlb_mul h1 h1) h1) h1
  have hAW := qlb_mul hA hW
  have h4 : R.Le (R.ofQ (invSucc (cmW 1 (cmW (cmW 1 (cmW (2 * eB B) (2 * eB B)))
      (cmW 1 (cmW (cmW 1 (cmW (cmW 1 (cmW (2 * K + 1) (2 * K + 1))) (2 * K + 1))) (2 * K + 1)))))))
      (norm (qns w * qns w * qns w * qns w * adW S0.adm w)) :=
    R.le_of_le_of_eqv hAW (norm_respects (eqv_symm (qlb_s4 w)))
  exact R.le_of_le_of_eqv (qlb_mul qlb_kappa h4) (norm_respects (eqv_symm (qlb_u4_alg _ _ _)))

end Cx

end TDLean.Constructive
