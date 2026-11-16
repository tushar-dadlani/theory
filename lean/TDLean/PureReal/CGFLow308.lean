/-
  TDLean.PureReal.CGFLow308 -- **H311: the `Γ`-factor of `ξ` is bounded below above height 2, with no axioms at all** (the parts of `TDLean.Constructive.CxGFLow` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave411.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamFac308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem gfl_sub_add : ∀ {n : Nat}, 1 ≤ n → n - 1 + 1 = n
  | _ + 1, _ => rfl

theorem inv2m_eqv (a b : Nat) :
    R.Eqv (R.ofQ (invSucc ((a + 1) * (b + 1) - 1))) (R.ofQ 1 * (R.ofQ (invSucc a) * R.ofQ (invSucc b))) := by
  have hk : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
    gfl_sub_add (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le a)) (Nat.succ_le_succ (Nat.zero_le b)))
  refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_mulE _ _))
    (R.ofQ_mulE _ _)))
  generalize (a + 1) * (b + 1) - 1 = k at hk
  show Z.Eqv (1 * (1 * (Z.ofNat (a + 1) * Z.ofNat (b + 1)))) ((1 * (1 * 1)) * Z.ofNat (k + 1))
  rw [hk]
  pring

/-- `ρ ≤ Im z ⇒ ρ ≤ ‖z‖`. -/
theorem le_norm_im {z : C} {q : Q} (h : R.Le (R.ofQ q) z.im) : R.Le (R.ofQ q) (n1 z) :=
  R.le_trans h (R.le_trans (R.le_abs_self' _) (abs_im_le z))

theorem normSq_ge2 {z : C} (h : R.Le (R.ofQ (qn 2)) (n1 z)) : R.Le (R.ofQ (qn 2)) (normSq z) := by
  have hh : R.Le (R.ofQ (invSucc 1) * (n1 z * n1 z)) (normSq z) :=
    R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (norm_sq_le_two z))
      (RE.eqv [normSq z] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.var 0))) (e2 := .var 0) fun v => by
        show Q.Eqv (invSucc 1 * (qn 2 * v 0)) (v 0)
        generalize v 0 = u; pring)
  refine R.le_trans ?_ hh
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1))
    (rmul_le2 h h (n1_nonneg z) (R.ofQ_le (Q.ofNat_nonneg _))))
  exact RE.eqv [] (e1 := .const (qn 2)) (e2 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.const (qn 2)))) fun v => by
    show Q.Eqv (qn 2) (invSucc 1 * (qn 2 * qn 2)); decide

/-- **`|2w(w − ½)|² ≥ 1`** when `‖w‖ ≥ 2` and `‖w − ½‖ ≥ 2`. -/
theorem poly_low2 {w : C} (h1 : R.Le (R.ofQ (qn 2)) (n1 w)) (h2 : R.Le (R.ofQ (qn 2)) (n1 (w + -hf))) :
    R.Le (R.ofQ 1) (normSq (ofR (R.ofQ 2) * (w * (w + -hf)))) := by
  have a1 := normSq_ge2 h1
  have a2 := normSq_ge2 h2
  have hp := rmul_le2 a1 a2 (normSq_nn _) (R.ofQ_le (Q.ofNat_nonneg _))
  have e : R.Eqv (normSq (ofR (R.ofQ 2) * (w * (w + -hf)))) (R.ofQ 2 * R.ofQ 2 * (normSq w * normSq (w + -hf))) :=
    R.eqv_trans (normSq_mul _ _) (R.mul_respects (RE.eqvQ [] (e1 := .add (.mul (.const 2) (.const 2)) (.mul (.const 0) (.const 0)))
      (e2 := .mul (.const 2) (.const 2)) (by decide +kernel)) (normSq_mul _ _))
  refine R.le_trans ?_ (R.le_trans (R.mul_le_mul_left (R.mul_self_nonneg (R.ofQ 2)) hp) (R.le_of_eqv (R.eqv_symm e)))
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .const 1) fun _ => Q.eqv_refl' _)
    (R.le_trans (R.ofQ_le (by decide : Q.Le 1 (2 * 2 * (qn 2 * qn 2)))) (R.le_of_eqv
      (RE.eqv [] (e1 := .const (2 * 2 * (qn 2 * qn 2))) (e2 := .mul (.mul (.const 2) (.const 2)) (.mul (.const (qn 2)) (.const (qn 2))))
        fun _ => Q.eqv_refl' _)))

/-- The constant of `C.GFd_low`. -/
abbrev gfLowC (S K : Nat) : Nat := ((E1 ^ (8 * K) - 1) + 1) * (GLA S + 1) - 1

theorem im_sub_hf_ge {w : C} {q : Q} (h : R.Le (R.ofQ q) w.im) : R.Le (R.ofQ q) (w + -hf).im :=
  R.le_trans h (R.le_of_eqv (RE.eqvQ [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) (by decide +kernel)))

/-- **`|G(w)| ≥ 1/(E₁^{8K}(GLA S + 1))`** for `1/4 ≤ Re w ≤ K`, `Im w ≥ 2`. -/
theorem GFd_low {j S K : Nat} {w : C} (hw : GD j S w) (hre : R.Le (R.ofQ (invSucc 3)) w.re)
    (hreK : R.Le w.re (R.ofQ (qn K))) (him : R.Le (R.ofQ (qn 2)) w.im) :
    R.Le (R.ofQ (invSucc (gfLowC S K))) (n1 (GFd j S w hw)) := by
  have hP : R.Le (R.ofQ 1) (normSq (Pw w)) := poly_low2 (le_norm_im him) (le_norm_im (im_sub_hf_ge him))
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg 3)) hre
  have hE := exp_lpi_low h0 hreK
  have hG : R.Le (R.ofQ (invSucc (GLA S))) (normSq (Gam j S w hw.1 hw.2)) :=
    R.le_trans (gam_low_all hre hw.2) (R.le_of_eqv (normSq_respects (Gam_resp (eqv_refl w) _ _ _ _)))
  have eqN : R.Eqv (normSq (GFd j S w hw)) (normSq (Pw w) * (normSq (cexp (-(w * ofR R.lpi))) *
      normSq (Gam j S w hw.1 hw.2))) :=
    R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))
  generalize Gam j S w hw.1 hw.2 = G at hG eqN
  generalize cexp (-(w * ofR R.lpi)) = E at hE eqN
  generalize Pw w = P at hP eqN
  have inner := rmul_le2 hE hG (normSq_nn E) (R.ofQ_le (Q.invSucc_nonneg _))
  have outer := rmul_le2 hP inner (normSq_nn P)
    (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (R.ofQ_le (Q.invSucc_nonneg _)))
  exact norm_ge_of_normSq (R.le_trans (R.le_of_eqv (inv2m_eqv _ _)) (R.le_trans outer (R.le_of_eqv (R.eqv_symm eqN))))

/-- **The clamped `G` is bounded below** at the points of the clamping rectangle with `1/4 ≤ Re w ≤ K`, `Im w ≥ 2`. -/
theorem GmT_low {j S K : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w) {w : C} (hw : rC.In w)
    (hre : R.Le (R.ofQ (invSucc 3)) w.re) (hreK : R.Le w.re (R.ofQ (qn K))) (him : R.Le (R.ofQ (qn 2)) w.im) :
    R.Le (R.ofQ (invSucc (gfLowC S K))) (n1 (GmT hC w)) :=
  R.le_trans (GFd_low (hC w hw) hre hreK him) (R.le_of_eqv (n1_respects (GFd_resp _ _ (eqv_symm (clRB_eqv hw)))))

end C

end TDLean.PureReal
