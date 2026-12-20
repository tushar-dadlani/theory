/-
  TDLean.Constructive.CxGFLow -- **the `Γ`-factor of `ξ` is bounded below above height 2** (W618, Turing's bound TB5,
  part 5).

  For `Re w ≥ 1/4`, `Re w ≤ K` and `Im w ≥ 2`: `|2w(w − ½)|² ≥ 1` (`Cx.poly_low2`), `|π^{−w}|² ≥ 1/E₁^{8K}`
  (`Cx.exp_lpi_low`) and `|Γ(w)|² ≥ 1/(GLA S + 1)` (`Cx.gam_low_all`, transported to any strip `GD j S` by
  `Cx.Gam_resp`), hence **`|G(w)| ≥ 1/(E₁^{8K} (GLA S + 1))`** (`Cx.GFd_low`); for the clamped `G` of W617 the same
  holds at every point of the clamping rectangle in that region (`Cx.GmT_low`). This is the lower bound that the
  first moment of `G` (`Cx.wind1_zero`) needs on the right half of a rectangle above height 2.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamFac
import TDLean.Constructive.CxXiLow
import TDLean.Constructive.CxGamAll
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem inv2m_eqv (a b : Nat) :
    R.Eqv (R.ofQ (invSucc ((a + 1) * (b + 1) - 1))) (R.ofQ 1 * (R.ofQ (invSucc a) * R.ofQ (invSucc b))) := by
  have hD : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine RE.eqv [] (e1 := .const (invSucc ((a + 1) * (b + 1) - 1)))
    (e2 := .mul (.const 1) (.mul (.const (invSucc a)) (.const (invSucc b)))) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  rw [Int.natCast_sub hD]; push_cast; iring

/-- The constant of `Cx.GFd_low`. -/
abbrev gfLowC (S K : Nat) : Nat := ((E1 ^ (8 * K) - 1) + 1) * (GLA S + 1) - 1

theorem im_sub_hf_ge {w : Cx} {q : Q} (h : R.Le (R.ofQ q) w.im) : R.Le (R.ofQ q) (w + -hf).im :=
  R.le_trans h (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc))

/-- **`|G(w)| ≥ 1/(E₁^{8K}(GLA S + 1))`** for `1/4 ≤ Re w ≤ K`, `Im w ≥ 2`. -/
theorem GFd_low {j S K : Nat} {w : Cx} (hw : GD j S w) (hre : R.Le (R.ofQ (invSucc 3)) w.re)
    (hreK : R.Le w.re (R.ofQ (mq K))) (him : R.Le (R.ofQ (mq 2)) w.im) :
    R.Le (R.ofQ (invSucc (gfLowC S K))) (norm (GFd j S w hw)) := by
  have hP : R.Le (R.ofQ 1) (normSq (Pw w)) := poly_low2 (le_norm_im him) (le_norm_im (im_sub_hf_ge him))
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hre
  have hE := exp_lpi_low h0 hreK
  have hG : R.Le (R.ofQ (invSucc (GLA S))) (normSq (Gam j S w hw.1 hw.2)) :=
    R.le_trans (gam_low_all hre hw.2) (R.le_of_eqv (normSq_respects (Gam_resp (eqv_refl w) _ _ _ _)))
  have eqN : R.Eqv (normSq (GFd j S w hw)) (normSq (Pw w) * (normSq (exp (-(w * ofR R.lpi))) *
      normSq (Gam j S w hw.1 hw.2))) :=
    R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))
  generalize Gam j S w hw.1 hw.2 = G at hG eqN
  generalize exp (-(w * ofR R.lpi)) = E at hE eqN
  generalize Pw w = P at hP eqN
  have inner := rmul_le2 hE hG (normSq_nonneg' E) (R.ofQ_le (invSucc_nonneg _))
  have outer := rmul_le2 hP inner (normSq_nonneg' P)
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
  exact norm_ge_of_normSq (R.le_trans (R.le_of_eqv (inv2m_eqv _ _)) (R.le_trans outer (R.le_of_eqv (R.eqv_symm eqN))))

/-- **The clamped `G` is bounded below** at the points of the clamping rectangle with `1/4 ≤ Re w ≤ K`, `Im w ≥ 2`. -/
theorem GmT_low {j S K : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w) {w : Cx} (hw : rC.In w)
    (hre : R.Le (R.ofQ (invSucc 3)) w.re) (hreK : R.Le w.re (R.ofQ (mq K))) (him : R.Le (R.ofQ (mq 2)) w.im) :
    R.Le (R.ofQ (invSucc (gfLowC S K))) (norm (GmT hC w)) :=
  R.le_trans (GFd_low (hC w hw) hre hreK him) (R.le_of_eqv (norm_respects (GFd_resp _ _ (eqv_symm (clRB_eqv hw)))))

end Cx

end TDLean.Constructive
