/-
  TDLean.Constructive.CxSignWindow -- **the sign criterion on one window of heights**: if
  `Re (ξ′·conj ξ) ≥ 0` on the part `1/4 ≤ Re w ≤ 5/4` of a window `y₁ ≤ Im w ≤ y₂`, then every zero of `ξ` in the
  window is on the critical line (a criterion with a hypothesis; no instance here; RH stays open).

  In `s = 2w`: if `Re (ξ′·conj ξ) ≥ 0` (derivative in `w`) on `1/2 ≤ Re s ≤ 5/2`, `2y₁ ≤ Im s ≤ 2y₂`, then every
  zero of `ξ` with `2y₁ ≤ Im s ≤ 2y₂` has `Re s = 1/2`. No count of zeros is used.

  The argument of `Cx.mono_rh` (W793) is local in the height:

  * **`Cx.sw_line`**: under the window sign, `|ξ(x + iy)|²` is nondecreasing in `x` on `[1/4, 5/4]` at every height
    `y` of the window (`Cx.R.far_mono_of_deriv`, as in `Cx.sg_line`, with the sign needed only on the segment).
  * `Cx.sw_seg`: a zero `w` with `1/4 + 1/(n+1) ≤ Re w ≤ 5/4` in the window has zeros at `w − 1/(j+1)`, `j ≥ n`.
  * **`Cx.chain_of_seg`** (no hypothesis): zeros at the points `w − 1/(j+1)`, `j ≥ 4(n+3)+3`, make `ξ` vanish on a
    chain of discs reaching `Re ≥ 1` (the chain of `Cx.mono_chain`, with its first step as a hypothesis);
    `Cx.xi_nz_right` excludes that.
  * `Cx.sw_nozero_right`: no zero with `Re w ≥ 1/4 + 1/(m+1)` in the window (for `Re w ≥ 1` by `Cx.xi_nz_right`; the
    two cases are separated by a decidable test on a rational approximation).
  * **`Cx.sw_online`**: every zero of `ξ` in the window has `Re w = 1/4`. The left side follows by the mirror image
    in the line (`Cx.sg_refl`), and the equality from two negative statements (`R.le_of_not_lt`).

  What is not here: any instance. To use the criterion one must prove `Cx.XiSignW y₁ y₂` for a concrete window, for
  example by certified enclosures of `ξ`, `ξ′` (and of `ξ″` next to the line, where `Re (ξ′·conj ξ) = 0`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoRHCons
import TDLean.Constructive.CxMonoConvIdent

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- **The sign on a window**: `Re (ξ′(w)·conj ξ(w)) ≥ 0` for `1/4 ≤ Re w ≤ 5/4` and `y₁ ≤ Im w ≤ y₂`. -/
def XiSignW (y1 y2 : Q) : Prop :=
  ∀ w : Cx, R.Le (R.ofQ (invSucc 3)) w.re → R.Le w.re (R.ofQ (mq 5 * invSucc 3)) →
    R.Le (R.ofQ y1) w.im → R.Le w.im (R.ofQ y2) → R.Le (R.ofQ 0) (Xid w * conj (Xi w)).re

/-- **Under the window sign, `|ξ(x + iy)|²` is nondecreasing on `1/4 ≤ x ≤ 5/4`** at every height of the window. -/
theorem sw_line {y1 y2 : Q} (hW : XiSignW y1 y2) {x₁ x₂ y : R} (h0 : R.Le (R.ofQ (invSucc 3)) x₁) (h : R.Le x₁ x₂)
    (h2 : R.Le x₂ (R.ofQ (mq 5 * invSucc 3))) (hy1 : R.Le (R.ofQ y1) y) (hy2 : R.Le y (R.ofQ y2)) :
    R.Le (normSq (Xi ⟨x₁, y⟩)) (normSq (Xi ⟨x₂, y⟩)) := by
  obtain ⟨ω, hN⟩ := far_normSq_deriv (F := Xi) (G := Xid)
    (S := R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) (Xi_hasDeriv _).2 (fun e => Xi_respects e)
    (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) y (M := R.dom2 x₁ x₂) (Nat.le_refl _)
  exact R.far_mono_of_deriv hN (fun e => far_normSq_line_resp (fun e => Xi_respects e) y e)
    (by unfold R.dom2; omega) (R.dom2_left x₁ x₂) (R.dom2_right x₁ x₂) h
    (fun t _ hxt hty => R.mul_nonneg (R.ofQ_le (by decide))
      (hW ⟨t, y⟩ (R.le_trans h0 hxt) (R.le_trans hty h2) hy1 hy2))

/-- Under the window sign a zero moves left: `ξ(w) = 0`, `1/4 + γ ≤ Re w ≤ 5/4`, `γ ≥ 0` ⇒ `ξ(w − γ) = 0`. -/
theorem sw_zero_left {y1 y2 : Q} (hW : XiSignW y1 y2) {w : Cx} {γ : Q} (hγ : Q.Le 0 γ)
    (hw1 : R.Le (R.ofQ (invSucc 3 + γ)) w.re) (hw2 : R.Le w.re (R.ofQ (mq 5 * invSucc 3)))
    (hy1 : R.Le (R.ofQ y1) w.im) (hy2 : R.Le w.im (R.ofQ y2)) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    Eqv (Xi (w + -ofR (R.ofQ γ))) (ofR (R.ofQ 0)) := by
  have hx1 : R.Le (R.ofQ (invSucc 3)) (w.re + -R.ofQ γ) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
      (e2 := .add (.const (invSucc 3 + γ)) (.neg (.const γ))) fun v => by simp only [RE.ev]; qeq))
      (R.add_le_add hw1 (R.le_refl _))
  have hx12 : R.Le (w.re + -R.ofQ γ) w.re :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hγ)))
      (R.le_of_eqv (RE.eqv [w.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; qeq))
  have h1 := sw_line hW hx1 hx12 hw2 hy1 hy2
  have e1 : Eqv (w + -ofR (R.ofQ γ)) ⟨w.re + -R.ofQ γ, w.im⟩ :=
    ⟨R.eqv_refl _, RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; qeq⟩
  have e0 : R.Eqv (normSq (Xi w)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have h2 : R.Le (normSq (Xi (w + -ofR (R.ofQ γ)))) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (normSq_respects (Xi_respects e1))) (R.le_trans h1 (R.le_of_eqv e0))
  exact eqv_zero_of_normSq (R.le_antisymm h2 (normSq_nonneg _))

/-- The zeros at the segment points `w − 1/(j+1)`, `j ≥ n`, of a zero `w` with `1/4 + 1/(n+1) ≤ Re w ≤ 5/4` in the
  window. -/
theorem sw_seg {y1 y2 : Q} (hW : XiSignW y1 y2) {w : Cx} {n : Nat}
    (hre : R.Le (R.ofQ (invSucc 3 + invSucc n)) w.re) (hre2 : R.Le w.re (R.ofQ (mq 5 * invSucc 3)))
    (hy1 : R.Le (R.ofQ y1) w.im) (hy2 : R.Le w.im (R.ofQ y2)) (h0 : Eqv (Xi w) (ofR (R.ofQ 0)))
    {j : Nat} (hj : n ≤ j) : Eqv (Xi (segPt w dNeg j)) (ofR (R.ofQ 0)) := by
  have hq : Q.Le (invSucc 3 + invSucc j) (invSucc 3 + invSucc n) := qadd_l _ (invSucc_anti hj)
  have hz := sw_zero_left hW (invSucc_nonneg j) (R.le_trans (R.ofQ_le hq) hre) hre2 hy1 hy2 h0
  exact eqv_trans (Xi_respects (eqv_symm (seg_neg w j))) hz

/-- **The chain of discs from its first step** (no hypothesis on `ξ` besides the zeros): zeros at `w − 1/(j+1)`,
  `j ≥ 4(n+3)+3`, make `ξ` vanish on the discs of radius `1/(4(n+3)+4)` around `w + k/(4(n+3)+4)`,
  `k ≤ 4(n+3)+4`. -/
theorem chain_of_seg {S n : Nat} {w : Cx} (hS : Ball S w)
    (hseg : ∀ j, 4 * (n + 3) + 3 ≤ j → Eqv (Xi (segPt w dNeg j)) (ofR (R.ofQ 0))) :
    ∀ k, k ≤ 4 * (n + 3) + 4 → ∀ z, R.Le (norm (z + -mnC w (n + 3) k)) (R.ofQ (invSucc (4 * (n + 3) + 3))) →
      Eqv (Xi z) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have hz' : R.Le (norm (z + -w)) (R.ofQ (invSucc (4 * (n + 3) + 3))) :=
      R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl z) (neg_respects (eqv_symm (mnC_zero w (n + 3)))))) hz
    exact xi_ident hS dir_neg norm_dNeg_le hseg hz'
  | succ k ih =>
    intro hk z hz
    have ihk := ih (by omega)
    have hseg' : ∀ j, 4 * (n + 3) + 3 ≤ j → Eqv (Xi (segPt (mnC w (n + 3) (k + 1)) dNeg j)) (ofR (R.ofQ 0)) :=
      fun j hj => ihk _ (mnC_shift_norm w hj k)
    exact xi_ident (mnC_ball hS hk) dir_neg norm_dNeg_le hseg' hz

/-- No zero with `1/4 + 1/(m+1) ≤ Re w ≤ 5/4` in the window. -/
theorem sw_nozero {y1 y2 : Q} (hW : XiSignW y1 y2) (w : Cx) (m : Nat)
    (hre : R.Le (R.ofQ (invSucc 3 + invSucc m)) w.re) (hre2 : R.Le w.re (R.ofQ (mq 5 * invSucc 3)))
    (hy1 : R.Le (R.ofQ y1) w.im) (hy2 : R.Le w.im (R.ofQ y2)) : Eqv (Xi w) (ofR (R.ofQ 0)) → False := by
  intro h0
  have hS : Ball (R.bound (norm w)) w := le_bound_mq (norm w)
  have hz : Eqv (Xi (mnC w (m + 3) (4 * (m + 3) + 4))) (ofR (R.ofQ 0)) :=
    chain_of_seg hS (fun j hj => sw_seg hW hre hre2 hy1 hy2 h0 (by omega)) _ (Nat.le_refl _) _
      (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _)))
  have hb : Ball (R.bound (norm w) + 1) (mnC w (m + 3) (4 * (m + 3) + 4)) := mnC_ball hS (Nat.le_refl _)
  have hw0 : R.Le (R.ofQ 0) w.re :=
    R.le_trans (R.ofQ_le (Q.add_nonneg (invSucc_nonneg 3) (invSucc_nonneg m))) hre
  have e : R.Eqv (R.ofQ 1) (R.ofQ 0 + R.ofQ (mq (4 * (m + 3) + 4) * invSucc (4 * (m + 3) + 3))) :=
    RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const (mq (4 * (m + 3) + 4) * invSucc (4 * (m + 3) + 3))))
      fun v => by simp only [RE.ev]; qeq
  have h1 : R.Le (R.ofQ 1) (mnC w (m + 3) (4 * (m + 3) + 4)).re :=
    R.le_of_eqv_of_le e (R.add_le_add hw0 (R.le_refl _))
  exact xi_nz_right h1 hb hz

/-- **No zero with `Re w ≥ 1/4 + 1/(m+1)` in the window.** For `Re w ≥ 1` this is `Cx.xi_nz_right`; the cases are
  separated by a decidable test on the approximation of `Re w` at index `8`. -/
theorem sw_nozero_right {y1 y2 : Q} (hW : XiSignW y1 y2) (w : Cx) (m : Nat)
    (hre : R.Le (R.ofQ (invSucc 3 + invSucc m)) w.re)
    (hy1 : R.Le (R.ofQ y1) w.im) (hy2 : R.Le w.im (R.ofQ y2)) : Eqv (Xi w) (ofR (R.ofQ 0)) → False := by
  intro h0
  by_cases hq : Q.Le (w.re.seq 8) (mq 9 * invSucc 7)
  · have h2 : R.Le w.re (R.ofQ (mq 5 * invSucc 3)) :=
      R.le_trans (seq_hi' w.re 8) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _)) (by decide)))
    exact sw_nozero hW w m hre h2 hy1 hy2 h0
  · have h1 : R.Le (R.ofQ 1) w.re :=
      R.le_trans (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add (Q.le_of_lt (Q.lt_of_not_le hq)) (Q.le_refl _))))
        (seq_lo' w.re 8)
    exact xi_nz_right h1 (le_bound_mq (norm w)) h0

/-- The mirror image of a zero in the critical line: `ξ(x + iy) = 0` ⇒ `ξ((1/2 − x) + iy) = 0`. -/
theorem sw_refl {w : Cx} (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    Eqv (Xi ⟨R.ofQ (invSucc 1) + -w.re, w.im⟩) (ofR (R.ofQ 0)) := by
  have e0 : R.Eqv (normSq (Xi w)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  exact eqv_zero_of_normSq (R.eqv_trans (sg_refl w.re w.im) e0)

/-- **The sign criterion on a window**: under `XiSignW y₁ y₂`, every zero of `ξ` with `y₁ ≤ Im w ≤ y₂` has
  `Re w = 1/4` (in `s = 2w`: every zero of `ξ` with `2y₁ ≤ Im s ≤ 2y₂` is on the critical line). -/
theorem sw_online {y1 y2 : Q} (hW : XiSignW y1 y2) {w : Cx}
    (hy1 : R.Le (R.ofQ y1) w.im) (hy2 : R.Le w.im (R.ofQ y2)) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) := by
  refine R.le_antisymm (R.le_of_not_lt fun h => sw_nozero_right hW w _ (gd_gap h) hy1 hy2 h0)
    (R.le_of_not_lt fun h => ?_)
  have h2 := gd_gap2 h
  have hre : R.Le (R.ofQ (invSucc 3 + invSucc h.n)) (R.ofQ (invSucc 1) + -w.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc h.n))
      (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc h.n)))) fun v => by
        simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))
  exact sw_nozero_right hW ⟨R.ofQ (invSucc 1) + -w.re, w.im⟩ _ hre hy1 hy2 (sw_refl h0)

end Cx

end TDLean.Constructive
