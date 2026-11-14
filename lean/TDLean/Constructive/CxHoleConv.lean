/-
  TDLean.Constructive.CxHoleConv -- **convexity closes a hole on the critical line**: if
  `Re (ξ″·conj ξ) + |ξ′|² ≥ 0` on the right half `Re z ≥ 1/4` of a disc `‖z − c‖ ≤ ρ` (norm `|Re| + |Im|`) whose centre
  `c` is on the line, then every zero of `ξ` in the disc is on the line (a criterion with a hypothesis; RH stays open).

  This is the local form of `Cx.conv_online` (W805), for the holes of the tile covers of the theta-model route
  (`Cx.zero_in_hole`, W282–W286), where the existing argument is injectivity (`Cx.inj_line`).

  * `Cx.conv_seg_sign`: convexity on `[1/4, x]` at height `y` gives `Re (ξ′·conj ξ)(x + iy) ≥ 0`, since it vanishes on
    the line (`Cx.xi_mixed_line`).
  * `Cx.seg_conv_nozero`: a zero `w` with `Re w ≥ 1/4 + 1/(n+1)` and convexity on the segment from the line to `w`
    is impossible (`|ξ|²` does not decrease along the segment, so `ξ` vanishes just left of `w`, then
    `Cx.chain_of_seg` and `Cx.xi_nz_right`).
  * **`Cx.hole_conv_line`**: the criterion on a disc centred on the line. The horizontal segment from the line to a
    point of the disc stays in the disc, and the mirror image of a point in the line is in the disc.
  * **`Cx.conv_of_bounds`**: the convexity expression is `≥ 0` at `z` once `‖ξ′(z)‖ ≥ L`, `‖ξ(z)‖ ≤ U₀`,
    `‖ξ″(z)‖ ≤ U₂` and `2·U₂·U₀ ≤ L²` (from `|Re (a·conj b)| ≤ ‖a‖‖b‖` and `‖a‖² ≤ 2|a|²`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSignConv

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- Convexity on `[1/4, x]` at height `y` gives `Re (ξ′·conj ξ)(x + iy) ≥ 0`. -/
theorem conv_seg_sign {x y : R} (h1 : R.Le (R.ofQ (invSucc 3)) x)
    (hC : ∀ t, R.Le (R.ofQ (invSucc 3)) t → R.Le t x →
      R.Le (R.ofQ 0) ((Xidd ⟨t, y⟩ * conj (Xi ⟨t, y⟩)).re + normSq (Xid ⟨t, y⟩))) :
    R.Le (R.ofQ 0) (Xid ⟨x, y⟩ * conj (Xi ⟨x, y⟩)).re := by
  obtain ⟨ω, hN⟩ := xi_mixed_deriv y (R.dom2 (R.ofQ (invSucc 3)) x)
  have hmono := R.far_mono_of_deriv hN (fun e => mixed_respects ⟨e, R.eqv_refl _⟩)
    (by unfold R.dom2; omega) (R.dom2_left _ _) (R.dom2_right _ _) h1
    (fun t _ hxt hty => hC t hxt hty)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (xi_mixed_line y))) hmono

/-- Under convexity on `[1/4, x₂]` at height `y`, `|ξ(x + iy)|²` is nondecreasing on `[x₁, x₂]`, `x₁ ≥ 1/4`. -/
theorem conv_seg_mono {x₁ x₂ y : R} (h0 : R.Le (R.ofQ (invSucc 3)) x₁) (h : R.Le x₁ x₂)
    (hC : ∀ t, R.Le (R.ofQ (invSucc 3)) t → R.Le t x₂ →
      R.Le (R.ofQ 0) ((Xidd ⟨t, y⟩ * conj (Xi ⟨t, y⟩)).re + normSq (Xid ⟨t, y⟩))) :
    R.Le (normSq (Xi ⟨x₁, y⟩)) (normSq (Xi ⟨x₂, y⟩)) := by
  obtain ⟨ω, hN⟩ := far_normSq_deriv (F := Xi) (G := Xid)
    (S := R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) (Xi_hasDeriv _).2 (fun e => Xi_respects e)
    (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) y (M := R.dom2 x₁ x₂) (Nat.le_refl _)
  exact R.far_mono_of_deriv hN (fun e => far_normSq_line_resp (fun e => Xi_respects e) y e)
    (by unfold R.dom2; omega) (R.dom2_left x₁ x₂) (R.dom2_right x₁ x₂) h
    (fun t _ hxt hty => R.mul_nonneg (R.ofQ_le (by decide))
      (conv_seg_sign (R.le_trans h0 hxt) fun u hu hut => hC u hu (R.le_trans hut hty)))

/-- Under convexity on the segment, a zero moves left: `ξ(w) = 0`, `1/4 + γ ≤ Re w`, `γ ≥ 0` ⇒ `ξ(w − γ) = 0`. -/
theorem seg_zero_left {w : Cx} {γ : Q} (hγ : Q.Le 0 γ) (hw1 : R.Le (R.ofQ (invSucc 3 + γ)) w.re)
    (hC : ∀ t, R.Le (R.ofQ (invSucc 3)) t → R.Le t w.re →
      R.Le (R.ofQ 0) ((Xidd ⟨t, w.im⟩ * conj (Xi ⟨t, w.im⟩)).re + normSq (Xid ⟨t, w.im⟩)))
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : Eqv (Xi (w + -ofR (R.ofQ γ))) (ofR (R.ofQ 0)) := by
  have hx1 : R.Le (R.ofQ (invSucc 3)) (w.re + -R.ofQ γ) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
      (e2 := .add (.const (invSucc 3 + γ)) (.neg (.const γ))) fun v => by simp only [RE.ev]; qeq))
      (R.add_le_add hw1 (R.le_refl _))
  have hx12 : R.Le (w.re + -R.ofQ γ) w.re :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hγ)))
      (R.le_of_eqv (RE.eqv [w.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; qeq))
  have h1 : R.Le (normSq (Xi ⟨w.re + -R.ofQ γ, w.im⟩)) (normSq (Xi ⟨w.re, w.im⟩)) := conv_seg_mono hx1 hx12 hC
  have e1 : Eqv (w + -ofR (R.ofQ γ)) ⟨w.re + -R.ofQ γ, w.im⟩ :=
    ⟨R.eqv_refl _, RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; qeq⟩
  have e0 : R.Eqv (normSq (Xi w)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have h2 : R.Le (normSq (Xi (w + -ofR (R.ofQ γ)))) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (normSq_respects (Xi_respects e1))) (R.le_trans h1 (R.le_of_eqv e0))
  exact eqv_zero_of_normSq (R.le_antisymm h2 (normSq_nonneg _))

/-- **A zero with convexity on the segment from the line to it is impossible.** -/
theorem seg_conv_nozero {w : Cx} {n : Nat} (hre : R.Le (R.ofQ (invSucc 3 + invSucc n)) w.re)
    (hC : ∀ t, R.Le (R.ofQ (invSucc 3)) t → R.Le t w.re →
      R.Le (R.ofQ 0) ((Xidd ⟨t, w.im⟩ * conj (Xi ⟨t, w.im⟩)).re + normSq (Xid ⟨t, w.im⟩))) :
    Eqv (Xi w) (ofR (R.ofQ 0)) → False := by
  intro h0
  have hseg : ∀ j, n ≤ j → Eqv (Xi (segPt w dNeg j)) (ofR (R.ofQ 0)) := by
    intro j hj
    have hq : Q.Le (invSucc 3 + invSucc j) (invSucc 3 + invSucc n) := qadd_l _ (invSucc_anti hj)
    have hw1 : R.Le (R.ofQ (invSucc 3 + invSucc j)) w.re := R.le_trans (R.ofQ_le hq) hre
    have hz : Eqv (Xi (w + -ofR (R.ofQ (invSucc j)))) (ofR (R.ofQ 0)) :=
      seg_zero_left (γ := invSucc j) (invSucc_nonneg j) hw1 hC h0
    exact eqv_trans (Xi_respects (eqv_symm (seg_neg w j))) hz
  have hS : Ball (R.bound (norm w)) w := le_bound_mq (norm w)
  have hz : Eqv (Xi (mnC w (n + 3) (4 * (n + 3) + 4))) (ofR (R.ofQ 0)) :=
    chain_of_seg hS (fun j hj => hseg j (by omega)) _ (Nat.le_refl _) _
      (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _)))
  have hb : Ball (R.bound (norm w) + 1) (mnC w (n + 3) (4 * (n + 3) + 4)) := mnC_ball hS (Nat.le_refl _)
  have hw0 : R.Le (R.ofQ 0) w.re :=
    R.le_trans (R.ofQ_le (Q.add_nonneg (invSucc_nonneg 3) (invSucc_nonneg n))) hre
  have e : R.Eqv (R.ofQ 1) (R.ofQ 0 + R.ofQ (mq (4 * (n + 3) + 4) * invSucc (4 * (n + 3) + 3))) :=
    RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const (mq (4 * (n + 3) + 4) * invSucc (4 * (n + 3) + 3))))
      fun v => by simp only [RE.ev]; qeq
  have h1 : R.Le (R.ofQ 1) (mnC w (n + 3) (4 * (n + 3) + 4)).re :=
    R.le_of_eqv_of_le e (R.add_le_add hw0 (R.le_refl _))
  exact xi_nz_right h1 hb hz

/-- The horizontal segment from the line to a point of a disc centred on the line stays in the disc. -/
theorem seg_in_disc {c w : Cx} {ρ : Q} (hc : R.Eqv c.re (R.ofQ (invSucc 3))) (hw : R.Le (norm (w + -c)) (R.ofQ ρ))
    {t : R} (ht1 : R.Le (R.ofQ (invSucc 3)) t) (ht2 : R.Le t w.re) :
    R.Le (norm (⟨t, w.im⟩ + -c)) (R.ofQ ρ) := by
  have h0 : R.Le (R.ofQ 0) (t + -c.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (invSucc 3)) (.neg (.const (invSucc 3))))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add ht1 (R.neg_le_neg (R.le_of_eqv hc)))
  have h1 : R.Le (t + -c.re) (w.re + -c.re) := R.add_le_add ht2 (R.le_refl _)
  have ha : R.Le (R.abs (t + -c.re)) (R.abs (w.re + -c.re)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg h0)) (R.le_trans h1 (R.le_abs_self' _))
  exact R.le_trans (R.add_le_add ha (R.le_refl _)) hw

/-- The mirror image in the line stays in a disc centred on the line. -/
theorem refl_in_disc {c w : Cx} {ρ : Q} (hc : R.Eqv c.re (R.ofQ (invSucc 3))) (hw : R.Le (norm (w + -c)) (R.ofQ ρ)) :
    R.Le (norm (⟨R.ofQ (invSucc 1) + -w.re, w.im⟩ + -c)) (R.ofQ ρ) := by
  have e : R.Eqv (R.ofQ (invSucc 1) + -w.re + -c.re) (-(w.re + -c.re)) :=
    R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hc))
      (R.eqv_trans (RE.eqv [w.re] (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 3))))
        (e2 := .neg (.add (.var 0) (.neg (.const (invSucc 3))))) fun v => by simp only [RE.ev]; qeq)
        (R.neg_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hc)))))
  exact R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects e) (R.abs_neg_eqv _))) (R.le_refl _)) hw

/-- **Convexity closes a hole on the line**: under convexity on `Re z ≥ 1/4`, `‖z − c‖ ≤ ρ` with `Re c = 1/4`, every
  zero `w` of `ξ` with `‖w − c‖ ≤ ρ` has `Re w = 1/4`. -/
theorem hole_conv_line {c : Cx} {ρ : Q} (hc : R.Eqv c.re (R.ofQ (invSucc 3)))
    (hC : ∀ z : Cx, R.Le (R.ofQ (invSucc 3)) z.re → R.Le (norm (z + -c)) (R.ofQ ρ) →
      R.Le (R.ofQ 0) ((Xidd z * conj (Xi z)).re + normSq (Xid z)))
    {w : Cx} (hw : R.Le (norm (w + -c)) (R.ofQ ρ)) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) := by
  refine R.le_antisymm (R.le_of_not_lt fun h => seg_conv_nozero (gd_gap h)
    (fun t ht1 ht2 => hC ⟨t, w.im⟩ ht1 (seg_in_disc hc hw ht1 ht2)) h0) (R.le_of_not_lt fun h => ?_)
  have h2 := gd_gap2 h
  have hre : R.Le (R.ofQ (invSucc 3 + invSucc h.n)) (R.ofQ (invSucc 1) + -w.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc h.n))
      (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc h.n)))) fun v => by
        simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))
  have hw' := refl_in_disc hc hw
  exact seg_conv_nozero (w := ⟨R.ofQ (invSucc 1) + -w.re, w.im⟩) hre
    (fun t ht1 ht2 => hC ⟨t, w.im⟩ ht1 (seg_in_disc hc hw' ht1 ht2)) (sw_refl h0)

/-- **Convexity from three bounds**: `‖ξ′(z)‖ ≥ L ≥ 0`, `‖ξ(z)‖ ≤ U₀`, `‖ξ″(z)‖ ≤ U₂` and `2·U₂·U₀ ≤ L²` give
  `Re (ξ″·conj ξ)(z) + |ξ′(z)|² ≥ 0`. -/
theorem conv_of_bounds {z : Cx} {L U0 U2 : Q} (hL0 : Q.Le 0 L) (hL : R.Le (R.ofQ L) (norm (Xid z)))
    (hU0 : R.Le (norm (Xi z)) (R.ofQ U0)) (hU2 : R.Le (norm (Xidd z)) (R.ofQ U2))
    (hchk : Q.Le (mq 2 * U2 * U0) (L * L)) :
    R.Le (R.ofQ 0) ((Xidd z * conj (Xi z)).re + normSq (Xid z)) := by
  -- `Re (a·conj b) ≥ −‖a‖‖b‖ ≥ −U₂U₀`
  have hre : R.Le (-(R.ofQ U2 * R.ofQ U0)) (Xidd z * conj (Xi z)).re := by
    have a1 : R.Le (norm (Xidd z * conj (Xi z))) (R.ofQ U2 * R.ofQ U0) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hU2 (norm_nonneg _))
        (R.mul_le_mul_left' (R.le_trans (norm_nonneg _) hU2) (R.le_trans (R.le_of_eqv (norm_conj _)) hU0)))
    have a2 : R.Le (-(Xidd z * conj (Xi z)).re) (norm (Xidd z * conj (Xi z))) :=
      R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (abs_re_le _)
    exact R.le_trans (R.neg_le_neg a1) (R.le_trans (R.neg_le_neg a2)
      (R.le_of_eqv (RE.eqv [(Xidd z * conj (Xi z)).re] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; qeq)))
  -- `|ξ′|² ≥ ‖ξ′‖²/2 ≥ L²/2`
  have hsq : R.Le (R.ofQ L * R.ofQ L) (norm (Xid z) * norm (Xid z)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le hL0) hL) (R.mul_le_mul_nonneg hL (norm_nonneg _))
  have h2 : R.Le (R.ofQ (L * L)) (R.ofQ (mq 2) * normSq (Xid z)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (L * L)) (e2 := .mul (.const L) (.const L)) fun v => by
      simp only [RE.ev]; exact Q.eqv_refl _)) (R.le_trans hsq (norm_sq_le_two _))
  have hhalf : R.Le (R.ofQ (invSucc 1 * (L * L))) (normSq (Xid z)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * (L * L)))
        (e2 := .mul (.const (invSucc 1)) (.const (L * L))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
      (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1) h2) (R.le_of_eqv (RE.eqv [normSq (Xid z)]
        (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by
          simp only [RE.ev]; qeq)))
  have hq : Q.Le (U2 * U0) (invSucc 1 * (L * L)) :=
    Q.le_of_eqv_of_le (show Q.Eqv (invSucc 1 * (mq 2 * U2 * U0)) (U2 * U0) by qeq)
      (Q.mul_le_mul_left' (invSucc_nonneg 1) hchk)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.neg (.mul (.const U2) (.const U0))) (.const (U2 * U0))) fun v => by simp only [RE.ev]; qeq))
    (R.add_le_add hre (R.le_trans (R.ofQ_le hq) hhalf))

end Cx

end TDLean.Constructive
