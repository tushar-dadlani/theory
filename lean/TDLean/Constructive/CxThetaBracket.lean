/-
  TDLean.Constructive.CxThetaBracket -- **a two-sided bracket for the truncated supremum `Θ_T`** (follow-up 6e (c) of
  `docs/rh_status.md`; W810).

  `Cx.ZCut` (W809) is the lower cut of `Θ/2` (`w = s/2`). Its truncation to `|Im w| ≤ T` (`|Im s| ≤ 2T`) is
  **`Cx.ZCutT T q`** `:⇔ ∃ w, ξ(w) = 0 ∧ |Im w| ≤ T ∧ ∃ k, q + 1/(k+1) ≤ Re w`. Both sides of it are proved:

  * **lower side** (`Cx.zcutT_quarter`): `1/4 − 1/(k+1)` is in the cut for `T ≥ 8`, by the zero `ρ₁` (`Cx.rho15`,
    `|Im ρ₁| = t₁/2 ≤ 15/2`);
  * **upper side** (`Cx.zcutT_upper`): no zero of `ξ` with `|Im w| ≤ T` has `Re w ≥ ½ − ½δ(2T)` (`δ = Cx.nδ`, the
    width of the zero-free rectangle of `Cx.wden_apart`), so every `q ≥ ½ − ½δ(2T)` is outside the cut. In `s`:
    `Θ_{2T} ≤ 1 − δ(2T)`. The route: a zero `w` either lies within `1/(ω+1)` of `½` (then `|ξ(w) − ξ(½)| ≤ 1/4`
    by the modulus of `ξ`, against `ξ(½) = ½`), or apart from `½` (then `ξ(w) = 2w(w − ½)·π^{−w}Γ(w)·ζ(2w)`
    (`Cx.Xi_strip`), with `|Γ|² ≥ 1/(GLA+1)` (`Cx.gam_low_all`), `|π^{−w}|² ≥ E₁^{−8K}`, and
    `(2w − 1)ζ(2w) = 1 + (2w − 1)η(2w)` bounded below on the rectangle (`Cx.wden_apart`); so `|ξ(w)|² > 0`).
    The split is a cotransitivity with a rational margin; no real comparison is decided.
  * **`Cx.theta_bracket`**: both sides together, for `T ≥ 8`.

  The gap between the two sides is RH below height `2T` (in `s`). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaCut
import TDLean.Constructive.CxZFUnc
import TDLean.Constructive.CxZetaApart
import TDLean.Constructive.CxWindSimple
import TDLean.Constructive.CxGamAll
import TDLean.Constructive.CxXiLow
import TDLean.Constructive.CxXiData
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- **The truncated lower cut**: some zero of `ξ` with `|Im w| ≤ T` (`|Im s| ≤ 2T`) lies to the right of `q`. -/
def ZCutT (T : Nat) (q : Q) : Prop :=
  ∃ w : Cx, Eqv (Xi w) (ofR (R.ofQ 0)) ∧ R.Le (R.abs w.im) (R.ofQ (mq T)) ∧ ∃ k : Nat, R.Le (R.ofQ (q + invSucc k)) w.re

/-! ## The lower side -/

theorem rho15_im_le {T : Nat} (hT : 8 ≤ T) : R.Le (R.abs rho15.im) (R.ofQ (mq T)) := by
  have h0 := zeta_zero_15.2.2.1
  have h1 := zeta_zero_15.2.2.2
  have hn : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * zeta15) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) h0
  refine R.le_trans (R.le_of_eqv (R.abs_of_nonneg hn)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h1) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 15))) (e2 := .const (invSucc 1 * mq 15))
    fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
  refine Q.le_trans (by decide : Q.Le (invSucc 1 * mq 15) (mq 8)) (ofInt_le (Int.ofNat_le.2 hT))

/-- **The lower side**: `1/4 − 1/(k+1)` is in the truncated cut for `T ≥ 8`, by `ρ₁`. -/
theorem zcutT_quarter {T : Nat} (hT : 8 ≤ T) (k : Nat) : ZCutT T (invSucc 3 + -invSucc k) :=
  ⟨rho15, rho15_zero, rho15_im_le hT, k, R.ofQ_le (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring_nf))⟩

/-! ## The upper side -/

/-- `(s − 1)ζ(s) = 1 + (s − 1)η(s)`. -/
theorem tb_dzeta {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    Eqv ((s + -ofR (R.ofQ 1)) * zetaC j S s hs hS a) (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) :=
  eqv_trans (ldist_alg _ _ _) (add_respects (mul_inv _ a) (eqv_refl _))

/-- `2w(w − ½)·Z = w·((2w − 1)Z)`. -/
theorem tb_PZ (w Z : Cx) : Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * Z) (w * (((w + w) + -ofR (R.ofQ 1)) * Z)) :=
  CE.eqv [w, Z] (e1 := .mul (.mul (.const 2) (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1)))))) (.var 1))
    (e2 := .mul (.var 0) (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- `P((EG)Z) = (PZ)(EG)`. -/
theorem tb_rearr (P E G Z : Cx) : Eqv (P * ((E * G) * Z)) ((P * Z) * (E * G)) :=
  CE.eqv [P, E, G, Z] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem tb_q_re (d : Q) : Q.Eqv (-d) ((invSucc 1 + -(invSucc 1 * d)) + (invSucc 1 + -(invSucc 1 * d)) + -1) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem tb_quarter (T : Nat) : Q.Le (invSucc 3) (invSucc 1 + -(invSucc 1 * nδ T)) :=
  Q.le_trans (by decide : Q.Le (invSucc 3) (invSucc 1 + -(invSucc 1 * invSucc 7)))
    (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.mul_le_mul_left' (invSucc_nonneg 1) (nδ_le_eighth T))))

/-- **A zero apart from `½` with `Re w ≥ ½ − ½δ(2T)` and `|Im w| ≤ T` is impossible.** -/
theorem tb_far {T S kk : Nat} {w : Cx} (hw : FD 3 S kk w)
    (hre : R.Le (R.ofQ (invSucc 1 + -(invSucc 1 * nδ (2 * T)))) w.re) (him : R.Le (R.abs w.im) (R.ofQ (mq T)))
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : False := by
  -- the point `ρ = 2w` of the zero-free rectangle
  have hW : WRect (2 * T) (R.bound w.re + R.bound w.re) (w + w) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (tb_q_re (nδ (2 * T)))) (R.eqv_symm (R.eqv_trans
        (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)))) (R.add_le_add (R.add_le_add hre hre) (R.le_refl _))
    · have hb := le_bound_mq w.re
      refine R.le_trans (R.add_le_add hb hb) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_))
      unfold mq ofInt Q.Le; simp only [add_num, add_den]; push_cast; omega
    · refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add him him) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_)))
      unfold mq ofInt Q.Le; simp only [add_num, add_den]; push_cast; omega
  have hden := wden_apart (2 * T) _ (w + w) hW
  have hC := FD_cdom hw
  have hY : R.Le (R.ofQ (invSucc (wKr (2 * T))))
      (norm (((w + w) + -ofR (R.ofQ 1)) * zetaC 3 (S + S) (w + w) hC.1.1 hC.1.2 ⟨kk, hC.2⟩)) :=
    R.le_trans hden (R.le_of_eqv (norm_respects (eqv_symm (eqv_trans (tb_dzeta hC.1.1 hC.1.2 ⟨kk, hC.2⟩)
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (eqv_refl _))))))))
  have st := eqv_trans (Xi_strip hw) (eqv_trans (tb_rearr _ _ _ _) (mul_respects (tb_PZ _ _) (eqv_refl _)))
  have hE := exp_lpi_low (R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hw.1) (le_bound_mq w.re)
  have hG := gam_low_all hw.1 hw.2.1
  have hwn : R.Le (R.ofQ (invSucc 3)) (norm w) := le_norm_re hw.1
  generalize zetaC 3 (S + S) (w + w) hC.1.1 hC.1.2 ⟨kk, hC.2⟩ = Z at hY st
  generalize exp (-(w * ofR R.lpi)) = E at hE st
  generalize Gam 3 S w hw.1 hw.2.1 = G at hG st
  generalize ((w + w) + -ofR (R.ofQ 1)) * Z = Y at hY st
  -- `‖wY‖ ≥ ½ · ¼ · 1/(K+1)`
  have i1 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have hwY : R.Le (R.ofQ (invSucc 1 * (invSucc 3 * invSucc (wKr (2 * T))))) (norm (w * Y)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mul2 _ _))))
      (R.le_trans (R.mul_le_mul_left' i1 (rmul_le2 hwn hY (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _)))) (norm_mul_ge w Y))
  have hc1 : Q.Lt 0 (invSucc 1 * (invSucc 3 * invSucc (wKr (2 * T)))) :=
    Q.lt_zero_mul (invSucc_pos' 1) (Q.lt_zero_mul (invSucc_pos' 3) (invSucc_pos' _))
  generalize invSucc 1 * (invSucc 3 * invSucc (wKr (2 * T))) = c1 at hwY hc1
  have hc1' : R.Le (R.ofQ 0) (R.ofQ c1) := R.ofQ_le (Q.le_of_lt hc1)
  have hsq : R.Le (R.ofQ (invSucc 1) * (R.ofQ c1 * R.ofQ c1)) (normSq (w * Y)) :=
    R.le_trans (R.mul_le_mul_left' i1 (rmul_le2 hwY hwY (norm_nonneg _) hc1')) (normSq_ge_half _)
  have hEG := rmul_le2 hE hG (normSq_nonneg' E) (R.ofQ_le (invSucc_nonneg _))
  have hall := rmul_le2 hsq hEG (normSq_nonneg' _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
  have eN : R.Eqv (normSq (w * Y) * (normSq E * normSq G)) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_mul E G))) (R.eqv_trans (R.eqv_symm (normSq_mul _ _))
      (R.eqv_trans (normSq_respects (eqv_trans (eqv_symm st) h0))
        (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0))) (e2 := .const 0)
          fun v => by simp only [RE.ev]; decide)))
  have eL : R.Eqv (R.ofQ (invSucc 1) * (R.ofQ c1 * R.ofQ c1) *
        (R.ofQ (invSucc (E1 ^ (8 * R.bound w.re) - 1)) * R.ofQ (invSucc (GLA S))))
      (R.ofQ (invSucc 1 * (c1 * c1) * (invSucc (E1 ^ (8 * R.bound w.re) - 1) * invSucc (GLA S)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (invSucc 1)) (.mul (.const c1) (.const c1)))
        (.mul (.const (invSucc (E1 ^ (8 * R.bound w.re) - 1))) (.const (invSucc (GLA S)))))
      (e2 := .const (invSucc 1 * (c1 * c1) * (invSucc (E1 ^ (8 * R.bound w.re) - 1) * invSucc (GLA S)))) fun _ => Q.eqv_refl _
  have hpos : Q.Lt 0 (invSucc 1 * (c1 * c1) * (invSucc (E1 ^ (8 * R.bound w.re) - 1) * invSucc (GLA S))) :=
    Q.lt_zero_mul (Q.lt_zero_mul (invSucc_pos' 1) (Q.lt_zero_mul hc1 hc1))
      (Q.lt_zero_mul (invSucc_pos' _) (invSucc_pos' _))
  exact Q.not_lt_of_le (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm eL)) (R.le_trans hall (R.le_of_eqv eN)))) hpos

/-- `ξ(½) = ½`. -/
theorem Xi_half : Eqv (Xi hf) hf :=
  eqv_trans (Xi_respects (show Eqv hf (hf + -ofR (R.ofQ 0)) from ⟨RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const (invSucc 1)) (.neg (.const 0))) fun _ => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun _ => by simp only [RE.ev]; decide⟩))
    (eqv_trans (Xi_symm _) Xi_zero)

/-- **No zero of `ξ` within `1/(ω+1)` of `½`**, `ω` the modulus of `ξ` on `‖w‖ ≤ S` at `1/4`. -/
theorem tb_near {S : Nat} (hS1 : 1 ≤ S) {w : Cx} (hw : Ball S w)
    (hn : R.Le (norm (w + -hf)) (R.ofQ (invSucc ((Xi_hasDeriv S).1 0 + (XB' S + 1) * (3 + 1)))))
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : False := by
  have hhf : Ball S hf := R.le_trans norm_hf_le (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hS1)))
  have hX := Xi_ucs S 3 w hf hw hhf hn
  have e : Eqv (Xi w + -Xi hf) (ofR (R.ofQ 0) + -hf) := add_respects h0 (neg_respects Xi_half)
  have e2 : R.Eqv (norm (ofR (R.ofQ 0) + -hf)) (R.ofQ (invSucc 1)) :=
    RE.eqv [] (e1 := .add (.abs (.add (.const 0) (.neg (.const (invSucc 1))))) (.abs (.add (.const 0) (.neg (.const 0)))))
      (e2 := .const (invSucc 1)) fun _ => by simp only [RE.ev]; decide
  have h := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm e2)) (R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e))) hX))
  exact absurd h (by decide)

/-- **The upper side**: no zero of `ξ` with `|Im w| ≤ T` has `Re w ≥ ½ − ½δ(2T)`; in `s`, `Θ_{2T} ≤ 1 − δ(2T)`. -/
theorem zcutT_upper (T : Nat) {q : Q} (hq : Q.Le (invSucc 1 + -(invSucc 1 * nδ (2 * T))) q) : ¬ ZCutT T q := by
  rintro ⟨w, h0, him, k, hk⟩
  have hre : R.Le (R.ofQ (invSucc 1 + -(invSucc 1 * nδ (2 * T)))) w.re :=
    R.le_trans (R.ofQ_le (Q.le_trans hq (Q.le_of_lt (zc_lt q k)))) hk
  have hSw : R.Le (norm w) (R.ofQ (mq (R.bound (norm w) + 1))) :=
    R.le_trans (le_bound_mq _) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))))
  rcases (ltQ_margin ((Xi_hasDeriv (R.bound (norm w) + 1)).1 0 + (XB' (R.bound (norm w) + 1) + 1) * (3 + 1))).cotrans
      (norm (w + -hf)) with h | h
  · exact tb_far ⟨R.le_trans (R.ofQ_le (tb_quarter _)) hre, hSw, R.le_of_lt h⟩ hre him h0
  · exact tb_near (Nat.le_add_left 1 _) hSw (R.le_of_lt h) h0

/-- **The bracket**: for `T ≥ 8`, `1/4 − 1/(k+1)` is in the truncated cut and nothing from `½ − ½δ(2T)` on is; in `s`,
  `½ ≤ Θ_{2T} ≤ 1 − δ(2T)`. -/
theorem theta_bracket (T : Nat) (hT : 8 ≤ T) :
    (∀ k : Nat, ZCutT T (invSucc 3 + -invSucc k)) ∧
      ∀ q : Q, Q.Le (invSucc 1 + -(invSucc 1 * nδ (2 * T))) q → ¬ ZCutT T q :=
  ⟨zcutT_quarter hT, fun _ hq => zcutT_upper T hq⟩

end Cx

end TDLean.Constructive
