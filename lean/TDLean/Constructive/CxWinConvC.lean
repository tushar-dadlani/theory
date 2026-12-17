/-
  TDLean.Constructive.CxWinConvC -- **W1184: `|ξ| ≥ c(Y)` on the rectangle `[a, 3/4] × [−Y, Y]` inside a zero-free
  half-plane** (move 18 / Θ link, converse, step 3; a consequence of a hypothesis; RH stays open).

  The rectangle `R_r = [a, 3/4] × [−y, y]` of the contour shift (w = s/2, `θ + 1/(M+1) ≤ 2a`, `1/4 ≤ a`) contains no
  zero of `ξ` under `ZeroFreeHalfPlaneU θ`, with a rate:
  * near the real axis (`|Im w| ≤ 2`) unconditionally, `|ξ| ≥ 1/(qyC+1)` on `[1/4, 3/4] × [−2, 2]` (`Cx.qy_low`, W1107);
  * for `|Im w| ≥ 1` (so `‖w − ½‖ ≥ 1`), `ξ(w) = w·π^{−w}Γ(w)·(2w − 1)ζ(2w)` and the four factors are bounded below
    (`|w| ≥ 1/4`, `Cx.exp_lpi_low`, `Cx.gam_low_all`, the rate of the zero-free half-plane at radius `2(Y+1)`), the
    argument of `Cx.xi_far_low` (W744) with the rate taken from the proposition;
  * the two cases overlap and are joined by `R.Lt.cotrans` at the rational gap `1 < 2` (no decision on reals).
  **`Cx.wc_xi_low`**: for every `Y` there is `c` with `1/(c+1) ≤ ‖ξ(w)‖` on `a ≤ Re w ≤ 3/4`, `|Im w| ≤ Y`.
  The rate depends on `Y` and is only used qualitatively (to make `1/ξ` holomorphic on a rectangle); no bound
  downstream depends on it.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinConvB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-- `1/(C+1) ≤ x` from `1 ≤ C·x`, `x ≥ 0`. -/
theorem wc_inv_of_one_le {x : R} {C : Nat} (hx : R.Le (R.ofQ 0) x) (h : R.Le (R.ofQ 1) (R.ofQ (mq C) * x)) :
    R.Le (R.ofQ (invSucc C)) x := by
  have hi : R.Le (R.ofQ 0) (R.ofQ (invSucc C)) := R.ofQ_le (invSucc_nonneg C)
  have h1 := R.mul_le_mul_left' hi h
  have hq : Q.Le (invSucc C * mq C) 1 := by
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc C)) (e2 := .mul (.const (invSucc C)) (.const 1))
    fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring)) (R.le_trans h1 ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (invSucc C)) (.mul (.const (mq C)) (.var 0)))
    (e2 := .mul (.const (invSucc C * mq C)) (.var 0)) fun v => by qrc)) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hq) hx) (R.le_of_eqv ?_)
  exact RE.eqv [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc

/-- The constant of the far case at radius `S` and zeta rate `k`. -/
abbrev wcFarC (S k : Nat) : Nat :=
  (2 * (3 + 1) * (3 + 1) + 1) * ((E1 ^ (8 * 1) - 1 + 1) * (GLA S + 1)) * (2 * (k + 1) * (k + 1) + 1)

/-- **Away from `w = ½`** (the argument of `Cx.xi_far_low` with a rate `k` of `(s−1)ζ(s)` at the point `2w`). -/
theorem wc_far_low {S k : Nat} {w : Cx} (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hre1 : R.Le w.re (R.ofQ (mq 1)))
    (hw : R.Le (norm w) (R.ofQ (mq S))) (hk : R.Le (R.ofQ (invSucc 0)) (norm (w + -hf)))
    (hz : ∀ (hs : ZStrip 3 (w + w)) (hS : R.Le (norm (w + w)) (R.ofQ (mq (S + S)))),
      R.Le (R.ofQ (invSucc k)) (norm (zeta1 3 (S + S) (w + w) hs hS))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (wcFarC S k)) * normSq (Xi w)) := by
  have hfd : FD 3 S 0 w := ⟨hq, hw, hk⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨0, hc.2⟩
  have hX2 : Eqv (Xi w) ((w * (exp (-(w * ofR R.lpi)) * Gam 3 S w hq hw)) *
      zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact w) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hN : R.Eqv (normSq (Xi w)) ((normSq w * (normSq (exp (-(w * ofR R.lpi))) * normSq (Gam 3 S w hq hw))) *
      normSq (zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2)) :=
    R.eqv_trans (normSq_respects hX2) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))) (R.eqv_refl _)))
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hq
  have b1 := one_le_nsq (k := 3) (R.le_trans hq (R.le_trans (R.le_abs_self' _) (abs_re_le w)))
  have b2 := one_le_of_inv (exp_lpi_low h0 hre1)
  have b3 := one_le_of_inv (gam_low_all hq hw)
  have b4 := one_le_nsq (hz hc.1.1 hc.1.2)
  have b := one_le_mul2 (one_le_mul2 b1 (one_le_mul2 b2 b3)) b4
  exact R.le_trans b (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hN)))

theorem wc_gap12 : Q.Lt (mq 1 + (invSucc 3 + invSucc 3)) (mq 2) := by unfold Q.Lt mq ofInt invSucc; decide

/-- **`|ξ| ≥ 1/(c+1)` on `a ≤ Re w ≤ 3/4`, `|Im w| ≤ Y`**, under `ZeroFreeHalfPlaneU θ` with `θ + 1/(M+1) ≤ 2a`. -/
theorem wc_xi_low {θ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ θ)) {M : Nat} {a : Q} (ha4 : Q.Le (invSucc 3) a)
    (ha : Q.Le (θ + invSucc M) (a + a)) (Y : Nat) :
    ∃ c : Nat, ∀ w : Cx, R.Le (R.ofQ a) w.re → R.Le w.re (R.ofQ (invSucc 3 + invSucc 1)) →
      R.Le (R.abs w.im) (R.ofQ (mq Y)) → R.Le (R.ofQ (invSucc c)) (norm (Xi w)) := by
  obtain ⟨k1, hk1⟩ := hz M (Y + 1 + (Y + 1))
  refine ⟨qyC + wcFarC (Y + 1) k1, fun w h1 h2 hY => ?_⟩
  have hq : R.Le (R.ofQ (invSucc 3)) w.re := R.le_trans (R.ofQ_le ha4) h1
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hq
  have hre1 : R.Le w.re (R.ofQ (mq 1)) := R.le_trans h2 (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))
  match R.Lt.cotrans (ltQa 3 wc_gap12) (R.abs w.im) with
  | .inl hlt =>
    -- `|Im w| ≥ 1`: the factorisation
    have him1 : R.Le (R.ofQ (mq 1)) (R.abs w.im) := R.le_of_lt hlt
    have hw : R.Le (norm w) (R.ofQ (mq (Y + 1))) := by
      show R.Le (R.abs w.re + R.abs w.im) _
      refine R.le_trans (R.add_le_add (xe_abs_of h0 hre1) hY) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq 1)) (.const (mq Y))) (e2 := .const (mq (Y + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))
    have hk : R.Le (R.ofQ (invSucc 0)) (norm (w + -hf)) := by
      have e : R.Eqv (R.abs (w + -hf).im) (R.abs w.im) :=
        R.abs_respects (RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)
      exact R.le_trans (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)) (R.le_trans him1
        (R.le_trans (R.le_of_eqv (R.eqv_symm e)) (abs_im_le _)))
    have hσ : R.Le (R.ofQ θ + R.ofQ (invSucc M)) (w + w).re :=
      R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le ha)
        (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add h1 h1)))
    have hf := wc_far_low hq hre1 hw hk (k := k1) fun hs hS => hk1 3 (Y + 1 + (Y + 1)) (w + w) hs hS hS hσ
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
      (norm_ge_of_normSq (wc_inv_of_one_le (normSq_nonneg' _) hf))
  | .inr hlt =>
    -- `|Im w| ≤ 2`: the unconditional box
    have him2 : R.Le (R.abs w.im) (R.ofQ (mq 2)) := R.le_of_lt hlt
    have hin : qyR.In w :=
      ⟨⟨hq, R.le_trans h2 (R.ofQ_le (by decide))⟩,
       ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-mq 2)) (e2 := .neg (.const (mq 2))) fun _ => Q.eqv_refl _))
          (R.le_trans (R.neg_le_neg him2) (negabs_le _)), R.le_trans (R.le_abs_self' _) him2⟩⟩
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (qy_low hin)

end Cx

end TDLean.Constructive
