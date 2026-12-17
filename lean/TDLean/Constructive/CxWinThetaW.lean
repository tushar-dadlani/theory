/-
  TDLean.Constructive.CxWinThetaW -- **W1170: exponential growth of the one-parameter Weil function bounds Θ
  (one direction; RH stays open)** (move 18 / Θ link, step 8).

  `qSh u` is the arithmetic side of the explicit formula at the weight `cos(uz)·ĝ(z)` (W1100), `u = log x`. In the
  window form (move 18, `Cx.qSh_window`) `qSh u = poleW u + archW u − 2·winW u`, `poleW u ≍ e^{u/2}`.
  The growth hypothesis, for rational `θ ∈ [1/2, 3/4)`:

      (G_θ)   ∃ C, ∀ u ≥ 0,  qSh u ≤ C·e^{(θ−1/2)u}

  says that the window sums of the primes (weights `Λ(n)n^{−1/2}`, `e^{u−2} < n < e^{u+2}`) cancel the pole up to a
  one-sided error `e^{(θ−1/2)u}`, i.e. a relative error `≪ e^{(θ−1)u} = x^{θ−1}`; in nats per unit of length `u`,
  the pole carries `1/2` and at most `θ − 1/2` survives cancellation (θ = 1/2: a bounded error; θ = 1 would be the
  trivial size). Proved here (a consequence of the hypothesis, by the exponent-shifted Landau argument of move 16):
  * **`Cx.twgr_noXi`**, **`Cx.qgrowth_theta`**: (G_θ) ⇒ no zero `w` of `ξ(2w)` with `Re w ≥ q + 1/(k+1)`, any
    rational `q > θ/2` — this is `ThetaLe θ` (`∀ q > θ/2, ¬ ZCut q`, CxQuasiTheta / CxThetaCut) unfolded;
  * **`Cx.qgrowth_zerofree`**: (G_θ) ⇒ no zero of `(s−1)ζ(s)` with `Re s ≥ θ + 1/(m+1)` — this is `NoZeroQ θ`
    (CxQuasiTheta) unfolded, the zero rung of the quasi-RH ladder `QLadder θ` (move 8);
  * `Cx.qgrowth_half_rh`: at `θ = 1/2` this gives RH (a form of `Cx.qshift_rh`);
  * the window form: **`Cx.window_zerofree`** (window sums cancel half the pole up to `C·e^{(θ−1/2)u}` ⇒ no zero
    with `Re s ≥ θ + 1/(m+1)`).
  (The ladder modules cannot be imported next to the CxQShift chain — name clashes `rho4_le`, `lamI` in their import
  chains — so the conclusions are stated with the bodies of `NoZeroQ θ` and `ThetaLe θ` written out.)

  Not proved: the converse (no zero right of θ ⇒ G_{θ+ε}); it needs a contour shift of the Weil functional into the
  zero-free region with ζ′/ζ growth bounds there (see `theta_window.md` §2.2). The range θ < 3/4 comes from reusing
  the Taylor constants of move 16. Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaV
import TDLean.Constructive.CxWinRH
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The margin -/

theorem tw_alpha (δ : Q) (k : Nat) : Q.Le (twgrα δ (2 * k + 7)) (invSucc 3 + δ * invSucc 1 + invSucc k) := by
  have eE : qchE (2 * k + 7) = invSucc (64 * (2 * k + 7) + 63) := rfl
  have h1 : Q.Le (qchE (2 * k + 7) + qchE (2 * k + 7)) (invSucc (2 * k + 1)) := by
    rw [eE]
    exact Q.le_trans (Q.add_le_add (invSucc_anti (by omega : 2 * (4 * k + 3) + 1 ≤ 64 * (2 * k + 7) + 63))
      (invSucc_anti (by omega : 2 * (4 * k + 3) + 1 ≤ 64 * (2 * k + 7) + 63)))
      (Q.le_trans (Q.le_of_eqv (invSucc_double _)) (invSucc_anti (by omega)))
  have h2 : Q.Le (invSucc (2 * (2 * k + 7) + 1)) (invSucc (2 * k + 1)) := invSucc_anti (by omega)
  refine Q.le_trans (Q.le_of_eqv (Q.add_assoc _ _ _)) (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_le_add h2 h1)) ?_)
  exact Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (invSucc_double _))

/-! ## No zero of `ξ` right of `1/4 + δ/2` -/

/-- **Under `QsHd` (`qSh u ≤ C·e^{δu}`), no zero `w` of `ξ(2w)` with `Re w ≥ 1/4 + δ/2 + 1/(k+1)`**, for
  `δ + 1/(j_d+1) ≤ 1/4`. -/
theorem twgr_noXi (H : QsHd) {jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) (w : Cx)
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) (k : Nat) (hre : R.Le (R.ofQ (invSucc 3 + H.δ * invSucc 1 + invSucc k)) w.re) :
    False := by
  have hw := norm_le_cxM w
  have h10 : R.Le (R.ofQ 1) (R.ofQ 0) := by
    refine R.le_cases (w.re + -R.ofQ (mq 9 * invSucc 15)) (fun hn => ?_) (fun hp => ?_)
    · exact False.elim (twgr_main H (fun _ hz => qy_low hz) hq (K := 2 * k + 7) (T := cxM w) (by omega)
        ⟨R.le_trans (R.ofQ_le (tw_alpha H.δ k)) hre, qy_le_of_sub hn (Q.le_refl _),
          R.le_trans (Cx.abs_im_le _) hw⟩ hz)
    · have h916 : R.Le (R.ofQ (mq 9 * invSucc 15)) w.re :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 9 * invSucc 15)) (e2 := .add (.const 0)
          (.const (mq 9 * invSucc 15))) fun v => by simp only [RE.ev]; decide)) (R.le_trans (R.add_le_add hp (R.le_refl _))
          (R.le_of_eqv (RE.eqv [w.re] (e1 := .add (.add (.var 0) (.neg (.const (mq 9 * invSucc 15))))
            (.const (mq 9 * invSucc 15))) (e2 := .var 0) fun v => by simp only [RE.ev]; generalize v 0 = a; qk_ring)))
      exact False.elim (qgr_pos_false (qgr_xi_low h916 hw) (R.le_of_eqv (norm_zero_eqv hz)))
  exact absurd (R.ofQ_le_reflect h10) (by decide)

/-- **Under `QsHd`, no exact zero of `(s−1)ζ(s)` with `Re s ≥ 1/2 + δ + 1/(m+1)`.** -/
theorem twgr_nozero (H : QsHd) {jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) :
    ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ ((invSucc 1 + H.δ) + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False := by
  intro j S s hs hS m hre h0
  have hq1 : Q.Le (invSucc 1) ((invSucc 1 + H.δ) + invSucc m) :=
    Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv (invSucc 1) ((invSucc 1 + 0) + 0)))
      (Q.add_le_add (Q.add_le_add (Q.le_refl _) H.hδ0) (invSucc_nonneg m))
  have hz := qgm_xi_zero hs hS (R.le_trans (R.ofQ_le hq1) hre) h0
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ ((invSucc 1 + H.δ) + invSucc m)) (R.ofQ (invSucc 1) * s.re) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hre
  have e : R.Eqv (R.ofQ (invSucc 3 + H.δ * invSucc 1 + invSucc (2 * m + 1)))
      (R.ofQ (invSucc 1) * R.ofQ ((invSucc 1 + H.δ) + invSucc m)) :=
    RE.eqv [] (e1 := .const (invSucc 3 + H.δ * invSucc 1 + invSucc (2 * m + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const ((invSucc 1 + H.δ) + invSucc m))) fun v => by
        simp only [RE.ev]; generalize H.δ = d; unfold Q.Eqv invSucc
        simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  exact twgr_noXi H hq _ hz (2 * m + 1) (R.le_of_eqv_of_le e (R.le_trans h1 (R.le_of_eqv (R.eqv_symm (qgm_re s)))))

/-! ## The growth hypothesis -/

/-- **`(G_θ)`**: `qSh u ≤ C·e^{(θ−1/2)u}` for all `u ≥ 0`. -/
def QGrowth (θ : Q) : Prop := ∃ C : R, ∀ u : R, R.Le (R.ofQ 0) u → R.Le (qSh u) (C * R.exp (R.ofQ (θ + -invSucc 1) * u))

theorem tw_hq {θ : Q} {jd : Nat} (hθ : Q.Le (θ + invSucc jd) (mq 3 * invSucc 3)) :
    Q.Le ((θ + -invSucc 1) + invSucc jd) (invSucc 3) := by
  have e1 : Q.Eqv ((θ + -invSucc 1) + invSucc jd) ((θ + invSucc jd) + -invSucc 1) := by
    generalize θ = t; generalize invSucc jd = i; unfold Q.Eqv invSucc
    simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (Q.add_le_add hθ (Q.le_refl _)) (by decide))

theorem tw_d0 {θ : Q} (hθ0 : Q.Le (invSucc 1) θ) : Q.Le 0 (θ + -invSucc 1) := by
  have e1 : Q.Eqv 0 (invSucc 1 + -invSucc 1) := by decide
  exact Q.le_trans (Q.le_of_eqv e1) (Q.add_le_add hθ0 (Q.le_refl _))

/-- The hypotheses `QsHd` from `(G_θ)`, with `δ = θ − 1/2`. -/
theorem tw_qsh {θ : Q} (hθ0 : Q.Le (invSucc 1) θ) {jd : Nat} (hθ : Q.Le (θ + invSucc jd) (mq 3 * invSucc 3))
    (h : QGrowth θ) : ∃ H : QsHd, H.δ = θ + -invSucc 1 := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨M, hM⟩ := qa_bd (gedgeF_dec S0.adm).2
  exact ⟨⟨(gedgeF_dec S0.adm).1, (gedgeF_dec S0.adm).2, M, hM, θ + -invSucc 1, tw_d0 hθ0,
    Q.le_trans (Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' jd))) (tw_hq hθ)) (by decide),
    R.abs C, R.abs_nonneg C, fun u hu => R.le_trans (hC u hu) (R.mul_le_mul_nonneg (R.le_abs_self' C) (R.exp_nonneg _))⟩,
    rfl⟩

/-- **`(G_θ)` ⇒ no zero of `(s−1)ζ(s)` with `Re s ≥ θ + 1/(m+1)`** (`NoZeroQ θ` written out), for rational
  `θ ≥ 1/2` with `θ + 1/(j_d+1) ≤ 3/4`. A consequence of the hypothesis `(G_θ)`, which is not proved. -/
theorem qgrowth_zerofree {θ : Q} (hθ0 : Q.Le (invSucc 1) θ) {jd : Nat} (hθ : Q.Le (θ + invSucc jd) (mq 3 * invSucc 3))
    (h : QGrowth θ) :
    ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ (θ + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False := by
  obtain ⟨H, hH⟩ := tw_qsh hθ0 hθ h
  have hq : Q.Le (H.δ + invSucc jd) (invSucc 3) := hH ▸ tw_hq hθ
  intro j S s hs hS m hre h0
  refine twgr_nozero H hq j S s hs hS m (R.le_trans (R.ofQ_le (Q.le_of_eqv ?_)) hre) h0
  rw [hH]; generalize θ = t; generalize invSucc m = i; unfold Q.Eqv invSucc
  simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **`(G_θ)` ⇒ `Θ ≤ θ` in the cut form** (`ThetaLe θ` written out: no rational `q > θ/2` is in `ZCut`). -/
theorem qgrowth_theta {θ : Q} (hθ0 : Q.Le (invSucc 1) θ) {jd : Nat} (hθ : Q.Le (θ + invSucc jd) (mq 3 * invSucc 3))
    (h : QGrowth θ) : ∀ q : Q, Q.Lt (θ * invSucc 1) q →
      ¬ ∃ w : Cx, Eqv (Xi w) (ofR (R.ofQ 0)) ∧ ∃ k : Nat, R.Le (R.ofQ (q + invSucc k)) w.re := by
  obtain ⟨H, hH⟩ := tw_qsh hθ0 hθ h
  have hq : Q.Le (H.δ + invSucc jd) (invSucc 3) := hH ▸ tw_hq hθ
  intro q hlt ⟨w, hz, k, hk⟩
  have e : Q.Eqv (invSucc 3 + H.δ * invSucc 1) (θ * invSucc 1) := by
    rw [hH]; generalize θ = t; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
    push_cast; iring
  refine twgr_noXi H hq w hz k (R.le_trans (R.ofQ_le ?_) hk)
  exact Q.add_le_add (Q.le_trans (Q.le_of_eqv e) (Q.le_of_lt hlt)) (Q.le_refl _)

/-- **At `θ = 1/2`: `qSh u ≤ C·e^{0·u}` ⇒ RH** (a form of `Cx.qshift_rh`; RH is open, the hypothesis is not proved). -/
theorem qgrowth_half_rh (h : QGrowth (invSucc 1)) : RiemannHypothesis :=
  rh_of_nozero (qgrowth_zerofree (Q.le_refl _) (jd := 3) (by decide) h)

/-! ## The window form -/

/-- **The window statement with an exponential majorant**: the window sums cancel half the pole up to
  `C·e^{(θ−1/2)u}`, uniformly as the window slides. -/
def WinGrowth (θ : Q) (C : R) : Prop :=
  ∀ u : R, R.Le (R.ofQ 0) u → ∀ a b : Nat, (∀ m, m < a → R.Le (R.lnat m + R.ofQ (mq 2)) u) →
    R.Le (u + R.ofQ (mq 2)) (R.lnat (a + b)) →
    R.Le (R.ofQ (invSucc 1) * (poleW u + archW u) + -(C * R.exp (R.ofQ (θ + -invSucc 1) * u))) (winW u a b)

/-- **The window bound gives `(G_θ)`** (with constant `2C`). -/
theorem window_growth {θ : Q} {C : R} (h : WinGrowth θ C) : QGrowth θ := by
  refine ⟨R.ofQ (mq 2) * C, fun u hu => ?_⟩
  have hhi := win_cover u
  have hlo : ∀ m, m < 0 → R.Le (R.lnat m + R.ofQ (mq 2)) u := fun m hm => absurd hm (Nat.not_lt_zero m)
  have hb := h u hu 0 _ hlo hhi
  have hw := qSh_window u hu 0 _ hlo hhi
  refine R.le_of_eqv_of_le hw ?_
  generalize poleW u + archW u = P at hb ⊢
  generalize winW u 0 (2 ^ (2 * (R.bound u + 2))) = W at hb ⊢
  generalize R.exp (R.ofQ (θ + -invSucc 1) * u) = E at hb ⊢
  have h2 : R.Le (R.ofQ 2 * (R.ofQ (invSucc 1) * P + -(C * E))) (R.ofQ 2 * W) :=
    R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hb
  refine R.le_trans (R.add_le_add (R.le_refl P) (R.neg_le_neg h2)) (R.le_of_eqv ?_)
  exact RE.eqv [P, C, E] (e1 := .add (.var 0) (.neg (.mul (.const 2) (.add (.mul (.const (invSucc 1)) (.var 0))
      (.neg (.mul (.var 1) (.var 2)))))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 1)) (.var 2)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring

/-- **Window form**: if the window sums cancel half the pole up to `C·e^{(θ−1/2)u}` (θ ∈ [1/2, 3/4)), then no zero of
  `(s−1)ζ(s)` has `Re s ≥ θ + 1/(m+1)`. A consequence of an unproved hypothesis; RH stays open. -/
theorem window_zerofree {θ : Q} (hθ0 : Q.Le (invSucc 1) θ) {jd : Nat} (hθ : Q.Le (θ + invSucc jd) (mq 3 * invSucc 3))
    {C : R} (h : WinGrowth θ C) :
    ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ (θ + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False :=
  qgrowth_zerofree hθ0 hθ (window_growth h)

end Cx

end TDLean.Constructive
