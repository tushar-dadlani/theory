/-
  TDLean.Constructive.CxThetaLog -- **the upper side of the bracket for `Θ_T` with the classical width `c/log T`**
  (follow-up 6e (c'), W815).

  `Cx.zcutT_upper` (W810) bounds the truncated cut `Cx.ZCutT T` from above with the fixed width `δ(2T)` of the
  zero-free rectangle. Here the width is the one of `Cx.zero_free_unc` (W297):
  **`W(T) = 1/(7 M(blen(2T+10)) + 7 + B₀)`** (`Cx.zWid`, `M(L) = 8(aL + b) + 6C₀ + 47`, `B₀` a closed constant), which
  decays like `c/log T`.

  * **`Cx.tl_zeta_zero`**: a zero `w` of `ξ` apart from `½` with `¼ ≤ Re w ≤ 1` gives a zero `ρ = 2w` of
    `1 + (ρ − 1)η(ρ)` (from `ξ = 2w(w − ½)·π^{−w}Γ(w)·ζ(2w)`, `Cx.Xi_strip`, and the lower bounds for `|π^{−w}|²`,
    `|Γ(w)|²` (`Cx.gam_low_all`, any height) and `|w| ≥ ¼`), so `Re ρ ≤ 1 − W(2T)` by `Cx.zero_free_unc`.
  * **`Cx.zcutT_upper_log`**: no zero of `ξ` with `|Im w| ≤ T` has `Re w ≥ ½ − ½W(2T)`; in `s`, `Θ_{2T} ≤ 1 − W(2T)`.
    Zeros with `Re w > 3/4` are excluded by `Cx.zcutT_upper`, zeros near `½` by `Cx.tb_near` (`ξ(½) = ½`); the splits
    are cotransitivities with rational margins.
  * **`Cx.theta_bracket_log`**: `1/4 − 1/(k+1)` is in the cut (`T ≥ 8`), and nothing from `½ − ½·max(W(2T), δ(2T))` on.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaBracket
import TDLean.Constructive.CxZetaLineZero
import TDLean.Constructive.CxWindIter
import TDLean.Constructive.CxSpeiserLine

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- **The width of `Cx.zero_free_unc`** at height `T` (`≍ c/log T`). -/
abbrev zWid (T : Nat) : Q :=
  invSucc (7 * MmL (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) C0n (blen (2 * T + 10)) + 6
    + (nδ (T0u (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) + 2)).den)

theorem tl_cert {a b X : Q} (e : Q.Eqv (b + -a) X) (hX : Q.Le 0 X) : Q.Le a b :=
  Q.le_of_eqv_of_le (show Q.Eqv (a + 0) a by qeq) (Q.le_of_le_of_eqv (qadd_l a hX)
    (Q.eqv_trans (Q.add_respects (Q.eqv_refl a) (Q.eqv_symm e)) (by qeq)))

theorem tl_nn {a b : Q} (h : Q.Le a b) : Q.Le 0 (b + -a) :=
  Q.le_of_eqv_of_le (show Q.Eqv (a + -a) 0 by qeq) (Q.add_le_add h (Q.le_refl (-a)))

theorem tl_quarter (T : Nat) : Q.Le (invSucc 3) (invSucc 1 + -(invSucc 1 * zWid T)) :=
  Q.le_trans (by decide : Q.Le (invSucc 3) (invSucc 1 + -(invSucc 1 * invSucc 1)))
    (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.mul_le_mul_left' (invSucc_nonneg 1) (invSucc_anti (by omega)))))

/-- **A zero of `ξ` apart from `½` with `Re w ≤ 1` gives a zero of `ζ` at `2w`; so `Re(2w) ≤ 1 − W(2T)`.** -/
theorem tl_zeta_zero {T S kk : Nat} {w : Cx} (hw : FD 3 S kk w) (hre1 : R.Le w.re (R.ofQ 1))
    (him : R.Le (R.abs w.im) (R.ofQ (mq T))) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Le (w + w).re (R.ofQ 1 + -R.ofQ (zWid (2 * T))) := by
  have hC := FD_cdom hw
  have hs1 : ZStrip 1 (w + w) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const (invSucc 3)) (.const (invSucc 3)))
      fun _ => by simp only [RE.ev]; decide)) (R.add_le_add hw.1 hw.1)
  have hre2 : R.Le (w + w).re (R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add hre1 hre1) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const (mq 2))
      fun _ => by simp only [RE.ev]; decide))
  have hT : R.Le (R.abs (w + w).im) (R.ofQ (mq (2 * T))) := by
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add him him) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_)))
    unfold mq ofInt Q.Le; simp only [add_num, add_den]; push_cast; omega
  have hdz := tb_dzeta hC.1.1 hC.1.2 ⟨kk, hC.2⟩
  have st := eqv_trans (Xi_strip hw) (eqv_trans (tb_rearr _ _ _ _) (mul_respects (tb_PZ _ _) (eqv_refl _)))
  have hE := exp_lpi_low (R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hw.1) (le_bound_mq w.re)
  have hG := gam_low_all hw.1 hw.2.1
  have hwn : R.Le (R.ofQ (invSucc 3)) (norm w) := le_norm_re hw.1
  generalize zetaC 3 (S + S) (w + w) hC.1.1 hC.1.2 ⟨kk, hC.2⟩ = Z at hdz st
  generalize exp (-(w * ofR R.lpi)) = E at hE st
  generalize Gam 3 S w hw.1 hw.2.1 = G at hG st
  generalize ((w + w) + -ofR (R.ofQ 1)) * Z = Y at hdz st
  -- `|EG|² ≥ 1/(m+1)`
  generalize hA : E1 ^ (8 * R.bound w.re) - 1 = a at hE
  have hEG := rmul_le2 hE hG (normSq_nonneg' E) (R.ofQ_le (invSucc_nonneg _))
  have hp : R.Le (R.ofQ (invSucc (a * GLA S + a + GLA S))) (R.abs (normSq (E * G))) := by
    refine R.le_trans ?_ (R.le_trans hEG (R.le_trans (R.le_of_eqv (R.eqv_symm (normSq_mul E G))) (R.le_abs_self' _)))
    refine R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (a * GLA S + a + GLA S)))
      (e2 := .mul (.const (invSucc a)) (.const (invSucc (GLA S)))) fun _ => by simp only [RE.ev]; qeq)
  have e1 : R.Eqv (normSq (E * G) * normSq (w * Y)) (R.ofQ 0) :=
    R.eqv_trans (R.mul_comm _ _) (R.eqv_trans (R.eqv_symm (normSq_mul _ _))
      (R.eqv_trans (normSq_respects (eqv_trans (eqv_symm st) h0))
        (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0))) (e2 := .const 0)
          fun v => by simp only [RE.ev]; decide)))
  have hY : Eqv Y (ofR (R.ofQ 0)) :=
    zero_of_mul_apart ⟨3, hwn⟩ (eqv_zero_of_normSq (R.eqv_zero_of_mul_apart hp e1))
  have hzero : Eqv (ofR (R.ofQ 1) + ((w + w) + -ofR (R.ofQ 1)) * eta 1 (S + S) (w + w) hs1 hC.1.2) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (eqv_refl _))))
      (eqv_trans (eqv_symm hdz) hY)
  exact zero_free_unc hs1 hC.1.2 hre2 hT hzero

/-- **The upper side with the width `c/log T`**: no zero of `ξ` with `|Im w| ≤ T` has `Re w ≥ ½ − ½W(2T)`; in `s`,
  `Θ_{2T} ≤ 1 − W(2T)`. -/
theorem zcutT_upper_log (T : Nat) {q : Q} (hq : Q.Le (invSucc 1 + -(invSucc 1 * zWid (2 * T))) q) : ¬ ZCutT T q := by
  rintro ⟨w, h0, him, k, hk⟩
  have hre : R.Le (R.ofQ (invSucc 1 + -(invSucc 1 * zWid (2 * T)))) w.re :=
    R.le_trans (R.ofQ_le (Q.le_trans hq (Q.le_of_lt (zc_lt q k)))) hk
  rcases (ltQw (a := invSucc 1 + invSucc 3) (b := 1) 15 (by decide)).cotrans w.re with hbig | hsm
  · -- `Re w > 3/4`: excluded by the fixed-width bound
    refine zcutT_upper T (q := invSucc 1) ?_ ⟨w, h0, him, 3, R.le_of_lt hbig⟩
    exact tl_cert (X := invSucc 1 * nδ (2 * T)) (by qeq)
      (Q.mul_nonneg (invSucc_nonneg 1) (Q.le_trans (invSucc_nonneg _) (nδ_ge (2 * T) 0)))
  · have hSw : R.Le (norm w) (R.ofQ (mq (R.bound (norm w) + 1))) :=
      R.le_trans (le_bound_mq _) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))))
    rcases (ltQ_margin ((Xi_hasDeriv (R.bound (norm w) + 1)).1 0 + (XB' (R.bound (norm w) + 1) + 1) * (3 + 1))).cotrans
        (norm (w + -hf)) with h | h
    · have hup := tl_zeta_zero ⟨R.le_trans (R.ofQ_le (tl_quarter _)) hre, hSw, R.le_of_lt h⟩ (R.le_of_lt hsm) him h0
      generalize zWid (2 * T) = W at hup hq
      have hlo : R.Le (R.ofQ ((q + invSucc k) + (q + invSucc k))) (w + w).re :=
        R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hk hk)
      have e : R.Eqv (R.ofQ 1 + -R.ofQ W) (R.ofQ (1 + -W)) :=
        RE.eqv [] (e1 := .add (.const 1) (.neg (.const W))) (e2 := .const (1 + -W)) fun _ => Q.eqv_refl _
      have hQ : Q.Le ((q + invSucc k) + (q + invSucc k)) (1 + -W) :=
        R.ofQ_le_reflect (R.le_trans hlo (R.le_trans hup (R.le_of_eqv e)))
      have hc : Q.Le (invSucc k + invSucc k) 0 :=
        tl_cert (X := (1 + -W + -((q + invSucc k) + (q + invSucc k))) + (q + -(invSucc 1 + -(invSucc 1 * W)))
          + (q + -(invSucc 1 + -(invSucc 1 * W)))) (by qeq)
          (Q.add_nonneg (Q.add_nonneg (tl_nn hQ) (tl_nn hq)) (tl_nn hq))
      exact Q.not_lt_of_le hc (Q.lt_of_lt_of_le (invSucc_pos' k) (Q.le_add_of_nonneg_right (invSucc_nonneg k)))
    · exact tb_near (Nat.le_add_left 1 _) hSw (R.le_of_lt h) h0

/-- **The bracket with the classical width**: for `T ≥ 8`, `1/4 − 1/(k+1)` is in the truncated cut, and nothing from
  `½ − ½W(2T)` (or from `½ − ½δ(2T)`) on is; in `s`, `½ ≤ Θ_{2T} ≤ 1 − max(W(2T), δ(2T))`. -/
theorem theta_bracket_log (T : Nat) (hT : 8 ≤ T) :
    (∀ k : Nat, ZCutT T (invSucc 3 + -invSucc k)) ∧
      ∀ q : Q, (Q.Le (invSucc 1 + -(invSucc 1 * zWid (2 * T))) q ∨ Q.Le (invSucc 1 + -(invSucc 1 * nδ (2 * T))) q) →
        ¬ ZCutT T q :=
  ⟨zcutT_quarter hT, fun _ hq => hq.elim (fun h => zcutT_upper_log T h) (fun h => zcutT_upper T h)⟩

end Cx

end TDLean.Constructive
