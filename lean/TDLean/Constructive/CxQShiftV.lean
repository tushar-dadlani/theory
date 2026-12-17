/-
  TDLean.Constructive.CxQShiftV -- **W1122: no zero of `ξ` off the line, given `QsH`** (move 16, option B, step 2,
  T7 of route T, part 5).

  * `Cx.qgr_xi_low`: `|ξ(w)| ≥ 1/(C+1)` for `Re w ≥ 9/16`, `‖w‖ ≤ S` (`Cx.xi_lowN`, `ζ(2w)` with `Re 2w ≥ 9/8`);
  * `Cx.qgr_dbd`: `|ξ′(w)| ≤ B·|ξ(w)|` where `𝒢(w) = 0` (multiply `𝒢` by `s³`, divide by `s⁴κĝ`, W1121);
  * `Cx.qgr_main`: a zero `w₀` with `1/4 + 1/(2K+2) + 2/(64K+64) ≤ Re w₀ ≤ 9/16` contradicts the discrete Grönwall
    inequality (`Cx.gronwall`) along the horizontal segment from `9/16 + i Im w₀` (`𝒢 = 0` there, `Cx.qch_zero`);
  * **`Cx.qgr_nozero`**: given `QsH`, no exact zero of `(s−1)ζ(s)` with `Re s ≥ 1/2 + 1/(m+1)`;
  * **`Cx.qgr_rh`**: `QsH → RiemannHypothesis` (`Cx.rh_of_nozero`).

  RH is open: `QsH` contains the hypothesis `qSh u ≤ C` for all `u ≥ 0`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftU
import TDLean.Constructive.CxMonoConvDich
import TDLean.Constructive.CxXiA1
import TDLean.Constructive.CxMertensG
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `|ξ|` on `Re w ≥ 9/16` -/

/-- The constant of `Cx.qgr_xi_low`. -/
abbrev qgrC (S : Nat) : Nat := cmW 15 (cmW 3 (cmW 15 (cmW (2 * eB (S * cxM (ofR R.lpi))) (cmW (GLA S) (zK 7)))))

theorem qgr_xi_low {w : Cx} {S : Nat} (h1 : R.Le (R.ofQ (mq 9 * invSucc 15)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc (qgrC S))) (norm (Xi w)) := by
  have hk : R.Le (R.ofQ (invSucc 15)) (norm (w + -hf)) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (Cx.abs_re_le _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 15))
      (e2 := .add (.const (mq 9 * invSucc 15)) (.neg (.const (invSucc 1)))) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add h1 (R.le_refl _))
  have hfd : FD 3 S 15 w := ⟨R.le_trans (R.ofQ_le (by decide)) h1, hS, hk⟩
  have hz : ZHalf 7 (w + w) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 7)))
    (e2 := .add (.const (mq 9 * invSucc 15)) (.const (mq 9 * invSucc 15))) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add h1 h1)
  have hζ := R.le_of_le_of_eqv (zeta_lower hz) (norm_respects (zeta_eqv_zetaC hz (FD_cdom hfd).1.1 (FD_cdom hfd).1.2
    ⟨15, (FD_cdom hfd).2⟩))
  exact R.le_trans (R.ofQ_le (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _)
    (wcm_le (Q.le_refl _) (Q.le_refl _)))))))
    (xi_lowN hfd hζ (exp_neg_low (bd_mul hS (norm_le_cxM _))))

theorem qgr_pos_false {x : R} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) x) (h0 : R.Le x (R.ofQ 0)) : False := by
  have := R.ofQ_le_reflect (R.le_trans h h0)
  unfold Q.Le invSucc at this; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at this
  push_cast at this; omega

theorem qgr_zero_norm {z : Cx} (h : Eqv z (ofR (R.ofQ 0))) : R.Le (norm z) (R.ofQ 0) := R.le_of_eqv (norm_zero_eqv h)

/-! ## The derivative bound where `𝒢 = 0` -/

theorem qgr_sbd {K S : Nat} {w : Cx} (hw : qnD K S w) : R.Le (norm (qns w)) (R.ofQ (mq ((mq 2).num.natAbs * S +
    (-invSucc 1).num.natAbs))) :=
  bd_add (bd_mul (qy_nq _) hw.2.2) (qy_nq _)

/-- The derivative constant. -/
abbrev qgrSz (S : Nat) : Nat := (mq 2).num.natAbs * S + (-invSucc 1).num.natAbs

abbrev qgrB (H : QsH) (K S BΦ : Nat) : Nat :=
  2 * (qlbK K (qgrSz S) + 1) * (qgrSz S * qgrSz S * qgrSz S * (qgrSz S * (qeK H K * (0 + 2) + 2) +
    (-1 : Q).num.natAbs * cxM (ofR H.C) + qgrSz S * BΦ))

theorem qgr_alg (s X Y κ a d : Cx) :
    Eqv (s * s * s * (X * Y + s * (κ * (a * d)))) (s * s * s * (X * Y) + s * s * s * s * (κ * a) * d) :=
  CE.eqv [s, X, Y, κ, a, d] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 1) (.var 2))
      (.mul (.var 0) (.mul (.var 3) (.mul (.var 4) (.var 5))))))
    (e2 := .add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 1) (.var 2)))
      (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.var 3) (.var 4))) (.var 5)))
    (fun v => by cering) (fun v => by cering)

theorem qgr_solve {A u d : Cx} (h : Eqv (A + u * d) (ofR (R.ofQ 0))) (a : Apart0 u) : Eqv d (inv u a * -A) := by
  have e1 : Eqv d ((u * inv u a) * d) := eqv_symm (eqv_trans (mul_respects (mul_inv u a) (eqv_refl _)) (one_mul_eqv _))
  refine eqv_trans e1 ?_
  refine eqv_trans (CE.eqv [A, u, d, inv u a] (e1 := .mul (.mul (.var 1) (.var 3)) (.var 2))
    (e2 := .add (.mul (.var 3) (.add (.var 0) (.mul (.var 1) (.var 2)))) (.mul (.var 3) (.neg (.var 0))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) h) (fc6 _)) (eqv_refl _))
    (CE.eqv [inv u a * -A] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))

theorem qgr_c (a b c : Nat) (X : R) :
    R.Eqv (R.ofQ (mq (2 * (a + 1))) * (R.ofQ (mq b) * (X * R.ofQ (mq c)))) (R.ofQ (mq (2 * (a + 1) * (b * c))) * X) :=
  RE.eqv [X] (e1 := .mul (.const (mq (2 * (a + 1)))) (.mul (.const (mq b)) (.mul (.var 0) (.const (mq c)))))
    (e2 := .mul (.const (mq (2 * (a + 1) * (b * c)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
      push_cast; iring

/-- **`|ξ′(w)| ≤ B·|ξ(w)|` where `𝒢(w) = 0`.** -/
theorem qgr_dbd (H : QsH) {K S : Nat} {w : Cx} (hw : qnD K S w) (hG0 : Eqv (qnG H K S w hw) (ofR (R.ofQ 0))) {BΦ : Nat}
    (hBΦ : ∀ s hs, R.Le (norm (qΦ H.hG s hs)) (R.ofQ (mq BΦ))) :
    R.Le (norm (Xid w)) (R.ofQ (mq (qgrB H K S BΦ)) * norm (Xi w)) := by
  have hs := qgr_sbd hw
  have hu := qlb_u4 (qn_dom1 hw) hs
  have e1 := qgr_alg (qns w) (Xi w) (qns w * qE H K (qns w) (qn_dom1 hw) + ofR (R.ofQ (-1)) * ofR H.C +
    qns w * qΦ H.hG (qns w) (qn_dom2 hw)) qnκ (adW S0.adm w) (Xid w)
  have h0 := eqv_trans (eqv_symm e1) (eqv_trans (mul_respects (eqv_refl _) hG0) (fc6 _))
  have e2 := qgr_solve h0 ⟨_, hu⟩
  have hY : R.Le (norm (qns w * qE H K (qns w) (qn_dom1 hw) + ofR (R.ofQ (-1)) * ofR H.C +
      qns w * qΦ H.hG (qns w) (qn_dom2 hw)))
      (R.ofQ (mq (qgrSz S * (qeK H K * (0 + 2) + 2) + (-1 : Q).num.natAbs * cxM (ofR H.C) + qgrSz S * BΦ))) :=
    bd_add (bd_add (bd_mul hs (dLim_bd _)) (bd_mul (qy_nq _) (norm_le_cxM _))) (bd_mul hs (hBΦ _ _))
  have hs3 := bd_mul (bd_mul hs hs) hs
  have t : R.Le (norm (qns w * qns w * qns w * (Xi w * (qns w * qE H K (qns w) (qn_dom1 hw) + ofR (R.ofQ (-1)) * ofR H.C +
      qns w * qΦ H.hG (qns w) (qn_dom2 hw)))))
      (R.ofQ (mq (qgrSz S * qgrSz S * qgrSz S)) * (norm (Xi w) *
        R.ofQ (mq (qgrSz S * (qeK H K * (0 + 2) + 2) + (-1 : Q).num.natAbs * cxM (ofR H.C) + qgrSz S * BΦ)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hs3 (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hY))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hinv : R.Le (norm (inv (qns w * qns w * qns w * qns w * (qnκ * adW S0.adm w)) ⟨_, hu⟩))
      (R.ofQ (mq (2 * (qlbK K (qgrSz S) + 1)))) := norm_inv_le _ _
  refine R.le_trans (R.le_of_eqv (norm_respects e2)) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2
    hinv (R.le_of_eqv_of_le (norm_neg _) t) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact qgr_c _ _ _ _

/-! ## Grönwall along a horizontal segment -/

/-- `α_K = 1/4 + 1/(2K+2) + 2/(64K+64)`. -/
abbrev qgrα (K : Nat) : Q := invSucc 3 + invSucc (2 * K + 1) + (qchE K + qchE K)

/-- The Grönwall domain. -/
abbrev qgrD (K T : Nat) (w : Cx) : Prop :=
  R.Le (R.ofQ (qgrα K)) w.re ∧ R.Le w.re (R.ofQ (mq 9 * invSucc 15)) ∧ R.Le (R.abs w.im) (R.ofQ (mq T))

theorem qgrD_nD {K T : Nat} {w : Cx} (hw : qgrD K T w) : qnD K (T + 2) w := by
  have hα0 : Q.Le (invSucc 3 + invSucc (2 * K + 1)) (qgrα K) :=
    Q.le_trans (Q.le_of_eqv (by generalize invSucc 3 + invSucc (2 * K + 1) = x; unfold Q.Eqv; simp only [add_num, add_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))
      (Q.add_le_add (Q.le_refl _) (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hre0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.le_trans (Q.add_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)) hα0)) hw.1
  refine ⟨R.le_trans (R.ofQ_le hα0) hw.1, R.le_trans hw.2.1 (R.ofQ_le (by decide)), ?_⟩
  show R.Le (R.abs w.re + R.abs w.im) _
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg hre0)) hw.2.1) hw.2.2)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 9 * invSucc 15)) (.const (mq T)))
      (e2 := .const (mq 9 * invSucc 15 + mq T)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le ?_))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

theorem qgr_exp_low (B : Nat) : R.Le (R.ofQ (invSucc (eB B))) (R.exp (-R.ofQ (mq B))) := by
  have e1 : R.Eqv (R.exp (-R.ofQ (mq B)) * R.exp (R.ofQ (mq B))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.neg (.const (mq B)))
      (.const (mq B))) (e2 := .const 0) fun v => by simp only [RE.ev]; qk_ring)) R.exp_zero)
  have hq : Q.Le (invSucc (eB B) * mq (eB B)) 1 := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (eB B))) (e2 := .mul (.const (invSucc (eB B))) (.const 1))
    fun v => by simp only [RE.ev]; qk_ring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
      (R.le_trans (R.le_of_eqv (R.eqv_symm e1)) (R.mul_le_mul_left' (R.exp_nonneg _) (exp_le_eB B)))) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-R.ofQ (mq B))] (e1 := .mul (.const (invSucc (eB B)))
    (.mul (.var 0) (.const (mq (eB B))))) (e2 := .mul (.var 0) (.const (invSucc (eB B) * mq (eB B)))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize invSucc (eB B) = a; generalize mq (eB B) = b; qk_ring))
    (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (R.ofQ_le hq)) (R.le_of_eqv (RE.eqv [R.exp (-R.ofQ (mq B))]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)))

/-- **A zero `w₀` in the Grönwall domain is impossible.** -/
theorem qgr_main (H : QsH) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {K T : Nat}
    (hK : 3 ≤ K) {w₀ : Cx} (hw : qgrD K T w₀) (hz : Eqv (Xi w₀) (ofR (R.ofQ 0))) : False := by
  have hd0 := xiEnt.der (T + 2)
  have hd : HasDerivOnD (qgrD K T) (fun w _ => Xi w) (fun w _ => Xid w) (xiEnt.ω (T + 2)) :=
    hasDerivOnD_mono (D := Ball (T + 2)) (D' := qgrD K T) (F := fun w _ => Xi w) (F' := fun w _ => Xid w)
      (fun w hw => (qgrD_nD hw).2.2) hd0
  have hDe : ∀ {a b : Cx}, Eqv a b → qgrD K T a → qgrD K T b := fun e h =>
    ⟨R.le_trans h.1 (R.le_of_eqv e.1), R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) h.2.1,
      R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm e.2))) h.2.2⟩
  obtain ⟨_, _, BΦ, _, _, hbΦ, _⟩ := qΦ_holo H.hG
  have hB : ∀ z (hz : qgrD K T z), R.Le (norm (Xid z)) (R.ofQ (mq (qgrB H K (T + 2) BΦ)) * norm (Xi z)) := fun z hzD =>
    qgr_dbd H (qgrD_nD hzD) (qch_zero H hl hK (Nat.le_refl _) hzD.1 hzD.2.1 hzD.2.2 (qgrD_nD hzD)) (fun s hs => hbΦ s hs)
  generalize qgrB H K (T + 2) BΦ = Bn at hB
  generalize hc0 : cmW (qgrC (T + 2)) (eB (2 * Bn)) = c0
  generalize hN : xiEnt.ω (T + 2) (2 * c0 + 1) + 2 * Bn = N
  have hD0 : R.Le (R.ofQ 0) (R.ofQ (mq 9 * invSucc 15) + -w₀.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq 9 * invSucc 15))
      (.neg (.const (mq 9 * invSucc 15)))) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg hw.2.1))
  have hα0 : R.Le (R.ofQ 0) w₀.re := R.le_trans (R.ofQ_le (Q.add_nonneg (Q.add_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)) (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) hw.1
  have hD1 : R.Le (R.ofQ (mq 9 * invSucc 15) + -w₀.re) (R.ofQ 1) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hα0)) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .add (.const (mq 9 * invSucc 15)) (.neg (.const 0))) (e2 := .const (mq 9 * invSucc 15 + -0))
      fun v => by simp only [RE.ev]; exact Q.eqv_refl _) (R.ofQ_le (by decide)))
  generalize hDd : R.ofQ (mq 9 * invSucc 15) + -w₀.re = D at hD0 hD1
  have hre0 : R.Eqv w₀.re (R.ofQ (mq 9 * invSucc 15) + -D) := by
    rw [← hDd]; exact RE.eqv [w₀.re] (e1 := .var 0) (e2 := .add (.const (mq 9 * invSucc 15))
      (.neg (.add (.const (mq 9 * invSucc 15)) (.neg (.var 0))))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; qk_ring
  -- the step
  have hh0 : R.Le (norm (ofR (-(D * R.ofQ (invSucc N))))) (R.ofQ (invSucc N)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_neg_eqv _)
      (R.abs_of_nonneg (R.mul_nonneg hD0 (R.ofQ_le (invSucc_nonneg _))))))) (R.le_trans (R.mul_le_mul_nonneg hD1
        (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc N)))
          (e2 := .const (invSucc N)) fun v => by simp only [RE.ev]; qk_ring)))
  have hh : R.Le (norm (ofR (-(D * R.ofQ (invSucc N))))) (R.ofQ (invSucc (xiEnt.ω (T + 2) (2 * c0 + 1)))) :=
    R.le_trans hh0 (R.ofQ_le (invSucc_anti (by omega)))
  have hhB : R.Le (norm (ofR (-(D * R.ofQ (invSucc N)))) * R.ofQ (mq Bn)) (R.ofQ (invSucc 1)) :=
    R.le_trans (R.mul_le_mul_nonneg hh0 (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
  have hpN : ∀ i, i ≤ N + 1 → Q.Le (mq i * invSucc N) 1 := fun i hi => by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  -- the path
  have hp : ∀ i, i ≤ N + 1 → qgrD K T (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq i)) *
      ofR (-(D * R.ofQ (invSucc N)))) := fun i hi => by
    have eR : R.Eqv (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq i)) * ofR (-(D * R.ofQ (invSucc N))) : Cx).re
        (R.ofQ (mq 9 * invSucc 15) + -(R.ofQ (mq i * invSucc N) * D)) :=
      RE.eqv [D] (e1 := .add (.const (mq 9 * invSucc 15)) (.add (.mul (.const (mq i)) (.neg (.mul (.var 0)
        (.const (invSucc N))))) (.neg (.mul (.const 0) (.const 0)))))
        (e2 := .add (.const (mq 9 * invSucc 15)) (.neg (.mul (.const (mq i * invSucc N)) (.var 0)))) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize invSucc N = q; generalize mq i = m; qk_ring
    have eI : R.Eqv (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq i)) * ofR (-(D * R.ofQ (invSucc N))) : Cx).im
        w₀.im :=
      RE.eqv [w₀.im, D] (e1 := .add (.var 0) (.add (.mul (.const (mq i)) (.const 0)) (.mul (.const 0) (.neg (.mul (.var 1)
        (.const (invSucc N))))))) (e2 := .var 0) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize invSucc N = q; generalize mq i = m; qk_ring
    have ht0 : R.Le (R.ofQ 0) (R.ofQ (mq i * invSucc N) * D) :=
      R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) hD0
    have ht1 : R.Le (R.ofQ (mq i * invSucc N) * D) D :=
      R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (hpN i hi)) hD0) (R.le_of_eqv (RE.eqv [D]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))
    refine ⟨R.le_trans hw.1 (R.le_trans (R.le_of_eqv hre0) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg ht1))
      (R.le_of_eqv (R.eqv_symm eR)))), R.le_trans (R.le_of_eqv eR) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg ht0)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 9 * invSucc 15)) (.neg (.const 0)))
          (e2 := .const (mq 9 * invSucc 15)) fun v => by simp only [RE.ev]; decide))),
      R.le_trans (R.le_of_eqv (R.abs_respects eI)) hw.2.2⟩
  have hst : ∀ i, i < N + 1 → Eqv ((⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq i)) *
      ofR (-(D * R.ofQ (invSucc N)))) + ofR (-(D * R.ofQ (invSucc N))))
      (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq (i + 1))) * ofR (-(D * R.ofQ (invSucc N)))) := fun i _ => by
    have e : Eqv (ofR (R.ofQ (mq (i + 1)))) (ofR (R.ofQ (mq i)) + ofR (R.ofQ 1)) :=
      ⟨RE.eqv [] (e1 := .const (mq (i + 1))) (e2 := .add (.const (mq i)) (.const 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring,
       RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide⟩
    refine eqv_symm (eqv_trans (add_respects (eqv_refl _) (mul_respects e (eqv_refl _))) ?_)
    exact CE.eqv [⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩, ofR (R.ofQ (mq i)), ofR (-(D * R.ofQ (invSucc N)))]
      (e1 := .add (.var 0) (.mul (.add (.var 1) (.const 1)) (.var 2)))
      (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 2)) (fun v => by cering) (fun v => by cering)
  have hws : R.Le (norm (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ : Cx)) (R.ofQ (mq (T + 2))) := by
    show R.Le (R.abs (R.ofQ (mq 9 * invSucc 15)) + R.abs w₀.im) _
    refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (mq 9 * invSucc 15)) (mq 9 * invSucc 15)))
      hw.2.2) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 9 * invSucc 15)) (.const (mq T)))
        (e2 := .const (mq 9 * invSucc 15 + mq T)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le ?_))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega
  have e0 : Eqv (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq 0)) * ofR (-(D * R.ofQ (invSucc N))))
      (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ : Cx) :=
    ⟨RE.eqv [D] (e1 := .add (.const (mq 9 * invSucc 15)) (.add (.mul (.const (mq 0)) (.neg (.mul (.var 0)
        (.const (invSucc N))))) (.neg (.mul (.const 0) (.const 0))))) (e2 := .const (mq 9 * invSucc 15)) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize invSucc N = q; qk_ring,
     RE.eqv [w₀.im, D] (e1 := .add (.var 0) (.add (.mul (.const (mq 0)) (.const 0)) (.mul (.const 0) (.neg (.mul (.var 1)
        (.const (invSucc N))))))) (e2 := .var 0) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize invSucc N = q; qk_ring⟩
  have ha : R.Le (R.ofQ (invSucc (qgrC (T + 2)))) (norm (Xi (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ +
      ofR (R.ofQ (mq 0)) * ofR (-(D * R.ofQ (invSucc N)))))) :=
    R.le_of_le_of_eqv (qgr_xi_low (R.le_refl _) hws) (norm_respects (xiEnt.eF (eqv_symm e0)))
  have gr := gronwall (D := qgrD K T) (F := fun w _ => Xi w) (G := fun w _ => Xid w) (ω := xiEnt.ω (T + 2))
    (B := R.ofQ (mq Bn)) (Nm := N + 1) hDe hd (fun a b _ _ e => xiEnt.eF e) (R.ofQ_le (ofInt_nonneg Bn)) hB
    (fun i => ⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq i)) * ofR (-(D * R.ofQ (invSucc N)))) hp
    (ofR (-(D * R.ofQ (invSucc N)))) hst (2 * c0 + 1) hh hhB (R.ofQ_le (invSucc_nonneg _)) ha (N + 1) (Nat.le_refl _)
  have eN : Eqv (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq (N + 1))) * ofR (-(D * R.ofQ (invSucc N)))) w₀ := by
    refine ⟨R.eqv_trans ?_ (R.eqv_symm hre0), RE.eqv [w₀.im, D] (e1 := .add (.var 0) (.add (.mul (.const (mq (N + 1)))
        (.const 0)) (.mul (.const 0) (.neg (.mul (.var 1) (.const (invSucc N))))))) (e2 := .var 0) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize invSucc N = q; generalize mq (N + 1) = m
          qk_ring⟩
    exact RE.eqv [D] (e1 := .add (.const (mq 9 * invSucc 15)) (.add (.mul (.const (mq (N + 1))) (.neg (.mul (.var 0)
      (.const (invSucc N))))) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := .add (.const (mq 9 * invSucc 15)) (.neg (.var 0))) fun v => by simp only [RE.ev]; generalize v 0 = a; qk_ring
  have hX0 : R.Le (norm (Xi (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq (N + 1))) *
      ofR (-(D * R.ofQ (invSucc N)))))) (R.ofQ 0) :=
    R.le_of_eqv (R.eqv_trans (norm_respects (xiEnt.eF eN)) (norm_zero_eqv hz))
  have hm1 : R.Le (R.ofQ (mq (N + 1)) * norm (ofR (-(D * R.ofQ (invSucc N))))) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hh0) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega)))
  have hn0 := norm_nonneg (ofR (-(D * R.ofQ (invSucc N))))
  generalize norm (ofR (-(D * R.ofQ (invSucc N)))) = nh at gr hm1 hn0
  have hx : R.Le (R.ofQ 2 * (R.ofQ (mq (N + 1)) * (nh * R.ofQ (mq Bn)))) (R.ofQ (mq (2 * Bn))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [nh] (e1 := .mul (.const 2) (.mul (.const (mq (N + 1)))
      (.mul (.var 0) (.const (mq Bn))))) (e2 := .mul (.mul (.mul (.const (mq (N + 1))) (.var 0)) (.const (mq Bn))) (.const 2))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize mq (N + 1) = a; generalize mq Bn = b; unfold Q.Eqv
        simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring)) (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hm1 (R.ofQ_le (ofInt_nonneg _)))
          (R.ofQ_le (by decide))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const 1) (.const (mq Bn))) (.const 2))
            (e2 := .const (mq (2 * Bn))) fun v => by
              simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
                show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
                Int.natCast_mul]; push_cast; iring)))
  have L1 : R.Le (R.ofQ (invSucc c0)) (R.ofQ (invSucc (qgrC (T + 2))) *
      R.exp (-(R.ofQ 2 * (R.ofQ (mq (N + 1)) * (nh * R.ofQ (mq Bn)))))) := by
    rw [← hc0]
    exact R.le_trans (R.ofQ_le (wcm_le (Q.le_refl _) (Q.le_refl _))) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_trans (qgr_exp_low _) (R.exp_mono (R.neg_le_neg hx)))))
  have L2 : R.Le (R.ofQ (mq (N + 1)) * (nh * R.ofQ (invSucc (2 * c0 + 1)))) (R.ofQ (invSucc (2 * c0 + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [nh] (e1 := .mul (.const (mq (N + 1))) (.mul (.var 0)
      (.const (invSucc (2 * c0 + 1))))) (e2 := .mul (.mul (.const (mq (N + 1))) (.var 0)) (.const (invSucc (2 * c0 + 1))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize mq (N + 1) = a; generalize invSucc (2 * c0 + 1) = b; unfold Q.Eqv
        simp only [mul_num, mul_den]; push_cast; iring)) (R.le_trans (R.mul_le_mul_nonneg hm1 (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const 1) (.const (invSucc (2 * c0 + 1)))) (e2 := .const (invSucc (2 * c0 + 1))) fun v => by
            simp only [RE.ev]; qk_ring)))
  refine qgr_pos_false (c := 2 * c0 + 1) ?_ (R.le_trans (R.le_trans (R.add_le_add L1 (R.neg_le_neg L2)) gr) hX0)
  have e : R.Eqv (R.ofQ (invSucc c0)) (R.ofQ (invSucc (2 * c0 + 1)) + R.ofQ (invSucc (2 * c0 + 1))) :=
    R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (invSucc_double c0))) (RE.eqv [] (e1 := .const (invSucc (2 * c0 + 1) +
      invSucc (2 * c0 + 1))) (e2 := .add (.const (invSucc (2 * c0 + 1))) (.const (invSucc (2 * c0 + 1)))) fun v => by
        simp only [RE.ev]; exact Q.eqv_refl _)
  exact R.le_of_eqv (R.eqv_trans (RE.eqv [R.ofQ (invSucc (2 * c0 + 1))] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 0)) (.neg (.var 0))) fun v => by qrc) (R.add_respects (R.eqv_symm e) (R.eqv_refl _)))

/-! ## Zeros of `(s−1)ζ(s)` and of `ξ` (copied from `CxMonoConv`, which cannot be imported here) -/

theorem qgm_qC (C : Nat) : Q.Le (invSucc C * mq C) 1 := by
  unfold Q.Le invSucc mq ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

/-- `1 ≤ C·y` and `y ≥ 0` give `1/(C+1) ≤ y`. -/
theorem qgm_inv {y : R} {C : Nat} (hy0 : R.Le (R.ofQ 0) y) (h1 : R.Le (R.ofQ 1) (R.ofQ (mq C) * y)) :
    R.Le (R.ofQ (invSucc C)) y := by
  have h2 : R.Le (R.ofQ (invSucc C) * R.ofQ 1) (R.ofQ (invSucc C) * (R.ofQ (mq C) * y)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg C)) h1
  have h3 : R.Le (R.ofQ (invSucc C) * (R.ofQ (mq C) * y)) y :=
    R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .mul (.const (invSucc C)) (.mul (.const (mq C)) (.var 0)))
      (e2 := .mul (.const (invSucc C * mq C)) (.var 0)) fun v => by qr2))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (qgm_qC C)) hy0)
        (R.le_of_eqv (RE.eqv [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc C)) (e2 := .mul (.const (invSucc C)) (.const 1))
    fun v => by qr2)) (R.le_trans h2 h3)

theorem qgm_one_alg (A : Cx) : Eqv (ofR (R.ofQ 1)) ((ofR (R.ofQ 1) + A) + -A) :=
  ⟨RE.eqv [A.re] (e1 := .const 1) (e2 := .add (.add (.const 1) (.var 0)) (.neg (.var 0)))
      fun v => by simp only [RE.ev]; qeq,
   RE.eqv [A.im] (e1 := .const 0) (e2 := .add (.add (.const 0) (.var 0)) (.neg (.var 0)))
      fun v => by simp only [RE.ev]; qeq⟩

/-- **An exact zero of `(s−1)ζ(s)` is apart from `s = 1`**: `‖s − 1‖ ≥ 1/(etaB + 1)`. -/
theorem qgm_z1_apart {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (h0 : Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0))) :
    R.Le (R.ofQ (invSucc (etaB j S))) (norm (s + -ofR (R.ofQ 1))) := by
  have hZ : R.Eqv (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS)) (R.ofQ 0) := norm_zero_eqv h0
  have e1 : R.Eqv (R.ofQ 1) (norm (ofR (R.ofQ 1))) :=
    R.eqv_symm (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))
  have h1 : R.Le (R.ofQ 1) (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) +
      norm (-((s + -ofR (R.ofQ 1)) * eta j S s hs hS))) :=
    R.le_of_eqv_of_le e1 (R.le_trans (R.le_of_eqv (norm_respects (qgm_one_alg _))) (norm_add_le _ _))
  have e2 : R.Eqv (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) +
      norm (-((s + -ofR (R.ofQ 1)) * eta j S s hs hS))) (norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS)) :=
    R.eqv_trans (R.add_respects hZ (norm_neg _))
      (RE.eqv [norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
        fun v => by simp only [RE.ev]; qeq)
  have h2 : R.Le (R.ofQ 1) (norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS)) := R.le_trans h1 (R.le_of_eqv e2)
  have h3 : R.Le (norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS))
      (norm (s + -ofR (R.ofQ 1)) * R.ofQ (mq (etaB j S))) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) (eta_norm_le hs hS))
  have h4 : R.Le (R.ofQ 1) (R.ofQ (mq (etaB j S)) * norm (s + -ofR (R.ofQ 1))) :=
    R.le_trans h2 (R.le_trans h3 (R.le_of_eqv (R.mul_comm _ _)))
  exact qgm_inv (norm_nonneg _) h4

/-! ## The half point `w = s/2` -/

theorem qgm_re (s : Cx) : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
  RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr

/-- `s/2 + s/2 = s`. -/
theorem qgm_dbl (s : Cx) : Eqv (hf * s + hf * s) s :=
  ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (e2 := .var 0) fun v => by qrpr,
   RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
      (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))) (e2 := .var 1) fun v => by qrpr⟩

/-- `s/2 − 1/2 = (s − 1)/2`. -/
theorem qgm_sub (s : Cx) : Eqv (hf * s + -hf) (hf * (s + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.neg (.const (invSucc 1))))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const 1))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))) fun v => by qrpr,
   RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const 1))))) fun v => by qrpr⟩

/-- `Re s ≥ 1/2 + 1/(m+1)` gives `Re (s/2) ≥ 1/4 + 1/(2m+2)`. -/
theorem qgm_re_low {s : Cx} {m : Nat} (hre : R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re) :
    R.Le (R.ofQ (invSucc 3 + invSucc (2 * m + 1))) (hf * s).re := by
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc 1 + invSucc m)) (R.ofQ (invSucc 1) * s.re) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hre
  have e : R.Eqv (R.ofQ (invSucc 3 + invSucc (2 * m + 1))) (R.ofQ (invSucc 1) * R.ofQ (invSucc 1 + invSucc m)) :=
    RE.eqv [] (e1 := .const (invSucc 3 + invSucc (2 * m + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc 1 + invSucc m))) fun v => by simp only [RE.ev]; qeq
  exact R.le_of_eqv_of_le e (R.le_trans h1 (R.le_of_eqv (R.eqv_symm (qgm_re s))))

/-- `‖s − 1‖ ≥ 1/(P+1)` gives `‖s/2 − 1/2‖ ≥ 1/(2P+2)`. -/
theorem qgm_half_apart {s : Cx} {P : Nat} (hk : R.Le (R.ofQ (invSucc P)) (norm (s + -ofR (R.ofQ 1)))) :
    R.Le (R.ofQ (invSucc (2 * P + 1))) (norm (hf * s + -hf)) := by
  have e1 : R.Eqv (norm (hf * s + -hf)) (R.abs (R.ofQ (invSucc 1)) * norm (s + -ofR (R.ofQ 1))) :=
    R.eqv_trans (norm_respects (qgm_sub s)) (norm_ofR_mul _ _)
  have e2 : R.Eqv (R.abs (R.ofQ (invSucc 1))) (R.ofQ (invSucc 1)) :=
    R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc P)) (R.ofQ (invSucc 1) * norm (s + -ofR (R.ofQ 1))) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hk
  have e3 : R.Eqv (R.ofQ (invSucc (2 * P + 1))) (R.ofQ (invSucc 1) * R.ofQ (invSucc P)) :=
    RE.eqv [] (e1 := .const (invSucc (2 * P + 1))) (e2 := .mul (.const (invSucc 1)) (.const (invSucc P)))
      fun v => by simp only [RE.ev]; qeq
  have e4 : R.Eqv (R.ofQ (invSucc 1) * norm (s + -ofR (R.ofQ 1))) (norm (hf * s + -hf)) :=
    R.eqv_symm (R.eqv_trans e1 (R.mul_respects e2 (R.eqv_refl _)))
  exact R.le_of_eqv_of_le e3 (R.le_trans h1 (R.le_of_eqv e4))

/-! ## The link between the zeros of `(s−1)ζ(s)` and of `ξ` -/

/-- **A zero of `(s−1)ζ(s)` with `Re s ≥ 1/2` is a zero of `ξ` at `w = s/2`.** -/
theorem qgm_xi_zero {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hre : R.Le (R.ofQ (invSucc 1)) s.re) (h0 : Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0))) :
    Eqv (Xi (hf * s)) (ofR (R.ofQ 0)) := by
  have hq : R.Le (R.ofQ (invSucc 3)) (hf * s).re := by
    have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc 1)) (R.ofQ (invSucc 1) * s.re) :=
      R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hre
    have e : R.Eqv (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) * R.ofQ (invSucc 1)) :=
      RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .mul (.const (invSucc 1)) (.const (invSucc 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide
    exact R.le_of_eqv_of_le e (R.le_trans h1 (R.le_of_eqv (R.eqv_symm (qgm_re s))))
  have hw : R.Le (norm (hf * s)) (R.ofQ (mq S)) :=
    R.le_trans (norm_le_double (hf * s)) (R.le_trans (R.le_of_eqv (norm_respects (qgm_dbl s))) hS)
  have hkw : R.Le (R.ofQ (invSucc (2 * etaB j S + 1))) (norm (hf * s + -hf)) :=
    qgm_half_apart (qgm_z1_apart hs hS h0)
  have hfd : FD 3 S (2 * etaB j S + 1) (hf * s) := ⟨hq, hw, hkw⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨2 * etaB j S + 1, hc.2⟩
  have hX2 : Eqv (Xi (hf * s)) (((hf * s) * (exp (-((hf * s) * ofR R.lpi)) * Gam 3 S (hf * s) hq hw)) *
      zeta1 3 (S + S) (hf * s + hf * s) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact _) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hz : Eqv (zeta1 3 (S + S) (hf * s + hf * s) hc.1.1 hc.1.2) (ofR (R.ofQ 0)) :=
    eqv_trans (zeta1_resp hc.1.1 hc.1.2 hs hS (qgm_dbl s)) h0
  exact eqv_trans hX2 (eqv_trans (mul_respects (eqv_refl _) hz) (mul_zero_eqv _))


/-! ## No zero off the line, and RH -/

theorem qgr_alpha_le (m : Nat) : Q.Le (qgrα (2 * m + 3)) (invSucc 3 + invSucc (2 * m + 1)) := by
  have eE : qchE (2 * m + 3) = invSucc (2 * (32 * (2 * m + 3) + 31) + 1) := by
    unfold qchE; congr 1; omega
  have h1 : Q.Le (qchE (2 * m + 3) + qchE (2 * m + 3)) (invSucc (2 * (2 * m + 1) + 1)) := by
    rw [eE]; exact Q.le_trans (Q.le_of_eqv (invSucc_double _)) (invSucc_anti (by omega))
  have h2 : Q.Le (invSucc (2 * (2 * m + 3) + 1)) (invSucc (2 * (2 * m + 1) + 1)) := invSucc_anti (by omega)
  refine Q.le_trans (Q.le_of_eqv (Q.add_assoc _ _ _)) (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_le_add h2 h1)) ?_)
  exact Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (invSucc_double _))

/-- **Given `QsH`, no exact zero of `(s−1)ζ(s)` with `Re s ≥ 1/2 + 1/(m+1)`.** -/
theorem qgr_nozero (H : QsH) : ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False := by
  intro j S s hs hS m hre h0
  have hq : Q.Le (invSucc 1) (invSucc 1 + invSucc m) :=
    Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv (invSucc 1) (invSucc 1 + 0))) (Q.add_le_add (Q.le_refl _) (invSucc_nonneg m))
  have hz := qgm_xi_zero hs hS (R.le_trans (R.ofQ_le hq) hre) h0
  have hlow := qgm_re_low hre
  have hw : R.Le (norm (hf * s)) (R.ofQ (mq S)) :=
    R.le_trans (norm_le_double (hf * s)) (R.le_trans (R.le_of_eqv (norm_respects (qgm_dbl s))) hS)
  have h10 : R.Le (R.ofQ 1) (R.ofQ 0) := by
    refine R.le_cases ((hf * s).re + -R.ofQ (mq 9 * invSucc 15)) (fun hn => ?_) (fun hp => ?_)
    · exact False.elim (qgr_main H (fun _ hz => qy_low hz) (K := 2 * m + 3) (T := S) (by omega)
        ⟨R.le_trans (R.ofQ_le (qgr_alpha_le m)) hlow, qy_le_of_sub hn (Q.le_refl _),
          R.le_trans (Cx.abs_im_le _) hw⟩ hz)
    · have h916 : R.Le (R.ofQ (mq 9 * invSucc 15)) (hf * s).re :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 9 * invSucc 15)) (e2 := .add (.const 0)
          (.const (mq 9 * invSucc 15))) fun v => by simp only [RE.ev]; decide)) (R.le_trans (R.add_le_add hp (R.le_refl _))
          (R.le_of_eqv (RE.eqv [(hf * s).re] (e1 := .add (.add (.var 0) (.neg (.const (mq 9 * invSucc 15))))
            (.const (mq 9 * invSucc 15))) (e2 := .var 0) fun v => by simp only [RE.ev]; generalize v 0 = a; qk_ring)))
      exact False.elim (qgr_pos_false (qgr_xi_low h916 hw) (R.le_of_eqv (norm_zero_eqv hz)))
  exact absurd (R.ofQ_le_reflect h10) (by decide)

/-- **`QsH → RiemannHypothesis`.** (`QsH` assumes `qSh u ≤ C` for all `u ≥ 0`; RH is open.) -/
theorem qgr_rh (H : QsH) : RiemannHypothesis := rh_of_nozero (qgr_nozero H)

end Cx

end TDLean.Constructive
