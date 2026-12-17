/-
  TDLean.Constructive.CxWinThetaV -- **W1169: no zero of `ξ` with `Re w ≥ 1/4 + δ/2 + margin` under
  `qSh u ≤ C·e^{δu}`** (move 18 / Θ link, step 7; exponent-shifted CxQShiftV).

  * **`Cx.twgr_dbd`**: `|ξ′(w)| ≤ B·|ξ(w)|` where `𝒢_δ(w) = 0` (the bracket of `𝒢_δ` gains `|C|·‖1/(s−δ)‖`);
  * `Cx.twgrα δ K = 1/4 + δ/2 + 1/(2K+2) + 2/(64K+64)`, `Cx.twgrD`;
  * **`Cx.twgr_main`**: a zero `w₀` of `ξ` with `twgrα δ K ≤ Re w₀ ≤ 9/16` contradicts Grönwall along the horizontal
    segment from `9/16 + i·Im w₀` (where `|ξ|` is bounded below by `Cx.qgr_xi_low`).

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaQ
import TDLean.Constructive.CxQShiftV
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem twgr_q0 {δ : Q} (hδ0 : Q.Le 0 δ) (K : Nat) : Q.Le (invSucc K) (δ + invSucc K) :=
  Q.le_trans (Q.le_of_eqv (by generalize invSucc K = x; unfold Q.Eqv; simp only [add_num, add_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) (Q.add_le_add hδ0 (Q.le_refl _))

/-- The bound of the bracket of `𝒢_δ`. -/
abbrev twgrY (H : QsHd) (K S BΦ : Nat) : Nat :=
  qgrSz S * (tweK H K * (0 + 2) + 2) + (-1 : Q).num.natAbs * (cxM (ofR H.C) * (qgrSz S * (2 * (K + 1)))) + qgrSz S * BΦ

abbrev twgrB (H : QsHd) (K S BΦ : Nat) : Nat :=
  2 * (qlbK K (qgrSz S) + 1) * (qgrSz S * qgrSz S * qgrSz S * twgrY H K S BΦ)

/-- **`|ξ′(w)| ≤ B·|ξ(w)|` where `𝒢(w) = 0`.** -/
theorem twgr_dbd (H : QsHd) {K S : Nat} {w : Cx} (hw : twnD H.δ K S w) (hG0 : Eqv (twnG H K S w hw) (ofR (R.ofQ 0))) {BΦ : Nat}
    (hBΦ : ∀ s hs, R.Le (norm (qΦ H.hG s hs)) (R.ofQ (mq BΦ))) :
    R.Le (norm (Xid w)) (R.ofQ (mq (twgrB H K S BΦ)) * norm (Xi w)) := by
  have hs : R.Le (norm (qns w)) (R.ofQ (mq (qgrSz S))) := bd_add (bd_mul (qy_nq _) hw.2.2) (qy_nq _)
  have hu := qlb_u4 (R.le_trans (R.ofQ_le (twgr_q0 H.hδ0 K)) (twn_dom1 hw)) hs
  have e1 := qgr_alg (qns w) (Xi w) (qns w * twE H K (qns w) (twn_dom1 hw) + ofR (R.ofQ (-1)) * (ofR H.C * (qns w * inv (twsd H.δ (qns w)) (twsdA hw))) +
    qns w * qΦ H.hG (qns w) (twn_dom2 H.hδ0 hw)) qnκ (adW S0.adm w) (Xid w)
  have h0 := eqv_trans (eqv_symm e1) (eqv_trans (mul_respects (eqv_refl _) hG0) (fc6 _))
  have e2 := qgr_solve h0 ⟨_, hu⟩
  have hY : R.Le (norm (qns w * twE H K (qns w) (twn_dom1 hw) + ofR (R.ofQ (-1)) * (ofR H.C * (qns w * inv (twsd H.δ (qns w)) (twsdA hw))) +
      qns w * qΦ H.hG (qns w) (twn_dom2 H.hδ0 hw)))
      (R.ofQ (mq (twgrY H K S BΦ))) :=
    bd_add (bd_add (bd_mul hs (dLim_bd _)) (bd_mul (qy_nq _) (bd_mul (norm_le_cxM _) (bd_mul hs (inv_bdK (twsdA hw) rfl)))))
      (bd_mul hs (hBΦ _ _))
  have hs3 := bd_mul (bd_mul hs hs) hs
  have t : R.Le (norm (qns w * qns w * qns w * (Xi w * (qns w * twE H K (qns w) (twn_dom1 hw) + ofR (R.ofQ (-1)) * (ofR H.C * (qns w * inv (twsd H.δ (qns w)) (twsdA hw))) +
      qns w * qΦ H.hG (qns w) (twn_dom2 H.hδ0 hw)))))
      (R.ofQ (mq (qgrSz S * qgrSz S * qgrSz S)) * (norm (Xi w) *
        R.ofQ (mq (twgrY H K S BΦ)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hs3 (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hY))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hinv : R.Le (norm (inv (qns w * qns w * qns w * qns w * (qnκ * adW S0.adm w)) ⟨_, hu⟩))
      (R.ofQ (mq (2 * (qlbK K (qgrSz S) + 1)))) := norm_inv_le _ _
  refine R.le_trans (R.le_of_eqv (norm_respects e2)) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2
    hinv (R.le_of_eqv_of_le (norm_neg _) t) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact qgr_c _ _ _ _

/-- `α = 1/4 + δ/2 + 1/(2K+2) + 2/(64K+64)`. -/
abbrev twgrα (δ : Q) (K : Nat) : Q := twnL δ K + (qchE K + qchE K)

/-- The Grönwall domain. -/
abbrev twgrD (δ : Q) (K T : Nat) (w : Cx) : Prop :=
  R.Le (R.ofQ (twgrα δ K)) w.re ∧ R.Le w.re (R.ofQ (mq 9 * invSucc 15)) ∧ R.Le (R.abs w.im) (R.ofQ (mq T))

theorem twgrD_nD {δ : Q} (hδ0 : Q.Le 0 δ) {K T : Nat} {w : Cx} (hw : twgrD δ K T w) : twnD δ K (T + 2) w := by
  have hα0 : Q.Le (twnL δ K) (twgrα δ K) :=
    Q.le_trans (Q.le_of_eqv (by generalize twnL δ K = x; unfold Q.Eqv; simp only [add_num, add_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))
      (Q.add_le_add (Q.le_refl _) (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hre0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.le_trans (twch_lo0 hδ0 K) hα0)) hw.1
  refine ⟨R.le_trans (R.ofQ_le hα0) hw.1, R.le_trans hw.2.1 (R.ofQ_le (by decide)), ?_⟩
  show R.Le (R.abs w.re + R.abs w.im) _
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg hre0)) hw.2.1) hw.2.2)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 9 * invSucc 15)) (.const (mq T)))
      (e2 := .const (mq 9 * invSucc 15 + mq T)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le ?_))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

/-- **A zero `w₀` in the Grönwall domain is impossible.** -/
theorem twgr_main (H : QsHd) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {K jd T : Nat}
    (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) (hK : 7 ≤ K) {w₀ : Cx} (hw : twgrD H.δ K T w₀) (hz : Eqv (Xi w₀) (ofR (R.ofQ 0))) : False := by
  have hd0 := xiEnt.der (T + 2)
  have hd : HasDerivOnD (twgrD H.δ K T) (fun w _ => Xi w) (fun w _ => Xid w) (xiEnt.ω (T + 2)) :=
    hasDerivOnD_mono (D := Ball (T + 2)) (D' := twgrD H.δ K T) (F := fun w _ => Xi w) (F' := fun w _ => Xid w)
      (fun w hw => (twgrD_nD H.hδ0 hw).2.2) hd0
  have hDe : ∀ {a b : Cx}, Eqv a b → twgrD H.δ K T a → twgrD H.δ K T b := fun e h =>
    ⟨R.le_trans h.1 (R.le_of_eqv e.1), R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) h.2.1,
      R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm e.2))) h.2.2⟩
  obtain ⟨_, _, BΦ, _, _, hbΦ, _⟩ := qΦ_holo H.hG
  have hB : ∀ z (hz : twgrD H.δ K T z), R.Le (norm (Xid z)) (R.ofQ (mq (twgrB H K (T + 2) BΦ)) * norm (Xi z)) := fun z hzD =>
    twgr_dbd H (twgrD_nD H.hδ0 hzD) (twch_zero H hl hq hK (Nat.le_refl _) hzD.1 hzD.2.1 hzD.2.2 (twgrD_nD H.hδ0 hzD)) (fun s hs => hbΦ s hs)
  generalize twgrB H K (T + 2) BΦ = Bn at hB
  generalize hc0 : cmW (qgrC (T + 2)) (eB (2 * Bn)) = c0
  generalize hN : xiEnt.ω (T + 2) (2 * c0 + 1) + 2 * Bn = N
  have hD0 : R.Le (R.ofQ 0) (R.ofQ (mq 9 * invSucc 15) + -w₀.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq 9 * invSucc 15))
      (.neg (.const (mq 9 * invSucc 15)))) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg hw.2.1))
  have hα0 : R.Le (R.ofQ 0) w₀.re := R.le_trans (R.ofQ_le (Q.add_nonneg (twch_lo0 H.hδ0 K)
    (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) hw.1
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
  have hp : ∀ i, i ≤ N + 1 → twgrD H.δ K T (⟨R.ofQ (mq 9 * invSucc 15), w₀.im⟩ + ofR (R.ofQ (mq i)) *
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
  have gr := gronwall (D := twgrD H.δ K T) (F := fun w _ => Xi w) (G := fun w _ => Xid w) (ω := xiEnt.ω (T + 2))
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

end Cx

end TDLean.Constructive
