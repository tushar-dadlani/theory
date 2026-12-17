/-
  TDLean.Constructive.CxZFHMuSides -- **W417: the sides of the Perron contour for `M`**.

  W401 with `Q + 1/(s−1)` replaced by `1/ζ`: under a bound `‖1/ζ‖ ≤ U` on the rectangle (`Cx.ZFC.UHyp`), the two
  horizontal sides are `≤ U·2x^c·2/(T+2)` each, the left side is `≤ (16K + 24)·U·2x^{σ₁}` (dyadic pieces), and
  **`Cx.ZFC.zfh_mu`**: `‖2πi M(N+1)‖` is at most the sides plus the Perron error `16(W+6)/(T+1)·x^c·(j_c+2)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHMu
import TDLean.Constructive.CxPerron1Mu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

namespace ZFC

variable (P : ZFC)

/-- **The bound hypothesis** `‖1/ζ‖ ≤ U` on the rectangle (supplied by `Cx.zeta_eps`). -/
abbrev UHyp (U : Nat) : Prop := ∀ s, P.rP.In s → R.Le (norm (P.ruT s)) (R.ofQ (mq U))

theorem fm_bd {N : Nat} {z : Cx} {A E k0 : R} (hq : R.Le (norm (P.ruT z)) A)
    (hE : R.Le (norm (ePow (xlog N) z)) E) (h0 : R.Le (norm (kern 0 0 (1 + 1) z)) k0) (hE0 : R.Le (R.ofQ 0) E) :
    R.Le (norm (P.Fm N z)) (A * (E * k0)) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 hq (R.le_trans (norm_mul_le _ _) (rmul_le2 hE h0 hE0 (norm_nonneg _)))
    (R.le_trans (norm_nonneg _) hq) (norm_nonneg _))

/-- The horizontal-side bound `U · 2x^c · 2/(T+2)`. -/
abbrev eHm (N U : Nat) : R :=
  R.ofQ (mq U) * (R.ofQ (mq 2) * R.exp (R.ofQ (cj P.jc) * xlog N) *
    R.ofQ (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega))))

theorem eHm_nonneg (N U : Nat) : R.Le (R.ofQ 0) (P.eHm N U) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
    (R.ofQ_le (k2T_nonneg _)))

/-- **The top side.** -/
theorem top_bdM {N U : Nat} (hU : P.UHyp U) (t : R) :
    R.Le (norm (P.Fm N (hp P.rP.y2 P.rP.x1 P.rP.x2 t))) (P.eHm N U) := by
  have hz : P.rP.In (hp P.rP.y2 P.rP.x1 P.rP.x2 t) := hp_in _ (Q.le_of_lt P.rP.hy) (Q.le_refl _) t
  have him : R.Le (R.ofQ (mq (P.T + 2))) (R.abs ((hp P.rP.y2 P.rP.x1 P.rP.x2 t).im + -R.ofQ 0)) :=
    farLo (q_far2 P.T) (x := (hp P.rP.y2 P.rP.x1 P.rP.x2 t).im) (R.le_refl _)
  exact P.fm_bd (hU _ hz) (ePow_bd (reℓ_le_pos (xlog_nonneg N) hz.1.2)) (kern_far_gen 1 (by omega) (Or.inr him))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))

/-- **The bottom side.** -/
theorem bot_bdM {N U : Nat} (hU : P.UHyp U) (t : R) :
    R.Le (norm (P.Fm N (hp P.rP.y1 P.rP.x1 P.rP.x2 t))) (P.eHm N U) := by
  have hz : P.rP.In (hp P.rP.y1 P.rP.x1 P.rP.x2 t) := hp_in _ (Q.le_refl _) (Q.le_of_lt P.rP.hy) t
  have him : R.Le (R.ofQ (mq (P.T + 2))) (R.abs ((hp P.rP.y1 P.rP.x1 P.rP.x2 t).im + -R.ofQ 0)) :=
    farHi (q_far1 P.T) (x := (hp P.rP.y1 P.rP.x1 P.rP.x2 t).im) (R.le_refl _)
  exact P.fm_bd (hU _ hz) (ePow_bd (reℓ_le_pos (xlog_nonneg N) hz.1.2)) (kern_far_gen 1 (by omega) (Or.inr him))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))

/-- The left-side factor `U · 2x^{σ₁}`. -/
abbrev aLM (N U : Nat) : R := R.ofQ (mq U) * (R.ofQ (mq 2) * R.exp (R.ofQ (σ1 P.σR P.mP) * xlog N))

theorem aLM_nonneg (N U : Nat) : R.Le (R.ofQ 0) (P.aLM N U) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))

/-- **The left side, pointwise**: `‖F(σ₁ + it)‖ ≤ aLM · k` for any bound `k` of `‖1/s‖`. -/
theorem left_ptM {N U : Nat} (hU : P.UHyp U) (t : R) {k0 : R}
    (hk0 : R.Le (norm (kern 0 0 (1 + 1) (vp P.rP.x1 P.rP.y1 P.rP.y2 t))) k0) :
    R.Le (norm (P.Fm N (vp P.rP.x1 P.rP.y1 P.rP.y2 t))) (P.aLM N U * k0) := by
  have hz : P.rP.In (vp P.rP.x1 P.rP.y1 P.rP.y2 t) := vp_in _ (Q.le_refl _) (Q.le_of_lt P.rP.hx) t
  have hE : R.Le (norm (ePow (xlog N) (vp P.rP.x1 P.rP.y1 P.rP.y2 t)))
      (R.ofQ (mq 2) * R.exp (R.ofQ (σ1 P.σR P.mP) * xlog N)) :=
    ePow_bd (z := vp P.rP.x1 P.rP.y1 P.rP.y2 t) (c := σ1 P.σR P.mP) (R.le_refl _)
  refine R.le_trans (P.fm_bd (hU _ hz) hE hk0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (mq U), R.ofQ (mq 2) * R.exp (R.ofQ (σ1 P.σR P.mP) * xlog N), k0]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qr2

/-! ### The left side, integrated -/

/-- The left-side integrand. -/
abbrev hLM (N : Nat) (t : R) : Cx := P.Fm N (vp P.rP.x1 P.rP.y1 P.rP.y2 t) * cI

theorem hLM_respects (N : Nat) (x y : R) (h : R.Eqv x y) : Eqv (P.hLM N x) (P.hLM N y) :=
  mul_respects (P.Fm_respects N (vp_respects_t _ _ _ h)) (eqv_refl _)

/-- **The left side**: `‖∫ F(σ₁ + it) i dt‖ ≤ (16K + 24)·aLM` for `T + 2 ≤ 2^K`. -/
theorem left_intM {N U : Nat} (hU : P.UHyp U) {ω : Nat → Nat} (hF : UCS P.rP.In (P.Fm N) ω) (K : Nat)
    (hK : P.T + 2 ≤ 2 ^ K) :
    R.Le (norm (intI (fun t => P.Fm N (vp P.rP.x1 P.rP.y1 P.rP.y2 t) * cI)
        (vp_uci hF (Q.le_refl _) (Q.le_of_lt P.rP.hx) (P.T + 4)) P.rP_bd.y1 P.rP_bd.y2))
      (R.ofQ (mq (16 * K + 24)) * P.aLM N U) := by
  have hh := vp_uci hF (Q.le_refl _) (Q.le_of_lt P.rP.hx) (P.T + 4)
  have hhe := P.hLM_respects N
  have aL0 := P.aLM_nonneg N U
  have hB0 : R.Le (R.ofQ 0) (P.aLM N U * R.ofQ (mq 2)) := R.mul_nonneg aL0 (R.ofQ_le (ofInt_nonneg _))
  have hm1 : Q.Le (Q.abs (-1)) (mq (P.T + 4)) := Q.le_trans (by unfold Q.Le Q.abs; decide) (q_1y (P.T + 2))
  have h1 : Q.Le (Q.abs 1) (mq (P.T + 4)) := Q.le_trans (by unfold Q.Le Q.abs; decide) (q_1y (P.T + 2))
  have hKq : Q.Le (mq (P.T + 2)) (mq (2 ^ K)) := ofInt_le (Int.ofNat_le.mpr hK)
  have hpos : ∀ (k : Nat) (t : R), R.Le (R.ofQ (mq (2 ^ k))) t → R.Le t (R.ofQ (mq (P.T + 2))) →
      R.Le (norm (P.hLM N t)) ((P.aLM N U * R.ofQ (mq 2)) * R.ofQ (invSucc (2 ^ k - 1))) := fun k t ht htU => by
    have hlo : R.Le (R.ofQ (-mq (P.T + 2))) t := R.le_trans (R.ofQ_le (Q.le_trans (q_ym1 P.T)
      (Q.le_trans (by decide) (q_one_le_p2 k)))) ht
    have hc := clamp_mid hlo htU
    have him : R.Le (R.ofQ (mq (2 ^ k))) (R.abs ((vp P.rP.x1 P.rP.y1 P.rP.y2 t).im + -R.ofQ 0)) :=
      R.le_trans (R.le_trans ht (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects hc (R.eqv_refl _))
        (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)))))
        (R.le_abs_self' _)
    exact R.le_trans (norm_mul_cI _) (R.le_trans (P.left_ptM hU t (k0_dy k him)) (R.le_of_eqv (dy_eq _ k)))
  have hneg : ∀ (k : Nat) (t : R), R.Le t (-R.ofQ (mq (2 ^ k))) → R.Le (-R.ofQ (mq (P.T + 2))) t →
      R.Le (norm (P.hLM N t)) ((P.aLM N U * R.ofQ (mq 2)) * R.ofQ (invSucc (2 ^ k - 1))) := fun k t ht htU => by
    have hlo : R.Le (R.ofQ (-mq (P.T + 2))) t := R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (-mq (P.T + 2))) (e2 := .neg (.const (mq (P.T + 2)))) fun _ => Q.eqv_refl _)) htU
    have hhi : R.Le t (R.ofQ (mq (P.T + 2))) := R.le_trans ht (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (mq (2 ^ k)))) (e2 := .const (-mq (2 ^ k))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (Q.le_trans (Q.le_trans (Q.neg_le_neg' (q_one_le_p2 k)) (by decide)) (q_1y P.T))))
    have hc := clamp_mid hlo hhi
    have him : R.Le (R.ofQ (mq (2 ^ k))) (R.abs ((vp P.rP.x1 P.rP.y1 P.rP.y2 t).im + -R.ofQ 0)) := by
      refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (2 ^ k)))
        (e2 := .neg (.neg (.const (mq (2 ^ k))))) fun v => by qr2)) (R.neg_le_neg ht)) ?_
      refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.neg_respects (R.add_respects hc (R.eqv_refl _)))
        (RE.eqv [t] (e1 := .neg (.add (.var 0) (.neg (.const 0)))) (e2 := .neg (.var 0)) fun v => by qr2))))
        (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
    exact R.le_trans (norm_mul_cI _) (R.le_trans (P.left_ptM hU t (k0_dy k him)) (R.le_of_eqv (dy_eq _ k)))
  have dP := dyad_pos hh hhe hB0 hpos h1 K (q_1y P.T) hKq (Q.le_refl _) P.rP_bd.y2
  have dN := dyad_neg hh hhe hB0 hneg h1 K (q_1y P.T) hKq (Q.le_refl _) P.rP_bd.y2 P.rP_bd.y1 hm1
  have hmid : ∀ t, R.Le (R.ofQ (-1)) t → R.Le t (R.ofQ 1) → R.Le (norm (P.hLM N t)) (P.aLM N U * R.ofQ (mq 4)) :=
    fun t _ _ => by
      have hre : R.Le (R.ofQ (invSucc 1)) (R.abs ((vp P.rP.x1 P.rP.y1 P.rP.y2 t).re + -R.ofQ 0)) :=
        farLo (Q.le_trans (Q.le_of_eqv (Q.zero_add_eqv _)) P.σ1_ge_half)
          (x := (vp P.rP.x1 P.rP.y1 P.rP.y2 t).re) (R.le_refl _)
      have k0 := kern_far_q (px := 0) (py := 0) (E := 1) (δ := invSucc 1) (invSucc_num_pos 1) (Or.inl hre)
        (R.le_trans hre (nrm_ge_re _ (0, 0)))
      exact R.le_trans (norm_mul_cI _) (R.le_trans (P.left_ptM hU t k0)
        (R.mul_le_mul_left' aL0 (R.ofQ_le (Q.le_of_eqv (by
          unfold Q.Eqv Q.inv invSucc mq ofInt; simp only [mul_num, mul_den]; decide)))))
  have dM := intI_piece hh hhe (show Q.Le (-1) 1 by decide) hm1 h1
    (R.mul_nonneg aL0 (R.ofQ_le (ofInt_nonneg _))) hmid
  have e1 := intI_split hh hhe P.rP_bd.y1 hm1 P.rP_bd.y2
    (show Q.Lt (-mq (P.T + 2)) (-1) by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
    (show Q.Lt (-1) (mq (P.T + 2)) by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
  have e2 := intI_split hh hhe hm1 h1 P.rP_bd.y2 (show Q.Lt (-1) 1 by decide)
    (show Q.Lt 1 (mq (P.T + 2)) by unfold Q.Lt mq ofInt; simp only [show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 (add_respects (eqv_refl _) e2)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add dN (R.le_trans (norm_add_le _ _)
      (R.add_le_add dM dP))) (R.le_of_eqv ?_)))
  exact RE.eqv [P.aLM N U] (e1 := .add (.mul (.mul (.var 0) (.const (mq 2))) (.const (mq (4 * K + 2))))
      (.add (.add (.mul (.mul (.var 0) (.const (mq 4))) (.const (Q.abs (1 - -1))))
        (.mul (.mul (.var 0) (.const (mq 4))) (.const (Q.abs (1 - -1)))))
        (.mul (.mul (.var 0) (.const (mq 2))) (.const (mq (4 * K + 2))))))
    (e2 := .mul (.const (mq (16 * K + 24))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a
      have e : Q.abs (1 - -1) = mq 2 := rfl
      rw [e]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]
      push_cast; iring

/-! ### The right side is the Perron integral -/

theorem fm_gfac (N : Nat) (t : R) :
    Eqv (P.Fm N (vp P.rP.x2 P.rP.y1 P.rP.y2 t) * cI) (P.ruT (pz (cj P.jc) P.T t) * gfac1 N (cj P.jc) P.T t) := by
  have h0 : Far 0 0 0 (pz (cj P.jc) P.T t) :=
    Or.inl (farLo (show Q.Le (0 + invSucc 0) (cj P.jc) from Q.le_trans (by unfold Q.Le invSucc; decide)
      (Q.le_of_lt (cj_gt P.jc))) (x := (pz (cj P.jc) P.T t).re) (R.le_refl _))
  have h1 : Far 0 0 1 (pz (cj P.jc) P.T t) :=
    Or.inl (farLo (show Q.Le (0 + invSucc 1) (cj P.jc) from Q.le_trans (by unfold Q.Le invSucc; decide)
      (Q.le_of_lt (cj_gt P.jc))) (x := (pz (cj P.jc) P.T t).re) (R.le_refl _))
  exact fx_g_alg _ _ _ _ _ (k12_eqv h0 h1)

/-- **`M` in a zero-free half-plane, before the numbers**: `‖2πi M(N+1)‖` is at most the two horizontal sides,
the left side `(16K+24)·aLM` and the Perron error `16(W+6)/(T+1)·x^c·(j_c+2)`. -/
theorem zfh_mu (N U W t K : Nat) (hU : P.UHyp U) (hW : t * (2 * N + 4) ≤ W + 1)
    (ht : (P.T + 1) * (P.T + 1) ≤ 2 ^ t) (hK : P.T + 2 ≤ 2 ^ K) {ω : Nat → Nat} (hF : UCS P.rP.In (P.Fm N) ω) :
    R.Le (norm (ofR (R.ofQ 0) + -(c2pi * ofR (mertN N))))
      (((P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
        (P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHm N U * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
          R.ofQ (mq (16 * K + 24)) * P.aLM N U) + pB1 N (cj P.jc) P.T W * R.ofQ (SBM P.jc)) := by
  have cv := P.contour_valM N hF
  have sb := rint_sub_right3 hF P.rP_bd (P.eHm_nonneg N U) (fun t => ⟨P.bot_bdM hU t, P.top_bdM hU t⟩)
    (P.left_intM hU hF K hK)
  have hR := vp_uci hF (Q.le_of_lt P.rP.hx) (Q.le_refl _) (pM P.T P.T)
  have hI : UCI (fun t => P.ruT (pz (cj P.jc) P.T t) * gfac1 N (cj P.jc) P.T t) (pM P.T P.T) ω :=
    uci_congr hR (P.fm_gfac N)
  have eV := intI_congr (vp_uci hF (Q.le_of_lt P.rP.hx) (Q.le_refl _) (P.T + 4)) hI P.rP_bd.y1 P.rP_bd.y2
    (pI_ha P.T) (pI_hb P.T) (P.fm_gfac N)
  have pp := mu_perron1 N P.jc P.T W t hW ht (fun t => P.ruT (pz (cj P.jc) P.T t)) (fun t => P.edge_mu t) hI
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (add_respects (add_respects cv
    (neg_respects eV)) (eqv_refl _)) (pchain_alg _ _ _)))) (R.le_trans (norm_add_le _ _) (R.add_le_add sb pp))

end ZFC

end Cx

end TDLean.Constructive
