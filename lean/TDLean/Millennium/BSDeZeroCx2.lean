/-
  TDLean.Millennium.BSDeZeroCx2 -- **`I(1)` at a general scale as the real-axis Eichler value `P(0)`, and the
  decay of `P` at `+∞`** (`BSDpZeroCx2` with the scale `log p` replaced by a `ScaleE` `ℓ`), choice-free.

  With `P(u) = Σ_m c(m+1) e^{−λₘeᵘ}/λₘ` (`PZ41 c hc ℓ`, `λₘ = β(m+1)e^{−ℓ}`):
  * **`IvCP_one_PZE`**: `I(1) = ∫_0^∞ eᵘ Ψ(u) du = P(0)`, termwise, given a lower bound `1/(K'+1) ≤ e^{−ℓ}`;
  * **`PZ_smallPE`**: `P(u) → 0` as `u → ∞`, with an explicit rate.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpZeroCx2
import TDLean.Millennium.BSDeMellin3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `I(v)` termwise on the whole half-line -/

/-- `c(m+1) e^{v|u| − λₘ e^{|u|}}`, `λₘ = e^{LbPE m}`. -/
abbrev gAbPE (sc : ScaleE) (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBcPE sc c v m (R.abs u)

theorem gAbP_tpbE (sc : ScaleE) {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : TPB (gAbPE sc c v) (2 * B * KPE sc S) 0 := fun m _ u hu =>
  R.le_trans (thBcP_normE sc hc v m (R.abs u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBP_rightE sc (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem gAbP_locucE (sc : ScaleE) (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (gAbPE sc c v m) (thBcωPE sc c v m) :=
  locuc_absB (thBcP_locucE sc c v m)

theorem HvP_tsumAE (sc : ScaleE) {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (HvPE sc c hc v hS u) (tsumF (gAbPE sc c v) (gAbP_tpbE sc hc hS) u) := by
  unfold HvPE tsumR tsumF
  exact dLim_congr _ _ fun m => locuc_respects (thBcP_locucE sc c v m)
    (R.eqv_trans (R.rpos_of_nonneg hu) (R.eqv_symm (R.abs_of_nonneg hu)))

/-- `I(v) = Σₘ ∫_0^∞ c(m+1) e^{vu − λₘeᵘ} du`. -/
theorem IvCP_tsumAE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) :
    Eqv (IvCPE sc c hc v) (dLim (fun m => HInt (gAbPE sc c v m) (gAbP_locucE sc c v m)
      (rdecay_m (gAbP_tpbE sc hc (norm_le_cxM v)) m))
      (hint_dbound (gAbP_locucE sc c v) (gAbP_tpbE sc hc (norm_le_cxM v)))) := by
  unfold IvCPE IvPE
  exact eqv_trans (HInt_congr_nonneg _ _ (locuc_tsum (gAbP_locucE sc c v) (gAbP_tpbE sc hc (norm_le_cxM v)))
    (rdecay_of (tdecay_tsum (gAbP_tpbE sc hc (norm_le_cxM v)))) fun u hu => HvP_tsumAE sc hc v _ hu)
    (HInt_tsum _ _)

/-! ## One term at `v = 1` -/

/-- `λₘ = e^{LbPE m}` as a complex number. -/
abbrev lamPcE (sc : ScaleE) (m : Nat) : Cx := ofR (R.exp (LbPE sc m))

theorem lamPc_reE (sc : ScaleE) {Ki : Nat} (hinv : R.Le (R.ofQ (invSucc Ki)) (R.exp (-sc.ℓ))) (m : Nat) :
    R.Le (R.ofQ (invSucc Ki)) (lamPcE sc m).re := by
  refine R.le_trans hinv (R.exp_mono ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [sc.ℓ] (e1 := .neg (.var 0))
    (e2 := .add (.add (.const 0) (.neg (.var 0))) (.const 0)) fun v => by qrc)) ?_
  exact R.add_le_add (R.add_le_add lB_nonneg (R.le_refl _)) (R.lnat_nonneg m)

theorem thBP_eEE (sc : ScaleE) (m : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (thBPE sc oneB m (R.abs u)) (eE oneB (-lamPcE sc m) u) := by
  refine exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' (R.abs_of_nonneg hu))) ?_)
  refine eqv_trans (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _)
    (R.exp_respects (R.abs_of_nonneg hu))))) (eqv_trans (negofR_B _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm (exp_ofR u))

theorem gAbP_HIntE (sc : ScaleE) {Ki : Nat} (hinv : R.Le (R.ofQ (invSucc Ki)) (R.exp (-sc.ℓ))) (c : Nat → Int) (m : Nat) {K : Nat} (hD : RDecay (gAbPE sc c oneB m) K) :
    Eqv (HInt (gAbPE sc c oneB m) (gAbP_locucE sc c oneB m) hD)
      (ofZ (c (m + 1)) * Tint oneB (lamPcE sc m) (norm_ofQ_le 1) (lamPc_reE sc hinv m)) := by
  have hU := locuc_cmul (ofZ (c (m + 1))) (eE_locuc oneB (lamPcE sc m))
  have hD' := rdecay_cmul' (ofZ (c (m + 1))) (eE_rdecay (norm_ofQ_le 1) (lamPc_reE sc hinv m))
  refine eqv_trans (HInt_congr_nonneg _ _ hU hD' fun u hu => mul_respects (eqv_refl _) (thBP_eEE sc m hu)) ?_
  exact HInt_cmul _ (eE_locuc oneB (lamPcE sc m)) (eE_rdecay (norm_ofQ_le 1) (lamPc_reE sc hinv m)) hU hD'

/-- `e^{−λₘ}/λₘ`. -/
abbrev rhoPcE (sc : ScaleE) (m : Nat) : R := R.exp (-R.exp (LbPE sc m)) * R.exp (-LbPE sc m)

theorem Tint_onePE (sc : ScaleE) {Ki : Nat} (hinv : R.Le (R.ofQ (invSucc Ki)) (R.exp (-sc.ℓ))) (m : Nat) {S1 : Nat} (hS1 : R.Le (norm (oneB + -ofR (R.ofQ 1))) (R.ofQ (mq S1))) :
    Eqv (Tint oneB (lamPcE sc m) (norm_ofQ_le 1) (lamPc_reE sc hinv m)) (ofR (rhoPcE sc m)) := by
  have hr := Tint_rec (norm_ofQ_le 1) hS1 (lamPc_reE sc hinv m)
  generalize Tint oneB (lamPcE sc m) (norm_ofQ_le 1) (lamPc_reE sc hinv m) = T at hr ⊢
  have h1 : Eqv (lamPcE sc m * T) (ofR (R.exp (-R.exp (LbPE sc m)))) :=
    eqv_trans hr (eqv_trans (add_respects (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
      (zero_mulB _)) (eqv_symm (cz_eqv _)))
  have h2 : Eqv T (ofR (R.exp (-LbPE sc m)) * (lamPcE sc m * T)) := by
    refine eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (ofR_mulB _ _) (ofR_respects' (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)))) (eqv_refl T)) ?_))
    exact one_mul_eqv' T
  refine eqv_trans h2 (eqv_trans (mul_respects (eqv_refl _) h1) (eqv_trans (ofR_mulB _ _)
    (ofR_respects' (R.mul_comm _ _))))

/-- The `m`-th term of `P(0)` is `c(m+1) e^{−λₘ}/λₘ`. -/
theorem PZ_termPE (sc : ScaleE) (c : Nat → Int) (m : Nat) :
    Eqv (ofZ (c (m + 1)) * ofR (rhoPcE sc m))
      (wPZ41 (sc.ℓ) m * qB c (R.ofQ 0 + -sc.ℓ) m) := by
  have eX : R.Eqv (R.exp (Lb m) * R.exp (R.ofQ 0 + -sc.ℓ)) (R.exp (LbPE sc m)) :=
    R.eqv_trans (R.eqv_symm (eP_eqvE sc m (R.ofQ 0))) (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.exp_zero)
      (RE.eqv [R.exp (LbPE sc m)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc))
  have eE1 : Eqv (exp (-ofR (R.exp (Lb m) * R.exp (R.ofQ 0 + -sc.ℓ)))) (ofR (R.exp (-R.exp (LbPE sc m)))) :=
    eqv_trans (exp_respects (neg_respects (ofR_respects' eX))) (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
  have eW : Eqv (wPZ41 (sc.ℓ) m) (ofR (R.exp (-LbPE sc m))) :=
    ofR_respects' (R.exp_respects (RE.eqv [lB, sc.ℓ, R.lnat m]
      (e1 := .add (.var 1) (.neg (.add (.var 0) (.var 2))))
      (e2 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2))) fun v => by qrc))
  refine eqv_symm (eqv_trans (mul_respects eW (mul_respects (eqv_refl _) eE1)) ?_)
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (ofR_mulB _ _))
  exact CE.eqv [ofZ (c (m + 1)), ofR (R.exp (-R.exp (LbPE sc m))), ofR (R.exp (-LbPE sc m))]
    (e1 := .mul (.var 2) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **`I(1) = P(0)`**: `∫_0^∞ eᵘ Ψ(u) du = Σ_{m≥0} c(m+1) e^{−λₘ}/λₘ`, `λₘ = β(m+1)/sc`. -/
theorem IvCP_one_PZE (sc : ScaleE) {Ki : Nat} (hinv : R.Le (R.ofQ (invSucc Ki)) (R.exp (-sc.ℓ))) (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    Eqv (IvCPE sc c hc oneB) (PZ41 c hc (sc.ℓ) (R.ofQ 0)) :=
  eqv_trans (IvCP_tsumAE sc c hc oneB) (dLim_congr _ _ fun m => eqv_trans (gAbP_HIntE sc hinv c m _)
    (eqv_trans (mul_respects (eqv_refl _) (Tint_onePE sc hinv m (norm_le_cxM _))) (PZ_termPE sc c m)))

/-! ## Decay of `P` at `+∞` -/

/-- `‖e^{L − Lb m} qB c (u − L) m‖ ≤ 2p B KPE(0) (m+1)^{−2}(n+1)^{−2}` for `u ≥ n`, `L = log sc`. -/
theorem PZ_termbdPE (sc : ScaleE) {c : Nat → Int} {B : Nat} (hc : CBd c B) (m n : Nat) {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (wPZ41 (sc.ℓ) m * qB c (u + -sc.ℓ) m))
      ((R.ofQ (mq (2 * sc.K * B * KPE sc 0)) * r2 n) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hw : R.Le (norm (wPZ41 (sc.ℓ) m)) (R.ofQ (mq sc.K)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))) ?_
    refine R.le_trans (R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (Lb_nonneg m)))
      (R.le_of_eqv (RE.eqv [sc.ℓ] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qrc)))) sc.hK
  have eX : R.Eqv (R.exp (Lb m) * R.exp (u + -sc.ℓ)) (R.exp (LbPE sc m) * R.exp u) :=
    R.eqv_symm (eP_eqvE sc m u)
  have hE : R.Le (norm (exp (-ofR (R.exp (Lb m) * R.exp (u + -sc.ℓ)))))
      (R.ofQ (mq 2) * R.exp (R.ofQ 0 * u + -(R.exp (LbPE sc m) * R.exp u))) := by
    refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
      (R.exp_respects ?_)))
    exact R.eqv_trans (R.neg_respects eX) (RE.eqv [u, R.exp (LbPE sc m) * R.exp u] (e1 := .neg (.var 1))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.var 1))) fun v => by qrc)
  have hq : R.Le (norm (qB c (u + -sc.ℓ) m))
      (R.ofQ (mq B) * (R.ofQ (mq 2) * (R.ofQ (mq (m + 1)) * R.exp (R.ofQ 0 * u + -(R.exp (LbPE sc m) * R.exp u))))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) hE
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (R.ofQ 0 * u + -(R.exp (LbPE sc m) * R.exp u))]
      (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq B)) (.mul (.const (mq 2)) (.mul (.var 0) (.var 1)))) fun v => by qrv
  have hr := thBP_rightE sc (S := 0) (m := m) (σ := R.ofQ 0) (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .const (mq 0)) fun v => by simp only [RE.ev]; decide)) hu
  have h1 := R.le_trans hq (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) hr))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hw h1 (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq sc.K)) (.mul (.const (mq B)) (.mul (.const (mq 2))
      (.mul (.const (mq (KPE sc 0))) (.mul (.var 0) (.var 1))))))
    (e2 := .mul (.mul (.const (mq (2 * sc.K * B * KPE sc 0))) (.var 1)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      generalize KPE sc 0 = K; generalize sc.K = P
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring

/-- **`P(u) → 0` as `u → ∞`**, explicitly. -/
theorem PZ_smallPE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    ∀ k : Nat, ∃ N : Nat, ∀ u : R, R.Le (R.ofQ (mq N)) u →
      R.Le (norm (PZ41 c hc (sc.ℓ) u)) (R.ofQ (invSucc k)) := by
  intro k
  refine ⟨2 * (2 * sc.K * B * KPE sc 0) * (k + 1), fun u hu => ?_⟩
  have hb := dLim_norm_real (PZ41_dbound hc (sc.ℓ) u) (c_nonneg (2 * sc.K * B * KPE sc 0) _)
    (fun m => PZ_termbdPE sc hc m _ hu)
  refine R.le_trans hb (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (r2_le_invP _)) (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.mul (.const (mq (2 * sc.K * B * KPE sc 0)))
        (.const (invSucc (2 * (2 * sc.K * B * KPE sc 0) * (k + 1))))) (.const (mq (0 + 2))))
      (e2 := .const (mq (2 * (2 * sc.K * B * KPE sc 0)) * invSucc (2 * (2 * sc.K * B * KPE sc 0) * (k + 1))))
      fun v => by
        simp only [RE.ev]; generalize 2 * sc.K * B * KPE sc 0 = K
        unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-! ## The fold for `E_p` -/


end TDLean.Millennium.BSD.MCx
