/-
  TDLean.Millennium.BSDpZeroCx2 -- **`I(1)` of `E_p : y² = x³ − p²x` as the real-axis Eichler value `P(0)`, and
  the fold `P(−u) + P(u) = 2P(0)`, uniform in the odd prime `p`**, choice-free.

  With `P(u) = Σ_m c(m+1) e^{−λₘeᵘ}/λₘ` (`PZ41 c hc (log p)`, `λₘ = β(m+1)/p`):
  * **`IvCP_one_PZ`**: `I(1) = ∫_0^∞ eᵘ Ψ(u) du = P(0)`, termwise (`HInt_tsum`, `Tint_rec` at `v = 1`);
  * **`PZ_smallP`**: `P(u) → 0` as `u → ∞`, with an explicit rate;
  * **`PZ_foldP`**: for `E_p` with root number `ε_p = 1`, `P(−u) + P(u) = 2P(0)` (the theta transformation
    `ThetaFEP` of `BSDpThetaGlue`/`BSDpCx`, unconditional, and `PZ41_fold`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx2
import TDLean.Millennium.BSDLOneCx1
import TDLean.Millennium.BSDpCx

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## `I(v)` termwise on the whole half-line -/

/-- `c(m+1) e^{v|u| − λₘ e^{|u|}}`, `λₘ = e^{LbP m}`. -/
abbrev gAbP (p : Nat) (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBcP p c v m (R.abs u)

theorem gAbP_tpb (p : Nat) {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : TPB (gAbP p c v) (2 * B * KP p S) 0 := fun m _ u hu =>
  R.le_trans (thBcP_norm p hc v m (R.abs u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBP_right p (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem gAbP_locuc (p : Nat) (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (gAbP p c v m) (thBcωP p c v m) :=
  locuc_absB (thBcP_locuc p c v m)

theorem HvP_tsumA (p : Nat) {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (HvP p c hc v hS u) (tsumF (gAbP p c v) (gAbP_tpb p hc hS) u) := by
  unfold HvP tsumR tsumF
  exact dLim_congr _ _ fun m => locuc_respects (thBcP_locuc p c v m)
    (R.eqv_trans (R.rpos_of_nonneg hu) (R.eqv_symm (R.abs_of_nonneg hu)))

/-- `I(v) = Σₘ ∫_0^∞ c(m+1) e^{vu − λₘeᵘ} du`. -/
theorem IvCP_tsumA (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) :
    Eqv (IvCP p c hc v) (dLim (fun m => HInt (gAbP p c v m) (gAbP_locuc p c v m)
      (rdecay_m (gAbP_tpb p hc (norm_le_cxM v)) m))
      (hint_dbound (gAbP_locuc p c v) (gAbP_tpb p hc (norm_le_cxM v)))) := by
  unfold IvCP IvP
  exact eqv_trans (HInt_congr_nonneg _ _ (locuc_tsum (gAbP_locuc p c v) (gAbP_tpb p hc (norm_le_cxM v)))
    (rdecay_of (tdecay_tsum (gAbP_tpb p hc (norm_le_cxM v)))) fun u hu => HvP_tsumA p hc v _ hu)
    (HInt_tsum _ _)

/-! ## One term at `v = 1` -/

/-- `λₘ = e^{LbP m}` as a complex number. -/
abbrev lamPc (p : Nat) (m : Nat) : Cx := ofR (R.exp (LbP p m))

theorem lamPc_re (p : Nat) (m : Nat) : R.Le (R.ofQ (invSucc (p - 1))) (lamPc p m).re := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat (p - 1)))) (R.exp_mono ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat (p - 1)] (e1 := .neg (.var 0))
    (e2 := .add (.add (.const 0) (.neg (.var 0))) (.const 0)) fun v => by qrc)) ?_
  exact R.add_le_add (R.add_le_add lB_nonneg (R.le_refl _)) (R.lnat_nonneg m)

theorem thBP_eE (p : Nat) (m : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (thBP p oneB m (R.abs u)) (eE oneB (-lamPc p m) u) := by
  refine exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' (R.abs_of_nonneg hu))) ?_)
  refine eqv_trans (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _)
    (R.exp_respects (R.abs_of_nonneg hu))))) (eqv_trans (negofR_B _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm (exp_ofR u))

theorem gAbP_HInt (p : Nat) (c : Nat → Int) (m : Nat) {K : Nat} (hD : RDecay (gAbP p c oneB m) K) :
    Eqv (HInt (gAbP p c oneB m) (gAbP_locuc p c oneB m) hD)
      (ofZ (c (m + 1)) * Tint oneB (lamPc p m) (norm_ofQ_le 1) (lamPc_re p m)) := by
  have hU := locuc_cmul (ofZ (c (m + 1))) (eE_locuc oneB (lamPc p m))
  have hD' := rdecay_cmul' (ofZ (c (m + 1))) (eE_rdecay (norm_ofQ_le 1) (lamPc_re p m))
  refine eqv_trans (HInt_congr_nonneg _ _ hU hD' fun u hu => mul_respects (eqv_refl _) (thBP_eE p m hu)) ?_
  exact HInt_cmul _ (eE_locuc oneB (lamPc p m)) (eE_rdecay (norm_ofQ_le 1) (lamPc_re p m)) hU hD'

/-- `e^{−λₘ}/λₘ`. -/
abbrev rhoPc (p : Nat) (m : Nat) : R := R.exp (-R.exp (LbP p m)) * R.exp (-LbP p m)

theorem Tint_oneP (p : Nat) (m : Nat) {S1 : Nat} (hS1 : R.Le (norm (oneB + -ofR (R.ofQ 1))) (R.ofQ (mq S1))) :
    Eqv (Tint oneB (lamPc p m) (norm_ofQ_le 1) (lamPc_re p m)) (ofR (rhoPc p m)) := by
  have hr := Tint_rec (norm_ofQ_le 1) hS1 (lamPc_re p m)
  generalize Tint oneB (lamPc p m) (norm_ofQ_le 1) (lamPc_re p m) = T at hr ⊢
  have h1 : Eqv (lamPc p m * T) (ofR (R.exp (-R.exp (LbP p m)))) :=
    eqv_trans hr (eqv_trans (add_respects (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
      (zero_mulB _)) (eqv_symm (cz_eqv _)))
  have h2 : Eqv T (ofR (R.exp (-LbP p m)) * (lamPc p m * T)) := by
    refine eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (ofR_mulB _ _) (ofR_respects' (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)))) (eqv_refl T)) ?_))
    exact one_mul_eqv' T
  refine eqv_trans h2 (eqv_trans (mul_respects (eqv_refl _) h1) (eqv_trans (ofR_mulB _ _)
    (ofR_respects' (R.mul_comm _ _))))

/-- The `m`-th term of `P(0)` is `c(m+1) e^{−λₘ}/λₘ`. -/
theorem PZ_termP (p : Nat) (c : Nat → Int) (m : Nat) :
    Eqv (ofZ (c (m + 1)) * ofR (rhoPc p m))
      (wPZ41 (R.lnat (p - 1)) m * qB c (R.ofQ 0 + -R.lnat (p - 1)) m) := by
  have eX : R.Eqv (R.exp (Lb m) * R.exp (R.ofQ 0 + -R.lnat (p - 1))) (R.exp (LbP p m)) :=
    R.eqv_trans (R.eqv_symm (eP_eqv p m (R.ofQ 0))) (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.exp_zero)
      (RE.eqv [R.exp (LbP p m)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc))
  have eE1 : Eqv (exp (-ofR (R.exp (Lb m) * R.exp (R.ofQ 0 + -R.lnat (p - 1))))) (ofR (R.exp (-R.exp (LbP p m)))) :=
    eqv_trans (exp_respects (neg_respects (ofR_respects' eX))) (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
  have eW : Eqv (wPZ41 (R.lnat (p - 1)) m) (ofR (R.exp (-LbP p m))) :=
    ofR_respects' (R.exp_respects (RE.eqv [lB, R.lnat (p - 1), R.lnat m]
      (e1 := .add (.var 1) (.neg (.add (.var 0) (.var 2))))
      (e2 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2))) fun v => by qrc))
  refine eqv_symm (eqv_trans (mul_respects eW (mul_respects (eqv_refl _) eE1)) ?_)
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (ofR_mulB _ _))
  exact CE.eqv [ofZ (c (m + 1)), ofR (R.exp (-R.exp (LbP p m))), ofR (R.exp (-LbP p m))]
    (e1 := .mul (.var 2) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **`I(1) = P(0)`**: `∫_0^∞ eᵘ Ψ(u) du = Σ_{m≥0} c(m+1) e^{−λₘ}/λₘ`, `λₘ = β(m+1)/p`. -/
theorem IvCP_one_PZ (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    Eqv (IvCP p c hc oneB) (PZ41 c hc (R.lnat (p - 1)) (R.ofQ 0)) :=
  eqv_trans (IvCP_tsumA p c hc oneB) (dLim_congr _ _ fun m => eqv_trans (gAbP_HInt p c m _)
    (eqv_trans (mul_respects (eqv_refl _) (Tint_oneP p m (norm_le_cxM _))) (PZ_termP p c m)))

/-! ## Decay of `P` at `+∞` -/

/-- `‖e^{L − Lb m} qB c (u − L) m‖ ≤ 2p B KP(0) (m+1)^{−2}(n+1)^{−2}` for `u ≥ n`, `L = log p`. -/
theorem PZ_termbdP (p : Nat) {c : Nat → Int} {B : Nat} (hc : CBd c B) (m n : Nat) {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (wPZ41 (R.lnat (p - 1)) m * qB c (u + -R.lnat (p - 1)) m))
      ((R.ofQ (mq (2 * (p - 1 + 1) * B * KP p 0)) * r2 n) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hw : R.Le (norm (wPZ41 (R.lnat (p - 1)) m)) (R.ofQ (mq (p - 1 + 1))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))) ?_
    refine R.le_trans (R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (Lb_nonneg m)))
      (R.le_of_eqv (RE.eqv [R.lnat (p - 1)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qrc)))) (R.le_of_eqv (R.exp_lnat (p - 1)))
  have eX : R.Eqv (R.exp (Lb m) * R.exp (u + -R.lnat (p - 1))) (R.exp (LbP p m) * R.exp u) :=
    R.eqv_symm (eP_eqv p m u)
  have hE : R.Le (norm (exp (-ofR (R.exp (Lb m) * R.exp (u + -R.lnat (p - 1))))))
      (R.ofQ (mq 2) * R.exp (R.ofQ 0 * u + -(R.exp (LbP p m) * R.exp u))) := by
    refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
      (R.exp_respects ?_)))
    exact R.eqv_trans (R.neg_respects eX) (RE.eqv [u, R.exp (LbP p m) * R.exp u] (e1 := .neg (.var 1))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.var 1))) fun v => by qrc)
  have hq : R.Le (norm (qB c (u + -R.lnat (p - 1)) m))
      (R.ofQ (mq B) * (R.ofQ (mq 2) * (R.ofQ (mq (m + 1)) * R.exp (R.ofQ 0 * u + -(R.exp (LbP p m) * R.exp u))))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) hE
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (R.ofQ 0 * u + -(R.exp (LbP p m) * R.exp u))]
      (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq B)) (.mul (.const (mq 2)) (.mul (.var 0) (.var 1)))) fun v => by qrv
  have hr := thBP_right p (S := 0) (m := m) (σ := R.ofQ 0) (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .const (mq 0)) fun v => by simp only [RE.ev]; decide)) hu
  have h1 := R.le_trans hq (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) hr))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hw h1 (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq (p - 1 + 1))) (.mul (.const (mq B)) (.mul (.const (mq 2))
      (.mul (.const (mq (KP p 0))) (.mul (.var 0) (.var 1))))))
    (e2 := .mul (.mul (.const (mq (2 * (p - 1 + 1) * B * KP p 0))) (.var 1)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      generalize KP p 0 = K; generalize p - 1 + 1 = P
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring

theorem r2_le_invP (n : Nat) : R.Le (r2 n) (R.ofQ (invSucc n)) := by
  refine R.le_trans (R.le_of_eqv (rpow2 n)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
    (R.ofQ_le (invSucc_le_one n))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const 1))
      (e2 := .const (invSucc n)) fun v => by simp only [RE.ev]; qeq)))

/-- **`P(u) → 0` as `u → ∞`**, explicitly. -/
theorem PZ_smallP (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    ∀ k : Nat, ∃ N : Nat, ∀ u : R, R.Le (R.ofQ (mq N)) u →
      R.Le (norm (PZ41 c hc (R.lnat (p - 1)) u)) (R.ofQ (invSucc k)) := by
  intro k
  refine ⟨2 * (2 * (p - 1 + 1) * B * KP p 0) * (k + 1), fun u hu => ?_⟩
  have hb := dLim_norm_real (PZ41_dbound hc (R.lnat (p - 1)) u) (c_nonneg (2 * (p - 1 + 1) * B * KP p 0) _)
    (fun m => PZ_termbdP p hc m _ hu)
  refine R.le_trans hb (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (r2_le_invP _)) (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.mul (.const (mq (2 * (p - 1 + 1) * B * KP p 0)))
        (.const (invSucc (2 * (2 * (p - 1 + 1) * B * KP p 0) * (k + 1))))) (.const (mq (0 + 2))))
      (e2 := .const (mq (2 * (2 * (p - 1 + 1) * B * KP p 0)) * invSucc (2 * (2 * (p - 1 + 1) * B * KP p 0) * (k + 1))))
      fun v => by
        simp only [RE.ev]; generalize 2 * (p - 1 + 1) * B * KP p 0 = K
        unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-! ## The fold for `E_p` -/

theorem oneMulP (X : Cx) : Eqv (ofZ 1 * X) X := eqv_trans (mul_respects ofZ_one (eqv_refl _)) (one_mul_eqv' _)

/-- The theta transformation of `E_p`, root number `ε_p` (unconditional, `BSDpCx`). -/
theorem thetaFE_Ep {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    ThetaFEP p (rootNP p) (cP p) (cP_bd (by omega)) :=
  PhiP_feq hp h3 (LatP_transform p hp h3) (cP_eq_L (by omega)) (cP_bd (by omega))

/-- **The fold `P(−u) + P(u) = 2P(0)`** for `E_p` with root number `ε_p = 1`. -/
theorem PZ_foldP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hε : rootNP p = 1) (u : R) :
    Eqv (PZ41 (cP p) (cP_bd (by omega)) (R.lnat (p - 1)) (-u) + PZ41 (cP p) (cP_bd (by omega)) (R.lnat (p - 1)) u)
      (PZ41 (cP p) (cP_bd (by omega)) (R.lnat (p - 1)) (R.ofQ 0) +
        PZ41 (cP p) (cP_bd (by omega)) (R.lnat (p - 1)) (R.ofQ 0)) := by
  have hFE := thetaFE_Ep hp h3
  rw [hε] at hFE
  exact PZ41_fold (cP_bd (by omega)) (R.lnat (p - 1)) (fun u => eqv_trans (hFE u) (oneMulP _)) u

end TDLean.Millennium.BSD.MCx
