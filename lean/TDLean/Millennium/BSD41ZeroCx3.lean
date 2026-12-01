/-
  TDLean.Millennium.BSD41ZeroCx3 -- **`I(1)` of `y² = x³ − 1681x` as the real-axis Eichler value `P(0)`**,
  choice-free.

  * **`IvC41_one_PZ41`**: `I(1) = ∫_0^∞ eᵘ Ψ(u) du = Σ_m c(m+1) e^{−λₘ}/λₘ = P(0)` (`λₘ = β(m+1)/41`), termwise
    (`HInt_tsum`) and `∫_0^∞ e^{u − λeᵘ} du = e^{−λ}/λ` (`Tint_rec` at `v = 1`);
  * **`PZ41_small41`**: `P(u) → 0` as `u → ∞`, with an explicit rate.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx1
import TDLean.Millennium.BSDLOneCx1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `I(v)` termwise on the whole half-line -/

/-- `c(m+1) e^{v|u| − λₘ e^{|u|}}`, `λₘ = e^{Lb41 m}`. -/
abbrev gAbZ41c (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBc41 c v m (R.abs u)

theorem gAbZ41c_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : TPB (gAbZ41c c v) (2 * B * K41 S) 0 := fun m _ u hu =>
  R.le_trans (thBc41_norm hc v m (R.abs u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thB41_right (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem gAbZ41c_locuc (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (gAbZ41c c v m) (thBcω41 c v m) :=
  locuc_absB (thBc41_locuc c v m)

theorem HvZ41c_tsum {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Hv41 c hc v hS u) (tsumF (gAbZ41c c v) (gAbZ41c_tpb hc hS) u) := by
  unfold Hv41 tsumR tsumF
  exact dLim_congr _ _ fun m => locuc_respects (thBc41_locuc c v m)
    (R.eqv_trans (R.rpos_of_nonneg hu) (R.eqv_symm (R.abs_of_nonneg hu)))

/-- `I(v) = Σₘ ∫_0^∞ c(m+1) e^{vu − λₘeᵘ} du`. -/
theorem IvC41_tsumZ41c (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) :
    Eqv (IvC41 c hc v) (dLim (fun m => HInt (gAbZ41c c v m) (gAbZ41c_locuc c v m)
      (rdecay_m (gAbZ41c_tpb hc (norm_le_cxM v)) m))
      (hint_dbound (gAbZ41c_locuc c v) (gAbZ41c_tpb hc (norm_le_cxM v)))) := by
  unfold IvC41 Iv41
  exact eqv_trans (HInt_congr_nonneg _ _ (locuc_tsum (gAbZ41c_locuc c v) (gAbZ41c_tpb hc (norm_le_cxM v)))
    (rdecay_of (tdecay_tsum (gAbZ41c_tpb hc (norm_le_cxM v)))) fun u hu => HvZ41c_tsum hc v _ hu)
    (HInt_tsum _ _)

/-! ## One term at `v = 1` -/

/-- `λₘ = e^{Lb41 m}` as a complex number. -/
abbrev lamZ41c (m : Nat) : Cx := ofR (R.exp (Lb41 m))

theorem lamZ41c_re (m : Nat) : R.Le (R.ofQ (invSucc 40)) (lamZ41c m).re := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat 40))) (R.exp_mono ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat 40] (e1 := .neg (.var 0))
    (e2 := .add (.add (.const 0) (.neg (.var 0))) (.const 0)) fun v => by qrc)) ?_
  exact R.add_le_add (R.add_le_add lB_nonneg (R.le_refl _)) (R.lnat_nonneg m)

theorem thB_eEZ41c (m : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (thB41 oneB m (R.abs u)) (eE oneB (-lamZ41c m) u) := by
  refine exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' (R.abs_of_nonneg hu))) ?_)
  refine eqv_trans (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _)
    (R.exp_respects (R.abs_of_nonneg hu))))) (eqv_trans (negofR_B _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm (exp_ofR u))

theorem gAbZ41c_HInt (c : Nat → Int) (m : Nat) {K : Nat} (hD : RDecay (gAbZ41c c oneB m) K) :
    Eqv (HInt (gAbZ41c c oneB m) (gAbZ41c_locuc c oneB m) hD)
      (ofZ (c (m + 1)) * Tint oneB (lamZ41c m) (norm_ofQ_le 1) (lamZ41c_re m)) := by
  have hU := locuc_cmul (ofZ (c (m + 1))) (eE_locuc oneB (lamZ41c m))
  have hD' := rdecay_cmul' (ofZ (c (m + 1))) (eE_rdecay (norm_ofQ_le 1) (lamZ41c_re m))
  refine eqv_trans (HInt_congr_nonneg _ _ hU hD' fun u hu => mul_respects (eqv_refl _) (thB_eEZ41c m hu)) ?_
  exact HInt_cmul _ (eE_locuc oneB (lamZ41c m)) (eE_rdecay (norm_ofQ_le 1) (lamZ41c_re m)) hU hD'

/-- `e^{−λₘ}/λₘ`. -/
abbrev rhoZ41c (m : Nat) : R := R.exp (-R.exp (Lb41 m)) * R.exp (-Lb41 m)

theorem Tint_oneZ41c (m : Nat) {S1 : Nat} (hS1 : R.Le (norm (oneB + -ofR (R.ofQ 1))) (R.ofQ (mq S1))) :
    Eqv (Tint oneB (lamZ41c m) (norm_ofQ_le 1) (lamZ41c_re m)) (ofR (rhoZ41c m)) := by
  have hr := Tint_rec (norm_ofQ_le 1) hS1 (lamZ41c_re m)
  generalize Tint oneB (lamZ41c m) (norm_ofQ_le 1) (lamZ41c_re m) = T at hr ⊢
  have h1 : Eqv (lamZ41c m * T) (ofR (R.exp (-R.exp (Lb41 m)))) :=
    eqv_trans hr (eqv_trans (add_respects (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
      (zero_mulB _)) (eqv_symm (cz_eqv _)))
  have h2 : Eqv T (ofR (R.exp (-Lb41 m)) * (lamZ41c m * T)) := by
    refine eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (ofR_mulB _ _) (ofR_respects' (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)))) (eqv_refl T)) ?_))
    exact one_mul_eqv' T
  refine eqv_trans h2 (eqv_trans (mul_respects (eqv_refl _) h1) (eqv_trans (ofR_mulB _ _)
    (ofR_respects' (R.mul_comm _ _))))

/-- The `m`-th term of `P(0)` is `c(m+1) e^{−λₘ}/λₘ`. -/
theorem PZ41_termZ41c (c : Nat → Int) (m : Nat) :
    Eqv (ofZ (c (m + 1)) * ofR (rhoZ41c m))
      (wPZ41 (R.lnat 40) m * qB c (R.ofQ 0 + -R.lnat 40) m) := by
  have eX : R.Eqv (R.exp (Lb m) * R.exp (R.ofQ 0 + -R.lnat 40)) (R.exp (Lb41 m)) :=
    R.eqv_trans (R.eqv_symm (e41_eqv m (R.ofQ 0))) (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.exp_zero)
      (RE.eqv [R.exp (Lb41 m)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc))
  have eE1 : Eqv (exp (-ofR (R.exp (Lb m) * R.exp (R.ofQ 0 + -R.lnat 40)))) (ofR (R.exp (-R.exp (Lb41 m)))) :=
    eqv_trans (exp_respects (neg_respects (ofR_respects' eX))) (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
  have eW : Eqv (wPZ41 (R.lnat 40) m) (ofR (R.exp (-Lb41 m))) :=
    ofR_respects' (R.exp_respects (RE.eqv [lB, R.lnat 40, R.lnat m]
      (e1 := .add (.var 1) (.neg (.add (.var 0) (.var 2))))
      (e2 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2))) fun v => by qrc))
  refine eqv_symm (eqv_trans (mul_respects eW (mul_respects (eqv_refl _) eE1)) ?_)
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (ofR_mulB _ _))
  exact CE.eqv [ofZ (c (m + 1)), ofR (R.exp (-R.exp (Lb41 m))), ofR (R.exp (-Lb41 m))]
    (e1 := .mul (.var 2) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **`I(1) = P(0)`**: `∫_0^∞ eᵘ Ψ(u) du = Σ_{m≥0} c(m+1) e^{−λₘ}/λₘ`, `λₘ = β(m+1)/41`. -/
theorem IvC41_one_PZ41 (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    Eqv (IvC41 c hc oneB) (PZ41 c hc (R.lnat 40) (R.ofQ 0)) :=
  eqv_trans (IvC41_tsumZ41c c hc oneB) (dLim_congr _ _ fun m => eqv_trans (gAbZ41c_HInt c m _)
    (eqv_trans (mul_respects (eqv_refl _) (Tint_oneZ41c m (norm_le_cxM _))) (PZ41_termZ41c c m)))

/-! ## Decay of `P` at `+∞` -/

/-- `‖e^{L − Lb m} qB c (u − L) m‖ ≤ 82 B K41(0) (m+1)^{−2}(n+1)^{−2}` for `u ≥ n`, `L = log 41`. -/
theorem PZ41_termbdZ41c {c : Nat → Int} {B : Nat} (hc : CBd c B) (m n : Nat) {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (wPZ41 (R.lnat 40) m * qB c (u + -R.lnat 40) m))
      ((R.ofQ (mq (82 * B * K41 0)) * r2 n) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hw : R.Le (norm (wPZ41 (R.lnat 40) m)) (R.ofQ (mq 41)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))) ?_
    refine R.le_trans (R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (Lb_nonneg m)))
      (R.le_of_eqv (RE.eqv [R.lnat 40] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qrc)))) (R.le_of_eqv (R.exp_lnat 40))
  have eX : R.Eqv (R.exp (Lb m) * R.exp (u + -R.lnat 40)) (R.exp (Lb41 m) * R.exp u) :=
    R.eqv_symm (e41_eqv m u)
  have hE : R.Le (norm (exp (-ofR (R.exp (Lb m) * R.exp (u + -R.lnat 40)))))
      (R.ofQ (mq 2) * R.exp (R.ofQ 0 * u + -(R.exp (Lb41 m) * R.exp u))) := by
    refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
      (R.exp_respects ?_)))
    exact R.eqv_trans (R.neg_respects eX) (RE.eqv [u, R.exp (Lb41 m) * R.exp u] (e1 := .neg (.var 1))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.var 1))) fun v => by qrc)
  have hq : R.Le (norm (qB c (u + -R.lnat 40) m))
      (R.ofQ (mq B) * (R.ofQ (mq 2) * (R.ofQ (mq (m + 1)) * R.exp (R.ofQ 0 * u + -(R.exp (Lb41 m) * R.exp u))))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) hE
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (R.ofQ 0 * u + -(R.exp (Lb41 m) * R.exp u))]
      (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq B)) (.mul (.const (mq 2)) (.mul (.var 0) (.var 1)))) fun v => by qrv
  have hr := thB41_right (S := 0) (m := m) (σ := R.ofQ 0) (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .const (mq 0)) fun v => by simp only [RE.ev]; decide)) hu
  have h1 := R.le_trans hq (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) hr))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hw h1 (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq 41)) (.mul (.const (mq B)) (.mul (.const (mq 2))
      (.mul (.const (mq (K41 0))) (.mul (.var 0) (.var 1))))))
    (e2 := .mul (.mul (.const (mq (82 * B * K41 0))) (.var 1)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring

theorem r2_le_invZ41c (n : Nat) : R.Le (r2 n) (R.ofQ (invSucc n)) := by
  refine R.le_trans (R.le_of_eqv (rpow2 n)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
    (R.ofQ_le (invSucc_le_one n))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const 1))
      (e2 := .const (invSucc n)) fun v => by simp only [RE.ev]; qeq)))

/-- **`P(u) → 0` as `u → ∞`**, explicitly: `‖P(u)‖ ≤ 1/(k+1)` for `u ≥ 164 B K41(0) (k+1)`. -/
theorem PZ41_small41 (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    ∀ k : Nat, ∃ N : Nat, ∀ u : R, R.Le (R.ofQ (mq N)) u →
      R.Le (norm (PZ41 c hc (R.lnat 40) u)) (R.ofQ (invSucc k)) := by
  intro k
  refine ⟨2 * (82 * B * K41 0) * (k + 1), fun u hu => ?_⟩
  have hb := dLim_norm_real (PZ41_dbound hc (R.lnat 40) u) (c_nonneg (82 * B * K41 0) _)
    (fun m => PZ41_termbdZ41c hc m _ hu)
  refine R.le_trans hb (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (r2_le_invZ41c _)) (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.mul (.const (mq (82 * B * K41 0))) (.const (invSucc (2 * (82 * B * K41 0) * (k + 1)))))
        (.const (mq (0 + 2))))
      (e2 := .const (mq (2 * (82 * B * K41 0)) * invSucc (2 * (82 * B * K41 0) * (k + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

end TDLean.Millennium.BSD.MCx
