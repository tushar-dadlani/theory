/-
  TDLean.Constructive.CxQShiftF -- **W1105: Fubini for the moments, `∫₀^∞ Q(u)uᵏe^{−3u} du = ∫_ℝ G(t)P_k(z_t) dt`**
  (move 16, option B, step 2, T2c of route T).

  With `G = gedgeF S0.adm`, `z_t = 2t − i` (`qsZ`), `Q(u) = ∫ cos(u z_t)G(t) dt` and `P_k(z) = ∫₀^∞ cos(uz)uᵏe^{−3u} du`
  (`Cx.qmP`, W1104):

  * `Cx.qf_cos_lipz`: `‖cos(uz) − cos(uw)‖ ≤ L·A·‖z − w‖`; `Cx.qf_zdiff`: `‖z_t − z_{t'}‖ ≤ 2|t − t'|`;
  * the unit pieces `p_m(t) = ∫_m^{m+1} cos(u z_t)uᵏe^{−3u} du` and `f_m(t) = G(t)p_m(t)` (`Cx.qff`): continuity in `t`
    (`Cx.qff_locuc`) and the product bound (`Cx.qf_tpb`);
  * **`Cx.qf_piece`** (Fubini on `[0,1] × [−(T+1), T+1]`, `Cx.fubini_rect`, with the `t`-tails of `Q` uniform for
    `u ∈ [m, m+1]`): `∫_m^{m+1} Q(u)uᵏe^{−3u} du = ∫_ℝ f_m`;
  * **`Cx.qf_fub`**: `∫₀^∞ Q(u)uᵏe^{−3u} du = ∫_ℝ G(t)P_k(z_t) dt` (sum over the pieces by `Cx.LInt_tsum`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftM
import TDLean.Constructive.CxFubini
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Arithmetic -/

theorem qf_q (P k : Nat) : Q.Le (mq P * invSucc (P * (k + 1))) (invSucc k) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf
  have p1 : (0 : Int) ≤ (P : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

theorem qf_qR (P k : Nat) : R.Le (R.ofQ (mq P) * R.ofQ (invSucc (P * (k + 1)))) (R.ofQ (invSucc k)) :=
  R.le_trans (R.le_of_eqv (fq_mul _ _)) (R.ofQ_le (qf_q P k))

theorem qf_abs01 : Q.Eqv (Q.abs (1 - 0)) 1 := by unfold Q.Eqv; decide

/-! ## `cos(u z)` in `z` -/

theorem qf_tri (a b c : Cx) : Eqv (a + -c) ((a + -b) + (b + -c)) :=
  CE.eqv [a, b, c] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem qf_dz (u : R) (z w : Cx) : Eqv (cIm u * z + -(cIm u * w)) (cIm u * (z + -w)) :=
  CE.eqv [cIm u, z, w] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem qf_ndz (a z w : Cx) : Eqv (-a * z + -(-a * w)) (-(a * z + -(a * w))) :=
  CE.eqv [a, z, w] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.var 0)) (.var 2))))
    (e2 := .neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))) (fun v => by cering) (fun v => by cering)

theorem qf_pa_dz (a z w : Cx) : Eqv (paE a z + -paE a w) (exp (a * z) + -exp (a * w)) :=
  add_respects (eqv_symm (paE_eqv _ _)) (neg_respects (eqv_symm (paE_eqv _ _)))

theorem qf_dz_norm {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) (z w : Cx) :
    R.Le (norm (cIm u * z + -(cIm u * w))) (R.ofQ (mq A) * norm (z + -w)) :=
  R.le_of_eqv_of_le (norm_respects (qf_dz u z w)) (R.le_trans (norm_mul_le _ _)
    (R.mul_le_mul_nonneg (R.le_trans (qc_cIm_norm u) hu) (norm_nonneg _)))

/-- **`‖cos(uz) − cos(uw)‖ ≤ 2L·A·‖z − w‖`** for `|u| ≤ A`, `‖z‖, ‖w‖ ≤ Z`, `|Im w| ≤ 1`. -/
theorem qf_cos_lipz {u : R} {A Z : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) {z w : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq Z))) (hw : R.Le (norm w) (R.ofQ (mq Z))) (hwi : R.Le (R.abs w.im) (R.ofQ (mq 1))) :
    R.Le (norm (qsCos u z + -qsCos u w))
      (R.ofQ (mq (qcE A (2 * A * Z) + qcE A (2 * A * Z))) * (R.ofQ (mq A) * norm (z + -w))) := by
  have hd := qf_dz_norm hu z w
  have hzw : R.Le (norm (z + -w)) (R.ofQ (mq (2 * Z))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz (R.le_of_eqv_of_le (norm_neg _) hw))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq Z)) (.const (mq Z))) (e2 := .const (mq (2 * Z))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)))
  have hW : R.Le (norm (cIm u * z + -(cIm u * w))) (R.ofQ (mq (2 * A * Z))) :=
    R.le_trans hd (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hzw)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.const (mq (2 * Z)))) (e2 := .const (mq (2 * A * Z)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))
  have en := qf_ndz (cIm u) z w
  have hW' : R.Le (norm (-cIm u * z + -(-cIm u * w))) (R.ofQ (mq (2 * A * Z))) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects en) (norm_neg _)) hW
  have hd' : R.Le (norm (-cIm u * z + -(-cIm u * w))) (R.ofQ (mq A) * norm (z + -w)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects en) (norm_neg _)) hd
  have hb1 : R.Le (cIm u * w).re (R.ofQ (mq A)) :=
    R.le_trans (R.le_of_eqv (qs_re_pos u w)) (R.le_trans (R.neg_le_abs _) (qc_uy hu hwi))
  have hb2 : R.Le (-cIm u * w).re (R.ofQ (mq A)) :=
    R.le_trans (R.le_of_eqv (qs_re_neg u w)) (R.le_trans (R.le_abs_self' _) (qc_uy hu hwi))
  have e1 : R.Le (norm (paE (cIm u) z + -paE (cIm u) w)) (R.ofQ (mq (qcE A (2 * A * Z))) * (R.ofQ (mq A) * norm (z + -w))) :=
    R.le_of_eqv_of_le (norm_respects (qf_pa_dz _ _ _)) (R.le_trans (qc_expd _ _ hW hb1)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd))
  have e2 : R.Le (norm (paE (-cIm u) z + -paE (-cIm u) w)) (R.ofQ (mq (qcE A (2 * A * Z))) * (R.ofQ (mq A) * norm (z + -w))) :=
    R.le_of_eqv_of_le (norm_respects (qf_pa_dz _ _ _)) (R.le_trans (qc_expd _ _ hW' hb2)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd'))
  refine R.le_of_eqv_of_le (norm_respects (qc_cos_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of (spq_bd (invSucc 1)))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (norm_add_le _ _) (R.add_le_add e1 e2)))
      (R.le_of_eqv ?_)))
  generalize R.ofQ (mq A) * norm (z + -w) = d
  exact RE.eqv [d] (e1 := .mul (.const (mq 1)) (.add (.mul (.const (mq (qcE A (2 * A * Z)))) (.var 0))
      (.mul (.const (mq (qcE A (2 * A * Z)))) (.var 0))))
    (e2 := .mul (.const (mq (qcE A (2 * A * Z) + qcE A (2 * A * Z)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; push_cast; iring

/-! ## The path `z_t = 2t − i` -/

theorem qf_zre (t : R) : R.Eqv (qsZ t).re (R.ofQ (mq 2) * t) :=
  RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.const (invSucc 3 + invSucc 1))) (.neg (.mul (.const (-mq 2)) (.var 0))))
    (.const 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc

/-- **`‖z_t − z_{t'}‖ ≤ 2|t − t'|`.** -/
theorem qf_zdiff (t t' : R) : R.Le (norm (qsZ t + -qsZ t')) (R.ofQ (mq 2) * R.abs (t + -t')) := by
  show R.Le (R.abs ((qsZ t).re + -(qsZ t').re) + R.abs ((qsZ t).im + -(qsZ t').im)) _
  have h1 : R.Eqv (R.abs ((qsZ t).re + -(qsZ t').re)) (R.ofQ (mq 2) * R.abs (t + -t')) := by
    refine R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (qf_zre t) (R.neg_respects (qf_zre t')))
      (RE.eqv [t, t'] (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const (mq 2)) (.var 1))))
        (e2 := .mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))) (R.eqv_trans (R.abs_mul_eqv _ _) ?_)
    exact R.mul_respects (RE.eqv [] (e1 := .abs (.const (mq 2))) (e2 := .const (mq 2)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide) (R.eqv_refl _)
  have h2 : R.Eqv (R.abs ((qsZ t).im + -(qsZ t').im)) (R.ofQ 0) :=
    R.eqv_trans (R.abs_respects (R.add_respects (qr_z_im t) (R.neg_respects (qr_z_im t'))))
      (RE.eqv [] (e1 := .abs (.add (.const (-1)) (.neg (.const (-1))))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)
  exact R.le_of_eqv (R.eqv_trans (R.add_respects h1 h2) (RE.eqv [R.ofQ (mq 2) * R.abs (t + -t')]
    (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc))

/-! ## The cosine-moment integrand at `z_t` and its unit pieces -/

/-- `u ↦ cos(u z_t)·uᵏe^{−3u}`. -/
abbrev qfCz (k : Nat) (t : R) (u : R) : Cx := qsCos u (qsZ t) * qmF (ofR (R.ofQ 3)) k u

theorem qf_cosu_locuc (z : Cx) (hz : R.Le (R.abs z.im) (R.ofQ (mq 1))) :
    LocUC (fun u => qsCos u z) (fun A j => qcLc A (cxM z) * (j + 1)) := fun A j x y hx hy hxy =>
  R.le_trans (qc_cos_lip hx hy hz (norm_le_cxM z)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hxy)
    (qf_qR _ _))

/-- Continuity data of `u ↦ cos(u z_t)uᵏe^{−3u}`. -/
def qfC_loc (k : Nat) (t : R) : (ω : Nat → Nat → Nat) ×' LocUC (qfCz k t) ω :=
  ⟨_, li_locuc_mul (B1 := fun A => qcQB A) (B2 := fun A => qmB3 k A) (qf_cosu_locuc (qsZ t) (qc_zim t))
    (qj_locuc (-ofR (R.ofQ 3)) (R.ofQ 0) k) (fun A u hu => qc_cos_bd hu (qc_zim t)) (fun A u hu => qm_F3_bd k A u hu)⟩

/-- `p_m(t) = ∫_m^{m+1} cos(u z_t)uᵏe^{−3u} du`. -/
abbrev qfp (k m : Nat) (t : R) : Cx := hpiece (qfCz k t) (qfC_loc k t).2 m

/-- The decay constant of `cos(u z)uᵏe^{−3u}`. -/
abbrev qfKc (k : Nat) : Nat := cxM (ofR (R.ofQ (invSucc 1))) * (12 * fact k + 12 * fact k)

theorem qfp_bd (k m : Nat) (t : R) : R.Le (norm (qfp k m t)) (R.ofQ (mq (2 * qfKc k)) * r2 m) :=
  hpiece_bound (qfC_loc k t).2 (qm_cos_rdecay (qc_zim t) k) m

theorem qfp_bd1 (k m : Nat) (t : R) : R.Le (norm (qfp k m t)) (R.ofQ (mq (2 * qfKc k))) :=
  R.le_trans (qfp_bd k m t) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (rpow_le_one' (rpowj_nonneg' 0) m)) (R.le_of_eqv (qc_m1 _)))

/-- `f_m(t) = G(t)·p_m(t)`. -/
abbrev qff (k m : Nat) (t : R) : Cx := gedgeF S0.adm t * qfp k m t

/-- **The product bound** for `f_m(t)`. -/
theorem qf_tpb {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) :
    TPB (fun m t => qff k m t) (K * (2 * qfKc k)) 0 := fun m n t ht => by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hG n t ht) (qfp_bd k m t)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n, r2 m] (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq (2 * qfKc k))) (.var 1)))
    (e2 := .mul (.mul (.const (mq (K * (2 * qfKc k)))) (.var 1)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The Lipschitz constant of `p_m` on `[−A, A]`. -/
abbrev qfPL (k m A : Nat) : Nat :=
  (qcE (m + 1) (2 * (m + 1) * (2 * (A + 1) + 1)) + qcE (m + 1) (2 * (m + 1) * (2 * (A + 1) + 1))) * (m + 1) * 2 *
    qmB3 k (m + 1)

theorem qf_p_pt {k m A : Nat} {t t' : R} (ht : R.Le (R.abs t) (R.ofQ (mq A))) (ht' : R.Le (R.abs t') (R.ofQ (mq A)))
    {δ : Q} (hδ : R.Le (R.abs (t + -t')) (R.ofQ δ)) (τ : R) :
    R.Le (norm (qfCz k t (R.ofQ (mq m) + R.clampQ 0 1 τ) + -qfCz k t' (R.ofQ (mq m) + R.clampQ 0 1 τ)))
      (R.ofQ (mq (qfPL k m A) * δ)) := by
  have hu := argR_abs m τ
  have hA1 : ∀ s : R, R.Le (R.abs s) (R.ofQ (mq A)) → R.Le (R.abs s) (R.ofQ (mq (A + 1))) :=
    fun s hs => R.le_trans hs (mq_cast_le (Nat.le_succ A))
  have hc := qf_cos_lipz hu (qc_znorm (hA1 t ht)) (qc_znorm (hA1 t' ht')) (qc_zim t')
  have hz := R.le_trans (qf_zdiff t t') (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hδ)
  refine R.le_of_eqv_of_le (norm_respects (mulsub_alg _ _ _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (R.le_trans hc (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hz))) (qm_F3_bd k (m + 1) _ hu)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.abs_nonneg _) hδ)))) (norm_nonneg _))
    (R.le_of_eqv ?_)))
  change R.Eqv _ (R.ofQ (mq ((qcE (m + 1) (2 * (m + 1) * (2 * (A + 1) + 1)) + qcE (m + 1) (2 * (m + 1) * (2 * (A + 1) + 1)))
    * (m + 1) * 2 * qmB3 k (m + 1)) * δ))
  generalize qcE (m + 1) (2 * (m + 1) * (2 * (A + 1) + 1)) = L
  generalize qmB3 k (m + 1) = B
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq (L + L))) (.mul (.const (mq (m + 1))) (.mul (.const (mq 2)) (.const δ))))
      (.const (mq B))) (e2 := .const (mq ((L + L) * (m + 1) * 2 * B) * δ)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-- **`t ↦ p_m(t)` is locally uniformly continuous.** -/
theorem qfp_locuc (k m : Nat) : LocUC (qfp k m) (fun A j => 2 * qfPL k m A * (j + 1)) := by
  intro A j t t' ht ht' hδ
  have hc := intI_close (pc_uc (qfC_loc k t).2 (argR_abs m)) (pc_uc (qfC_loc k t').2 (argR_abs m)) q_abs0 q_abs1
    (c := mq (qfPL k m A) * invSucc (2 * qfPL k m A * (j + 1)))
    (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (fun τ _ => qf_p_pt ht ht' hδ τ)
  refine R.le_trans hc (R.ofQ_le (Q.le_trans (Q.le_of_eqv ?_) (qf_q (2 * qfPL k m A) j)))
  generalize qfPL k m A = P
  unfold Q.Eqv mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, show (Q.abs (1 - 0)).num = 1 from rfl,
    show (Q.abs (1 - 0)).den = 1 from rfl]; push_cast; iring

/-- **`t ↦ f_m(t)` is locally uniformly continuous** (data). -/
def qff_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k m : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (qff k m) ω :=
  ⟨_, li_locuc_mul (B1 := fun _ => K) (B2 := fun _ => 2 * qfKc k) (gedgeF_loc S0.adm).2 (qfp_locuc k m)
    (fun _ t _ => qc_G_le hG t) (fun _ t _ => qfp_bd1 k m t)⟩

/-! ## Fubini on one unit piece -/

/-- `u_τ = m + clamp₀¹ τ`. -/
abbrev qfu (m : Nat) (τ : R) : R := R.ofQ (mq m) + R.clampQ 0 1 τ

theorem qf_pcM {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) (m M : Nat) :
    UCI (fun τ => f (qfu m τ)) M (ω (m + 1)) := fun k x y _ _ h =>
  hU (m + 1) k _ _ (argR_abs m x) (argR_abs m y) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
    [R.ofQ (mq m), R.clampQ 0 1 x, R.clampQ 0 1 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
    (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring))) (R.le_trans (R.abs_clampQ_sub _ _ x y) h))

theorem qf_udiff (m : Nat) (x y : R) : R.Le (R.abs (qfu m x + -qfu m y)) (R.abs (x + -y)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.ofQ (mq m), R.clampQ 0 1 x, R.clampQ 0 1 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
    (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring))) (R.abs_clampQ_sub _ _ x y)

/-- **The Fubini integrand** `F(τ, t) = cos(u_τ z_t)·(G(t)·u_τᵏe^{−3u_τ})`. -/
abbrev qfF (k m : Nat) (τ t : R) : Cx :=
  qsCos (qfu m τ) (qsZ t) * (gedgeF S0.adm t * qmF (ofR (R.ofQ 3)) k (qfu m τ))

/-- The joint Lipschitz constant of `(τ, t) ↦ cos(u_τ z_t)` on `[−M, M]²`. -/
abbrev qfJ (m M : Nat) : Nat :=
  qcLc (m + 1) (2 * (M + 1) + 1) +
    (qcE (m + 1) (2 * (m + 1) * (2 * (M + 1) + 1)) + qcE (m + 1) (2 * (m + 1) * (2 * (M + 1) + 1))) * (m + 1) * 2

theorem qf_uc2_cos (m M : Nat) : UC2 (fun τ t => qsCos (qfu m τ) (qsZ t)) M (fun k => qfJ m M * (k + 1)) := by
  intro k τ τ' t t' _ _ ht ht' hτ0 htt0
  have hτ : R.Le (R.abs (τ + -τ')) (R.ofQ (invSucc (qfJ m M * (k + 1)))) := hτ0
  have htt : R.Le (R.abs (t + -t')) (R.ofQ (invSucc (qfJ m M * (k + 1)))) := htt0
  show R.Le (norm (qsCos (qfu m τ) (qsZ t) + -qsCos (qfu m τ') (qsZ t'))) _
  generalize hJ : qfJ m M * (k + 1) = J at hτ htt
  have hM1 : ∀ s : R, R.Le (R.abs s) (R.ofQ (mq M)) → R.Le (R.abs s) (R.ofQ (mq (M + 1))) :=
    fun s hs => R.le_trans hs (mq_cast_le (Nat.le_succ M))
  have h1 := qc_cos_lip (argR_abs m τ) (argR_abs m τ') (qc_zim t) (qc_znorm (hM1 t ht))
  have h2 := qf_cos_lipz (argR_abs m τ') (qc_znorm (hM1 t ht)) (qc_znorm (hM1 t' ht')) (qc_zim t')
  have hz := R.le_trans (qf_zdiff t t') (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) htt)
  have hu := R.le_trans (qf_udiff m τ τ') hτ
  refine R.le_of_eqv_of_le (norm_respects (qf_tri _ (qsCos (qfu m τ') (qsZ t)) _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans h1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hu))
    (R.le_trans h2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hz))))
    (R.le_trans (R.le_of_eqv ?_) (hJ ▸ qf_qR (qfJ m M) k))))
  change R.Eqv _ (R.ofQ (mq (qcLc (m + 1) (2 * (M + 1) + 1) + (qcE (m + 1) (2 * (m + 1) * (2 * (M + 1) + 1)) +
    qcE (m + 1) (2 * (m + 1) * (2 * (M + 1) + 1))) * (m + 1) * 2)) * R.ofQ (invSucc J))
  generalize qcE (m + 1) (2 * (m + 1) * (2 * (M + 1) + 1)) = L
  generalize qcLc (m + 1) (2 * (M + 1) + 1) = Lu
  exact RE.eqv [] (e1 := .add (.mul (.const (mq Lu)) (.const (invSucc J)))
      (.mul (.const (mq (L + L))) (.mul (.const (mq (m + 1))) (.mul (.const (mq 2)) (.const (invSucc J))))))
    (e2 := .mul (.const (mq (Lu + (L + L) * (m + 1) * 2))) (.const (invSucc J))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

theorem qf_Gphi_bd {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k m : Nat) (τ t : R) :
    R.Le (norm (gedgeF S0.adm t * qmF (ofR (R.ofQ 3)) k (qfu m τ))) (R.ofQ (mq (K * qmB3 k (m + 1)))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (qc_G_le hG t) (qm_F3_bd k (m + 1) _ (argR_abs m τ))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq K)) (.const (mq (qmB3 k (m + 1))))) (e2 := .const (mq (K * qmB3 k (m + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

/-- **Joint uniform continuity of the Fubini integrand.** -/
theorem qf_uc2 {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k m M : Nat) : ∃ ω : Nat → Nat, UC2 (qfF k m) M ω :=
  ⟨_, uc2_mul (Bf := qcQB (m + 1)) (Bg := K * qmB3 k (m + 1)) (qf_uc2_cos m M)
    (uc2_mul (Bf := K) (Bg := qmB3 k (m + 1)) (uc2_of_s ((gedgeF_loc S0.adm).2 M))
      (uc2_of_t (qf_pcM (qj_locuc (-ofR (R.ofQ 3)) (R.ofQ 0) k) m M))
      (fun _ t _ _ => qc_G_le hG t) (fun τ _ _ _ => qm_F3_bd k (m + 1) _ (argR_abs m τ)))
    (fun τ t _ _ => qc_cos_bd (argR_abs m τ) (qc_zim t)) (fun τ t _ _ => qf_Gphi_bd hG k m τ t)⟩


/-! ## One unit piece -/

theorem qf_split (X I1 I3 Y : Cx) (h : Eqv I1 I3) : Eqv (X + -Y) ((X + -I1) + -(Y + -I3)) := by
  refine eqv_trans (CE.eqv [X, I1, I3, Y] (e1 := .add (.var 0) (.neg (.var 3)))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 3) (.neg (.var 2))))) (.add (.var 1) (.neg (.var 2))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (add_respects h (eqv_refl _)) (sub_self_zero _))) ?_
  exact CE.eqv [(X + -I1) + -(Y + -I3)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering)
    (fun v => by cering)

theorem qf_phi_alg (c G φ E : Cx) (h : Eqv E (c * G)) : Eqv (c * (G * φ)) (φ * E) :=
  eqv_trans (CE.eqv [c, G, φ] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 2) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)) (mul_respects (eqv_refl _) (eqv_symm h))

theorem qf_psi_alg (c G φ : Cx) : Eqv (c * (G * φ)) (G * (c * φ)) :=
  CE.eqv [c, G, φ] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem qf_diff_alg (a φ I L : Cx) (hL : Eqv a L) : Eqv (a * φ + -(φ * I)) ((L + -I) * φ) :=
  eqv_trans (add_respects (mul_respects hL (eqv_refl _)) (eqv_refl _)) (CE.eqv [L, φ, I]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 1) (.var 2)))) (e2 := .mul (.add (.var 0) (.neg (.var 2))) (.var 1))
    (fun v => by cering) (fun v => by cering))

theorem qf_one_le (T : Nat) : Q.Le 1 (mq (T + 1)) := by
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem qf_negle (T : Nat) : Q.Le (-mq (T + 1)) (mq (T + 1)) := by
  unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem qf_negle0 (T : Nat) : Q.Le (-mq (T + 1)) 0 := by
  unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; omega

theorem qf_phi_pt {k m T : Nat} {ω : Nat → Nat} (hF : UC2 (qfF k m) (T + 1) ω)
    (hc : Q.Le (Q.abs (-mq (T + 1))) (mq (T + 1))) (hd : Q.Le (Q.abs (mq (T + 1))) (mq (T + 1))) (y : R) :
    Eqv (PhiF hF hc hd y) (qmF (ofR (R.ofQ 3)) k (qfu m (clM (T + 1) y)) *
      intI (gedgeF (qAdm (qfu m (clM (T + 1) y)))) ((gedgeF_loc (qAdm (qfu m (clM (T + 1) y)))).2 (T + 1)) hc hd) :=
  eqv_trans (intI_congr (uc2_v hF y) ((locuc_cmul (qmF (ofR (R.ofQ 3)) k (qfu m (clM (T + 1) y)))
      (gedgeF_loc (qAdm (qfu m (clM (T + 1) y)))).2) (T + 1)) hc hd hc hd
      (fun t => qf_phi_alg _ _ _ _ (qs_edge_pt _ t)))
    (intI_cmul _ ((gedgeF_loc (qAdm (qfu m (clM (T + 1) y)))).2 (T + 1)) _ hc hd)

theorem qf_psi_pt {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {k m T : Nat} {ω : Nat → Nat} (hF : UC2 (qfF k m) (T + 1) ω)
    (ha : Q.Le (Q.abs 0) (mq (T + 1))) (hb : Q.Le (Q.abs 1) (mq (T + 1))) (q : Q)
    (hq1 : Q.Le (-mq (T + 1)) q) (hq2 : Q.Le q (mq (T + 1))) :
    Eqv (PsiF hF ha hb (R.ofQ q)) (qff k m (R.ofQ q)) := by
  have hv : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (T + 1))) := R.abs_ofQ_le (Q.abs_le_of_bounds hq2 hq1)
  have hUc := locuc_cmul (gedgeF S0.adm (R.ofQ q)) (qfC_loc k (R.ofQ q)).2
  have e1 : Eqv (PsiF hF ha hb (R.ofQ q))
      (intI (fun τ => gedgeF S0.adm (R.ofQ q) * qfCz k (R.ofQ q) (qfu m τ)) (qf_pcM hUc m (T + 1)) ha hb) := by
    refine intI_congr_on (uc2_t hF _) (qf_pcM hUc m (T + 1)) ha hb ha hb (by unfold Q.Le; decide) (fun τ h1 h2 => ?_)
    have hτ : R.Le (R.abs (R.ofQ τ)) (R.ofQ (mq (T + 1))) :=
      R.abs_ofQ_le (Q.abs_le_of_bounds (Q.le_trans h2 (qf_one_le T)) (Q.le_trans (qf_negle0 T) h1))
    exact eqv_trans (uc2_resp hF hτ hτ (clM_abs (T + 1) _) hv (R.eqv_refl _) (clM_fix hv)) (qf_psi_alg _ _ _)
  have e2 := intI_cmul (gedgeF S0.adm (R.ofQ q)) (qf_pcM (qfC_loc k (R.ofQ q)).2 m (T + 1)) (qf_pcM hUc m (T + 1)) ha hb
  have e3 : Eqv (intI (fun τ => qfCz k (R.ofQ q) (qfu m τ)) (qf_pcM (qfC_loc k (R.ofQ q)).2 m (T + 1)) ha hb)
      (qfp k m (R.ofQ q)) := intI_congr _ _ _ _ _ _ (fun _ => eqv_refl _)
  exact eqv_trans e1 (eqv_trans e2 (mul_respects (eqv_refl _) e3))

/-- **Fubini on one unit piece**: `∫_m^{m+1} Q(u)uᵏe^{−3u} du = ∫_ℝ G(t)p_m(t) dt`. -/
theorem qf_piece {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k m : Nat) :
    Eqv (hpiece (qmQ k) (qmQ_locuc hG k) m) (LInt (qff k m) (qff_loc hG k m).2 (tdecay_m (qf_tpb hG k) m)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 8 * qmB3 k (m + 1) + 4) fun J => ?_)
  obtain ⟨T, hT⟩ : ∃ T, T = dμ (2 * (qcQB (m + 1) * K)) 0 J + dμ (2 * (K * (2 * qfKc k))) 0 J := ⟨_, rfl⟩
  have hT1 : dμ (2 * (qcQB (m + 1) * K)) 0 J ≤ T := by rw [hT]; exact Nat.le_add_right _ _
  have hT2 : dμ (2 * (K * (2 * qfKc k))) 0 J ≤ T := by rw [hT]; exact Nat.le_add_left _ _
  obtain ⟨ω, hF⟩ := qf_uc2 hG k m (T + 1)
  have q1M : Q.Le (Q.abs 1) (mq (T + 1)) := Q.le_trans q_abs1 (mq_le_of (Nat.le_add_left 1 T))
  have ha := zero_abs_le (T + 1)
  have hc := negmq_abs_le (T + 1)
  have hd := mq_abs_le (T + 1)
  have fub := fubini_rect hF ha q1M hc hd
  have eH : Eqv (hpiece (qmQ k) (qmQ_locuc hG k) m)
      (intI (fun τ => qmQ k (qfu m τ)) (qf_pcM (qmQ_locuc hG k) m (T + 1)) ha q1M) :=
    intI_congr _ _ _ _ _ _ (fun _ => eqv_refl _)
  have hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (T + 1))) → R.Le (norm (qmQ k (qfu m y) + -PhiF hF hc hd y))
      (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc J * mq (qmB3 k (m + 1)))) := by
    intro y hy
    refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (qf_phi_pt hF hc hd y)))) ?_
    have ey : R.Eqv (qfu m (clM (T + 1) y)) (qfu m y) :=
      R.add_respects (R.eqv_refl _) (R.clampQ_respects _ _ (clM_fix hy))
    have hu' : R.Le (R.abs (qfu m (clM (T + 1) y))) (R.ofQ (mq (m + 1))) := argR_abs m _
    have eQ : Eqv (qmQ k (qfu m y)) (gWArith (qAdm (qfu m (clM (T + 1) y))) * qmF (ofR (R.ofQ 3)) k (qfu m (clM (T + 1) y))) :=
      locuc_respects (qmQ_locuc hG k) (R.eqv_symm ey)
    refine R.le_of_eqv_of_le (norm_respects (add_respects eQ (eqv_refl _))) ?_
    generalize qfu m (clM (T + 1) y) = u' at hu' ⊢
    have eL := qcQ_eq hG hu'
    have tr := LInt_trunc (gedgeF_loc (qAdm u')).2 (qc_dec hG hu') J T hT1
    refine R.le_of_eqv_of_le (norm_respects (qf_diff_alg _ _ _ _ eL)) (R.le_trans (norm_mul_le _ _)
      (R.le_trans (rmul_le2 tr (qm_F3_bd k (m + 1) _ hu') (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
        (norm_nonneg _)) (R.le_of_eqv (fq_mul _ _))))
  have hc0 : Q.Le 0 (ofInt ((4 : Nat) : Int) * invSucc J * mq (qmB3 k (m + 1))) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (ofInt_nonneg _)
  have E1 := intI_close (qf_pcM (qmQ_locuc hG k) m (T + 1)) (PhiF_uci hF hc hd) ha q1M hc0 hB
  have E3 : Eqv (intI (PsiF hF ha q1M) (PsiF_uci hF ha q1M) hc hd) (intI (qff k m) ((qff_loc hG k m).2 (T + 1)) hc hd) :=
    intI_congr_on _ _ hc hd hc hd (qf_negle T) (fun q h1 h2 => qf_psi_pt hG hF ha q1M q h1 h2)
  have tr2 := LInt_trunc (qff_loc hG k m).2 (tdecay_m (qf_tpb hG k) m) J T hT2
  have sp := qf_split (hpiece (qmQ k) (qmQ_locuc hG k) m) (intI (PhiF hF hc hd) (PhiF_uci hF hc hd) ha q1M)
    (intI (qff k m) ((qff_loc hG k m).2 (T + 1)) hc hd)
    (LInt (qff k m) (qff_loc hG k m).2 (tdecay_m (qf_tpb hG k) m)) (eqv_trans fub E3)
  refine R.le_of_eqv_of_le (norm_respects sp) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (norm_respects (add_respects eH (eqv_refl _))) E1) (R.le_of_eqv_of_le (norm_neg _) tr2))
    (R.le_of_eqv ?_)))
  generalize qmB3 k (m + 1) = B
  exact RE.eqv [] (e1 := .add (.const (ofInt ((4 : Nat) : Int) * invSucc J * mq B * Q.abs (1 - 0) +
      ofInt ((4 : Nat) : Int) * invSucc J * mq B * Q.abs (1 - 0))) (.const (ofInt ((4 : Nat) : Int) * invSucc J)))
    (e2 := .add (.const 0) (.const (ofInt ((8 * B + 4 : Nat) : Int) * invSucc J))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (Q.abs (1 - 0)).num = 1 from rfl,
        show (Q.abs (1 - 0)).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; iring

/-- The sum of the pieces at `t`: `Σ_m f_m(t) = G(t)P_k(z_t)`. -/
theorem qf_tsum_pt {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) (t : R) :
    Eqv (tsumF (fun m t => qff k m t) (qf_tpb hG k) t) (gedgeF S0.adm t * qmP (qc_zim t) k) :=
  eqv_trans (dLim_cmul (gedgeF S0.adm t) (hpiece_bound (qfC_loc k t).2 (qm_cos_rdecay (qc_zim t) k))
    (tpb_dbound (qf_tpb hG k) t)) (mul_respects (eqv_refl _)
      (qm_cos_int (qc_zim t) k (qfC_loc k t).2 (qm_cos_rdecay (qc_zim t) k)))

/-- **Fubini for the moments**: `∫₀^∞ Q(u)uᵏe^{−3u} du = ∫_ℝ G(t)P_k(z_t) dt` (any data on the right). -/
theorem qf_fub {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) {ω : Nat → Nat → Nat} {K' : Nat}
    (hU : LocUC (fun t => gedgeF S0.adm t * qmP (qc_zim t) k) ω)
    (hD : TDecay (fun t => gedgeF S0.adm t * qmP (qc_zim t) k) K') :
    Eqv (HInt (qmQ k) (qmQ_locuc hG k) (qmQ_rdecay hG k)) (LInt _ hU hD) := by
  have hP := qf_tpb hG k
  have hUf : ∀ m, LocUC (fun t => qff k m t) ((qff_loc hG k m).1) := fun m => (qff_loc hG k m).2
  have e1 : Eqv (HInt (qmQ k) (qmQ_locuc hG k) (qmQ_rdecay hG k))
      (dLim (fun m => LInt (fun t => qff k m t) (hUf m) (tdecay_m hP m)) (lint_dbound hUf hP)) :=
    dLim_congr _ _ (fun m => qf_piece hG k m)
  have e2 := LInt_tsum hUf hP
  have e3 := LInt_congr (locuc_tsum hUf hP) (tdecay_tsum hP) hU hD (qf_tsum_pt hG k)
  exact eqv_trans e1 (eqv_trans (eqv_symm e2) e3)

end Cx

end TDLean.Constructive
