/-
  TDLean.Constructive.CxQShiftC -- **W1103: uniform decay and local uniform continuity of `u ↦ Q(u)`**
  (move 16, option B, step 2, W-a).

  `Q(u) = gWArith (qAdm u) = ∫ cos(u z_t)·G(t) dt` (W1102). For `|u| ≤ A`:
  * `Cx.qc_cos_bd`: `‖cos(u z)‖ ≤ 4e^{A}` on `|Im z| ≤ 1` (`Cx.qcQB A`, uniform in `u`);
  * **`Cx.qc_dec`**: the edge integrand of `qAdm u` decays with the constant `qcQB A · K_G`, uniform in `|u| ≤ A`
    (`K_G` the decay constant of `G = gedgeF S0.adm`), and `Cx.qcQ_eq`: `Q(u)` is the line integral with these data;
  * `Cx.qc_cos_lip`: `‖cos(x z) − cos(y z)‖ ≤ L·|x − y|` for `|x|, |y| ≤ A`, `|Im z| ≤ 1`, `‖z‖ ≤ Z`
    (`exp_sub_le`);
  * **`Cx.qsQ_locuc : LocUC (fun u => gWArith (qAdm u)) qcω`**: an explicit modulus of local uniform continuity
    (truncation `LInt_trunc` with the uniform decay, then `intI_close` on `[−(N+1), N+1]`);
  * `Cx.qsQ_norm`: `‖Q(u)‖ ≤ 8·qcQB A·K_G` for `|u| ≤ A`.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftR
import TDLean.Constructive.CxGaussReal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Constants -/

-- The lemmas take any `K` with `TDecay (gedgeF S0.adm) K`; the closed instance is `(gedgeF_dec S0.adm).1`, which must
-- stay out of unification against unfolded Nat arithmetic (kernel deep recursion otherwise).

/-- `4e^{A}`: the bound of `cos(u z)` for `|u| ≤ A`, `|Im z| ≤ 1`. -/
abbrev qcQB (A : Nat) : Nat := 1 * (2 * spEB A + 2 * spEB A)

theorem qc_mm (p q : Nat) (x : R) : R.Eqv (R.ofQ (mq p) * (R.ofQ (mq q) * x)) (R.ofQ (mq (p * q)) * x) :=
  RE.eqv [x] (e1 := .mul (.const (mq p)) (.mul (.const (mq q)) (.var 0))) (e2 := .mul (.const (mq (p * q))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem qc_uy {u y : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) (hy : R.Le (R.abs y) (R.ofQ (mq 1))) :
    R.Le (R.abs (u * y)) (R.ofQ (mq A)) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 hu hy (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.const (mq 1))) (e2 := .const (mq A)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

/-- **`‖cos(u z)‖ ≤ 4e^{A}`** for `|u| ≤ A`, `|Im z| ≤ 1`. -/
theorem qc_cos_bd {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) {z : Cx}
    (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) : R.Le (norm (qsCos u z)) (R.ofQ (mq (qcQB A))) := by
  have hb := qc_uy hu hy
  have h1 : R.Le (cIm u * z).re (R.ofQ (mq A)) :=
    R.le_trans (R.le_of_eqv (qs_re_pos u z)) (R.le_trans (R.neg_le_abs _) hb)
  have h2 : R.Le (-cIm u * z).re (R.ofQ (mq A)) :=
    R.le_trans (R.le_of_eqv (qs_re_neg u z)) (R.le_trans (R.le_abs_self' _) hb)
  have e1 : R.Le (norm (paE (cIm u) z)) (R.ofQ (mq (2 * spEB A))) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_respects (paE_eqv _ _))) (qs_exp_bd h1)
  have e2 : R.Le (norm (paE (-cIm u) z)) (R.ofQ (mq (2 * spEB A))) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_respects (paE_eqv _ _))) (qs_exp_bd h2)
  exact bd_mul (spq_bd (invSucc 1)) (bd_add e1 e2)

theorem qc_zim (t : R) : R.Le (R.abs (qsZ t).im) (R.ofQ (mq 1)) :=
  R.le_of_eqv (R.eqv_trans (R.abs_respects (qr_z_im t))
    (RE.eqv [] (e1 := .abs (.const (-1))) (e2 := .const (mq 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))

/-! ## Uniform decay -/

/-- **The edge integrand of `qAdm u` decays uniformly in `|u| ≤ A`.** -/
theorem qc_dec {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    TDecay (gedgeF (qAdm u)) (qcQB A * K) := fun n t ht =>
  R.le_of_eqv_of_le (norm_respects (qs_edge_pt u t)) (R.le_trans (norm_mul_le_of (qc_cos_bd hu (qc_zim t)))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hG n t ht))
      (R.le_of_eqv (qc_mm _ _ _))))

/-- `Q(u)` is the line integral with the uniform data. -/
theorem qcQ_eq {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    Eqv (gWArith (qAdm u)) (LInt (gedgeF (qAdm u)) (gedgeF_loc (qAdm u)).2 (qc_dec hG hu)) :=
  eqv_trans (eqv_symm (gedgeF_int _)) (LInt_congr _ _ _ _ (fun t => eqv_refl _))

/-! ## `cos(x z) − cos(y z)` -/

theorem qc_cIm_norm (v : R) : R.Le (norm (cIm v)) (R.abs v) := by
  show R.Le (R.abs (cIm v).re + R.abs (cIm v).im) (R.abs v)
  have h1 : R.Eqv (cIm v).re (R.ofQ 0) :=
    RE.eqv [v] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0)
      fun w => by qrc
  have h2 : R.Eqv (cIm v).im v :=
    RE.eqv [v] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0) fun w => by qrc
  have h0 : R.Eqv (R.abs (R.ofQ 0)) (R.ofQ 0) :=
    RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun w => by simp only [RE.ev]; unfold Q.Eqv; decide
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects h1) h0) (R.abs_respects h2)) ?_)
  exact RE.eqv [R.abs v] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun w => by qrc

theorem qc_ofR_sub (x y : R) : Eqv (ofR (x + -y)) (ofR x + -ofR y) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun w => by
    simp only [RE.ev]; unfold Q.Eqv; decide⟩

theorem qc_dexp_norm (x y : R) (z : Cx) :
    R.Le (norm (cIm x * z + -(cIm y * z))) (R.abs (x + -y) * norm z) := by
  have e : Eqv (cIm x * z + -(cIm y * z)) (cIm (x + -y) * z) :=
    eqv_trans (CE.eqv [cI, ofR x, ofR y, z] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3))
        (.neg (.mul (.mul (.var 0) (.var 2)) (.var 3))))
      (e2 := .mul (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.var 3)) (fun v => by cering) (fun v => by cering))
      (mul_respects (mul_respects (eqv_refl _) (eqv_symm (qc_ofR_sub x y))) (eqv_refl _))
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _)
    (R.mul_le_mul_nonneg (qc_cIm_norm _) (norm_nonneg _)))

theorem qc_neg_diff (a b z : Cx) : Eqv (-a * z + -(-b * z)) (-(a * z + -(b * z))) :=
  CE.eqv [a, b, z] (e1 := .add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 2))))
    (e2 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))) (fun v => by cering) (fun v => by cering)

/-- `2e^{A}(1 + W e^{W})`. -/
abbrev qcE (A W : Nat) : Nat := 2 * spEB A * (1 + W * eB W)

theorem qc_expd (a b : Cx) {A W : Nat} (hw : R.Le (norm (a + -b)) (R.ofQ (mq W))) (hb : R.Le b.re (R.ofQ (mq A))) :
    R.Le (norm (exp a + -exp b)) (R.ofQ (mq (qcE A W)) * norm (a + -b)) :=
  R.le_trans (exp_sub_le a b hw) (R.le_trans (R.mul_le_mul_nonneg (qs_exp_bd hb)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.le_of_eqv (qc_mm _ _ _)))

theorem qc_pa_diff (a b z : Cx) : Eqv (paE a z + -paE b z) (exp (a * z) + -exp (b * z)) :=
  add_respects (eqv_symm (paE_eqv _ _)) (neg_respects (eqv_symm (paE_eqv _ _)))

theorem qc_cos_alg (h P1 P2 N1 N2 : Cx) :
    Eqv (h * (P1 + N1) + -(h * (P2 + N2))) (h * ((P1 + -P2) + (N1 + -N2))) :=
  CE.eqv [h, P1, P2, N1, N2]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.var 3))) (.neg (.mul (.var 0) (.add (.var 2) (.var 4)))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 3) (.neg (.var 4)))))
    (fun v => by cering) (fun v => by cering)

/-- `W = 2AZ`, the bound of `‖(x − y) i z‖`. -/
abbrev qcW (A Z : Nat) : Nat := 2 * A * Z

/-- The Lipschitz constant of `u ↦ cos(u z)` on `|u| ≤ A`, `‖z‖ ≤ Z`. -/
abbrev qcLc (A Z : Nat) : Nat := (qcE A (qcW A Z) + qcE A (qcW A Z)) * Z

/-- **`‖cos(x z) − cos(y z)‖ ≤ L·|x − y|`.** -/
theorem qc_cos_lip {x y : R} {A Z : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hy : R.Le (R.abs y) (R.ofQ (mq A)))
    {z : Cx} (hz : R.Le (R.abs z.im) (R.ofQ (mq 1))) (hZ : R.Le (norm z) (R.ofQ (mq Z))) :
    R.Le (norm (qsCos x z + -qsCos y z)) (R.ofQ (mq (qcLc A Z)) * R.abs (x + -y)) := by
  have hd := qc_dexp_norm x y z
  have hxy : R.Le (R.abs (x + -y)) (R.ofQ (mq (2 * A))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_of_eqv_of_le (R.abs_neg_eqv _) hy))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq A)) (.const (mq A))) (e2 := .const (mq (2 * A))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)))
  have hdz : R.Le (R.abs (x + -y) * norm z) (R.abs (x + -y) * R.ofQ (mq Z)) :=
    R.mul_le_mul_left' (R.abs_nonneg _) hZ
  have hw : R.Le (norm (cIm x * z + -(cIm y * z))) (R.ofQ (mq (qcW A Z))) :=
    R.le_trans hd (R.le_trans (rmul_le2 hxy hZ (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * A))) (.const (mq Z))) (e2 := .const (mq (2 * A * Z)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))
  have en := qc_neg_diff (cIm x) (cIm y) z
  have hw' : R.Le (norm (-cIm x * z + -(-cIm y * z))) (R.ofQ (mq (qcW A Z))) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects en) (norm_neg _)) hw
  have hd' : R.Le (norm (-cIm x * z + -(-cIm y * z))) (R.abs (x + -y) * norm z) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects en) (norm_neg _)) hd
  have hb1 : R.Le (cIm y * z).re (R.ofQ (mq A)) :=
    R.le_trans (R.le_of_eqv (qs_re_pos y z)) (R.le_trans (R.neg_le_abs _) (qc_uy hy hz))
  have hb2 : R.Le (-cIm y * z).re (R.ofQ (mq A)) :=
    R.le_trans (R.le_of_eqv (qs_re_neg y z)) (R.le_trans (R.le_abs_self' _) (qc_uy hy hz))
  have e1 : R.Le (norm (paE (cIm x) z + -paE (cIm y) z)) (R.ofQ (mq (qcE A (qcW A Z))) * (R.abs (x + -y) * R.ofQ (mq Z))) :=
    R.le_of_eqv_of_le (norm_respects (qc_pa_diff _ _ _)) (R.le_trans (qc_expd _ _ hw hb1)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hd hdz)))
  have e2 : R.Le (norm (paE (-cIm x) z + -paE (-cIm y) z)) (R.ofQ (mq (qcE A (qcW A Z))) * (R.abs (x + -y) * R.ofQ (mq Z))) :=
    R.le_of_eqv_of_le (norm_respects (qc_pa_diff _ _ _)) (R.le_trans (qc_expd _ _ hw' hb2)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hd' hdz)))
  refine R.le_of_eqv_of_le (norm_respects (qc_cos_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of (spq_bd (invSucc 1)))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (norm_add_le _ _) (R.add_le_add e1 e2)))
      (R.le_of_eqv ?_)))
  generalize R.abs (x + -y) = d
  exact RE.eqv [d] (e1 := .mul (.const (mq 1)) (.add (.mul (.const (mq (qcE A (qcW A Z)))) (.mul (.var 0) (.const (mq Z))))
      (.mul (.const (mq (qcE A (qcW A Z)))) (.mul (.var 0) (.const (mq Z))))))
    (e2 := .mul (.const (mq ((qcE A (qcW A Z) + qcE A (qcW A Z)) * Z))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = w; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add, Int.natCast_mul]; push_cast; iring

/-- `‖z_t‖ ≤ 2(N+1) + 1` for `|t| ≤ N+1`. -/
theorem qc_znorm {t : R} {N : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq (N + 1)))) :
    R.Le (norm (qsZ t)) (R.ofQ (mq (2 * (N + 1) + 1))) := by
  show R.Le (R.abs (qsZ t).re + R.abs (qsZ t).im) _
  have hre : R.Eqv (qsZ t).re (R.ofQ (mq 2) * t) :=
    RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.const (invSucc 3 + invSucc 1))) (.neg (.mul (.const (-mq 2)) (.var 0))))
      (.const 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  have h2 : R.Eqv (R.abs (R.ofQ (mq 2))) (R.ofQ (mq 2)) :=
    RE.eqv [] (e1 := .abs (.const (mq 2))) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide
  have h3 : R.Le (R.abs (qsZ t).re) (R.ofQ (mq 2) * R.ofQ (mq (N + 1))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects hre) (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects h2 (R.eqv_refl _))))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ht)
  refine R.le_trans (R.add_le_add h3 (qc_zim t)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (mq (N + 1)))) (.const (mq 1)))
    (e2 := .const (mq (2 * (N + 1) + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-! ## Local uniform continuity -/

/-- The truncation index for accuracy `1/(9k+9)`. -/
abbrev qcN (K A k : Nat) : Nat := dμ (2 * (qcQB A * K)) 0 (9 * k + 8)

/-- The Lipschitz constant of the integrand on `[−(N+1), N+1]`. -/
abbrev qcL (K A N : Nat) : Nat := qcLc A (2 * (N + 1) + 1) * K

/-- **The modulus of `u ↦ Q(u)`.** -/
abbrev qcω (K A k : Nat) : Nat := 4 * (qcN K A k + 1) * qcL K A (qcN K A k) * (9 * k + 8 + 1)

theorem qc_edge_diff (x y t : R) :
    Eqv (gedgeF (qAdm x) t + -gedgeF (qAdm y) t) ((qsCos x (qsZ t) + -qsCos y (qsZ t)) * gedgeF S0.adm t) :=
  eqv_trans (add_respects (qs_edge_pt x t) (neg_respects (qs_edge_pt y t)))
    (CE.eqv [qsCos x (qsZ t), qsCos y (qsZ t), gedgeF S0.adm t]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering))

theorem qc_m1 (x : R) : R.Eqv (x * R.ofQ 1) x :=
  RE.eqv [x] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc

theorem qc_G_le {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (t : R) : R.Le (norm (gedgeF S0.adm t)) (R.ofQ (mq K)) :=
  R.le_trans (hG 0 t (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 0)) (e2 := .const 0)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.abs_nonneg t)))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (qc_m1 _)))

theorem qc_hB {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {x y : R} {A N P : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hy : R.Le (R.abs y) (R.ofQ (mq A)))
    (hxy : R.Le (R.abs (x + -y)) (R.ofQ (invSucc P))) (t : R) (ht : R.Le (R.abs t) (R.ofQ (mq (N + 1)))) :
    R.Le (norm (gedgeF (qAdm x) t + -gedgeF (qAdm y) t)) (R.ofQ (mq (qcL K A N) * invSucc P)) := by
  have hc := qc_cos_lip hx hy (qc_zim t) (qc_znorm ht)
  refine R.le_of_eqv_of_le (norm_respects (qc_edge_diff x y t)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (R.le_trans hc (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hxy)) (qc_G_le hG t)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq (qcLc A (2 * (N + 1) + 1)))) (.const (invSucc P))) (.const (mq K)))
    (e2 := .const (mq (qcLc A (2 * (N + 1) + 1) * K) * invSucc P)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem qc_final (k : Nat) :
    R.Eqv (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc (9 * k + 8)) + (R.ofQ (invSucc (9 * k + 8)) +
      R.ofQ (ofInt ((4 : Nat) : Int) * invSucc (9 * k + 8)))) (R.ofQ (invSucc k)) :=
  RE.eqv [] (e1 := .add (.const (ofInt ((4 : Nat) : Int) * invSucc (9 * k + 8))) (.add (.const (invSucc (9 * k + 8)))
      (.const (ofInt ((4 : Nat) : Int) * invSucc (9 * k + 8))))) (e2 := .const (invSucc k)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **`u ↦ Q(u)` is locally uniformly continuous with the explicit modulus `qcω`.** -/
theorem qsQ_locuc' {K : Nat} (hG : TDecay (gedgeF S0.adm) K) : LocUC (fun u => gWArith (qAdm u)) (qcω K) := by
  intro A k x y hx hy hxy
  obtain ⟨N, hN⟩ : ∃ N, N = qcN K A k := ⟨_, rfl⟩
  have tb1 := LInt_trunc (gedgeF_loc (qAdm x)).2 (qc_dec hG hx) (9 * k + 8) N (by rw [hN])
  have tb2 := LInt_trunc (gedgeF_loc (qAdm y)).2 (qc_dec hG hy) (9 * k + 8) N (by rw [hN])
  have hxy' : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (4 * (N + 1) * qcL K A N * (9 * k + 8 + 1)))) := by
    rw [hN]; exact hxy
  have mid := intI_close ((gedgeF_loc (qAdm x)).2 (N + 1)) ((gedgeF_loc (qAdm y)).2 (N + 1)) (negmq_abs_le (N + 1))
    (mq_abs_le (N + 1)) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (qc_hB hG hx hy hxy')
  have hm := R.le_trans mid (R.ofQ_le (gr_q N (qcL K A N) (9 * k + 8)))
  show R.Le (norm (gWArith (qAdm x) + -gWArith (qAdm y))) _
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (qcQ_eq hG hx) (neg_respects (qcQ_eq hG hy)))
    (gr_split3 _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add tb1 (R.le_trans (norm_add_le _ _)
      (R.add_le_add hm (R.le_of_eqv_of_le (norm_neg _) tb2)))) (R.le_of_eqv (qc_final k))))

/-- **`u ↦ Q(u)` is locally uniformly continuous**, modulus `qcω K_G`. -/
theorem qsQ_locuc : LocUC (fun u => gWArith (qAdm u)) (qcω (gedgeF_dec S0.adm).1) :=
  qsQ_locuc' (gedgeF_dec S0.adm).2

/-! ## A size bound -/

/-- **`‖Q(u)‖ ≤ 8·qcQB A·K_G`** for `|u| ≤ A`. -/
theorem qsQ_norm {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (gWArith (qAdm u))) (R.ofQ (mq (qcQB A * K)) * R.ofQ (mq 4) + R.ofQ (mq (qcQB A * K)) * R.ofQ (mq 4)) := by
  have hD := qc_dec hG hu
  have hU := (gedgeF_loc (qAdm u)).2
  have h1 := HInt_le hU (rdecay_of hD) (R.ofQ_le (ofInt_nonneg _)) (fun n t ht => hD n t (R.le_trans ht (R.le_abs_self' t)))
  have h2 := HInt_le (locuc_neg hU) (rdecay_neg hD) (R.ofQ_le (ofInt_nonneg _))
    (fun n t ht => hD n (-t) (R.le_trans ht (R.le_trans (R.le_abs_self' t) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv t))))))
  exact R.le_of_eqv_of_le (norm_respects (qcQ_eq hG hu)) (R.le_trans (norm_add_le _ _) (R.add_le_add h1 h2))

end Cx

end TDLean.Constructive
