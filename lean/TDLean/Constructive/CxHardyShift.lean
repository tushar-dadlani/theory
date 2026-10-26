/-
  TDLean.Constructive.CxHardyShift -- **G3 (Hardy): moving `∫ H(x)e^{itx/2} dx` up to height `y`**.

  For real `t`, `F_t(z) = H(z)e^{itz/2}` is holomorphic on the strip box; by `Cx.rect_cauchy` on
  `[−(U+1), U+1] × [0, y]`, the integrals along the top and the bottom differ by the vertical sides, which are
  `O(e^{−(U+1)/4})` by `Cx.HT_decay` and evenness (`Cx.hshift_rect`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `it/2`. -/
abbrev cHt (t : R) : Cx := ⟨R.ofQ 0, R.ofQ (invSucc 1) * t⟩

/-- `e^{itz/2}`. -/
abbrev eHt (t : R) (z : Cx) : Cx := exp (cHt t * z)

theorem cHt_norm {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T))) : R.Le (norm (cHt t)) (R.ofQ (mq T)) := by
  change R.Le (R.abs (R.ofQ 0) + R.abs (R.ofQ (invSucc 1) * t)) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
    (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))) (R.abs_nonneg _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) ht) (R.le_refl _))))) (R.le_of_eqv_of_le
        (b := R.ofQ (invSucc 1 * mq T)) ?_ ?_)
  · exact RE.eqv [] (e1 := .add (.const 0) (.mul (.const (invSucc 1)) (.const (mq T)))) (e2 := .const (invSucc 1 * mq T))
      fun v => by simp only [RE.ev]; qeq
  · exact R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)

theorem sbox_norm2 (A : Nat) {y0 : Q} (hy : Q.Le y0 2) {u : Cx} (hu : sBox A y0 u) : R.Le (norm u) (R.ofQ (mq (A + 2))) := by
  have hre : R.Le (R.abs u.re) (R.ofQ (mq A)) := R.abs_le_of_both hu.1.2 (R.le_trans (R.neg_le_neg hu.1.1)
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq A)))) (e2 := .const (mq A)) fun v => by simp only [RE.ev]; qeq)))
  have him : R.Le (R.abs u.im) (R.ofQ 2) := R.abs_le_of_both (R.le_trans hu.2.2 (R.ofQ_le hy)) (R.le_trans (R.neg_le_neg hu.2.1)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-y0))) (e2 := .const y0) fun v => by simp only [RE.ev]; qeq))
      (R.ofQ_le hy)))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq A)) (.const 2))
    (e2 := .const (mq (A + 2))) fun v => by simp only [RE.ev]; qeq))

theorem eHt_resp (t : R) {u v : Cx} (h : Eqv u v) : Eqv (eHt t u) (eHt t v) := exp_respects (mul_respects (eqv_refl _) h)

theorem eHt_bd (A : Nat) {y0 : Q} (hy : Q.Le y0 2) {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T))) {u : Cx}
    (hu : sBox A y0 u) : R.Le (norm (eHt t u)) (R.ofQ (mq (2 * eB (T * (A + 2))))) :=
  norm_exp_ball (bd_mul (cHt_norm ht) (sbox_norm2 A hy hu))

theorem eHt_hasDeriv (A : Nat) {y0 : Q} (hy : Q.Le y0 2) {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T))) :
    ∃ ω, HasDerivOnD (sBox A y0) (fun z _ => eHt t z) (fun z _ => eHt t z * (cHt t * ofR (R.ofQ 1))) ω :=
  ⟨_, compD (E := fun z => R.Le (norm z) (R.ofQ (mq (T * (A + 2))))) (fun e h => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) h)
    (exp_hasDerivOnD (T * (A + 2))) (fun e => exp_respects e)
    (K := fun z _ => cHt t * z) (GK := fun _ _ => cHt t * ofR (R.ofQ 1))
    (cmulD (id_hasDerivOnD (sBox A y0)) _ (cHt_norm ht)) (fun z hz => bd_mul (cHt_norm ht) (sbox_norm2 A hy hz))
    (B := 2 * eB (T * (A + 2)) + T * 1)
    (fun z hz => R.le_trans (norm_exp_ball (bd_mul (cHt_norm ht) (sbox_norm2 A hy hz))) (R.ofQ_le (mq_le_of (Nat.le_add_right _ _))))
    (fun z hz => R.le_trans (bd_mul (cHt_norm ht) te_one) (R.ofQ_le (mq_le_of (Nat.le_add_left _ _))))⟩

section FBox
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T)))

abbrev bHT (A C0 : Nat) : Nat := 1 * (2 * eB (A + 2)) + 2 * eB (A + 2) * bPs A C0

include hy in
theorem HT_bd {u : Cx} (hu : sBox A y0 u) : R.Le (norm (HT A hy0 hcos u)) (R.ofQ (mq (bHT A C0))) :=
  bd_add (bd_mul half_bd (eq4_bd A hy (sBox_neg A hu))) (bd_neg (bd_mul (eq4_bd A hy hu) (psiT_bd A hy0 hcos u)))

/-- **`F_t(z) = H(z)e^{itz/2}`.** -/
abbrev FHt (t : R) (z : Cx) : Cx := HT A hy0 hcos z * eHt t z

abbrev FHt' (t : R) (z : Cx) : Cx :=
  HT' A hy0 hcos z * eHt t z + HT A hy0 hcos z * (eHt t z * (cHt t * ofR (R.ofQ 1)))

theorem FHt_resp {u v : Cx} (h : Eqv u v) : Eqv (FHt A hy0 hcos t u) (FHt A hy0 hcos t v) :=
  mul_respects (HT_resp A hy0 hcos h) (eHt_resp t h)

abbrev bFH' (A C0 T : Nat) : Nat :=
  bHT' A C0 * (2 * eB (T * (A + 2))) + bHT A C0 * (2 * eB (T * (A + 2)) * (T * 1))

include hy ht in
theorem FHt'_bd {u : Cx} (hu : sBox A y0 u) : R.Le (norm (FHt' A hy0 hcos t u)) (R.ofQ (mq (bFH' A C0 T))) :=
  bd_add (bd_mul (HT'_bd A hy0 hcos hy hu) (eHt_bd A hy ht hu))
    (bd_mul (HT_bd A hy0 hcos hy hu) (bd_mul (eHt_bd A hy ht hu) (bd_mul (cHt_norm ht) te_one)))

include hy ht in
theorem FHt_hasDeriv : ∃ ω, HasDerivOnD (sBox A y0) (fun z _ => FHt A hy0 hcos t z) (fun z _ => FHt' A hy0 hcos t z) ω := by
  obtain ⟨ω1, h1⟩ := HT_hasDeriv A hy0 hcos hy
  obtain ⟨ω2, h2⟩ := eHt_hasDeriv A hy ht
  exact ⟨_, mulD h1 h2 (fun z hz => HT_bd A hy0 hcos hy hz) (fun z hz => HT'_bd A hy0 hcos hy hz)
    (fun z hz => eHt_bd A hy ht hz) (fun z hz => bd_mul (eHt_bd A hy ht hz) (bd_mul (cHt_norm ht) te_one))⟩

end FBox

/-! ### The rectangle `[−(U+1), U+1] × [0, y]` -/

theorem rHk_lt (U : Nat) : Q.Lt (-(mq (U + 1))) (mq (U + 1)) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

/-- The rectangle. -/
def rHk (U : Nat) (y : Q) (hy : Q.Lt 0 y) : Rct := ⟨-(mq (U + 1)), mq (U + 1), 0, y, rHk_lt U, hy⟩

theorem rHk_bd (U : Nat) {y : Q} (hy : Q.Lt 0 y) {Yb : Nat} (hyB : Q.Le y (mq Yb)) : (rHk U y hy).Bd (U + 1 + Yb) :=
  ⟨Q.le_trans (negmq_abs_le (U + 1)) (ofInt_le (Int.ofNat_le.2 (by omega))),
   Q.le_trans (mq_abs_le (U + 1)) (ofInt_le (Int.ofNat_le.2 (by omega))),
   zero_abs_le _,
   Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt hy))) (Q.le_trans hyB (ofInt_le (Int.ofNat_le.2 (by omega))))⟩

theorem rHk_q1 {A U : Nat} (hU : U + 1 ≤ A) : Q.Le (-(mq A)) (-(mq (U + 1))) := by
  unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem rHk_q2 {A U : Nat} (hU : U + 1 ≤ A) : Q.Le (mq (U + 1)) (mq A) := by
  unfold Q.Le mq ofInt; push_cast; omega

theorem rHk_box {A U : Nat} (hU : U + 1 ≤ A) {y y0 : Q} (hy0 : Q.Le 0 y0) (hy : Q.Lt 0 y) (hyy : Q.Le y y0) {z : Cx}
    (hz : (rHk U y hy).In z) : sBox A y0 z :=
  ⟨⟨R.le_trans (R.ofQ_le (rHk_q1 hU)) hz.1.1, R.le_trans hz.1.2 (R.ofQ_le (rHk_q2 hU))⟩,
   ⟨R.le_trans (R.ofQ_le (qneg_nonpos hy0)) hz.2.1,
    R.le_trans hz.2.2 (R.ofQ_le hyy)⟩⟩

section Rect
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T)))

include hy ht in
theorem FHt_ucs : ∃ ω, UCS (sBox A y0) (FHt A hy0 hcos t) ω := by
  obtain ⟨ω, hD⟩ := FHt_hasDeriv A hy0 hcos hy ht
  exact ⟨_, fun k z w hz hw h => uc_of_deriv (fun e h => sBox_resp e h) hD (fun z hz => FHt'_bd A hy0 hcos hy ht hz)
    (fun e => FHt_resp A hy0 hcos e) k z w hz hw h⟩

include hy ht in
/-- **Cauchy for `F_t`**: top minus bottom equals the right side minus the left side. -/
theorem hshift_id {U : Nat} (hU : U + 1 ≤ A) {y : Q} (hyp : Q.Lt 0 y) (hyy : Q.Le y y0) {M : Nat} (hM1 : 1 ≤ M)
    (hM : (rHk U y hyp).Bd M) {ω : Nat → Nat} (hF : UCS (rHk U y hyp).In (FHt A hy0 hcos t) ω) :
    Eqv (intI (fun s => FHt A hy0 hcos t (hp y (-(mq (U + 1))) (mq (U + 1)) s))
          (hp_uci hF (Q.le_of_lt (rHk U y hyp).hy) (Q.le_refl _) M) hM.x1 hM.x2 +
        -intI (fun s => FHt A hy0 hcos t (hp 0 (-(mq (U + 1))) (mq (U + 1)) s))
          (hp_uci hF (Q.le_refl _) (Q.le_of_lt (rHk U y hyp).hy) M) hM.x1 hM.x2)
      (intI (fun s => FHt A hy0 hcos t (vp (mq (U + 1)) 0 y s) * cI) (vp_uci hF (Q.le_of_lt (rHk U y hyp).hx) (Q.le_refl _) M)
          hM.y1 hM.y2 +
        -intI (fun s => FHt A hy0 hcos t (vp (-(mq (U + 1))) 0 y s) * cI)
          (vp_uci hF (Q.le_refl _) (Q.le_of_lt (rHk U y hyp).hx) M) hM.y1 hM.y2) := by
  obtain ⟨ωd, hD⟩ := FHt_hasDeriv A hy0 hcos hy ht
  have hD' : HasDerivOnD (rHk U y hyp).In (fun z _ => FHt A hy0 hcos t z) (fun z _ => FHt' A hy0 hcos t z) ωd :=
    fun k z h hz hzh hh => hD k z h (rHk_box hU hy0 hyp hyy hz) (rHk_box hU hy0 hyp hyy hzh) hh
  exact rint_side_alg _ _ _ _ (rect_cauchy (fun e => FHt_resp A hy0 hcos e) hF hD' hM1 (rHk U y hyp) (fun _ h => h) hM)

end Rect

/-! ### The vertical sides -/

theorem eHt_bd2 {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T))) {z : Cx} (hz : R.Le (R.abs z.im) (R.ofQ 2)) :
    R.Le (norm (eHt t z)) (R.ofQ (mq 2) * R.exp (R.ofQ (mq T))) := by
  refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono ?_))
  have e : R.Eqv (cHt t * z).re (-(R.ofQ (invSucc 1) * t * z.im)) :=
    RE.eqv [t, z.re, z.im] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2))))
      (e2 := .neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2))) fun v => by simp only [RE.ev]; qeq
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_mul_eqv _ _) (R.eqv_refl _))))
    (R.le_trans (rmul_le2 (rmul_le2 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))) ht
      (R.ofQ_le (invSucc_nonneg 1)) (R.abs_nonneg _)) hz (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.ofQ_le (ofInt_nonneg _)))
      (R.abs_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (invSucc 1)) (.const (mq T))) (.const 2)) (e2 := .const (mq T)) fun v => by
    simp only [RE.ev]; qeq

section Sides
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {t : R} {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T)))

/-- The size of `F_t` on the vertical sides. -/
abbrev vC (A C0 T U : Nat) : R :=
  (R.ofQ (mq (bHD A C0)) * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))) * (R.ofQ (mq 2) * R.exp (R.ofQ (mq T)))

theorem vC_nonneg (A C0 T U : Nat) : R.Le (R.ofQ 0) (vC A C0 T U) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.exp_nonneg _))

theorem im_le2 {y0 : Q} (hy : Q.Le y0 2) {A : Nat} {z : Cx} (hz : sBox A y0 z) : R.Le (R.abs z.im) (R.ofQ 2) :=
  R.abs_le_of_both (R.le_trans hz.2.2 (R.ofQ_le hy)) (R.le_trans (R.neg_le_neg hz.2.1)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-y0))) (e2 := .const y0) fun v => by simp only [RE.ev]; qeq))
      (R.ofQ_le hy)))

include hy ht in
/-- **Right side**: `|F_t(U+1 + is)| ≤ C e^{−(U+1)/4}`. -/
theorem FHt_right {U : Nat} (hU : U + 1 ≤ A) {z : Cx} (hz : sBox A y0 z) (hre : R.Eqv z.re (R.ofQ (mq (U + 1)))) :
    R.Le (norm (FHt A hy0 hcos t z)) (vC A C0 T U) := by
  have hx : R.Le (R.ofQ 0) z.re := R.le_trans (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_symm hre))
  refine R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (HT_decay A hy0 hcos hz hx) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) hre))))))
    (eHt_bd2 ht (im_le2 hy hz)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _))

include hy ht in
/-- **Left side**: `|F_t(−(U+1) + is)| ≤ C e^{−(U+1)/4}`, by evenness of `H`. -/
theorem FHt_left {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {z : Cx} (hre : R.Eqv z.re (-R.ofQ (mq (U + 1))))
    (him : R.Le (R.abs z.im) (R.ofQ y1)) :
    R.Le (norm (FHt A hy0 hcos t z)) (vC A C0 T U) := by
  have hzr : R.Le (R.abs z.re) (R.ofQ (mq A')) := R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects hre)
    (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))))) (R.ofQ_le (rHk_q2 hUA))
  have hz : sBox A y0 z := ⟨abs_box (R.le_trans hzr (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))),
    abs_box (R.le_trans him (y1_le hy1))⟩
  have ev := HT_even A hy0 hcos hy hm hA hy1 hzr him
  have hre' : R.Eqv (-z).re (R.ofQ (mq (U + 1))) :=
    R.eqv_trans (R.neg_respects hre) (RE.eqv [] (e1 := .neg (.neg (.const (mq (U + 1))))) (e2 := .const (mq (U + 1)))
      fun v => by simp only [RE.ev]; qeq)
  have hx : R.Le (R.ofQ 0) (-z).re := R.le_trans (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_symm hre'))
  refine R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv_of_le (norm_respects (eqv_symm ev))
    (R.le_trans (HT_decay A hy0 hcos (sBox_neg A hz) hx) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) hre')))))))
    (eHt_bd2 ht (im_le2 hy hz)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _))

include hy ht in
/-- **Moving the line up**: `|∫_top F_t − ∫_bottom F_t| ≤ 4C|y|`, `C = O(e^{−(U+1)/4})`. -/
theorem hshift_rect {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A') (hU' : U + 1 ≤ A)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {y : Q} (hyp : Q.Lt 0 y) (hyy : Q.Le y y1) {M : Nat} (hM1 : 1 ≤ M)
    (hM : (rHk U y hyp).Bd M) {ω : Nat → Nat} (hF : UCS (rHk U y hyp).In (FHt A hy0 hcos t) ω) :
    R.Le (norm (intI (fun s => FHt A hy0 hcos t (hp y (-(mq (U + 1))) (mq (U + 1)) s))
          (hp_uci hF (Q.le_of_lt (rHk U y hyp).hy) (Q.le_refl _) M) hM.x1 hM.x2 +
        -intI (fun s => FHt A hy0 hcos t (hp 0 (-(mq (U + 1))) (mq (U + 1)) s))
          (hp_uci hF (Q.le_refl _) (Q.le_of_lt (rHk U y hyp).hy) M) hM.x1 hM.x2))
      ((vC A C0 T U * R.ofQ (Q.abs (y - 0)) + vC A C0 T U * R.ofQ (Q.abs (y - 0))) +
        (vC A C0 T U * R.ofQ (Q.abs (y - 0)) + vC A C0 T U * R.ofQ (Q.abs (y - 0)))) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hyy0 : Q.Le y y0 := Q.le_trans hyy (Q.le_trans (Q.le_add_of_nonneg_right h4) hy1)
  have hid := hshift_id A hy0 hcos hy ht hU' hyp hyy0 hM1 hM hF
  have bR := intI_bound_R (vp_uci hF (Q.le_of_lt (rHk U y hyp).hx) (Q.le_refl _) M) hM.y1 hM.y2 (vC_nonneg A C0 T U)
    (fun s _ => R.le_trans (norm_mul_cI _) (FHt_right A hy0 hcos hy ht hU'
      (rHk_box hU' hy0 hyp hyy0 (vp_in (rHk U y hyp) (Q.le_of_lt (rHk_lt U)) (Q.le_refl _) s)) (R.eqv_refl _)))
  have hcl : ∀ s : R, R.Le (R.abs (R.clampQ 0 y s)) (R.ofQ y1) := fun s =>
    R.le_trans (R.abs_le_of_both (R.clampQ_hi (Q.le_of_lt hyp) s) (R.le_trans (R.neg_le_neg (R.clampQ_lo 0 y s))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))
        (R.ofQ_le (Q.le_of_lt hyp))))) (R.ofQ_le hyy)
  have bL := intI_bound_R (vp_uci hF (Q.le_refl _) (Q.le_of_lt (rHk U y hyp).hx) M) hM.y1 hM.y2 (vC_nonneg A C0 T U)
    (fun s _ => R.le_trans (norm_mul_cI _) (FHt_left A hy0 hcos hy ht hm hA hUA hy1
      (show R.Eqv (R.ofQ (-(mq (U + 1)))) (-R.ofQ (mq (U + 1))) from RE.eqv [] (e1 := .const (-(mq (U + 1))))
        (e2 := .neg (.const (mq (U + 1)))) fun _ => Q.eqv_refl _) (hcl s)))
  exact R.le_of_eqv_of_le (norm_respects hid) (R.le_trans (norm_add_le _ _) (R.add_le_add bR
    (R.le_of_eqv_of_le (norm_neg _) bL)))

end Sides

end Cx

end TDLean.Constructive
