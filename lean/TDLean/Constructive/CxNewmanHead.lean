/-
  TDLean.Constructive.CxNewmanHead -- **`(1 − e^{−wL})/w` is entire**.

  `Cx.J c L s = ∫₀¹ L e^{−(s+c) L τ} dτ` is a total function of `s`, holomorphic on every disk
  (`Cx.holo_J`), and equals `(1 − e^{−(s+c)L})/(s+c)` where `s + c` is apart from `0`
  (`Cx.J_eq`). This removes the singularity of `(1 − N^{1−s})/(s−1)` at `s = 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTruncHolo

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The exponent `−w L τ` -/

/-- `τ` clamped to `[−2, 2]`. -/
abbrev jarg (τ : R) : R := R.clampQ (-mq 2) (mq 2) τ

theorem jarg_abs (τ : R) : R.Le (R.abs (jarg τ)) (R.ofQ (mq 2)) :=
  R.abs_le_of_both (R.clampQ_hi (show Q.Le (-mq 2) (mq 2) by unfold Q.Le mq ofInt; decide) τ)
    (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ τ)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq 2))) (e2 := .const (mq 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))

theorem jarg_self {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq 1))) : R.Eqv (jarg x) x :=
  clamp2_eqv (R.le_mq_up hx (by omega))

theorem jarg_add {x h : R} (hx : R.Le (R.abs x) (R.ofQ (mq 1)))
    (hh : R.Le (R.abs h) (R.ofQ (mq 1))) : R.Eqv (jarg (x + h)) (x + h) :=
  clamp2_eqv (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh) (R.le_of_eqv
    (RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2))
      fun v => by qr2))))

theorem jarg_respects {x y : R} (h : R.Eqv x y) : R.Eqv (jarg x) (jarg y) :=
  R.clampQ_respects _ _ h

/-- The exponent `−w L τ`. -/
abbrev jγ (w : Cx) (L : R) (τ : R) : Cx := -(w * ofR (L * jarg τ))

theorem jlin_alg (w P0 Q H : Cx) :
    Eqv (-(w * (P0 + Q * H)) + -(-(w * P0)) + -(-(w * Q) * H)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [w.re, w.im, P0.re, P0.im, Q.re, Q.im, H.re, H.im]
    (e1 := (.add (.add (.neg (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.var 4) (.var 6))
      (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.var 4)
      (.var 7)) (.mul (.var 5) (.var 6)))))))) (.neg (.neg (.add (.mul (.var 0) (.var 2)) (.neg
      (.mul (.var 1) (.var 3))))))) (.neg (.add (.mul (.neg (.add (.mul (.var 0) (.var 4)) (.neg
      (.mul (.var 1) (.var 5))))) (.var 6)) (.neg (.mul (.neg (.add (.mul (.var 0) (.var 5)) (.mul
      (.var 1) (.var 4)))) (.var 7)))))))
    (e2 := (.const 0))
    fun v => by qringc,
  RE.eqv [w.re, w.im, P0.re, P0.im, Q.re, Q.im, H.re, H.im]
    (e1 := (.add (.add (.neg (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.var 4) (.var 6))
      (.neg (.mul (.var 5) (.var 7)))))))) (.neg (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var
      1) (.var 2)))))) (.neg (.add (.mul (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5))))) (.var 7)) (.mul (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
      (.var 6))))))
    (e2 := (.const 0))
    fun v => by qringc⟩

theorem ofR_lin (L : R) {a b h : R} (ha : R.Eqv a (b + h)) :
    Eqv (ofR (L * a)) (ofR (L * b) + ofR L * ofR h) :=
  ⟨R.eqv_trans (R.mul_respects (R.eqv_refl L) ha) (RE.eqv [L, b, h]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2))
        (.neg (.mul (.const 0) (.const 0))))) fun v => by qringc),
   RE.eqv [L, h] (e1 := .const 0)
      (e2 := .add (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))))
      fun v => by qringc⟩

theorem jγ_hasDerivR (w : Cx) (L : R) :
    HasDerivR (jγ w L) (fun _ => -(w * ofR L)) (fun _ => 0) :=
  fun k _ h hx hh _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects
    (add_respects (neg_respects (mul_respects (eqv_refl w) (ofR_lin L (R.eqv_trans (jarg_add hx hh)
      (R.add_respects (R.eqv_symm (jarg_self hx)) (R.eqv_refl h)))))) (eqv_refl _)) (eqv_refl _))
    (jlin_alg w _ _ _)))) (R.ofQ_mul_nonneg (invSucc_nonneg k) (R.abs_nonneg _))

theorem jγ_respects (w : Cx) (L : R) {x y : R} (h : R.Eqv x y) : Eqv (jγ w L x) (jγ w L y) :=
  neg_respects (mul_respects (eqv_refl w) (ofR_respects' (R.mul_respects (R.eqv_refl L)
    (jarg_respects h))))

/-- The bound of `L τ`. -/
abbrev jaB (L : R) : Nat := R.bound L * 2

theorem jarg_bd (L : R) (τ : R) : R.Le (norm (ofR (L * jarg τ))) (R.ofQ (mq (jaB L))) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_mul_mq (R.abs_le_bound L) (jarg_abs τ))

theorem ofRL_bd (L : R) : R.Le (norm (ofR L)) (R.ofQ (mq (R.bound L))) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_le_bound L)

/-- The bound of the exponent. -/
abbrev jB (w : Cx) (L : R) : Nat := cxM w * jaB L

theorem jγ_bd (w : Cx) (L : R) (τ : R) : R.Le (norm (jγ w L τ)) (R.ofQ (mq (jB w L))) :=
  bd_neg (bd_mul (norm_le_cxM w) (jarg_bd L τ))

theorem jγ'_bd (w : Cx) (L : R) : R.Le (norm (-(w * ofR L))) (R.ofQ (mq (cxM w * R.bound L))) :=
  bd_neg (bd_mul (norm_le_cxM w) (ofRL_bd L))

/-- The modulus of `τ ↦ e^{−w L τ}`. -/
abbrev jω (w : Cx) (L : R) : Nat → Nat := fun k =>
  0 + (cxM w * R.bound L + 1) * (expC (jB w L) * ((cxM w * R.bound L + 1) * (2 * k + 1 + 1) + 1) + 1)

theorem jexp_hasDerivR (w : Cx) (L : R) :
    HasDerivR (fun τ => exp (jγ w L τ)) (fun τ => exp (jγ w L τ) * -(w * ofR L)) (jω w L) := by
  have h := chainR (D := fun z => R.Le (norm z) (R.ofQ (mq (jB w L))))
    (fun h ha => R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha) (exp_hasDerivOnD _)
    (fun h => exp_respects h) (jγ_hasDerivR w L) (fun t => jγ_bd w L t)
    (fun _ _ => jγ'_bd w L) (fun t => norm_exp_ball (jγ_bd w L t))
  exact h

/-! ## The integrand and its integral -/

/-- The integrand `L e^{−(s+c) L τ}`. -/
def jint (c : Cx) (L : R) (s : Cx) (τ : R) : Cx := ofR L * exp (jγ (s + c) L τ)

/-- The modulus of the integrand. -/
abbrev jiω (c : Cx) (L : R) (s : Cx) : Nat → Nat := fun k =>
  0 + (jω (s + c) L 0 + (2 * eB (jB (s + c) L) * (cxM (s + c) * R.bound L) + 1) *
    (R.bound L * (2 * k + 1 + 1) + 1))

theorem jint_ucω (c : Cx) (L : R) (s : Cx) : UCI (jint c L s) 1 (jiω c L s) := by
  have h := uc_mul (uc_const (ofR L)) (uc_of_hasDerivR (jexp_hasDerivR (s + c) L)
    (fun x y e => exp_respects (jγ_respects _ L e))
    (B := 2 * eB (jB (s + c) L) * (cxM (s + c) * R.bound L)) fun t _ =>
      bd_mul (norm_exp_ball (jγ_bd _ L t)) (jγ'_bd _ L))
    (fun _ _ => ofRL_bd L) (fun t _ => norm_exp_ball (jγ_bd _ L t))
  exact h

/-- **`J(s) = ∫₀¹ L e^{−(s+c) L τ} dτ`**, a total function of `s`. -/
def J (c : Cx) (L : R) (s : Cx) : Cx := intI (jint c L s) (jint_ucω c L s) q_abs0 q_abs1

theorem J_respects (c : Cx) (L : R) {s s' : Cx} (h : Eqv s s') : Eqv (J c L s) (J c L s') :=
  intI_congr _ _ _ _ _ _ fun _ => mul_respects (eqv_refl _) (exp_respects (neg_respects
    (mul_respects (add_respects h (eqv_refl c)) (eqv_refl _))))

/-! ## Holomorphy -/

theorem affc_alg (z h c a : Cx) :
    Eqv (-((z + h + c) * a) + -(-((z + c) * a)) + -(-(ofR (R.ofQ 1) * a) * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [z.re, z.im, h.re, h.im, c.re, c.im, a.re, a.im]
    (e1 := (.add (.add (.neg (.add (.mul (.add (.add (.var 0) (.var 2)) (.var 4)) (.var 6)) (.neg
      (.mul (.add (.add (.var 1) (.var 3)) (.var 5)) (.var 7))))) (.neg (.neg (.add (.mul (.add
      (.var 0) (.var 4)) (.var 6)) (.neg (.mul (.add (.var 1) (.var 5)) (.var 7))))))) (.neg (.add
      (.mul (.neg (.add (.mul (.const 1) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.var 2))
      (.neg (.mul (.neg (.add (.mul (.const 1) (.var 7)) (.mul (.const 0) (.var 6)))) (.var
      3)))))))
    (e2 := (.const 0))
    fun v => by qringc,
  RE.eqv [z.re, z.im, h.re, h.im, c.re, c.im, a.re, a.im]
    (e1 := (.add (.add (.neg (.add (.mul (.add (.add (.var 0) (.var 2)) (.var 4)) (.var 7)) (.mul
      (.add (.add (.var 1) (.var 3)) (.var 5)) (.var 6)))) (.neg (.neg (.add (.mul (.add (.var 0)
      (.var 4)) (.var 7)) (.mul (.add (.var 1) (.var 5)) (.var 6)))))) (.neg (.add (.mul (.neg
      (.add (.mul (.const 1) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.var 3)) (.mul (.neg
      (.add (.mul (.const 1) (.var 7)) (.mul (.const 0) (.var 6)))) (.var 2))))))
    (e2 := (.const 0))
    fun v => by qringc⟩

theorem affcD {D : Cx → Prop} (c a : Cx) :
    HasDerivOnD D (fun s _ => -((s + c) * a)) (fun _ _ => -(ofR (R.ofQ 1) * a)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (affc_alg z h c a)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

/-- The bound of the exponent on the disk. -/
abbrev jBB (B : Nat) (c : Cx) (L : R) : Nat := (B + cxM c) * jaB L

theorem jγ_ball {B : Nat} {s : Cx} (hs : Ball B s) (c : Cx) (L : R) (τ : R) :
    R.Le (norm (jγ (s + c) L τ)) (R.ofQ (mq (jBB B c L))) :=
  bd_neg (bd_mul (bd_add hs (norm_le_cxM c)) (jarg_bd L τ))

theorem jint_ball {B : Nat} {s : Cx} (hs : Ball B s) (c : Cx) (L : R) (τ : R) :
    R.Le (norm (jint c L s τ)) (R.ofQ (mq (R.bound L * (2 * eB (jBB B c L))))) :=
  bd_mul (ofRL_bd L) (norm_exp_ball (jγ_ball hs c L τ))

/-- **The integrand is holomorphic in `s`, uniformly in `τ`.** -/
theorem jint_holoI (B : Nat) (c : Cx) (L : R) : HoloI (Ball B) (fun s τ => jint c L s τ) := by
  have hd : ∀ τ : R, HasDerivOnD (Ball B) (fun s _ => jint c L s τ)
      (fun s _ => jint c L s τ * jγ (ofR (R.ofQ 1)) L τ) _ := fun τ =>
    hasDerivOnD_congrG (cmulD (compD (E := Ball (jBB B c L))
      (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD _)
      (fun e => exp_respects e) (affcD c (ofR (L * jarg τ))) (fun s hs => jγ_ball hs c L τ)
      (B := 2 * eB (jBB B c L) + jB (ofR (R.ofQ 1)) L)
      (fun s hs => R.le_mq_up (norm_exp_ball (jγ_ball hs c L τ)) (Nat.le_add_right _ _))
      (fun _ _ => R.le_mq_up (jγ_bd _ L τ) (Nat.le_add_left _ _)))
      (ofR L) (ofRL_bd L)) (fun s _ => asc_alg _ _ _)
  exact ⟨fun s _ τ => jint c L s τ * jγ (ofR (R.ofQ 1)) L τ, _, _,
    R.bound L * (2 * eB (jBB B c L)), R.bound L * (2 * eB (jBB B c L)) * jB (ofR (R.ofQ 1)) L,
    fun τ _ => hd τ, fun s hs τ _ => jint_ball hs c L τ,
    fun s hs τ _ => bd_mul (jint_ball hs c L τ) (jγ_bd _ L τ),
    fun s hs => uc_mul (jint_ucω c L s) (uc_of_hasDerivR (jγ_hasDerivR (ofR (R.ofQ 1)) L)
      (fun x y e => jγ_respects _ L e) (B := cxM (ofR (R.ofQ 1)) * R.bound L)
      fun _ _ => jγ'_bd _ L) (fun t _ => jint_ball hs c L t) (fun t _ => jγ_bd _ L t)⟩

/-- **`J` is holomorphic on every disk.** -/
theorem holo_J (B : Nat) (c : Cx) (L : R) : HoloOn (Ball B) (fun s _ => J c L s) :=
  holo_intI (fun s => jint_ucω c L s) (jint_holoI B c L)

/-! ## The closed form -/

theorem zz_alg (w : Cx) : Eqv (-(w * ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [w.re, w.im]
    (e1 := (.neg (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0))))))
    (e2 := (.const 0))
    fun v => by qringc,
  RE.eqv [w.re, w.im]
    (e1 := (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))))
    (e2 := (.const 0))
    fun v => by qringc⟩

theorem pder_alg (I E w Lc : Cx) : Eqv (-I * (E * -(w * Lc))) ((Lc * E) * (w * I)) :=
  ⟨RE.eqv [I.re, I.im, E.re, E.im, w.re, w.im, Lc.re, Lc.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.neg (.add (.mul (.var 4) (.var 6))
      (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 3) (.neg (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6)))))))) (.neg (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.neg (.add
      (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.var 3) (.neg (.add (.mul (.var
      4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))))))
    (e2 := (.add (.mul (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))) (.add (.mul
      (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.add (.mul (.var 6) (.var
      3)) (.mul (.var 7) (.var 2))) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))))
    fun v => by qring,
  RE.eqv [I.re, I.im, E.re, E.im, w.re, w.im, Lc.re, Lc.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.var 2) (.neg (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6))))) (.mul (.var 3) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7)))))))) (.mul (.neg (.var 1)) (.add (.mul (.var 2) (.neg (.add (.mul (.var
      4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 3) (.neg (.add (.mul (.var
      4) (.var 7)) (.mul (.var 5) (.var 6))))))))))
    (e2 := (.add (.mul (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))) (.add (.mul
      (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.add (.mul (.var 6) (.var 3)) (.mul
      (.var 7) (.var 2))) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))
    fun v => by qring⟩

theorem ends_alg (I E1 E0 : Cx) : Eqv (-I * E1 + -(-I * E0)) ((E0 + -E1) * I) :=
  ⟨RE.eqv [I.re, I.im, E1.re, E1.im, E0.re, E0.im]
    (e1 := (.add (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3))))
      (.neg (.add (.mul (.neg (.var 0)) (.var 4)) (.neg (.mul (.neg (.var 1)) (.var 5)))))))
    (e2 := (.add (.mul (.add (.var 4) (.neg (.var 2))) (.var 0)) (.neg (.mul (.add (.var 5) (.neg
      (.var 3))) (.var 1)))))
    fun v => by qring,
  RE.eqv [I.re, I.im, E1.re, E1.im, E0.re, E0.im]
    (e1 := (.add (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.neg
      (.add (.mul (.neg (.var 0)) (.var 5)) (.mul (.neg (.var 1)) (.var 4))))))
    (e2 := (.add (.mul (.add (.var 4) (.neg (.var 2))) (.var 1)) (.mul (.add (.var 5) (.neg (.var
      3))) (.var 0))))
    fun v => by qring⟩

/-- **`J(s) = (1 − e^{−(s+c)L})/(s+c)`** for `s + c` apart from `0`. -/
theorem J_eq (c : Cx) (L : R) (s : Cx) (b : Apart0 (s + c)) :
    Eqv (J c L s) ((ofR (R.ofQ 1) + -exp (-((s + c) * ofR L))) * inv (s + c) b) := by
  have h0 := hasDerivR_cmul (-inv (s + c) b) (jexp_hasDerivR (s + c) L)
  have e : ∀ τ, Eqv (-inv (s + c) b * (exp (jγ (s + c) L τ) * -((s + c) * ofR L)))
      (jint c L s τ) := fun τ =>
    eqv_trans (pder_alg _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ b))
      (mul_one_eqv _))
  have hD : HasDerivR (fun τ => -inv (s + c) b * exp (jγ (s + c) L τ)) (jint c L s)
      (fun k => jω (s + c) L (cxM (-inv (s + c) b) * (k + 1))) := hasDerivR_congr h0 e
  have hGe : ∀ x y, R.Eqv x y → Eqv (-inv (s + c) b * exp (jγ (s + c) L x))
      (-inv (s + c) b * exp (jγ (s + c) L y)) := fun x y h =>
    mul_respects (eqv_refl _) (exp_respects (jγ_respects _ L h))
  have f : Eqv (J c L s) (-inv (s + c) b * exp (jγ (s + c) L (R.ofQ 1)) +
      -(-inv (s + c) b * exp (jγ (s + c) L (R.ofQ 0)))) :=
    @intI_ftc (fun τ => -inv (s + c) b * exp (jγ (s + c) L τ)) (jint c L s) 1
      (jiω c L s) _ (jint_ucω c L s) hD hGe (Nat.le_refl 1) 0 1 q_abs0 q_abs1
  have h1 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq 1)) :=
    R.le_of_eqv (RE.eqv [] (e1 := .abs (.const 1)) (e2 := .const (mq 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  have E1 : Eqv (exp (jγ (s + c) L (R.ofQ 1))) (exp (-((s + c) * ofR L))) :=
    exp_respects (neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.eqv_trans
      (R.mul_respects (R.eqv_refl L) (jarg_self h1)) (RE.eqv [L] (e1 := .mul (.var 0) (.const 1))
        (e2 := .var 0) fun v => by qringc)))))
  have z0 : Eqv (ofR (L * jarg (R.ofQ 0))) (ofR (R.ofQ 0)) :=
    ofR_respects' (R.eqv_trans (R.mul_respects (R.eqv_refl L) (jarg_self h0)) (RE.eqv [L]
      (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qringc))
  have E0 : Eqv (exp (jγ (s + c) L (R.ofQ 0))) (ofR (R.ofQ 1)) :=
    eqv_trans (exp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl _) z0))
      (zz_alg _))) exp_zero
  exact eqv_trans f (eqv_trans (ends_alg _ _ _) (mul_respects (add_respects E0
    (neg_respects E1)) (eqv_refl _)))

/-! ## The head `∫₁³ (θ(u) − u) u^{−s−1} du` -/

/-- **`npow s n = (n+1)^{−s}` is holomorphic on every disk.** -/
theorem holo_npow (B n : Nat) : HoloOn (Ball B) (fun s _ => npow s n) :=
  holo_exp (holo_neg (holo_mul (holo_id (fun _ hz => hz)) (holo_const _ (ofRL_bd (R.lnat n)))))

/-- **The head** `∫₁³ (θ(u) − u) u^{−s−1} du = log 2 · 2^{−s} ∫₀¹ log(3/2) (3/2)^{−sτ} dτ
  − ∫₀¹ log 3 · 3^{(1−s)τ} dτ`, an entire function. -/
def hd (s : Cx) : Cx :=
  ofR (R.lnat 1) * npow s 1 * J (ofR (R.ofQ 0)) (R.lnat 2 + -R.lnat 1) s +
    -J (-ofR (R.ofQ 1)) (R.lnat 2) s

theorem hd_respects {s s' : Cx} (h : Eqv s s') : Eqv (hd s) (hd s') :=
  add_respects (mul_respects (mul_respects (eqv_refl _) (npow_respects h 1)) (J_respects _ _ h))
    (neg_respects (J_respects _ _ h))

/-- **The head is holomorphic on every disk.** -/
theorem holo_hd (B : Nat) : HoloOn (Ball B) (fun s _ => hd s) :=
  holo_add (holo_mul (holo_mul (holo_const _ (ofRL_bd _)) (holo_npow B 1)) (holo_J B _ _))
    (holo_neg (holo_J B _ _))

theorem lq_alg (s A B : Cx) :
    Eqv (-((s + ofR (R.ofQ 0)) * (B + -A)) + -(s * A)) (-(s * B)) :=
  ⟨RE.eqv [s.re, s.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.add (.mul (.add (.var 0) (.const 0)) (.add (.var 4) (.neg (.var 2))))
      (.neg (.mul (.add (.var 1) (.const 0)) (.add (.var 5) (.neg (.var 3))))))) (.neg (.add (.mul
      (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
    fun v => by qringc,
  RE.eqv [s.re, s.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.add (.mul (.add (.var 0) (.const 0)) (.add (.var 5) (.neg (.var 3))))
      (.mul (.add (.var 1) (.const 0)) (.add (.var 4) (.neg (.var 2)))))) (.neg (.add (.mul (.var
      0) (.var 3)) (.mul (.var 1) (.var 2))))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
    fun v => by qringc⟩

theorem hd_alg (l N1 E I M2 K : Cx) :
    Eqv (l * N1 * ((ofR (R.ofQ 1) + -E) * I) + -((ofR (R.ofQ 1) + -M2) * K))
      (((ofR (R.ofQ 0) + l * N1) + -(l * (E * N1))) * I + M2 * K + -K) :=
  ⟨RE.eqv [l.re, l.im, N1.re, N1.im, E.re, E.im, I.re, I.im, M2.re, M2.im, K.re, K.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add
      (.mul (.add (.const 1) (.neg (.var 4))) (.var 6)) (.neg (.mul (.add (.const 0) (.neg (.var
      5))) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add
      (.mul (.add (.const 1) (.neg (.var 4))) (.var 7)) (.mul (.add (.const 0) (.neg (.var 5)))
      (.var 6)))))) (.neg (.add (.mul (.add (.const 1) (.neg (.var 8))) (.var 10)) (.neg (.mul
      (.add (.const 0) (.neg (.var 9))) (.var 11)))))))
    (e2 := (.add (.add (.add (.mul (.add (.add (.const 0) (.add (.mul (.var 0) (.var 2)) (.neg
      (.mul (.var 1) (.var 3))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 2)) (.neg
      (.mul (.var 5) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 3)) (.mul (.var
      5) (.var 2)))))))) (.var 6)) (.neg (.mul (.add (.add (.const 0) (.add (.mul (.var 0) (.var
      3)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 3))
      (.mul (.var 5) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var
      5) (.var 3)))))))) (.var 7)))) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var
      11))))) (.neg (.var 10))))
    fun v => by qringc,
  RE.eqv [l.re, l.im, N1.re, N1.im, E.re, E.im, I.re, I.im, M2.re, M2.im, K.re, K.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add
      (.mul (.add (.const 1) (.neg (.var 4))) (.var 7)) (.mul (.add (.const 0) (.neg (.var 5)))
      (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add
      (.const 1) (.neg (.var 4))) (.var 6)) (.neg (.mul (.add (.const 0) (.neg (.var 5))) (.var
      7)))))) (.neg (.add (.mul (.add (.const 1) (.neg (.var 8))) (.var 11)) (.mul (.add (.const
      0) (.neg (.var 9))) (.var 10))))))
    (e2 := (.add (.add (.add (.mul (.add (.add (.const 0) (.add (.mul (.var 0) (.var 2)) (.neg
      (.mul (.var 1) (.var 3))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 2)) (.neg
      (.mul (.var 5) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 3)) (.mul (.var
      5) (.var 2)))))))) (.var 7)) (.mul (.add (.add (.const 0) (.add (.mul (.var 0) (.var 3))
      (.mul (.var 1) (.var 2)))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 3)) (.mul
      (.var 5) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5)
      (.var 3)))))))) (.var 6))) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.neg
      (.var 11))))
    fun v => by qringc⟩

theorem add0_alg (s : Cx) : Eqv (s + ofR (R.ofQ 0)) s :=
  ⟨RE.eqv [s.re, s.im]
    (e1 := (.add (.var 0) (.const 0)))
    (e2 := (.var 0))
    fun v => by qringc,
  RE.eqv [s.re, s.im]
    (e1 := (.add (.var 1) (.const 0)))
    (e2 := (.var 1))
    fun v => by qringc⟩

theorem ofR_sub (x y : R) : Eqv (ofR (x + -y)) (ofR x + -ofR y) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide⟩

theorem dsum_wl1 (s : Cx) :
    Eqv (dsum (wl isPrimeB s) 1) (ofR (R.ofQ 0) + ofR (R.lnat 1) * npow s 1) := by
  have h1 : isPrimeB (0 + 1) = false := by decide
  have h2 : isPrimeB (1 + 1) = true := by decide
  simp only [dsum, wl, h1, h2, cond_true, cond_false]
  exact eqv_refl _

theorem theta2 : R.Eqv (R.theta 2) (R.lnat 1) := by
  have h1 : isPrimeB (0 + 1) = false := by decide
  have h2 : isPrimeB (1 + 1) = true := by decide
  simp only [R.theta, h1, h2, cond_true, cond_false]
  exact RE.eqv [R.lnat 1] (e1 := .add (.add (.const 0) (.const 0)) (.var 0)) (e2 := .var 0)
    fun v => by qringc

/-- **The head in closed form**: `hd(s) = F_1(s) − 1/(s−1)` where `s`, `s − 1` are apart
  from `0`. -/
theorem hd_eq (s : Cx) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) :
    Eqv (hd s) (Fk s a b 1 + -inv (s + -ofR (R.ofQ 1)) b) := by
  have e0 : Eqv s (s + ofR (R.ofQ 0)) := eqv_symm (add0_alg s)
  have a0 := a.congr e0
  have j0 := J_eq (ofR (R.ofQ 0)) (R.lnat 2 + -R.lnat 1) s a0
  have j1 := J_eq (-ofR (R.ofQ 1)) (R.lnat 2) s b
  have hI : Eqv (inv (s + ofR (R.ofQ 0)) a0) (inv s a) := inv_respects (eqv_symm e0) a0 a
  have hE : Eqv (exp (-((s + ofR (R.ofQ 0)) * ofR (R.lnat 2 + -R.lnat 1))) * npow s 1)
      (npow s 2) :=
    eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (add_respects (neg_respects
      (mul_respects (eqv_refl _) (ofR_sub _ _))) (eqv_refl _)) (lq_alg _ _ _)))
  unfold hd Fk
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (eqv_trans j0 (mul_respects
    (eqv_refl _) hI))) (neg_respects j1)) (eqv_trans (hd_alg _ _ _ _ _ _) ?_)
  exact add_respects (add_respects (mul_respects (add_respects (eqv_symm (dsum_wl1 s))
    (neg_respects (eqv_trans (mul_respects (eqv_refl _) hE) (mul_respects
      (ofR_respects' (R.eqv_symm theta2)) (eqv_refl _))))) (eqv_refl _)) (eqv_refl _))
    (eqv_refl _)

end Cx

end TDLean.Constructive
