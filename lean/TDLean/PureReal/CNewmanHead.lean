/-
  TDLean.PureReal.CNewmanHead -- **H47: `(1 − e^{−wL})/w` as an integral, with no axioms at all** (the parts of
  `TDLean.Constructive.CxNewmanHead` the RH chain uses).

  * The clamp `jarg τ` of `τ` to `[−2, 2]`, the exponent `jγ w L τ = −w L τ` and its derivative along the reals
    (`C.jγ_hasDerivR`); **`τ ↦ e^{−wLτ}` has the derivative `−wL e^{−wLτ}`** (`C.jexp_hasDerivR`, by `C.chainPath`).
  * **`J c L s = ∫₀¹ L e^{−(s+c)Lτ} dτ`**, a total function of `s` (`C.J`, with the modulus `C.jint_ucω`), and
    **`J c L s = (1 − e^{−(s+c)L})/(s+c)`** where `s + c` is apart from `0` (`C.J_eq`, by the fundamental theorem of
    calculus `C.intI_ftc`). The derivative of the affine exponent in `s` (`C.affcD`).

  Guards: `TDLean/Audit/PureRealWave87.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTermwise

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def jlin_algL : CE := (.add (.add (.neg (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))) (.neg (.neg (.mul (.var 0) (.var 1))))) (.neg (.mul (.neg (.mul (.var 0) (.var 2))) (.var 3))))
def jlin_algR : CE := (.ofQ 0)

theorem jlin_alg (w P0 Q H : C) : Eqv (((-((w * (P0 + (Q * H))))) + (-((-((w * P0)))))) + (-(((-((w * Q))) * H)))) (ofR (R.ofQ 0)) := by
  have e : Eqv (jlin_algL.toC [w, P0, Q, H]) (jlin_algR.toC [w, P0, Q, H]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def affc_algL : CE := (.add (.add (.neg (.mul (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))) (.neg (.neg (.mul (.add (.var 0) (.var 2)) (.var 3))))) (.neg (.mul (.neg (.mul (.ofQ 1) (.var 3))) (.var 1))))
def affc_algR : CE := (.ofQ 0)

theorem affc_alg (z h c a : C) : Eqv (((-((((z + h) + c) * a))) + (-((-(((z + c) * a)))))) + (-(((-(((ofR (R.ofQ 1)) * a))) * h)))) (ofR (R.ofQ 0)) := by
  have e : Eqv (affc_algL.toC [z, h, c, a]) (affc_algR.toC [z, h, c, a]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zz_algL : CE := (.neg (.mul (.var 0) (.ofQ 0)))
def zz_algR : CE := (.ofQ 0)

theorem zz_alg (w : C) : Eqv (-((w * (ofR (R.ofQ 0))))) (ofR (R.ofQ 0)) := by
  have e : Eqv (zz_algL.toC [w]) (zz_algR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pder_algL : CE := (.mul (.neg (.var 0)) (.mul (.var 1) (.neg (.mul (.var 2) (.var 3)))))
def pder_algR : CE := (.mul (.mul (.var 3) (.var 1)) (.mul (.var 2) (.var 0)))

theorem pder_alg (I E w Lc : C) : Eqv ((-I) * (E * (-((w * Lc))))) ((Lc * E) * (w * I)) := by
  have e : Eqv (pder_algL.toC [I, E, w, Lc]) (pder_algR.toC [I, E, w, Lc]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ends_algL : CE := (.add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.var 0)) (.var 2))))
def ends_algR : CE := (.mul (.add (.var 2) (.neg (.var 1))) (.var 0))

theorem ends_alg (I E1 E0 : C) : Eqv (((-I) * E1) + (-(((-I) * E0)))) ((E0 + (-E1)) * I) := by
  have e : Eqv (ends_algL.toC [I, E1, E0]) (ends_algR.toC [I, E1, E0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### The exponent `−w L τ` -/

/-- `τ` clamped to `[−2, 2]`. -/
abbrev jarg (τ : R) : R := R.clampQ (-qn 2) (qn 2) τ

theorem jarg_abs (τ : R) : R.Le (R.abs (jarg τ)) (R.ofQ (qn 2)) :=
  R.abs_le_of_two (R.clampQ_lo _ _ τ) (R.clampQ_hi (show Q.Le (-qn 2) (qn 2) by decide) τ)

theorem jarg_self {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn 1))) : R.Eqv (jarg x) x :=
  clamp2_eqv (R.le_mq hx (Nat.le_succ 1))

theorem jarg_add {x h : R} (hx : R.Le (R.abs x) (R.ofQ (qn 1))) (hh : R.Le (R.abs h) (R.ofQ (qn 1))) :
    R.Eqv (jarg (x + h)) (x + h) :=
  clamp2_eqv (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by decide))))))

theorem jarg_respects {x y : R} (h : R.Eqv x y) : R.Eqv (jarg x) (jarg y) := R.clampQ_respects _ _ h

/-- The exponent `−w L τ`. -/
abbrev jγ (w : C) (L : R) (τ : R) : C := -(w * ofR (L * jarg τ))

theorem ofR_lin (L : R) {a b h : R} (ha : R.Eqv a (b + h)) : Eqv (ofR (L * a)) (ofR (L * b) + ofR L * ofR h) :=
  eqv_trans (ofR_respects' (R.mul_respects (R.eqv_refl L) ha)) (eqv_trans (ofR_mul_real _ _) (eqv_trans
    (mul_respects (eqv_refl _) (ofR_add_c b h)) (eqv_trans (dist_alg _ _ _) (add_respects (ofR_mul L b) (eqv_refl _)))))

theorem jγ_hasDerivR (w : C) (L : R) : HasDerivR (jγ w L) (fun _ => -(w * ofR L)) (fun _ => 0) :=
  fun k _ h hx hh _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects
    (add_respects (neg_respects (mul_respects (eqv_refl w) (ofR_lin L (R.eqv_trans (jarg_add hx hh)
      (R.add_respects (R.eqv_symm (jarg_self hx)) (R.eqv_refl h)))))) (eqv_refl _)) (eqv_refl _))
    (jlin_alg w _ _ _)))) (R.ofQ_mul_nonneg (Q.invSucc_nonneg k) (R.abs_nonneg _))

theorem jγ_respects (w : C) (L : R) {x y : R} (h : R.Eqv x y) : Eqv (jγ w L x) (jγ w L y) :=
  neg_respects (mul_respects (eqv_refl w) (ofR_respects' (R.mul_respects (R.eqv_refl L) (jarg_respects h))))

/-- The bound of `L τ`. -/
abbrev jaB (L : R) : Nat := R.bound L * 2

theorem jarg_bd (L : R) (τ : R) : R.Le (n1 (ofR (L * jarg τ))) (R.ofQ (qn (jaB L))) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.abs_mul_qn (R.abs_le_bound L) (jarg_abs τ))

theorem ofRL_bd (L : R) : R.Le (n1 (ofR L)) (R.ofQ (qn (R.bound L))) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.abs_le_bound L)

/-- The bound of the exponent. -/
abbrev jB (w : C) (L : R) : Nat := cxM w * jaB L

theorem jγ_bd (w : C) (L : R) (τ : R) : R.Le (n1 (jγ w L τ)) (R.ofQ (qn (jB w L))) :=
  bd_neg (bd_mul (n1_le_cxM w) (jarg_bd L τ))

theorem jγ'_bd (w : C) (L : R) : R.Le (n1 (-(w * ofR L))) (R.ofQ (qn (cxM w * R.bound L))) :=
  bd_neg (bd_mul (n1_le_cxM w) (ofRL_bd L))

/-- The modulus of `τ ↦ e^{−w L τ}`. -/
abbrev jω (w : C) (L : R) : Nat → Nat := fun k =>
  0 + (cxM w * R.bound L + 1) * (ωe (cxB (jB w L + 1) * ((cxM w * R.bound L + 1) * (2 * k + 1 + 1) + 1)) + 1)

/-- **`τ ↦ e^{−w L τ}` has the derivative `−wL e^{−wLτ}`.** -/
theorem jexp_hasDerivR (w : C) (L : R) :
    HasDerivR (fun τ => cexp (jγ w L τ)) (fun τ => cexp (jγ w L τ) * -(w * ofR L)) (jω w L) :=
  chainPath (D := fun z => R.Le (n1 z) (R.ofQ (qn (jB w L)))) (G := cexp) (G' := cexp) (γ := jγ w L) (γ' := fun _ => -(w * ofR L))
    (ωG := fun k => ωe (cxB (jB w L + 1) * (k + 1))) (ωγ := fun _ => 0) (BG := 2 * eB (jB w L)) (Bγ := cxM w * R.bound L) (fun h ha => R.le_of_eqv_of_le (n1_respects (eqv_symm h)) ha)
    (exp_hasDerivOnD _) (fun h => cexp_respects h) (jγ_hasDerivR w L) (fun t => jγ_bd w L t) (fun _ _ => jγ'_bd w L)
    (fun t => norm_exp_ball (jγ_bd w L t))

/-! ### The integrand and its integral -/

/-- The integrand `L e^{−(s+c) L τ}`. -/
def jint (c : C) (L : R) (s : C) (τ : R) : C := ofR L * cexp (jγ (s + c) L τ)

/-- The modulus of the integrand. -/
abbrev jiω (c : C) (L : R) (s : C) : Nat → Nat := fun k =>
  0 + (jω (s + c) L 0 + (2 * eB (jB (s + c) L) * (cxM (s + c) * R.bound L) + 1) * (R.bound L * (2 * k + 1 + 1) + 1))

theorem jint_ucω (c : C) (L : R) (s : C) : UCI (jint c L s) 1 (jiω c L s) := by
  have h2 : UCI (fun τ => cexp (jγ (s + c) L τ)) 1 (fun k => jω (s + c) L 0 + (2 * eB (jB (s + c) L) * (cxM (s + c) * R.bound L) + 1) * (k + 1)) :=
    uc_of_hasDerivR (jexp_hasDerivR (s + c) L) (fun e => cexp_respects (jγ_respects _ L e))
      (B := 2 * eB (jB (s + c) L) * (cxM (s + c) * R.bound L)) fun t _ => bd_mul (norm_exp_ball (jγ_bd _ L t)) (jγ'_bd _ L)
  have h2' : UC01 (fun τ => cexp (jγ (s + c) L τ)) (fun k => jω (s + c) L 0 + (2 * eB (jB (s + c) L) * (cxM (s + c) * R.bound L) + 1) * (k + 1)) := h2
  have h := uc_mul (B1 := R.bound L) (B2 := 2 * eB (jB (s + c) L)) (uc_const (ofR L)) h2'
    (fun _ _ => ofRL_bd L) (fun t _ => norm_exp_ball (jγ_bd _ L t))
  exact h

/-- **`J(s) = ∫₀¹ L e^{−(s+c) L τ} dτ`**, a total function of `s`. -/
def J (c : C) (L : R) (s : C) : C := intI (jint c L s) (jint_ucω c L s) q_abs0 q_abs1

/-- The affine exponent `−(s + c) a` has the derivative `−a` in `s`. -/
theorem affcD {D : C → Prop} (c a : C) :
    HasDerivOnD D (fun s _ => -((s + c) * a)) (fun _ _ => -(ofR (R.ofQ 1) * a)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (affc_alg z h c a)))
    (R.ofQ_mul_nonneg (Q.invSucc_nonneg k) (n1_nonneg _))

/-! ### The closed form -/

/-- **`J(s) = (1 − e^{−(s+c)L})/(s+c)`** for `s + c` apart from `0`. -/
theorem J_eq (c : C) (L : R) (s : C) (b : Apart0 (s + c)) :
    Eqv (J c L s) ((ofR (R.ofQ 1) + -cexp (-((s + c) * ofR L))) * invA (s + c) b) := by
  have h0 := hasDerivR_cmul (-invA (s + c) b) (jexp_hasDerivR (s + c) L)
  have e : ∀ τ, Eqv (-invA (s + c) b * (cexp (jγ (s + c) L τ) * -((s + c) * ofR L))) (jint c L s τ) := fun τ =>
    eqv_trans (pder_alg _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_invA _ b)) (mul_one_eqv _))
  have hD : HasDerivR (fun τ => -invA (s + c) b * cexp (jγ (s + c) L τ)) (jint c L s)
      (fun k => jω (s + c) L (cxM (-invA (s + c) b) * (k + 1))) := hasDerivR_congr h0 e
  have hGe : ∀ {x y : R}, R.Eqv x y → Eqv (-invA (s + c) b * cexp (jγ (s + c) L x)) (-invA (s + c) b * cexp (jγ (s + c) L y)) :=
    fun h => mul_respects (eqv_refl _) (cexp_respects (jγ_respects _ L h))
  have f : Eqv (J c L s) (-invA (s + c) b * cexp (jγ (s + c) L (R.ofQ 1)) + -(-invA (s + c) b * cexp (jγ (s + c) L (R.ofQ 0)))) :=
    intI_ftc (G := fun τ => -invA (s + c) b * cexp (jγ (s + c) L τ)) (jint_ucω c L s) hD hGe (Nat.le_refl 1) q_abs0 q_abs1
  have h1 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le (by decide)
  have h0' : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn 1)) := R.abs_ofQ_le (by decide)
  have E1 : Eqv (cexp (jγ (s + c) L (R.ofQ 1))) (cexp (-((s + c) * ofR L))) :=
    cexp_respects (neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.eqv_trans
      (R.mul_respects (R.eqv_refl L) (jarg_self h1)) (RE.eqv [L] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
        show Q.Eqv (v 0 * 1) (v 0)
        generalize v 0 = a; pring)))))
  have z0 : Eqv (ofR (L * jarg (R.ofQ 0))) (ofR (R.ofQ 0)) :=
    ofR_respects' (R.eqv_trans (R.mul_respects (R.eqv_refl L) (jarg_self h0')) (RE.eqv [L]
      (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 * 0) 0
        generalize v 0 = a; pring))
  have E0 : Eqv (cexp (jγ (s + c) L (R.ofQ 0))) (ofR (R.ofQ 1)) :=
    eqv_trans (cexp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl _) z0)) (zz_alg _))) cexp_zero
  exact eqv_trans f (eqv_trans (ends_alg _ _ _) (mul_respects (add_respects E0 (neg_respects E1)) (eqv_refl _)))

end C

end TDLean.PureReal
