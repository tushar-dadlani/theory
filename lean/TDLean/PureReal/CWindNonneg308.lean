/-
  TDLean.PureReal.CWindNonneg308 -- **H194: the winding number of a holomorphic function is a natural number, with no
  axioms at all** (the parts of `TDLean.Constructive.CxWindNonneg` the height-308 chain uses).

  Let `F` have a derivative on a rectangle `rB` containing the disc `n1 (z − z₀) ≤ 4L` (`C.HoloR`), let the rectangle
  `r` lie in the disc `n1 (z − z₀) ≤ L/4`, and let `|F| ≥ 1/(c+1)` on `∂r`. Then **`∮_{∂r} F'/F = 2πi · n` with
  `n : Nat`** (`C.wind_nonneg`), by Bishop's proof: rescale (`C.scl_der`), approximate by `κ p` with `p` monic of
  degree `N` (`C.scl_approx`, through `C.pdil` and `C.pshift`), then Rouché (`C.rouche`), scale invariance of the
  integrand (`C.windI_smul`) and `∮ p'/p = 2πi · #roots` (`C.poly_count`).

  Guards: `TDLean/Audit/PureRealWave234.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPolyApprox308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def smul_der_algL : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
def smul_der_algR : CE := (.mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))

theorem smul_der_alg (k A B C_ h : C) : Eqv ((k * A) + -(k * B) + -((k * C_) * h)) (k * (A + -B + -(C_ * h))) := by
  have e : Eqv (smul_der_algL.toC [k, A, B, C_, h]) (smul_der_algR.toC [k, A, B, C_, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def smul_sub_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
def smul_sub_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))

theorem smul_sub_alg (k A B : C) : Eqv (k * A + -(k * B)) (k * (A + -B)) := by
  have e : Eqv (smul_sub_algL.toC [k, A, B]) (smul_sub_algR.toC [k, A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def smul_inv_algL : CE := (.mul (.var 0) (.mul (.var 1) (.var 2)))
def smul_inv_algR : CE := (.mul (.mul (.var 1) (.var 0)) (.var 2))

theorem smul_inv_alg (A k I_ : C) : Eqv (A * (k * I_)) ((k * A) * I_) := by
  have e : Eqv (smul_inv_algL.toC [A, k, I_]) (smul_inv_algR.toC [A, k, I_]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def scl_arg_algL : CE := (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
def scl_arg_algR : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 3)))

theorem scl_arg_alg (z0 LcW u h : C) : Eqv (z0 + LcW * (u + h)) ((z0 + LcW * u) + LcW * h) := by
  have e : Eqv (scl_arg_algL.toC [z0, LcW, u, h]) (scl_arg_algR.toC [z0, LcW, u, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def scl_lin_algL : CE := (.mul (.mul (.var 0) (.var 1)) (.var 2))
def scl_lin_algR : CE := (.mul (.var 1) (.mul (.var 0) (.var 2)))

theorem scl_lin_alg (LcW P h : C) : Eqv ((LcW * P) * h) (P * (LcW * h)) := by
  have e : Eqv (scl_lin_algL.toC [LcW, P, h]) (scl_lin_algR.toC [LcW, P, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def scl_sub_algL : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.add (.var 0) (.mul (.var 1) (.var 3)))))
def scl_sub_algR : CE := (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))

theorem scl_sub_alg (z0 LcW z w : C) : Eqv ((z0 + LcW * z) + -(z0 + LcW * w)) (LcW * (z + -w)) := by
  have e : Eqv (scl_sub_algL.toC [z0, LcW, z, w]) (scl_sub_algR.toC [z0, LcW, z, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def scl_norm_algL : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.var 0)))
def scl_norm_algR : CE := (.mul (.var 1) (.var 2))

theorem scl_norm_alg (z0 LcW u : C) : Eqv ((z0 + LcW * u) + -z0) (LcW * u) := by
  have e : Eqv (scl_norm_algL.toC [z0, LcW, u]) (scl_norm_algR.toC [z0, LcW, u]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sclback_algL : CE := (.add (.var 0) (.mul (.var 1) (.mul (.var 2) (.add (.var 3) (.neg (.var 0))))))
def sclback_algR : CE := (.add (.var 0) (.mul (.mul (.var 1) (.var 2)) (.add (.var 3) (.neg (.var 0)))))

theorem sclback_alg (z0 LcW LiW z : C) : Eqv (z0 + LcW * (LiW * (z + -z0))) (z0 + (LcW * LiW) * (z + -z0)) := by
  have e : Eqv (sclback_algL.toC [z0, LcW, LiW, z]) (sclback_algR.toC [z0, LcW, LiW, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def one_sub_algL : CE := (.add (.var 0) (.mul (.ofQ 1) (.add (.var 1) (.neg (.var 0)))))
def one_sub_algR : CE := (.var 1)

theorem one_sub_alg (z0 z : C) : Eqv (z0 + ofR (R.ofQ 1) * (z + -z0)) (z) := by
  have e : Eqv (one_sub_algL.toC [z0, z]) (one_sub_algR.toC [z0, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pdil_coef_algL : CE := (.mul (.var 0) (.mul (.var 1) (.var 2)))
def pdil_coef_algR : CE := (.mul (.mul (.var 1) (.var 0)) (.var 2))

theorem pdil_coef_alg (c P Q_ : C) : Eqv (c * (P * Q_)) ((P * c) * Q_) := by
  have e : Eqv (pdil_coef_algL.toC [c, P, Q_]) (pdil_coef_algR.toC [c, P, Q_]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pdil_eval_algL : CE := (.add (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
def pdil_eval_algR : CE := (.add (.var 0) (.mul (.mul (.var 2) (.var 1)) (.var 3)))

theorem pdil_eval_alg (a x c P : C) : Eqv (a + x * (c * P)) (a + (c * x) * P) := by
  have e : Eqv (pdil_eval_algL.toC [a, x, c, P]) (pdil_eval_algR.toC [a, x, c, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def kappa_algL : CE := (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
def kappa_algR : CE := (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))

theorem kappa_alg (E Pi Pc Y : C) : Eqv ((E * Pi) * (Pc * Y)) (E * ((Pi * Pc) * Y)) := by
  have e : Eqv (kappa_algL.toC [E, Pi, Pc, Y]) (kappa_algR.toC [E, Pi, Pc, Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def arg_algL : CE := (.mul (.var 0) (.add (.neg (.var 1)) (.var 2)))
def arg_algR : CE := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))) (.neg (.ofQ 0)))

theorem arg_alg (LiW z0 z : C) : Eqv (LiW * (-z0 + z)) (LiW * (z + -z0) + -ofR (R.ofQ 0)) := by
  have e : Eqv (arg_algL.toC [LiW, z0, z]) (arg_algR.toC [LiW, z0, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lead_algL : CE := (.mul (.var 0) (.mul (.var 1) (.ofQ 1)))
def lead_algR : CE := (.mul (.var 0) (.var 1))

theorem lead_alg (Pc Pi : C) : Eqv (Pc * (Pi * ofR (R.ofQ 1))) (Pc * Pi) := by
  have e : Eqv (lead_algL.toC [Pc, Pi]) (lead_algR.toC [Pc, Pi]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def splitw_algL : CE := (.var 0)
def splitw_algR : CE := (.add (.var 1) (.add (.var 0) (.neg (.var 1))))

theorem splitw_alg (V P : C) : Eqv (V) (P + (V + -P)) := by
  have e : Eqv (splitw_algL.toC [V, P]) (splitw_algR.toC [V, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem q_L4 (L' : Nat) : Q.Eqv (qn (L' + 1) * (qn 4 * rho 0)) (qn (4 * (L' + 1))) := by
  unfold rho; generalize L' = l; pring

theorem q_L3 (L' : Nat) : Q.Eqv (invSucc L' * (qn (L' + 1) * invSucc 3)) (invSucc 3) := by
  generalize L' = l; pring

/-- `(P+1)/((c+1)(P+1)) = 1/(c+1)`. -/
theorem q_kg (c P : Nat) : Q.Eqv (qn (P + 1) * invSucc (c * (P + 1) + P)) (invSucc c) := by
  generalize c = a; generalize P = b; pring

theorem eps_algW (c : Nat) :
    Q.Eqv (invSucc (4 * c + 3) + invSucc (2 * c + 1) + invSucc (4 * c + 3)) (invSucc c) := by
  generalize c = a; pring

theorem ofQ_mulW (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) := R.ofQ_mulE a b

theorem one_mul_norm (X : C) : R.Eqv (R.ofQ 1 * n1 X) (n1 X) :=
  RE.eqv [n1 X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (1 * v 0) (v 0); generalize v 0 = x; pring

theorem one_mul_oneW : R.Eqv (R.ofQ 1 * R.ofQ 1) (R.ofQ 1) :=
  RE.eqvQ [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (by decide +kernel)

theorem zero_add_q (q : Q) : R.Eqv (R.ofQ q) (R.ofQ 0 + R.ofQ q) :=
  RE.eqv [] (e1 := .const q) (e2 := .add (.const 0) (.const q)) fun _ => by
    show Q.Eqv q (0 + q); generalize q = x; pring

theorem cRw_le (B N : Nat) : Q.Le (cR 0 B N + cR 0 B N) (qn (128 * B) * invSucc N) := by
  have h := qpw_half_le N
  unfold cR
  generalize qpw (invSucc 1) N = p at h
  refine Q.le_trans (Q.le_of_eqv' (show Q.Eqv _ (qn (128 * B) * p) by generalize B = b; pring))
    (Q.mul_le_mul_left' (Q.ofNat_nonneg _) h)

theorem fracW_le {a b c : Nat} (h : a * (c + 1) ≤ b + 1) : Q.Le (qn a * invSucc b) (invSucc c) :=
  Q.ofNat_mul_invSucc_le h

theorem pow_one_w : ∀ n, Eqv (pow (ofR (R.ofQ 1)) n) (ofR (R.ofQ 1))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_one_w n) (eqv_refl _)) (one_mul_eqv' _)

/-- `n1 V ≤ n1 P + n1 (V − P)`. -/
theorem norm_split_w (V P : C) : R.Le (n1 V) (n1 P + n1 (V + -P)) :=
  R.le_trans (R.le_of_eqv (n1_respects (splitw_alg V P))) (n1_add_le _ _)

theorem ds_db0 {u : C} (h : DS (ofR (R.ofQ 0)) 0 u) : DB (ofR (R.ofQ 0)) 0 u :=
  R.le_trans h (R.ofQ_le (by decide))

/-! ## Scalar multiples -/

theorem norm_smul_le {κ : C} (hκ : R.Le (n1 κ) (R.ofQ 1)) (X : C) : R.Le (n1 (κ * X)) (n1 X) :=
  R.le_trans (n1_mul_le κ X) (R.le_trans (R.mul_le_mul_right_r hκ (n1_nonneg X)) (R.le_of_eqv (one_mul_norm X)))

/-- `κF` with `|κ| ≤ 1`: the same moduli and bounds. -/
def HoloR.smul {r : Rct} {F F' : C → C} (h : HoloR r F F') (κ : C) (hκ : R.Le (n1 κ) (R.ofQ 1)) :
    HoloR r (fun z => κ * F z) (fun z => κ * F' z) :=
  ⟨h.ωd, h.ωF, h.ωF', h.B, h.B',
    fun k z hh hz hzh hle => R.le_trans (R.le_of_eqv (n1_respects (smul_der_alg κ _ _ _ _)))
      (R.le_trans (norm_smul_le hκ _) (h.der k z hh hz hzh hle)),
    fun k z w hz hw hle => R.le_trans (R.le_of_eqv (n1_respects (smul_sub_alg κ _ _)))
      (R.le_trans (norm_smul_le hκ _) (h.uF k z w hz hw hle)),
    fun k z w hz hw hle => R.le_trans (R.le_of_eqv (n1_respects (smul_sub_alg κ _ _)))
      (R.le_trans (norm_smul_le hκ _) (h.uF' k z w hz hw hle)),
    fun z hz => R.le_trans (norm_smul_le hκ _) (h.bF z hz),
    fun z hz => R.le_trans (norm_smul_le hκ _) (h.bF' z hz),
    fun e => mul_respects (eqv_refl _) (h.eF e),
    fun e => mul_respects (eqv_refl _) (h.eF' e)⟩

/-- The integrand `F'/F` does not see a scalar factor, where `|F| ≥ 1/(c+1)`. -/
theorem wF_smul {F F' : C → C} {κ z : C} {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hl : R.Le (R.ofQ (invSucc c)) (n1 (κ * F z))) (hl' : R.Le (R.ofQ (invSucc c)) (n1 (F z))) :
    Eqv (wF (fun z => κ * F z) (fun z => κ * F' z) (E' + 1) z) (wF F F' (E' + 1) z) :=
  have e3 : Eqv (invA (F z) ⟨c, hl'⟩) (κ * invA (κ * F z) ⟨c, hl⟩) :=
    inv_unique (mul_invA _ _) (eqv_trans (smul_inv_alg _ _ _) (mul_invA _ _))
  eqv_trans (mul_respects (eqv_refl _) (kern0_inv hE hl))
    (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (kern0_inv hE hl'))
      (eqv_trans (mul_respects (eqv_refl _) e3) (smul_inv_alg _ _ _))))

theorem bdlow_of_smul {r : Rct} {F : C → C} {κ : C} (hκ : R.Le (n1 κ) (R.ofQ 1)) {c : Nat}
    (hlow : BdLowF r (fun z => κ * F z) c) : BdLowF r F c :=
  fun t => ⟨R.le_trans (hlow t).1 (norm_smul_le hκ _), R.le_trans (hlow t).2.1 (norm_smul_le hκ _),
    R.le_trans (hlow t).2.2.1 (norm_smul_le hκ _), R.le_trans (hlow t).2.2.2 (norm_smul_le hκ _)⟩

/-- **The winding number is scale invariant.** -/
theorem windI_smul {r : Rct} {F F' : C → C} (h : HoloR r F F') {κ : C} (hκ : R.Le (n1 κ) (R.ofQ 1))
    {c E' M : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hlow : BdLowF r (fun z => κ * F z) c) :
    Eqv (windI (h.smul κ hκ) (E' + 1) hM) (windI h (E' + 1) hM) :=
  rint_congr_bd ((h.smul κ hκ).ucs (E' + 1)).2 (h.ucs (E' + 1)).2 hM hM
    (fun y t hy => by
      cases hy with
      | inl e => subst e; exact wF_smul hE (hlow t).1 (R.le_trans (hlow t).1 (norm_smul_le hκ _))
      | inr e => subst e; exact wF_smul hE (hlow t).2.1 (R.le_trans (hlow t).2.1 (norm_smul_le hκ _)))
    (fun x t hx => by
      cases hx with
      | inl e => subst e; exact wF_smul hE (hlow t).2.2.1 (R.le_trans (hlow t).2.2.1 (norm_smul_le hκ _))
      | inr e => subst e; exact wF_smul hE (hlow t).2.2.2 (R.le_trans (hlow t).2.2.2 (norm_smul_le hκ _)))

/-! ## Rescaling to the unit disc -/

/-- `L = L' + 1` and `1/L` as complex constants. -/
abbrev LcW (L' : Nat) : C := ofR (R.ofQ (qn (L' + 1)))
abbrev LiW (L' : Nat) : C := ofR (R.ofQ (invSucc L'))

/-- `u ↦ F(z₀ + L u)` and its derivative `L F'(z₀ + L u)`. -/
abbrev sclF (F : C → C) (z0 : C) (L' : Nat) (u : C) : C := F (z0 + LcW L' * u)
abbrev sclD (F' : C → C) (z0 : C) (L' : Nat) (u : C) : C := LcW L' * F' (z0 + LcW L' * u)

theorem norm_LcW (L' : Nat) (u : C) : R.Eqv (n1 (LcW L' * u)) (R.ofQ (qn (L' + 1)) * n1 u) :=
  R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))) (R.eqv_refl _))

theorem norm_LiW (L' : Nat) (u : C) : R.Eqv (n1 (LiW L' * u)) (R.ofQ (invSucc L') * n1 u) :=
  R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg _))) (R.eqv_refl _))

theorem LiW_LcW (L' : Nat) : Eqv (LiW L' * LcW L') (ofR (R.ofQ 1)) := eta_k L'
theorem LcW_LiW (L' : Nat) : Eqv (LcW L' * LiW L') (ofR (R.ofQ 1)) := eqv_trans (mul_comm' _ _) (eta_k L')

section Scale
variable {rB : Rct} {F F' : C → C} (hB : HoloR rB F F') (z0 : C) (L' : Nat)
  (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)

include hsub

theorem scl_mem {u : C} (hu : DB (ofR (R.ofQ 0)) 0 u) : rB.In (z0 + LcW L' * u) :=
  hsub _ (R.le_trans (R.le_of_eqv (n1_respects (scl_norm_alg z0 _ u))) (R.le_trans (R.le_of_eqv (norm_LcW L' u))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_of_eqv_of_le (R.eqv_symm (n1_respects (subzero_alg u))) hu))
      (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_L4 L')))))))

include hB

theorem scl_der :
    HasDerivOnD (DB (ofR (R.ofQ 0)) 0) (fun u _ => sclF F z0 L' u) (fun u _ => sclD F' z0 L' u)
      (fun k => hB.ωd (k * (L' + 1) + L') * (L' + 1) + L') := by
  intro k u h hu huh hle
  have hz : rB.In (z0 + LcW L' * u) := scl_mem z0 L' hsub hu
  have hzh : rB.In ((z0 + LcW L' * u) + LcW L' * h) :=
    Rct.In_respects (scl_arg_alg z0 _ u h) (scl_mem z0 L' hsub huh)
  have hle' : R.Le (n1 (LcW L' * h)) (R.ofQ (invSucc (hB.ωd (k * (L' + 1) + L')))) :=
    R.le_trans (R.le_of_eqv (norm_LcW L' h)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hle)
      (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_kg _ _)))))
  have d := hB.der (k * (L' + 1) + L') (z0 + LcW L' * u) (LcW L' * h) hz hzh hle'
  refine R.le_trans (R.le_of_eqv (n1_respects ?_)) (R.le_trans d ?_)
  · exact add_respects (add_respects (hB.eF (scl_arg_alg z0 _ u h)) (eqv_refl _)) (neg_respects (scl_lin_alg _ _ h))
  · refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) (R.le_of_eqv (norm_LcW L' h))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) ?_
    refine R.mul_le_mul_right_r ?_ (n1_nonneg h)
    exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_kg _ _))))

theorem scl_uc : ∀ k z w, DS (ofR (R.ofQ 0)) 0 z → DS (ofR (R.ofQ 0)) 0 w →
    R.Le (n1 (z + -w)) (R.ofQ (invSucc (hB.ωF k * (L' + 1) + L'))) →
    R.Le (n1 (sclF F z0 L' z + -sclF F z0 L' w)) (R.ofQ (invSucc k)) :=
  fun k z w hz hw hle => hB.uF k _ _ (scl_mem z0 L' hsub (ds_db0 hz)) (scl_mem z0 L' hsub (ds_db0 hw))
    (R.le_trans (R.le_of_eqv (n1_respects (scl_sub_alg z0 _ z w))) (R.le_trans (R.le_of_eqv (norm_LcW L' _))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hle)
        (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_kg _ _)))))))

theorem scl_bd : ∀ w, DB (ofR (R.ofQ 0)) 0 w → R.Le (n1 (sclF F z0 L' w)) (R.ofQ (qn hB.B)) :=
  fun _ hw => hB.bF _ (scl_mem z0 L' hsub hw)

theorem scl_bdS : ∀ w, DS (ofR (R.ofQ 0)) 0 w → R.Le (n1 (sclF F z0 L' w)) (R.ofQ (qn hB.B)) :=
  fun _ hw => hB.bF _ (scl_mem z0 L' hsub (ds_db0 hw))

theorem sclD_bd : ∀ w, DB (ofR (R.ofQ 0)) 0 w → R.Le (n1 (sclD F' z0 L' w)) (R.ofQ (qn ((L' + 1) * hB.B'))) :=
  fun _ hw => R.le_trans (R.le_of_eqv (norm_LcW L' _)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (hB.bF' _ (scl_mem z0 L' hsub hw))) (R.le_of_eqv (mq_mul _ _)))

omit hsub in
theorem scl_resp {a b : C} (e : Eqv a b) : Eqv (sclF F z0 L' a) (sclF F z0 L' b) :=
  hB.eF (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e))

omit hsub in
theorem sclD_resp {a b : C} (e : Eqv a b) : Eqv (sclD F' z0 L' a) (sclD F' z0 L' b) :=
  mul_respects (eqv_refl _) (hB.eF' (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e)))

/-- The Taylor coefficients of the rescaled function at `0`. -/
abbrev sclA : Nat → C := tcoef (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub)

/-- **The monic model in the original variable**: `p(z) = Lᴺ q((z − z₀)/L)`, `q` the model of `poly_approx`. -/
abbrev sclP (K N : Nat) : List C :=
  pshift (pscale (pow (LcW L') N) (pdil (LiW L') (mpoly (sclA hB z0 L' hsub) K N))) (-z0)

theorem sclP_length (K N : Nat) : (sclP hB z0 L' hsub K N).length = N + 1 := by
  rw [pshift_length, pscale_length, pdil_length, mpoly_length]

theorem sclP_lead (K N : Nat) : Eqv (pcoef (sclP hB z0 L' hsub K N) N) (ofR (R.ofQ 1)) :=
  eqv_trans (pshift_lead _ _ N (by rw [pscale_length, pdil_length, mpoly_length]))
    (eqv_trans (pcoef_pscale _ _ N) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (pcoef_pdil _ _ N)
      (mul_respects (eqv_refl _) (mpoly_lead _ K N))))
      (eqv_trans (lead_alg _ _) (eqv_trans (eqv_symm (pow_mul _ _ N))
        (eqv_trans (pow_respects (LcW_LiW L') N) (pow_one_w N))))))

end Scale

/-- The scalar `κ = η L^{−N}`. -/
abbrev sclK (L' K N : Nat) : C := ofR (R.ofQ (invSucc K)) * pow (LiW L') N

theorem norm_LiW_le (L' : Nat) : R.Le (n1 (LiW L')) (R.ofQ 1) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg L')))
    (R.ofQ_le (Q.invSucc_le_one L')))

theorem sclK_norm (L' K N : Nat) : R.Le (n1 (sclK L' K N)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (n1_ofR_mul_eqv _ _)) (R.le_trans (rmul_le2
    (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg K))) (R.ofQ_le (Q.invSucc_le_one K)))
    (R.le_trans (n1_pow_le_pw _ N) (R.pw_le_one (n1_nonneg _) (norm_LiW_le L') N))
    (R.ofQ_le (by decide)) (n1_nonneg _)) (R.le_of_eqv (one_mul_oneW)))

section Approx
variable {rB : Rct} {F F' : C → C} (hB : HoloR rB F F') (z0 : C) (L' : Nat)
  (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)

/-- **The model approximates `F`** on `n1 (z − z₀) ≤ L/4`, within `2 c_R(0, B, N) + 1/(K+1)`. -/
theorem scl_approx (K N : Nat) {z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3))) :
    R.Le (n1 (F z + -(sclK L' K N * peval (sclP hB z0 L' hsub K N) z)))
      (R.ofQ (cR 0 hB.B N + cR 0 hB.B N) + R.ofQ (invSucc K)) := by
  have hz4 : R.Le (n1 (LiW L' * (z + -z0) + -ofR (R.ofQ 0))) (R.ofQ (invSucc (4 * 0 + 3))) :=
    R.le_trans (R.le_of_eqv (n1_respects (subzero_alg _))) (R.le_trans (R.le_of_eqv (norm_LiW L' _))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hz)
        (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_L3 L'))))))
  have pa := poly_approx hz4 (scl_der hB z0 L' hsub) (scl_resp hB z0 L') (sclD_resp hB z0 L') (scl_bd hB z0 L' hsub)
    (sclD_bd hB z0 L' hsub) (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) K N
  refine R.le_trans (R.le_of_eqv (n1_respects (add_respects ?_ (neg_respects ?_)))) pa
  · exact hB.eF (eqv_symm (eqv_trans (sclback_alg z0 _ _ z) (eqv_trans (add_respects (eqv_refl _)
      (mul_respects (LcW_LiW L') (eqv_refl _))) (one_sub_alg z0 z))))
  · exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (peval_pshift _ _ z) (eqv_trans (peval_pscale _ _ _)
      (mul_respects (eqv_refl _) (eqv_trans (peval_pdil _ _ _) (peval_respects_arg _ (arg_alg _ z0 z)))))))
      (eqv_trans (kappa_alg _ _ _ _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_trans
        (eqv_symm (pow_mul _ _ N)) (eqv_trans (pow_respects (LiW_LcW L') N) (pow_one_w N))) (eqv_refl _))
        (one_mul_eqv' _))))

end Approx

/-! ## The winding number is a natural number -/

/-- **Nonnegativity of the winding number**: `F` with a derivative on a rectangle `rB` containing the
  disc `n1 (z − z₀) ≤ 4L`, the rectangle `r` inside the disc `n1 (z − z₀) ≤ L/4`, `|F| ≥ 1/(c+1)` on `∂r`;
  then `∮_{∂r} F'/F = 2πi · n` with `n : Nat`. -/
theorem wind_nonneg {r rB : Rct} {F F' : C → C} (hF : HoloR r F F') (hB : HoloR rB F F') {z0 : C} {L' : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3)))
    (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)
    {c E' M : Nat} (hE : 2 * (2 * (2 * c + 1) + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hlow : BdLowF r F c) :
    ∃ n : Nat, Eqv (windI hF (E' + 1) hM) (c2pi * ofR (R.ofQ (qn n))) := by
  have hκ := sclK_norm L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)
  have hN : 128 * hB.B * (2 * (4 * c + 3) + 1 + 1) ≤ 128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1 + 1 :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  have herr : ∀ z, r.In z → R.Le (n1 (F z + -(sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z)))
      (R.ofQ (invSucc (4 * c + 3))) := fun z hz =>
    R.le_trans (scl_approx hB z0 L' hsub _ _ (hin z hz)) (R.le_trans (R.add_le_add
      (R.ofQ_le (Q.le_trans (cRw_le _ _) (fracW_le hN))) (R.le_refl _))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double (4 * c + 3))))))
  have hbd : ∀ z, r.In z → R.Le (R.ofQ (invSucc c)) (n1 (F z)) →
      R.Le (n1 (F z + -(sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
        peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z)) + R.ofQ (invSucc (2 * c + 1)))
        (n1 (sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
          peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z)) := fun z hz hl => by
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * c + 3))) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (herr z hz) (R.le_refl _)) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)
      (R.ofQ_eqv (eps_algW c)))) ?_
    exact R.le_trans hl (R.le_trans (norm_split_w _ _) (R.add_le_add (R.le_refl _) (herr z hz)))
  have hR : BdRou r F (fun z => sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z) (2 * c + 1) := fun t =>
    ⟨hbd _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t) (hlow t).1,
     hbd _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t) (hlow t).2.1,
     hbd _ (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t) (hlow t).2.2.1,
     hbd _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩
  have hlowG : BdLowF r (fun z => sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z) (2 * c + 1) := fun t =>
    ⟨R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).2.2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (n1_nonneg _) (R.le_refl _))) (hR t).2.2.2⟩
  have e1 := rouche hF ((polyHolo (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) hM).smul _ hκ)
    hE hM hM1 hR
  have e2 := windI_smul (polyHolo (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) hM) hκ hE hM hlowG
  have e3 := poly_count hM hM1 (sclP_length hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1))
    (sclP_lead hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) (bdlow_of_smul hκ hlowG) hE
  exact ⟨_, eqv_trans e1 (eqv_trans e2 e3)⟩

end C

end TDLean.PureReal
