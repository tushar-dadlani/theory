/-
  TDLean.PureReal.CPoly -- **H100: complex polynomials as coefficient lists, with no axioms at all** (the parts of
  `TDLean.Constructive.CxPoly`, `CxRoot`, `CxKnSel`, `CxKnDesc`, `CxPolyBd`, `CxFTA`, `CxWindVal`, `CxWindPoly`,
  `CxRouchePoly` the RH chain uses): Horner evaluation (`C.peval`), sums (`C.peval_padd`), the bound
  `‖p(x)‖ ≤ S(p)(ρ+1)^{len p}` on a ball (`C.peval_bound`), the Lipschitz bound (`C.peval_lip`), the formal derivative
  with `|p(z+h) − p(z) − p'(z)h| ≤ D_p|h|²` (`C.pder`, `C.peval_D`); and small real facts: `x_N − 1/(N+1) ≤ x ≤
  x_N + 1/(N+1)` (`R.lower_seq`, `R.upper_seq`), `xᵃ⁺ᵇ = xᵃxᵇ` (`R.pw_add`), `1 ≤ xᵐ` for `x ≥ 1` (`R.pw_ge_one`),
  `‖z‖² ≤ 2|z|²` (`C.norm_sq_le_two`), `|z|² ≥ 1/(e+1) ⇒ ‖z‖ ≥ 1/(e+1)` (`C.norm_ge_of_normSq`).
  Changed from the original: `C.padd` is defined here (the tower's `padd` are the normal-form sums of the ring tactics,
  in other namespaces).

  Guards: `TDLean/Audit/PureRealWave140.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHardyZ

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Real facts -/

theorem R.lower_seq (x : R) (N : Nat) : R.Le (R.ofQ (x.seq N) + -R.ofQ (invSucc N)) x := by
  have h := R.abs_sub_seq x N
  have h2 : R.Le (-(x + -R.ofQ (x.seq N))) (R.ofQ (invSucc N)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) h
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h2)) (R.le_of_eqv ?_)
  exact RE.eqv [x, R.ofQ (x.seq N)] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1))))))
    (e2 := .var 0) fun v => by
      show Q.Eqv (v 1 + -(-(v 0 + -v 1))) (v 0)
      generalize v 0 = a; generalize v 1 = b; pring

theorem R.upper_seq (x : R) (N : Nat) : R.Le x (R.ofQ (x.seq N) + R.ofQ (invSucc N)) := by
  have h := R.le_trans (R.le_abs_self' _) (R.abs_sub_seq x N)
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) h)
  exact RE.eqv [x, R.ofQ (x.seq N)] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by
      show Q.Eqv (v 0) (v 1 + (v 0 + -v 1))
      generalize v 0 = a; generalize v 1 = b; pring

theorem R.pw_add (x : R) (a : Nat) : ∀ b, R.Eqv (R.pw x (a + b)) (R.pw x a * R.pw x b)
  | 0 => RE.eqv [R.pw x a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = c; pring
  | b + 1 => R.eqv_trans (R.mul_respects (R.pw_add x a b) (R.eqv_refl _)) (RE.eqv [R.pw x a, R.pw x b, x]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv (v 0 * v 1 * v 2) (v 0 * (v 1 * v 2))
        generalize v 0 = c; generalize v 1 = d; generalize v 2 = e; pring)

theorem R.pw_ge_one {x : R} (hx : R.Le (R.ofQ 1) x) : ∀ m, R.Le (R.ofQ 1) (R.pw x m)
  | 0 => R.le_refl _
  | m + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1))
      fun _ => show Q.Eqv 1 (1 * 1) by decide)) (rmul_le2 (R.pw_ge_one hx m) hx (R.le_trans (R.ofQ_le
        (show Q.Le 0 1 by decide)) (R.pw_ge_one hx m)) (R.ofQ_le (show Q.Le 0 1 by decide)))

theorem R.neg_le_abs (X : R) : R.Le (-X) (R.abs X) := R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv X))

theorem le_bound_mq (x : R) : R.Le x (R.ofQ (qn (R.bound x))) := R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

/-! ## `normSq` and `n1` -/

theorem normSq_le_norm_sq (z : C) : R.Le (normSq z) (n1 z * n1 z) := normSq_le_sq z

/-- `|z|² ≥ 1/(e+1)` gives `‖z‖ ≥ 1/(e+1)`. -/
theorem norm_ge_of_normSq {z : C} {e : Nat} (h : R.Le (R.ofQ (invSucc e)) (normSq z)) :
    R.Le (R.ofQ (invSucc e)) (n1 z) := by
  refine R.le_cases (n1 z + -R.ofQ 1) (fun h1 => ?_) (fun h1 => ?_)
  · have hn1 : R.Le (n1 z) (R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqv [n1 z] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) fun v => by
        show Q.Eqv (v 0) (v 0 + -1 + 1)
        generalize v 0 = a; pring)) (R.le_trans (R.add_le_add h1
        (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1) fun _ =>
          show Q.Eqv (0 + 1) 1 by decide)))
    exact R.le_trans h (R.le_trans (normSq_le_sq z) (R.le_trans (R.mul_le_mul_left (n1_nonneg z) hn1)
      (R.le_of_eqv (RE.eqv [n1 z] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
        show Q.Eqv (v 0 * 1) (v 0)
        generalize v 0 = a; pring))))
  · refine R.le_trans (R.ofQ_le (Q.invSucc_le_one e)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun _ => show Q.Eqv 1 (0 + 1) by decide)) (R.le_trans (R.add_le_add h1 (R.le_refl _))
        (R.le_of_eqv (RE.eqv [n1 z] (e1 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) (e2 := .var 0) fun v => by
          show Q.Eqv (v 0 + -1 + 1) (v 0)
          generalize v 0 = a; pring))))

theorem norm_sq_le_two (z : C) : R.Le (n1 z * n1 z) (R.ofQ (qn 2) * normSq z) := by
  change R.Le ((R.abs z.re + R.abs z.im) * (R.abs z.re + R.abs z.im)) (R.ofQ (qn 2) * (z.re * z.re + z.im * z.im))
  have hY := R.mul_self_nonneg (R.abs z.re + -R.abs z.im)
  refine R.le_trans (R.le_trans (R.le_of_eqv (add_zero_sid _)) (R.add_le_add (R.le_refl _) hY)) (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [R.abs z.re, R.abs z.im]
    (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
    (e2 := .mul (.const (qn 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by
      show Q.Eqv ((v 0 + v 1) * (v 0 + v 1) + (v 0 + -v 1) * (v 0 + -v 1)) (qn 2 * (v 0 * v 0 + v 1 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring)
    (R.mul_respects (R.eqv_refl _) (R.add_respects (st_abs_sq _) (st_abs_sq _)))

/-! ## Polynomials -/

/-- Horner evaluation of a coefficient list `[a₀, a₁, …]`. -/
def peval : List C → C → C
  | [], _ => ofR (R.ofQ 0)
  | a :: p, x => a + x * peval p x

/-- Coefficientwise sum. -/
def padd : List C → List C → List C
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def pi1L : CE := .add (.ofQ 0) (.var 0)

theorem pi1 (q : C) : Eqv (ofR (R.ofQ 0) + q) q := by
  have e : Eqv (pi1L.toC [q]) ((CE.var 0).toC [q]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pi2L : CE := .add (.add (.var 0) (.var 1)) (.mul (.var 2) (.add (.var 3) (.var 4)))
def pi2R : CE := .add (.add (.var 0) (.mul (.var 2) (.var 3))) (.add (.var 1) (.mul (.var 2) (.var 4)))

theorem pi2 (a b x P Q : C) : Eqv ((a + b) + x * (P + Q)) ((a + x * P) + (b + x * Q)) := by
  have e : Eqv (pi2L.toC [a, b, x, P, Q]) (pi2R.toC [a, b, x, P, Q]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pi6L : CE := .add (.var 0) (.ofQ 0)

theorem pi6 (q : C) : Eqv (q + ofR (R.ofQ 0)) q := by
  have e : Eqv (pi6L.toC [q]) ((CE.var 0).toC [q]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem peval_padd : ∀ (p q : List C) (x : C), Eqv (peval (padd p q) x) (peval p x + peval q x)
  | [], q, x => eqv_symm (pi1 _)
  | a :: p, [], x => eqv_symm (pi6 _)
  | a :: p, b :: q, x => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (peval_padd p q x))) (pi2 _ _ _ _ _)

theorem peval_respects_arg : ∀ (p : List C) {x y : C}, Eqv x y → Eqv (peval p x) (peval p y)
  | [], _, _, _ => eqv_refl _
  | a :: p, _, _, h => add_respects (eqv_refl _) (mul_respects h (peval_respects_arg p h))

/-! ## Bounds on a ball (`CxPolyBd`) -/

/-- The coefficient sum `Σ ‖a_j‖`. -/
def pS : List C → R
  | [] => R.ofQ 0
  | a :: p => n1 a + pS p

theorem pS_nonneg : ∀ p, R.Le (R.ofQ 0) (pS p)
  | [] => R.le_refl _
  | a :: p => R.add_nn (n1_nonneg a) (pS_nonneg p)

def plip_algL : CE := .add (.add (.var 0) (.mul (.var 1) (.var 3))) (.neg (.add (.var 0) (.mul (.var 2) (.var 4))))
def plip_algR : CE := .add (.mul (.var 1) (.add (.var 3) (.neg (.var 4)))) (.mul (.add (.var 1) (.neg (.var 2))) (.var 4))

theorem plip_alg (a x y P Q : C) : Eqv ((a + x * P) + -(a + y * Q)) (x * (P + -Q) + (x + -y) * Q) := by
  have e : Eqv (plip_algL.toC [a, x, y, P, Q]) (plip_algR.toC [a, x, y, P, Q]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **Values on a ball**: `‖p(x)‖ ≤ S(p)(ρ+1)^{len p}` for `‖x‖ ≤ ρ`. -/
theorem peval_bound {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ (p : List C) (x : C), R.Le (n1 x) ρ →
    R.Le (n1 (peval p x)) (pS p * R.pw (ρ + R.ofQ 1) p.length)
  | [], _, _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_refl _))) (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .mul (.const 0) (.const 1)) fun _ => show Q.Eqv 0 (0 * 1) by decide))
  | a :: p, x, hx => by
    have h1 : R.Le (R.ofQ 1) (ρ + R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun _ => show Q.Eqv 1 (0 + 1) by decide)) (R.add_le_add hρ (R.le_refl _))
    have ih := peval_bound hρ p x hx
    have hP1 := R.pw_ge_one h1 (p.length + 1)
    have hB0 := R.mul_nonneg (pS_nonneg p) (R.pw_nonneg (R.le_trans (R.ofQ_le (show Q.Le 0 1 by decide)) h1) p.length)
    refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (n1_mul_le _ _)
      (rmul_le2 hx ih (R.le_trans (n1_nonneg x) hx) (n1_nonneg _)))) ?_)
    show R.Le _ ((n1 a + pS p) * (R.pw (ρ + R.ofQ 1) p.length * (ρ + R.ofQ 1)))
    refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [n1 a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by
        show Q.Eqv (v 0) (v 0 * 1)
        generalize v 0 = c; pring)) (R.mul_le_mul_left (n1_nonneg a) hP1))
      (R.le_trans (R.le_of_eqv (RE.eqv [ρ, pS p * R.pw (ρ + R.ofQ 1) p.length] (e1 := .mul (.var 0) (.var 1))
        (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) fun v => by
          show Q.Eqv (v 0 * v 1) (v 0 * v 1 + 0)
          generalize v 0 = c; generalize v 1 = d; pring)) (R.add_le_add (R.le_refl _) hB0))) (R.le_of_eqv ?_)
    exact RE.eqv [n1 a, pS p, R.pw (ρ + R.ofQ 1) p.length, ρ]
      (e1 := .add (.mul (.var 0) (.mul (.var 2) (.add (.var 3) (.const 1))))
        (.add (.mul (.var 3) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.add (.var 3) (.const 1)))) fun v => by
        show Q.Eqv (v 0 * (v 2 * (v 3 + 1)) + (v 3 * (v 1 * v 2) + v 1 * v 2)) ((v 0 + v 1) * (v 2 * (v 3 + 1)))
        generalize v 0 = c; generalize v 1 = d; generalize v 2 = e; generalize v 3 = f; pring

/-- The Lipschitz constant on the ball of radius `ρ`. -/
def Lp : List C → R → R
  | [], _ => R.ofQ 0
  | _ :: p, ρ => ρ * Lp p ρ + pS p * R.pw (ρ + R.ofQ 1) p.length

/-- **Polynomials are Lipschitz on balls.** -/
theorem peval_lip {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ (p : List C) (x y : C), R.Le (n1 x) ρ → R.Le (n1 y) ρ →
    R.Le (n1 (peval p x + -peval p y)) (Lp p ρ * n1 (x + -y))
  | [], _, _, _, _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.mul_nonneg (R.le_refl _) (n1_nonneg _))
  | a :: p, x, y, hx, hy => by
    have ih := peval_lip hρ p x y hx hy
    have hb := peval_bound hρ p y hy
    refine R.le_of_eqv_of_le (n1_respects (plip_alg _ _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_trans (n1_mul_le _ _) (rmul_le2 hx ih (R.le_trans (n1_nonneg x) hx) (n1_nonneg _)))
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) hb))) (R.le_of_eqv ?_)))
    exact RE.eqv [ρ, Lp p ρ, n1 (x + -y), pS p * R.pw (ρ + R.ofQ 1) p.length]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.add (.mul (.var 0) (.var 1)) (.var 3)) (.var 2)) fun v => by
        show Q.Eqv (v 0 * (v 1 * v 2) + v 2 * v 3) ((v 0 * v 1 + v 3) * v 2)
        generalize v 0 = c; generalize v 1 = d; generalize v 2 = e; generalize v 3 = f; pring

/-! ## The formal derivative (`CxWindPoly`, `CxRouchePoly`) -/

/-- **The formal derivative**: `(a + x P)' = P + x P'`. -/
def pder : List C → List C
  | [] => []
  | _ :: P => padd P (ofR (R.ofQ 0) :: pder P)

theorem peval_pder_cons (a : C) (P : List C) (x : C) :
    Eqv (peval (pder (a :: P)) x) (peval P x + x * peval (pder P) x) :=
  eqv_trans (peval_padd _ _ _) (add_respects (eqv_refl _) (pi1 _))

def pdDL : CE := .add (.add (.add (.var 0) (.mul (.add (.var 1) (.var 2)) (.var 3))) (.neg (.add (.var 0) (.mul (.var 1) (.var 4)))))
  (.neg (.mul (.add (.var 4) (.mul (.var 1) (.var 5))) (.var 2)))
def pdDR : CE := .add (.mul (.var 2) (.add (.var 3) (.neg (.var 4))))
  (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 2)))))

theorem pdD (a z h P1 P0 Q0 : C) : Eqv ((a + (z + h) * P1) + -(a + z * P0) + -((P0 + z * Q0) * h))
    (h * (P1 + -P0) + z * ((P1 + -P0) + -(Q0 * h))) := by
  have e : Eqv (pdDL.toC [a, z, h, P1, P0, Q0]) (pdDR.toC [a, z, h, P1, P0, Q0]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pdD0L : CE := .add (.add (.ofQ 0) (.neg (.ofQ 0))) (.neg (.mul (.ofQ 0) (.var 0)))

theorem pdD0 (h : C) : Eqv (ofR (R.ofQ 0) + -ofR (R.ofQ 0) + -(ofR (R.ofQ 0) * h)) (ofR (R.ofQ 0)) := by
  have e : Eqv (pdD0L.toC [h]) ((CE.ofQ 0).toC [h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zh_subL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 0))

theorem zh_sub (z h : C) : Eqv ((z + h) + -z) h := by
  have e : Eqv (zh_subL.toC [z, h]) ((CE.var 1).toC [z, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- The constant `D_p` of the derivative remainder on the ball of radius `ρ`. -/
def Dc : List C → R → R
  | [], _ => R.ofQ 0
  | _ :: P, ρ => Lp P ρ + ρ * Dc P ρ

/-- **`p' = pder p`**: `|p(z+h) − p(z) − p'(z)h| ≤ D_p |h|²` for `z, z + h` in the ball. -/
theorem peval_D {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ (p : List C) (z h : C), R.Le (n1 z) ρ → R.Le (n1 (z + h)) ρ →
    R.Le (n1 (peval p (z + h) + -peval p z + -(peval (pder p) z * h))) (Dc p ρ * (n1 h * n1 h))
  | [], _, h, _, _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (pdD0 h)))
      (R.le_of_eqv (RE.eqv [n1 h] (e1 := .const 0) (e2 := .mul (.const 0) (.mul (.var 0) (.var 0))) fun v => by
        show Q.Eqv 0 (0 * (v 0 * v 0))
        generalize v 0 = c; pring))
  | a :: P, z, h, hz, hzh => by
    have ih := peval_D hρ P z h hz hzh
    have hl := peval_lip hρ P (z + h) z hzh hz
    have e1 : Eqv (peval (a :: P) (z + h) + -peval (a :: P) z + -(peval (pder (a :: P)) z * h))
        (h * (peval P (z + h) + -peval P z) + z * ((peval P (z + h) + -peval P z) + -(peval (pder P) z * h))) :=
      eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (peval_pder_cons a P z) (eqv_refl _))))
        (pdD _ _ _ _ _ _)
    have k1 : R.Le (n1 (h * (peval P (z + h) + -peval P z))) (n1 h * (Lp P ρ * n1 h)) :=
      R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _)
        (R.le_trans hl (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_respects (zh_sub z h))))))
    have k2 : R.Le (n1 (z * ((peval P (z + h) + -peval P z) + -(peval (pder P) z * h)))) (ρ * (Dc P ρ * (n1 h * n1 h))) :=
      R.le_trans (n1_mul_le _ _) (rmul_le2 hz ih hρ (n1_nonneg _))
    refine R.le_trans (R.le_of_eqv (n1_respects e1)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add k1 k2)
      (R.le_of_eqv ?_)))
    show R.Eqv _ ((Lp P ρ + ρ * Dc P ρ) * (n1 h * n1 h))
    exact RE.eqv [n1 h, Lp P ρ, ρ, Dc P ρ] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 0)))
        (.mul (.var 2) (.mul (.var 3) (.mul (.var 0) (.var 0)))))
      (e2 := .mul (.add (.var 1) (.mul (.var 2) (.var 3))) (.mul (.var 0) (.var 0))) fun v => by
        show Q.Eqv (v 0 * (v 1 * v 0) + v 2 * (v 3 * (v 0 * v 0))) ((v 1 + v 2 * v 3) * (v 0 * v 0))
        generalize v 0 = c; generalize v 1 = d; generalize v 2 = e; generalize v 3 = f; pring

end C

end TDLean.PureReal
