/-
  TDLean.PureReal.CPoly308 -- **H160: operations on complex polynomials, with no axioms at all** (the parts of
  `TDLean.Constructive.CxPoly` the height-308 chain uses, beyond H100), toward the fundamental theorem of algebra.

  * Multiplication by a constant (`C.pscale`) and by `c + X` (`C.pmulLin`), **the Taylor shift** `w ↦ p(c + w)`
    (`C.pshift`, `C.peval_pshift`), coefficients (`C.pcoef`, `C.pcoef_padd`, `C.pcoef_pscale`, `C.pcoef_ge`).
  * Lengths: `C.pscale_length`, `C.pmulLin_length`, `C.pshift_length` (through `C.padd_length_of_le`, without the
    core lemmas on `Nat.max`); the shift keeps the leading coefficient (`C.pshift_lead`) and has constant term `p(c)`
    (`C.pshift_const`).
  * `p(x) = Σ_{j ≤ N} pcoef p j · xʲ` when the list has at most `N + 1` entries (`C.peval_dsum`).

  Guards: `TDLean/Audit/PureRealWave200.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiSym308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- Multiplication by a constant. -/
def pscale (c : C) : List C → List C
  | [] => []
  | a :: p => (c * a) :: pscale c p

/-- Multiplication by `c + X`. -/
def pmulLin (c : C) (p : List C) : List C := padd (pscale c p) (ofR (R.ofQ 0) :: p)

/-- **The Taylor shift**: the coefficients of `w ↦ p(c + w)`. -/
def pshift : List C → C → List C
  | [], _ => []
  | a :: p, c => padd [a] (pmulLin c (pshift p c))

/-- The `j`-th coefficient (zero beyond the list). -/
def pcoef : List C → Nat → C
  | [], _ => ofR (R.ofQ 0)
  | a :: _, 0 => a
  | _ :: p, j + 1 => pcoef p j

def pi3L : CE := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 0) (.var 3)))
def pi3R : CE := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))

theorem pi3 (c a x P : C) : Eqv (c * a + x * (c * P)) (c * (a + x * P)) := by
  have e : Eqv (pi3L.toC [c, a, x, P]) (pi3R.toC [c, a, x, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pi4L : CE := .add (.mul (.var 0) (.var 1)) (.add (.ofQ 0) (.mul (.var 2) (.var 1)))
def pi4R : CE := .mul (.add (.var 0) (.var 2)) (.var 1)

theorem pi4 (c E x : C) : Eqv (c * E + (ofR (R.ofQ 0) + x * E)) ((c + x) * E) := by
  have e : Eqv (pi4L.toC [c, E, x]) (pi4R.toC [c, E, x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pi5L : CE := .add (.add (.var 0) (.mul (.var 1) (.ofQ 0))) (.mul (.add (.var 2) (.var 1)) (.var 3))
def pi5R : CE := .add (.var 0) (.mul (.add (.var 2) (.var 1)) (.var 3))

theorem pi5 (a w c E : C) : Eqv ((a + w * ofR (R.ofQ 0)) + (c + w) * E) (a + (c + w) * E) := by
  have e : Eqv (pi5L.toC [a, w, c, E]) (pi5R.toC [a, w, c, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pi7L : CE := .add (.var 0) (.mul (.ofQ 0) (.var 1))

theorem pi7 (a P : C) : Eqv (a + ofR (R.ofQ 0) * P) a := by
  have e : Eqv (pi7L.toC [a, P]) ((CE.var 0).toC [a, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pi9L : CE := .mul (.var 0) (.mul (.var 1) (.var 2))
def pi9R : CE := .mul (.var 1) (.mul (.var 2) (.var 0))

theorem pi9 (x b y : C) : Eqv (x * (b * y)) (b * (y * x)) := by
  have e : Eqv (pi9L.toC [x, b, y]) (pi9R.toC [x, b, y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pi11L : CE := .add (.mul (.var 0) (.ofQ 0)) (.var 1)

theorem pi11 (c L : C) : Eqv (c * ofR (R.ofQ 0) + L) L := by
  have e : Eqv (pi11L.toC [c, L]) ((CE.var 1).toC [c, L]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem peval_pscale (c : C) : ∀ (p : List C) (x : C), Eqv (peval (pscale c p) x) (c * peval p x)
  | [], _ => eqv_symm (mul_zero_eqv _)
  | _ :: p, x => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (peval_pscale c p x)))
      (pi3 _ _ _ _)

theorem peval_pmulLin (c : C) (p : List C) (x : C) :
    Eqv (peval (pmulLin c p) x) ((c + x) * peval p x) :=
  eqv_trans (peval_padd _ _ x) (eqv_trans (add_respects (peval_pscale c p x) (eqv_refl _)) (pi4 _ _ _))

/-- **`peval (pshift p c) w = peval p (c + w)`.** -/
theorem peval_pshift : ∀ (p : List C) (c w : C), Eqv (peval (pshift p c) w) (peval p (c + w))
  | [], _, _ => eqv_refl _
  | a :: p, c, w => by
    refine eqv_trans (peval_padd _ _ w) (eqv_trans (add_respects (eqv_refl _) (eqv_trans
      (peval_pmulLin c _ w) (mul_respects (eqv_refl _) (peval_pshift p c w)))) (pi5 _ _ _ _))

/-- The value at `0` is the constant coefficient. -/
theorem peval_zero : ∀ (p : List C), Eqv (peval p (ofR (R.ofQ 0))) (pcoef p 0)
  | [] => eqv_refl _
  | _ :: _ => pi7 _ _

/-- **The constant term of the shift is `p(c)`.** -/
theorem pshift_const (p : List C) (c : C) : Eqv (pcoef (pshift p c) 0) (peval p c) :=
  eqv_trans (eqv_symm (peval_zero _)) (eqv_trans (peval_pshift p c _) (peval_respects_arg p (pi6 c)))

theorem pcoef_padd : ∀ (p q : List C) (j : Nat), Eqv (pcoef (padd p q) j) (pcoef p j + pcoef q j)
  | [], _, _ => eqv_symm (pi1 _)
  | _ :: _, [], _ => eqv_symm (pi6 _)
  | _ :: _, _ :: _, 0 => eqv_refl _
  | _ :: p, _ :: q, j + 1 => pcoef_padd p q j

theorem pcoef_pscale (c : C) : ∀ (p : List C) (j : Nat), Eqv (pcoef (pscale c p) j) (c * pcoef p j)
  | [], _ => eqv_symm (mul_zero_eqv _)
  | _ :: _, 0 => eqv_refl _
  | _ :: p, j + 1 => pcoef_pscale c p j

theorem pcoef_ge : ∀ (p : List C) (j : Nat), p.length ≤ j → pcoef p j = ofR (R.ofQ 0)
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, j + 1, h => pcoef_ge p j (Nat.le_of_succ_le_succ h)

/-- The length of a sum with a longer second summand. -/
theorem padd_length_of_le : ∀ (p q : List C), p.length ≤ q.length → (padd p q).length = q.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, _ :: q, h => congrArg (· + 1) (padd_length_of_le p q (Nat.le_of_succ_le_succ h))

theorem pscale_length (c : C) : ∀ (p : List C), (pscale c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg (· + 1) (pscale_length c p)

theorem pmulLin_length (c : C) (p : List C) : (pmulLin c p).length = p.length + 1 := by
  unfold pmulLin
  rw [padd_length_of_le _ _ (by rw [pscale_length]; exact Nat.le_succ _)]
  rfl

/-- **The shift keeps the length.** -/
theorem pshift_length (c : C) : ∀ (p : List C), (pshift p c).length = p.length
  | [] => rfl
  | a :: p => by
    show (padd [a] (pmulLin c (pshift p c))).length = p.length + 1
    have h : [a].length ≤ (pmulLin c (pshift p c)).length := by
      rw [pmulLin_length]; exact Nat.succ_le_succ (Nat.zero_le _)
    rw [padd_length_of_le _ _ h, pmulLin_length, pshift_length c p]

/-- **The shift keeps the leading coefficient.** -/
theorem pshift_lead (c : C) : ∀ (p : List C) (m : Nat), p.length = m + 1 →
    Eqv (pcoef (pshift p c) m) (pcoef p m)
  | [], _, h => Nat.noConfusion h
  | [a], 0, _ => pi6 a
  | _ :: _ :: p, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | a :: p, m + 1, h => by
    have hp : p.length = m + 1 := Nat.succ.inj h
    have e1 := pcoef_padd [a] (pmulLin c (pshift p c)) (m + 1)
    have e2 := pcoef_padd (pscale c (pshift p c)) (ofR (R.ofQ 0) :: pshift p c) (m + 1)
    have e3 := pcoef_pscale c (pshift p c) (m + 1)
    have e4 : pcoef (pshift p c) (m + 1) = ofR (R.ofQ 0) :=
      pcoef_ge _ _ (by rw [pshift_length, hp]; exact Nat.le_refl _)
    have ih := pshift_lead c p m hp
    show Eqv (pcoef (padd [a] (pmulLin c (pshift p c))) (m + 1)) (pcoef p m)
    refine eqv_trans e1 (eqv_trans (pi1 _) (eqv_trans e2 (eqv_trans (add_respects (eqv_trans e3
      (by rw [e4]; exact eqv_refl _)) (eqv_refl _)) (eqv_trans (pi11 c _) ih))))

theorem dsum_zeros : ∀ N, Eqv (dsum (fun _ => ofR (R.ofQ 0)) N) (ofR (R.ofQ 0))
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_zeros N) (eqv_refl _)) (pi6 _)

/-- **`peval p x = Σ_{j ≤ N} pcoef p j · xʲ`** whenever the list has at most `N + 1` entries. -/
theorem peval_dsum : ∀ (p : List C) (x : C) (N : Nat), p.length ≤ N + 1 →
    Eqv (peval p x) (dsum (fun j => pcoef p j * pow x j) N)
  | [], x, N, _ => eqv_symm (eqv_trans (dsum_respects (fun j => eqv_trans (mul_comm _ _)
      (mul_zero_eqv _)) N) (dsum_zeros N))
  | [a], x, 0, _ => eqv_trans (add_respects (eqv_refl a) (mul_zero_eqv x)) (eqv_trans (pi6 a)
      (eqv_symm (mul_one_eqv a)))
  | _ :: _ :: p, _, 0, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | a :: p, x, M + 1, h => by
    have ih := peval_dsum p x M (Nat.le_of_succ_le_succ h)
    refine eqv_trans ?_ (eqv_symm (dsum_succ _ M))
    refine add_respects (eqv_symm (mul_one_eqv a)) (eqv_trans (mul_respects (eqv_refl _) ih)
      (eqv_trans (eqv_symm (dsum_cmul x _ M)) (dsum_respects (fun j => pi9 x _ _) M)))

end C

end TDLean.PureReal
