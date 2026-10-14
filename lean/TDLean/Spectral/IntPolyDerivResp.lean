/-
  TDLean.Spectral.IntPolyDerivResp

  ORACLE: spectral-theory/IntPolyDerivResp.v

  WHAT IS PROVED. For coefficient lists `poly = List ℤ` (Rocq `IntPoly`): the polynomial identity
  theorem over `ℤ` — equal evaluations at every integer give equal coefficients
  (`eval_ext_coeff_Z`) and conversely (`coeff_ext_eval_Z`, with `peval_all_zero`); the
  coefficients of the formal derivative `coeff (pderiv p) i = (i+1)·coeff p (i+1)`
  (`pcoeff_pderiv`, `pcoeff_pderiv_aux`); hence the derivative respects functional equality
  (`pderiv_resp_eval`). All 6 Rocq results are ported.

  MATHLIB IDENTIFICATIONS (through `IntPoly.toPoly : poly → ℤ[X]`, `PolyDiv.coeff_eq`,
  `IntPolyDeriv.toPoly_pderiv`).
  * `eval_ext_coeff_Z` is `Polynomial.funext` over the infinite domain `ℤ`
    (`IntPoly.toPoly_eq_iff`): `(∀ a, eval p a = eval q a) ↔ toPoly p = toPoly q`
    (`eval_ext_iff_toPoly_eq`).
  * `pcoeff_pderiv` is `Polynomial.coeff_derivative`.
  * `pderiv_resp_eval` says that `pderiv` descends to the quotient `IntPoly.quotEquiv`
    (`poly / (equal evaluations) ≃ ℤ[X]`) and is `Polynomial.derivative` there
    (`toPoly_pderiv_eq_derivative`; `derivativeQuot_eq`).

  FINDINGS. All true as stated; nothing vacuous. Rocq proves the ℤ identity theorem by
  embedding into ℚ[X]; mathlib's `Polynomial.funext` needs only an infinite integral domain.
  Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.IntPoly
import TDLean.Spectral.IntPolyDeriv
import TDLean.Spectral.PolyDiv
import TDLean.Spectral.PolyMonic
import TDLean.Spectral.QPolyTransfer
import TDLean.Spectral.QPolyEmbed
import TDLean.Spectral.QPolyDeriv
import TDLean.Spectral.CyclotomicProd

namespace TDLean.Spectral.IntPolyDerivResp

open Polynomial
open TDLean.Spectral.IntPoly (poly eval toPoly eval_eq_toPoly toPoly_eq_iff evalSetoid
  quotEquiv)
open TDLean.Spectral.PolyDiv (coeff coeff_eq)
open TDLean.Spectral.IntPolyDeriv (pderiv pderiv_aux toPoly_pderiv)

/-- **Bridge**: equal evaluations at every integer ↔ equal mathlib polynomials. -/
theorem eval_ext_iff_toPoly_eq (p q : poly) :
    (∀ a : ℤ, eval p a = eval q a) ↔ toPoly p = toPoly q := (toPoly_eq_iff p q).symm

/-- ORACLE: spectral-theory/IntPolyDerivResp.v : eval_ext_coeff_Z.
**The ℤ polynomial identity theorem** (mathlib `Polynomial.funext`). -/
theorem eval_ext_coeff_Z (p q : poly) (h : ∀ a : ℤ, eval p a = eval q a) (i : ℕ) :
    coeff p i = coeff q i := by
  rw [coeff_eq, coeff_eq, (eval_ext_iff_toPoly_eq p q).1 h]

/-- ORACLE: spectral-theory/IntPolyDerivResp.v : peval_all_zero. -/
theorem peval_all_zero (p : poly) (h : ∀ i, coeff p i = 0) (a : ℤ) : eval p a = 0 := by
  have : toPoly p = 0 := by ext i; rw [← coeff_eq, h, coeff_zero]
  rw [eval_eq_toPoly, this, eval_zero]

/-- ORACLE: spectral-theory/IntPolyDerivResp.v : coeff_ext_eval_Z. -/
theorem coeff_ext_eval_Z (p q : poly) (h : ∀ i, coeff p i = coeff q i) (a : ℤ) :
    eval p a = eval q a := by
  have : toPoly p = toPoly q := by ext i; rw [← coeff_eq, ← coeff_eq, h]
  rw [eval_eq_toPoly, eval_eq_toPoly, this]

/-- ORACLE: spectral-theory/IntPolyDerivResp.v : pcoeff_pderiv_aux. -/
theorem pcoeff_pderiv_aux (p : poly) (k i : ℕ) :
    coeff (pderiv_aux p k) i = ((k + i : ℕ) : ℤ) * coeff p i := by
  induction p generalizing k i with
  | nil => simp [pderiv_aux, PolyDiv.coeff]
  | cons c p ih =>
    cases i with
    | zero => simp [pderiv_aux, PolyDiv.coeff]
    | succ i =>
      have := ih (k + 1) i
      simp only [PolyDiv.coeff, pderiv_aux, List.getD_cons_succ] at this ⊢
      rw [this]; congr 2; omega

/-- ORACLE: spectral-theory/IntPolyDerivResp.v : pcoeff_pderiv.
`coeff (p') i = (i+1)·coeff p (i+1)` (mathlib `Polynomial.coeff_derivative`). -/
theorem pcoeff_pderiv (p : poly) (i : ℕ) :
    coeff (pderiv p) i = ((i + 1 : ℕ) : ℤ) * coeff p (i + 1) := by
  cases p with
  | nil => simp [pderiv, PolyDiv.coeff]
  | cons c p =>
    rw [pderiv, pcoeff_pderiv_aux, add_comm 1 i]
    simp [PolyDiv.coeff]

/-- `pcoeff_pderiv` is mathlib's `Polynomial.coeff_derivative` through `toPoly`. -/
theorem pcoeff_pderiv_mathlib (p : poly) (i : ℕ) :
    coeff (pderiv p) i = ((i + 1 : ℕ) : ℤ) * coeff p (i + 1) := by
  rw [coeff_eq, coeff_eq, toPoly_pderiv, coeff_derivative]; push_cast; ring

/-- ORACLE: spectral-theory/IntPolyDerivResp.v : pderiv_resp_eval.
The formal derivative respects functional equality. -/
theorem pderiv_resp_eval (p q : poly) (h : ∀ a : ℤ, eval p a = eval q a) (a : ℤ) :
    eval (pderiv p) a = eval (pderiv q) a := by
  refine coeff_ext_eval_Z _ _ (fun i => ?_) a
  rw [pcoeff_pderiv, pcoeff_pderiv, eval_ext_coeff_Z p q h (i + 1)]

/-- `toPoly ∘ pderiv = derivative ∘ toPoly` (wave 2's `toPoly_pderiv`), the reason
`pderiv_resp_eval` holds. -/
theorem toPoly_pderiv_eq_derivative (p : poly) : toPoly (pderiv p) = derivative (toPoly p) :=
  toPoly_pderiv p

/-- `pderiv` descends to `poly / (equal evaluations)`. -/
def derivativeQuot : Quotient evalSetoid → Quotient evalSetoid :=
  Quotient.map pderiv fun p q h => by
    change ∀ a, eval (pderiv p) a = eval (pderiv q) a
    exact pderiv_resp_eval p q h

/-- Under `IntPoly.quotEquiv : Quotient evalSetoid ≃ ℤ[X]` the descended derivative is
mathlib's `Polynomial.derivative`. -/
theorem derivativeQuot_eq (x : Quotient evalSetoid) :
    quotEquiv (derivativeQuot x) = derivative (quotEquiv x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    change quotEquiv ⟦pderiv p⟧ = derivative (quotEquiv ⟦p⟧)
    simp only [quotEquiv]
    exact toPoly_pderiv p

end TDLean.Spectral.IntPolyDerivResp
