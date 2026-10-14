/-
  TDLean.Spectral.AdjBoolINF

  ORACLE: spectral-theory/AdjBoolINF.v

  WHAT IS PROVED. The zero-adjunction `Adj bool` of the two-element group `(bool, xorb)`, with
  Rocq's operation `aop bool xorb` (zero absorbing, `AElt x · AElt y = AElt (xorb x y)`), is
  carried bijectively onto INFMonoid's `{I, N, F}` by `phi : AZero ↦ F, AElt false ↦ I,
  AElt true ↦ N`, and `phi` turns `aop` into `op`. All five Rocq results (`phi_psi`,
  `psi_phi`, `phi_bijective`, `phi_hom`, `Adj_bool_iso_INF`) are ported, by finite case
  analysis (`decide`), as in Rocq.

  TRANSCRIPTION. Rocq's `Adj G` is `WithZero G` (MonoidAlgebraZero); here `G = Bool` carries
  no `Mul` instance in mathlib, so Rocq's `aop bool xorb` is transcribed as the explicit
  operation `aopXor` on `WithZero Bool` (= `Option Bool`). `Sym`/`op` are INFMonoid's, i.e.
  the repository's `NumberTheory.Sym3` with `Mul` = `op`.

  MATHLIB IDENTIFICATIONS.
  * `(Bool, xor)` is `Multiplicative (ZMod 2)`: `boolEquiv : Bool ≃ Multiplicative (ZMod 2)`
    with `boolEquiv (xor a b) = boolEquiv a * boolEquiv b` (`boolEquiv_xor`); hence
    `Adj bool ≃ WithZero (Multiplicative (ZMod 2))` carrying `aopXor` to `*`
    (`adjEquiv`, `adjEquiv_aop`).
  * The bundled form of the theorem: `adjMulEquiv : WithZero (Multiplicative (ZMod 2)) ≃* Sym`
    (a monoid-with-zero isomorphism), built from brick B7's
    `MonoidAlgebra.symEquiv : WithZero SignTypeˣ ≃* SignType` (`withZeroUnitsEquiv`) and
    `Sym3.mulEquiv : Sym3 ≃* SignType`, via `MulEquiv.withZero` of the order-2 group
    isomorphism `z2Units : Multiplicative (ZMod 2) ≃* SignTypeˣ`. The Rocq `phi` is exactly
    this isomorphism after `adjEquiv` (`phi_eq_adjMulEquiv`). So `Adj_bool_iso_INF` is B7's
    `symEquiv` (the "{I,N,F} is `WithZero` of its units" statement) read at `G = ℤ/2`.

  FINDINGS. All statements true, none vacuous. Axioms: `Adj_bool_iso_INF` reports
  `[propext, Classical.choice]` (Rocq: closed); the bundled identifications
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.INFMonoid
import TDLean.Spectral.MonoidAlgebraZero
import Mathlib.Data.ZMod.Defs

namespace TDLean.Spectral.AdjBoolINF

open TDLean.NumberTheory TDLean.MonoidAlgebra TDLean.Spectral.INFMonoid
open Sym3 (I N F)

/-- Rocq `aop bool xorb` on `Adj bool = WithZero Bool`: zero absorbs, elements multiply by
`xor`. -/
def aopXor : WithZero Bool → WithZero Bool → WithZero Bool
  | some a, some b => some (xor a b)
  | _, _ => none

/-- ORACLE: spectral-theory/AdjBoolINF.v : phi. The carrier map `Adj bool → Sym`. -/
def phi : WithZero Bool → Sym
  | none => F
  | some b => if b then N else I

/-- ORACLE: spectral-theory/AdjBoolINF.v : psi. The inverse map. -/
def psi : Sym → WithZero Bool
  | I => some false
  | N => some true
  | F => none

/-- ORACLE: spectral-theory/AdjBoolINF.v : phi_psi. -/
theorem phi_psi (s : Sym) : phi (psi s) = s := by cases s <;> rfl

/-- ORACLE: spectral-theory/AdjBoolINF.v : psi_phi. -/
theorem psi_phi (x : WithZero Bool) : psi (phi x) = x := by
  rcases x with _ | _ | _ <;> rfl

/-- ORACLE: spectral-theory/AdjBoolINF.v : phi_bijective. -/
theorem phi_bijective : Function.Bijective phi :=
  Function.bijective_iff_has_inverse.2 ⟨psi, psi_phi, phi_psi⟩

/-- ORACLE: spectral-theory/AdjBoolINF.v : phi_hom. `phi` carries `aop bool xorb` to `op`. -/
theorem phi_hom (x y : WithZero Bool) : phi (aopXor x y) = op (phi x) (phi y) := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl

/-- ORACLE: spectral-theory/AdjBoolINF.v : Adj_bool_iso_INF. -/
theorem Adj_bool_iso_INF :
    Function.Bijective phi
    ∧ (∀ x y, phi (aopXor x y) = op (phi x) (phi y))
    ∧ phi 0 = F ∧ phi (some false) = I ∧ phi (some true) = N :=
  ⟨phi_bijective, phi_hom, rfl, rfl, rfl⟩

/-! ## mathlib identifications -/

/-- `(Bool, xor)` is the group `ℤ/2` (written multiplicatively). -/
def boolEquiv : Bool ≃ Multiplicative (ZMod 2) where
  toFun b := Multiplicative.ofAdd (if b then 1 else 0)
  invFun z := decide (z.toAdd = 1)
  left_inv := by decide
  right_inv := by decide

theorem boolEquiv_xor (a b : Bool) : boolEquiv (xor a b) = boolEquiv a * boolEquiv b := by
  revert a b; decide

/-- `Adj bool ≃ WithZero (Multiplicative (ZMod 2))`. -/
def adjEquiv : WithZero Bool ≃ WithZero (Multiplicative (ZMod 2)) :=
  Equiv.optionCongr boolEquiv

/-- `adjEquiv` carries Rocq's `aop bool xorb` to the multiplication of `WithZero`. -/
theorem adjEquiv_aop (x y : WithZero Bool) :
    adjEquiv (aopXor x y) = adjEquiv x * adjEquiv y := by
  rcases x with _ | a <;> rcases y with _ | b
  · rfl
  · rfl
  · rfl
  · change (some (boolEquiv (xor a b)) : WithZero _) =
      ((boolEquiv a : Multiplicative (ZMod 2)) : WithZero _) * (boolEquiv b : WithZero _)
    rw [boolEquiv_xor]; rfl

/-- The two groups of order 2: `Multiplicative (ZMod 2) ≃* SignTypeˣ` (`0 ↦ 1`, `1 ↦ -1`). -/
def z2Units : Multiplicative (ZMod 2) ≃* SignTypeˣ where
  toFun z := if z.toAdd = 0 then 1 else -1
  invFun u := Multiplicative.ofAdd (if u = 1 then 0 else 1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- The bundled theorem: `WithZero (ℤ/2) ≃* {I, N, F}`, through brick B7's `symEquiv`. -/
noncomputable def adjMulEquiv : WithZero (Multiplicative (ZMod 2)) ≃* Sym :=
  (MulEquiv.withZero z2Units).trans (symEquiv.trans Sym3.mulEquiv.symm)

/-- The Rocq `phi` is the bundled isomorphism `adjMulEquiv` after `adjEquiv`. -/
theorem phi_eq_adjMulEquiv (x : WithZero Bool) : phi x = adjMulEquiv (adjEquiv x) := by
  apply Sym3.mulEquiv.injective
  rcases x with _ | _ | _
  · rfl
  · simp [phi, adjMulEquiv, adjEquiv, symEquiv, z2Units, boolEquiv]; rfl
  · simp [phi, adjMulEquiv, adjEquiv, symEquiv, z2Units, boolEquiv]; rfl

end TDLean.Spectral.AdjBoolINF
