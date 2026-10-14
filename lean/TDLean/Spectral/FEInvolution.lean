/-
  TDLean.Spectral.FEInvolution

  ORACLE: spectral-theory/FEInvolution.v

  WHAT IS PROVED. Elementary algebra over `ℚ` and `ℤ × ℤ`:
  * an involution is injective (`inv_injective`);
  * `refl s = 1 - s` on `ℚ` is an involution whose unique fixed point is `1/2`
    (`refl_involution`, `refl_fixed`, `refl_fixed_unique`, `refl_fixed_iff`); in the
    coordinate `centre s = s - 1/2` it is negation (`refl_is_negation`);
  * `FE_symmetric F` (`F (1 - s) = F s`) gives `F s = F (1 - s)` (`FE_reflects`), and
    `1 - 1/2 = 1/2` (`FE_selfdual_at_critical`);
  * `Smod (a, b) = (-b, a)` preserves `fdet (a,b) (c,d) = a d - b c` (`Smod_preserves_det`),
    hence preserves `fdet = ±1` (`Smod_preserves_tangency`), and `Smod² = -id` (`Smod_sq`).

  IDENTIFICATIONS WITH MATHLIB.
  * `involutive inv ↔ Function.Involutive inv` (`involutive_iff`); `refl` is the equivalence
    `Equiv.subLeft 1` (`refl_eq_subLeft`), and `reflEquiv : ℚ ≃ ℚ` is that involution;
    `centre` is `Equiv.subRight (1/2)` and `refl = centre⁻¹ ∘ Neg ∘ centre`
    (`refl_eq_conj_neg`).
  * `Smod u` is the action of `ModularGroup.S = !![0,-1;1,0] ∈ SL(2,ℤ)` on the column vector
    `(a, b)` (`Smod_eq_S_mulVec`); `fdet u v` is the determinant of the matrix with columns
    `u, v` (`fdet_eq_det`). `Smod_preserves_det` is then `det S = 1`
    (`Smod_preserves_det_via_SL`), and `Smod_sq` is mathlib's `ModularGroup.S_mul_S_eq`
    (`S * S = -1`), which `Smod_sq_via_SL` re-derives.

  FINDINGS.
  * Everything is correct and elementary. As the Coq file itself says, nothing here touches
    the analytic `ξ(s) = ξ(1 - s)`: `FE_reflects` is symmetry of equality.
  * The Coq file works with setoid equality `==` on `Q`; over Lean's `ℚ` (normalised
    rationals) this is ordinary `=`.
  * `inv_invariant` is defined in the Coq section with an `F : X → X` but used nowhere.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.FEInvolution

open Matrix

/-! ## 1. The abstract involution -/

section AbstractInvolution
variable {X : Type*} (inv : X → X)

/-- ORACLE: spectral-theory/FEInvolution.v : involutive. -/
def involutive : Prop := ∀ x, inv (inv x) = x

/-- ORACLE: spectral-theory/FEInvolution.v : fixed_pt. -/
def fixed_pt (x : X) : Prop := inv x = x

/-- ORACLE: spectral-theory/FEInvolution.v : inv_invariant. -/
def inv_invariant (F : X → X) : Prop := ∀ x, F (inv x) = F x

/-- `involutive` is mathlib's `Function.Involutive`. -/
theorem involutive_iff : involutive inv ↔ Function.Involutive inv := Iff.rfl

/-- ORACLE: spectral-theory/FEInvolution.v : inv_injective.
An involution is injective (mathlib: `Function.Involutive.injective`). -/
theorem inv_injective (Hinv : involutive inv) : ∀ x y, inv x = inv y → x = y :=
  fun _ _ h => Function.Involutive.injective Hinv h

end AbstractInvolution

/-! ## 2. The reflection `s ↦ 1 - s` on `ℚ` -/

/-- ORACLE: spectral-theory/FEInvolution.v : refl. -/
def refl (s : ℚ) : ℚ := 1 - s

/-- ORACLE: spectral-theory/FEInvolution.v : critical. -/
def critical : ℚ := 1 / 2

/-- ORACLE: spectral-theory/FEInvolution.v : refl_involution. -/
theorem refl_involution : ∀ s, refl (refl s) = s := fun s => by unfold refl; ring

/-- ORACLE: spectral-theory/FEInvolution.v : refl_fixed. -/
theorem refl_fixed : refl critical = critical := by unfold refl critical; norm_num

/-- ORACLE: spectral-theory/FEInvolution.v : refl_fixed_unique. -/
theorem refl_fixed_unique : ∀ s, refl s = s → s = critical := by
  intro s h; unfold refl critical at *; linarith

/-- ORACLE: spectral-theory/FEInvolution.v : refl_fixed_iff. -/
theorem refl_fixed_iff : ∀ s, refl s = s ↔ s = critical := fun s =>
  ⟨refl_fixed_unique s, fun h => h ▸ refl_fixed⟩

/-- ORACLE: spectral-theory/FEInvolution.v : centre. -/
def centre (s : ℚ) : ℚ := s - critical

/-- ORACLE: spectral-theory/FEInvolution.v : refl_is_negation. -/
theorem refl_is_negation : ∀ s, centre (refl s) = -centre s := fun s => by
  unfold centre refl critical; ring

/-- ORACLE: spectral-theory/FEInvolution.v : FE_symmetric. -/
def FE_symmetric (F : ℚ → ℚ) : Prop := ∀ s, F (1 - s) = F s

/-- ORACLE: spectral-theory/FEInvolution.v : FE_reflects. -/
theorem FE_reflects : ∀ F, FE_symmetric F → ∀ s, F s = F (1 - s) :=
  fun _ H s => (H s).symm

/-- ORACLE: spectral-theory/FEInvolution.v : FE_selfdual_at_critical. -/
theorem FE_selfdual_at_critical : 1 - critical = critical := by unfold critical; norm_num

/-- `refl` is mathlib's `Equiv.subLeft 1`. -/
theorem refl_eq_subLeft : refl = ⇑(Equiv.subLeft (1 : ℚ)) := rfl

/-- `refl` as an involutive equivalence of `ℚ`. -/
def reflEquiv : ℚ ≃ ℚ := Function.Involutive.toPerm refl refl_involution

theorem refl_involutive : Function.Involutive refl := refl_involution

/-- `centre` is mathlib's `Equiv.subRight (1/2)`. -/
theorem centre_eq_subRight : centre = ⇑(Equiv.subRight critical) := rfl

/-- `refl` is negation conjugated by the centring equivalence. -/
theorem refl_eq_conj_neg (s : ℚ) :
    refl s = (Equiv.subRight critical).symm (-(Equiv.subRight critical s)) := by
  simp only [Equiv.subRight_symm_apply, Equiv.subRight_apply]
  unfold refl critical; ring

/-! ## 3. The modular `S` on pairs -/

/-- ORACLE: spectral-theory/FEInvolution.v : Smod. -/
def Smod (u : ℤ × ℤ) : ℤ × ℤ := (-u.2, u.1)

/-- ORACLE: spectral-theory/FEInvolution.v : fdet. -/
def fdet (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- ORACLE: spectral-theory/FEInvolution.v : Smod_preserves_det. -/
theorem Smod_preserves_det : ∀ u v, fdet (Smod u) (Smod v) = fdet u v := by
  rintro ⟨a, b⟩ ⟨c, d⟩; simp only [fdet, Smod]; ring

/-- ORACLE: spectral-theory/FEInvolution.v : Smod_preserves_tangency. -/
theorem Smod_preserves_tangency : ∀ u v, (fdet u v = 1 ∨ fdet u v = -1) →
    (fdet (Smod u) (Smod v) = 1 ∨ fdet (Smod u) (Smod v) = -1) := by
  intro u v h; rwa [Smod_preserves_det]

/-- ORACLE: spectral-theory/FEInvolution.v : Smod_sq. -/
theorem Smod_sq : ∀ u, Smod (Smod u) = (-u.1, -u.2) := fun _ => rfl

/-- A pair as a column vector. -/
def vec (u : ℤ × ℤ) : Fin 2 → ℤ := ![u.1, u.2]

/-- `Smod` is the action of `ModularGroup.S ∈ SL(2,ℤ)` on column vectors. -/
theorem Smod_eq_S_mulVec (u : ℤ × ℤ) :
    vec (Smod u) = (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ vec u := by
  ext i; fin_cases i <;> simp [vec, Smod, ModularGroup.coe_S, mulVec, dotProduct]

/-- `fdet u v` is the determinant of the matrix with columns `u`, `v`. -/
theorem fdet_eq_det (u v : ℤ × ℤ) : fdet u v = (Matrix.of ![vec u, vec v])ᵀ.det := by
  simp [fdet, vec, det_fin_two]; ring

/-- `Smod_preserves_det` re-derived from `det S = 1`. -/
theorem Smod_preserves_det_via_SL (u v : ℤ × ℤ) : fdet (Smod u) (Smod v) = fdet u v := by
  have hS : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := ModularGroup.S.2
  have key : (Matrix.of ![vec (Smod u), vec (Smod v)])ᵀ =
      (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (Matrix.of ![vec u, vec v])ᵀ := by
    ext i j
    fin_cases j
    · simpa [mulVec, dotProduct, mul_apply] using congrFun (Smod_eq_S_mulVec u) i
    · simpa [mulVec, dotProduct, mul_apply] using congrFun (Smod_eq_S_mulVec v) i
  rw [fdet_eq_det, fdet_eq_det, key, det_mul, hS, one_mul]

/-- `Smod_sq` re-derived from mathlib's `S * S = -1`. -/
theorem Smod_sq_via_SL (u : ℤ × ℤ) : vec (Smod (Smod u)) = -vec u := by
  rw [Smod_eq_S_mulVec, Smod_eq_S_mulVec, mulVec_mulVec, ModularGroup.S_mul_S_eq,
    neg_mulVec, one_mulVec]

end TDLean.Spectral.FEInvolution
