/-
  TDLean.Spectral.COmega

  ORACLE: spectral-theory/COmega.v

  What is proved. `om := w 3` (RootsOfUnity) is a primitive cube root of unity:
  `om ≠ 1`, `om ^ 3 = 1`, `1 + om + om² = 0`, `om² = -(1 + om)`, `om³ = 1`. For any `u` with
  `1 + u + u² = 0` (the Coq `Section Generic`): `u² = -(1+u)`, `u + u² = -1`, `u³ = 1`,
  `u⁴ = u`, the quadratic cofactor
  `(a + ub + u²c)(a + u²b + uc) = a² + b² + c² - ab - bc - ca` and the Eisenstein norm form
  `(a + ub)(a + u²b) = a² - ab + b²`; then `a³ + b³ + c³ - 3abc = (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc)`.

  Transcription. Coq's `C` is `ℂ` (`ComplexField.toComplex`), `Cpow` is `^`
  (`RootsOfUnity.Cpow_eq`), `Cmul u (Cmul u u)` is `u * (u * u)`. Coq's `(1+1+1)` is `3`.

  mathlib identification. `om = exp (2πi/3)` (`om_eq_exp`, via `RootsOfUnity.w_eq_exp`), and
  `IsPrimitiveRoot om 3` (`om_isPrimitiveRoot`, from `Complex.isPrimitiveRoot_exp`). The
  generic identities hold in every commutative ring (`quad_factor_gen_ring`,
  `eisenstein_norm_gen_ring`), which is what the Coq comment asks of a future `ℤ[ω]` layer.

  Findings. All statements are correct as stated. The generic hypothesis `1 + u + u² = 0`
  is the only one used; neither `u ≠ 1` nor `ℂ` is needed. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace TDLean.Spectral.COmega

open Complex TDLean.Spectral.RootsOfUnity

/-- ORACLE: spectral-theory/COmega.v : om. The cube root of unity `w 3`. -/
noncomputable def om : ℂ := w 3

/-- Bridge: `om = exp (2πi/3)`. -/
theorem om_eq_exp : om = exp (2 * Real.pi * I / 3) := by
  rw [om, w_eq_exp]; norm_num

/-- `om` is a primitive cube root of unity in mathlib's sense. -/
theorem om_isPrimitiveRoot : IsPrimitiveRoot om 3 := by
  rw [om_eq_exp]
  have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa using this

/-! ## A. The three defining facts -/

/-- ORACLE: spectral-theory/COmega.v : om_ne1. -/
theorem om_ne1 : om ≠ 1 := by
  have := w_primitive 3 1 ⟨by norm_num, by norm_num⟩
  simpa [om] using this

/-- ORACLE: spectral-theory/COmega.v : om_pow3. -/
theorem om_pow3 : om ^ 3 = 1 := w_pow_N 3 (by norm_num)

/-- ORACLE: spectral-theory/COmega.v : om_one_plus. `1 + ω + ω² = 0`. -/
theorem om_one_plus : 1 + (om + om * om) = 0 := by
  have := sum_pow_eq_0 om 3 om_ne1 om_pow3
  simp [Finset.sum_range_succ] at this
  linear_combination this

/-- ORACLE: spectral-theory/COmega.v : om_sq. -/
theorem om_sq : om * om = -(1 + om) := by linear_combination om_one_plus

/-- ORACLE: spectral-theory/COmega.v : om_cube. -/
theorem om_cube : om * (om * om) = 1 := by linear_combination om_pow3

/-! ## B. The identities, generic in the root (any commutative ring) -/

section Generic

variable {R : Type*} [CommRing R] (u : R) (Hu : 1 + (u + u * u) = 0)
include Hu

/-- ORACLE: spectral-theory/COmega.v : u_sq. -/
theorem u_sq : u * u = -(1 + u) := by linear_combination Hu

/-- ORACLE: spectral-theory/COmega.v : u_sum. -/
theorem u_sum : u + u * u = -1 := by linear_combination Hu

/-- ORACLE: spectral-theory/COmega.v : u_cube. `u³ = 1`. -/
theorem u_cube : u * (u * u) = 1 := by linear_combination (u - 1) * Hu

/-- ORACLE: spectral-theory/COmega.v : u_four. -/
theorem u_four : u * (u * (u * u)) = u := by linear_combination (u * u - u) * Hu

/-- `quad_factor_gen` in any commutative ring. -/
theorem quad_factor_gen_ring (a b c : R) :
    (a + (u * b + u * u * c)) * (a + (u * u * b + u * c)) =
      a * a + (b * b + c * c) - (a * b + (b * c + c * a)) := by
  linear_combination (a * b + a * c + (u - 1) * (b * b + c * c) + (u * u - u + 1) * b * c) * Hu

/-- `eisenstein_norm_gen` in any commutative ring. -/
theorem eisenstein_norm_gen_ring (a b : R) :
    (a + u * b) * (a + u * u * b) = a * a - a * b + b * b := by
  linear_combination (a * b + (u - 1) * b * b) * Hu

end Generic

/-- ORACLE: spectral-theory/COmega.v : quad_factor_gen.
    `(a + ub + u²c)(a + u²b + uc) = a² + b² + c² - ab - bc - ca` when `1 + u + u² = 0`. -/
theorem quad_factor_gen (u : ℂ) (Hu : 1 + (u + u * u) = 0) (a b c : ℂ) :
    (a + (u * b + u * u * c)) * (a + (u * u * b + u * c)) =
      a * a + (b * b + c * c) - (a * b + (b * c + c * a)) :=
  quad_factor_gen_ring u Hu a b c

/-- ORACLE: spectral-theory/COmega.v : eisenstein_norm_gen.
    `(a + ub)(a + u²b) = a² - ab + b²` when `1 + u + u² = 0`. -/
theorem eisenstein_norm_gen (u : ℂ) (Hu : 1 + (u + u * u) = 0) (a b : ℂ) :
    (a + u * b) * (a + u * u * b) = a * a - a * b + b * b :=
  eisenstein_norm_gen_ring u Hu a b

/-! ## C. The cubic factorization -/

/-- ORACLE: spectral-theory/COmega.v : cube_sum_quad. -/
theorem cube_sum_quad (a b c : ℂ) :
    a ^ 3 + (b ^ 3 + c ^ 3) - 3 * (a * (b * c)) =
      (a + (b + c)) * (a * a + (b * b + c * c) - (a * b + (b * c + c * a))) := by
  ring

/-- ORACLE: spectral-theory/COmega.v : cube_omega_factor.
    `a³ + b³ + c³ - 3abc = (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc)`. -/
theorem cube_omega_factor (a b c : ℂ) :
    a ^ 3 + (b ^ 3 + c ^ 3) - 3 * (a * (b * c)) =
      (a + (b + c)) * ((a + (om * b + om * om * c)) * (a + (om * om * b + om * c))) := by
  rw [quad_factor_gen om om_one_plus a b c]; exact cube_sum_quad a b c

/-- ORACLE: spectral-theory/COmega.v : eisenstein_norm_om. -/
theorem eisenstein_norm_om (a b : ℂ) :
    (a + om * b) * (a + om * om * b) = a * a - a * b + b * b :=
  eisenstein_norm_gen om om_one_plus a b

end TDLean.Spectral.COmega
