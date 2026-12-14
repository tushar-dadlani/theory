/-
  TDLean.Symbols.CoqCover12 -- the unnamed results of
  `04-symbol-square/triadic_complex_numbers.v`.

  The Rocq file works over `Parameter R` with `R0, R1, Rneg1, Rplus, Rmult, Ropp` and four
  axioms (`Rneg1 · Rneg1 = R1`, commutativity of `+` and `·`, `R1 · x = x`). Here the carrier
  and operations are variables; the types `TReal`, `ImagUnit`, `TComplex`, `tc_mul` are
  `Refutations`' verbatim transcriptions. (The file's Admitted `omega_is_universal_root` makes it
  inconsistent -- `Refutations.omega_is_universal_root_false` -- but none of the results below
  use it.)

  * Tables and definitional facts: PORTED/TABLE, for every carrier.
  * **`tc_conj_dual_involutive` (Admitted) is independent of the file's axioms**: nothing
    constrains `Ropp`. It fails in the model `R = ℤ` (usual `+`, `·`, `Rneg1 = -1`) with
    `Ropp := 0` (`tc_conj_dual_involutive_false`) and holds whenever `Ropp` is an involution
    (`tc_conj_dual_involutive_of`).
  * **`classical_plane_imaginary` (Admitted) is independent too**: it needs `R0 · R0 = R0`,
    `R0 · R1 = R0` etc., which no axiom gives. It fails in `ℤ` with `R0 := 2`
    (`classical_plane_imaginary_false`) and holds in `ℝ` with the intended constants
    (`classical_plane_imaginary_real`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import TDLean.Symbols.Refutations

namespace TDLean.Symbols.CoqCover12

open TDLean.Symbols.Refutations (TReal ImagUnit TComplex tcOmega trealAdd trealMul tcMul)

variable {R : Type*}

/-- `TVal`, verbatim. -/
inductive TVal | I | N | F
  deriving DecidableEq

/-- `treal_phase`. -/
def phase : TReal R → TVal
  | .I _ => .I | .N _ => .N | .F => .F

/-- `treal_opp`, for an arbitrary `Ropp`. -/
def opp (o : R → R) : TReal R → TReal R
  | .I r => .I (o r) | .N r => .N (o r) | .F => .F

/-- `imag_square`. -/
def imagSquare (neg1 : R) : ImagUnit → TReal R
  | .iI => .I neg1 | .iN => .I neg1 | .iF => .F

/-- `CSpecies`. -/
inductive Species | Classical | Mirror | CrossPhase | OmegaC
  deriving DecidableEq

/-- `tc_species`, verbatim. -/
def species (z : TComplex R) : Species :=
  match z.unit with
  | .iF => .OmegaC
  | .iI =>
    match z.re, z.im with
    | .F, _ => .OmegaC
    | _, .F => .OmegaC
    | .I _, .I _ => .Classical
    | _, _ => .CrossPhase
  | .iN =>
    match z.re, z.im with
    | .F, _ => .OmegaC
    | _, .F => .OmegaC
    | .N _, .N _ => .Mirror
    | _, _ => .CrossPhase

/-- `tc_add`: componentwise when the units agree, `Ω` otherwise. -/
def tcAdd (plus : R → R → R) (z w : TComplex R) : TComplex R :=
  if z.unit = w.unit then ⟨trealAdd plus z.re w.re, trealAdd plus z.im w.im, z.unit⟩ else tcOmega

/-- `flip_unit`. -/
def flipUnit : ImagUnit → ImagUnit
  | .iI => .iN | .iN => .iI | .iF => .iF

/-- `tc_conj_phase`, `tc_conj_dual`. -/
def conjPhase (z : TComplex R) : TComplex R := ⟨z.re, z.im, flipUnit z.unit⟩
def conjDual (o : R → R) (z : TComplex R) : TComplex R := ⟨z.re, opp o z.im, flipUnit z.unit⟩

/-- `in_classical_plane`, `in_mirror_plane`, `is_omega_complex`. -/
def InClassical (z : TComplex R) : Prop :=
  match z.re, z.im, z.unit with
  | .I _, .I _, .iI => True
  | _, _, _ => False
def InMirror (z : TComplex R) : Prop :=
  match z.re, z.im, z.unit with
  | .N _, .N _, .iN => True
  | _, _, _ => False
def IsOmega (z : TComplex R) : Prop := z.re = .F ∨ z.im = .F ∨ z.unit = .iF

/-- `tc_modulus_sq`. -/
def modSq (plus mult : R → R → R) (z : TComplex R) : TReal R :=
  trealAdd plus (trealMul mult z.re z.re) (trealMul mult z.im z.im)

/-- The unit and species tables (`tcOne = (I R1, I R0, iI)`, `tcMirI = (N R0, N R1, iN)`).
  ORACLE: 04-symbol-square/triadic_complex_numbers.v : iI_iN_same_square iF_square_is_omega three_distinct_imaginaries tcOne_is_classical tcMirI_is_mirror tcOmega_is_omega -/
theorem tc_tables (r0 r1 neg1 : R) :
    imagSquare neg1 .iI = imagSquare neg1 .iN ∧ imagSquare neg1 .iF = (.F : TReal R) ∧
      (ImagUnit.iI ≠ .iN ∧ ImagUnit.iN ≠ .iF ∧ ImagUnit.iI ≠ .iF) ∧
      species (⟨.I r1, .I r0, .iI⟩ : TComplex R) = .Classical ∧
      species (⟨.N r0, .N r1, .iN⟩ : TComplex R) = .Mirror ∧
      species (tcOmega : TComplex R) = .OmegaC :=
  ⟨rfl, rfl, ⟨by decide, by decide, by decide⟩, rfl, rfl, rfl⟩

/-- Addition and multiplication facts, for every carrier.
  ORACLE: 04-symbol-square/triadic_complex_numbers.v : tc_add_same_unit tc_add_cross_unit_omega tc_mul_omega_l tc_mul_cross_imaginary -/
theorem tc_arith (plus mult : R → R → R) (neg1 : R) :
    (∀ z w : TComplex R, z.unit = w.unit → (tcAdd plus z w).re = trealAdd plus z.re w.re) ∧
    (∀ z w : TComplex R, z.unit ≠ w.unit → tcAdd plus z w = tcOmega) ∧
    (∀ w : TComplex R, tcMul plus mult neg1 tcOmega w = tcOmega) ∧
    (∀ a b c d : R, tcMul plus mult neg1 ⟨.I a, .I b, .iI⟩ ⟨.N c, .N d, .iN⟩ = tcOmega) :=
  ⟨fun z w h => by simp [tcAdd, h], fun z w h => by simp [tcAdd, h],
   fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- ORACLE: 04-symbol-square/triadic_complex_numbers.v : tc_conj_phase_involutive -/
theorem tc_conj_phase_involutive (z : TComplex R) : conjPhase (conjPhase z) = z := by
  obtain ⟨r, i, u⟩ := z; cases u <;> rfl

/-- The true version of `tc_conj_dual_involutive`: it holds when `Ropp` is an involution. -/
theorem tc_conj_dual_involutive_of (o : R → R) (ho : ∀ r, o (o r) = r) (z : TComplex R) :
    conjDual o (conjDual o z) = z := by
  obtain ⟨r, i, u⟩ := z
  cases i <;> cases u <;> simp [conjDual, opp, flipUnit, ho]

/-- `tc_conj_dual_involutive` (Admitted) does not follow from the file's axioms: `R = ℤ` with the
  usual `+`, `·`, `Rneg1 = -1`, `R1 = 1` satisfies all four, and with `Ropp := 0` the statement
  fails at `(I 1, I 1, iI)`.
  ORACLE: 04-symbol-square/triadic_complex_numbers.v : tc_conj_dual_involutive -/
theorem tc_conj_dual_involutive_false :
    ((-1 : ℤ) * -1 = 1 ∧ (∀ x y : ℤ, x + y = y + x) ∧ (∀ x y : ℤ, x * y = y * x) ∧
      ∀ x : ℤ, 1 * x = x) ∧
    ¬ ∀ z : TComplex ℤ, conjDual (fun _ => 0) (conjDual (fun _ => 0) z) = z := by
  refine ⟨⟨rfl, Int.add_comm, Int.mul_comm, Int.one_mul⟩, fun h => ?_⟩
  have := congrArg TComplex.im (h ⟨.I 1, .I 1, .iI⟩)
  simp only [conjDual, opp, TReal.I.injEq] at this
  exact absurd this (by decide)

/-- The planes.
  ORACLE: 04-symbol-square/triadic_complex_numbers.v : planes_disjoint four_planes_meet_at_omega -/
theorem tc_planes :
    (∀ z : TComplex R, InClassical z → InMirror z → IsOmega z) ∧
    (¬ InClassical (tcOmega : TComplex R) ∧ ¬ InMirror (tcOmega : TComplex R) ∧
      IsOmega (tcOmega : TComplex R)) := by
  refine ⟨fun ⟨re, im, u⟩ hc hm => ?_, id, id, .inl rfl⟩
  cases re <;> cases im <;> cases u <;> simp_all [InClassical, InMirror]

/-- `classical_plane_imaginary` (Admitted) does not follow from the file's axioms: in `ℤ` with
  `R0 := 2`, `R1 := 1`, `Rneg1 := -1` (all four axioms hold) the real part of `tcI · tcI` is
  `I (2·2 + (1·1)·(-1)) = I 3`, not `I (2 + 1·(-1)) = I 1`.
  ORACLE: 04-symbol-square/triadic_complex_numbers.v : classical_plane_imaginary -/
theorem classical_plane_imaginary_false :
    tcMul (· + ·) (· * ·) (-1 : ℤ) ⟨.I 2, .I 1, .iI⟩ ⟨.I 2, .I 1, .iI⟩ ≠
      ⟨trealAdd (· + ·) (.I 2) (trealMul (· * ·) (.I 1) (.I (-1))),
        trealAdd (· + ·) (.I 2) (.I 2), .iI⟩ := by
  intro h
  have := congrArg TComplex.re h
  simp only [tcMul, trealAdd, trealMul, TReal.I.injEq] at this
  exact absurd this (by decide)

/-- The intended reading of `classical_plane_imaginary` holds over `ℝ`: `i · i = -1`.
  ORACLE: 04-symbol-square/triadic_complex_numbers.v : classical_plane_imaginary -/
theorem classical_plane_imaginary_real :
    tcMul (· + ·) (· * ·) (-1 : ℝ) ⟨.I 0, .I 1, .iI⟩ ⟨.I 0, .I 1, .iI⟩ =
      ⟨trealAdd (· + ·) (.I 0) (trealMul (· * ·) (.I 1) (.I (-1))),
        trealAdd (· + ·) (.I 0) (.I 0), .iI⟩ := by
  simp [tcMul, trealAdd, trealMul]

/-- Euler forms with arbitrary `cos_I, sin_I, cos_N, sin_N`, and the modulus phase.
  ORACLE: 04-symbol-square/triadic_complex_numbers.v : omega_euler_fixed euler_planes_distinct classical_modulus_i_phase mirror_modulus_i_phase both_planes_same_modulus_phase -/
theorem tc_euler_modulus (plus mult : R → R → R) (cI sI cN sN : R → R) :
    (∀ _θ : R, (tcOmega : TComplex R) = tcOmega) ∧
    (∀ θ : R, species (⟨.I (cI θ), .I (sI θ), .iI⟩ : TComplex R) = .Classical ∧
      species (⟨.N (cN θ), .N (sN θ), .iN⟩ : TComplex R) = .Mirror) ∧
    (∀ a b : R, phase (modSq plus mult ⟨.I a, .I b, .iI⟩) = .I) ∧
    (∀ a b : R, phase (modSq plus mult ⟨.N a, .N b, .iN⟩) = .I) ∧
    (∀ a b : R, phase (modSq plus mult ⟨.I a, .I b, .iI⟩) =
      phase (modSq plus mult ⟨.N a, .N b, .iN⟩)) :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end TDLean.Symbols.CoqCover12
