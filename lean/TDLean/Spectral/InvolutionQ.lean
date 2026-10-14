/-
  TDLean.Spectral.InvolutionQ

  ORACLE: spectral-theory/InvolutionQ.v

  What the Rocq file proves (over `Q`, setoid `==`). For signals `f : Sq → Q` on the
  4-point square and the reflection `Rop f = f(DS ⊕ ·)` of `WalshHadamardHilbertQ`, the
  symmetric part `symQ f = ½(f + Rop f)` and antisymmetric part `antiQ f = ½(f - Rop f)`
  satisfy: `xorSDS_inv` (`DS ⊕ DS ⊕ c = c`), `decompose` (`f = symQ f + antiQ f`),
  `sym_fixed` (`Rop` fixes `symQ f`), `anti_neg` (`Rop` negates `antiQ f`),
  `anti_zero_iff_fixed` (`antiQ f = 0 ↔ Rop f = f`), `sym_anti_orthogonal`
  (`⟨symQ f, antiQ f⟩ = 0`); for the amplitude `ampQ = (-1, 0, 0, 1)`, `ampQ_eigen`
  (`Rop ampQ = -ampQ`), `amplitude_is_pure_residue` (`antiQ ampQ = ampQ`),
  `not_globally_free` (`¬ ∀ f, antiQ f = 0`), and the conjunction `no_involution_is_free`.
  All 10 results are ported (`Qeq` becomes `=` on mathlib's `ℚ`; `Sq`, `Rop`, `innerQ`
  are reused from `TDLean.Spectral.WalshHadamardHilbertQ`).

  mathlib identifications.
  * With `ropMatrix` (the permutation matrix of `Rop`, `ropMatrix ^ 2 = 1`,
    `ropMatrix_mul_self`), `symQ f = symMatrix *ᵥ f` and `antiQ f = antiMatrix *ᵥ f` for
    `symMatrix = ½(1 + ropMatrix)`, `antiMatrix = ½(1 - ropMatrix)`; these are
    complementary orthogonal idempotents: `IsIdempotentElem symMatrix`,
    `IsIdempotentElem antiMatrix`, `symMatrix + antiMatrix = 1`,
    `symMatrix * antiMatrix = 0` (`sym_anti_projections`). So the "residue decomposition"
    is the eigen-decomposition `ℚ^Sq = ker(R - 1) ⊕ ker(R + 1)` of the involution `R`.

  Findings. All statements are true and correctly stated. By `anti_zero_iff_fixed`,
  `not_globally_free` says only that `Rop` is not the identity, i.e. `DS ≠ 0` in `𝔽₂²`
  (`not_globally_free_iff`); "no involution is free" is a statement about this one
  reflection, and it fails for the identity involution (`identity_involution_free`).
  Axioms: the Rocq file is closed; Lean results over `ℚ` report at most
  `[propext, Classical.choice, Quot.sound]` (LEDGER §2).
-/
import TDLean.Spectral.WalshHadamardHilbertQ

namespace TDLean.Spectral.InvolutionQ

open TDLean.Spectral.WalshHadamardHilbertQ Matrix

/-- ORACLE: spectral-theory/InvolutionQ.v : symQ. The free (symmetric) part. -/
def symQ (f : Sig) : Sig := fun c => (1 / 2 : ℚ) * (f c + Rop f c)

/-- ORACLE: spectral-theory/InvolutionQ.v : antiQ. The residue (antisymmetric part). -/
def antiQ (f : Sig) : Sig := fun c => (1 / 2 : ℚ) * (f c - Rop f c)

/-- ORACLE: spectral-theory/InvolutionQ.v : xorSDS_inv. -/
theorem xorSDS_inv (c : Sq) : xorS DS (xorS DS c) = c := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/InvolutionQ.v : decompose. -/
theorem decompose (f : Sig) (c : Sq) : f c = symQ f c + antiQ f c := by
  simp only [symQ, antiQ]; ring

/-- ORACLE: spectral-theory/InvolutionQ.v : sym_fixed. -/
theorem sym_fixed (f : Sig) (c : Sq) : Rop (symQ f) c = symQ f c := by
  simp only [symQ, Rop, xorSDS_inv]; ring

/-- ORACLE: spectral-theory/InvolutionQ.v : anti_neg. -/
theorem anti_neg (f : Sig) (c : Sq) : Rop (antiQ f) c = -antiQ f c := by
  simp only [antiQ, Rop, xorSDS_inv]; ring

/-- ORACLE: spectral-theory/InvolutionQ.v : anti_zero_iff_fixed. -/
theorem anti_zero_iff_fixed (f : Sig) : (∀ c, antiQ f c = 0) ↔ (∀ c, Rop f c = f c) := by
  constructor <;> intro H c <;> have Hc := H c <;> simp only [antiQ] at * <;> linarith

/-- ORACLE: spectral-theory/InvolutionQ.v : sym_anti_orthogonal. -/
theorem sym_anti_orthogonal (f : Sig) : innerQ (symQ f) (antiQ f) = 0 :=
  eigenspaces_orthogonal _ _ (sym_fixed f) (anti_neg f)

/-- ORACLE: spectral-theory/InvolutionQ.v : ampQ. The amplitude `(-1, 0, 0, +1)`. -/
def ampQ : Sig := fun c =>
  match c with
  | ⟨false, false⟩ => -1
  | ⟨true, true⟩ => 1
  | _ => 0

/-- ORACLE: spectral-theory/InvolutionQ.v : ampQ_eigen. -/
theorem ampQ_eigen (c : Sq) : Rop ampQ c = -ampQ c := by
  rcases c with ⟨_ | _, _ | _⟩ <;> simp [Rop, ampQ, xorS, DS]

/-- ORACLE: spectral-theory/InvolutionQ.v : amplitude_is_pure_residue. -/
theorem amplitude_is_pure_residue (c : Sq) : antiQ ampQ c = ampQ c := by
  simp only [antiQ, ampQ_eigen]; ring

/-- ORACLE: spectral-theory/InvolutionQ.v : not_globally_free. -/
theorem not_globally_free : ¬ ∀ f c, antiQ f c = 0 := by
  intro H
  have h := H ampQ ZS
  rw [amplitude_is_pure_residue] at h
  simp [ampQ, ZS] at h

/-- ORACLE: spectral-theory/InvolutionQ.v : no_involution_is_free. -/
theorem no_involution_is_free :
    (∀ f c, f c = symQ f c + antiQ f c)
    ∧ (∀ f c, Rop (symQ f) c = symQ f c)
    ∧ (∀ f c, Rop (antiQ f) c = -antiQ f c)
    ∧ (∀ f, innerQ (symQ f) (antiQ f) = 0)
    ∧ (∀ f, (∀ c, antiQ f c = 0) ↔ (∀ c, Rop f c = f c))
    ∧ ¬ (∀ f c, antiQ f c = 0) :=
  ⟨decompose, sym_fixed, anti_neg, sym_anti_orthogonal, anti_zero_iff_fixed,
    not_globally_free⟩

/-! ## What `not_globally_free` says -/

/-- `not_globally_free` is exactly "`Rop` is not the identity". -/
theorem not_globally_free_iff :
    (¬ ∀ f c, antiQ f c = 0) ↔ ¬ ∀ f c, Rop f c = f c := by
  constructor
  · intro h H; exact h fun f => (anti_zero_iff_fixed f).2 (H f)
  · intro h H; exact h fun f => (anti_zero_iff_fixed f).1 (H f)

/-- For the identity involution the antisymmetric part always vanishes: the principle is
about the specific reflection `c ↦ DS ⊕ c`, not about every involution. -/
theorem identity_involution_free (f : Sig) (c : Sq) :
    (1 / 2 : ℚ) * (f c - f (xorS ZS c)) = 0 := by
  have : xorS ZS c = c := by rcases c with ⟨_ | _, _ | _⟩ <;> rfl
  rw [this]; ring

/-! ## mathlib: complementary idempotent matrices -/

/-- `ropMatrix` is an involution. -/
theorem ropMatrix_mul_self : ropMatrix * ropMatrix = 1 := by
  ext i j
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [Matrix.mul_apply, sum_univ_eq, ropMatrix, xorS, DS, ZS, RS, IS]

/-- The projection onto the `+1` eigenspace of `Rop`. -/
def symMatrix : Matrix Sq Sq ℚ := (1 / 2 : ℚ) • (1 + ropMatrix)
/-- The projection onto the `-1` eigenspace of `Rop`. -/
def antiMatrix : Matrix Sq Sq ℚ := (1 / 2 : ℚ) • (1 - ropMatrix)

theorem symQ_eq_mulVec (f : Sig) : symQ f = symMatrix *ᵥ f := by
  funext c
  simp only [symQ, symMatrix, smul_mulVec, add_mulVec, one_mulVec, ← Rop_eq_mulVec]
  rfl

theorem antiQ_eq_mulVec (f : Sig) : antiQ f = antiMatrix *ᵥ f := by
  funext c
  simp only [antiQ, antiMatrix, smul_mulVec, sub_mulVec, one_mulVec, ← Rop_eq_mulVec]
  rfl

/-- `symQ`, `antiQ` are complementary orthogonal idempotents. -/
theorem sym_anti_projections :
    IsIdempotentElem symMatrix ∧ IsIdempotentElem antiMatrix
    ∧ symMatrix + antiMatrix = 1 ∧ symMatrix * antiMatrix = 0 := by
  have h := ropMatrix_mul_self
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [IsIdempotentElem, symMatrix, smul_mul_smul_comm, add_mul, mul_add, h,
      one_mul, mul_one]
    module
  · simp only [IsIdempotentElem, antiMatrix, smul_mul_smul_comm, sub_mul, mul_sub, h,
      one_mul, mul_one]
    module
  · simp only [symMatrix, antiMatrix]; module
  · simp only [symMatrix, antiMatrix, smul_mul_smul_comm, add_mul, mul_sub, h, one_mul,
      mul_one]
    module

end TDLean.Spectral.InvolutionQ
