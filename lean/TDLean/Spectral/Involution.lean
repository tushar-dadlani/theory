/-
  TDLean.Spectral.Involution

  ORACLE: spectral-theory/Involution.v

  WHAT IS PROVED. For the apex reflection `Rop f c = f (DIAG ⊕ c)` on real signals
  `f : Q → ℝ` over the square `Q = 𝔽₂²` (`WalshHadamardHilbert`): every signal splits as
  `f = sym f + anti f` with `sym f = (f + Rop f)/2`, `anti f = (f − Rop f)/2`
  (`decompose`); `xorq DIAG` is an involution (`xorqDIAG_inv`); `sym f` is `Rop`-fixed
  (`sym_fixed`), `anti f` is negated (`anti_neg`); `anti f = 0` iff `f` is `Rop`-fixed
  (`anti_zero_iff_fixed`); `⟨sym f, anti f⟩ = 0` (`sym_anti_orthogonal`); the standing-wave
  amplitude is its own anti-part (`amplitude_is_pure_residue`), so `anti` is not identically
  zero (`not_globally_free`); `no_involution_is_free` is the conjunction. All 9 results
  ported (and the 2 definitions).

  MATHLIB IDENTIFICATIONS. `Rop` is the linear map `RopL = LinearMap.funLeft ℝ ℝ (xorq DIAG)`
  with `RopL * RopL = 1`; `sym`, `anti` are the linear maps `symL = ½(1 + RopL)` and
  `antiL = ½(1 − RopL)`, which are complementary idempotents (`IsIdempotentElem symL`,
  `IsIdempotentElem antiL`, `symL + antiL = 1`, `symL * antiL = 0`): the projections onto
  the `±1` eigenspaces of the involution. The inner product is `innerR = ⬝ᵥ`
  (`WalshHadamardHilbert.innerR_eq_dotProduct`).

  FINDINGS. All true and correctly stated. The Rocq file's prose ("residue", "diffusion",
  "no involution is free") is interpretation: what is proved is the ±1 eigenspace splitting
  of one fixed involution of a 4-dimensional real space, and `not_globally_free` says only
  that this involution is not the identity. Nothing here concerns diffusion or dissipation.
  Axioms: L1.
-/
import TDLean.Spectral.WalshHadamardHilbert
import TDLean.Spectral.StandingWaveSpectrum
import Mathlib.LinearAlgebra.Pi

namespace TDLean.Spectral.Involution

open TDLean.Spectral.StandingWaveSpectrum TDLean.Spectral.WalshHadamardHilbert

/-- ORACLE (definition): spectral-theory/Involution.v : sym. -/
noncomputable def sym (f : RSig) : RSig := fun c => 2⁻¹ * (f c + Rop f c)

/-- ORACLE (definition): spectral-theory/Involution.v : anti. -/
noncomputable def anti (f : RSig) : RSig := fun c => 2⁻¹ * (f c - Rop f c)

/-- ORACLE: spectral-theory/Involution.v : decompose. -/
theorem decompose (f : RSig) (c : Q) : f c = sym f c + anti f c := by
  simp only [sym, anti]; ring

/-- ORACLE: spectral-theory/Involution.v : xorqDIAG_inv. -/
theorem xorqDIAG_inv (c : Q) : xorq DIAG (xorq DIAG c) = c := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/Involution.v : sym_fixed. -/
theorem sym_fixed (f : RSig) (c : Q) : Rop (sym f) c = sym f c := by
  simp only [sym, Rop, xorqDIAG_inv]; ring

/-- ORACLE: spectral-theory/Involution.v : anti_neg. -/
theorem anti_neg (f : RSig) (c : Q) : Rop (anti f) c = -anti f c := by
  simp only [anti, Rop, xorqDIAG_inv]; ring

/-- ORACLE: spectral-theory/Involution.v : anti_zero_iff_fixed. -/
theorem anti_zero_iff_fixed (f : RSig) : (∀ c, anti f c = 0) ↔ ∀ c, Rop f c = f c := by
  constructor
  · intro h c; have := h c; simp only [anti] at this; linarith
  · intro h c; simp only [anti, h c, sub_self, mul_zero]

/-- ORACLE: spectral-theory/Involution.v : sym_anti_orthogonal. -/
theorem sym_anti_orthogonal (f : RSig) : innerR (sym f) (anti f) = 0 :=
  eigenspaces_orthogonal _ _ (sym_fixed f) (anti_neg f)

/-- ORACLE: spectral-theory/Involution.v : amplitude_is_pure_residue. -/
theorem amplitude_is_pure_residue (c : Q) : anti ampR c = ampR c := by
  simp only [anti, ampR_eigen]; ring

/-- ORACLE: spectral-theory/Involution.v : not_globally_free. -/
theorem not_globally_free : ¬ ∀ f c, anti f c = 0 := by
  intro h
  have := h ampR ZERO
  rw [amplitude_is_pure_residue, ampR_values.1] at this
  norm_num at this

/-- ORACLE: spectral-theory/Involution.v : no_involution_is_free. -/
theorem no_involution_is_free :
    (∀ f c, f c = sym f c + anti f c)
    ∧ (∀ f c, Rop (sym f) c = sym f c)
    ∧ (∀ f c, Rop (anti f) c = -anti f c)
    ∧ (∀ f, innerR (sym f) (anti f) = 0)
    ∧ (∀ f, (∀ c, anti f c = 0) ↔ ∀ c, Rop f c = f c)
    ∧ ¬ ∀ f c, anti f c = 0 :=
  ⟨decompose, sym_fixed, anti_neg, sym_anti_orthogonal, anti_zero_iff_fixed,
    not_globally_free⟩

/-! ## The linear-algebra reading: complementary idempotents -/

/-- `Rop` as a linear endomorphism of `Q → ℝ`. -/
noncomputable def RopL : Module.End ℝ RSig := LinearMap.funLeft ℝ ℝ (xorq DIAG)

theorem RopL_apply (f : RSig) : RopL f = Rop f := rfl

theorem RopL_mul_self : RopL * RopL = 1 := by
  refine LinearMap.ext fun f => funext fun c => ?_
  change f (xorq DIAG (xorq DIAG c)) = f c
  rw [xorqDIAG_inv]

/-- `sym` as the linear map `½ (1 + Rop)`. -/
noncomputable def symL : Module.End ℝ RSig := (2⁻¹ : ℝ) • (1 + RopL)

/-- `anti` as the linear map `½ (1 − Rop)`. -/
noncomputable def antiL : Module.End ℝ RSig := (2⁻¹ : ℝ) • (1 - RopL)

theorem symL_apply (f : RSig) : symL f = sym f := by
  funext c; simp [symL, sym, RopL_apply]; ring

theorem antiL_apply (f : RSig) : antiL f = anti f := by
  funext c; simp [antiL, anti, RopL_apply]

theorem symL_add_antiL : symL + antiL = 1 := by
  rw [symL, antiL, ← smul_add, add_add_sub_cancel, ← two_smul ℝ (1 : Module.End ℝ RSig),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem symL_mul_antiL : symL * antiL = 0 := by
  have h : (1 + RopL) * (1 - RopL) = 0 := by
    rw [mul_sub, add_mul, add_mul, RopL_mul_self]; simp only [one_mul, mul_one]; abel
  rw [symL, antiL, smul_mul_smul_comm, h, smul_zero]

theorem isIdempotentElem_symL : IsIdempotentElem symL := by
  unfold IsIdempotentElem
  calc symL * symL = symL * (symL + antiL) := by rw [mul_add, symL_mul_antiL, add_zero]
    _ = symL := by rw [symL_add_antiL, mul_one]

theorem isIdempotentElem_antiL : IsIdempotentElem antiL := by
  have hc : antiL * symL = 0 := by
    have h : (1 - RopL) * (1 + RopL) = 0 := by
      rw [mul_add, sub_mul, sub_mul, RopL_mul_self]; simp only [one_mul, mul_one]; abel
    rw [symL, antiL, smul_mul_smul_comm, h, smul_zero]
  unfold IsIdempotentElem
  calc antiL * antiL = antiL * (symL + antiL) := by rw [mul_add, hc, zero_add]
    _ = antiL := by rw [symL_add_antiL, mul_one]

end TDLean.Spectral.Involution
