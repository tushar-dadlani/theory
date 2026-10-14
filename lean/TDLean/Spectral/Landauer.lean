/-
  TDLean.Spectral.Landauer

  ORACLE: spectral-theory/Landauer.v

  WHAT THE ROCQ FILE PROVES (over `ℝ`). On real signals `f : Q → ℝ` of the 4-point square
  `𝔽₂²`, with the lazy bit-flip step `stepQ f x = ½ f x + ¼ (f (x ⊕ e0) + f (x ⊕ e1))` and
  `heat_dissipated g = ⟨g, g⟩ − ⟨stepQ g, stepQ g⟩` (the drop of `∑ g(c)²` in one step):
  `e0 ⊕ e1 = DIAG`, so `x ⊕ e1 = DIAG ⊕ (x ⊕ e0)` (`flip_relation`); the antisymmetric part
  `anti f` of the involution `Rop` (Involution.v) is an eigenvector of `stepQ` for `½`
  (`stepQ_residue`); `⟨a g, a g⟩ = a² ⟨g, g⟩` (`innerR_scale2`); hence
  `heat_dissipated (anti f) = ¾ ⟨anti f, anti f⟩` (`residue_dissipation`), which is `≥ 0`
  (`dissipation_nonneg`), `> 0` when `anti f ≠ 0` (`landauer`), and `= 0` iff `Rop f = f`
  (`free_iff_no_residue`); `no_involution_is_free_thermo` is the conjunction. All 8 results
  ported (and the 4 definitions). This is the real-number twin of `LandauerQ` (wave 3).

  "Heat" is the loss of squared ℓ² norm under one averaging step of a 4-state random walk.
  No temperature, entropy, `k_B` or `ln 2` occurs (the Rocq header says so too); `landauer`
  is the statement `¾‖r‖² > 0` for `r ≠ 0`. (The `kT ln 2` bound is `LandauerBound`, wave 1,
  where it is a definition times a positive number.)

  MATHLIB IDENTIFICATIONS. `stepQ f = heatMatrix *ᵥ f` with `heatMatrix` Hermitian
  (`stepQ_eq_mulVec`, `heatMatrix_isHermitian`); the Walsh transform `WHr` diagonalises it,
  eigenvalues `1, ½, ½, 0` on `ZERO, REAL, IMAG, DIAG` (`WHr_stepQ`, `heatEigen_values`);
  `innerR` is `⬝ᵥ` / the `EuclideanSpace ℝ Q` inner product
  (`WalshHadamardHilbert.innerR_eq_dotProduct`, `innerR_eq_inner`).

  FINDINGS. All true as stated. The general formula (`heat_dissipated_eq`):
  `heat_dissipated f = 3/16 (F_IMAG² + F_REAL²) + ¼ F_DIAG²` with `F = WHr f`, so every
  signal dissipates (`heat_dissipated_nonneg`) and dissipation is zero exactly for constant
  signals (`heat_dissipated_eq_zero_iff`). A signal fixed by `Rop` can still dissipate
  (`fixed_signal_dissipates`): "zero cost exactly when there is nothing to erase" holds for
  the residue `anti f`, not for `f` itself. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Involution
import TDLean.Spectral.WalshHadamardHilbert
import TDLean.Spectral.StandingWaveSpectrum

namespace TDLean.Spectral.Landauer

open TDLean.Spectral.StandingWaveSpectrum TDLean.Spectral.WalshHadamardHilbert
  TDLean.Spectral.Involution Matrix

/-- ORACLE (definition): spectral-theory/Landauer.v : e0. The flip of the first bit. -/
def e0 : Q := ⟨true, false⟩

/-- ORACLE (definition): spectral-theory/Landauer.v : e1. The flip of the second bit. -/
def e1 : Q := ⟨false, true⟩

/-- ORACLE (definition): spectral-theory/Landauer.v : stepQ. The lazy bit-flip diffusion. -/
noncomputable def stepQ (f : RSig) : RSig :=
  fun x => 2⁻¹ * f x + 4⁻¹ * (f (xorq x e0) + f (xorq x e1))

/-- ORACLE (definition): spectral-theory/Landauer.v : heat_dissipated.
    Loss of squared ℓ² norm in one step. -/
noncomputable def heat_dissipated (g : RSig) : ℝ :=
  innerR g g - innerR (stepQ g) (stepQ g)

/-- ORACLE: spectral-theory/Landauer.v : flip_relation. -/
theorem flip_relation (x : Q) : xorq x e1 = xorq DIAG (xorq x e0) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/Landauer.v : stepQ_residue.
    The residue is an eigenvector of `stepQ` for the eigenvalue `½`. -/
theorem stepQ_residue (f : RSig) (x : Q) : stepQ (anti f) x = 2⁻¹ * anti f x := by
  have H : anti f (xorq x e1) = -anti f (xorq x e0) := by
    rw [flip_relation]; exact anti_neg f (xorq x e0)
  simp only [stepQ, H]; ring

/-- ORACLE: spectral-theory/Landauer.v : innerR_scale2. -/
theorem innerR_scale2 (a : ℝ) (g : RSig) :
    innerR (fun c => a * g c) (fun c => a * g c) = a * a * innerR g g := by
  unfold innerR; ring

/-- ORACLE: spectral-theory/Landauer.v : residue_dissipation. -/
theorem residue_dissipation (f : RSig) :
    heat_dissipated (anti f) = 3 / 4 * innerR (anti f) (anti f) := by
  have Hs : innerR (stepQ (anti f)) (stepQ (anti f)) = 4⁻¹ * innerR (anti f) (anti f) := by
    rw [innerR_congr _ (fun c => 2⁻¹ * anti f c) _ (fun c => 2⁻¹ * anti f c)
      (stepQ_residue f) (stepQ_residue f), innerR_scale2]
    ring
  rw [heat_dissipated, Hs]; ring

/-- ORACLE: spectral-theory/Landauer.v : dissipation_nonneg. -/
theorem dissipation_nonneg (f : RSig) : 0 ≤ heat_dissipated (anti f) := by
  rw [residue_dissipation]; have := innerR_pos (anti f); positivity

/-- ORACLE: spectral-theory/Landauer.v : landauer.
    A nonzero residue has strictly positive dissipation (`¾‖r‖² > 0`). -/
theorem landauer (f : RSig) (h : ∃ c, anti f c ≠ 0) : 0 < heat_dissipated (anti f) := by
  obtain ⟨c, hc⟩ := h
  rw [residue_dissipation]
  have hpos : 0 < innerR (anti f) (anti f) := by
    rcases (innerR_pos (anti f)).lt_or_eq with H | H
    · exact H
    · obtain ⟨Z0, Zr, Zi, Zd⟩ := innerR_definite (anti f) H.symm
      exact absurd (by rcases c with ⟨_ | _, _ | _⟩ <;> assumption) hc
  positivity

/-- ORACLE: spectral-theory/Landauer.v : free_iff_no_residue. -/
theorem free_iff_no_residue (f : RSig) :
    heat_dissipated (anti f) = 0 ↔ ∀ c, Rop f c = f c := by
  rw [residue_dissipation, ← anti_zero_iff_fixed]
  constructor
  · intro H
    obtain ⟨Z0, Zr, Zi, Zd⟩ := innerR_definite (anti f) (by linarith)
    intro c; rcases c with ⟨_ | _, _ | _⟩ <;> assumption
  · intro H; simp [innerR, H]

/-- ORACLE: spectral-theory/Landauer.v : no_involution_is_free_thermo. -/
theorem no_involution_is_free_thermo :
    (∀ f, heat_dissipated (anti f) = 3 / 4 * innerR (anti f) (anti f))
    ∧ (∀ f, 0 ≤ heat_dissipated (anti f))
    ∧ (∀ f, (∃ c, anti f c ≠ 0) → 0 < heat_dissipated (anti f))
    ∧ (∀ f, heat_dissipated (anti f) = 0 ↔ ∀ c, Rop f c = f c) :=
  ⟨residue_dissipation, dissipation_nonneg, landauer, free_iff_no_residue⟩

/-! ## mathlib: `stepQ` is a Hermitian matrix, diagonal in the Walsh basis -/

/-- The matrix of `stepQ`. -/
noncomputable def heatMatrix : Matrix Q Q ℝ := Matrix.of fun x y =>
  (if y = x then 2⁻¹ else 0) + (if y = xorq x e0 then 4⁻¹ else 0)
    + (if y = xorq x e1 then 4⁻¹ else 0)

theorem stepQ_eq_mulVec (f : RSig) : stepQ f = heatMatrix *ᵥ f := by
  funext x
  rw [mulVec, dotProduct, sum_Q]
  rcases x with ⟨_ | _, _ | _⟩ <;>
    simp [stepQ, heatMatrix, xorq, e0, e1, ZERO, REAL, IMAG, DIAG] <;> ring

theorem heatMatrix_isHermitian : heatMatrix.IsHermitian := by
  ext i j
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [heatMatrix, xorq, e0, e1]

/-- The eigenvalue of `stepQ` on the Walsh character `y`. -/
noncomputable def heatEigen (y : Q) : ℝ := 2⁻¹ + 4⁻¹ * (chr e0 y + chr e1 y)

theorem heatEigen_values :
    heatEigen ZERO = 1 ∧ heatEigen REAL = 2⁻¹ ∧ heatEigen IMAG = 2⁻¹ ∧ heatEigen DIAG = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [heatEigen, chr, dotq, e0, e1, ZERO, REAL, IMAG, DIAG]

/-- `WHr` diagonalises `stepQ`. -/
theorem WHr_stepQ (f : RSig) (y : Q) : WHr (stepQ f) y = heatEigen y * WHr f y := by
  rcases y with ⟨_ | _, _ | _⟩ <;>
    simp [WHr, stepQ, heatEigen, chr, dotq, xorq, e0, e1, ZERO, REAL, IMAG, DIAG] <;> ring

/-! ## The honest general statement -/

/-- Dissipation of an arbitrary signal, in Walsh coefficients `F = WHr f`. -/
theorem heat_dissipated_eq (f : RSig) :
    heat_dissipated f
      = 3 / 16 * (WHr f IMAG ^ 2 + WHr f REAL ^ 2) + 1 / 4 * WHr f DIAG ^ 2 := by
  simp [heat_dissipated, innerR, stepQ, WHr, chr, dotq, xorq, e0, e1, ZERO, REAL, IMAG, DIAG]
  ring

theorem heat_dissipated_nonneg (f : RSig) : 0 ≤ heat_dissipated f := by
  rw [heat_dissipated_eq]; positivity

/-- Dissipation vanishes exactly on constant signals. -/
theorem heat_dissipated_eq_zero_iff (f : RSig) :
    heat_dissipated f = 0 ↔ ∀ c, f c = f ZERO := by
  rw [heat_dissipated_eq]
  constructor
  · intro h
    have a := sq_nonneg (WHr f IMAG); have b := sq_nonneg (WHr f REAL)
    have d := sq_nonneg (WHr f DIAG)
    have hI : WHr f IMAG = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have hR : WHr f REAL = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have hD : WHr f DIAG = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    simp [WHr, chr, dotq, ZERO, REAL, IMAG, DIAG] at hI hR hD
    intro c; rcases c with ⟨_ | _, _ | _⟩ <;> simp only [ZERO] <;> linarith
  · intro h
    have h1 := h REAL; have h2 := h IMAG; have h3 := h DIAG
    simp only [WHr, chr, dotq, ZERO, REAL, IMAG, DIAG] at *
    simp [h1, h2, h3]

/-- A signal fixed by `Rop` (zero residue) that still dissipates. -/
theorem fixed_signal_dissipates :
    ∃ f : RSig, (∀ c, Rop f c = f c) ∧ 0 < heat_dissipated f := by
  refine ⟨fun c => if c = ZERO ∨ c = DIAG then 1 else 0, ?_, ?_⟩
  · intro c; rcases c with ⟨_ | _, _ | _⟩ <;> simp [Rop, xorq, ZERO, DIAG]
  · rw [heat_dissipated_eq]; norm_num [WHr, chr, dotq, ZERO, REAL, IMAG, DIAG]

end TDLean.Spectral.Landauer
