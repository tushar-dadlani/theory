/-
  TDLean.Spectral.WalshHadamardHilbert

  ORACLE: spectral-theory/WalshHadamardHilbert.v

  WHAT IS PROVED. Real signals `f : Q → ℝ` on the square `Q = 𝔽₂²` (`StandingWaveSpectrum.Q`)
  with `⟨f, g⟩ = Σ_c f c · g c` (written out over the four cells): the form is symmetric,
  linear, positive definite; the Walsh–Hadamard operator `WHr f y = Σ_x χ(x, y) f x` is
  self-adjoint, satisfies Parseval `⟨WHr f, WHr g⟩ = 4⟨f, g⟩` and `WHr² = 4`; `Ur = ½ WHr` is
  an isometric involution; the apex reflection `Rop f c = f (DIAG ⊕ c)` is a self-adjoint
  isometric involution, and its `+1` and `−1` eigenvectors are orthogonal; the standing-wave
  amplitude `ampR = (−1, 0, 0, 1)` is a `−1` eigenvector of `Rop` with `⟨ampR, ampR⟩ = 2`. All
  twenty-three Rocq results are ported with their names.

  MATHLIB IDENTIFICATIONS.
  * `innerR_eq_inner : innerR f g = ⟪toLp 2 f, toLp 2 g⟫_ℝ` on `EuclideanSpace ℝ Q`, and
    `innerR_eq_dotProduct : innerR f g = f ⬝ᵥ g`.
  * `WHr_eq_mulVec : WHr f = hadamardR *ᵥ f` with `hadamardR` the real Sylvester–Hadamard
    matrix (`hadamardR_eq_map`: the `ℤ` matrix `StandingWaveSpectrum.hadamardQ`, itself
    `H₂ ⊗ₖ H₂`, cast to `ℝ`); `hadamardR_isHermitian`, so `WHr_isSymmetric`:
    `(toEuclideanLin hadamardR).IsSymmetric` — the self-adjointness of a genuine operator on
    the Euclidean space.
  * `UrMat_mem_orthogonalGroup : (½ • hadamardR) ∈ Matrix.orthogonalGroup Q ℝ` and
    `UrMat_mul_self : (½ • hadamardR)² = 1`.

  FINDINGS. All true as stated; none vacuous. As the Rocq header itself says, this is a
  4-dimensional real inner-product space: nothing here concerns `ℓ²`, unbounded operators or
  the zeros of ζ. "Hamiltonian" in the Rocq comments means "symmetric 4 × 4 matrix".
  Lean: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.StandingWaveSpectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.UnitaryGroup

namespace TDLean.Spectral.WalshHadamardHilbert

open TDLean.Spectral.StandingWaveSpectrum Matrix

/-! ## Section 1: the real signal space -/

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : RSig. -/
abbrev RSig := Q → ℝ

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : innerR. -/
def innerR (f g : RSig) : ℝ :=
  f ZERO * g ZERO + f REAL * g REAL + f IMAG * g IMAG + f DIAG * g DIAG

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : innerR_sym. -/
theorem innerR_sym (f g : RSig) : innerR f g = innerR g f := by unfold innerR; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : innerR_linear_l. -/
theorem innerR_linear_l (a : ℝ) (f g h : RSig) :
    innerR (fun c => a * f c + g c) h = a * innerR f h + innerR g h := by unfold innerR; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : innerR_pos. -/
theorem innerR_pos (f : RSig) : 0 ≤ innerR f f := by
  unfold innerR
  have := mul_self_nonneg (f ZERO); have := mul_self_nonneg (f REAL)
  have := mul_self_nonneg (f IMAG); have := mul_self_nonneg (f DIAG)
  linarith

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : innerR_definite. -/
theorem innerR_definite (f : RSig) (h : innerR f f = 0) :
    f ZERO = 0 ∧ f REAL = 0 ∧ f IMAG = 0 ∧ f DIAG = 0 := by
  unfold innerR at h
  have h1 := mul_self_nonneg (f ZERO)
  have h2 := mul_self_nonneg (f REAL)
  have h3 := mul_self_nonneg (f IMAG)
  have h4 := mul_self_nonneg (f DIAG)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_self_eq_zero.mp <;> linarith

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : innerR_congr. -/
theorem innerR_congr (f f' g g' : RSig) (hf : ∀ c, f c = f' c) (hg : ∀ c, g c = g' c) :
    innerR f g = innerR f' g' := by
  simp only [innerR, hf, hg]

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : innerR_neg_r. -/
theorem innerR_neg_r (f g : RSig) : innerR f (fun c => -g c) = -innerR f g := by
  unfold innerR; ring

/-- The four cells enumerate `Q`. -/
theorem sum_Q (F : Q → ℝ) : ∑ x, F x = F ZERO + F REAL + F IMAG + F DIAG := by
  rw [sum_univ_eq]; simp [allQ, ZERO, REAL, IMAG, DIAG]; ring

/-- `innerR` is the dot product. -/
theorem innerR_eq_dotProduct (f g : RSig) : innerR f g = f ⬝ᵥ g := by
  rw [dotProduct, sum_Q]; rfl

/-- `innerR` is the inner product of `EuclideanSpace ℝ Q`. -/
theorem innerR_eq_inner (f g : RSig) :
    innerR f g = inner ℝ (WithLp.toLp 2 f : EuclideanSpace ℝ Q) (WithLp.toLp 2 g) := by
  rw [innerR_eq_dotProduct, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (mul_comm _ _ : f i * g i = g i * f i)

/-! ## Section 2: the Walsh–Hadamard operator over `ℝ` -/

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : chr. -/
def chr (a y : Q) : ℝ := if dotq a y then -1 else 1

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : WHr. -/
def WHr (f : RSig) : RSig := fun y =>
  chr ZERO y * f ZERO + chr REAL y * f REAL + chr IMAG y * f IMAG + chr DIAG y * f DIAG

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : WHr_self_adjoint. -/
theorem WHr_self_adjoint (f g : RSig) : innerR (WHr f) g = innerR f (WHr g) := by
  simp [innerR, WHr, chr, dotq, ZERO, REAL, IMAG, DIAG]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : WHr_parseval. -/
theorem WHr_parseval (f g : RSig) : innerR (WHr f) (WHr g) = 4 * innerR f g := by
  simp [innerR, WHr, chr, dotq, ZERO, REAL, IMAG, DIAG]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : WHr_involution. -/
theorem WHr_involution (f : RSig) (y : Q) : WHr (WHr f) y = 4 * f y := by
  rcases y with ⟨_ | _, _ | _⟩ <;> simp [WHr, chr, dotq, ZERO, REAL, IMAG, DIAG] <;> ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : WHr_scale. -/
theorem WHr_scale (a : ℝ) (f : RSig) (y : Q) : WHr (fun x => a * f x) y = a * WHr f y := by
  simp only [WHr]; ring

/-! ## Section 3: the normalised transform -/

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Ur. -/
noncomputable def Ur (f : RSig) : RSig := fun y => 2⁻¹ * WHr f y

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Ur_involution. -/
theorem Ur_involution (f : RSig) (y : Q) : Ur (Ur f) y = f y := by
  have h := WHr_involution f y
  rw [show Ur (Ur f) y = 2⁻¹ * WHr (fun x => 2⁻¹ * WHr f x) y from rfl, WHr_scale, h]
  ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Ur_isometry. -/
theorem Ur_isometry (f g : RSig) : innerR (Ur f) (Ur g) = innerR f g := by
  have h := WHr_parseval f g
  simp only [innerR, Ur] at h ⊢
  linear_combination (1 / 4 : ℝ) * h

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Ur_norm_preserving. -/
theorem Ur_norm_preserving (f : RSig) : innerR (Ur f) (Ur f) = innerR f f := Ur_isometry f f

/-! ## Section 4: the apex reflection -/

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Rop. -/
def Rop (f : RSig) : RSig := fun c => f (xorq DIAG c)

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Rop_self_adjoint. -/
theorem Rop_self_adjoint (f g : RSig) : innerR (Rop f) g = innerR f (Rop g) := by
  simp [innerR, Rop, xorq, ZERO, REAL, IMAG, DIAG]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Rop_orthogonal. -/
theorem Rop_orthogonal (f g : RSig) : innerR (Rop f) (Rop g) = innerR f g := by
  simp [innerR, Rop, xorq, ZERO, REAL, IMAG, DIAG]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : Rop_involution. -/
theorem Rop_involution (f : RSig) (c : Q) : Rop (Rop f) c = f c := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : eigenspaces_orthogonal. -/
theorem eigenspaces_orthogonal (f g : RSig) (hf : ∀ c, Rop f c = f c)
    (hg : ∀ c, Rop g c = -g c) : innerR f g = 0 := by
  have K : innerR f g = -innerR f g := by
    calc innerR f g = innerR (Rop f) g := innerR_congr _ _ _ _ (fun c => (hf c).symm) (fun _ => rfl)
      _ = innerR f (Rop g) := Rop_self_adjoint f g
      _ = innerR f (fun c => -g c) := innerR_congr _ _ _ _ (fun _ => rfl) hg
      _ = -innerR f g := innerR_neg_r f g
  linarith

/-! ## Section 5: the standing-wave amplitude -/

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : ampR. -/
def ampR (c : Q) : ℝ := (amp c : ℝ)

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : ampR_values. -/
theorem ampR_values : ampR ZERO = -1 ∧ ampR REAL = 0 ∧ ampR IMAG = 0 ∧ ampR DIAG = 1 := by
  obtain ⟨h0, hr, hi, hd⟩ := amp_values
  simp [ampR, h0, hr, hi, hd]

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : ampR_eigen. -/
theorem ampR_eigen (c : Q) : Rop ampR c = -ampR c := by
  have h := amp_apex_antisym c
  simp only [apex] at h
  simp [Rop, ampR, h]

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : ampR_norm_sq. -/
theorem ampR_norm_sq : innerR ampR ampR = 2 := by
  obtain ⟨h0, hr, hi, hd⟩ := ampR_values
  simp only [innerR, h0, hr, hi, hd]; norm_num

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : ampR_norm_preserved. -/
theorem ampR_norm_preserved : innerR (Ur ampR) (Ur ampR) = 2 := by
  rw [Ur_isometry, ampR_norm_sq]

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : ampR_orthogonal_to_nodes. -/
theorem ampR_orthogonal_to_nodes (g : RSig) (hg : ∀ c, Rop g c = g c) : innerR g ampR = 0 :=
  eigenspaces_orthogonal g ampR hg ampR_eigen

/-- ORACLE: spectral-theory/WalshHadamardHilbert.v : walsh_hadamard_hilbert_lift. -/
theorem walsh_hadamard_hilbert_lift :
    (∀ f, 0 ≤ innerR f f) ∧
    (∀ f, innerR f f = 0 → f ZERO = 0 ∧ f REAL = 0 ∧ f IMAG = 0 ∧ f DIAG = 0) ∧
    (∀ f g, innerR (WHr f) g = innerR f (WHr g)) ∧
    (∀ f g, innerR (WHr f) (WHr g) = 4 * innerR f g) ∧
    (∀ f g, innerR (Ur f) (Ur g) = innerR f g) ∧
    (∀ f y, Ur (Ur f) y = f y) ∧
    (∀ f g, innerR (Rop f) g = innerR f (Rop g)) ∧
    (∀ f c, Rop (Rop f) c = f c) ∧
    (∀ f g, (∀ c, Rop f c = f c) → (∀ c, Rop g c = -g c) → innerR f g = 0) ∧
    (∀ c, Rop ampR c = -ampR c) ∧
    innerR ampR ampR = 2 ∧
    innerR (Ur ampR) (Ur ampR) = 2 :=
  ⟨innerR_pos, innerR_definite, WHr_self_adjoint, WHr_parseval, Ur_isometry, Ur_involution,
    Rop_self_adjoint, Rop_involution, eigenspaces_orthogonal, ampR_eigen, ampR_norm_sq,
    ampR_norm_preserved⟩

/-! ## Identification with mathlib's matrices and Euclidean space -/

/-- The real Sylvester–Hadamard matrix. -/
def hadamardR : Matrix Q Q ℝ := Matrix.of chr

theorem chr_sym (a y : Q) : chr a y = chr y a := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl

/-- `hadamardR` is `StandingWaveSpectrum.hadamardQ` (`= H₂ ⊗ₖ H₂`) cast to `ℝ`. -/
theorem hadamardR_eq_map : hadamardR = hadamardQ.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [hadamardR, hadamardQ, of_apply, map_apply, chr, chiq]
  split <;> simp

theorem WHr_eq_mulVec (f : RSig) : WHr f = hadamardR *ᵥ f := by
  funext y
  rw [mulVec, dotProduct, sum_Q]
  simp only [WHr, hadamardR, of_apply, chr_sym y]

theorem hadamardR_isHermitian : hadamardR.IsHermitian := by
  ext i j
  simp [hadamardR, chr_sym]

/-- `WHr` is a symmetric (self-adjoint) operator on `EuclideanSpace ℝ Q`. -/
theorem WHr_isSymmetric : (Matrix.toEuclideanLin hadamardR).IsSymmetric :=
  Matrix.isHermitian_iff_isSymmetric.mp hadamardR_isHermitian

/-- The matrix of `Ur`. -/
noncomputable def UrMat : Matrix Q Q ℝ := (2⁻¹ : ℝ) • hadamardR

theorem Ur_eq_mulVec (f : RSig) : Ur f = UrMat *ᵥ f := by
  funext y
  simp [Ur, UrMat, WHr_eq_mulVec, smul_mulVec]

theorem UrMat_mul_self : UrMat * UrMat = 1 := by
  ext i j
  rw [mul_apply, sum_Q]
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [UrMat, hadamardR, chr, dotq, ZERO, REAL, IMAG, DIAG, Q.ext_iff] <;>
    norm_num

/-- `Ur` is orthogonal: its matrix lies in `Matrix.orthogonalGroup Q ℝ`. -/
theorem UrMat_mem_orthogonalGroup : UrMat ∈ Matrix.orthogonalGroup Q ℝ := by
  have hs : UrMatᵀ = UrMat := by
    ext i j; simp [UrMat, hadamardR, chr_sym]
  rw [Matrix.mem_orthogonalGroup_iff, hs, UrMat_mul_self]

end TDLean.Spectral.WalshHadamardHilbert
