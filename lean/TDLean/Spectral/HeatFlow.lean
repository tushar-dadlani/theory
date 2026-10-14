/-
  TDLean.Spectral.HeatFlow

  ORACLE: spectral-theory/HeatFlow.v

  What is proved. On real signals `f : P3 → ℝ` over the Boolean cube `𝔽₂³` (from
  `WalshHadamard`), the lazy bit-flip walk
  `step f x = f x / 2 + (f (x ⊕ e0) + f (x ⊕ e1) + f (x ⊕ e2)) / 6` is diagonalised by the
  real Walsh–Hadamard transform `WHr`: `WHr (step f) y = mu y * WHr f y` with
  `mu y = 1/2 + (χ(e0,y) + χ(e1,y) + χ(e2,y))/6 ∈ {1, 2/3, 1/3, 0}`; iterating gives
  `mu y ^ k`; `mu 0 = 1`, `0 ≤ mu y ≤ 2/3` for `y ≠ 0`; the DC coefficient is conserved;
  every other coefficient decays like `(2/3)^k`; the flat signal at the mean has the same DC
  coefficient and no other. All 10 Rocq results are ported.

  mathlib identifications.
  * `WHr f = (hadamard.map Int.cast) *ᵥ f` (`WHr_eq_mulVec`), with `hadamard` the
    Sylvester–Hadamard matrix of `WalshHadamard`.
  * `step` is the `ℝ`-linear map `stepLin`; `iterate k = (step)^[k]` (`iterate_eq`), and each
    Walsh character `x ↦ χ(x, y)` is an eigenvector: `Module.End.HasEigenvector stepLin (mu y)
    (chr · y)` (`hasEigenvector_chr`). So the spectrum of the walk is `{1, 2/3, 1/3, 0}`.

  Findings.
  * `heat_equilibrium` is stated on Walsh coefficients only; the convergence it describes in
    words is true in signal space too: `iterate k f x → mean f` for every `x`
    (`tendsto_iterate_equilib`, via the inversion `WHr ∘ WHr = 8 · id`, `WHr_involution`).
  * All statements are correct as stated.

  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.WalshHadamard
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace TDLean.Spectral.HeatFlow

open TDLean.Spectral.WalshHadamard Filter Topology Matrix

noncomputable section

/-- ORACLE: spectral-theory/HeatFlow.v : RSig. -/
abbrev RSig := P3 → ℝ

/-- ORACLE: spectral-theory/HeatFlow.v : chr. -/
def chr (a y : P3) : ℝ := if dot a y then -1 else 1

/-- ORACLE: spectral-theory/HeatFlow.v : WHr. -/
def WHr (f : RSig) : RSig := fun y => (allP.map fun x => chr x y * f x).sum

/-- ORACLE: spectral-theory/HeatFlow.v : e0. -/
def e0 : P3 := ⟨true, false, false⟩
/-- ORACLE: spectral-theory/HeatFlow.v : e1. -/
def e1 : P3 := ⟨false, true, false⟩
/-- ORACLE: spectral-theory/HeatFlow.v : e2. -/
def e2 : P3 := ⟨false, false, true⟩

/-- ORACLE: spectral-theory/HeatFlow.v : step. -/
def step (f : RSig) : RSig :=
  fun x => 2⁻¹ * f x + 6⁻¹ * (f (xor3 x e0) + f (xor3 x e1) + f (xor3 x e2))

/-- ORACLE: spectral-theory/HeatFlow.v : mu. -/
def mu (y : P3) : ℝ := 2⁻¹ + 6⁻¹ * (chr e0 y + chr e1 y + chr e2 y)

/-- ORACLE: spectral-theory/HeatFlow.v : iterate. -/
def iterate : ℕ → RSig → RSig
  | 0, f => f
  | k + 1, f => step (iterate k f)

/-! ## Section 1: Walsh diagonalises the diffusion -/

/-- ORACLE: spectral-theory/HeatFlow.v : step_diagonal. -/
theorem step_diagonal (f : RSig) (y : P3) : WHr (step f) y = mu y * WHr f y := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [WHr, step, mu, chr, dot, xor3, e0, e1, e2, allP] <;> ring

/-- ORACLE: spectral-theory/HeatFlow.v : iterate_spectrum. -/
theorem iterate_spectrum (k : ℕ) (f : RSig) (y : P3) :
    WHr (iterate k f) y = mu y ^ k * WHr f y := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => rw [iterate, step_diagonal, ih]; ring

/-! ## Section 2: the spectrum -/

/-- ORACLE: spectral-theory/HeatFlow.v : mu_zero. -/
theorem mu_zero : mu zero3 = 1 := by
  simp [mu, chr, dot, e0, e1, e2, zero3]; norm_num

/-- ORACLE: spectral-theory/HeatFlow.v : mu_bound. -/
theorem mu_bound (y : P3) (hy : y ≠ zero3) : 0 ≤ mu y ∧ mu y ≤ 2 / 3 := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    first
    | exact absurd rfl hy
    | (simp [mu, chr, dot, e0, e1, e2]; norm_num)

/-! ## Section 3: conservation and decay -/

/-- ORACLE: spectral-theory/HeatFlow.v : dc_preserved. -/
theorem dc_preserved (k : ℕ) (f : RSig) : WHr (iterate k f) zero3 = WHr f zero3 := by
  rw [iterate_spectrum, mu_zero, one_pow, one_mul]

/-- ORACLE: spectral-theory/HeatFlow.v : ac_decay. -/
theorem ac_decay (k : ℕ) (f : RSig) (y : P3) (hy : y ≠ zero3) :
    |WHr (iterate k f) y| ≤ (2 / 3) ^ k * |WHr f y| := by
  obtain ⟨h0, h1⟩ := mu_bound y hy
  rw [iterate_spectrum, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) (abs_nonneg _)

/-! ## Section 4: the equilibrium -/

/-- ORACLE: spectral-theory/HeatFlow.v : mean. -/
def mean (f : RSig) : ℝ := 8⁻¹ * WHr f zero3

/-- ORACLE: spectral-theory/HeatFlow.v : equilib. -/
def equilib (f : RSig) : RSig := fun _ => mean f

/-- ORACLE: spectral-theory/HeatFlow.v : WHr_equilib_dc. -/
theorem WHr_equilib_dc (f : RSig) : WHr (equilib f) zero3 = WHr f zero3 := by
  simp only [WHr, equilib, mean]
  simp [chr, dot, zero3, allP]; ring

/-- ORACLE: spectral-theory/HeatFlow.v : WHr_equilib_ac. -/
theorem WHr_equilib_ac (f : RSig) (y : P3) (hy : y ≠ zero3) : WHr (equilib f) y = 0 := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    first
    | exact absurd rfl hy
    | (simp only [WHr, equilib]; simp [chr, dot, allP]; try ring)

/-- ORACLE: spectral-theory/HeatFlow.v : heat_equilibrium. -/
theorem heat_equilibrium (k : ℕ) (f : RSig) (y : P3) :
    (y = zero3 → WHr (iterate k f) y = WHr (equilib f) y) ∧
    (y ≠ zero3 →
      |WHr (iterate k f) y - WHr (equilib f) y| ≤ (2 / 3) ^ k * |WHr f y|) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · subst hy; rw [dc_preserved, WHr_equilib_dc]
  · rw [WHr_equilib_ac f y hy, sub_zero]; exact ac_decay k f y hy

/-- ORACLE: spectral-theory/HeatFlow.v : mu_spectrum. -/
theorem mu_spectrum :
    mu ⟨false, false, false⟩ = 1 ∧ mu ⟨true, false, false⟩ = 2 / 3 ∧
    mu ⟨true, true, false⟩ = 1 / 3 ∧ mu ⟨true, true, true⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mu, chr, dot, e0, e1, e2] <;> norm_num

/-! ## mathlib identifications -/

theorem chr_eq_chi (a y : P3) : chr a y = (chi a y : ℝ) := by
  unfold chr chi signb; split <;> simp

/-- `WHr` is multiplication by the (real) Sylvester–Hadamard matrix. -/
theorem WHr_eq_mulVec (f : RSig) : WHr f = (hadamard.map (Int.cast : ℤ → ℝ)) *ᵥ f := by
  funext y
  simp only [WHr, Matrix.mulVec, dotProduct, Matrix.map_apply, hadamard, Matrix.of_apply,
    sum_univ_eq, chr_eq_chi, chi_sym y]

/-- Rocq's `iterate` is the `k`-fold iterate of `step`. -/
theorem iterate_eq (k : ℕ) (f : RSig) : iterate k f = step^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate, ih, Function.iterate_succ_apply']

/-- The diffusion step as an `ℝ`-linear endomorphism. -/
def stepLin : Module.End ℝ RSig where
  toFun := step
  map_add' f g := by funext x; simp only [step, Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [step, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- Each Walsh character is an eigenvector of the walk, with eigenvalue `mu y`. -/
theorem hasEigenvector_chr (y : P3) :
    Module.End.HasEigenvector stepLin (mu y) (fun x => chr x y) := by
  refine Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    funext x
    change step (fun x => chr x y) x = mu y * chr x y
    rcases x with ⟨_ | _, _ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
      simp [step, mu, chr, dot, xor3, e0, e1, e2] <;> norm_num
  · intro h
    have := congrFun h zero3
    simp [chr, dot, zero3] at this

/-- Walsh inversion over `ℝ`: `WHr ∘ WHr = 8 · id`. -/
theorem WHr_involution (f : RSig) (x : P3) : WHr (WHr f) x = 8 * f x := by
  rcases x with ⟨_ | _, _ | _, _ | _⟩ <;> simp [WHr, allP, chr, dot] <;> ring

/-- `μ y ^ k → [y = 0]`. -/
theorem tendsto_mu_pow (y : P3) :
    Tendsto (fun k => mu y ^ k) atTop (𝓝 (if y = zero3 then 1 else 0)) := by
  by_cases hy : y = zero3
  · subst hy; simp [mu_zero]
  · rw [if_neg hy]
    obtain ⟨h0, h1⟩ := mu_bound y hy
    exact tendsto_pow_atTop_nhds_zero_of_lt_one h0 (by linarith)

/-- The heat flow converges pointwise, in signal space, to the flat signal at the mean. -/
theorem tendsto_iterate_equilib (f : RSig) (x : P3) :
    Tendsto (fun k => iterate k f x) atTop (𝓝 (equilib f x)) := by
  have hrep : ∀ k, iterate k f x =
      8⁻¹ * (allP.map fun y => chr y x * (mu y ^ k * WHr f y)).sum := by
    intro k
    have h := WHr_involution (iterate k f) x
    have h2 : (allP.map fun y => chr y x * (mu y ^ k * WHr f y)).sum = 8 * iterate k f x := by
      rw [← h]
      change _ = (allP.map fun y => chr y x * WHr (iterate k f) y).sum
      simp only [iterate_spectrum]
    rw [h2]; ring
  rw [show (fun k => iterate k f x) = _ from funext hrep]
  have hlim : Tendsto (fun k => 8⁻¹ * (allP.map fun y => chr y x * (mu y ^ k * WHr f y)).sum)
      atTop (𝓝 (8⁻¹ * (allP.map fun y =>
        chr y x * ((if y = zero3 then 1 else 0) * WHr f y)).sum)) := by
    refine Tendsto.const_mul _ ?_
    simp only [← sum_univ_eq]
    refine tendsto_finset_sum _ fun y _ => ?_
    exact ((tendsto_mu_pow y).mul_const _).const_mul _
  convert hlim using 2
  simp only [← sum_univ_eq, equilib, mean]
  rw [Finset.sum_eq_single zero3 (fun b _ hb => by simp [hb]) (by simp)]
  simp [chr, dot, zero3]

end

end TDLean.Spectral.HeatFlow
