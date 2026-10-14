/-
  TDLean.Spectral.Ell2Spectral

  ORACLE: spectral-theory/Ell2Spectral.v

  WHAT IS PROVED. For a bounded real symbol `a` (`|a n| ≤ M`) and the diagonal operator
  `D_a = Dmul a` on real ℓ²: the `i`-th coefficient of `D_a f` is `a(i)⟨f, e i⟩`
  (`spec_coeff`); the partial sum `specsum a f N = Σ_{i≤N} a(i) f(i) e i` is the Fourier
  reconstruction `recon (D_a f) N` (`specsum_recon`), so `D_a f − specsum` is its tail
  (`spec_error`); and `‖D_a f − Σ_{i≤N} a(i) f(i) e i‖² → 0` (`spectral_theorem`, the same on
  `specsum`: `spectral_series`). All 5 Rocq results are ported (and `specsum`).

  WHAT "SPECTRAL THEOREM" MEANS HERE. The Rocq theorem is the reconstruction theorem
  (`Ell2Reconstruct.reconstruction`) applied to the vector `D_a f`: an operator that is
  diagonal in the basis `{e i}` is the sum of its diagonal. It says nothing about the
  spectrum. The precise spectral content is proved here, beyond Rocq:
  * `DmulL_hasSum`: `D_a F = Σ_i a(i) ⟪stdBasis i, F⟫ stdBasis i` in `lp _ 2` for every `F`
    (mathlib's standard `HilbertBasis`), i.e. `D_a = Σ a(i) P_i` strongly, `P_i` the rank-one
    projections;
  * `spectrum_DmulL`: `spectrum ℝ D_a = closure (range a)` in the Banach algebra
    `ℓ² →L[ℝ] ℓ²` (the eigenvalues `a(i)` are `Ell2Basis.DmulL_hasEigenvector`; the rest of
    the closure is approximate point spectrum; off the closure `D_{(μ − a)⁻¹}` inverts).
  `D_a` is self-adjoint (`Ell2Operator.DmulL_isSelfAdjoint`), so this is the spectral
  theorem for the bounded self-adjoint diagonal operators on ℓ²(ℕ, ℝ), multiplication-
  operator form.

  TRANSCRIPTION. `ip` is the total `Ell2.ip` (membership proofs dropped); `sum_f_R0 _ N` is
  `∑ i ∈ range (N + 1)`; `Un_cv` is `Tendsto · atTop (𝓝 ·)`. The section variables
  `a M Ha` become arguments (`spec_coeff`, `specsum_recon`, `spec_error` do not need `Ha`).

  FINDINGS. All true as stated. `spectral_series`'s hypothesis `Hd` (membership of the
  differences) is redundant: the differences are tails of an ℓ² vector. Rocq: classical
  reals + functional extensionality; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Reconstruct
import TDLean.Spectral.Ell2Operator
import Mathlib.Analysis.Normed.Algebra.Spectrum

namespace TDLean.Spectral.Ell2Spectral

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Basis
open TDLean.Spectral.Ell2Parseval TDLean.Spectral.Ell2Reconstruct TDLean.Spectral.Ell2Operator

/-- ORACLE: spectral-theory/Ell2Spectral.v : spec_coeff.
The `i`-th coefficient of `D_a f` is `a(i)⟨f, e i⟩`. -/
theorem spec_coeff (a f : ℕ → ℝ) (i : ℕ) (_Hf : Ell2 f) (_HDf : Ell2 (Dmul a f))
    (_Hei : Ell2 (e i)) : ip (Dmul a f) (e i) = a i * ip f (e i) := by
  rw [ip_coord_any, ip_coord_any, Dmul]

/-- Rocq `specsum f N`: `Σ_{i≤N} a(i) f(i) e i`, at coordinate `n`. -/
noncomputable def specsum (a f : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  fun n => ∑ i ∈ range (N + 1), a i * f i * e i n

/-- ORACLE: spectral-theory/Ell2Spectral.v : specsum_recon. -/
theorem specsum_recon (a f : ℕ → ℝ) (N n : ℕ) : specsum a f N n = recon (Dmul a f) N n := rfl

/-- ORACLE: spectral-theory/Ell2Spectral.v : spec_error. -/
theorem spec_error (a f : ℕ → ℝ) (N n : ℕ) :
    tail (Dmul a f) N n = Dmul a f n - specsum a f N n := rfl

/-- ORACLE: spectral-theory/Ell2Spectral.v : spectral_theorem.
`‖D_a f − Σ_{i≤N} a(i) f(i) e i‖² → 0`: reconstruction of the vector `D_a f`. -/
theorem spectral_theorem {a : ℕ → ℝ} {M : ℝ} (Ha : ∀ n, |a n| ≤ M) {f : ℕ → ℝ} (Hf : Ell2 f) :
    Tendsto (fun N => ip (tail (Dmul a f) N) (tail (Dmul a f) N)) atTop (𝓝 0) :=
  reconstruction (Dmul_Ell2 Ha Hf)

/-- ORACLE: spectral-theory/Ell2Spectral.v : spectral_series.
(The hypothesis `Hd` is not needed.) -/
theorem spectral_series {a : ℕ → ℝ} {M : ℝ} (Ha : ∀ n, |a n| ≤ M) {f : ℕ → ℝ} (Hf : Ell2 f)
    (_Hd : ∀ N, Ell2 (fun n => Dmul a f n - specsum a f N n)) :
    Tendsto (fun N => ip (fun n => Dmul a f n - specsum a f N n)
      (fun n => Dmul a f n - specsum a f N n)) atTop (𝓝 0) :=
  spectral_theorem Ha Hf

/-! ## The spectral content in mathlib's terms (beyond Rocq) -/

theorem stdBasis_repr (F : lp (fun _ : ℕ => ℝ) 2) (i : ℕ) : stdBasis.repr F i = F i := rfl

/-- `D_a = Σ_i a(i) P_i` strongly: for every `F ∈ ℓ²`,
`HasSum (fun i ↦ (a i * ⟪stdBasis i, F⟫) • stdBasis i) (D_a F)`. -/
theorem DmulL_hasSum (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) (F : lp (fun _ : ℕ => ℝ) 2) :
    HasSum (fun i => (a i * inner ℝ (stdBasis i) F) • stdBasis i) (DmulL a M Ha F) := by
  have h := stdBasis.hasSum_repr (DmulL a M Ha F)
  refine h.congr_fun fun i => ?_
  simp only [← stdBasis.repr_apply_apply, stdBasis_repr, DmulL_apply, Dmul]

/-- Every `a i` is in the spectrum of `D_a` in the Banach algebra `ℓ² →L[ℝ] ℓ²`. -/
theorem mem_spectrum_DmulL_clm (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) (i : ℕ) :
    a i ∈ spectrum ℝ (DmulL a M Ha) := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hv : (u : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2)
      (toL2 (e i) (Ell2_e i)) = 0 := by
    rw [hu]
    ext n
    simp only [ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, DmulL_apply, lp.coeFn_zero,
      Pi.zero_apply]
    change a i * e i n - Dmul a (e i) n = 0
    rw [Dmul_eigen]; ring
  have h0 : toL2 (e i) (Ell2_e i) = 0 := by
    have := congrArg (fun v => (↑u⁻¹ : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2) v) hv
    simpa [← ContinuousLinearMap.mul_apply] using this
  have h1 : (toL2 (e i) (Ell2_e i) : ℕ → ℝ) i = 1 := e_diag i
  rw [h0, lp.coeFn_zero] at h1
  exact zero_ne_one h1

/-- Off `closure (range a)`, `μ − D_a` is invertible (inverse `D_{(μ − a)⁻¹}`). -/
theorem not_mem_spectrum_DmulL (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) (μ : ℝ)
    (hμ : μ ∉ closure (Set.range a)) : μ ∉ spectrum ℝ (DmulL a M Ha) := by
  rw [Metric.mem_closure_iff] at hμ
  push_neg at hμ
  obtain ⟨δ, hδ, hb⟩ := hμ
  have hd : ∀ n, δ ≤ |μ - a n| := fun n => by
    have := hb (a n) ⟨n, rfl⟩; rwa [Real.dist_eq] at this
  have hne : ∀ n, μ - a n ≠ 0 := fun n h => by
    have := hd n; rw [h, abs_zero] at this; linarith
  set b : ℕ → ℝ := fun n => (μ - a n)⁻¹
  have Hb : ∀ n, |b n| ≤ δ⁻¹ := fun n => by
    simp only [b, abs_inv]; exact inv_anti₀ hδ (hd n)
  rw [spectrum.mem_iff, not_not]
  set T := algebraMap ℝ (lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2) μ - DmulL a M Ha
  have hT : ∀ F n, (T F : ℕ → ℝ) n = (μ - a n) * F n := fun F n => by
    simp only [T, ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, lp.coeFn_sub,
      lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, DmulL_apply, Dmul]
    ring
  refine ⟨⟨T, DmulL b δ⁻¹ Hb, ?_, ?_⟩, rfl⟩
  · ext F n
    rw [ContinuousLinearMap.mul_apply, hT, DmulL_apply, Dmul, ContinuousLinearMap.one_apply]
    simp only [b]; rw [← mul_assoc, mul_inv_cancel₀ (hne n), one_mul]
  · ext F n
    rw [ContinuousLinearMap.mul_apply, DmulL_apply, Dmul, hT, ContinuousLinearMap.one_apply]
    simp only [b]; rw [← mul_assoc, inv_mul_cancel₀ (hne n), one_mul]

/-- **The spectrum of `D_a`** in `ℓ² →L[ℝ] ℓ²` is the closure of the range of the symbol. -/
theorem spectrum_DmulL (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) :
    spectrum ℝ (DmulL a M Ha) = closure (Set.range a) := by
  apply Set.Subset.antisymm
  · intro μ hμ
    by_contra h
    exact not_mem_spectrum_DmulL a M Ha μ h hμ
  · refine closure_minimal ?_ (spectrum.isClosed (𝕜 := ℝ) _)
    rintro _ ⟨i, rfl⟩
    exact mem_spectrum_DmulL_clm a M Ha i

end TDLean.Spectral.Ell2Spectral
