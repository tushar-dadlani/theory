/-
  TDLean.Spectral.CVonMangoldtAbel

  ORACLE: spectral-theory/CVonMangoldtAbel.v

  WHAT IS PROVED. All five Rocq results. `Σ_{k ≤ N} Λ(k) = ψ(N)` (`sum_Lam_psi`, and over `ℂ`
  `Cpsum_Lam_psi`); the Dirichlet partial sum `Σ_{n ≤ M} pterm s n` is the Abel sum
  `Σ_{k ≤ M+1} Λ(k) k^{-s}` (`Cpsum_ac_pterm`, the `k = 0` term vanishes because `Λ 0 = 0`);
  summation by parts (`CAbelSummation.Cabel_summation'`) gives the Abel identity
  `Σ_{n ≤ M} pterm s n = ψ(M+1)(M+1)^{-s} − Cabel_correction Λ (gC s) M` (`phi_abel`); and each
  correction increment `(k+1)^{-s} − k^{-s}` is the cell integral `CgderivInt s k (k+1)`
  (`cell_increment`, from `CFTC.gC_FTC`).

  TRANSCRIPTION. Rocq `Lam` is `Λ = ArithmeticFunction.vonMangoldt`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`; the Rocq-`Lam` form is `sum_Lam_psi_coq`), `psi` is
  `Chebyshev.psi`, `sum_f_R0 f N` is `∑ k ∈ range (N + 1), f k`, `Cpsum` is `CSeries.Cpsum`,
  `RtoC` is the coercion, `INR k` is `(k : ℝ)`.

  BEYOND ROCQ (mathlib's `cpow` and interval integral). The correction is assembled into the
  integral it stands for: with `ψ = TDLean.PNT.psi` (the real-variable Chebyshev function),
  `Σ_{n=1}^{M+1} Λ(n) n^{-s} = ψ(M+1)(M+1)^{-s} + s ∫_1^{M+1} ψ(x) x^{-s-1} dx`
  (`phi_abel_integral`, every `s`, every `M`), via the cell form `phi_abel_cells`.

  FINDINGS. All true as stated, none vacuous. `cell_increment` takes the hypothesis
  `0 < k` (needed: `gC s 0 = Cpw 0 (−s) = 1` in Rocq's convention). Axioms: the standard three.
-/
import TDLean.Spectral.CVonMangoldtSeries
import TDLean.Spectral.CAbelSummation
import TDLean.Spectral.CFTC
import TDLean.Spectral.ChebyshevBound

namespace TDLean.Spectral.CVonMangoldtAbel

open Complex Finset MeasureTheory TDLean.Spectral.CexpFull TDLean.Spectral.CZetaTerm
  TDLean.Spectral.CDirichlet TDLean.Spectral.CVonMangoldtSeries TDLean.Spectral.Chebyshev
  TDLean.Spectral.CAbelSummation
open ArithmeticFunction

/-- ORACLE: spectral-theory/CVonMangoldtAbel.v : sum_Lam_psi. `Σ_{k=0}^{N} Λ(k) = ψ(N)`. -/
theorem sum_Lam_psi (N : ℕ) : ∑ k ∈ range (N + 1), Λ k = psi N := by
  induction N with
  | zero => simp [psi]
  | succ N ih => rw [sum_range_succ, ih, ChebyshevBound.psi_succ]

/-- `sum_Lam_psi` with Rocq's `Lam`. -/
theorem sum_Lam_psi_coq (N : ℕ) :
    ∑ k ∈ range (N + 1), VonMangoldtGlobal.Lam k = psi N := by
  simp only [VonMangoldtGlobal.Lam_eq_vonMangoldt]; exact sum_Lam_psi N

/-- ORACLE: spectral-theory/CVonMangoldtAbel.v : Cpsum_Lam_psi. -/
theorem Cpsum_Lam_psi (N : ℕ) :
    CSeries.Cpsum (fun k => ((Λ k : ℝ) : ℂ)) N = ((psi N : ℝ) : ℂ) := by
  rw [CSeries.Cpsum_eq, ← sum_Lam_psi, ofReal_sum]

section Abel

variable (s : ℂ)

/-- ORACLE: spectral-theory/CVonMangoldtAbel.v : Cpsum_ac_pterm. -/
theorem Cpsum_ac_pterm (M : ℕ) :
    CSeries.Cpsum (fun k => ((Λ k : ℝ) : ℂ) * gC s (k : ℝ)) (M + 1)
      = CSeries.Cpsum (pterm s) M := by
  rw [CSeries.Cpsum_eq, CSeries.Cpsum_eq, sum_range_succ' _ (M + 1)]
  simp [pterm, cterm]

/-- ORACLE: spectral-theory/CVonMangoldtAbel.v : phi_abel. The Abel identity. -/
theorem phi_abel (M : ℕ) :
    CSeries.Cpsum (pterm s) M
      = ((psi (M + 1) : ℝ) : ℂ) * gC s ((M + 1 : ℕ) : ℝ)
        - Cabel_correction (fun k => ((Λ k : ℝ) : ℂ)) (fun k => gC s (k : ℝ)) M := by
  rw [← Cpsum_ac_pterm, CSeries.Cpsum_eq,
    Cabel_summation' (fun k => ((Λ k : ℝ) : ℂ)) (fun k => gC s (k : ℝ)) M,
    ← ofReal_sum, sum_Lam_psi]

/-- ORACLE: spectral-theory/CVonMangoldtAbel.v : cell_increment. -/
theorem cell_increment (k : ℕ) (Hk : 0 < (k : ℝ)) (Hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) :
    gC s ((k + 1 : ℕ) : ℝ) - gC s (k : ℝ) = CFTC.CgderivInt s k (k + 1 : ℕ) Hk Hkle :=
  (CFTC.gC_FTC s _ _ Hk Hkle).symm

/-! ## Beyond Rocq: the integral representation -/

/-- `gC s ((k+2)) − gC s (k+1) = −s ∫_{k+1}^{k+2} x^{-s-1} dx`. -/
theorem gC_succ_sub (k : ℕ) :
    gC s ((k : ℝ) + 2) - gC s ((k : ℝ) + 1)
      = -s * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), (x : ℂ) ^ (-s - 1) := by
  rw [gC, gC, Cpw_eq_cpow (by positivity), Cpw_eq_cpow (by positivity),
    ← CFTC.integral_cpow_FTC s _ _ (by positivity) (by positivity)]
  exact intervalIntegral.integral_const_mul _ _

/-- The Abel identity in cells: `Σ_{n ≤ M} pterm s n
= ψ(M+1)(M+1)^{-s} + s Σ_{k<M} ψ(k+1) ∫_{k+1}^{k+2} x^{-s-1} dx`. -/
theorem phi_abel_cells (M : ℕ) :
    ∑ n ∈ range (M + 1), pterm s n
      = ((psi (M + 1) : ℝ) : ℂ) * (((M : ℝ) + 1 : ℝ) : ℂ) ^ (-s)
        + s * ∑ k ∈ range M, ((psi (k + 1) : ℝ) : ℂ)
            * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), (x : ℂ) ^ (-s - 1) := by
  have h := phi_abel s M
  rw [CSeries.Cpsum_eq] at h
  rw [h, Cabel_correction, sum_range_succ']
  have hc : gC s ((M + 1 : ℕ) : ℝ) = (((M : ℝ) + 1 : ℝ) : ℂ) ^ (-s) := by
    rw [gC, Cpw_eq_cpow (by positivity)]; push_cast; rfl
  rw [hc]
  have h0 : ∑ i ∈ range (0 + 1), ((Λ i : ℝ) : ℂ) = 0 := by simp
  rw [h0, zero_mul, add_zero, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← ofReal_sum, sum_Lam_psi]
  have := gC_succ_sub s k
  push_cast at this ⊢
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, this]
  ring

/-- On `[k+1, k+2)` Chebyshev's `ψ` is the constant `psi (k+1)`. -/
theorem PNT_psi_cell (k : ℕ) (x : ℝ) (h1 : (k : ℝ) + 1 ≤ x) (h2 : x < (k : ℝ) + 2) :
    TDLean.PNT.psi x = psi (k + 1) := by
  have hf : ⌊x⌋₊ = k + 1 := by
    rw [Nat.floor_eq_iff (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])]
    push_cast; constructor <;> linarith
  rw [psi_eq_PNT_psi, TDLean.PNT.psi, TDLean.PNT.psi, hf, Nat.floor_natCast]

/-- The cell integral of `ψ(x) x^{-s-1}`. -/
theorem integral_cell (k : ℕ) :
    (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), (TDLean.PNT.psi x : ℂ) * (x : ℂ) ^ (-s - 1))
      = ((psi (k + 1) : ℝ) : ℂ) * ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), (x : ℂ) ^ (-s - 1) := by
  refine (intervalIntegral.integral_congr_ae ?_).trans
    (intervalIntegral.integral_const_mul (((psi (k + 1) : ℝ) : ℂ)) _)
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (k : ℝ) + 2 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx hmem
  rw [Set.uIoc_of_le (by linarith)] at hmem
  rw [PNT_psi_cell k x hmem.1.le (lt_of_le_of_ne hmem.2 hx)]

/-- The cell integrand is interval integrable. -/
theorem intervalIntegrable_cell (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => (TDLean.PNT.psi x : ℂ) * (x : ℂ) ^ (-s - 1)) volume
      ((k : ℝ) + 1) ((k : ℝ) + 2) := by
  have hc : IntervalIntegrable (fun x : ℝ => ((psi (k + 1) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      volume ((k : ℝ) + 1) ((k : ℝ) + 2) := by
    refine (ContinuousOn.intervalIntegrable fun x hx => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    exact (continuousAt_const.mul
      (continuousAt_ofReal_cpow_const x (-s - 1) (Or.inr hx0.ne'))).continuousWithinAt
  refine hc.congr_ae ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (k : ℝ) + 2 := by
    rw [ae_iff]; simp
  rw [Set.uIoc_of_le (by linarith)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with x hmem hx
  rw [PNT_psi_cell k x hmem.1.le (lt_of_le_of_ne hmem.2 hx)]

/-- **The Abel identity as an integral**: for every `s` and `M`,
`Σ_{n=1}^{M+1} Λ(n) n^{-s} = ψ(M+1)(M+1)^{-s} + s ∫_1^{M+1} ψ(x) x^{-s-1} dx`, with
`ψ = TDLean.PNT.psi`. -/
theorem phi_abel_integral (M : ℕ) :
    ∑ n ∈ range (M + 1), pterm s n
      = (TDLean.PNT.psi ((M : ℝ) + 1) : ℂ) * (((M : ℝ) + 1 : ℝ) : ℂ) ^ (-s)
        + s * ∫ x in (1 : ℝ)..((M : ℝ) + 1), (TDLean.PNT.psi x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  rw [phi_abel_cells]
  have hint := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x : ℝ => (TDLean.PNT.psi x : ℂ) * (x : ℂ) ^ (-s - 1))
    (a := fun k : ℕ => (k : ℝ) + 1) (n := M) (fun k _ => by
      have := intervalIntegrable_cell s k
      simpa [add_assoc, one_add_one_eq_two] using this)
  simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hint
  rw [← hint]
  have hpsi : TDLean.PNT.psi ((M : ℝ) + 1) = psi (M + 1) := by
    rw [psi_eq_PNT_psi]; push_cast; rfl
  rw [hpsi]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [← integral_cell s k, add_assoc, one_add_one_eq_two]

end Abel

end TDLean.Spectral.CVonMangoldtAbel
