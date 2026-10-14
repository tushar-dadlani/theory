/-
  TDLean.Spectral.Parseval

  ORACLE: spectral-theory/Parseval.v

  WHAT IS PROVED. All 8 Rocq results: Plancherel and Parseval for the FINITE discrete Fourier
  transform `DFT N f m = Σ_{k<N} f k · wc^{mk}` of wave 14's `DFTInversion` (not the `ℓ²`
  Parseval of `Ell2Parseval`/`Ell2Basis`, nor Fourier series on the circle). For `0 < N`:
  * `plancherel_N`: `N · Σ_{k<N} f k · conj(g k) = Σ_{m<N} DFT f m · conj(DFT g m)`;
  * `plancherel`: `Σ_{k<N} f k · conj(g k) = N⁻¹ · Σ_{m<N} DFT f m · conj(DFT g m)`;
  * `parseval` (`g = f`) and `parseval_norm`: `Σ |f k|² = N⁻¹ Σ |DFT f m|²`.
  Route as in Rocq: conjugation commutes with the transform (`conj_wc_pow`, `Csum_conj`,
  `conj_DFT`), the key "synthesis of the analysis" `Σ_m wc^{mk} conj(DFT g m) = N conj(g k)`
  (`sum_wc_conjDFT`, from `DFTInversion.orthogonality_2`), finite Fubini, delta extraction.

  TRANSCRIPTION. `Csum f N` = `∑ k ∈ range N`, `Cconj` = `starRingEnd ℂ`, `Cnorm2` =
  `Complex.normSq`, `RtoC (INR N)` = `(N : ℂ)`, `Cinv` = `⁻¹` (dictionary rows).

  MATHLIB IDENTIFICATIONS. Through `DFTInversion.DFT_eq_dft` (the Rocq `DFT` is mathlib's
  `ZMod.dft` read through `ZMod.val`), Plancherel/Parseval for mathlib's `ZMod.dft` on
  `ZMod N → ℂ`, `N ≠ 0`, which mathlib does not have:
  * `plancherel_zmod`: `Σ_j Φ j · conj(Ψ j) = N⁻¹ Σ_k 𝓕Φ k · conj(𝓕Ψ k)`;
  * `parseval_zmod`: `Σ_j ‖Φ j‖² = N⁻¹ Σ_k ‖𝓕Φ k‖²` (real form).

  FINDINGS. All true as stated, none vacuous; `0 < N` is needed only for the `N⁻¹` forms and
  the orthogonality step (at `N = 0` all sums are empty, so `plancherel_N` would hold too).
  Rocq: classical Reals axioms; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DFTInversion

namespace TDLean.Spectral.Parseval

open Complex Finset
open TDLean.Spectral.RootsOfUnity (w)
open TDLean.Spectral.DFTInversion (wc DFT orthogonality_2 DFT_eq_dft sum_range_eq_sum_zmod)

/-! ## Conjugation commutes with the transform -/

/-- ORACLE: spectral-theory/Parseval.v : conj_wc_pow. `conj(wc^j) = w^j`. -/
theorem conj_wc_pow (N j : ℕ) : starRingEnd ℂ (wc N ^ j) = w N ^ j := by
  rw [map_pow, wc, conj_conj]

/-- ORACLE: spectral-theory/Parseval.v : Csum_conj. -/
theorem Csum_conj (f : ℕ → ℂ) (N : ℕ) :
    starRingEnd ℂ (∑ i ∈ range N, f i) = ∑ i ∈ range N, starRingEnd ℂ (f i) := map_sum _ _ _

/-- ORACLE: spectral-theory/Parseval.v : conj_DFT.
`conj(DFT g m) = Σ_{l<N} conj(g l) · w^{ml}`. -/
theorem conj_DFT (N : ℕ) (g : ℕ → ℂ) (m : ℕ) :
    starRingEnd ℂ (DFT N g m) = ∑ l ∈ range N, starRingEnd ℂ (g l) * w N ^ (m * l) := by
  rw [DFT, Csum_conj]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul, conj_wc_pow]

/-! ## The key lemma -/

/-- ORACLE: spectral-theory/Parseval.v : sum_wc_conjDFT.
`Σ_{m<N} wc^{mk} · conj(DFT g m) = N · conj(g k)` for `k < N`. -/
theorem sum_wc_conjDFT (N : ℕ) (g : ℕ → ℂ) (k : ℕ) (_hN : 0 < N) (hk : k < N) :
    ∑ m ∈ range N, wc N ^ (m * k) * starRingEnd ℂ (DFT N g m)
      = (N : ℂ) * starRingEnd ℂ (g k) := by
  simp_rw [conj_DFT, mul_sum]
  rw [sum_comm]
  have h : ∀ l ∈ range N, ∑ m ∈ range N, wc N ^ (m * k) * (starRingEnd ℂ (g l) * w N ^ (m * l))
      = if k = l then starRingEnd ℂ (g l) * (N : ℂ) else 0 := fun l hl => by
    have ho := orthogonality_2 N l k (mem_range.1 hl) hk
    calc ∑ m ∈ range N, wc N ^ (m * k) * (starRingEnd ℂ (g l) * w N ^ (m * l))
        = starRingEnd ℂ (g l) * ∑ m ∈ range N, wc N ^ (m * k) * w N ^ (m * l) := by
          rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
      _ = _ := by
          rw [ho]; by_cases hkl : k = l
          · rw [if_pos hkl.symm, if_pos hkl]
          · rw [if_neg (Ne.symm hkl), if_neg hkl, mul_zero]
  rw [sum_congr rfl h, sum_ite_eq, if_pos (mem_range.2 hk), mul_comm]

/-! ## Plancherel and Parseval -/

/-- ORACLE: spectral-theory/Parseval.v : plancherel_N.
`N · Σ_{k<N} f k conj(g k) = Σ_{m<N} DFT f m · conj(DFT g m)`. -/
theorem plancherel_N (N : ℕ) (f g : ℕ → ℂ) (hN : 0 < N) :
    (N : ℂ) * ∑ k ∈ range N, f k * starRingEnd ℂ (g k)
      = ∑ m ∈ range N, DFT N f m * starRingEnd ℂ (DFT N g m) := by
  simp_rw [DFT, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have := sum_wc_conjDFT N g k hN (mem_range.1 hk)
  simp only [DFT] at this
  rw [show (N : ℂ) * (f k * starRingEnd ℂ (g k)) = f k * ((N : ℂ) * starRingEnd ℂ (g k)) by
    ring, ← this, mul_sum]
  exact sum_congr rfl fun m _ => by ring

/-- ORACLE: spectral-theory/Parseval.v : plancherel.
`Σ_{k<N} f k conj(g k) = N⁻¹ Σ_{m<N} DFT f m · conj(DFT g m)`. -/
theorem plancherel (N : ℕ) (f g : ℕ → ℂ) (hN : 0 < N) :
    ∑ k ∈ range N, f k * starRingEnd ℂ (g k)
      = (N : ℂ)⁻¹ * ∑ m ∈ range N, DFT N f m * starRingEnd ℂ (DFT N g m) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [← plancherel_N N f g hN, inv_mul_cancel_left₀ hNc]

/-- ORACLE: spectral-theory/Parseval.v : parseval. Plancherel with `g = f`. -/
theorem parseval (N : ℕ) (f : ℕ → ℂ) (hN : 0 < N) :
    ∑ k ∈ range N, f k * starRingEnd ℂ (f k)
      = (N : ℂ)⁻¹ * ∑ m ∈ range N, DFT N f m * starRingEnd ℂ (DFT N f m) :=
  plancherel N f f hN

/-- ORACLE: spectral-theory/Parseval.v : parseval_norm.
`Σ_{k<N} |f k|² = N⁻¹ Σ_{m<N} |DFT f m|²` (`Cnorm2 = normSq`). -/
theorem parseval_norm (N : ℕ) (f : ℕ → ℂ) (hN : 0 < N) :
    ∑ k ∈ range N, ((normSq (f k) : ℝ) : ℂ)
      = (N : ℂ)⁻¹ * ∑ m ∈ range N, ((normSq (DFT N f m) : ℝ) : ℂ) := by
  simp_rw [← mul_conj]
  exact parseval N f hN

/-! ## mathlib's `ZMod.dft` -/

section ZModDFT

variable (N : ℕ) [NeZero N]

/-- Plancherel for mathlib's `ZMod.dft`: `Σ_j Φ j conj(Ψ j) = N⁻¹ Σ_k 𝓕Φ k conj(𝓕Ψ k)`. -/
theorem plancherel_zmod (Φ Ψ : ZMod N → ℂ) :
    ∑ j : ZMod N, Φ j * starRingEnd ℂ (Ψ j)
      = (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.dft Φ k * starRingEnd ℂ (ZMod.dft Ψ k) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h := plancherel N (fun n => Φ n) (fun n => Ψ n) hN
  rw [sum_range_eq_sum_zmod N, sum_range_eq_sum_zmod N] at h
  simp only [ZMod.natCast_zmod_val, DFT_eq_dft] at h
  exact h

/-- Parseval for mathlib's `ZMod.dft`: `Σ_j ‖Φ j‖² = N⁻¹ Σ_k ‖𝓕Φ k‖²`. -/
theorem parseval_zmod (Φ : ZMod N → ℂ) :
    ∑ j : ZMod N, ‖Φ j‖ ^ 2 = (N : ℝ)⁻¹ * ∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 := by
  have h := plancherel_zmod N Φ Φ
  simp_rw [mul_conj, normSq_eq_norm_sq] at h
  have h2 : ((∑ j : ZMod N, ‖Φ j‖ ^ 2 : ℝ) : ℂ)
      = (((N : ℝ)⁻¹ * ∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h ⊢; exact h
  exact_mod_cast h2

end ZModDFT

end TDLean.Spectral.Parseval
