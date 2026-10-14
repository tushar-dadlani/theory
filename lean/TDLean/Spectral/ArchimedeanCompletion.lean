/-
  TDLean.Spectral.ArchimedeanCompletion

  ORACLE: spectral-theory/ArchimedeanCompletion.v

  What the Rocq file proves. With `cvQ` the convergence of a rational sequence to a
  constructive real (`CRealCv`):
  * `cvQ_const`: a constant sequence `q` converges to `inject_Q q`;
  * `archimedean_climit`: a sequence eventually equal to `n` converges to `n`;
  * `archimedean_recon_climit`: a sequence `a` with `a B = (fabs (primes_upto B) ks)⁻¹` for
    some factorisation exponents `ks` of `n` at every cutoff `B ≥ n` converges to `n`;
  * `archimedean_place_climit`: the constant sequence `n` converges to `n`.
  The "CReal limit" of the header is the limit of an eventually constant sequence: by
  `ArchimedeanTower` the reconstruction already equals `n` at every `B ≥ n`.

  Transcription. `CReal` ↦ `ℝ`, `inject_Q` ↦ the cast `ℚ → ℝ`, `cvQ` is `CRealCv.cvQ`, which
  is `Tendsto · atTop (𝓝 ·)` of the cast sequence (`CRealCv.cvQ_iff_tendsto`).

  mathlib identifications. Through `cvQ_iff_tendsto`: `cvQ_const` is `tendsto_const_nhds`,
  `archimedean_climit` is `Tendsto.congr'` of it. The honest form of the reconstruction limit
  is over mathlib's `padicNorm` (`ArchimedeanTower.archimedean_padicNorm`):
  `B ↦ (∏_{p ≤ B prime} |n|_p)⁻¹` tends to `n` — indeed equals `n` for all `B ≥ n`
  (`padicNorm_recon_tendsto`, `padicNorm_recon_eventually_eq`).

  Findings. All true as stated. The hypothesis `0 < n` of `archimedean_climit` and
  `archimedean_place_climit` is not used (both hold for every integer `n`); it is needed in
  `archimedean_recon_climit` only through `ArchimedeanTower`. No limit process beyond an
  eventually constant sequence is involved. Axioms: Rocq uses only the CReal completion
  (constructive); Lean `[propext, Classical.choice, Quot.sound]` (LEDGER §2).
-/
import TDLean.Spectral.ArchimedeanTower
import TDLean.Spectral.CRealCv

namespace TDLean.Spectral.ArchimedeanCompletion

open Filter Topology Finset TDLean.Spectral.CRealCv TDLean.Spectral.ArchimedeanTower
  TDLean.Spectral.ProductFormulaQ TDLean.Spectral.PrimeFactorizationN

/-- ORACLE: spectral-theory/ArchimedeanCompletion.v : cvQ_const.
A constant rational sequence converges to its real embedding. -/
theorem cvQ_const (q : ℚ) : cvQ (fun _ => q) (q : ℝ) :=
  (cvQ_iff_tendsto _ _).2 tendsto_const_nhds

/-- ORACLE: spectral-theory/ArchimedeanCompletion.v : archimedean_climit.
A sequence eventually equal to `n` converges to `n` (the hypothesis `0 < n` is unused). -/
theorem archimedean_climit (a : ℕ → ℚ) (n : ℤ) (K : ℕ) (_Hn : 0 < n)
    (Heq : ∀ B, K ≤ B → a B = (n : ℚ)) : cvQ a ((n : ℚ) : ℝ) :=
  cvQ_eventually_eq a (fun _ => (n : ℚ)) _ K Heq (cvQ_const _)

/-- ORACLE: spectral-theory/ArchimedeanCompletion.v : archimedean_recon_climit.
A sequence realising the primorial reconstruction `(fabs (primes_upto B) ks)⁻¹` of `n` at
every cutoff `B ≥ n` converges to `n`. -/
theorem archimedean_recon_climit (a : ℕ → ℚ) (n : ℤ) (Hn : 0 < n)
    (Hrec : ∀ B : ℕ, n.toNat ≤ B → ∃ ks : List ℕ, (∀ p ∈ primes_upto B, ZPrime p) ∧
      (primes_upto B).length = ks.length ∧ code (primes_upto B) ks = n ∧
      a B = (fabs (primes_upto B) ks)⁻¹) :
    cvQ a ((n : ℚ) : ℝ) := by
  refine archimedean_climit a n n.toNat Hn fun B HB => ?_
  obtain ⟨ks, Hpr, Hlen, Hcode, Ha⟩ := Hrec B HB
  rw [Ha, ← Hcode]; exact (fabs_recip _ _ Hpr Hlen).symm

/-- ORACLE: spectral-theory/ArchimedeanCompletion.v : archimedean_place_climit.
The constant sequence `n` converges to `n` (`0 < n` unused). -/
theorem archimedean_place_climit (n : ℤ) (_Hn : 0 < n) :
    cvQ (fun _ => (n : ℚ)) ((n : ℚ) : ℝ) :=
  cvQ_const _

/-! ## mathlib form: the `p`-adic reconstruction -/

/-- For `B ≥ n`, `(∏_{p ≤ B} |n|_p)⁻¹ = n`: the reconstruction is eventually constant. -/
theorem padicNorm_recon_eventually_eq (n : ℕ) (hn : 0 < n) :
    ∀ᶠ B in atTop, (∏ p ∈ primesLE B, padicNorm p (n : ℚ))⁻¹ = (n : ℚ) := by
  filter_upwards [eventually_ge_atTop n] with B hB
  exact (archimedean_padicNorm n B hn hB).symm

/-- The archimedean value `n` is the limit of `B ↦ (∏_{p ≤ B prime} |n|_p)⁻¹` in `ℝ`. -/
theorem padicNorm_recon_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun B => (((∏ p ∈ primesLE B, padicNorm p (n : ℚ))⁻¹ : ℚ) : ℝ)) atTop
      (𝓝 (n : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [padicNorm_recon_eventually_eq n hn] with B hB
  rw [hB]; simp

/-- The same as a `cvQ` statement. -/
theorem padicNorm_recon_climit (n : ℕ) (hn : 0 < n) :
    cvQ (fun B => (∏ p ∈ primesLE B, padicNorm p (n : ℚ))⁻¹) (((n : ℤ) : ℚ) : ℝ) := by
  rw [cvQ_iff_tendsto]; simpa using padicNorm_recon_tendsto n hn

end TDLean.Spectral.ArchimedeanCompletion
