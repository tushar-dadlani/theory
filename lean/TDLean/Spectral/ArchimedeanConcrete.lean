/-
  TDLean.Spectral.ArchimedeanConcrete

  ORACLE: spectral-theory/ArchimedeanConcrete.v

  What the Rocq file proves. With `peel` the computable factorisation of `PadicValuation`,
  `recon n B := (fabs (primes_upto B) (peel (primes_upto B) n))⁻¹` is a concrete rational
  sequence in `B`, and `recon_climit`: for `0 < n` it converges (`cvQ`) to `n`. This discharges
  the "any realising sequence" hypothesis of `ArchimedeanCompletion.archimedean_recon_climit`.

  Transcription. `CReal` ↦ `ℝ`, `cvQ` is `CRealCv.cvQ` (= `Tendsto` of the cast sequence,
  `CRealCv.cvQ_iff_tendsto`).

  mathlib identifications. For `0 < n ≤ B`, `peel` returns `Nat.factorization`
  (`PadicValuation.peel_eq_factorization`), so `recon n B = (∏_{p ≤ B prime} |n|_p)⁻¹`
  (`recon_eq_prod_padicNorm`), which is `n` by the product formula (`recon_eq`). Hence the
  "limit" is that of an eventually constant sequence: `recon n B = n` for every `B ≥ n`
  (`recon_eventually_eq`), and `recon_tendsto` is the `Tendsto` form.

  Findings. True as stated, not vacuous. No limit process beyond eventual constancy is
  involved. Axioms: Rocq uses only the CReal completion; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ArchimedeanCompletion
import TDLean.Spectral.PadicValuation

namespace TDLean.Spectral.ArchimedeanConcrete

open Filter Topology Finset TDLean.Spectral.CRealCv TDLean.Spectral.ArchimedeanTower
  TDLean.Spectral.ArchimedeanCompletion TDLean.Spectral.ProductFormulaQ
  TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.PadicValuation

/-- The canonical, computable primorial reconstruction of `|n|_∞` at cutoff `B`. -/
def recon (n : ℤ) (B : ℕ) : ℚ := (fabs (primes_upto B) (peel (primes_upto B) n))⁻¹

/-- For `0 < n ≤ B`, `peel` factors `n` over the primes `≤ B`. -/
theorem code_peel (n : ℤ) (B : ℕ) (Hn : 0 < n) (HB : n ≤ (B : ℤ)) :
    code (primes_upto B) (peel (primes_upto B) n) = n :=
  peel_code _ _ (primes_upto_Forall B) (primes_upto_nodup B) Hn fun q Hq Hqn =>
    primes_upto_complete B q Hq (le_trans (Int.le_of_dvd Hn Hqn) HB)

/-- `recon n B = n` for `0 < n ≤ B`. -/
theorem recon_eq (n : ℤ) (B : ℕ) (Hn : 0 < n) (HB : n ≤ (B : ℤ)) : recon n B = n := by
  unfold recon
  rw [← fabs_recip _ _ (primes_upto_Forall B) (peel_length _ _).symm, code_peel n B Hn HB]

/-- ORACLE: spectral-theory/ArchimedeanConcrete.v : recon_climit.
The concrete reconstruction `recon n` converges to `n` for `0 < n`. -/
theorem recon_climit (n : ℤ) (Hn : 0 < n) : cvQ (recon n) ((n : ℚ) : ℝ) := by
  refine archimedean_recon_climit (recon n) n Hn fun B HB => ?_
  have HBn : n ≤ (B : ℤ) := by omega
  exact ⟨peel (primes_upto B) n, primes_upto_Forall B, (peel_length _ _).symm,
    code_peel n B Hn HBn, rfl⟩

/-! ## mathlib form -/

/-- The reconstruction is eventually constant, equal to `n`. -/
theorem recon_eventually_eq (n : ℤ) (Hn : 0 < n) : ∀ᶠ B in atTop, recon n B = n := by
  filter_upwards [eventually_ge_atTop n.toNat] with B hB
  exact recon_eq n B Hn (by omega)

/-- `Tendsto` form of `recon_climit`. -/
theorem recon_tendsto (n : ℤ) (Hn : 0 < n) :
    Tendsto (fun B => (recon n B : ℝ)) atTop (𝓝 (n : ℝ)) := by
  simpa using (cvQ_iff_tendsto _ _).1 (recon_climit n Hn)

/-- For `0 < n ≤ B`, `recon n B` is the reciprocal of the product of the `p`-adic absolute
values of `n` over the primes `≤ B`. -/
theorem recon_eq_prod_padicNorm (n B : ℕ) (hn : 0 < n) (hB : n ≤ B) :
    recon n B = (∏ p ∈ primesLE B, padicNorm p (n : ℚ))⁻¹ := by
  rw [recon_eq n B (by exact_mod_cast hn) (by exact_mod_cast hB)]
  exact_mod_cast archimedean_padicNorm n B hn hB

end TDLean.Spectral.ArchimedeanConcrete
