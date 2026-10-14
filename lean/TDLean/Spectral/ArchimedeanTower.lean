/-
  TDLean.Spectral.ArchimedeanTower

  ORACLE: spectral-theory/ArchimedeanTower.v

  What the Rocq file proves. Over `ℚ`, with `fabs ps ks = ∏ᵢ psᵢ^(−ksᵢ)`
  (`ProductFormulaQ.fabs`) and `primes_upto B` the primes `≤ B`:
  * `recip_of_pf`: `a · b = 1 → a = b⁻¹`;
  * `fabs_recip`: `code ps ks = (fabs ps ks)⁻¹` for primes `ps`;
  * `archimedean_reconstruct`: for `0 < n ≤ B` there are exponents `ks` with
    `code (primes_upto B) ks = n`, `n · fabs (primes_upto B) ks = 1` and
    `n = (fabs (primes_upto B) ks)⁻¹`;
  * `archimedean_stationary`, `archimedean_value`: the reconstructed value is `n` at every
    cutoff `B ≥ n`.
  The "archimedean place as the stationary limit of the primorial lattice" of the header is
  this: a positive integer is the reciprocal of the product of its `p`-adic absolute values
  over the primes up to any bound `B ≥ n`.

  mathlib identifications. `fabs (primes_upto B) ks` is `∏_{p ≤ B prime} padicNorm p n`
  (`ProductFormulaQ.fabs_eq_prod_padicNorm`), so the honest statement is the product formula
  for `n` over the finite set of primes `≤ B`, from the repository's
  `ArakelovDegree.product_formula`:
  `(n : ℚ) = (∏_{p ∈ primesLE B} padicNorm p n)⁻¹` for `0 < n ≤ B`
  (`archimedean_padicNorm`), with `primesLE B = (range (B+1)).filter Nat.Prime`; the product
  does not depend on `B ≥ n` (`archimedean_padicNorm_stationary`), and the Rocq exponents
  `ks` give exactly this product (`archimedean_reconstruct_padicNorm`).

  Findings. All true as stated. `recip_of_pf` is mathlib's `eq_inv_of_mul_eq_one_left`;
  `fabs_recip` needs neither primality nor the length hypothesis (only nonzero bases,
  `ProductFormulaQ.fabs_eq_inv_code`). Stationarity is immediate: both sides equal `n`; no
  limit is involved. Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ProductFormulaQ

namespace TDLean.Spectral.ArchimedeanTower

open Finset TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.PrimeFactorizationExists
  TDLean.Spectral.ProductFormulaQ

/-- ORACLE: spectral-theory/ArchimedeanTower.v : recip_of_pf. `a · b = 1 → a = b⁻¹`. -/
theorem recip_of_pf (a b : ℚ) (H : a * b = 1) : a = b⁻¹ := eq_inv_of_mul_eq_one_left H

/-- ORACLE: spectral-theory/ArchimedeanTower.v : fabs_recip.
`code ps ks = (fabs ps ks)⁻¹` (the hypotheses are not needed beyond `psᵢ ≠ 0`). -/
theorem fabs_recip (ps : List ℤ) (ks : List ℕ) (Hpr : ∀ p ∈ ps, ZPrime p)
    (Hlen : ps.length = ks.length) : (code ps ks : ℚ) = (fabs ps ks)⁻¹ :=
  recip_of_pf _ _ (pf_int ps ks Hpr Hlen)

/-- ORACLE: spectral-theory/ArchimedeanTower.v : archimedean_reconstruct.
For `0 < n ≤ B`, `n` factors over the primes `≤ B` and is the reciprocal of `fabs`. -/
theorem archimedean_reconstruct (n : ℤ) (B : ℕ) (Hn : 0 < n) (HB : n ≤ (B : ℤ)) :
    ∃ ks : List ℕ, (primes_upto B).length = ks.length ∧ code (primes_upto B) ks = n ∧
      (n : ℚ) * fabs (primes_upto B) ks = 1 ∧ (n : ℚ) = (fabs (primes_upto B) ks)⁻¹ := by
  have Hsm : ∀ q, ZPrime q → q ∣ n → q ∈ primes_upto B := fun q Hq Hqn =>
    primes_upto_complete B q Hq (le_trans (Int.le_of_dvd Hn Hqn) HB)
  obtain ⟨ks, Hlen, Hcode⟩ :=
    code_surj _ (primes_upto_Forall B) (primes_upto_nodup B) n Hn Hsm
  refine ⟨ks, Hlen, Hcode, ?_, ?_⟩
  · rw [← Hcode]; exact pf_int _ _ (primes_upto_Forall B) Hlen
  · rw [← Hcode]; exact fabs_recip _ _ (primes_upto_Forall B) Hlen

/-- ORACLE: spectral-theory/ArchimedeanTower.v : archimedean_stationary.
The reconstructions at two cutoffs `B₁, B₂ ≥ n` agree. -/
theorem archimedean_stationary (n : ℤ) (B1 B2 : ℕ) (Hn : 0 < n) (H1 : n ≤ (B1 : ℤ))
    (H2 : n ≤ (B2 : ℤ)) :
    ∃ ks1 ks2 : List ℕ, code (primes_upto B1) ks1 = n ∧ code (primes_upto B2) ks2 = n ∧
      (fabs (primes_upto B1) ks1)⁻¹ = (fabs (primes_upto B2) ks2)⁻¹ := by
  obtain ⟨ks1, -, Hc1, -, He1⟩ := archimedean_reconstruct n B1 Hn H1
  obtain ⟨ks2, -, Hc2, -, He2⟩ := archimedean_reconstruct n B2 Hn H2
  exact ⟨ks1, ks2, Hc1, Hc2, by rw [← He1, ← He2]⟩

/-- ORACLE: spectral-theory/ArchimedeanTower.v : archimedean_value. -/
theorem archimedean_value (n : ℤ) (B : ℕ) (Hn : 0 < n) (HB : n ≤ (B : ℤ)) :
    ∃ ks : List ℕ, code (primes_upto B) ks = n ∧ (fabs (primes_upto B) ks)⁻¹ = (n : ℚ) := by
  obtain ⟨ks, -, Hc, -, He⟩ := archimedean_reconstruct n B Hn HB
  exact ⟨ks, Hc, He.symm⟩

/-! ## The product formula over the primes `≤ B` (mathlib's `padicNorm`) -/

/-- The finite set of primes `≤ B`. -/
def primesLE (B : ℕ) : Finset ℕ := (range (B + 1)).filter Nat.Prime

theorem primes_upto_eq (B : ℕ) :
    primes_upto B = ((List.range (B + 1)).filter Nat.Prime).map (↑) := rfl

theorem toFinset_filter_range (B : ℕ) :
    ((List.range (B + 1)).filter Nat.Prime).toFinset = primesLE B := by
  ext p; simp [primesLE]

/-- `|n| · ∏_{p ≤ B} |n|_p = 1` for `0 < n ≤ B`, i.e. `n = (∏_{p ≤ B} |n|_p)⁻¹`. -/
theorem archimedean_padicNorm (n B : ℕ) (hn : 0 < n) (hB : n ≤ B) :
    (n : ℚ) = (∏ p ∈ primesLE B, padicNorm p (n : ℚ))⁻¹ := by
  have hT : ∀ p ∈ primesLE B, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hsub : n.primeFactors ⊆ primesLE B := fun p hp => by
    have hp' := Nat.mem_primeFactors.1 hp
    exact mem_filter.2 ⟨mem_range.2 (by have := Nat.le_of_dvd hn hp'.2.1; omega), hp'.1⟩
  have h := ArakelovDegree.product_formula (n : ℚ) (by exact_mod_cast hn.ne') (primesLE B) hT
    (by simpa using hsub) (by simp)
  rw [abs_of_nonneg (by positivity)] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Stationarity, honestly: `∏_{p ≤ B} |n|_p` is the same for every `B ≥ n`. -/
theorem archimedean_padicNorm_stationary (n B1 B2 : ℕ) (hn : 0 < n) (h1 : n ≤ B1)
    (h2 : n ≤ B2) :
    ∏ p ∈ primesLE B1, padicNorm p (n : ℚ) = ∏ p ∈ primesLE B2, padicNorm p (n : ℚ) := by
  have e1 := archimedean_padicNorm n B1 hn h1
  have e2 := archimedean_padicNorm n B2 hn h2
  exact inv_injective (e1.symm.trans e2)

/-- The Rocq exponents `ks` of `archimedean_reconstruct` compute exactly the `p`-adic
product: `fabs (primes_upto B) ks = ∏_{p ≤ B} padicNorm p n`. -/
theorem archimedean_reconstruct_padicNorm (n B : ℕ) (hn : 0 < n) (hB : n ≤ B) :
    ∃ ks : List ℕ, code (primes_upto B) ks = n ∧
      fabs (primes_upto B) ks = ∏ p ∈ primesLE B, padicNorm p (n : ℚ) := by
  obtain ⟨ks, -, Hc, -, -⟩ :=
    archimedean_reconstruct (n : ℤ) B (by exact_mod_cast hn) (by exact_mod_cast hB)
  refine ⟨ks, Hc, ?_⟩
  have hqs : ∀ q ∈ (List.range (B + 1)).filter Nat.Prime, q.Prime := fun q hq => by
    simpa using (List.mem_filter.1 hq).2
  have hc : codeN ((List.range (B + 1)).filter Nat.Prime) ks = n := by
    have := Hc; rw [primes_upto_eq, code_natCast] at this; exact_mod_cast this
  rw [primes_upto_eq, fabs_eq_prod_padicNorm _ ks hqs, hc, toFinset_filter_range]

end TDLean.Spectral.ArchimedeanTower
