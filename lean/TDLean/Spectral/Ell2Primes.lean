/-
  TDLean.Spectral.Ell2Primes

  ORACLE: spectral-theory/Ell2Primes.v

  WHAT THE ROCQ FILE PROVES. For the von Mangoldt diagonal operator `D_Λ = Dmul Lam` on the
  standard basis `e n` of ℓ² (`Ell2VonMangoldt`): `Λ(p) = log p` for a prime `p`
  (`Lam_prime`), so `D_Λ (e p) = (log p) e p` (`vm_prime_eigenvalue`) and
  `⟨D_Λ e p, e p⟩ = log p` (`vm_diag_prime`), with `log p > 0` (`vm_eigenvalue_pos`);
  `Λ(p^k) = log p > 0` for `k ≥ 1` (`vm_prime_pow_eigenvalue`); and `Λ(n) ≠ 0` forces
  `n = p^k` with `p` prime, `k ≥ 1` (`vm_spectrum_prime_power`). All 6 results are ported.

  TRANSCRIPTION. `nprime`, `Lam`, `spf`, `is_pow` are `VonMangoldtGlobal`'s; `ip` is the total
  `Ell2.ip` (membership proofs dropped); Rocq's `ln (INR p)` is `Real.log p` (they agree for
  `p > 0`, `CoqReals.ln_of_pos`, and `nprime p` gives `p ≥ 2`).

  MATHLIB IDENTIFICATIONS. `nprime ↔ Nat.Prime` (`VonMangoldtGlobal.nprime_iff_prime`),
  `Lam = ArithmeticFunction.vonMangoldt`; `vm_spectrum_prime_power` together with its converse
  is mathlib's `ArithmeticFunction.vonMangoldt_ne_zero_iff` (`Λ n ≠ 0 ↔ IsPrimePow n`):
  `Lam_ne_zero_iff_isPrimePow`.

  WHAT "SPECTRUM" MEANS HERE (beyond Rocq, exact). `D_Λ` is unbounded on ℓ²
  (`Ell2VonMangoldt.not_Ell2_Dmul_Lam`), so mathlib's `spectrum` of a bounded operator does
  not apply. With `D_Λ` on its maximal domain `{f ∈ ℓ² | Λ f ∈ ℓ²}`, its eigenvalues
  (`vmPointSpectrum`) are exactly the values `Λ(n)` (`vmPointSpectrum_eq_range`), and the
  nonzero ones are exactly `{log p : p prime}` (`vmPointSpectrum_nonzero`) — the Rocq
  header's sentence "the nonzero point spectrum of D_Λ is precisely {log p : p prime}",
  now proved (Rocq proves only the two pointwise directions). Each `log p` has infinite
  multiplicity (`e (p^k)` for every `k ≥ 1`); `0` is an eigenvalue too (`e 1`).

  FINDINGS. All true as stated. "Spectrum" is the set of diagonal entries of a diagonal
  operator; no statement here concerns ζ or its zeros. Rocq: classical reals + functional
  extensionality + `classic`; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2VonMangoldt

namespace TDLean.Spectral.Ell2Primes

open TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator TDLean.Spectral.Ell2Basis
open TDLean.Spectral.Ell2Parseval TDLean.Spectral.VonMangoldtGlobal
open TDLean.Spectral.Ell2VonMangoldt

/-- ORACLE: spectral-theory/Ell2Primes.v : Lam_prime. `Λ(p) = log p`. -/
theorem Lam_prime (p : ℕ) (hp : nprime p) : Lam p = Real.log p := by
  simpa using Lam_prime_pow p 1 hp le_rfl

/-- ORACLE: spectral-theory/Ell2Primes.v : vm_prime_eigenvalue. `D_Λ (e p) = (log p) e p`. -/
theorem vm_prime_eigenvalue (p : ℕ) (hp : nprime p) (n : ℕ) :
    Dmul Lam (e p) n = Real.log p * e p n := by
  rw [vm_eigen, Lam_prime p hp]

/-- ORACLE: spectral-theory/Ell2Primes.v : vm_diag_prime. `⟨D_Λ e p, e p⟩ = log p`. -/
theorem vm_diag_prime (p : ℕ) (hp : nprime p) : ip (Dmul Lam (e p)) (e p) = Real.log p := by
  rw [vm_diag, Lam_prime p hp]

/-- ORACLE: spectral-theory/Ell2Primes.v : vm_eigenvalue_pos. `log p > 0`. -/
theorem vm_eigenvalue_pos (p : ℕ) (hp : nprime p) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.1)

/-- ORACLE: spectral-theory/Ell2Primes.v : vm_prime_pow_eigenvalue. -/
theorem vm_prime_pow_eigenvalue (p k : ℕ) (hp : nprime p) (hk : 1 ≤ k) :
    Lam (p ^ k) = Real.log p ∧ 0 < Lam (p ^ k) := by
  rw [Lam_prime_pow p k hp hk]; exact ⟨rfl, vm_eigenvalue_pos p hp⟩

/-- ORACLE: spectral-theory/Ell2Primes.v : vm_spectrum_prime_power.
`Λ(n) ≠ 0 → n = p^k`, `p` prime, `k ≥ 1`. -/
theorem vm_spectrum_prime_power (n : ℕ) (hn : Lam n ≠ 0) :
    ∃ p k, nprime p ∧ 1 ≤ k ∧ n = p ^ k := by
  rw [Lam_eq_vonMangoldt, ArithmeticFunction.vonMangoldt_ne_zero_iff,
    isPrimePow_nat_iff] at hn
  obtain ⟨p, k, hp, hk, rfl⟩ := hn
  exact ⟨p, k, (nprime_iff_prime p).2 hp, hk, rfl⟩

/-- `vm_spectrum_prime_power` and its converse: mathlib's `vonMangoldt_ne_zero_iff`. -/
theorem Lam_ne_zero_iff_isPrimePow (n : ℕ) : Lam n ≠ 0 ↔ IsPrimePow n := by
  rw [Lam_eq_vonMangoldt]; exact ArithmeticFunction.vonMangoldt_ne_zero_iff

/-! ## The point spectrum of `D_Λ` on its maximal domain -/

/-- Eigenvalues of `D_Λ` on its maximal domain `{f ∈ ℓ² | Λ f ∈ ℓ²}`. -/
def vmPointSpectrum : Set ℝ :=
  {μ | ∃ f : ℕ → ℝ, Ell2 f ∧ f ≠ 0 ∧ Ell2 (Dmul Lam f) ∧ Dmul Lam f = fun n => μ * f n}

/-- The eigenvalues of `D_Λ` are exactly the von Mangoldt values. -/
theorem vmPointSpectrum_eq_range : vmPointSpectrum = Set.range Lam := by
  ext μ
  constructor
  · rintro ⟨f, -, hf0, -, hfe⟩
    obtain ⟨n, hn⟩ : ∃ n, f n ≠ 0 := by
      by_contra h; push_neg at h; exact hf0 (funext h)
    have := congrFun hfe n
    simp only [Dmul] at this
    exact ⟨n, mul_right_cancel₀ hn this⟩
  · rintro ⟨n, rfl⟩
    refine ⟨e n, Ell2_e n, fun h => ?_, Ell2_vm_e n, funext (vm_eigen n)⟩
    have := congrFun h n
    rw [e_diag] at this
    exact one_ne_zero this

/-- The nonzero eigenvalues of `D_Λ` are exactly `{log p : p prime}` (the Rocq header's
claim). -/
theorem vmPointSpectrum_nonzero :
    {μ ∈ vmPointSpectrum | μ ≠ 0} = {μ | ∃ p, Nat.Prime p ∧ μ = Real.log p} := by
  rw [vmPointSpectrum_eq_range]
  ext μ
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := vm_spectrum_prime_power n hn
    exact ⟨p, (nprime_iff_prime p).1 hp, (vm_prime_pow_eigenvalue p k hp hk).1⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' := (nprime_iff_prime p).2 hp
    exact ⟨⟨p, Lam_prime p hp'⟩, (vm_eigenvalue_pos p hp').ne'⟩

/-- Every `log p` has infinite multiplicity: `e (p^k)`, `k ≥ 1`, are eigenvectors for it. -/
theorem vm_prime_pow_eigenvector (p k : ℕ) (hp : nprime p) (hk : 1 ≤ k) (n : ℕ) :
    Dmul Lam (e (p ^ k)) n = Real.log p * e (p ^ k) n := by
  rw [vm_eigen, (vm_prime_pow_eigenvalue p k hp hk).1]

end TDLean.Spectral.Ell2Primes
