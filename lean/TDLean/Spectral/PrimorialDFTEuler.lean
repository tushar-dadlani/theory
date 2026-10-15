/-
  TDLean.Spectral.PrimorialDFTEuler

  ORACLE: spectral-theory/PrimorialDFTEuler.v

  WHAT IS PROVED. For `w N = e^{2πi/N}` (`RootsOfUnity.w`): `(w N)^n = 1 ↔ N ∣ n` for
  `N > 0` (`w_pow_div`, `w_pow_eq1_div`, with `mod0_iff_div`), hence the DFT indicator
  `Σ_{k<N} (w N)^{kn} = N·[N ∣ n]` (`dft_indicator`); the indicator of `N ∣ n` summed over
  `n ∈ [0, p)` is `1` (`period_divisible_sum`, `delta_period_sum`); `keep p = 1 − 1/p` times
  `p/(p − 1)` is `1` (`keep_euler_inv`), and `keep` is the recursion factor of
  `SieveDensity.sieve_density` (`keep_is_sieve_factor`, definitional). The section `Bridge`
  (variables `Q : ℕ → ℕ`, `HQ : ∀ i, 2 ≤ Q i`; `P i = Q i` as a real) bundles these with
  `PrimeInfinities.prime_euler_factor`, `SieveDensity.sieve_counting_inverse`,
  `sieve_density_eq` and `EulerProductZetaS.euler_factor_s` in `primorial_dft_euler`.
  All 10 Rocq results and the definitions `keep`, `P` are ported with their names.

  TRANSCRIPTION. `Cpow a n`, `Csum f n` are `a ^ n`, `Σ_{k ∈ range n} f k`
  (`RootsOfUnity.Cpow_eq`, `Csum_eq`); `Nat.eqb (n mod N) 0` is `n % N = 0`; `sum_f_R0 f m` is
  `Σ_{i ∈ range (m+1)} f i`; `Un_cv` is `Tendsto`; `Rpower (P k) (−s)` is rpow (`P k > 0`).
  The section variables become explicit arguments `Q`, `HQ`.

  IDENTIFICATIONS (beyond Rocq).
  * `isPrimitiveRoot_w : IsPrimitiveRoot (w N) N` (`N > 0`), via `Complex.isPrimitiveRoot_exp`;
    `w_pow_eq_one_iff` is mathlib's `IsPrimitiveRoot.pow_eq_one_iff_dvd`.
  * `primorial_dft_euler_primes`: the bundle for the actual primes `Q = Nat.nth Nat.Prime`,
    plus the identification `sieve_density k = φ(p₁⋯p_k)/(p₁⋯p_k)` (`Nat.totient`), from
    `SieveDensity.sieve_density_eq_totient`.

  FINDINGS. All true as stated, none vacuous; the content is finite algebra plus geometric
  series. The hypothesis `0 < N` is unnecessary in `mod0_iff_div`, `w_pow_div` and
  `dft_indicator` (at `N = 0` both sides are `0`; `mod0_iff_div_all`, `dft_indicator_all`);
  it is needed in `w_pow_eq1_div` (`w 0 = 1`). In `primorial_dft_euler` nothing requires the
  `Q i` to be primes (any `Q i ≥ 2`), the "DFT" is mod each single `Q k` (not mod the
  primorial), and `Hs : 0 < s` is used only in part 6. No statement links to ζ itself: the
  "Euler product" parts are a finite product at `s = 1` and one geometric factor at `s > 0`.
  Axioms: Rocq classical `Reals`; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RootsOfUnity
import TDLean.Spectral.PrimeInfinities
import TDLean.Spectral.SieveDensity
import TDLean.Spectral.EulerProductZetaS
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

namespace TDLean.Spectral.PrimorialDFTEuler

open Complex Finset Filter Topology TDLean.Spectral.RootsOfUnity

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : mod0_iff_div. -/
theorem mod0_iff_div (N n : ℕ) (_hN : 0 < N) : n % N = 0 ↔ N ∣ n :=
  Nat.dvd_iff_mod_eq_zero.symm

/-- `mod0_iff_div` without `0 < N`. -/
theorem mod0_iff_div_all (N n : ℕ) : n % N = 0 ↔ N ∣ n := Nat.dvd_iff_mod_eq_zero.symm

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : w_pow_div. -/
theorem w_pow_div (N n : ℕ) (hN : 0 < N) (hd : N ∣ n) : w N ^ n = 1 := by
  obtain ⟨z, rfl⟩ := hd
  rw [pow_mul, w_pow_N N hN, one_pow]

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : w_pow_eq1_div. -/
theorem w_pow_eq1_div (N n : ℕ) (hN : 0 < N) (h : w N ^ n = 1) : N ∣ n := by
  have hcut : w N ^ n = w N ^ (n % N) := by
    conv_lhs => rw [← Nat.div_add_mod n N]
    rw [pow_add, pow_mul, w_pow_N N hN, one_pow, one_mul]
  rw [hcut] at h
  rcases Nat.eq_zero_or_pos (n % N) with h0 | hpos
  · exact (mod0_iff_div N n hN).1 h0
  · exact absurd h (w_primitive N _ ⟨hpos, Nat.mod_lt n hN⟩)

/-- `w N` is a primitive `N`-th root of unity (mathlib). -/
theorem isPrimitiveRoot_w (N : ℕ) (hN : 0 < N) : IsPrimitiveRoot (w N) N := by
  rw [w_eq_exp]; exact Complex.isPrimitiveRoot_exp N hN.ne'

/-- `(w N)^n = 1 ↔ N ∣ n`, as mathlib's `IsPrimitiveRoot.pow_eq_one_iff_dvd`. -/
theorem w_pow_eq_one_iff (N n : ℕ) (hN : 0 < N) : w N ^ n = 1 ↔ N ∣ n :=
  (isPrimitiveRoot_w N hN).pow_eq_one_iff_dvd n

open Classical in
/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : dft_indicator.
`Σ_{k<N} (w N)^{kn} = N` if `N ∣ n`, else `0`. -/
theorem dft_indicator (N n : ℕ) (hN : 0 < N) :
    ∑ k ∈ range N, w N ^ (k * n) = if n % N = 0 then (N : ℂ) else 0 := by
  have h : ∀ k, w N ^ (k * n) = (w N ^ n) ^ k := fun k => by rw [mul_comm, pow_mul]
  simp_rw [h]
  rw [dft_orthogonality N n hN]
  by_cases hn : n % N = 0
  · rw [if_pos hn, if_pos (w_pow_div N n hN ((mod0_iff_div N n hN).1 hn))]
  · rw [if_neg hn, if_neg fun h1 => hn ((mod0_iff_div N n hN).2 (w_pow_eq1_div N n hN h1))]

open Classical in
/-- `dft_indicator` without `0 < N` (both sides vanish at `N = 0`). -/
theorem dft_indicator_all (N n : ℕ) :
    ∑ k ∈ range N, w N ^ (k * n) = if n % N = 0 then (N : ℂ) else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact dft_indicator N n hN

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : delta_period_sum. -/
theorem delta_period_sum (m : ℕ) :
    ∑ n ∈ range (m + 1), (if n = 0 then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite_eq' (range (m + 1)) 0 (fun _ => (1 : ℝ))]
  simp

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : period_divisible_sum.
Exactly one residue in `[0, p)` is divisible by `p`. -/
theorem period_divisible_sum (p : ℕ) (hp : 0 < p) :
    ∑ n ∈ range (p - 1 + 1), (if n % p = 0 then (1 : ℝ) else 0) = 1 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (delta_period_sum (p - 1))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.mod_eq_of_lt (by omega)]

/-- ORACLE (definition): spectral-theory/PrimorialDFTEuler.v : keep. `1 − 1/p`. -/
noncomputable def keep (p : ℝ) : ℝ := 1 - p⁻¹

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : keep_euler_inv. -/
theorem keep_euler_inv (p : ℝ) (hp : 2 ≤ p) : keep p * (p / (p - 1)) = 1 := by
  have h0 : p ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  unfold keep; field_simp

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : keep_is_sieve_factor. -/
theorem keep_is_sieve_factor (P : ℕ → ℝ) (k : ℕ) :
    SieveDensity.sieve_density P (k + 1) = SieveDensity.sieve_density P k * keep (P k) := rfl

/-! ## Section `Bridge` -/

/-- ORACLE (definition): spectral-theory/PrimorialDFTEuler.v : P. `Q i` as a real. -/
noncomputable def P (Q : ℕ → ℕ) (i : ℕ) : ℝ := (Q i : ℝ)

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : HP. -/
theorem HP (Q : ℕ → ℕ) (HQ : ∀ i, 2 ≤ Q i) (i : ℕ) : 2 ≤ P Q i := by
  unfold P; exact_mod_cast HQ i

/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : Qpos. -/
theorem Qpos (Q : ℕ → ℕ) (HQ : ∀ i, 2 ≤ Q i) (k : ℕ) : 0 < Q k := by
  have := HQ k; omega

open Classical in
/-- ORACLE: spectral-theory/PrimorialDFTEuler.v : primorial_dft_euler. -/
theorem primorial_dft_euler (Q : ℕ → ℕ) (HQ : ∀ i, 2 ≤ Q i) (s : ℝ) (Hs : 0 < s) :
    (∀ k n, ∑ j ∈ range (Q k), w (Q k) ^ (j * n)
        = if n % Q k = 0 then ((Q k : ℝ) : ℂ) else 0) ∧
    (∀ k, ∑ n ∈ range (Q k - 1 + 1), (if n % Q k = 0 then (1 : ℝ) else 0) = 1) ∧
    (∀ k, keep (P Q k) * (P Q k / (P Q k - 1)) = 1) ∧
    (∀ k, Tendsto (fun K : ℕ => ∑ j ∈ range (K + 1), (P Q k)⁻¹ ^ j) atTop
      (𝓝 (P Q k / (P Q k - 1)))) ∧
    (∀ k, SieveDensity.sieve_density (P Q) k * SieveDensity.euler_prod (P Q) k = 1) ∧
    (∀ k, SieveDensity.sieve_density (P Q) k
      = SieveDensity.denom (P Q) k / SieveDensity.primorial (P Q) k) ∧
    (∀ k, Tendsto (fun K : ℕ => ∑ j ∈ range (K + 1), (P Q k ^ (-s)) ^ j) atTop
      (𝓝 (1 - P Q k ^ (-s))⁻¹)) := by
  refine ⟨fun k n => ?_, fun k => period_divisible_sum _ (Qpos Q HQ k),
    fun k => keep_euler_inv _ (HP Q HQ k),
    fun k => PrimeInfinities.prime_euler_factor _ (HP Q HQ k),
    SieveDensity.sieve_counting_inverse (HP Q HQ),
    SieveDensity.sieve_density_eq (HP Q HQ),
    fun k => EulerProductZetaS.euler_factor_s s _ Hs (HP Q HQ k)⟩
  rw [dft_indicator _ n (Qpos Q HQ k), Complex.ofReal_natCast]

/-! ## Beyond Rocq: the actual primes -/

/-- The bundle for `Q = Nat.nth Nat.Prime` (the primes `2, 3, 5, …`), with the sieve density
identified as `φ(N)/N` for `N = p₁⋯p_k`. -/
theorem primorial_dft_euler_primes (s : ℝ) (Hs : 0 < s) :
    let Q := Nat.nth Nat.Prime
    (∀ k n, ∑ j ∈ range (Q k), w (Q k) ^ (j * n)
        = if n % Q k = 0 then ((Q k : ℝ) : ℂ) else 0) ∧
    (∀ k, SieveDensity.sieve_density (P Q) k * SieveDensity.euler_prod (P Q) k = 1) ∧
    (∀ k, SieveDensity.sieve_density (P Q) k
      = ((∏ i ∈ range k, Q i).totient : ℝ) / ((∏ i ∈ range k, Q i : ℕ) : ℝ)) := by
  intro Q
  have hp : ∀ i, (Q i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime
  have HQ : ∀ i, 2 ≤ Q i := fun i => (hp i).two_le
  obtain ⟨h1, -, -, -, h5, -, -⟩ := primorial_dft_euler Q HQ s Hs
  exact ⟨h1, h5,
    SieveDensity.sieve_density_eq_totient hp (Nat.nth_injective Nat.infinite_setOf_prime)⟩

end TDLean.Spectral.PrimorialDFTEuler
