/-
  TDLean.Spectral.WaveSieveSpectral

  ORACLE: spectral-theory/WaveSieveSpectral.v

  WHAT IS PROVED. Two elementary facts, packaged; nothing about ζ, its zeros, or a spectrum.
  * Roots of unity. With `w p = exp(2πi/p)`: `wpow_eq_one_iff` (`w_p^j = 1 ↔ p ∣ j`,
    `p ≥ 2`),
    the character sum `roots_wave p j = Σ_{k<p} (w_p^j)^k` equals `p` if `p ∣ j` and `0`
    otherwise (`roots_wave_div`), and `sin_roots_dual`: `sin(πn/p) = 0 ↔ roots_wave p n ≠ 0`
    (both sides mean `p ∣ n`; wave 6's `PrimorialWaveSieve.pw_zero_iff` uses only the zero set
    `πℤ` of `sin`).
  * `zero_wave c t = c^{it}` (Rocq's `Cpw c (0 + it)`): unit modulus (`zero_wave_mod`) and
    `c^{−1/2+it} = c^{−1/2} · c^{it}` (`zero_wave_factor`, the law `c^{a+b} = c^a c^b`).
  * master `wave_duality`; the two `Example`s `roots_peak_6`, `roots_zero_4`; helpers
    `Cpow_C1`, `RtoC_INR_ne0`, `Cpw_add`. All 11 Rocq results ported.

  MATHLIB IDENTIFICATIONS. Rocq `Cpow`, `Csum`, `w` are `^`, `∑ k ∈ range`, and
  `exp(2πi/p)` (`RootsOfUnity.Cpow_eq`, `Csum_eq`, `w_eq_exp`). `wpow_eq_one_iff` is
  `IsPrimitiveRoot.pow_eq_one_iff_dvd` for `Complex.isPrimitiveRoot_exp`
  (`w_isPrimitiveRoot`); `roots_wave_div` is the orthogonality of the characters of
  `ZMod p` (`roots_wave_eq_sum_zmod`: the sum over `k : ZMod p` of `ζ^{jk}`). For `c > 0`,
  `zero_wave c t = (c : ℂ) ^ (t * I)` (mathlib `cpow`, `zero_wave_eq_cpow`).

  FINDINGS. All true as stated; none vacuous. Precisely what "spectral" means here: nothing.
  No operator, eigenvalue, or spectrum appears; "Berry–Keating eigenfunction" names the
  function `c ↦ c^{−1/2+it}` and no operator is defined. The header's "chain sieve-primes →
  Euler product → ζ → −ζ'/ζ → XiC → spec Bxi" is not in the file, and the
  `wave_sieve_zeros_gap` it refers to is not defined in it (the two "missing links" appear
  only in a comment). `zero_wave_mod`'s hypothesis `0 < c` is unnecessary for the Rocq
  objects (Rocq `Cpw c w = 1` for `c ≤ 0`, `CexpFull.Cpw_of_nonpos`): `zero_wave_mod'`.
  `wpow_eq_one_iff` and `roots_wave_div` hold for `p = 1` too (`p ≥ 1` suffices, but fails
  at `p = 0`, where `w 0 = 1`). Rocq: classical-Reals axioms; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RootsOfUnity
import TDLean.Spectral.CexpFull
import TDLean.Spectral.PrimorialWaveSieve
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace TDLean.Spectral.WaveSieveSpectral

open Complex Finset
open TDLean.Spectral.RootsOfUnity (w w_eq_exp dft_orthogonality w_pow_N)
open TDLean.Spectral.CexpFull (Cpw Cpw_split Cpw_mod Cpw_eq_cpow Cpw_of_nonpos)
open TDLean.Spectral.CoqReals (Rpower)
open TDLean.Spectral.PrimorialWaveSieve (pw pw_zero_iff)

/-! ## 1. The roots-of-unity sum -/

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : Cpow_C1. -/
theorem Cpow_C1 (q : ℕ) : (1 : ℂ) ^ q = 1 := one_pow q

/-- `w p` is a primitive `p`-th root of unity (`p ≥ 1`). -/
theorem w_isPrimitiveRoot (p : ℕ) (hp : 1 ≤ p) : IsPrimitiveRoot (w p) p := by
  rw [w_eq_exp]; exact Complex.isPrimitiveRoot_exp p (by omega)

/-- `wpow_eq_one_iff` for `p ≥ 1`. -/
theorem wpow_eq_one_iff' (p j : ℕ) (hp : 1 ≤ p) : w p ^ j = 1 ↔ j % p = 0 := by
  rw [(w_isPrimitiveRoot p hp).pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero]

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : wpow_eq_one_iff.
    `w_p^j = 1 ↔ p ∣ j`. -/
theorem wpow_eq_one_iff (p j : ℕ) (hp : 2 ≤ p) : w p ^ j = 1 ↔ j % p = 0 :=
  wpow_eq_one_iff' p j (by omega)

/-- At `p = 0` the equivalence fails: `w 0 = 1`, but `1 % 0 ≠ 0`. -/
theorem wpow_eq_one_iff_zero_fails : w 0 ^ 1 = 1 ∧ 1 % 0 ≠ 0 := by
  refine ⟨?_, by decide⟩
  rw [w_eq_exp]; simp

/-- Rocq `roots_wave p j = Σ_{k<p} (w_p^j)^k`. -/
noncomputable def roots_wave (p j : ℕ) : ℂ := ∑ k ∈ range p, (w p ^ j) ^ k

/-- `roots_wave_div` for `p ≥ 1`. -/
theorem roots_wave_div' (p j : ℕ) (hp : 1 ≤ p) :
    roots_wave p j = if j % p = 0 then (p : ℂ) else 0 := by
  classical
  rw [roots_wave, dft_orthogonality p j (by omega)]
  simp only [wpow_eq_one_iff' p j hp]

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : roots_wave_div.
    `Σ_{k<p} (w_p^j)^k = p` if `p ∣ j`, `0` otherwise. -/
theorem roots_wave_div (p j : ℕ) (hp : 2 ≤ p) :
    roots_wave p j = if j % p = 0 then ((p : ℝ) : ℂ) else 0 := by
  rw [roots_wave_div' p j (by omega)]; push_cast; rfl

/-- The same sum as a character sum over `ZMod p`: `Σ_{k : ZMod p} ζ^{j k}`. -/
theorem roots_wave_eq_sum_zmod (p j : ℕ) [NeZero p] :
    roots_wave p j = ∑ k : ZMod p, (w p ^ j) ^ k.val := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := NeZero.ne p; omega⟩
  rw [roots_wave, Finset.sum_range]
  rfl

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : RtoC_INR_ne0. -/
theorem RtoC_INR_ne0 (p : ℕ) (hp : 1 ≤ p) : (((p : ℝ)) : ℂ) ≠ 0 := by
  exact_mod_cast (show p ≠ 0 by omega)

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : sin_roots_dual.
    `sin(πn/p) = 0 ↔ Σ_{k<p} (w_p^n)^k ≠ 0` (both mean `p ∣ n`). -/
theorem sin_roots_dual (p n : ℕ) (hp : 2 ≤ p) : pw p n = 0 ↔ roots_wave p n ≠ 0 := by
  rw [pw_zero_iff p n (by omega), roots_wave_div p n hp, Nat.dvd_iff_mod_eq_zero]
  split_ifs with h
  · simp only [h, true_iff]; exact RtoC_INR_ne0 p (by omega)
  · simp [h]

/-! ## 2. The "zero wave" `c^{it}` -/

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : Cpw_add. -/
theorem Cpw_add (c : ℝ) (a b : ℂ) : Cpw c (a + b) = Cpw c a * Cpw c b := Cpw_split c a b

/-- Rocq `zero_wave c t = Cpw c (0 + i t)`. -/
noncomputable def zero_wave (c t : ℝ) : ℂ := Cpw c ⟨0, t⟩

/-- For `c > 0` it is mathlib's `c^{it}`. -/
theorem zero_wave_eq_cpow (c t : ℝ) (hc : 0 < c) :
    zero_wave c t = (c : ℂ) ^ ((t : ℂ) * I) := by
  rw [zero_wave, Cpw_eq_cpow hc]; congr 1; apply Complex.ext <;> simp

/-- `zero_wave_mod` with no hypothesis on `c` (Rocq `Cpw c w = 1` for `c ≤ 0`). -/
theorem zero_wave_mod' (c t : ℝ) : ‖zero_wave c t‖ = 1 := by
  rw [zero_wave, Cpw_mod, Rpower]; simp

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : zero_wave_mod. `|c^{it}| = 1`. -/
theorem zero_wave_mod (c t : ℝ) (_hc : 0 < c) : ‖zero_wave c t‖ = 1 := zero_wave_mod' c t

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : zero_wave_factor.
    `c^{−1/2+it} = c^{−1/2} · c^{it}`. -/
theorem zero_wave_factor (c t : ℝ) :
    Cpw c ⟨-(2⁻¹), t⟩ = Cpw c ⟨-(2⁻¹), 0⟩ * zero_wave c t := by
  rw [zero_wave, ← Cpw_add]; congr 1; apply Complex.ext <;> simp

/-! ## 3. Master and examples -/

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : wave_duality. -/
theorem wave_duality :
    (∀ p n : ℕ, 2 ≤ p → (pw p n = 0 ↔ roots_wave p n ≠ 0))
    ∧ (∀ p j : ℕ, 2 ≤ p → roots_wave p j = if j % p = 0 then ((p : ℝ) : ℂ) else 0)
    ∧ (∀ c t : ℝ, 0 < c → ‖zero_wave c t‖ = 1)
    ∧ (∀ c t : ℝ, Cpw c ⟨-(2⁻¹), t⟩ = Cpw c ⟨-(2⁻¹), 0⟩ * zero_wave c t) :=
  ⟨sin_roots_dual, roots_wave_div, zero_wave_mod, zero_wave_factor⟩

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : roots_peak_6. -/
theorem roots_peak_6 : roots_wave 3 6 = ((3 : ℕ) : ℝ) := by
  rw [roots_wave_div 3 6 (by norm_num)]; norm_num

/-- ORACLE: spectral-theory/WaveSieveSpectral.v : roots_zero_4. -/
theorem roots_zero_4 : roots_wave 3 4 = 0 := by
  rw [roots_wave_div 3 4 (by norm_num)]; norm_num

end TDLean.Spectral.WaveSieveSpectral
