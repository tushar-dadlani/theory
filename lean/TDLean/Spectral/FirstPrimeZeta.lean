/-
  TDLean.Spectral.FirstPrimeZeta

  ORACLE: spectral-theory/FirstPrimeZeta.v

  WHAT IS PROVED. All 9 Rocq results. With `z s n = n^{−s}`, for real `s > 0`:
  * (A) `euler_factor_2`: the partial traces of `Z_s` along `e_{2^k}` tend to `(1 − 2^{−s})⁻¹`
    (`Ell2Euler.euler_factor` at `p = 2`); `two_cpow_mod`/`two_cpow_lt1`:
    `|2^{−s}| = 2^{−Re s} < 1` for complex `Re s > 0` (Rocq `Cpw`, `Cmod`).
  * (B) `alt_euler_factor_2`: `Σ_{k≤K} (−2^{−s})^k → (1 + 2^{−s})⁻¹` (a geometric series).
  * (C) `crea2_tower`: `(a_2†)^k e_1 = e_{2^k}`; `fock2_subtrace`, `fock2_euler`: the same
    partial traces are `Σ_{k≤K} (2^k)^{−s}`.
  * `first_prime_zeta` bundles (A)(B)(C); `whole_picture` adds `|{x, y}| = 2` (`x ≠ y`) and
    `(x + y)/2ⁿ → 0` from `CountTwoCollapse`.

  TRANSCRIPTION. `Un_cv` is `Tendsto … atTop (𝓝 ·)`, `sum_f_R0 f K` is `Σ_{k ∈ range (K+1)}`,
  `Nat.iter k f x` is `f^[k] x`, `cardinal R (pairR x y) 2` is `(pairR x y).ncard = 2`
  (`CountTwoCollapse.card_two`), `Cmod` is `‖·‖`, `Copp s` is `-s`, `Re` is `.re`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `cpow_two_mod`, `cpow_two_lt1`: the same for mathlib's `(2 : ℂ) ^ (-s)` (via
    `CexpFull.Cpw_eq_cpow`).
  * `hasSum_cpow_two_geometric`: the complex prime-2 Euler factor,
    `HasSum (k ↦ (2^{−s})^k) (1 − 2^{−s})⁻¹` for `Re s > 0`.
  * `alt_factor_eq`: `(1 + 2^{−s})⁻¹ = (1 − 2^{−s})·(1 − 2^{−2s})⁻¹`, i.e. the alternating
    factor is the `p = 2` factor of `ζ(2s)/ζ(s)`, as the Rocq header says (proved here; Rocq
    only states it in a comment). It needs `s ≠ 0`: at `s = 0` the left side is `1/2`, the
    right side `0·0⁻¹ = 0`.

  FINDINGS. All true; nothing vacuous. The "capstone" is three geometric series at ratio
  `±2^{−s}` plus the facts from `CountTwoCollapse`; `whole_picture` is a conjunction of
  independent statements (the two-element count does not enter the ζ parts). The complex
  bridge `two_cpow_lt1` is not used by the real limits. Nothing about ζ's zeros. Axioms: the
  standard three.
-/
import TDLean.Spectral.Ell2Euler
import TDLean.Spectral.Ell2Fock
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CountTwoCollapse

namespace TDLean.Spectral.FirstPrimeZeta

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2Euler
  TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Fock TDLean.Spectral.CexpFull
  TDLean.Spectral.CoqReals TDLean.Spectral.CountTwoCollapse

/-! ## (A) the prime-2 Euler factor -/

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : euler_factor_2.
`Σ_{k≤K} ⟨Z_s e_{2^k}, e_{2^k}⟩ → (1 − 2^{−s})⁻¹` for `s > 0`. -/
theorem euler_factor_2 (s : ℝ) (hs : 0 < s) :
    Tendsto (euler_subtrace s 2) atTop (𝓝 (1 - z s 2)⁻¹) :=
  euler_factor s 2 le_rfl hs

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : two_cpow_mod. `|2^{−s}| = 2^{−Re s}`. -/
theorem two_cpow_mod (s : ℂ) : ‖Cpw 2 (-s)‖ = Rpower 2 (-s.re) := by
  rw [Cpw_mod, Complex.neg_re]

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : two_cpow_lt1. `|2^{−s}| < 1` for `Re s > 0`. -/
theorem two_cpow_lt1 (s : ℂ) (hs : 0 < s.re) : ‖Cpw 2 (-s)‖ < 1 := by
  rw [two_cpow_mod, Rpower_eq_rpow (by norm_num)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- mathlib's `cpow`: `‖2^{−s}‖ = 2^{−Re s}`. -/
theorem cpow_two_mod (s : ℂ) : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
  have h := cpow_mod (c := 2) (by norm_num) (-s)
  rw [Complex.neg_re] at h
  exact_mod_cast h

/-- mathlib's `cpow`: `‖2^{−s}‖ < 1` for `Re s > 0`. -/
theorem cpow_two_lt1 (s : ℂ) (hs : 0 < s.re) : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
  rw [cpow_two_mod]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- The complex prime-2 Euler factor: `Σ_k (2^{−s})^k = (1 − 2^{−s})⁻¹` for `Re s > 0`. -/
theorem hasSum_cpow_two_geometric (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun k : ℕ => ((2 : ℂ) ^ (-s)) ^ k) (1 - (2 : ℂ) ^ (-s))⁻¹ :=
  hasSum_geometric_of_norm_lt_one (cpow_two_lt1 s hs)

/-! ## (C) the Fock 2-mode tower -/

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : crea2_tower. `(a_2†)^k e_1 = e_{2^k}`. -/
theorem crea2_tower (k : ℕ) : (crea 2)^[k] (e 1) = e (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, crea_e 2 _ (by norm_num), pow_succ,
      mul_comm]

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : fock2_subtrace. -/
theorem fock2_subtrace (s : ℝ) (K : ℕ) :
    euler_subtrace s 2 K = ∑ k ∈ range (K + 1), z s (2 ^ k) := by
  rw [euler_subtrace_eq s 2 K (by norm_num)]
  exact sum_congr rfl fun k _ => (zeta_pk s 2 k (by norm_num)).symm

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : fock2_euler.
`Σ_{k≤K} (2^k)^{−s} → (1 − 2^{−s})⁻¹` for `s > 0`. -/
theorem fock2_euler (s : ℝ) (hs : 0 < s) :
    Tendsto (fun K => ∑ k ∈ range (K + 1), z s (2 ^ k)) atTop (𝓝 (1 - z s 2)⁻¹) :=
  (euler_factor_2 s hs).congr fun K => fock2_subtrace s K

/-! ## (B) the alternating twist -/

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : alt_euler_factor_2.
`Σ_{k≤K} (−2^{−s})^k → (1 + 2^{−s})⁻¹` for `s > 0`. -/
theorem alt_euler_factor_2 (s : ℝ) (hs : 0 < s) :
    Tendsto (fun K => ∑ k ∈ range (K + 1), (-z s 2) ^ k) atTop (𝓝 (1 + z s 2)⁻¹) := by
  have h := geom_cv (-z s 2) (by rw [abs_neg]; exact z_abs_lt1 s 2 le_rfl hs)
  rwa [sub_neg_eq_add] at h

/-- The alternating factor is the `p = 2` factor of `ζ(2s)/ζ(s)`:
`(1 + 2^{−s})⁻¹ = (1 − 2^{−s})·(1 − 2^{−2s})⁻¹` for `s > 0` (false at `s = 0`). -/
theorem alt_factor_eq (s : ℝ) (hs : 0 < s) : (1 + z s 2)⁻¹ = (1 - z s 2) * (1 - z (2 * s) 2)⁻¹ := by
  have hz : z (2 * s) 2 = z s 2 ^ 2 := by
    rw [z, if_neg (by norm_num), z, if_neg (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hz, show 1 - z s 2 ^ 2 = (1 - z s 2) * (1 + z s 2) by ring, mul_inv,
    ← mul_assoc]
  have h1 : 1 - z s 2 ≠ 0 := by
    have := (abs_lt.1 (z_abs_lt1 s 2 le_rfl hs)).2; linarith
  rw [mul_inv_cancel₀ h1, one_mul]

/-! ## The capstone -/

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : first_prime_zeta. -/
theorem first_prime_zeta (s : ℝ) (hs : 0 < s) :
    Tendsto (euler_subtrace s 2) atTop (𝓝 (1 - z s 2)⁻¹)
      ∧ Tendsto (fun K => ∑ k ∈ range (K + 1), (-z s 2) ^ k) atTop (𝓝 (1 + z s 2)⁻¹)
      ∧ Tendsto (fun K => ∑ k ∈ range (K + 1), z s (2 ^ k)) atTop (𝓝 (1 - z s 2)⁻¹) :=
  ⟨euler_factor_2 s hs, alt_euler_factor_2 s hs, fock2_euler s hs⟩

/-- ORACLE: spectral-theory/FirstPrimeZeta.v : whole_picture.
A conjunction of independent facts: `|{x, y}| = 2`, (A), (B), (C), and `(x + y)/2ⁿ → 0`. -/
theorem whole_picture (x y s : ℝ) (hxy : x ≠ y) (hs : 0 < s) :
    (pairR x y).ncard = 2
      ∧ Tendsto (euler_subtrace s 2) atTop (𝓝 (1 - z s 2)⁻¹)
      ∧ Tendsto (fun K => ∑ k ∈ range (K + 1), (-z s 2) ^ k) atTop (𝓝 (1 + z s 2)⁻¹)
      ∧ Tendsto (fun K => ∑ k ∈ range (K + 1), z s (2 ^ k)) atTop (𝓝 (1 - z s 2)⁻¹)
      ∧ Tendsto (fun n : ℕ => (x + y) / 2 ^ n) atTop (𝓝 0) :=
  ⟨card_two x y hxy, euler_factor_2 s hs, alt_euler_factor_2 s hs, fock2_euler s hs,
    sum_over_pow2_cv0 x y⟩

end TDLean.Spectral.FirstPrimeZeta
