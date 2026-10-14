/-
  TDLean.Spectral.LnPiPrimes

  ORACLE: spectral-theory/LnPiPrimes.v

  WHAT IS PROVED. The logarithm of the Euler product for `ζ(2) = π²/6`:
    `Σ_{p ≤ B+1 prime} −log(1 − p^{−2}) → 2 log π − log 2 − log 3`   (`lnPI_prime_sum`),
  i.e. `2 log π = log 2 + log 3 + Σ_p −log(1 − p^{−2})`. Ingredients: elementary bounds on
  `log` (`ln_le_sub1`, `ln_ge_1_inv`, `ln_close`), limits pass through `log` (`Un_cv_ln`),
  `log` of a finite Euler product is the sum of local logs (`Zfac_pos`, `ln_Zfactor`,
  `PrimeLogSum_eq`), `log(π²/6) = 2 log π − log 2 − log 3` (`ln_pi2_over_6`), and the Euler
  product `Ell2Euler.euler_product_operator_2`. Non-vacuity: the limit is positive
  (`ln3_le_2ln2`, `lnPI_prime_sum_pos`), `2` is summed (`two_in_primes_upto`), every term is
  `≥ 0` (`plog_nonneg`, `PrimeLogSum_nonneg`, `Sfun_pos`). Finally
  `2 / (Σ_{p≤B+1} −log(1 − p^{−2}) + log 2 + log 3) → log_π e` (`logPI_e_prime_sum`).
  All 17 Rocq results and the 3 definitions ported. It is an identity about one constant;
  no statement about prime counting, `ψ`, ζ's zeros or RH.

  TRANSCRIPTION. Rocq `ln` is `Real.log`: they agree on `(0, ∞)` (`CoqReals.ln_of_pos`), every
  Rocq result takes or proves positivity of the argument, and in `plog p = −ln(1 − p^{−2})`
  the argument is `≥ 0` for every integer `p` (`plog_coq_eq`, where both are `0` at `0`).
  `Rsuml` (`fold_right Rplus 0`) is `List.sum` (`Rsuml_eq_sum`); `Zfactor` and
  `primes_upto` are those of `EulerProductR`, `EulerProductZeta`; Rocq `prime` on `ℤ` is
  `ZPrime`; `logb` is `Real.logb` (`LogBaseChange.logb_coq_eq`, positive arguments); `Un_cv`
  is `CoqReals.Un_cv` (`Un_cv_iff`).

  MATHLIB IDENTIFICATIONS.
  * `ln_le_sub1` is `Real.log_le_sub_one_of_pos`; `ln_ge_1_inv` is
    `Real.one_sub_inv_le_log_of_pos`; `Un_cv_ln` is `Filter.Tendsto.log` (`L ≠ 0`).
  * `ln_Zfactor` is `Real.log_prod` for the list product.
  * `hasSum_plog`: as an unconditional sum over ℕ (primes only), `HasSum` with value
    `2 log π − log 2 − log 3`, by `hasSum_iff_tendsto_nat_of_nonneg`; equivalently
    `log π = (log 2 + log 3 + Σ' p, −log(1 − p^{−2})) / 2` (`log_pi_eq_tsum`).

  FINDINGS. All 17 true as stated; none vacuous. Unneeded hypotheses: `Un_cv_ln` does not
  need `u n > 0` (`log` is continuous at `L ≠ 0`; `Un_cv_ln_of_ne_zero`), and `ln_Zfactor`
  does not need `0 ≤ x` (`x < 1` suffices; `ln_Zfactor_of_lt_one`). Rocq "classical Reals";
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Euler
import TDLean.Spectral.LnConstants
import TDLean.Spectral.LogBaseChange

namespace TDLean.Spectral.LnPiPrimes

open Real Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.EulerProductR
open TDLean.Spectral.EulerProductZeta (primes_upto primes_upto_prime primes_upto_complete)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)

/-! ## 1. Bounds on `log` and the transfer lemma -/

/-- ORACLE: spectral-theory/LnPiPrimes.v : ln_le_sub1. (`Real.log_le_sub_one_of_pos`.) -/
theorem ln_le_sub1 (y : ℝ) (hy : 0 < y) : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy

/-- ORACLE: spectral-theory/LnPiPrimes.v : ln_ge_1_inv. -/
theorem ln_ge_1_inv (y : ℝ) (hy : 0 < y) : 1 - y⁻¹ ≤ Real.log y :=
  Real.one_sub_inv_le_log_of_pos hy

/-- ORACLE: spectral-theory/LnPiPrimes.v : ln_close. On `y ≥ 1/2`, `|log y| ≤ 2|y − 1|`. -/
theorem ln_close (y : ℝ) (hy : 2⁻¹ ≤ y) : |Real.log y| ≤ 2 * |y - 1| := by
  have hy0 : 0 < y := by linarith
  have h1 := ln_le_sub1 y hy0
  have h2 := ln_ge_1_inv y hy0
  rcases le_total 1 y with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (Real.log_nonpos hy0.le h), abs_of_nonpos (by linarith)]
    have : y⁻¹ - 1 ≤ 2 * (1 - y) := by
      rw [inv_eq_one_div, div_sub_one hy0.ne', div_le_iff₀ hy0]; nlinarith
    linarith

/-- `Un_cv_ln` without the positivity of `u n`: `log` is continuous at `L ≠ 0`. -/
theorem Un_cv_ln_of_ne_zero (u : ℕ → ℝ) (L : ℝ) (hcv : Un_cv u L) (hL : L ≠ 0) :
    Un_cv (fun n => Real.log (u n)) (Real.log L) := by
  rw [Un_cv_iff] at hcv ⊢; exact hcv.log hL

/-- ORACLE: spectral-theory/LnPiPrimes.v : Un_cv_ln. Limits pass through `log`. -/
theorem Un_cv_ln (u : ℕ → ℝ) (L : ℝ) (hcv : Un_cv u L) (hL : 0 < L) (_hpos : ∀ n, 0 < u n) :
    Un_cv (fun n => Real.log (u n)) (Real.log L) :=
  Un_cv_ln_of_ne_zero u L hcv hL.ne'

/-! ## 2. `log` of a finite Euler product -/

/-- ORACLE (definition): spectral-theory/LnPiPrimes.v : Rsuml. (`fold_right Rplus 0`.) -/
def Rsuml (l : List ℝ) : ℝ := l.foldr (· + ·) 0

theorem Rsuml_eq_sum (l : List ℝ) : Rsuml l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [Rsuml, List.foldr_cons, List.sum_cons] at ih ⊢; rw [ih]

/-- ORACLE: spectral-theory/LnPiPrimes.v : Zfac_pos. -/
theorem Zfac_pos (xs : List ℝ) (h : ∀ x ∈ xs, x < 1) : 0 < Zfactor xs := by
  unfold Zfactor
  refine List.prod_pos fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact inv_pos.2 (by linarith [h x hx])

/-- `ln_Zfactor` needs only `x < 1`. -/
theorem ln_Zfactor_of_lt_one (xs : List ℝ) (h : ∀ x ∈ xs, x < 1) :
    Real.log (Zfactor xs) = Rsuml (xs.map fun x => -Real.log (1 - x)) := by
  induction xs with
  | nil => simp [Zfactor, Rsuml]
  | cons x xs ih =>
    have hx : x < 1 := h x (by simp)
    have hxs : ∀ y ∈ xs, y < 1 := fun y hy => h y (by simp [hy])
    have hZ : Zfactor (x :: xs) = (1 - x)⁻¹ * Zfactor xs := by simp [Zfactor]
    rw [hZ, Real.log_mul (inv_ne_zero (by linarith)) (Zfac_pos xs hxs).ne', Real.log_inv,
      ih hxs]
    simp [Rsuml]

/-- ORACLE: spectral-theory/LnPiPrimes.v : ln_Zfactor.
`log ∏ (1 − x)⁻¹ = Σ −log(1 − x)`. -/
theorem ln_Zfactor (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x < 1) :
    Real.log (Zfactor xs) = Rsuml (xs.map fun x => -Real.log (1 - x)) :=
  ln_Zfactor_of_lt_one xs fun x hx => (h x hx).2

/-! ## 3. The prime side -/

/-- ORACLE (definition): spectral-theory/LnPiPrimes.v : plog. `−log(1 − p^{−2})`. -/
noncomputable def plog (p : ℤ) : ℝ := -Real.log (1 - ((p : ℝ) ^ 2)⁻¹)

/-- ORACLE (definition): spectral-theory/LnPiPrimes.v : PrimeLogSum.
`Σ_{p ≤ B+1 prime} −log(1 − p^{−2})`. -/
noncomputable def PrimeLogSum (B : ℕ) : ℝ := Rsuml ((primes_upto (B + 1)).map plog)

/-- `plog` with Rocq's `ln` (`0` on `(−∞, 0]`) is the same function on all of `ℤ`. -/
theorem plog_coq_eq (p : ℤ) : -CoqReals.ln (1 - ((p : ℝ) ^ 2)⁻¹) = plog p := by
  have hb : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have : (1 : ℤ) ≤ p ^ 2 := by nlinarith [Int.one_le_abs hp, sq_abs p]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast this)
  unfold plog
  rcases (sub_nonneg.2 hb).lt_or_eq with h | h
  · rw [CoqReals.ln_of_pos h]
  · rw [← h, Real.log_zero]; simp [CoqReals.ln]

/-- ORACLE: spectral-theory/LnPiPrimes.v : prime_recipsq_range. -/
theorem prime_recipsq_range (p : ℤ) (hp : ZPrime p) :
    0 ≤ ((p : ℝ) ^ 2)⁻¹ ∧ ((p : ℝ) ^ 2)⁻¹ < 1 := by
  have h2 : (2 : ℝ) ≤ p := by have := hp.one_lt; exact_mod_cast this
  refine ⟨by positivity, ?_⟩
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-- ORACLE: spectral-theory/LnPiPrimes.v : PrimeLogSum_eq. -/
theorem PrimeLogSum_eq (N : ℕ) :
    PrimeLogSum N =
      Real.log (Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹)) := by
  rw [ln_Zfactor, PrimeLogSum, List.map_map]
  · rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact prime_recipsq_range p (primes_upto_prime _ p hp)

/-! ## 4–5. The limit value and the identity -/

/-- ORACLE: spectral-theory/LnPiPrimes.v : ln_pi2_over_6. -/
theorem ln_pi2_over_6 : Real.log (π ^ 2 / 6) = 2 * Real.log π - Real.log 2 - Real.log 3 := by
  have hP := pi_pos
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  push_cast; ring

/-- ORACLE: spectral-theory/LnPiPrimes.v : lnPI_prime_sum.
`Σ_{p ≤ B+1} −log(1 − p^{−2}) → 2 log π − log 2 − log 3`. -/
theorem lnPI_prime_sum : Un_cv PrimeLogSum (2 * Real.log π - Real.log 2 - Real.log 3) := by
  have hcv := Ell2Euler.euler_product_operator_2
  rw [Un_cv_iff, ← ln_pi2_over_6]
  have hL : (π ^ 2 / 6 : ℝ) ≠ 0 := by have := pi_pos; positivity
  refine (hcv.log hL).congr fun N => ?_
  rw [PrimeLogSum_eq]

/-! ## 6. Non-vacuity -/

/-- ORACLE: spectral-theory/LnPiPrimes.v : ln3_le_2ln2. -/
theorem ln3_le_2ln2 : Real.log 3 ≤ 2 * Real.log 2 := by
  rw [← Real.log_rpow (by norm_num)]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- ORACLE: spectral-theory/LnPiPrimes.v : lnPI_prime_sum_pos. -/
theorem lnPI_prime_sum_pos : 0 < 2 * Real.log π - Real.log 2 - Real.log 3 := by
  have h1 := LnConstants.lnPI_bounds.1
  have h2 := LnConstants.ln2_bounds.2
  have h3 := ln3_le_2ln2
  linarith

/-- ORACLE: spectral-theory/LnPiPrimes.v : two_in_primes_upto. -/
theorem two_in_primes_upto (B : ℕ) : (2 : ℤ) ∈ primes_upto (B + 2) :=
  primes_upto_complete _ 2 ((EuclidPrimes.zprime_natCast_iff 2).2 Nat.prime_two)
    (by push_cast; omega)

/-- ORACLE: spectral-theory/LnPiPrimes.v : plog_nonneg. -/
theorem plog_nonneg (p : ℤ) (hp : ZPrime p) : 0 ≤ plog p := by
  obtain ⟨h0, h1⟩ := prime_recipsq_range p hp
  unfold plog
  have : Real.log (1 - ((p : ℝ) ^ 2)⁻¹) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

/-- ORACLE: spectral-theory/LnPiPrimes.v : PrimeLogSum_nonneg. -/
theorem PrimeLogSum_nonneg (B : ℕ) : 0 ≤ PrimeLogSum B := by
  rw [PrimeLogSum, Rsuml_eq_sum]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact plog_nonneg p (primes_upto_prime _ p hp)

/-! ## 7. `log_π e` -/

/-- ORACLE: spectral-theory/LnPiPrimes.v : Sfun_pos. -/
theorem Sfun_pos (B : ℕ) : 0 < PrimeLogSum B + Real.log 2 + Real.log 3 := by
  have := PrimeLogSum_nonneg B
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- ORACLE: spectral-theory/LnPiPrimes.v : logPI_e_prime_sum.
`2 / (Σ_{p≤B+1} −log(1 − p^{−2}) + log 2 + log 3) → log_π e`. -/
theorem logPI_e_prime_sum :
    Un_cv (fun B => 2 / (PrimeLogSum B + Real.log 2 + Real.log 3)) (Real.logb π (exp 1)) := by
  have hS : Tendsto (fun B => PrimeLogSum B + Real.log 2 + Real.log 3) atTop
      (𝓝 (2 * Real.log π)) := by
    have := ((Un_cv_iff _ _).1 lnPI_prime_sum).add_const (Real.log 2) |>.add_const (Real.log 3)
    convert this using 2; ring
  have hP := LogBaseChange.lnPI_gt0
  rw [Un_cv_iff, LogBaseChange.logPI_e_inv,
    show (Real.log π)⁻¹ = 2 / (2 * Real.log π) by field_simp]
  exact (tendsto_const_nhds (x := (2 : ℝ))).div hS (by positivity)

/-! ## mathlib: the unconditional sum over the primes -/

/-- The local log-factor on `ℕ`, zero off the primes. -/
noncomputable def plogN (n : ℕ) : ℝ := if n.Prime then plog n else 0

theorem plogN_nonneg (n : ℕ) : 0 ≤ plogN n := by
  unfold plogN
  split_ifs with h
  · exact plog_nonneg n ((EuclidPrimes.zprime_natCast_iff n).2 h)
  · exact le_rfl

theorem list_sum_eq_sum (M : ℕ) :
    (((List.range M).filter fun n => decide n.Prime).map (fun n : ℕ => (n : ℤ))
      |>.map plog).sum = ∑ n ∈ Finset.range M, plogN n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.map_append, List.sum_append,
      ih, Finset.sum_range_succ]
    by_cases h : M.Prime <;> simp [h, plogN]

theorem PrimeLogSum_eq_sum (B : ℕ) :
    PrimeLogSum B = ∑ n ∈ Finset.range (B + 2), plogN n := by
  rw [PrimeLogSum, Rsuml_eq_sum, primes_upto]
  exact list_sum_eq_sum (B + 1 + 1)

/-- `Σ_p −log(1 − p^{−2}) = 2 log π − log 2 − log 3` as an unconditional sum (`HasSum`). -/
theorem hasSum_plog :
    HasSum plogN (2 * Real.log π - Real.log 2 - Real.log 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg plogN_nonneg]
  have h := (Un_cv_iff _ _).1 lnPI_prime_sum
  rw [← tendsto_add_atTop_iff_nat 2]
  exact h.congr fun B => PrimeLogSum_eq_sum B

/-- `log π = (log 2 + log 3 + Σ'_p −log(1 − p^{−2})) / 2`. -/
theorem log_pi_eq_tsum :
    Real.log π = (Real.log 2 + Real.log 3 + ∑' n, plogN n) / 2 := by
  rw [hasSum_plog.tsum_eq]; ring

end TDLean.Spectral.LnPiPrimes
