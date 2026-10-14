/-
  TDLean.Spectral.MertensVonMangoldt

  ORACLE: spectral-theory/MertensVonMangoldt.v

  WHAT IS PROVED. All 15 Rocq results. Mertens' first theorem in von Mangoldt form with an
  explicit constant: for `N ≥ 1`,
      `|Σ_{d ≤ N} Λ(d)/d − log N| ≤ 2 log 2 + 2`   (`mertens_lam`).
  Route (Rocq's): the order-swap identity `log N! = Σ_{d≤N} Λ(d) ⌊N/d⌋`
  (`Chebyshev.order_swap_identity`) gives `N · msum N = log N! + Ecorr N` (`msum_key`) with
  `Ecorr N = Σ_{d≤N} Λ(d) {N/d}` between `0` and `ψ(N)` (`Ecorr_nonneg`, `Ecorr_le_psi`,
  via `frac_bounds`); the elementary Stirling bracket `N log N − N ≤ log N! ≤ N log N`
  (`Tlog_lower`, `Tlog_upper`) and `ψ(N) ≤ (2 log 2 + 2) N` (`ChebyshevBound.psi_upper`)
  close it. Plus the `Rsum` helpers `Rsum_succ`, `Rsum_ones`, `Rsum_const`, `Tlog_Rsum`,
  `chsum_Rsum`, `ln2_nonneg`, `Ecorr_eq`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `Lam` is `ArithmeticFunction.vonMangoldt`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`); Rocq `Rsum f 1 N` is `∑ n ∈ Icc 1 N, f n`
  (`ChebyshevBound.Rsum_one_eq`); `msum N = ∑ d ∈ Icc 1 N, Λ d / d` (`msum_eq`);
  `Tlog N = log N!` (`Chebyshev.Tlog_eq_ln_fact`); `psi N = TDLean.PNT.psi N`. The mathlib
  form of the headline is `mertens_vonMangoldt`. mathlib's `NumberTheory.Chebyshev` is not
  used (banned). The repository has no earlier Mertens estimate of this kind:
  `TDLean.Zeta.Mertens` is the unrelated `3 + 4 cos θ + cos 2θ ≥ 0` inequality for `−ζ'/ζ`.

  FINDINGS. All true as stated, nothing vacuous. The hypothesis `1 ≤ N` of `Tlog_lower` and
  `mertens_lam` is unnecessary (at `N = 0` every quantity is `0`): `Tlog_lower'`,
  `mertens_lam'`. The proof gives the sharper one-sided bounds
  `−1 ≤ msum N − log N ≤ 2 log 2 + 2` (`mertens_lam_two_sided`).
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevBound

namespace TDLean.Spectral.MertensVonMangoldt

open Finset ArithmeticFunction TDLean.Spectral.Chebyshev TDLean.Spectral.ChebyshevBound

/-! ## 0. `Rsum` helpers -/

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Rsum_succ. -/
theorem Rsum_succ (f : ℕ → ℝ) (N : ℕ) : Rsum f 1 (N + 1) = Rsum f 1 N + f (N + 1) := by
  rw [Rsum, Finset.sum_range_succ, Rsum, add_comm 1 N]

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Rsum_ones. -/
theorem Rsum_ones (a n : ℕ) : Rsum (fun _ => 1) a n = n := by simp [Rsum]

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Rsum_const. -/
theorem Rsum_const (c : ℝ) (a n : ℕ) : Rsum (fun _ => c) a n = c * n := by
  simp [Rsum, mul_comm]

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Tlog_Rsum. -/
theorem Tlog_Rsum (N : ℕ) : Tlog N = Rsum (fun n => Real.log n) 1 N := by
  rw [Rsum_one_eq, Tlog]

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : chsum_Rsum. -/
theorem chsum_Rsum (N : ℕ) : chsum N = Rsum (fun d => Λ d * ((N / d : ℕ) : ℝ)) 1 N := by
  rw [Rsum_one_eq, chsum]

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : ln2_nonneg. -/
theorem ln2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)

/-! ## 1. Elementary Stirling: `N log N − N ≤ log N! ≤ N log N` -/

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Tlog_upper. -/
theorem Tlog_upper (N : ℕ) : Tlog N ≤ N * Real.log N := by
  rw [Tlog_Rsum]
  refine (Rsum_le _ (fun _ => Real.log N) 1 N fun i hi hiN => ?_).trans ?_
  · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast (by omega))
  · rw [Rsum_const, mul_comm]

/-- `Tlog_lower` without `1 ≤ N`. -/
theorem Tlog_lower' (N : ℕ) : N * Real.log N - N ≤ Tlog N := by
  induction N with
  | zero => simp [Tlog]
  | succ N ih =>
    rw [Tlog_rec]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [Tlog]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hstep : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log N + 1 / N := by
      have h1 : ((N + 1 : ℕ) : ℝ) = N * ((N + 1) / N) := by push_cast; field_simp
      rw [h1, Real.log_mul hNR.ne' (by positivity)]
      have := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / N by positivity)
      have h2 : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
      linarith
    have hmul : (N : ℝ) * (1 / N) = 1 := by field_simp
    have hlogN : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hNR (by push_cast; linarith)
    push_cast at hstep hlogN ⊢
    nlinarith

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Tlog_lower. -/
theorem Tlog_lower (N : ℕ) (_hN : 1 ≤ N) : N * Real.log N - N ≤ Tlog N := Tlog_lower' N

/-! ## 2. The floor / fractional bridge -/

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : frac_bounds. -/
theorem frac_bounds (N d : ℕ) (hd : 1 ≤ d) :
    0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) ∧ (N : ℝ) / d - ((N / d : ℕ) : ℝ) < 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : d * (N / d) ≤ N := Nat.mul_div_le N d
  have hlt : N < d * (N / d) + d := by
    have := Nat.div_add_mod N d; have := Nat.mod_lt N (by omega : d > 0); omega
  have hle' : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ N := by exact_mod_cast hle
  have hlt' : (N : ℝ) < d * ((N / d : ℕ) : ℝ) + d := by exact_mod_cast hlt
  constructor
  · rw [sub_nonneg, le_div_iff₀ hdR]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]; linarith

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : msum. `Σ_{d ≤ N} Λ(d)/d`. -/
noncomputable def msum (N : ℕ) : ℝ := Rsum (fun d => Λ d / d) 1 N

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Ecorr. `Σ_{d ≤ N} Λ(d) {N/d}`. -/
noncomputable def Ecorr (N : ℕ) : ℝ :=
  Rsum (fun d => Λ d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))) 1 N

/-- `msum` as a `Finset` sum. -/
theorem msum_eq (N : ℕ) : msum N = ∑ d ∈ Icc 1 N, Λ d / d := Rsum_one_eq _ N

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Ecorr_eq. -/
theorem Ecorr_eq (N : ℕ) : N * msum N - chsum N = Ecorr N := by
  rw [msum, Ecorr, Rsum_scale, chsum_Rsum, Rsum_minus]
  refine Rsum_ext _ _ _ _ fun d hd _ => ?_
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : msum_key. `N · msum N = log N! + Ecorr N`. -/
theorem msum_key (N : ℕ) : N * msum N = Tlog N + Ecorr N := by
  have := Ecorr_eq N; rw [order_swap_identity N]; linarith

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Ecorr_nonneg. -/
theorem Ecorr_nonneg (N : ℕ) : 0 ≤ Ecorr N :=
  Rsum_nonneg _ _ _ fun d hd _ => mul_nonneg vonMangoldt_nonneg (frac_bounds N d hd).1

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : Ecorr_le_psi. -/
theorem Ecorr_le_psi (N : ℕ) : Ecorr N ≤ psi N := by
  rw [Ecorr, psi_Rsum]
  refine Rsum_le _ _ _ _ fun d hd _ => ?_
  have h := frac_bounds N d hd
  have h0 : (0 : ℝ) ≤ Λ d := vonMangoldt_nonneg
  nlinarith

/-! ## 3. Mertens in von Mangoldt form -/

/-- The two one-sided bounds the proof gives: `−1 ≤ msum N − log N ≤ 2 log 2 + 2`. -/
theorem mertens_lam_two_sided (N : ℕ) (hN : 1 ≤ N) :
    -1 ≤ msum N - Real.log N ∧ msum N - Real.log N ≤ Kup := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hkey := msum_key N
  have hlo := Tlog_lower' N
  have hup := Tlog_upper N
  have hE0 := Ecorr_nonneg N
  have hEp := Ecorr_le_psi N
  have hpsi := psi_upper N
  constructor
  · have : (N : ℝ) * (-1) ≤ N * (msum N - Real.log N) := by nlinarith
    exact le_of_mul_le_mul_left this hNR
  · have : (N : ℝ) * (msum N - Real.log N) ≤ N * Kup := by nlinarith
    exact le_of_mul_le_mul_left this hNR

/-- `mertens_lam` without `1 ≤ N`. -/
theorem mertens_lam' (N : ℕ) : |msum N - Real.log N| ≤ Kup := by
  have hK : 1 ≤ Kup := by unfold Kup; linarith [ln2_nonneg]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [msum, Rsum]; linarith
  obtain ⟨h1, h2⟩ := mertens_lam_two_sided N hN
  rw [abs_le]; constructor <;> linarith

/-- ORACLE: spectral-theory/MertensVonMangoldt.v : mertens_lam.
  `|Σ_{d ≤ N} Λ(d)/d − log N| ≤ 2 log 2 + 2`. -/
theorem mertens_lam (N : ℕ) (_hN : 1 ≤ N) : |msum N - Real.log N| ≤ Kup := mertens_lam' N

/-- mathlib form of `mertens_lam`, over `ArithmeticFunction.vonMangoldt`, for every `N`. -/
theorem mertens_vonMangoldt (N : ℕ) :
    |∑ d ∈ Icc 1 N, Λ d / d - Real.log N| ≤ 2 * Real.log 2 + 2 := by
  rw [← msum_eq]; exact mertens_lam' N

end TDLean.Spectral.MertensVonMangoldt
