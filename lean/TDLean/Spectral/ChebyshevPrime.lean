/-
  TDLean.Spectral.ChebyshevPrime

  ORACLE: spectral-theory/ChebyshevPrime.v

  WHAT IS PROVED. All fourteen Rocq results and the three definitions: Chebyshev's theorem
  `a·N/log N ≤ π(N) ≤ b·N/log N` for large `N` (`chebyshev_theorem`), from the lower bound
  (`picount_lower`, `a = log 2 / 2`) and the upper bound (`picount_upper`). The scaffolding:
  `log 2 > 0`, `log x ≤ 2√x`, `log √x = ½ log x`, `log N > 0` for `N ≥ 2`, `√N ≤ εN`
  eventually, `⌊√N⌋ ≤ √N ≤ 2⌊√N⌋`, `¼ log N ≤ log ⌊√N⌋` for `N ≥ 16` (`ln2_pos`,
  `ln_le_2sqrt`, `ln_sqrt_half`, `ln_INR_pos`, `sqrt_le_lin_eps`, `INR_sqrt_le`,
  `sqrtN_le_2sqrt`, `ln_sqrtN_lower`); `θ(N) = Σ_{p ≤ N} log p` (`theta`, via `tterm`),
  `π(N) = Σ_{n ≤ N} [n prime]` (`pi_count_iterm`, `iterm`), `θ ≤ ψ` (`theta_le_psi`),
  `tterm ≥ 0` (`tterm_nonneg`).

  TRANSCRIPTION (`DICTIONARY.md`). Rocq `ln (INR n)` is `Real.log n` (they agree for `n ≥ 1`;
  both are `0` at `0`), `sqrt` is `Real.sqrt`, `Nat.sqrt` is `Nat.sqrt`, `Lam` is `Λ`.
  `Rsum`, `psi`, `Kup` are `ChebyshevBound.Rsum`, `Chebyshev.psi`, `ChebyshevBound.Kup`;
  `primeb`, `pi_count` are `PrimePowerReindex`'s (`primeb n = decide (Nat.Prime n)`).

  REPOSITORY IDENTIFICATIONS. This file is the ORACLE of the brick `TDLean.PNT.Chebyshev`
  (`theta`, `psi`, `theta_le_psi`, `chebyshev_theorem`), which was built from scratch because
  mathlib's `NumberTheory.Chebyshev`/`PrimeCounting` are banned. The links:
  * `theta_eq_PNT_theta : theta N = TDLean.PNT.theta N`; `Chebyshev.psi_eq_PNT_psi` and
    `PrimePowerReindex.pi_count_eq_piCount` do the same for `ψ` and `π`.
  * `PNT_theta_le_psi : TDLean.PNT.theta x ≤ TDLean.PNT.psi x` for every real `x`
    (the brick has `ψ = θ + psiErr`; this is `theta_le_psi` lifted).
  * `picount_upper` is proved through the brick's `TDLean.PNT.piCount_le`
    (`π(x) ≤ x^α + 1 + θ(x)/(α log x)`, at `α = ½`) and `ChebyshevBound.PNT_psi_le_Kup`, with
    `b = 3 + 2·Kup`; Rocq splits the primes at `⌊√N⌋` by hand and gets `b = 2 + 4·Kup`
    (`ln_sqrtN_lower` is that step; it is ported but not used). The statement is the same.
  * `chebyshev_theorem_PNT`: the repository's prime number theorem
    `TDLean.PNT.tendsto_piCount` (`π(x) log x / x → 1`) also gives Chebyshev's theorem, with any
    `a < 1 < b` (here `½` and `2`). The direct proof above does not depend on it.

  FINDINGS. All true as stated, none vacuous. `chebyshev_theorem` says nothing about the
  constants; `a = log 2 / 2` is explicit in `picount_lower`'s proof
  (`picount_lower_explicit`), and `b = 3 + 2·Kup` from `N0 = 2` in `picount_upper_explicit`.
  Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimePowerReindex
import TDLean.PNT.PrimeCountingAsymp

namespace TDLean.Spectral.ChebyshevPrime

open Finset Filter Topology ArithmeticFunction TDLean.Spectral.ChebyshevBound
open TDLean.Spectral.Chebyshev (psi psi_eq_PNT_psi)
open TDLean.Spectral.PrimePowerReindex (primeb pi_count primeb_nprime pi_count_eq_piCount
  psi_le_picount_lnN ln_INR_nonneg)

/-! ## 0. Real-analysis scaffolding -/

/-- ORACLE: spectral-theory/ChebyshevPrime.v : ln2_pos. -/
theorem ln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- ORACLE: spectral-theory/ChebyshevPrime.v : ln_le_2sqrt. `log x ≤ 2√x`. -/
theorem ln_le_2sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- ORACLE: spectral-theory/ChebyshevPrime.v : ln_sqrt_half. -/
theorem ln_sqrt_half (x : ℝ) (hx : 0 < x) : Real.log (Real.sqrt x) = 2⁻¹ * Real.log x := by
  rw [Real.log_sqrt hx.le]; ring

/-- ORACLE: spectral-theory/ChebyshevPrime.v : ln_INR_pos. -/
theorem ln_INR_pos (N : ℕ) (hN : 2 ≤ N) : 0 < Real.log N :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < N))

/-- ORACLE: spectral-theory/ChebyshevPrime.v : sqrt_le_lin_eps.
Eventually a positive-slope line dominates `√N`. -/
theorem sqrt_le_lin_eps (eps : ℝ) (heps : 0 < eps) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Real.sqrt N ≤ eps * N := by
  refine ⟨⌈(eps * eps)⁻¹⌉₊, fun N hN => ?_⟩
  have hN' : (eps * eps)⁻¹ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0
  have hsq0 := Real.sqrt_nonneg (N : ℝ)
  have h1 : 1 ≤ eps * eps * N := by
    have := mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ eps * eps)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have h2 : 1 ≤ eps * Real.sqrt N := by
    by_contra hlt
    push_neg at hlt
    have h3 : (eps * Real.sqrt N) * (eps * Real.sqrt N) < 1 := by
      have h0 : 0 ≤ eps * Real.sqrt N := by positivity
      nlinarith
    nlinarith
  calc Real.sqrt N = 1 * Real.sqrt N := (one_mul _).symm
    _ ≤ (eps * Real.sqrt N) * Real.sqrt N := mul_le_mul_of_nonneg_right h2 hsq0
    _ = eps * N := by rw [mul_assoc, hss]

/-- ORACLE: spectral-theory/ChebyshevPrime.v : INR_sqrt_le. `⌊√N⌋ ≤ √N`. -/
theorem INR_sqrt_le (N : ℕ) : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast Nat.sqrt_le' N

/-- ORACLE: spectral-theory/ChebyshevPrime.v : sqrtN_le_2sqrt. `√N ≤ 2⌊√N⌋` for `N ≥ 1`. -/
theorem sqrtN_le_2sqrt (N : ℕ) (hN : 1 ≤ N) : Real.sqrt N ≤ 2 * (Nat.sqrt N : ℝ) := by
  have hy : 1 ≤ Nat.sqrt N := Nat.le_sqrt.2 (by omega)
  have hy' : (1 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hy
  have hlt : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  have : Real.sqrt N ≤ (Nat.sqrt N : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, hlt.le⟩
  linarith

/-- ORACLE: spectral-theory/ChebyshevPrime.v : ln_sqrtN_lower. `¼ log N ≤ log ⌊√N⌋`. -/
theorem ln_sqrtN_lower (N : ℕ) (hN : 16 ≤ N) :
    4⁻¹ * Real.log N ≤ Real.log (Nat.sqrt N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hy : Real.sqrt N / 2 ≤ (Nat.sqrt N : ℝ) := by
    have := sqrtN_le_2sqrt N (by omega); linarith
  have hle : Real.log (Real.sqrt N / 2) ≤ Real.log (Nat.sqrt N) :=
    Real.log_le_log (by positivity) hy
  have heq : Real.log (Real.sqrt N / 2) = 2⁻¹ * Real.log N - Real.log 2 := by
    rw [Real.log_div hsq.ne' (by norm_num), ln_sqrt_half _ hNpos]
  have h16 : 4 * Real.log 2 ≤ Real.log N := by
    have : Real.log ((2 : ℝ) ^ 4) ≤ Real.log N :=
      Real.log_le_log (by norm_num) (by norm_num; exact_mod_cast hN)
    rwa [Real.log_pow] at this
  push_cast at h16
  linarith

/-! ## 1. `θ` and the elementary inequalities -/

/-- ORACLE: spectral-theory/ChebyshevPrime.v : tterm. -/
noncomputable def tterm (n : ℕ) : ℝ := if primeb n then Real.log n else 0

/-- ORACLE: spectral-theory/ChebyshevPrime.v : iterm. -/
noncomputable def iterm (n : ℕ) : ℝ := if primeb n then 1 else 0

/-- ORACLE: spectral-theory/ChebyshevPrime.v : theta. `θ(N) = Σ_{p ≤ N} log p`. -/
noncomputable def theta (N : ℕ) : ℝ := Rsum tterm 1 N

/-- ORACLE: spectral-theory/ChebyshevPrime.v : pi_count_iterm. -/
theorem pi_count_iterm (N : ℕ) : pi_count N = Rsum iterm 1 N := rfl

/-- `theta` is the repository's Chebyshev `θ` (`TDLean.PNT.theta`) at `x = N`. -/
theorem theta_eq_PNT_theta (N : ℕ) : theta N = TDLean.PNT.theta N := by
  rw [theta, Rsum_one_eq, TDLean.PNT.theta, Nat.floor_natCast, sum_filter, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega), zero_add, Ico_add_one_right_eq_Icc]
  simp [tterm, primeb, Nat.not_prime_zero]

/-- ORACLE: spectral-theory/ChebyshevPrime.v : theta_le_psi. -/
theorem theta_le_psi (N : ℕ) : theta N ≤ psi N := by
  rw [theta, psi_Rsum]
  refine Rsum_le _ _ _ _ fun n _ _ => ?_
  unfold tterm
  split_ifs with h
  · have hp := (PrimePowerReindex.primeb_true_iff n).1 h
    rw [VonMangoldtGlobal.nprime_iff_prime] at hp
    rw [vonMangoldt_apply_prime hp]
  · exact vonMangoldt_nonneg

/-- `θ(x) ≤ ψ(x)` for every real `x`, over the repository's `TDLean.PNT.theta`/`psi`. -/
theorem PNT_theta_le_psi (x : ℝ) : TDLean.PNT.theta x ≤ TDLean.PNT.psi x := by
  have ht : TDLean.PNT.theta x = TDLean.PNT.theta (⌊x⌋₊ : ℝ) := by
    rw [TDLean.PNT.theta, TDLean.PNT.theta, Nat.floor_natCast]
  rw [ht, ← theta_eq_PNT_theta, PNT_psi_floor]
  exact theta_le_psi _

/-- ORACLE: spectral-theory/ChebyshevPrime.v : tterm_nonneg. -/
theorem tterm_nonneg (n : ℕ) : 0 ≤ tterm n := by
  unfold tterm
  split_ifs with h
  · exact ln_INR_nonneg n (le_trans (by norm_num) (primeb_nprime n h).1)
  · exact le_rfl

/-! ## 2. The lower bound -/

/-- `π(N) ≥ (log 2 / 2) N / log N` for `N ≥ max N₁ 16`. -/
theorem picount_lower_explicit :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      Real.log 2 / 2 * ((N : ℝ) / Real.log N) ≤ pi_count N := by
  have hl2 := ln2_pos
  obtain ⟨N1, HN1⟩ := sqrt_le_lin_eps (Real.log 2 / 16) (by positivity)
  refine ⟨max N1 16, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_of_max_le_right hN
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hlnpos : 0 < Real.log N := ln_INR_pos N (by omega)
  have hsq : Real.sqrt N ≤ Real.log 2 / 16 * N := HN1 N (le_of_max_le_left hN)
  -- `log (N+1) ≤ 4 √N`
  have hlog1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt N := by
    have h1 := ln_le_2sqrt ((N + 1 : ℕ) : ℝ) (by positivity)
    have h2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt (4 * N) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
    linarith
  have hpsi : Real.log 2 / 2 * N ≤ psi N := by
    have := psi_lower N
    nlinarith
  calc Real.log 2 / 2 * ((N : ℝ) / Real.log N) = (Real.log 2 / 2 * N) / Real.log N := by ring
    _ ≤ psi N / Real.log N := div_le_div_of_nonneg_right hpsi hlnpos.le
    _ ≤ pi_count N := by
      rw [div_le_iff₀ hlnpos]; exact psi_le_picount_lnN N (by omega)

/-- ORACLE: spectral-theory/ChebyshevPrime.v : picount_lower. -/
theorem picount_lower :
    ∃ (a : ℝ) (N0 : ℕ), 0 < a ∧ ∀ N : ℕ, N0 ≤ N → a * ((N : ℝ) / Real.log N) ≤ pi_count N := by
  obtain ⟨N0, h⟩ := picount_lower_explicit
  exact ⟨_, N0, by have := ln2_pos; positivity, h⟩

/-! ## 3. The upper bound -/

/-- `π(N) ≤ (3 + 2 Kup) N / log N` for `N ≥ 2`, via the brick's `TDLean.PNT.piCount_le`. -/
theorem picount_upper_explicit (N : ℕ) (hN : 2 ≤ N) :
    pi_count N ≤ (3 + 2 * Kup) * ((N : ℝ) / Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlnpos : 0 < Real.log N := ln_INR_pos N hN
  have hK : 0 ≤ Kup := by unfold Kup; linarith [ln2_pos]
  have hpi := TDLean.PNT.piCount_le (x := (N : ℝ)) (α := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow, ← pi_count_eq_piCount] at hpi
  have htheta : TDLean.PNT.theta N ≤ Kup * N :=
    (PNT_theta_le_psi _).trans (PNT_psi_le_Kup _ hN0.le)
  -- `√N ≤ 2 N / log N` and `1 ≤ N / log N`
  have hs1 : Real.sqrt N * Real.log N ≤ 2 * N := by
    have := ln_le_2sqrt N hN0
    have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hs2 : Real.log N ≤ N := by
    have := Real.log_le_sub_one_of_pos hN0; linarith
  rw [mul_div_assoc', le_div_iff₀ hlnpos]
  have e : TDLean.PNT.theta N / (1 / 2 * Real.log N) * Real.log N = 2 * TDLean.PNT.theta N := by
    field_simp
  have hpi' := mul_le_mul_of_nonneg_right hpi hlnpos.le
  rw [add_mul, add_mul, e] at hpi'
  nlinarith

/-- ORACLE: spectral-theory/ChebyshevPrime.v : picount_upper. -/
theorem picount_upper :
    ∃ (b : ℝ) (N0 : ℕ), ∀ N : ℕ, N0 ≤ N → pi_count N ≤ b * ((N : ℝ) / Real.log N) :=
  ⟨_, 2, picount_upper_explicit⟩

/-! ## 4. Chebyshev's theorem -/

/-- ORACLE: spectral-theory/ChebyshevPrime.v : chebyshev_theorem.
`π(N) ≍ N / log N`: `a N/log N ≤ π(N) ≤ b N/log N` for `N ≥ N0`. -/
theorem chebyshev_theorem :
    ∃ (a b : ℝ) (N0 : ℕ), 0 < a ∧ ∀ N : ℕ, N0 ≤ N →
      a * ((N : ℝ) / Real.log N) ≤ pi_count N ∧ pi_count N ≤ b * ((N : ℝ) / Real.log N) := by
  obtain ⟨a, Na, ha, hlow⟩ := picount_lower
  obtain ⟨b, Nb, hupp⟩ := picount_upper
  exact ⟨a, b, max Na Nb, ha, fun N hN =>
    ⟨hlow N (le_of_max_le_left hN), hupp N (le_of_max_le_right hN)⟩⟩

/-- Chebyshev's theorem over the repository's `TDLean.PNT.piCount`. -/
theorem chebyshev_theorem_piCount :
    ∃ (a b : ℝ) (N0 : ℕ), 0 < a ∧ ∀ N : ℕ, N0 ≤ N →
      a * ((N : ℝ) / Real.log N) ≤ TDLean.PNT.piCount N ∧
        TDLean.PNT.piCount N ≤ b * ((N : ℝ) / Real.log N) := by
  simpa only [pi_count_eq_piCount] using chebyshev_theorem

/-- Chebyshev's theorem again, as a corollary of the repository's prime number theorem
`TDLean.PNT.tendsto_piCount`, with `a = ½`, `b = 2`. -/
theorem chebyshev_theorem_PNT :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      2⁻¹ * ((N : ℝ) / Real.log N) ≤ pi_count N ∧ pi_count N ≤ 2 * ((N : ℝ) / Real.log N) := by
  have h := (TDLean.PNT.tendsto_piCount.comp tendsto_natCast_atTop_atTop).eventually
    (Ioo_mem_nhds (by norm_num : (2⁻¹ : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h
  refine ⟨max N1 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hlnpos : 0 < Real.log N := ln_INR_pos N hN2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨h1, h2⟩ := hN1 N (le_of_max_le_left hN)
  simp only [Function.comp_apply] at h1 h2
  rw [lt_div_iff₀ hN0] at h1
  rw [div_lt_iff₀ hN0] at h2
  rw [pi_count_eq_piCount]
  constructor
  · rw [mul_div_assoc', div_le_iff₀ hlnpos]; linarith
  · rw [mul_div_assoc', le_div_iff₀ hlnpos]; linarith

end TDLean.Spectral.ChebyshevPrime
