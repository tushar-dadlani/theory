/-
  TDLean.Spectral.MertensTailBound

  ORACLE: spectral-theory/MertensTailBound.v

  WHAT IS PROVED. All 11 Rocq results and the 6 definitions. The file closes
  `MertensPrime.HigherPPTailBounded`: the higher-prime-power tail
  `ppTail N = Σ_{p^k ≤ N, k ≥ 2} log p / p^k` is at most `8` (`HigherPPTailBounded_proof`), so
  Mertens' first theorem for primes, `|Σ_{p ≤ N} log p/p − log N| ≤ C`, is unconditional
  (`mertens_first_prime`). The supporting results: list sums (`Rlsum_app`, `Rlsum_map_scal`),
  the geometric tail `Σ_{k=2}^{n+1} x^k ≤ x²/(1−x)` (`geom_seq_eq`, `geom_seq_bound`), the
  per-prime bound `innerW N p ≤ log p/(p(p−1))` (`innerW_le`), and the bookkeeping of proper
  prime powers (`lppp_props`, `prime_is_pp'`, `wterm_eq_gW`, `wterm_zero_off`).

  TRANSCRIPTION. `seq a n` is `List.range' a n`, `Rlsum` is `PrimePowerReindex.Rlsum`,
  `sum_f_R0` is `CoqReals.sum_f_R0`, `Lam` is `VonMangoldtGlobal.Lam` (`= Λ`), `tterm`,
  `primeb`, `is_pp'`, `spf`, `expo` are the ported ones, `INR` is the cast.
  `HigherPPTailBounded_proof` reuses wave 17's Finset proof `MertensPrime.ppTail_le_eight`
  (same constant 8, same route: per-prime geometric tail, then `MertensTailAnalytic`'s
  `Σ log m/(m(m−1)) ≤ 8`); the list reindexing is ported lemma by lemma but not replayed.

  MATHLIB IDENTIFICATIONS. `is_ppp_iff`: `is_ppp d ↔ IsPrimePow d ∧ ¬ d.Prime` (proper prime
  powers), so `lppp N` lists the `p^k ≤ N` with `k ≥ 2`; `wterm_eq_vonMangoldt`: on them the
  summand is `Λ(d)/d`. `innerW_hasSum`: `innerW N p` is a partial sum of the series
  `Σ_{k≥2} log p/p^k = log p/(p(p−1))`.

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MertensPrime
import TDLean.Spectral.Ell2Primes

namespace TDLean.Spectral.MertensTailBound

open Finset ArithmeticFunction
open TDLean.Spectral.VonMangoldtGlobal (spf spf_nprime spf_prime_pow nprime nprime_iff_prime is_pow
  is_pow_pow_true Lam Lam_eq_vonMangoldt)
open TDLean.Spectral.PrimePowerReindex (Rlsum Rlsum_cons Rlsum_eq_sum Rlsum_map_le primeb
  primeb_true_iff is_pp' is_pp'_iff expo expo_correct Lam_zero_off)
open TDLean.Spectral.ChebyshevPrime (tterm)
open TDLean.Spectral.CoqReals (sum_f_R0 sum_f_R0_eq)

/-- ORACLE (definition): spectral-theory/MertensTailBound.v : gW.
`[p^k ≤ N] log p / p^k`. -/
noncomputable def gW (N p k : ℕ) : ℝ := if p ^ k ≤ N then Real.log p / ((p ^ k : ℕ) : ℝ) else 0

/-- ORACLE (definition): spectral-theory/MertensTailBound.v : innerW.
`Σ_{k=2}^{N+2} [p^k ≤ N] log p / p^k`. -/
noncomputable def innerW (N p : ℕ) : ℝ := Rlsum ((List.range' 2 (N + 1)).map (gW N p))

/-- ORACLE (definition): spectral-theory/MertensTailBound.v : is_ppp.
A prime power that is not prime. -/
def is_ppp (d : ℕ) : Bool := is_pp' d && !primeb d

/-- ORACLE (definition): spectral-theory/MertensTailBound.v : lppp.
The proper prime powers in `[1, N]`. -/
def lppp (N : ℕ) : List ℕ := (List.range' 1 N).filter is_ppp

/-- ORACLE (definition): spectral-theory/MertensTailBound.v : ph. `d ↦ (spf d, expo d)`. -/
def ph (d : ℕ) : ℕ × ℕ := (spf d, expo d)

/-- ORACLE (definition): spectral-theory/MertensTailBound.v : hW. -/
noncomputable def hW (N : ℕ) (pk : ℕ × ℕ) : ℝ := gW N pk.1 pk.2

/-! ## List-sum helpers -/

/-- ORACLE: spectral-theory/MertensTailBound.v : Rlsum_app. -/
theorem Rlsum_app (l1 l2 : List ℝ) : Rlsum (l1 ++ l2) = Rlsum l1 + Rlsum l2 := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum, Rlsum_eq_sum, List.sum_append]

/-- ORACLE: spectral-theory/MertensTailBound.v : Rlsum_map_scal. -/
theorem Rlsum_map_scal (c : ℝ) (f : ℕ → ℝ) (l : List ℕ) :
    Rlsum (l.map fun k => c * f k) = c * Rlsum (l.map f) := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum, List.sum_map_mul_left]

/-! ## Geometric bound -/

/-- ORACLE: spectral-theory/MertensTailBound.v : geom_seq_eq.
`Σ_{k=2}^{n+1} x^k = Σ_{k=0}^{n+1} x^k − 1 − x`. -/
theorem geom_seq_eq (x : ℝ) (n : ℕ) :
    Rlsum ((List.range' 2 n).map fun k => x ^ k) = sum_f_R0 (fun k => x ^ k) (n + 1) - 1 - x := by
  induction n with
  | zero => simp [Rlsum, sum_f_R0]
  | succ n ih =>
    rw [List.range'_concat, List.map_append, Rlsum_app, ih]
    simp only [List.map_cons, List.map_nil, Rlsum_cons, sum_f_R0]
    simp [Rlsum, show 2 + n = n + 1 + 1 by omega]; ring

/-- ORACLE: spectral-theory/MertensTailBound.v : geom_seq_bound. -/
theorem geom_seq_bound (x : ℝ) (n : ℕ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Rlsum ((List.range' 2 n).map fun k => x ^ k) ≤ x ^ 2 / (1 - x) := by
  rw [geom_seq_eq]; exact MertensTailAnalytic.geom_tail_bound x _ hx0 hx1

/-! ## The per-prime bound -/

/-- ORACLE: spectral-theory/MertensTailBound.v : innerW_le.
`innerW N p ≤ log p / (p(p − 1))` for `p ≥ 2`. -/
theorem innerW_le (N p : ℕ) (hp : 2 ≤ p) :
    innerW N p ≤ Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  unfold innerW
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hx0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hx1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  calc Rlsum ((List.range' 2 (N + 1)).map (gW N p))
      ≤ Rlsum ((List.range' 2 (N + 1)).map fun k => Real.log p * ((p : ℝ)⁻¹) ^ k) := by
        refine Rlsum_map_le _ _ _ fun k _ => ?_
        unfold gW
        split_ifs
        · rw [Nat.cast_pow, inv_pow, div_eq_mul_inv]
        · positivity
    _ = Real.log p * Rlsum ((List.range' 2 (N + 1)).map fun k => ((p : ℝ)⁻¹) ^ k) :=
        Rlsum_map_scal _ _ _
    _ ≤ Real.log p * (((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (geom_seq_bound _ _ hx0 hx1) hlp
    _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp

/-- Beyond Rocq: `innerW N p` is a partial sum of `Σ_{k≥2} log p/p^k = log p/(p(p−1))`. -/
theorem innerW_hasSum (p : ℕ) (hp : 2 ≤ p) :
    HasSum (fun k : ℕ => Real.log p / (p : ℝ) ^ (k + 2))
      (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) :=
  MertensTailAnalytic.log_div_pow_tail_hasSum p hp

/-! ## Proper prime powers -/

/-- `is_ppp d ↔ d` is a prime power and not prime. -/
theorem is_ppp_iff (d : ℕ) : is_ppp d = true ↔ IsPrimePow d ∧ ¬ d.Prime := by
  simp [is_ppp, is_pp'_iff, primeb]

/-- ORACLE: spectral-theory/MertensTailBound.v : lppp_props. -/
theorem lppp_props (N d : ℕ) (hd : d ∈ lppp N) :
    2 ≤ d ∧ d ≤ N ∧ is_pow d (spf d) d = true ∧ primeb d = false := by
  simp only [lppp, List.mem_filter, List.mem_range'_1, is_ppp, is_pp', Bool.and_eq_true,
    decide_eq_true_iff, Bool.not_eq_true'] at hd
  exact ⟨hd.2.1.1, by omega, hd.2.1.2, hd.2.2⟩

/-- ORACLE: spectral-theory/MertensTailBound.v : prime_is_pp'. A prime is a prime power. -/
theorem prime_is_pp' (d : ℕ) (h : primeb d = true) : is_pp' d = true := by
  rw [is_pp'_iff]
  exact (Nat.prime_iff.1 (by simpa [primeb] using h)).isPrimePow

/-- ORACLE: spectral-theory/MertensTailBound.v : wterm_eq_gW.
On a proper prime power `d ≤ N`, `(Λ(d) − [d prime] log d)/d = hW N (spf d, expo d)`. -/
theorem wterm_eq_gW (N d : ℕ) (hd : d ∈ lppp N) :
    (Lam d - tterm d) / d = hW N (ph d) := by
  obtain ⟨hd2, hdN, hpow, hnp⟩ := lppp_props N d hd
  have hpe := expo_correct d hd2 hpow
  have hLam : Lam d = Real.log (spf d) := by simp [Lam, hpow]
  have htt : tterm d = 0 := by simp [tterm, hnp]
  simp only [hW, ph, gW]
  rw [hpe, if_pos hdN, hLam, htt, sub_zero]

/-- On proper prime powers the summand is `Λ(d)/d`. -/
theorem wterm_eq_vonMangoldt (N d : ℕ) (hd : d ∈ lppp N) : hW N (ph d) = Λ d / d := by
  rw [← wterm_eq_gW N d hd, Lam_eq_vonMangoldt]
  simp [tterm, (lppp_props N d hd).2.2.2]

/-- ORACLE: spectral-theory/MertensTailBound.v : wterm_zero_off.
Off the proper prime powers the summand vanishes. -/
theorem wterm_zero_off (N d : ℕ) (hin : d ∈ List.range' 1 N) (hf : is_ppp d = false) :
    (Lam d - tterm d) / d = 0 := by
  rw [List.mem_range'_1] at hin
  have hLt : Lam d = tterm d := by
    simp only [is_ppp, Bool.and_eq_false_iff, Bool.not_eq_false'] at hf
    rcases hf with hpp | hpr
    · have hnpb : primeb d = false := by
        cases h : primeb d
        · rfl
        · rw [prime_is_pp' d h] at hpp; exact absurd hpp (by simp)
      rw [Lam_zero_off d hin.1 hpp]; simp [tterm, hnpb]
    · have hnp := (primeb_true_iff d).1 hpr
      rw [Ell2Primes.Lam_prime d hnp]; simp [tterm, hpr]
  rw [hLt, sub_self, zero_div]

/-! ## Main theorem -/

/-- ORACLE: spectral-theory/MertensTailBound.v : HigherPPTailBounded_proof.
The higher-prime-power tail is bounded (by `8`): Rocq's deferred hypothesis holds. -/
theorem HigherPPTailBounded_proof : MertensPrime.HigherPPTailBounded :=
  ⟨8, fun N _ => MertensPrime.ppTail_le_eight N⟩

/-- ORACLE: spectral-theory/MertensTailBound.v : mertens_first_prime.
Mertens' first theorem for primes, unconditional: `|Σ_{p ≤ N} log p/p − log N| ≤ C`. -/
theorem mertens_first_prime :
    ∃ C : ℝ, ∀ N, 1 ≤ N → |MertensPrime.mprime N - Real.log N| ≤ C :=
  MertensPrime.mertens_prime_of_tail HigherPPTailBounded_proof

/-- The explicit constant: `C = 2 log 2 + 2 + 8`, for every `N`, as a sum over primes. -/
theorem mertens_first_prime_explicit (N : ℕ) :
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p / p - Real.log N|
      ≤ 2 * Real.log 2 + 2 + 8 :=
  MertensPrime.mertens_prime_sum N

end TDLean.Spectral.MertensTailBound
