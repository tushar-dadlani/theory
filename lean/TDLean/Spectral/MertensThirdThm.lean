/-
  TDLean.Spectral.MertensThirdThm

  ORACLE: spectral-theory/MertensThirdThm.v

  WHAT IS PROVED. All twelve Rocq results and the two definitions.
  `logProd N = Σ_{p≤N} log(1 − 1/p)` and `Rrem N = Σ_{p≤N} r_p`, `r_p = −log(1 − 1/p) − 1/p`
  (sums over primes through `ChebyshevPrime.iterm`).
  * `rterm_bracket`: `0 ≤ r_d ≤ 1/(d(d−1))` for `d ≥ 2` (from `HarmonicSum.harm_step`);
  * `Rrem_bound`: `0 ≤ Rrem N ≤ 1`; `logProd_decomp`: `logProd = −primeRecip − Rrem`;
  * **`mertens_third`** (qualitative, log form): `∃ C, ∀ N ≥ 2, |logProd N + log log N| ≤ C`,
    from `MertensSecondThm.mertens_second`;
  * `Rrem_growing`, `Rrem_ub`, `cv_le_ub'`, **`P2_exists`**: `Rrem` converges to some
    `P2 ∈ [0, 1]`.
  Rocq `Un_cv` is stated as `Tendsto … atTop (𝓝 _)` (`CoqReals.Un_cv_iff`), `Un_growing` as
  `∀ n, Rrem n ≤ Rrem (n+1)` (and `Monotone`), `has_ub` as `BddAbove (Set.range Rrem)`.
  Rocq's `{P2 | …}` becomes `∃ P2, …`, with the witness named: `P2 = Σ' d, r_{d+1}`.

  BEYOND ROCQ.
  * `Rrem_bound_sharp`: `Rrem N ≤ 1 − 1/N` for `N ≥ 1` (the telescoping bound).
  * `logProd_eq`, `prod_eq_exp_logProd`: `exp (logProd N) = ∏_{p≤N prime} (1 − 1/p)`.
  * **Mertens' third theorem with a limit** (`mertens_third_converges`): there is `c > 0` with
    `(∏_{p≤N} (1 − 1/p)) · log N → c`, from `MertensSecondThm.mertens_second_converges` and
    `P2_tendsto`; `c = exp (−M − P2)` with `M` the Mertens constant. The identification
    `c = e^{−γ}` (`M + P2 = γ`) is NOT proved, in Rocq or here.

  FINDINGS. All true as stated, none vacuous. `Rrem_bound`'s `N ≥ 2` is unnecessary
  (`Rrem_le1` for every `N`). Rocq's `ln` and `Real.log` agree on every argument used: the
  only non-positive one, `1 − 1/1 = 0`, is multiplied by `iterm 1 = 0`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MertensSecondThm

namespace TDLean.Spectral.MertensThirdThm

open Finset Filter Topology
open TDLean.Spectral.ChebyshevBound (Rsum Rsum_ext Rsum_le Rsum_nonneg Rsum_one_eq)
open TDLean.Spectral.ChebyshevPrime (iterm)
open TDLean.Spectral.PrimePowerReindex (primeb)
open TDLean.Spectral.MertensPrime (primeRecip)
open TDLean.Spectral.MertensVonMangoldt (Rsum_succ)
open TDLean.Spectral.MertensSecondThm (Rsum_plus Rsum_opp mertens_second)

/-- The summand of `Rrem`: `iterm d · (−log(1 − 1/d) − 1/d)`. -/
noncomputable def rt (d : ℕ) : ℝ := iterm d * (-Real.log (1 - ((d : ℝ))⁻¹) - ((d : ℝ))⁻¹)

/-- ORACLE (definition): spectral-theory/MertensThirdThm.v : logProd.
`Σ_{p≤N} log(1 − 1/p)`. -/
noncomputable def logProd (N : ℕ) : ℝ := Rsum (fun d => iterm d * Real.log (1 - ((d : ℝ))⁻¹)) 1 N

/-- ORACLE (definition): spectral-theory/MertensThirdThm.v : Rrem.
`Σ_{p≤N} (−log(1 − 1/p) − 1/p)`. -/
noncomputable def Rrem (N : ℕ) : ℝ := Rsum rt 1 N

/-- ORACLE: spectral-theory/MertensThirdThm.v : ln_div. -/
theorem ln_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) = Real.log a - Real.log b :=
  Real.log_div ha.ne' hb.ne'

/-- ORACLE: spectral-theory/MertensThirdThm.v : INR_pred. -/
theorem INR_pred (d : ℕ) (hd : 1 ≤ d) : ((d - 1 : ℕ) : ℝ) = d - 1 := by
  rw [Nat.cast_sub hd, Nat.cast_one]

/-- ORACLE: spectral-theory/MertensThirdThm.v : rterm_bracket.
`0 ≤ −log(1 − 1/d) − 1/d ≤ 1/(d(d − 1))` for `d ≥ 2`. -/
theorem rterm_bracket (d : ℕ) (hd : 2 ≤ d) :
    0 ≤ -Real.log (1 - ((d : ℝ))⁻¹) - ((d : ℝ))⁻¹ ∧
      -Real.log (1 - ((d : ℝ))⁻¹) - ((d : ℝ))⁻¹ ≤ ((d : ℝ) * (d - 1))⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hpred := INR_pred d (by omega)
  have hln : -Real.log (1 - ((d : ℝ))⁻¹) = Real.log d - Real.log ((d - 1 : ℕ) : ℝ) := by
    have : 1 - ((d : ℝ))⁻¹ = ((d - 1 : ℕ) : ℝ) / d := by
      rw [hpred]; field_simp
    rw [this, ln_div _ _ hd1 hd0]; ring
  obtain ⟨hlo, hhi⟩ := HarmonicSum.harm_step (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at hlo hhi
  have heq : (((d - 1 : ℕ) : ℝ))⁻¹ - ((d : ℝ))⁻¹ = ((d : ℝ) * (d - 1))⁻¹ := by
    rw [hpred]
    have : (d : ℝ) - 1 ≠ 0 := by rw [← hpred]; exact hd1.ne'
    field_simp; ring
  rw [hln]
  constructor <;> linarith

/-- ORACLE: spectral-theory/MertensThirdThm.v : iterm_nonneg. -/
theorem iterm_nonneg (d : ℕ) : 0 ≤ iterm d := by unfold iterm; split_ifs <;> norm_num

/-- ORACLE: spectral-theory/MertensThirdThm.v : iterm_le1. -/
theorem iterm_le1 (d : ℕ) : iterm d ≤ 1 := by unfold iterm; split_ifs <;> norm_num

theorem iterm_lt2 (d : ℕ) (hd : d < 2) : iterm d = 0 := by
  unfold iterm primeb
  interval_cases d <;> simp [Nat.not_prime_zero, Nat.not_prime_one]

/-- ORACLE: spectral-theory/MertensThirdThm.v : g_nonneg. Every summand of `Rrem` is `≥ 0`. -/
theorem g_nonneg (d : ℕ) : 0 ≤ iterm d * (-Real.log (1 - ((d : ℝ))⁻¹) - ((d : ℝ))⁻¹) := by
  rcases Nat.lt_or_ge d 2 with h | h
  · rw [iterm_lt2 d h, zero_mul]
  · exact mul_nonneg (iterm_nonneg d) (rterm_bracket d h).1

theorem rt_le (d : ℕ) (hd : 2 ≤ d) : rt d ≤ ((d : ℝ) * (d - 1))⁻¹ := by
  have h := rterm_bracket d hd
  unfold rt
  calc _ ≤ 1 * (-Real.log (1 - ((d : ℝ))⁻¹) - ((d : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right (iterm_le1 d) h.1
    _ ≤ _ := by rw [one_mul]; exact h.2

theorem Rrem_zero : Rrem 0 = 0 := rfl

theorem Rrem_one : Rrem 1 = 0 := by
  simp [Rrem, Rsum, rt, iterm_lt2 1 (by norm_num)]

theorem Rrem_nonneg (N : ℕ) : 0 ≤ Rrem N := Rsum_nonneg _ _ _ fun i _ _ => g_nonneg i

/-- Beyond Rocq: the telescoping bound `Rrem N ≤ 1 − 1/N`, `N ≥ 1`. -/
theorem Rrem_bound_sharp (N : ℕ) (hN : 1 ≤ N) : Rrem N ≤ 1 - ((N : ℝ))⁻¹ := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN'
    · rw [Rrem_one]; norm_num
    have ih := ih hN'
    rw [Rrem, Rsum_succ, ← Rrem]
    have h := rt_le (N + 1) (by omega)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN'
    have e : ((((N + 1 : ℕ) : ℝ)) * (((N + 1 : ℕ) : ℝ) - 1))⁻¹
        = ((N : ℝ))⁻¹ - (((N + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp; ring_nf; field_simp
    linarith

/-- ORACLE: spectral-theory/MertensThirdThm.v : Rrem_le1. -/
theorem Rrem_le1 (N : ℕ) : Rrem N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Rrem_zero]; norm_num
  · have := Rrem_bound_sharp N hN
    have : (0 : ℝ) ≤ ((N : ℝ))⁻¹ := by positivity
    linarith

/-- ORACLE: spectral-theory/MertensThirdThm.v : Rrem_bound. `0 ≤ Rrem N ≤ 1`. -/
theorem Rrem_bound (N : ℕ) (_hN : 2 ≤ N) : 0 ≤ Rrem N ∧ Rrem N ≤ 1 :=
  ⟨Rrem_nonneg N, Rrem_le1 N⟩

/-- ORACLE: spectral-theory/MertensThirdThm.v : logProd_decomp. -/
theorem logProd_decomp (N : ℕ) : logProd N = -primeRecip N - Rrem N := by
  unfold logProd Rrem primeRecip
  rw [sub_eq_add_neg, Rsum_opp, Rsum_opp, ← Rsum_plus]
  refine Rsum_ext _ _ _ _ fun i _ _ => ?_
  unfold rt; rw [div_eq_mul_inv]; ring

/-- ORACLE: spectral-theory/MertensThirdThm.v : mertens_third.
**Mertens' third theorem (log form)**: `|Σ_{p≤N} log(1 − 1/p) + log log N| ≤ C`, `N ≥ 2`. -/
theorem mertens_third :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → |logProd N + Real.log (Real.log N)| ≤ C := by
  obtain ⟨C2, H2⟩ := mertens_second
  refine ⟨C2 + 1, fun N hN => ?_⟩
  rw [logProd_decomp]
  have h1 := H2 N hN
  have h2 := Rrem_bound N hN
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- ORACLE: spectral-theory/MertensThirdThm.v : Rrem_growing. (Rocq `Un_growing Rrem`.) -/
theorem Rrem_growing (n : ℕ) : Rrem n ≤ Rrem (n + 1) := by
  have : Rrem (n + 1) = Rrem n + rt (n + 1) := Rsum_succ _ _
  linarith [show 0 ≤ rt (n + 1) from g_nonneg (n + 1)]

theorem Rrem_monotone : Monotone Rrem := monotone_nat_of_le_succ Rrem_growing

/-- ORACLE: spectral-theory/MertensThirdThm.v : Rrem_ub. (Rocq `has_ub Rrem`.) -/
theorem Rrem_ub : BddAbove (Set.range Rrem) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact Rrem_le1 n⟩

/-- ORACLE: spectral-theory/MertensThirdThm.v : cv_le_ub'. -/
theorem cv_le_ub' (u : ℕ → ℝ) (l M : ℝ) (hcv : Tendsto u atTop (𝓝 l)) (hub : ∀ n, u n ≤ M) :
    l ≤ M :=
  le_of_tendsto' hcv hub

/-- The tail constant `P2 = Σ_p (−log(1 − 1/p) − 1/p) = Σ' d, r_{d+1}`. -/
noncomputable def P2 : ℝ := ∑' d, rt (d + 1)

theorem rt_summable : Summable fun d => rt (d + 1) := by
  refine summable_of_sum_range_le (c := 1) (fun d => g_nonneg (d + 1)) fun n => ?_
  have := Rrem_le1 n
  simpa [Rrem, Rsum, add_comm] using this

/-- `Rrem N → P2`. -/
theorem P2_tendsto : Tendsto Rrem atTop (𝓝 P2) := by
  have := rt_summable.hasSum.tendsto_sum_nat
  refine this.congr fun n => ?_
  simp [Rrem, Rsum, add_comm]

/-- ORACLE: spectral-theory/MertensThirdThm.v : P2_exists.
`Rrem` converges to some `P2 ∈ [0, 1]` (witness `P2`, `P2_tendsto`). -/
theorem P2_exists : ∃ P2 : ℝ, Tendsto Rrem atTop (𝓝 P2) ∧ 0 ≤ P2 ∧ P2 ≤ 1 :=
  ⟨P2, P2_tendsto, ge_of_tendsto' P2_tendsto Rrem_nonneg, cv_le_ub' _ _ _ P2_tendsto Rrem_le1⟩

/-! ## Beyond Rocq: the product, and the limit -/

/-- `logProd N = Σ_{p ∈ [1,N] prime} log(1 − 1/p)`. -/
theorem logProd_eq (N : ℕ) :
    logProd N = ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (1 - ((p : ℝ))⁻¹) := by
  rw [logProd, Rsum_one_eq, sum_filter]
  exact sum_congr rfl fun d _ => by unfold iterm primeb; split_ifs <;> simp_all

/-- `∏_{p≤N} (1 − 1/p) = exp (logProd N)`. -/
theorem prod_eq_exp_logProd (N : ℕ) :
    ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - ((p : ℝ))⁻¹) = Real.exp (logProd N) := by
  rw [logProd_eq, Real.exp_sum]
  refine prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
  have : (0 : ℝ) < 1 - ((p : ℝ))⁻¹ := by
    have : ((p : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  rw [Real.exp_log this]

/-- `logProd N + log log N → −M − P2`, `M` the Mertens constant (beyond Rocq). -/
theorem logProd_add_loglog_tendsto :
    ∃ L : ℝ, Tendsto (fun N : ℕ => logProd N + Real.log (Real.log N)) atTop (𝓝 L) := by
  obtain ⟨M, hM⟩ := MertensSecondThm.mertens_second_converges
  refine ⟨-M - P2, (hM.neg.sub P2_tendsto).congr fun N => ?_⟩
  rw [logProd_decomp]; ring

/-- **Mertens' third theorem with a limit** (beyond Rocq): `∃ c > 0`,
`(∏_{p≤N} (1 − 1/p)) · log N → c`. (`c = e^{−γ}` is not proved.) -/
theorem mertens_third_converges :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun N : ℕ =>
      (∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)) * Real.log N) atTop (𝓝 c) := by
  obtain ⟨L, hL⟩ := logProd_add_loglog_tendsto
  refine ⟨Real.exp L, Real.exp_pos L, ?_⟩
  refine ((Real.continuous_exp.tendsto L).comp hL).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  simp only [Function.comp_apply]
  rw [Real.exp_add, Real.exp_log hl, prod_eq_exp_logProd]

end TDLean.Spectral.MertensThirdThm
