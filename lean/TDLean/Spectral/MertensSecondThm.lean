/-
  TDLean.Spectral.MertensSecondThm

  ORACLE: spectral-theory/MertensSecondThm.v

  WHAT IS PROVED. All 22 Rocq results and the 3 definitions (`bb`, `ff`, `Tterm`).
  **Mertens' second theorem, qualitative form** (`mertens_second`):
  `∃ C, ∀ N ≥ 2, |Σ_{p ≤ N} 1/p − log log N| ≤ C`. The route is the Rocq one: the exact Abel
  summation `primeRecip (M+1) = mprime (M+1)·ff (M+1) − Σ_{n=1}^{M} mprime n (ff (n+1) − ff n)`
  (`abel_id`, `primeRecip_abel`) of `mprime N = Σ_{p ≤ N} log p/p` against `ff n = 1/log n`,
  with Mertens' first theorem (`MertensPrime.mertens_prime`) for `mprime` and the
  iterated-log bracket `gll (n+1) ≤ Tterm n ≤ gll n` (`Tterm_bracket`, `D_bound`) for the main
  term. The `Rsum` helpers (`Rsum_plus`, `Rsum_Rabs`, `Rsum_telescope`, `Rsum_peel1`,
  `Rsum_opp`) and the `ff`/`gll` facts are ported one by one.

  BEYOND ROCQ. **Mertens' second theorem with a limit**: `Σ_{p ≤ N} 1/p − log log N`
  CONVERGES (`mertens_second_converges : MertensPrime.MertensSecond`, the target `Prop` that
  `MertensPrime.v` states and never proves). From the exact identity (`primeRecip_key`)
  `primeRecip (K+2) − log log (K+2) = 1 − log log 2 + merr (K+2)·ff (K+2) + Σ_{i<K} t (i+2)`
  (`merr n = mprime n − log n`), the series `Σ t` is absolutely convergent (dominated by two
  telescoping series) and `merr·ff → 0`. Explicit bound (`mertens_second_explicit`):
  `|Σ_{p ≤ N} 1/p − log log N| ≤ 1 + |log log 2| + 2(Kup + 8)/log 2 + 1/(2 log 2)` for `N ≥ 2`.
  `primeRecip_eq`: `primeRecip N = Σ_{p ∈ [1,N] prime} 1/p`.

  TRANSCRIPTION. `Rsum f a k` is `ChebyshevBound.Rsum` (`= Σ_{i<k} f (a+i)`), `ln (INR n)` is
  `Real.log n`, `mprime`, `primeRecip`, `tterm`, `iterm` are the ported ones, `gll`, `Fll`,
  `llstep` are `MertensSecond`'s. Rocq `/ ln 1 = / 0 = 0` matches Lean (`ff 1 = 0`).

  FINDINGS. All true as stated; nothing vacuous. Unlike `MertensSecond.v`, this file does prove
  Mertens' second theorem (the `O(1)` form); the constant is not named in Rocq.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MertensTailBound
import TDLean.Spectral.MertensSecond
import TDLean.Spectral.HarmonicSum

namespace TDLean.Spectral.MertensSecondThm

open Finset Filter Topology
open TDLean.Spectral.ChebyshevBound (Rsum Rsum_split Rsum_ext Rsum_le Rsum_scale Rsum_minus Kup)
open TDLean.Spectral.ChebyshevPrime (tterm iterm)
open TDLean.Spectral.PrimePowerReindex (primeb)
open TDLean.Spectral.MertensPrime (mprime primeRecip)
open TDLean.Spectral.MertensVonMangoldt (Rsum_succ)
open TDLean.Spectral.MertensSecond (gll Fll llstep)

/-- ORACLE (definition): spectral-theory/MertensSecondThm.v : bb. `tterm n / n`. -/
noncomputable def bb (n : ℕ) : ℝ := tterm n / n

/-- ORACLE (definition): spectral-theory/MertensSecondThm.v : ff. `1 / log n`. -/
noncomputable def ff (n : ℕ) : ℝ := (Real.log n)⁻¹

/-- ORACLE: spectral-theory/MertensSecondThm.v : mprime_eq. -/
theorem mprime_eq (N : ℕ) : mprime N = Rsum bb 1 N := rfl

/-- ORACLE: spectral-theory/MertensSecondThm.v : mprime_succ. -/
theorem mprime_succ (N : ℕ) : mprime (N + 1) = mprime N + bb (N + 1) := by
  rw [mprime_eq, mprime_eq, Rsum_succ]

/-- ORACLE: spectral-theory/MertensSecondThm.v : lnINR_pos. -/
theorem lnINR_pos (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

/-- ORACLE: spectral-theory/MertensSecondThm.v : prterm_eq.
The `1/p` summand is `bb · ff` (also at non-primes and at `1`). -/
theorem prterm_eq (n : ℕ) (_hn : 1 ≤ n) : iterm n / n = bb n * ff n := by
  unfold bb ff iterm tterm
  split_ifs with h
  · have hp : n.Prime := by simpa [primeb] using h
    have hl := lnINR_pos n hp.two_le
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  · simp

/-- ORACLE: spectral-theory/MertensSecondThm.v : primeRecip_via_bb. -/
theorem primeRecip_via_bb (N : ℕ) : primeRecip N = Rsum (fun n => bb n * ff n) 1 N :=
  Rsum_ext _ _ _ _ fun i hi _ => prterm_eq i hi

/-- `primeRecip N = Σ_{p ∈ [1,N] prime} 1/p`. -/
theorem primeRecip_eq (N : ℕ) :
    primeRecip N = ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((p : ℝ))⁻¹ := by
  rw [primeRecip, ChebyshevBound.Rsum_one_eq, sum_filter]
  exact sum_congr rfl fun d _ => by unfold iterm primeb; split_ifs <;> simp_all

/-- ORACLE: spectral-theory/MertensSecondThm.v : abel_id. **Abel summation** (exact). -/
theorem abel_id (M : ℕ) :
    Rsum (fun n => bb n * ff n) 1 (M + 1)
      = mprime (M + 1) * ff (M + 1) - Rsum (fun n => mprime n * (ff (n + 1) - ff n)) 1 M := by
  induction M with
  | zero => simp [Rsum, mprime_eq]
  | succ M ih =>
    rw [Rsum_succ, ih, Rsum_succ (fun n => mprime n * (ff (n + 1) - ff n)) M,
      mprime_succ (M + 1)]
    ring

/-- ORACLE: spectral-theory/MertensSecondThm.v : primeRecip_abel. -/
theorem primeRecip_abel (M : ℕ) :
    primeRecip (M + 1)
      = mprime (M + 1) * ff (M + 1) - Rsum (fun n => mprime n * (ff (n + 1) - ff n)) 1 M := by
  rw [primeRecip_via_bb, abel_id]

/-- ORACLE: spectral-theory/MertensSecondThm.v : ff_pos. -/
theorem ff_pos (n : ℕ) (hn : 2 ≤ n) : 0 < ff n := inv_pos.2 (lnINR_pos n hn)

/-- `ff n ≥ 0` for every `n`. -/
theorem ff_nonneg (n : ℕ) : 0 ≤ ff n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [ff]
  · exact (ff_pos n h).le

/-- ORACLE: spectral-theory/MertensSecondThm.v : ff_dec. -/
theorem ff_dec (n : ℕ) (hn : 2 ≤ n) : ff (n + 1) ≤ ff n := by
  unfold ff
  refine inv_anti₀ (lnINR_pos n hn) (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) ?_)
  push_cast; linarith

/-- ORACLE (definition): spectral-theory/MertensSecondThm.v : Tterm.
`(log (n+1) − log n) · ff (n+1)`. -/
noncomputable def Tterm (n : ℕ) : ℝ := (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) * ff (n + 1)

/-- ORACLE: spectral-theory/MertensSecondThm.v : Tterm_bracket. -/
theorem Tterm_bracket (n : ℕ) (hn : 2 ≤ n) : gll (n + 1) ≤ Tterm n ∧ Tterm n ≤ gll n := by
  obtain ⟨hlo, hhi⟩ := HarmonicSum.harm_step n (by omega)
  have hl := lnINR_pos n hn
  have hl1 := lnINR_pos (n + 1) (by omega)
  have hfd := ff_dec n hn
  have hff := ff_pos (n + 1) (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold Tterm gll
  rw [mul_inv, mul_inv]
  constructor
  · exact mul_le_mul_of_nonneg_right hlo hff.le
  · exact mul_le_mul hhi hfd hff.le (inv_pos.2 hn0).le

/-! ## `Rsum` infrastructure -/

/-- ORACLE: spectral-theory/MertensSecondThm.v : Rsum_plus. -/
theorem Rsum_plus (f g : ℕ → ℝ) (a k : ℕ) :
    Rsum (fun n => f n + g n) a k = Rsum f a k + Rsum g a k := by
  simp [Rsum, sum_add_distrib]

/-- ORACLE: spectral-theory/MertensSecondThm.v : Rsum_Rabs. -/
theorem Rsum_Rabs (f : ℕ → ℝ) (a k : ℕ) : |Rsum f a k| ≤ Rsum (fun n => |f n|) a k :=
  abs_sum_le_sum_abs _ _

/-- ORACLE: spectral-theory/MertensSecondThm.v : Rsum_telescope. -/
theorem Rsum_telescope (g : ℕ → ℝ) (a k : ℕ) :
    Rsum (fun n => g n - g (n + 1)) a k = g a - g (a + k) :=
  sum_range_sub' (fun i => g (a + i)) k

/-- ORACLE: spectral-theory/MertensSecondThm.v : Rsum_peel1. -/
theorem Rsum_peel1 (f : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) : Rsum f 1 k = f 1 + Rsum f 2 (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
  rw [Rsum_split, show 1 + j - 1 = j by omega]
  simp [Rsum]

/-- ORACLE: spectral-theory/MertensSecondThm.v : Rsum_opp. -/
theorem Rsum_opp (g : ℕ → ℝ) (a k : ℕ) : -Rsum g a k = Rsum (fun n => -g n) a k := by
  simp [Rsum]

/-! ## Mertens' second theorem -/

/-- ORACLE: spectral-theory/MertensSecondThm.v : ff_le2. -/
theorem ff_le2 (k : ℕ) (hk : 2 ≤ k) : ff k ≤ ff 2 := by
  unfold ff
  refine inv_anti₀ (lnINR_pos 2 le_rfl) (Real.log_le_log (by norm_num) ?_)
  exact_mod_cast hk

/-- ORACLE: spectral-theory/MertensSecondThm.v : D_bound. -/
theorem D_bound (n : ℕ) (hn : 2 ≤ n) :
    |Tterm n - (Fll (n + 1) - Fll n)| ≤ gll n - gll (n + 1) := by
  obtain ⟨h1, h2⟩ := Tterm_bracket n hn
  obtain ⟨h3, h4⟩ := llstep n hn
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- ORACLE: spectral-theory/MertensSecondThm.v : negMC_term. -/
theorem negMC_term (n : ℕ) (hn : 2 ≤ n) :
    -(Real.log n * (ff (n + 1) - ff n)) = Tterm n := by
  have hl := (lnINR_pos n hn).ne'
  have hl1 := (lnINR_pos (n + 1) (by omega)).ne'
  unfold Tterm ff
  field_simp
  ring

/-- ORACLE: spectral-theory/MertensSecondThm.v : gll_nonneg. -/
theorem gll_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ gll n := by
  unfold gll
  exact (inv_pos.2 (mul_pos (by exact_mod_cast (by omega : 0 < n)) (lnINR_pos n hn))).le

/-- The error in Mertens' first theorem, `mprime n − log n` (`|·| ≤ Kup + 8`). -/
noncomputable def merr (n : ℕ) : ℝ := mprime n - Real.log n

/-- The summand of the convergent series. -/
noncomputable def tt (n : ℕ) : ℝ := Tterm n - (Fll (n + 1) - Fll n) - merr n * (ff (n + 1) - ff n)

/-- **The exact identity** behind Mertens' second theorem:
`primeRecip (K+2) − log log (K+2) = 1 − log log 2 + merr (K+2)·ff (K+2) + Σ_{i<K} tt (i+2)`. -/
theorem primeRecip_key (K : ℕ) :
    primeRecip (K + 2) - Fll (K + 2)
      = 1 - Fll 2 + merr (K + 2) * ff (K + 2) + ∑ i ∈ range K, tt (i + 2) := by
  induction K with
  | zero =>
    have h2 : Real.log 2 ≠ 0 := (lnINR_pos 2 le_rfl).ne'
    simp [primeRecip, mprime, merr, ff, Rsum, sum_range_succ, iterm, tterm, primeb,
      Nat.prime_two, Nat.not_prime_one]
    field_simp
    ring_nf
  | succ K ih =>
    have hp := prterm_eq (K + 3) (by omega)
    have hR : primeRecip (K + 3) = primeRecip (K + 2) + iterm (K + 3) / ((K + 3 : ℕ) : ℝ) :=
      Rsum_succ _ (K + 2)
    have hm : mprime (K + 3) = mprime (K + 2) + bb (K + 3) := mprime_succ (K + 2)
    rw [show K + 1 + 2 = K + 2 + 1 by omega, sum_range_succ, show K + 2 + 1 = K + 3 by omega, hR,
      hp]
    unfold tt merr Tterm at *
    simp only [show K + 2 + 1 = K + 3 by omega] at *
    linear_combination ih - ff (K + 3) * hm

/-- The dominating summand `(gll n − gll (n+1)) + C (ff n − ff (n+1))`. -/
theorem abs_tt_le (n : ℕ) (hn : 2 ≤ n) :
    |tt n| ≤ (gll n - gll (n + 1)) + (Kup + 8) * (ff n - ff (n + 1)) := by
  unfold tt
  have h1 := D_bound n hn
  have h2 : |merr n * (ff (n + 1) - ff n)| ≤ (Kup + 8) * (ff n - ff (n + 1)) := by
    rw [abs_mul, abs_of_nonpos (a := ff (n + 1) - ff n) (by linarith [ff_dec n hn]), neg_sub]
    exact mul_le_mul_of_nonneg_right (MertensPrime.mertens_prime n)
      (by linarith [ff_dec n hn])
  calc _ ≤ |Tterm n - (Fll (n + 1) - Fll n)| + |merr n * (ff (n + 1) - ff n)| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- The dominating series has partial sums `≤ gll 2 + C · ff 2`. -/
theorem sum_dom_le (K : ℕ) :
    ∑ i ∈ range K, ((gll (i + 2) - gll (i + 2 + 1)) + (Kup + 8) * (ff (i + 2) - ff (i + 2 + 1)))
      ≤ gll 2 + (Kup + 8) * ff 2 := by
  rw [sum_add_distrib, ← mul_sum]
  have t1 := sum_range_sub' (fun i => gll (i + 2)) K
  have t2 := sum_range_sub' (fun i => ff (i + 2)) K
  simp only [show ∀ i, i + 1 + 2 = i + 2 + 1 from fun i => by omega, zero_add] at t1 t2
  rw [t1, t2]
  have hK : 0 ≤ Kup + 8 := le_trans (abs_nonneg _) (MertensPrime.mertens_prime 0)
  have := gll_nonneg (K + 2) (by omega)
  have := ff_nonneg (K + 2)
  nlinarith

theorem dom_nonneg (i : ℕ) :
    0 ≤ (gll (i + 2) - gll (i + 2 + 1)) + (Kup + 8) * (ff (i + 2) - ff (i + 2 + 1)) :=
  le_trans (abs_nonneg _) (abs_tt_le (i + 2) (by omega))

/-- The bound with the constant `1 + |Fll 2| + 2 C ff 2 + gll 2`, `C = Kup + 8`. -/
theorem mertens_second_bound (N : ℕ) (hN : 2 ≤ N) :
    |primeRecip N - Real.log (Real.log N)| ≤ 1 + |Fll 2| + 2 * ((Kup + 8) * ff 2) + gll 2 := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := ⟨N - 2, by omega⟩
  have key := primeRecip_key K
  have hE : |merr (K + 2) * ff (K + 2)| ≤ (Kup + 8) * ff 2 := by
    rw [abs_mul, abs_of_nonneg (ff_nonneg _)]
    exact mul_le_mul (MertensPrime.mertens_prime _) (ff_le2 _ (by omega)) (ff_nonneg _)
      (le_trans (abs_nonneg _) (MertensPrime.mertens_prime 0))
  have hS : |∑ i ∈ range K, tt (i + 2)| ≤ gll 2 + (Kup + 8) * ff 2 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_tt_le (i + 2) (by omega)).trans
      (sum_dom_le K))
  have h1 : |1 - Fll 2| ≤ 1 + |Fll 2| := by
    have := abs_sub (1 : ℝ) (Fll 2); simpa using this
  change |primeRecip (K + 2) - Fll (K + 2)| ≤ _
  rw [key]
  calc _ ≤ |1 - Fll 2 + merr (K + 2) * ff (K + 2)| + |∑ i ∈ range K, tt (i + 2)| :=
        abs_add_le _ _
    _ ≤ |1 - Fll 2| + |merr (K + 2) * ff (K + 2)| + |∑ i ∈ range K, tt (i + 2)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- ORACLE: spectral-theory/MertensSecondThm.v : mertens_second.
**Mertens' second theorem**: `|Σ_{p ≤ N} 1/p − log log N| ≤ C` for all `N ≥ 2`. -/
theorem mertens_second :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → |primeRecip N - Real.log (Real.log N)| ≤ C :=
  ⟨_, mertens_second_bound⟩

/-- The explicit constant (beyond Rocq), as a sum over primes. -/
theorem mertens_second_explicit (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, ((p : ℝ))⁻¹ - Real.log (Real.log N)|
      ≤ 1 + |Real.log (Real.log 2)| + 2 * ((Kup + 8) / Real.log 2) + (2 * Real.log 2)⁻¹ := by
  have h := mertens_second_bound N hN
  rw [primeRecip_eq] at h
  simpa [Fll, ff, gll, div_eq_mul_inv] using h

/-- **Mertens' second theorem with a limit** (beyond Rocq; proves the `MertensPrime.v`
target): `Σ_{p ≤ N} 1/p − log log N` converges. -/
theorem mertens_second_converges : MertensPrime.MertensSecond := by
  have hsum : Summable fun i => tt (i + 2) := by
    have hdom : Summable fun i : ℕ =>
        (gll (i + 2) - gll (i + 2 + 1)) + (Kup + 8) * (ff (i + 2) - ff (i + 2 + 1)) :=
      summable_of_sum_range_le dom_nonneg sum_dom_le
    exact Summable.of_norm_bounded hdom fun i => by
      rw [Real.norm_eq_abs]; exact abs_tt_le (i + 2) (by omega)
  have hff : Tendsto (fun K : ℕ => ff (K + 2)) atTop (𝓝 0) := by
    have := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact this.comp (tendsto_add_atTop_nat 2)
  have hE : Tendsto (fun K : ℕ => merr (K + 2) * ff (K + 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun K => ?_) (hff.const_mul (Kup + 8) |>.trans (by simp))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ff_nonneg _)]
    exact mul_le_mul_of_nonneg_right (MertensPrime.mertens_prime _) (ff_nonneg _)
  refine ⟨1 - Fll 2 + 0 + ∑' i, tt (i + 2), ?_⟩
  rw [← tendsto_add_atTop_iff_nat 2]
  have := ((tendsto_const_nhds (x := 1 - Fll 2)).add hE).add hsum.hasSum.tendsto_sum_nat
  refine this.congr fun K => ?_
  rw [← primeRecip_key K]
  rfl

end TDLean.Spectral.MertensSecondThm
