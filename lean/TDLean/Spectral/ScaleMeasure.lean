/-
  TDLean.Spectral.ScaleMeasure

  ORACLE: spectral-theory/ScaleMeasure.v

  WHAT IS PROVED. All 6 Rocq results. With `Vrem n = |ψ(n) − n|/n`
  (`SelbergAverage.Vrem`), the indicator `ind_ge c n = [c ≤ Vrem n]` and the weighted count
  `smeas c w a k = Σ_{n ∈ [a, a+k), c ≤ Vrem n} w n` (`smeas_eq_sum`, a `Finset.filter` sum):
  * `smeas_nonneg`, `smeas_le_wsum`, `smeas_thresh_antitone`: elementary order facts for
    `w ≥ 0` on the range;
  * `smeas_markov`: `c · smeas c w a k ≤ Σ_{n∈[a,a+k)} w n Vrem n` (Markov's inequality);
  * `spike_block_pos` / `spike_block_neg`: if `ψ(n₀) − n₀ ≥ a n₀` then `Vrem n ≥ a/2` for
    `n₀ ≤ n ≤ 2(a+1)n₀/(a+2)`; if `ψ(n₀) − n₀ ≤ −a n₀` then `Vrem m ≥ a/2` for
    `2(1−a)n₀/(2−a) ≤ m ≤ n₀`. Both are `RemSpike.Rem_mono_lb` (`ψ` is nondecreasing).

  BEYOND ROCQ.
  * `smeas_eq_sum`: `smeas` as a sum over `(Ico a (a+k)).filter (c ≤ Vrem ·)`.
  * `level_set_finite`: for `c > 0`, `{n | c ≤ Vrem n}` is finite, from the repository's prime
    number theorem (`SelbergAverage.Vrem_tendsto_zero`, Newman's route). Hence
    `smeas_eventually_const`: for `c > 0` the measure stops growing in `k`
    (`smeas c w a k = smeas c w a K` for `k ≥ K`), and `spike_pos_finite` /
    `spike_neg_finite`: for each `a > 0` only finitely many `n₀` carry a spike of height `a`.

  FINDINGS. All six true as stated, none vacuous: the hypotheses of `spike_block_*` are not
  contradictory, but by the PNT they hold for only finitely many `n₀` at each height `a > 0`.
  The header's "the layer with no prior analog" is commentary; the content is Markov's
  inequality and the monotonicity of `ψ`. Nothing about a limsup is proved in the file.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.RemSpike
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.MuLog

namespace TDLean.Spectral.ScaleMeasure

open Finset Filter Topology
open TDLean.Spectral.RealMobius (Rls Rls_scal Rls_eq_finset_sum)
open TDLean.Spectral.MobiusOverD (Rls_le)
open TDLean.Spectral.SelbergEndgame (Rem)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg Vrem_tendsto_zero)
open TDLean.Spectral.RemSpike (Rem_mono_lb Rem_mono_ub_back)

/-- ORACLE (definition): spectral-theory/ScaleMeasure.v : ind_ge. The indicator of
    `{n | c ≤ Vrem n}`. -/
noncomputable def ind_ge (c : ℝ) (n : ℕ) : ℝ := if c ≤ Vrem n then 1 else 0

/-- ORACLE (definition): spectral-theory/ScaleMeasure.v : smeas.
    `Σ_{n ∈ [a, a+k)} w n · [c ≤ Vrem n]`. -/
noncomputable def smeas (c : ℝ) (w : ℕ → ℝ) (a k : ℕ) : ℝ :=
  Rls (List.range' a k) (fun n => w n * ind_ge c n)

/-- `Rls` over `List.range' a k` is the `Finset` sum over `Ico a (a + k)`. -/
theorem Rls_range' (f : ℕ → ℝ) (a k : ℕ) :
    Rls (List.range' a k) f = ∑ n ∈ Ico a (a + k), f n := by
  rw [Rls_eq_finset_sum _ _ List.nodup_range']
  congr 1; ext x; simp only [List.mem_toFinset, List.mem_range', mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x - a, by omega, by omega⟩

/-- `smeas` is the `w`-weight of the level set `{n ∈ [a, a+k) | c ≤ Vrem n}`. -/
theorem smeas_eq_sum (c : ℝ) (w : ℕ → ℝ) (a k : ℕ) :
    smeas c w a k = ∑ n ∈ (Ico a (a + k)).filter (fun n => c ≤ Vrem n), w n := by
  rw [smeas, Rls_range', sum_filter]
  refine sum_congr rfl fun n _ => ?_
  unfold ind_ge; split_ifs <;> simp

/-- ORACLE: spectral-theory/ScaleMeasure.v : smeas_nonneg. -/
theorem smeas_nonneg (c : ℝ) (w : ℕ → ℝ) (a k : ℕ)
    (Hw : ∀ n ∈ List.range' a k, 0 ≤ w n) : 0 ≤ smeas c w a k := by
  rw [← TDLean.Spectral.MuLog.Rls_zero (List.range' a k), smeas]
  refine Rls_le _ _ _ fun n hn => ?_
  unfold ind_ge; split_ifs
  · rw [mul_one]; exact Hw n hn
  · rw [mul_zero]

/-- ORACLE: spectral-theory/ScaleMeasure.v : smeas_le_wsum. -/
theorem smeas_le_wsum (c : ℝ) (w : ℕ → ℝ) (a k : ℕ)
    (Hw : ∀ n ∈ List.range' a k, 0 ≤ w n) : smeas c w a k ≤ Rls (List.range' a k) w := by
  refine Rls_le _ _ _ fun n hn => ?_
  unfold ind_ge; split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact Hw n hn

/-- ORACLE: spectral-theory/ScaleMeasure.v : smeas_thresh_antitone. -/
theorem smeas_thresh_antitone (c1 c2 : ℝ) (w : ℕ → ℝ) (a k : ℕ) (Hc : c1 ≤ c2)
    (Hw : ∀ n ∈ List.range' a k, 0 ≤ w n) : smeas c2 w a k ≤ smeas c1 w a k := by
  refine Rls_le _ _ _ fun n hn => ?_
  unfold ind_ge
  by_cases h2 : c2 ≤ Vrem n
  · rw [if_pos h2, if_pos (Hc.trans h2)]
  · rw [if_neg h2, mul_zero]
    split_ifs
    · rw [mul_one]; exact Hw n hn
    · rw [mul_zero]

/-- ORACLE: spectral-theory/ScaleMeasure.v : smeas_markov.
    Markov's inequality: `c · smeas c w a k ≤ Σ_{n∈[a,a+k)} w n · Vrem n`. -/
theorem smeas_markov (c : ℝ) (w : ℕ → ℝ) (a k : ℕ)
    (Hw : ∀ n ∈ List.range' a k, 0 ≤ w n) :
    c * smeas c w a k ≤ Rls (List.range' a k) (fun n => w n * Vrem n) := by
  rw [smeas, Rls_scal]
  refine Rls_le _ _ _ fun n hn => ?_
  unfold ind_ge; split_ifs with h
  · rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_left h (Hw n hn)
  · rw [mul_zero, mul_zero]; exact mul_nonneg (Hw n hn) (Vrem_nonneg n)

/-- ORACLE: spectral-theory/ScaleMeasure.v : spike_block_pos.
    A spike `ψ(n₀) − n₀ ≥ a n₀` forces `Vrem n ≥ a/2` for `n₀ ≤ n ≤ 2(a+1)n₀/(a+2)`. -/
theorem spike_block_pos (n0 n : ℕ) (a : ℝ) (Ha : 0 < a) (Hn0 : 1 ≤ n0)
    (Hspike : a * n0 ≤ Rem n0) (Hle : n0 ≤ n) (Hblock : (a + 2) * n ≤ 2 * (a + 1) * n0) :
    a / 2 ≤ Vrem n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 := Rem_mono_lb n0 n Hle
  have hRn : a / 2 * n ≤ Rem n := by nlinarith
  have hRpos : 0 ≤ Rem n := le_trans (by positivity) hRn
  rw [Vrem, abs_of_nonneg hRpos, le_div_iff₀ hnR]
  exact hRn

/-- ORACLE: spectral-theory/ScaleMeasure.v : spike_block_neg.
    A dip `ψ(n₀) − n₀ ≤ −a n₀` forces `Vrem m ≥ a/2` for `2(1−a)n₀/(2−a) ≤ m ≤ n₀`. -/
theorem spike_block_neg (n0 m : ℕ) (a : ℝ) (Ha : 0 < a) (Hm : 1 ≤ m)
    (Hspike : Rem n0 ≤ -a * n0) (Hle : m ≤ n0) (Hblock : 2 * (1 - a) * n0 ≤ (2 - a) * m) :
    a / 2 ≤ Vrem m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h2 := Rem_mono_ub_back m n0 Hle
  have hRm : Rem m ≤ -(a / 2) * m := by nlinarith
  have hRneg : Rem m ≤ 0 := hRm.trans (by nlinarith)
  rw [Vrem, abs_of_nonpos hRneg, le_div_iff₀ hmR]
  linarith

/-! ## Beyond Rocq: by the PNT the level sets are finite -/

/-- For `c > 0`, `{n | c ≤ Vrem n}` is finite (prime number theorem, Newman's route). -/
theorem level_set_finite (c : ℝ) (hc : 0 < c) : {n : ℕ | c ≤ Vrem n}.Finite := by
  have hev : ∀ᶠ n in atTop, Vrem n < c := Vrem_tendsto_zero.eventually (gt_mem_nhds hc)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  by_contra h
  exact absurd (hN n (not_lt.1 h)) (not_lt.2 hn)

/-- For `c > 0` the measure stops growing: `smeas c w a k` is eventually constant in `k`. -/
theorem smeas_eventually_const (c : ℝ) (hc : 0 < c) (w : ℕ → ℝ) (a : ℕ) :
    ∃ K, ∀ k, K ≤ k → smeas c w a k = smeas c w a K := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Vrem_tendsto_zero.eventually (gt_mem_nhds hc))
  refine ⟨N, fun k hk => ?_⟩
  rw [smeas_eq_sum, smeas_eq_sum]
  congr 1; ext n
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    by_contra h; exact absurd (hN n (by omega)) (not_lt.2 h3)
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

/-- For each height `a > 0`, only finitely many `n₀` have `ψ(n₀) − n₀ ≥ a n₀`. -/
theorem spike_pos_finite (a : ℝ) (Ha : 0 < a) : {n0 : ℕ | a * n0 ≤ Rem n0 ∧ 1 ≤ n0}.Finite := by
  refine (level_set_finite a Ha).subset fun n ⟨h, h1⟩ => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change a ≤ Vrem n
  rw [Vrem, le_div_iff₀ hn]; exact h.trans (le_abs_self _)

/-- For each height `a > 0`, only finitely many `n₀` have `ψ(n₀) − n₀ ≤ −a n₀`. -/
theorem spike_neg_finite (a : ℝ) (Ha : 0 < a) : {n0 : ℕ | Rem n0 ≤ -a * n0 ∧ 1 ≤ n0}.Finite := by
  refine (level_set_finite a Ha).subset fun n ⟨h, h1⟩ => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change a ≤ Vrem n
  rw [Vrem, le_div_iff₀ hn]; linarith [neg_abs_le (Rem n)]

end TDLean.Spectral.ScaleMeasure
