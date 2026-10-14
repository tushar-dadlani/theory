/-
  TDLean.Spectral.ImproperIntegral

  ORACLE: spectral-theory/ImproperIntegral.v

  WHAT THE ROCQ FILE PROVES (over the constructive `CReal`, axiom-free there).
  * The engine (section `CRealSeries`): for reals `cell m` with `|cell m| ≤ Bd m` (`Bd : ℕ → ℚ`)
    and a tail modulus for `Bd` (`Σ_{i ≤ k < j} Bd k ≤ 1/p` beyond `N p`), the partial sums
    `psum n = Σ_{k<n} cell k` satisfy `|psum (i+d) - psum i| ≤ Σ_{i ≤ k < i+d} Bd k`
    (`psum_diff_bound`), are Cauchy at rate `1/p` (`psum_cauchy`), and converge to
    `series_limit` (`series_limit_spec`).
  * The instantiation (section `Improper`): for `L`-Lipschitz `f : ℚ → ℚ`, the shifted
    integrands `shift m t = f (m + t)` are `L`-Lipschitz (`shift_lip`); the unit-cell
    integrals `cell m = cintegral (shift m)` (the `[0,1]` integral of `CIntegral`) obey
    `|cell m| ≤ Bd m` whenever `|f| ≤ Bd m` on `[m, m+1) ∩ ℚ` (`cell_bound`); and
    `improper_integral` is the limit of their partial sums (`improper_integral_spec`).
  * Plus `CReal_abs0_le` (`|0| ≤ c` for `c ≥ 0`). All 7 results ported.

  MATHLIB IDENTIFICATIONS.
  * Under the hypotheses, `cell` is summable and `series_limit cell = ∑' m, cell m`
    (`series_limit_hasSum`, `series_limit_eq_tsum`); `Bd` is summable (`Bd_summable`).
  * **`improper_integral f = ∫ x in Ioi 0, F x`** for every Lipschitz `F : ℝ → ℝ` extending
    `f`, and `F` is Lebesgue integrable on `(0, ∞)` (`improper_integral_eq_integral_Ioi`);
    such an `F` exists (headline `improper_integral_eq_integral_Ioi'`, via McShane,
    `CIntegral.exists_lipschitz_extension`). On the way: `cell m = ∫ x in m..m+1, F x`
    (`cell_eq_integral`), `psum cell n = ∫ x in 0..n, F x` (`psum_cell_eq_integral`), and
    `|F| ≤ Bd m` on all of `[m, m+1]` by density (`abs_le_Bd_of_mem_Icc`).

  TRANSCRIPTION. `CReal` ↦ `ℝ`; `seq i d` ↦ `List.range' i d`; `psum` is a `Finset.range`
  sum (Rocq's recursion `psum (S k) = psum k + cell k` is `sum_range_succ`). Rocq's
  `series_limit` / `improper_integral` take the bound and modulus as arguments and are
  `projT1` of `CRealComplete`; here they are `limUnder` of the partial sums (the value does
  not depend on the proofs), and every spec carries the hypotheses.

  FINDINGS. All 7 statements are true and correctly stated; nothing vacuous. The header's
  "∫_ℝ f = ∫₀^∞ f + ∫₀^∞ f∘neg" and the Gaussian are context, not proved (neither here).
  The construction is not a new integral: under its hypotheses it is the Lebesgue integral
  over `(0, ∞)` of the Lipschitz extension, which is absolutely integrable there.
  AXIOMS (LEDGER §2): the Rocq file is closed under the global context and returns the limit
  as constructive data; the Lean counterparts are tier L1 — strictly weaker on axioms.
-/
import TDLean.Spectral.CIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace TDLean.Spectral.ImproperIntegral

open TDLean.Spectral.PrimonGas TDLean.Spectral.CIntegral Filter Topology Finset
open MeasureTheory Set

/-- ORACLE: spectral-theory/ImproperIntegral.v : CReal_abs0_le. -/
theorem CReal_abs0_le (c : ℚ) (hc : 0 ≤ c) : |((0 : ℚ) : ℝ)| ≤ (c : ℝ) := by
  simp only [Rat.cast_zero, abs_zero]; exact_mod_cast hc

/-- `qsum` over `seq i d` is a `Finset.range` sum. -/
theorem qsum_range' (B : ℕ → ℚ) (i d : ℕ) :
    qsum ((List.range' i d).map B) = ∑ k ∈ range d, B (i + k) := by
  induction d with
  | zero => simp [qsum]
  | succ d ih =>
    rw [List.range'_concat, List.map_append, qsum_app, ih, sum_range_succ]
    simp [qsum]

/-! ## The engine: a summable series of reals converges -/

section CRealSeries

variable (cell : ℕ → ℝ) (Bd : ℕ → ℚ)

/-- ORACLE: spectral-theory/ImproperIntegral.v : psum. Partial sums `Σ_{k<n} cell k`. -/
noncomputable def psum (n : ℕ) : ℝ := ∑ k ∈ range n, cell k

/-- The tail-summability modulus of the Rocq section (`Htail`). -/
def Tail : Prop :=
  ∀ p : ℕ+, ∃ N : ℕ, ∀ i j, N ≤ i → i ≤ j → qsum ((List.range' i (j - i)).map Bd) ≤ 1 / (p : ℚ)

variable {cell Bd}

/-- ORACLE: spectral-theory/ImproperIntegral.v : psum_diff_bound. -/
theorem psum_diff_bound (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (d i : ℕ) :
    |psum cell (i + d) - psum cell i| ≤ ((qsum ((List.range' i d).map Bd) : ℚ) : ℝ) := by
  rw [psum, psum, sum_range_add, add_sub_cancel_left, qsum_range', Rat.cast_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => Hcell _)

/-- ORACLE: spectral-theory/ImproperIntegral.v : psum_cauchy. -/
theorem psum_cauchy (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) (p : ℕ+) :
    ∃ n : ℕ, ∀ i j, n ≤ i → n ≤ j → |psum cell i - psum cell j| ≤ 1 / (p : ℝ) := by
  obtain ⟨N, hN⟩ := Htail p
  have key : ∀ i j, N ≤ i → i ≤ j → |psum cell i - psum cell j| ≤ 1 / (p : ℝ) := by
    intro i j hi hij
    rw [abs_sub_comm]
    have h1 := psum_diff_bound Hcell (j - i) i
    rw [Nat.add_sub_cancel' hij] at h1
    have h2 : ((qsum ((List.range' i (j - i)).map Bd) : ℚ) : ℝ) ≤ ((1 / (p : ℚ) : ℚ) : ℝ) :=
      by exact_mod_cast hN i j hi hij
    push_cast at h2
    linarith
  refine ⟨N, fun i j hi hj => ?_⟩
  rcases le_total i j with h | h
  · exact key i j hi h
  · rw [abs_sub_comm]; exact key j i hj h

theorem Bd_nonneg (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (m : ℕ) : (0 : ℝ) ≤ Bd m :=
  (abs_nonneg _).trans (Hcell m)

/-- The bound sequence is summable. -/
theorem Bd_summable (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) :
    Summable fun m => ((Bd m : ℚ) : ℝ) := by
  obtain ⟨N, hN⟩ := Htail 1
  refine summable_of_sum_range_le (c := ∑ k ∈ range N, (Bd k : ℝ) + 1) (Bd_nonneg Hcell)
    fun n => ?_
  rcases le_total n N with h | h
  · have := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h)
      (fun k _ _ => Bd_nonneg Hcell k) (f := fun k => (Bd k : ℝ))
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_add]
    have h1 := hN N (N + d) le_rfl (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left, qsum_range'] at h1
    have h2 : ((∑ k ∈ range d, Bd (N + k) : ℚ) : ℝ) ≤ ((1 / ((1 : ℕ+) : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    linarith

theorem cell_summable (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) :
    Summable cell :=
  Summable.of_norm_bounded (Bd_summable Hcell Htail) fun m => by
    rw [Real.norm_eq_abs]; exact Hcell m

variable (cell) in
/-- ORACLE: spectral-theory/ImproperIntegral.v : series_limit. The limit of the partial sums
(Rocq: `projT1 (CRealComplete psum psum_cauchy)`). -/
noncomputable def series_limit : ℝ := limUnder atTop (psum cell)

theorem psum_tendsto (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) :
    Tendsto (psum cell) atTop (𝓝 (∑' m, cell m)) :=
  (cell_summable Hcell Htail).hasSum.tendsto_sum_nat

/-- `series_limit` is mathlib's `tsum`. -/
theorem series_limit_eq_tsum (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) :
    series_limit cell = ∑' m, cell m :=
  (psum_tendsto Hcell Htail).limUnder_eq

theorem series_limit_hasSum (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) :
    HasSum cell (series_limit cell) := by
  rw [series_limit_eq_tsum Hcell Htail]; exact (cell_summable Hcell Htail).hasSum

theorem psum_tendsto_series_limit (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) :
    Tendsto (psum cell) atTop (𝓝 (series_limit cell)) := by
  rw [series_limit_eq_tsum Hcell Htail]; exact psum_tendsto Hcell Htail

/-- ORACLE: spectral-theory/ImproperIntegral.v : series_limit_spec. -/
theorem series_limit_spec (Hcell : ∀ m, |cell m| ≤ (Bd m : ℝ)) (Htail : Tail Bd) (p : ℕ+) :
    ∃ n : ℕ, ∀ i, n ≤ i → |psum cell i - series_limit cell| ≤ 1 / (p : ℝ) := by
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (psum_tendsto_series_limit Hcell Htail) (1 / (p : ℝ))
    (by positivity)
  exact ⟨n, fun i hi => by have := hn i hi; rw [Real.dist_eq] at this; exact this.le⟩

end CRealSeries

/-! ## The instantiation: `∫₀^∞ f` for a decaying Lipschitz `f` -/

section Improper

variable (f : ℚ → ℚ) {L : ℕ}

/-- ORACLE: spectral-theory/ImproperIntegral.v : shift. `f` on `[m, m+1]` pulled back to
`[0, 1]`. -/
def shift (m : ℕ) (t : ℚ) : ℚ := f ((m : ℚ) + t)

/-- ORACLE: spectral-theory/ImproperIntegral.v : shift_lip. -/
theorem shift_lip (Hlip : Lip f L) (m : ℕ) : Lip (shift f m) L := fun x y => by
  have := Hlip ((m : ℚ) + x) ((m : ℚ) + y)
  rwa [add_sub_add_left_eq_sub] at this

/-- ORACLE: spectral-theory/ImproperIntegral.v : cell. The unit-cell integral
`∫_m^{m+1} f`, as `CIntegral.cintegral` of the shifted integrand. -/
noncomputable def cell (m : ℕ) : ℝ := cintegral (shift f m)

variable {f}

/-- ORACLE: spectral-theory/ImproperIntegral.v : cell_bound. -/
theorem cell_bound (Hlip : Lip f L) (Bd : ℕ → ℚ)
    (Hbd : ∀ m t, 0 ≤ t → t < 1 → |shift f m t| ≤ Bd m) (m : ℕ) :
    |cell f m| ≤ (Bd m : ℝ) :=
  cintegral_abs_le (shift_lip f Hlip m) (Bd m) (Hbd m)

variable (f) in
/-- ORACLE: spectral-theory/ImproperIntegral.v : improper_integral. `∫₀^∞ f` as the limit of
the partial sums of the cells. -/
noncomputable def improper_integral : ℝ := series_limit (cell f)

/-- ORACLE: spectral-theory/ImproperIntegral.v : improper_integral_spec. -/
theorem improper_integral_spec (Hlip : Lip f L) (Bd : ℕ → ℚ)
    (Hbd : ∀ m t, 0 ≤ t → t < 1 → |shift f m t| ≤ Bd m) (Htail : Tail Bd) (p : ℕ+) :
    ∃ n : ℕ, ∀ i, n ≤ i → |psum (cell f) i - improper_integral f| ≤ 1 / (p : ℝ) :=
  series_limit_spec (cell_bound Hlip Bd Hbd) Htail p

/-! ### Identification with the Lebesgue integral over `(0, ∞)` -/

section Extension

variable {F : ℝ → ℝ} {K : NNReal} (hF : LipschitzWith K F)
  (hfF : ∀ q : ℚ, ((f q : ℚ) : ℝ) = F q)
include hF hfF

/-- A unit cell is the interval integral of the extension over `[m, m+1]`. -/
theorem cell_eq_integral (m : ℕ) : cell f m = ∫ x in (m : ℝ)..m + 1, F x := by
  have hG : LipschitzWith K (fun x => F (m + x)) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      have := hF.dist_le_mul (m + x) (m + y)
      rwa [dist_add_left] at this
  have hfG : ∀ q : ℚ, ((shift f m q : ℚ) : ℝ) = F (m + q) := fun q => by
    rw [shift, hfF]; push_cast; rfl
  rw [cell, cintegral_eq_integral (f := shift f m) (fun x => F (m + x)) K hG hfG,
    intervalIntegral.integral_comp_add_left (fun x => F x) (m : ℝ)]
  simp

/-- The partial sums of the cells are `∫ x in 0..n, F x`. -/
theorem psum_cell_eq_integral (n : ℕ) : psum (cell f) n = ∫ x in (0 : ℝ)..n, F x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F)
    (a := fun k : ℕ => (k : ℝ)) (n := n) fun k _ => hF.continuous.intervalIntegrable _ _
  simp only [Nat.cast_zero, Nat.cast_succ] at h
  rw [psum, ← h]
  exact sum_congr rfl fun m _ => cell_eq_integral hF hfF m

/-- The cell bound on rationals extends to all of `[m, m+1]` by density and continuity. -/
theorem abs_le_Bd_of_mem_Icc (Bd : ℕ → ℚ)
    (Hbd : ∀ m t, 0 ≤ t → t < 1 → |shift f m t| ≤ Bd m) (m : ℕ) (x : ℝ)
    (hx : x ∈ Icc (m : ℝ) (m + 1)) : |F x| ≤ (Bd m : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (K + 1) with hδ
  have hK : (0 : ℝ) ≤ K := K.2
  have hδ0 : 0 < δ := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show max (m : ℝ) (x - δ) < min (x + δ) (m + 1) by
      simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2])
  simp only [max_lt_iff, lt_min_iff] at hq1 hq2
  have hb := Hbd m (q - m) (by
    have : ((m : ℚ) : ℝ) < q := by push_cast; exact hq1.1
    have := Rat.cast_lt.1 this; linarith) (by
    have : (q : ℝ) < ((m + 1 : ℚ) : ℝ) := by push_cast; exact hq2.2
    have := Rat.cast_lt.1 this; linarith)
  rw [shift, add_sub_cancel] at hb
  have hFq : |F q| ≤ (Bd m : ℝ) := by
    rw [← hfF, ← Rat.cast_abs]; exact_mod_cast hb
  have hd := hF.dist_le_mul x q
  rw [Real.dist_eq, Real.dist_eq] at hd
  have hxq : |x - q| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hKδ : (K : ℝ) * δ ≤ ε := by
    rw [hδ, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc |F x| ≤ |F q| + |F x - F q| := by
        have := abs_add_le (F q) (F x - F q); simp only [add_sub_cancel] at this; linarith
    _ ≤ Bd m + K * δ := add_le_add hFq (hd.trans (mul_le_mul_of_nonneg_left hxq hK))
    _ ≤ Bd m + ε := by linarith

/-- **mathlib identification.** For every Lipschitz extension `F` of `f`, `F` is integrable on
`(0, ∞)` and the Rocq improper integral is `∫ x in Ioi 0, F x`. -/
theorem improper_integral_eq_integral_Ioi (Hlip : Lip f L) (Bd : ℕ → ℚ)
    (Hbd : ∀ m t, 0 ≤ t → t < 1 → |shift f m t| ≤ Bd m) (Htail : Tail Bd) :
    IntegrableOn F (Ioi 0) ∧ improper_integral f = ∫ x in Ioi (0 : ℝ), F x := by
  have Hcell := cell_bound Hlip Bd Hbd
  have hS := Bd_summable Hcell Htail
  have hint : IntegrableOn F (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∑' m, (Bd m : ℝ)) 0
      (fun n : ℕ => (hF.continuous.integrableOn_Icc (a := 0) (b := (n : ℝ))).mono_set
        Ioc_subset_Icc_self) tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => ?_)
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x => ‖F x‖) (a := fun k : ℕ => (k : ℝ)) (n := n)
      fun k _ => hF.continuous.norm.intervalIntegrable _ _
    simp only [Nat.cast_zero, Nat.cast_succ] at h
    rw [← h]
    refine (sum_le_sum fun m _ => ?_).trans
      (hS.sum_le_tsum _ fun m _ => Bd_nonneg Hcell m)
    calc ∫ x in (m : ℝ)..m + 1, ‖F x‖ ≤ ∫ _x in (m : ℝ)..m + 1, (Bd m : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hF.continuous.norm.intervalIntegrable _ _) intervalIntegrable_const
            fun x hx => by
              rw [Real.norm_eq_abs]; exact abs_le_Bd_of_mem_Icc hF hfF Bd Hbd m x hx
      _ = Bd m := by simp
  refine ⟨hint, tendsto_nhds_unique (psum_tendsto_series_limit Hcell Htail) ?_⟩
  have := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_natCast_atTop_atTop
  exact this.congr fun n => (psum_cell_eq_integral hF hfF n).symm

end Extension

/-- **Headline.** Under the Rocq hypotheses, `f` has an `L`-Lipschitz extension `F : ℝ → ℝ`,
integrable on `(0, ∞)`, and the Rocq improper integral is `∫ x in Ioi 0, F x`. -/
theorem improper_integral_eq_integral_Ioi' (Hlip : Lip f L) (Bd : ℕ → ℚ)
    (Hbd : ∀ m t, 0 ≤ t → t < 1 → |shift f m t| ≤ Bd m) (Htail : Tail Bd) :
    ∃ F : ℝ → ℝ, LipschitzWith (L : NNReal) F ∧ (∀ q : ℚ, ((f q : ℚ) : ℝ) = F q) ∧
      IntegrableOn F (Ioi 0) ∧ improper_integral f = ∫ x in Ioi (0 : ℝ), F x := by
  obtain ⟨F, hF, hfF⟩ := exists_lipschitz_extension Hlip
  exact ⟨F, hF, hfF, improper_integral_eq_integral_Ioi hF hfF Hlip Bd Hbd Htail⟩

end Improper

end TDLean.Spectral.ImproperIntegral
