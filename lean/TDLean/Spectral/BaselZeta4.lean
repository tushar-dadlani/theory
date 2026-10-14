/-
  TDLean.Spectral.BaselZeta4

  ORACLE: spectral-theory/BaselZeta4.v

  What the Rocq file proves. The fourth-power cotangent sum
    `Σ_{k=1}^m cot⁴(kπ/(2m+1)) = m(2m−1)(4m²+10m−9)/45`   (`cot4_sum`, `2 ≤ m`),
  from Newton's identity `Σ rᵢ² = (Σ rᵢ)² − 2e₂` (`newton2`), a Vieta lemma for every
  coefficient (`vieta_coeff`), the `x^{m−2}` coefficient of `∏ (x − rᵢ)` being `e₂`
  (`PFR_third`), the `x^{m−2}` coefficient of the Basel polynomial being `C(2m+1,5)`
  (`Plist_third`) and binomial arithmetic (`fact_down4`, `C_ratio5`), giving `e₂` of the
  roots `cot²(kπ/(2m+1))` (`cot_e2`). Despite the header ("toward ζ(4)"), the Rocq file
  proves nothing about `ζ(4)`.

  mathlib identifications.
  * `e2 rs` is `Multiset.esymm rs 2` (`e2_eq_esymm`); `PFR_third` is then mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 2` through `BaselVieta.toPoly_PFR`
    (`PFR_third_via_mathlib`).
  * `vieta_coeff` is the coefficientwise reading of `BaselVieta.factor_of_roots`
    (`toPoly p = C aₙ * ∏ (X − C r)`).
  * Rocq's real `Binomial.C` is `BaselCotPoly.binC`; `Plist_third`, `C_ratio5` are stated
    with it (it equals `Nat.choose` there). Coq's `seq 1 m` is `List.range' 1 m`, and the list
    `map (fun k => Rcot (theta m k)^2) (seq 1 m)` is `BaselVieta.cotRoots m`.

  Beyond the Rocq file (no ORACLE tag): ζ(4) = π⁴/90. The squeeze
  `cot⁴x < 1/x⁴ < (1 + cot²x)²` on `(0, π/2)` (from `BaselTrig.cot_sq_bounds`), summed with
  `cot4_sum` and `cot_sq_sum`, sandwiches `Σ_{k<m} 1/(k+1)⁴` between two sequences tending to
  `π⁴/90` (`zeta4_partial_tendsto`, `hasSum_zeta4`), and the repository's from-scratch
  Dirichlet series has `TDLean.Zeta.zetaSeries 4 = π⁴/90` (`zetaSeries_four`). No use of
  mathlib's `ZetaValues` / `LSeries`.

  Findings. All statements are true as stated. `vieta_coeff`'s hypotheses `rs ≠ []` and
  `aₙ ≠ 0` are not needed (`vieta_coeff_general`). `cot4_sum`'s hypothesis `2 ≤ m` is not
  needed: it holds for every `m` (`cot4_sum_all`; at `m = 1`, `cot⁴(π/3) = 1/9`; at `m = 0`
  both sides are `0`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselVieta
import TDLean.Spectral.BaselTrig
import TDLean.Zeta.Basic
import Mathlib.RingTheory.Polynomial.Vieta

namespace TDLean.Spectral.BaselZeta4

open Finset Polynomial Filter Topology
open TDLean.Spectral.BaselCotPoly (binC binC_eq_choose)
open TDLean.Spectral.BaselVieta

/-! ## The second elementary symmetric function -/

/-- Transcription of `e2` (second elementary symmetric function of a list). -/
def e2 : List ℝ → ℝ
  | [] => 0
  | r :: p => e2 p + r * p.sum

/-- Bridge: `e2` is mathlib's `Multiset.esymm _ 2`. -/
theorem e2_eq_esymm (rs : List ℝ) : e2 rs = (rs : Multiset ℝ).esymm 2 := by
  induction rs with
  | nil => simp [e2, Multiset.esymm]
  | cons r p ih =>
    have h1 : (p : Multiset ℝ).esymm 1 = p.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one, Function.comp_def]
    rw [e2, ih, ← Multiset.cons_coe, ← h1]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 1, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

/-- ORACLE: spectral-theory/BaselZeta4.v : newton2. `Σ rᵢ² = (Σ rᵢ)² − 2 e₂`. -/
theorem newton2 (rs : List ℝ) : (rs.map fun r => r * r).sum = rs.sum ^ 2 - 2 * e2 rs := by
  induction rs with
  | nil => simp [e2]
  | cons r p ih => simp only [List.map_cons, List.sum_cons, e2, ih]; ring

/-- Every coefficient of `p` is `aₙ` times that of `∏ (X − rᵢ)`, with no hypothesis on
`rs ≠ []` or `aₙ ≠ 0`. -/
theorem vieta_coeff_general (p rs : List ℝ) (i : ℕ) (hlen : p.length = rs.length + 1)
    (hnd : rs.Nodup) (hroots : ∀ r ∈ rs, Peval p r = 0) :
    p.getD i 0 = p.getD rs.length 0 * (PFR rs).getD i 0 := by
  have h := congrArg (fun q : ℝ[X] => q.coeff i) (factor_of_roots p rs hlen hnd hroots)
  simpa only [coeff_toPoly, coeff_C_mul, ← toPoly_PFR] using h

/-- ORACLE: spectral-theory/BaselZeta4.v : vieta_coeff. (The hypotheses `rs ≠ []` and
`aₙ ≠ 0` are unused; see `vieta_coeff_general`.) -/
theorem vieta_coeff (p rs : List ℝ) (i : ℕ) (hlen : p.length = rs.length + 1)
    (_hne : rs ≠ []) (hnd : rs.Nodup) (hroots : ∀ r ∈ rs, Peval p r = 0)
    (_hlead : p.getD rs.length 0 ≠ 0) :
    p.getD i 0 = p.getD rs.length 0 * (PFR rs).getD i 0 :=
  vieta_coeff_general p rs i hlen hnd hroots

/-- `PFR_third` from mathlib: `Multiset.prod_X_sub_C_coeff` with `e2 = esymm 2`. -/
theorem PFR_third_via_mathlib (rs : List ℝ) (h : 2 ≤ rs.length) :
    (PFR rs).getD (rs.length - 2) 0 = e2 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e2_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 2)
    (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 2) = 2 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta4.v : PFR_third. The `x^{m−2}` coefficient of
`∏ (x − rᵢ)` is `e₂` (Coq's `pred (pred _)` is `_ - 2`). -/
theorem PFR_third (rs : List ℝ) (h : 2 ≤ rs.length) :
    (PFR rs).getD (rs.length - 2) 0 = e2 rs :=
  PFR_third_via_mathlib rs h

/-- ORACLE: spectral-theory/BaselZeta4.v : Plist_third. -/
theorem Plist_third (m : ℕ) (hm : 2 ≤ m) : (Plist m).getD (m - 2) 0 = binC (2 * m + 1) 5 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 2 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 2) = 2 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta4.v : fact_down4. -/
theorem fact_down4 (m : ℕ) (hm : 2 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * (2 * m - 4).factorial))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * k + 4 - 1 = 2 * k + 3 by omega,
    show 2 * k + 4 - 2 = 2 * k + 2 by omega, show 2 * k + 4 - 3 = 2 * k + 1 by omega,
    show 2 * k + 4 - 4 = 2 * k by omega]
  simp [Nat.factorial_succ]

/-- ORACLE: spectral-theory/BaselZeta4.v : C_ratio5. -/
theorem C_ratio5 (m : ℕ) (hm : 2 ≤ m) :
    binC (2 * m + 1) 5 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) / 120 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h5 : (2 * (k + 2) + 1).choose 5 * 120 =
      (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
    rw [show 2 * (k + 2) + 1 = 2 * k + 5 by ring, show (120 : ℕ) = Nat.factorial 5 by rfl,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]; ring
  have h5' : ((2 * (k + 2) + 1).choose 5 : ℝ) =
      (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 120 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast h5
  rw [h5']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta4.v : cot_e2. `e₂` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e2 (m : ℕ) (hm : 2 ≤ m) :
    e2 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) / 120 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 2)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_third _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_third m hm,
    Plist_leading] at hV
  rw [← C_ratio5 m hm, hV, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  field_simp

theorem sum_cotRoots_sq (m : ℕ) (hm : 1 ≤ m) :
    ((cotRoots m).map fun r => r * r).sum =
      ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 4 := by
  rw [cotRoots, List.map_map, fold_right_map_seq _ m hm]
  refine sum_congr rfl fun k _ => ?_
  simp only [Function.comp, theta]; ring

theorem sum_cotRoots (m : ℕ) (hm : 1 ≤ m) : (cotRoots m).sum = m * (2 * m - 1) / 3 := by
  rw [cotRoots, fold_right_map_seq _ m hm, ← cot_sq_sum m hm]; rfl

/-- ORACLE: spectral-theory/BaselZeta4.v : cot4_sum.
`Σ_{k=1}^m cot⁴(kπ/(2m+1)) = m(2m−1)(4m²+10m−9)/45` (Coq's `sum_f_R0 _ (m-1)`). -/
theorem cot4_sum (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 4 =
      m * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45 := by
  rw [← sum_cotRoots_sq m (by omega), newton2, sum_cotRoots m (by omega), cot_e2 m hm]
  ring

/-- Finding: `cot4_sum` holds for every `m` (stated with `range m`). -/
theorem cot4_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 4 =
      m * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45 := by
  rcases lt_or_ge m 2 with h | h
  · interval_cases m
    · simp
    · have := cot_sq_sum_range 1
      simp only [sum_range_one] at this ⊢
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, this]; norm_num
  · have := cot4_sum m h; rwa [Nat.sub_add_cancel (by omega)] at this

/-! ## Beyond the Rocq file: ζ(4) = π⁴/90 -/

/-- `Σ_{k<m} 1/(k+1)⁴`. -/
noncomputable def zpart4 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹

theorem cot_sq_sum_range' (m : ℕ) :
    ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 2 = m * (2 * m - 1) / 3 :=
  cot_sq_sum_range m

/-- The sandwich `S₄ ≤ (2m+1)⁴/π⁴ · Σ_{k<m} 1/(k+1)⁴ ≤ S₄ + 2 S₂ + m`. -/
theorem zpart4_bounds (m : ℕ) :
    (m : ℝ) * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45 ≤
        ((2 * m + 1 : ℕ) : ℝ) ^ 4 / Real.pi ^ 4 * zpart4 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 4 / Real.pi ^ 4 * zpart4 m ≤
        (m : ℝ) * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45 +
          2 * ((m : ℝ) * (2 * m - 1) / 3) + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 4 =
      c ^ 4 / Real.pi ^ 4 * (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 4 = c ^ 4 / Real.pi ^ 4 * zpart4 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 4 ≤ 1 / theta m (k + 1) ^ 4 ∧
      1 / theta m (k + 1) ^ 4 ≤
        Real.cot (theta m (k + 1)) ^ 4 + 2 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e4 : 1 / t ^ 4 = (1 / t ^ 2) ^ 2 := by ring
    have e4' : Real.cot t ^ 4 = q ^ 2 := by simp only [q]; ring
    rw [e4, e4']
    constructor
    · exact pow_le_pow_left₀ hq lo.le 2
    · nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 2]
  have hs4 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 4 =
      (m : ℝ) * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45 := cot4_sum_all m
  rw [← hS]
  constructor
  · rw [← hs4]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hs4, cot_sq_sum_range']; simp

/-- The partial sums of `Σ 1/n⁴` tend to `π⁴/90` (not in the Rocq file). -/
theorem zeta4_partial_tendsto : Tendsto zpart4 atTop (𝓝 (Real.pi ^ 4 / 90)) := by
  have hpi := Real.pi_pos
  set L : ℕ → ℝ := fun m => Real.pi ^ 4 / ((2 * m + 1 : ℕ) : ℝ) ^ 4 *
    ((m : ℝ) * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45)
  set U : ℕ → ℝ := fun m => Real.pi ^ 4 / ((2 * m + 1 : ℕ) : ℝ) ^ 4 *
    ((m : ℝ) * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45 + 2 * ((m : ℝ) * (2 * m - 1) / 3) + m)
  have hinv : Tendsto (fun m : ℕ => Real.pi ^ 4 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.pi ^ 4)
  have key : ∀ (V : ℕ → ℝ), (∀ m : ℕ, |V m - Real.pi ^ 4 / 90| ≤
      Real.pi ^ 4 * (1 / ((m : ℝ) + 1))) → Tendsto V atTop (𝓝 (Real.pi ^ 4 / 90)) := by
    intro V hV
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm (fun m => by simpa [Real.norm_eq_abs] using hV m) hinv
  have hL : Tendsto L atTop (𝓝 (Real.pi ^ 4 / 90)) := by
    refine key L fun m => ?_
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp4 : 0 < Real.pi ^ 4 := by positivity
    have e : L m - Real.pi ^ 4 / 90 =
        -(Real.pi ^ 4 * (80 * (m : ℝ) ^ 2 - 10 * m + 1) / (90 * (2 * m + 1) ^ 4)) := by
      simp only [L]; push_cast; field_simp; ring
    have hq : (0 : ℝ) ≤ 80 * (m : ℝ) ^ 2 - 10 * m + 1 := by nlinarith [sq_nonneg ((m : ℝ) - 1 / 16)]
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hp4.le hq) (by positivity)),
      div_le_iff₀ (by positivity),
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp4.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hm 3, pow_nonneg hm 4, sq_nonneg (m : ℝ)]
  have hU : Tendsto U atTop (𝓝 (Real.pi ^ 4 / 90)) := by
    refine key U fun m => ?_
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp4 : 0 < Real.pi ^ 4 := by positivity
    have e : U m - Real.pi ^ 4 / 90 =
        Real.pi ^ 4 * (40 * (m : ℝ) ^ 2 + 40 * m - 1) / (90 * (2 * m + 1) ^ 4) := by
      simp only [U]; push_cast; field_simp; ring
    rw [e]
    rw [abs_le]; constructor
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; norm_num; linarith
      · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
        have : 0 ≤ Real.pi ^ 4 * (40 * (m : ℝ) ^ 2 + 40 * m - 1) / (90 * (2 * m + 1) ^ 4) :=
          div_nonneg (mul_nonneg hp4.le (by nlinarith)) (by positivity)
        have : 0 ≤ Real.pi ^ 4 * (1 / ((m : ℝ) + 1)) := by positivity
        linarith
    · rw [div_le_iff₀ (by positivity), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp4.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [pow_nonneg hm 3, pow_nonneg hm 4, sq_nonneg (m : ℝ)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 4 := by positivity
    have hp4 : 0 < Real.pi ^ 4 := by positivity
    obtain ⟨lo, hi⟩ := zpart4_bounds m
    have e : zpart4 m = Real.pi ^ 4 / ((2 * m + 1 : ℕ) : ℝ) ^ 4 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 4 / Real.pi ^ 4 * zpart4 m) := by field_simp
  · rw [e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta4 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n⁴ = π⁴/90` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta4 : HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹) (Real.pi ^ 4 / 90) := by
  have h := summable_zeta4.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta4_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `4` is `π⁴/90`. -/
theorem zetaSeries_four : TDLean.Zeta.zetaSeries 4 = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta4.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (4 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta4
