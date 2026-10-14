/-
  TDLean.Spectral.BaselZeta6

  ORACLE: spectral-theory/BaselZeta6.v

  What the Rocq file proves. The sixth-power cotangent sum
    `Σ_{k=1}^m cot⁶(kπ/(2m+1)) = (64m⁶+192m⁵−96m⁴−512m³+522m²−135m)/945`
  (`cot6_sum`, `3 ≤ m`), from Newton's identity `Σ rᵢ³ = (Σ rᵢ)³ − 3(Σ rᵢ)e₂ + 3e₃`
  (`newton3`), the `x^{m−3}` coefficient of `∏ (x − rᵢ)` being `−e₃` (`PFR_fourth`), the
  `x^{m−3}` coefficient of the Basel polynomial being `−C(2m+1,7)` (`Plist_fourth`) and binomial
  arithmetic (`fact_down6`, `C_ratio7`), giving `e₃` of the roots `cot²(kπ/(2m+1))` (`cot_e3`).
  Despite the header ("toward ζ(6)"), the Rocq file proves nothing about `ζ(6)`.

  mathlib identifications.
  * `e3 rs` is `Multiset.esymm rs 3` (`e3_eq_esymm`); `PFR_fourth` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 3` through `BaselVieta.toPoly_PFR`.
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there).

  Beyond the Rocq file (no ORACLE tag): ζ(6) = π⁶/945. The squeeze
  `cot⁶x < 1/x⁶ < (1 + cot²x)³` on `(0, π/2)` (from `BaselTrig.cot_sq_bounds`), summed with
  `cot6_sum_all`, `BaselZeta4.cot4_sum_all` and `BaselVieta.cot_sq_sum_range`, sandwiches
  `Σ_{k<m} 1/(k+1)⁶`; the bounds are written as continuous functions of `t = 1/(2m+1)`
  (`lower6_eq`, `upper6_eq`), so both tend to `π⁶/945` (`zeta6_partial_tendsto`,
  `hasSum_zeta6`), and the repository's from-scratch Dirichlet series has
  `TDLean.Zeta.zetaSeries 6 = π⁶/945` (`zetaSeries_six`). No `ZetaValues` / `LSeries`.

  Findings. All statements are true as stated. `cot6_sum`'s hypothesis `3 ≤ m` is not needed:
  it holds for every `m` (`cot6_sum_all`; `cot_e3_all` holds for all `m` because `e₃` of a list
  of length `< 3` is `0` and the right side has the factor `2m(2m−2)(2m−4)`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta4

namespace TDLean.Spectral.BaselZeta6

open Finset Polynomial Filter Topology
open TDLean.Spectral.BaselCotPoly (binC binC_eq_choose)
open TDLean.Spectral.BaselVieta
open TDLean.Spectral.BaselZeta4 (e2 e2_eq_esymm vieta_coeff cot_e2 cot4_sum_all)

/-! ## The third elementary symmetric function -/

/-- Transcription of `e3` (third elementary symmetric function of a list). -/
noncomputable def e3 : List ℝ → ℝ
  | [] => 0
  | r :: p => e3 p + r * e2 p

/-- Bridge: `e3` is mathlib's `Multiset.esymm _ 3`. -/
theorem e3_eq_esymm (rs : List ℝ) : e3 rs = (rs : Multiset ℝ).esymm 3 := by
  induction rs with
  | nil => simp [e3, Multiset.esymm]
  | cons r p ih =>
    rw [e3, ih, e2_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 2, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e3_of_length_lt (rs : List ℝ) (h : rs.length < 3) : e3 rs = 0 := by
  match rs, h with
  | [], _ => rfl
  | [a], _ => simp [e3, e2]
  | [a, b], _ => simp [e3, e2]

/-- ORACLE: spectral-theory/BaselZeta6.v : newton3. `Σ rᵢ³ = (Σ rᵢ)³ − 3(Σ rᵢ)e₂ + 3e₃`. -/
theorem newton3 (rs : List ℝ) :
    (rs.map fun r => r * r * r).sum = rs.sum ^ 3 - 3 * rs.sum * e2 rs + 3 * e3 rs := by
  induction rs with
  | nil => simp [e2, e3]
  | cons r p ih => simp only [List.map_cons, List.sum_cons, e2, e3, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta6.v : PFR_fourth. The `x^{m−3}` coefficient of
`∏ (x − rᵢ)` is `−e₃` (Coq's `pred (pred (pred _))` is `_ - 3`); from mathlib's
`Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_fourth (rs : List ℝ) (h : 3 ≤ rs.length) :
    (PFR rs).getD (rs.length - 3) 0 = -e3 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e3_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 3) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 3) = 3 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta6.v : Plist_fourth. -/
theorem Plist_fourth (m : ℕ) (hm : 3 ≤ m) :
    (Plist m).getD (m - 3) 0 = -binC (2 * m + 1) 7 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 3 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 3) = 3 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta6.v : fact_down6. -/
theorem fact_down6 (m : ℕ) (hm : 3 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) *
        ((2 * m - 5) * (2 * m - 6).factorial))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [show 2 * (k + 3) = 2 * k + 6 by ring, show 2 * k + 6 - 1 = 2 * k + 5 by omega,
    show 2 * k + 6 - 2 = 2 * k + 4 by omega, show 2 * k + 6 - 3 = 2 * k + 3 by omega,
    show 2 * k + 6 - 4 = 2 * k + 2 by omega, show 2 * k + 6 - 5 = 2 * k + 1 by omega,
    show 2 * k + 6 - 6 = 2 * k by omega]
  simp [Nat.factorial_succ]

/-- ORACLE: spectral-theory/BaselZeta6.v : C_ratio7. -/
theorem C_ratio7 (m : ℕ) (hm : 3 ≤ m) :
    binC (2 * m + 1) 7 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) /
        5040 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have h7 : (2 * (k + 3) + 1).choose 7 * 5040 =
      (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) *
        (2 * k + 1) := by
    rw [show 2 * (k + 3) + 1 = 2 * k + 7 by ring, show (5040 : ℕ) = Nat.factorial 7 by rfl,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]; ring
  have h7' : ((2 * (k + 3) + 1).choose 7 : ℝ) =
      (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) *
        (2 * k + 1) / 5040 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast h7
  rw [h7']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta6.v : cot_e3. `e₃` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e3 (m : ℕ) (hm : 3 ≤ m) :
    e3 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) / 5040 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 3)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_fourth _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_fourth m hm,
    Plist_leading] at hV
  rw [← C_ratio7 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e3` for every `m` (both sides vanish for `m < 3`). -/
theorem cot_e3_all (m : ℕ) :
    e3 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) / 5040 := by
  rcases lt_or_ge m 3 with h | h
  · rw [e3_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e3 m h

/-- `BaselZeta4.cot_e2` for every `m`. -/
theorem cot_e2_all (m : ℕ) :
    e2 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) / 120 := by
  rcases lt_or_ge m 2 with h | h
  · interval_cases m
    · simp [cotRoots, e2]
    · simp [cotRoots, e2]
  · exact cot_e2 m h

theorem sum_cotRoots_all (m : ℕ) : (cotRoots m).sum = m * (2 * m - 1) / 3 := by
  rw [← cot_sq_sum_range m, cotRoots, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp [Function.comp, theta, add_comm]

theorem sum_cotRoots_cube (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 6 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot6_sum`. -/
noncomputable def s6 (m : ℕ) : ℝ :=
  (64 * (m : ℝ) ^ 6 + 192 * m ^ 5 - 96 * m ^ 4 - 512 * m ^ 3 + 522 * m ^ 2 - 135 * m) / 945

/-- Finding: `cot6_sum` holds for every `m` (stated with `range m`). -/
theorem cot6_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 6 =
      s6 m := by
  rw [← sum_cotRoots_cube, newton3, sum_cotRoots_all, cot_e2_all, cot_e3_all, s6]; ring

/-- ORACLE: spectral-theory/BaselZeta6.v : cot6_sum.
`Σ_{k=1}^m cot⁶(kπ/(2m+1)) = (64m⁶+192m⁵−96m⁴−512m³+522m²−135m)/945` (Coq's
`sum_f_R0 _ (m-1)`). The hypothesis `3 ≤ m` is unnecessary (`cot6_sum_all`). -/
theorem cot6_sum (m : ℕ) (hm : 3 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 6 =
      (64 * (m : ℝ) ^ 6 + 192 * m ^ 5 - 96 * m ^ 4 - 512 * m ^ 3 + 522 * m ^ 2 - 135 * m) /
        945 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot6_sum_all m

/-! ## Beyond the Rocq file: ζ(6) = π⁶/945 -/

/-- `Σ_{k<m} 1/(k+1)⁶`. -/
noncomputable def zpart6 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 6)⁻¹

/-- The right side of `BaselZeta4.cot4_sum`. -/
noncomputable def s4 (m : ℕ) : ℝ := (m : ℝ) * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45

/-- The right side of `BaselVieta.cot_sq_sum`. -/
noncomputable def s2 (m : ℕ) : ℝ := (m : ℝ) * (2 * m - 1) / 3

/-- The sandwich `S₆ ≤ (2m+1)⁶/π⁶ · Σ_{k<m} 1/(k+1)⁶ ≤ S₆ + 3S₄ + 3S₂ + m`. -/
theorem zpart6_bounds (m : ℕ) :
    s6 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 6 / Real.pi ^ 6 * zpart6 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 6 / Real.pi ^ 6 * zpart6 m ≤ s6 m + 3 * s4 m + 3 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 6 =
      c ^ 6 / Real.pi ^ 6 * (((k + 1 : ℕ) : ℝ) ^ 6)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 6 = c ^ 6 / Real.pi ^ 6 * zpart6 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 6 ≤ 1 / theta m (k + 1) ^ 6 ∧
      1 / theta m (k + 1) ^ 6 ≤ Real.cot (theta m (k + 1)) ^ 6 +
        3 * Real.cot (theta m (k + 1)) ^ 4 + 3 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e6 : 1 / t ^ 6 = (1 / t ^ 2) ^ 3 := by ring
    have e6' : Real.cot t ^ 6 = q ^ 3 := by simp only [q]; ring
    have e4' : Real.cot t ^ 4 = q ^ 2 := by simp only [q]; ring
    rw [e6, e6', e4']
    constructor
    · exact pow_le_pow_left₀ hq lo.le 3
    · have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 3
      nlinarith
  have hs6 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 6 = s6 m := cot6_sum_all m
  have hs4 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 4 = s4 m := cot4_sum_all m
  have hs2 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 2 = s2 m := cot_sq_sum_range m
  rw [← hS]
  constructor
  · rw [← hs6]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hs6, hs4,
      hs2]; simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G6 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (64 * a ^ 6 + 192 * a ^ 5 * t - 96 * a ^ 4 * t ^ 2 - 512 * a ^ 3 * t ^ 3 +
    522 * a ^ 2 * t ^ 4 - 135 * a * t ^ 5) / 945

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H6 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  3 * t ^ 2 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    3 * t ^ 4 * (a * (2 * a - t) / 3) + t ^ 5 * a

theorem mt_eq (m : ℕ) :
    (m : ℝ) * (((2 * m + 1 : ℕ) : ℝ))⁻¹ = (1 - (((2 * m + 1 : ℕ) : ℝ))⁻¹) / 2 := by
  have : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; push_cast; ring

theorem lower6_eq (m : ℕ) :
    Real.pi ^ 6 / ((2 * m + 1 : ℕ) : ℝ) ^ 6 * s6 m =
      Real.pi ^ 6 * G6 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 6 / ((2 * m + 1 : ℕ) : ℝ) ^ 6 = Real.pi ^ 6 * t ^ 6 := by
    simp only [t]; field_simp
  rw [h1, G6, ← mt_eq m, mul_assoc]; congr 1; simp only [s6]; ring

theorem upper6_eq (m : ℕ) :
    Real.pi ^ 6 / ((2 * m + 1 : ℕ) : ℝ) ^ 6 * (s6 m + 3 * s4 m + 3 * s2 m + m) =
      Real.pi ^ 6 * (G6 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H6 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 6 / ((2 * m + 1 : ℕ) : ℝ) ^ 6 = Real.pi ^ 6 * t ^ 6 := by
    simp only [t]; field_simp
  rw [h1, G6, H6, ← mt_eq m, mul_assoc]; congr 1; simp only [s6, s4, s2]; ring

theorem tendsto_t : Tendsto (fun m : ℕ => (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ?_)
  exact tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id

theorem G6_cont : Continuous G6 := by unfold G6; fun_prop
theorem H6_cont : Continuous H6 := by unfold H6; fun_prop

/-- The partial sums of `Σ 1/n⁶` tend to `π⁶/945` (not in the Rocq file). -/
theorem zeta6_partial_tendsto : Tendsto zpart6 atTop (𝓝 (Real.pi ^ 6 / 945)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 6 * G6 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (Real.pi ^ 6 / 945)) := by
    have := ((G6_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 6)
    convert this using 2; simp [G6]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 6 *
      (G6 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H6 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (Real.pi ^ 6 / 945)) := by
    have := (((G6_cont.add H6_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 6)
    convert this using 2; simp [G6, H6]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 6 := by positivity
    have hp6 : 0 < Real.pi ^ 6 := by positivity
    obtain ⟨lo, hi⟩ := zpart6_bounds m
    have e : zpart6 m = Real.pi ^ 6 / ((2 * m + 1 : ℕ) : ℝ) ^ 6 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 6 / Real.pi ^ 6 * zpart6 m) := by field_simp
  · simp only []; rw [← lower6_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper6_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta6 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 6)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 6))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n⁶ = π⁶/945` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta6 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 6)⁻¹) (Real.pi ^ 6 / 945) := by
  have h := summable_zeta6.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta6_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `6` is `π⁶/945`. -/
theorem zetaSeries_six : TDLean.Zeta.zetaSeries 6 = ((Real.pi ^ 6 / 945 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta6.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (6 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta6
