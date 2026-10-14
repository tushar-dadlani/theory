/-
  TDLean.Spectral.BaselZeta10

  ORACLE: spectral-theory/BaselZeta10.v

  What the Rocq file proves. The tenth-power cotangent sum
    `Σ_{k=1}^m cot¹⁰(kπ/(2m+1)) = (1024m¹⁰+5120m⁹+3072m⁸−18432m⁷−15424m⁶+39744m⁵
       +16736m⁴−64512m³+41562m²−8505m)/93555`
  (`cot10_sum`, `5 ≤ m`), from Newton's identity
  `Σ rᵢ⁵ = p₁⁵ − 5p₁³e₂ + 5p₁²e₃ + 5p₁e₂² − 5p₁e₄ − 5e₂e₃ + 5e₅` (`newton5`), the `x^{m−5}`
  coefficient of `∏ (x − rᵢ)` being `−e₅` (`PFR_sixth`), the `x^{m−5}` coefficient of the
  Basel polynomial being `−C(2m+1,11)` (`Plist_sixth`) and binomial arithmetic
  (`fact_down10`, `C_ratio11`), giving `e₅` of the roots `cot²(kπ/(2m+1))` (`cot_e5`).
  Despite the header ("toward ζ(10)"), the Rocq file proves nothing about `ζ(10)`.

  mathlib identifications.
  * `e5 rs` is `Multiset.esymm rs 5` (`e5_eq_esymm`); `PFR_sixth` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 5` through `BaselVieta.toPoly_PFR`.
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there); `fact_down10` is
    `Nat.factorial_succ` unfolded ten times.

  Beyond the Rocq file (no ORACLE tag): ζ(10) = π¹⁰/93555. The squeeze
  `cot¹⁰x < 1/x¹⁰ < (1 + cot²x)⁵` on `(0, π/2)` (`BaselTrig.cot_sq_bounds`), summed with
  `cot10_sum_all` and the ζ(2)…ζ(8) cotangent sums of waves 4–6, sandwiches
  `Σ_{k<m} 1/(k+1)¹⁰`; the bounds are polynomials in `t = 1/(2m+1)` (`lower10_eq`,
  `upper10_eq`) tending to `π¹⁰/93555` (`zeta10_partial_tendsto`, `hasSum_zeta10`), and the
  repository's from-scratch Dirichlet series has `TDLean.Zeta.zetaSeries 10 = π¹⁰/93555`
  (`zetaSeries_ten`). No `ZetaValues` / `LSeries`.

  Findings. All statements are true as stated. `cot10_sum`'s hypothesis `5 ≤ m` is not
  needed: it holds for every `m` (`cot10_sum_all`; `cot_e5_all` holds for all `m` because
  `e₅` of a list of length `< 5` is `0` and the right side has the factor
  `2m(2m−2)(2m−4)(2m−6)(2m−8)`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta8

namespace TDLean.Spectral.BaselZeta10

open Finset Polynomial Filter Topology
open TDLean.Spectral.BaselCotPoly (binC binC_eq_choose)
open TDLean.Spectral.BaselVieta
open TDLean.Spectral.BaselZeta4 (e2 e2_eq_esymm vieta_coeff cot4_sum_all)
open TDLean.Spectral.BaselZeta6 (e3 e3_eq_esymm cot_e3_all cot_e2_all sum_cotRoots_all s6 s4
  s2 cot6_sum_all mt_eq tendsto_t)
open TDLean.Spectral.BaselZeta8 (e4 e4_eq_esymm cot_e4_all s8 cot8_sum_all)

/-! ## The fifth elementary symmetric function -/

/-- ORACLE: spectral-theory/BaselZeta10.v : e5. -/
noncomputable def e5 : List ℝ → ℝ
  | [] => 0
  | r :: p => e5 p + r * e4 p

/-- Bridge: `e5` is mathlib's `Multiset.esymm _ 5`. -/
theorem e5_eq_esymm (rs : List ℝ) : e5 rs = (rs : Multiset ℝ).esymm 5 := by
  induction rs with
  | nil => simp [e5, Multiset.esymm]
  | cons r p ih =>
    rw [e5, ih, e4_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 4, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e5_of_length_lt (rs : List ℝ) (h : rs.length < 5) : e5 rs = 0 := by
  rw [e5_eq_esymm, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using h)]
  simp

/-- ORACLE: spectral-theory/BaselZeta10.v : newton5.
`Σ rᵢ⁵ = p₁⁵ − 5p₁³e₂ + 5p₁²e₃ + 5p₁e₂² − 5p₁e₄ − 5e₂e₃ + 5e₅`. -/
theorem newton5 (rs : List ℝ) :
    (rs.map fun r => r * r * r * r * r).sum =
      rs.sum ^ 5 - 5 * rs.sum ^ 3 * e2 rs + 5 * rs.sum ^ 2 * e3 rs + 5 * rs.sum * e2 rs ^ 2 -
        5 * rs.sum * e4 rs - 5 * e2 rs * e3 rs + 5 * e5 rs := by
  induction rs with
  | nil => simp [e2, e3, e4, e5]
  | cons r p ih => simp only [List.map_cons, List.sum_cons, e2, e3, e4, e5, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta10.v : PFR_sixth. The `x^{m−5}` coefficient of
`∏ (x − rᵢ)` is `−e₅`; from mathlib's `Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_sixth (rs : List ℝ) (h : 5 ≤ rs.length) :
    (PFR rs).getD (rs.length - 5) 0 = -e5 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e5_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 5) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 5) = 5 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta10.v : Plist_sixth. -/
theorem Plist_sixth (m : ℕ) (hm : 5 ≤ m) :
    (Plist m).getD (m - 5) 0 = -binC (2 * m + 1) 11 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 5 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 5) = 5 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta10.v : fact_down10. -/
theorem fact_down10 (m : ℕ) (hm : 5 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) *
        ((2 * m - 5) * ((2 * m - 6) * ((2 * m - 7) * ((2 * m - 8) * ((2 * m - 9) *
          (2 * m - 10).factorial))))))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  rw [show 2 * (k + 5) = 2 * k + 10 by ring, show 2 * k + 10 - 1 = 2 * k + 9 by omega,
    show 2 * k + 10 - 2 = 2 * k + 8 by omega, show 2 * k + 10 - 3 = 2 * k + 7 by omega,
    show 2 * k + 10 - 4 = 2 * k + 6 by omega, show 2 * k + 10 - 5 = 2 * k + 5 by omega,
    show 2 * k + 10 - 6 = 2 * k + 4 by omega, show 2 * k + 10 - 7 = 2 * k + 3 by omega,
    show 2 * k + 10 - 8 = 2 * k + 2 by omega, show 2 * k + 10 - 9 = 2 * k + 1 by omega,
    show 2 * k + 10 - 10 = 2 * k by omega]
  simp [Nat.factorial_succ]

/-- ORACLE: spectral-theory/BaselZeta10.v : C_ratio11. -/
theorem C_ratio11 (m : ℕ) (hm : 5 ≤ m) :
    binC (2 * m + 1) 11 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) *
        (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) / 39916800 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  have h11 : (2 * (k + 5) + 1).choose 11 * 39916800 =
      (2 * k + 11) * (2 * k + 10) * (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) *
        (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
    rw [show 2 * (k + 5) + 1 = 2 * k + 11 by ring, show (39916800 : ℕ) = Nat.factorial 11 by rfl,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]; ring
  have h11' : ((2 * (k + 5) + 1).choose 11 : ℝ) =
      (2 * k + 11) * (2 * k + 10) * (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) *
        (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 39916800 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast h11
  rw [h11']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta10.v : cot_e5. `e₅` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e5 (m : ℕ) (hm : 5 ≤ m) :
    e5 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) / 39916800 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 5)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_sixth _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_sixth m hm,
    Plist_leading] at hV
  rw [← C_ratio11 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e5` for every `m` (both sides vanish for `m < 5`). -/
theorem cot_e5_all (m : ℕ) :
    e5 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) / 39916800 := by
  rcases lt_or_ge m 5 with h | h
  · rw [e5_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e5 m h

theorem sum_cotRoots_pow5 (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 10 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot10_sum`. -/
noncomputable def s10 (m : ℕ) : ℝ :=
  (1024 * (m : ℝ) ^ 10 + 5120 * m ^ 9 + 3072 * m ^ 8 - 18432 * m ^ 7 - 15424 * m ^ 6 +
    39744 * m ^ 5 + 16736 * m ^ 4 - 64512 * m ^ 3 + 41562 * m ^ 2 - 8505 * m) / 93555

/-- Finding: `cot10_sum` holds for every `m` (stated with `range m`). -/
theorem cot10_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 10 =
      s10 m := by
  rw [← sum_cotRoots_pow5, newton5, sum_cotRoots_all, cot_e2_all, cot_e3_all, cot_e4_all,
    cot_e5_all, s10]
  ring

/-- ORACLE: spectral-theory/BaselZeta10.v : cot10_sum.
`Σ_{k=1}^m cot¹⁰(kπ/(2m+1)) = (1024m¹⁰+…−8505m)/93555` (Coq's `sum_f_R0 _ (m-1)`). The
hypothesis `5 ≤ m` is unnecessary (`cot10_sum_all`). -/
theorem cot10_sum (m : ℕ) (hm : 5 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 10 =
      (1024 * (m : ℝ) ^ 10 + 5120 * m ^ 9 + 3072 * m ^ 8 - 18432 * m ^ 7 - 15424 * m ^ 6 +
        39744 * m ^ 5 + 16736 * m ^ 4 - 64512 * m ^ 3 + 41562 * m ^ 2 - 8505 * m) / 93555 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot10_sum_all m

/-! ## Beyond the Rocq file: ζ(10) = π¹⁰/93555 -/

/-- `Σ_{k<m} 1/(k+1)¹⁰`. -/
noncomputable def zpart10 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 10)⁻¹

/-- The sandwich `S₁₀ ≤ (2m+1)¹⁰/π¹⁰ · Σ_{k<m} 1/(k+1)¹⁰ ≤ S₁₀ + 5S₈ + 10S₆ + 10S₄ + 5S₂ + m`. -/
theorem zpart10_bounds (m : ℕ) :
    s10 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 10 / Real.pi ^ 10 * zpart10 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 10 / Real.pi ^ 10 * zpart10 m ≤
        s10 m + 5 * s8 m + 10 * s6 m + 10 * s4 m + 5 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 10 =
      c ^ 10 / Real.pi ^ 10 * (((k + 1 : ℕ) : ℝ) ^ 10)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 10 = c ^ 10 / Real.pi ^ 10 * zpart10 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 10 ≤ 1 / theta m (k + 1) ^ 10 ∧
      1 / theta m (k + 1) ^ 10 ≤ Real.cot (theta m (k + 1)) ^ 10 +
        5 * Real.cot (theta m (k + 1)) ^ 8 + 10 * Real.cot (theta m (k + 1)) ^ 6 +
        10 * Real.cot (theta m (k + 1)) ^ 4 + 5 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e10 : 1 / t ^ 10 = (1 / t ^ 2) ^ 5 := by ring
    have e10' : Real.cot t ^ 10 + 5 * Real.cot t ^ 8 + 10 * Real.cot t ^ 6 +
        10 * Real.cot t ^ 4 + 5 * Real.cot t ^ 2 + 1 = (1 + q) ^ 5 := by simp only [q]; ring
    have e10'' : Real.cot t ^ 10 = q ^ 5 := by simp only [q]; ring
    rw [e10, e10', e10'']
    exact ⟨pow_le_pow_left₀ hq lo.le 5,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 5⟩
  have hs10 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 10 = s10 m := cot10_sum_all m
  have hs8 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 8 = s8 m := cot8_sum_all m
  have hs6 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 6 = s6 m := cot6_sum_all m
  have hs4 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 4 = s4 m := cot4_sum_all m
  have hs2 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 2 = s2 m := cot_sq_sum_range m
  rw [← hS]
  constructor
  · rw [← hs10]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hs10, hs8, hs6, hs4, hs2]; simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G10 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (1024 * a ^ 10 + 5120 * a ^ 9 * t + 3072 * a ^ 8 * t ^ 2 - 18432 * a ^ 7 * t ^ 3 -
    15424 * a ^ 6 * t ^ 4 + 39744 * a ^ 5 * t ^ 5 + 16736 * a ^ 4 * t ^ 6 -
    64512 * a ^ 3 * t ^ 7 + 41562 * a ^ 2 * t ^ 8 - 8505 * a * t ^ 9) / 93555

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H10 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  5 * t ^ 2 * ((384 * a ^ 8 + 1536 * a ^ 7 * t + 128 * a ^ 6 * t ^ 2 - 4992 * a ^ 5 * t ^ 3 -
      528 * a ^ 4 * t ^ 4 + 9056 * a ^ 3 * t ^ 5 - 6984 * a ^ 2 * t ^ 6 + 1575 * a * t ^ 7) /
      14175) +
    10 * t ^ 4 * ((64 * a ^ 6 + 192 * a ^ 5 * t - 96 * a ^ 4 * t ^ 2 - 512 * a ^ 3 * t ^ 3 +
      522 * a ^ 2 * t ^ 4 - 135 * a * t ^ 5) / 945) +
    10 * t ^ 6 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    5 * t ^ 8 * (a * (2 * a - t) / 3) + t ^ 9 * a

theorem lower10_eq (m : ℕ) :
    Real.pi ^ 10 / ((2 * m + 1 : ℕ) : ℝ) ^ 10 * s10 m =
      Real.pi ^ 10 * G10 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 10 / ((2 * m + 1 : ℕ) : ℝ) ^ 10 = Real.pi ^ 10 * t ^ 10 := by
    simp only [t]; field_simp
  rw [h1, G10, ← mt_eq m, mul_assoc]; congr 1; simp only [s10]; ring

theorem upper10_eq (m : ℕ) :
    Real.pi ^ 10 / ((2 * m + 1 : ℕ) : ℝ) ^ 10 *
        (s10 m + 5 * s8 m + 10 * s6 m + 10 * s4 m + 5 * s2 m + m) =
      Real.pi ^ 10 * (G10 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H10 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 10 / ((2 * m + 1 : ℕ) : ℝ) ^ 10 = Real.pi ^ 10 * t ^ 10 := by
    simp only [t]; field_simp
  rw [h1, G10, H10, ← mt_eq m, mul_assoc]; congr 1; simp only [s10, s8, s6, s4, s2]; ring

theorem G10_cont : Continuous G10 := by unfold G10; fun_prop
theorem H10_cont : Continuous H10 := by unfold H10; fun_prop

/-- The partial sums of `Σ 1/n¹⁰` tend to `π¹⁰/93555` (not in the Rocq file). -/
theorem zeta10_partial_tendsto : Tendsto zpart10 atTop (𝓝 (Real.pi ^ 10 / 93555)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 10 * G10 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (Real.pi ^ 10 / 93555)) := by
    have := ((G10_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 10)
    convert this using 2; simp [G10]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 10 *
      (G10 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H10 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (Real.pi ^ 10 / 93555)) := by
    have := (((G10_cont.add H10_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 10)
    convert this using 2; simp [G10, H10]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 10 := by positivity
    have hp10 : 0 < Real.pi ^ 10 := by positivity
    obtain ⟨lo, hi⟩ := zpart10_bounds m
    have e : zpart10 m = Real.pi ^ 10 / ((2 * m + 1 : ℕ) : ℝ) ^ 10 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 10 / Real.pi ^ 10 * zpart10 m) := by field_simp
  · simp only []; rw [← lower10_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper10_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta10 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 10)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 10))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n¹⁰ = π¹⁰/93555` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta10 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 10)⁻¹) (Real.pi ^ 10 / 93555) := by
  have h := summable_zeta10.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta10_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `10` is `π¹⁰/93555`. -/
theorem zetaSeries_ten : TDLean.Zeta.zetaSeries 10 = ((Real.pi ^ 10 / 93555 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta10.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (10 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta10
