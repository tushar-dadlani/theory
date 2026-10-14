/-
  TDLean.Spectral.BaselZeta14

  ORACLE: spectral-theory/BaselZeta14.v

  What the Rocq file proves. The fourteenth-power cotangent sum
    `Σ_{k=1}^m cot¹⁴(kπ/(2m+1)) = (491520m¹⁴ + 3440640m¹³ + … − 18243225m)/273648375`
  (`cot14_sum`, `7 ≤ m`), from Newton's identity for `p₇` (`newton7`), the `x^{m−7}`
  coefficient of `∏ (x − rᵢ)` being `−e₇` (`PFR_eighth`), the `x^{m−7}` coefficient of the
  Basel polynomial being `−C(2m+1,15)` (`Plist_eighth`) and binomial arithmetic
  (`fact_down14`, `C_ratio15`), giving `e₇` of the roots `cot²(kπ/(2m+1))` (`cot_e7`,
  expanded: `cot_e7_exp`); these feed the polynomial identity
  `BaselZeta14Poly.cot14_poly_id`. Despite the header ("toward ζ(14)", "ζ(14) =
  2π¹⁴/18243225"), the Rocq file proves nothing about `ζ(14)`.

  mathlib identifications.
  * `e7 rs` is `Multiset.esymm rs 7` (`e7_eq_esymm`); `PFR_eighth` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 7` through `BaselVieta.toPoly_PFR`
    (sign `(−1)⁷`).
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there); `fact_down14` is
    `Nat.factorial_succ` unfolded fourteen times.

  Beyond the Rocq file (no ORACLE tag): ζ(14) = 2π¹⁴/18243225. The squeeze
  `cot¹⁴x < 1/x¹⁴ < (1 + cot²x)⁷` on `(0, π/2)` (`BaselTrig.cot_sq_bounds`), summed with
  `cot14_sum_all` and the ζ(2)…ζ(12) cotangent sums of waves 4–8, sandwiches
  `Σ_{k<m} 1/(k+1)¹⁴`; the bounds are polynomials in `t = 1/(2m+1)` (`lower14_eq`,
  `upper14_eq`) tending to `2π¹⁴/18243225` (`zeta14_partial_tendsto`, `hasSum_zeta14`), and
  the repository's from-scratch Dirichlet series has
  `TDLean.Zeta.zetaSeries 14 = 2π¹⁴/18243225` (`zetaSeries_fourteen`). No `ZetaValues` /
  `LSeries`.

  Findings. All statements are true as stated. `cot14_sum`'s hypothesis `7 ≤ m` is not
  needed: it holds for every `m` (`cot14_sum_all`; `cot_e7_all` holds for all `m` because
  `e₇` of a list of length `< 7` is `0` and the right side has the factor
  `2m(2m−2)⋯(2m−12)`). Likewise `cot_e7_exp` holds for every `m`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta12
import TDLean.Spectral.BaselZeta14Poly

namespace TDLean.Spectral.BaselZeta14

open Finset Polynomial Filter Topology
open TDLean.Spectral.BaselCotPoly (binC binC_eq_choose)
open TDLean.Spectral.BaselVieta
open TDLean.Spectral.BaselZeta4 (e2 e2_eq_esymm vieta_coeff cot4_sum_all)
open TDLean.Spectral.BaselZeta6 (e3 e3_eq_esymm cot_e3_all cot_e2_all sum_cotRoots_all s6 s4
  s2 cot6_sum_all mt_eq tendsto_t G6)
open TDLean.Spectral.BaselZeta8 (e4 e4_eq_esymm cot_e4_all s8 cot8_sum_all G8)
open TDLean.Spectral.BaselZeta10 (e5 e5_eq_esymm cot_e5_all s10 cot10_sum_all G10)
open TDLean.Spectral.BaselZeta12 (e6 e6_eq_esymm cot_e6_all s12 cot12_sum_all G12)

/-! ## The seventh elementary symmetric function -/

/-- ORACLE: spectral-theory/BaselZeta14.v : e7. -/
noncomputable def e7 : List ℝ → ℝ
  | [] => 0
  | r :: p => e7 p + r * e6 p

/-- Bridge: `e7` is mathlib's `Multiset.esymm _ 7`. -/
theorem e7_eq_esymm (rs : List ℝ) : e7 rs = (rs : Multiset ℝ).esymm 7 := by
  induction rs with
  | nil => simp [e7, Multiset.esymm]
  | cons r p ih =>
    rw [e7, ih, e6_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 6, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e7_of_length_lt (rs : List ℝ) (h : rs.length < 7) : e7 rs = 0 := by
  rw [e7_eq_esymm, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using h)]
  simp

/-- ORACLE: spectral-theory/BaselZeta14.v : newton7. Newton's identity for `p₇` in terms of
`p₁ = Σ rᵢ` and `e₂, …, e₇`. -/
theorem newton7 (rs : List ℝ) :
    (rs.map fun r => r * r * r * r * r * r * r).sum =
      rs.sum ^ 7 - 7 * rs.sum ^ 5 * e2 rs + 14 * rs.sum ^ 3 * e2 rs ^ 2 +
        7 * rs.sum ^ 4 * e3 rs - 7 * rs.sum * e2 rs ^ 3 - 21 * rs.sum ^ 2 * e2 rs * e3 rs -
        7 * rs.sum ^ 3 * e4 rs + 7 * e2 rs ^ 2 * e3 rs + 7 * rs.sum * e3 rs ^ 2 +
        14 * rs.sum * e2 rs * e4 rs + 7 * rs.sum ^ 2 * e5 rs - 7 * e3 rs * e4 rs -
        7 * e2 rs * e5 rs - 7 * rs.sum * e6 rs + 7 * e7 rs := by
  induction rs with
  | nil => simp [e2, e3, e4, e5, e6, e7]
  | cons r p ih =>
    simp only [List.map_cons, List.sum_cons, e2, e3, e4, e5, e6, e7, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta14.v : PFR_eighth. The `x^{m−7}` coefficient of
`∏ (x − rᵢ)` is `−e₇`; from mathlib's `Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_eighth (rs : List ℝ) (h : 7 ≤ rs.length) :
    (PFR rs).getD (rs.length - 7) 0 = - e7 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e7_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 7) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 7) = 7 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta14.v : Plist_eighth. -/
theorem Plist_eighth (m : ℕ) (hm : 7 ≤ m) :
    (Plist m).getD (m - 7) 0 = - binC (2 * m + 1) 15 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 7 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 7) = 7 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta14.v : fact_down14. -/
theorem fact_down14 (m : ℕ) (hm : 7 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) *
        ((2 * m - 5) * ((2 * m - 6) * ((2 * m - 7) * ((2 * m - 8) * ((2 * m - 9) *
          ((2 * m - 10) * ((2 * m - 11) * ((2 * m - 12) * ((2 * m - 13) *
            (2 * m - 14).factorial))))))))))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  rw [show 2 * (k + 7) = 2 * k + 14 by ring, show 2 * k + 14 - 1 = 2 * k + 13 by omega,
    show 2 * k + 14 - 2 = 2 * k + 12 by omega, show 2 * k + 14 - 3 = 2 * k + 11 by omega,
    show 2 * k + 14 - 4 = 2 * k + 10 by omega, show 2 * k + 14 - 5 = 2 * k + 9 by omega,
    show 2 * k + 14 - 6 = 2 * k + 8 by omega, show 2 * k + 14 - 7 = 2 * k + 7 by omega,
    show 2 * k + 14 - 8 = 2 * k + 6 by omega, show 2 * k + 14 - 9 = 2 * k + 5 by omega,
    show 2 * k + 14 - 10 = 2 * k + 4 by omega, show 2 * k + 14 - 11 = 2 * k + 3 by omega,
    show 2 * k + 14 - 12 = 2 * k + 2 by omega, show 2 * k + 14 - 13 = 2 * k + 1 by omega,
    show 2 * k + 14 - 14 = 2 * k by omega]
  simp [Nat.factorial_succ]

/-- ORACLE: spectral-theory/BaselZeta14.v : C_ratio15. -/
theorem C_ratio15 (m : ℕ) (hm : 7 ≤ m) :
    binC (2 * m + 1) 15 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) *
        (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) *
          (2 * m - 12) * (2 * m - 13) / 1307674368000 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  have h15 : (2 * (k + 7) + 1).choose 15 * 1307674368000 =
      (2 * k + 15) * (2 * k + 14) * (2 * k + 13) * (2 * k + 12) * (2 * k + 11) *
        (2 * k + 10) * (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) *
          (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
    rw [show 2 * (k + 7) + 1 = 2 * k + 15 by ring,
      show (1307674368000 : ℕ) = Nat.factorial 15 by decide,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show 2 * k + 15 - 14 = 2 * k + 1 by omega, show 2 * k + 15 - 13 = 2 * k + 2 by omega,
      show 2 * k + 15 - 12 = 2 * k + 3 by omega, show 2 * k + 15 - 11 = 2 * k + 4 by omega,
      show 2 * k + 15 - 10 = 2 * k + 5 by omega, show 2 * k + 15 - 9 = 2 * k + 6 by omega,
      show 2 * k + 15 - 8 = 2 * k + 7 by omega, show 2 * k + 15 - 7 = 2 * k + 8 by omega,
      show 2 * k + 15 - 6 = 2 * k + 9 by omega, show 2 * k + 15 - 5 = 2 * k + 10 by omega,
      show 2 * k + 15 - 4 = 2 * k + 11 by omega, show 2 * k + 15 - 3 = 2 * k + 12 by omega,
      show 2 * k + 15 - 2 = 2 * k + 13 by omega, show 2 * k + 15 - 1 = 2 * k + 14 by omega,
      show 2 * k + 15 - 0 = 2 * k + 15 by omega]
    ring
  have h15' : ((2 * (k + 7) + 1).choose 15 : ℝ) =
      (2 * k + 15) * (2 * k + 14) * (2 * k + 13) * (2 * k + 12) * (2 * k + 11) *
        (2 * k + 10) * (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) *
          (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 1307674368000 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast h15
  rw [h15']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta14.v : cot_e7. `e₇` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e7 (m : ℕ) (hm : 7 ≤ m) :
    e7 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) *
        (2 * m - 11) * (2 * m - 12) * (2 * m - 13) / 1307674368000 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 7)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_eighth _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_eighth m hm,
    Plist_leading] at hV
  rw [← C_ratio15 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e7` for every `m` (both sides vanish for `m < 7`). -/
theorem cot_e7_all (m : ℕ) :
    e7 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) *
        (2 * m - 11) * (2 * m - 12) * (2 * m - 13) / 1307674368000 := by
  rcases lt_or_ge m 7 with h | h
  · rw [e7_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e7 m h

/-- ORACLE: spectral-theory/BaselZeta14.v : cot_e7_exp. (`7 ≤ m` unnecessary.) -/
theorem cot_e7_exp (m : ℕ) (_hm : 7 ≤ m) :
    e7 (cotRoots m) = (16384 * (m : ℝ) ^ 14 - 745472 * m ^ 13 + 15282176 * m ^ 12 -
      186554368 * m ^ 11 + 1509860352 * m ^ 10 - 8534862336 * m ^ 9 + 34569337088 * m ^ 8 -
      101240723584 * m ^ 7 + 213511602304 * m ^ 6 - 318646520192 * m ^ 5 +
      325020049536 * m ^ 4 - 212773736448 * m ^ 3 + 79211036160 * m ^ 2 -
      12454041600 * m) / 1307674368000 := by
  rw [cot_e7_all]; ring

theorem sum_cotRoots_pow7 (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r * r * r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 14 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot14_sum`. -/
noncomputable def s14 (m : ℕ) : ℝ :=
  (491520 * (m : ℝ) ^ 14 + 3440640 * m ^ 13 + 5521408 * m ^ 12 - 11599872 * m ^ 11 -
    33297408 * m ^ 10 + 21847040 * m ^ 9 + 87991296 * m ^ 8 - 47290368 * m ^ 7 -
    139644800 * m ^ 6 + 113541504 * m ^ 5 + 113995584 * m ^ 4 - 198457344 * m ^ 3 +
    101829150 * m ^ 2 - 18243225 * m) / 273648375

set_option maxHeartbeats 4000000 in
-- normalising a degree-14 polynomial identity with large numerals
/-- Finding: `cot14_sum` holds for every `m` (stated with `range m`). The last step is the
Rocq polynomial identity `BaselZeta14Poly.cot14_poly_id`. -/
theorem cot14_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 14 =
      s14 m := by
  rw [← sum_cotRoots_pow7, newton7, sum_cotRoots_all, cot_e2_all, cot_e3_all, cot_e4_all,
    cot_e5_all, cot_e6_all, cot_e7_all, s14]
  have h := BaselZeta14Poly.cot14_poly_id (m : ℝ)
  unfold BaselZeta14Poly.rhs at h
  linear_combination h

/-- ORACLE: spectral-theory/BaselZeta14.v : cot14_sum.
`Σ_{k=1}^m cot¹⁴(kπ/(2m+1)) = (491520m¹⁴ + … − 18243225m)/273648375` (Coq's
`sum_f_R0 _ (m-1)`). The hypothesis `7 ≤ m` is unnecessary (`cot14_sum_all`). -/
theorem cot14_sum (m : ℕ) (hm : 7 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 14 =
      (491520 * (m : ℝ) ^ 14 + 3440640 * m ^ 13 + 5521408 * m ^ 12 - 11599872 * m ^ 11 -
        33297408 * m ^ 10 + 21847040 * m ^ 9 + 87991296 * m ^ 8 - 47290368 * m ^ 7 -
        139644800 * m ^ 6 + 113541504 * m ^ 5 + 113995584 * m ^ 4 - 198457344 * m ^ 3 +
        101829150 * m ^ 2 - 18243225 * m) / 273648375 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot14_sum_all m

/-! ## Beyond the Rocq file: ζ(14) = 2π¹⁴/18243225 -/

/-- `Σ_{k<m} 1/(k+1)¹⁴`. -/
noncomputable def zpart14 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 14)⁻¹

/-- The sandwich `S₁₄ ≤ (2m+1)¹⁴/π¹⁴ · Σ_{k<m} 1/(k+1)¹⁴ ≤ S₁₄ + 7S₁₂ + 21S₁₀ + 35S₈ + 35S₆
+ 21S₄ + 7S₂ + m`. -/
theorem zpart14_bounds (m : ℕ) :
    s14 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 14 / Real.pi ^ 14 * zpart14 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 14 / Real.pi ^ 14 * zpart14 m ≤
        s14 m + 7 * s12 m + 21 * s10 m + 35 * s8 m + 35 * s6 m + 21 * s4 m + 7 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 14 =
      c ^ 14 / Real.pi ^ 14 * (((k + 1 : ℕ) : ℝ) ^ 14)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 14 = c ^ 14 / Real.pi ^ 14 * zpart14 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 14 ≤ 1 / theta m (k + 1) ^ 14 ∧
      1 / theta m (k + 1) ^ 14 ≤ Real.cot (theta m (k + 1)) ^ 14 +
        7 * Real.cot (theta m (k + 1)) ^ 12 + 21 * Real.cot (theta m (k + 1)) ^ 10 +
        35 * Real.cot (theta m (k + 1)) ^ 8 + 35 * Real.cot (theta m (k + 1)) ^ 6 +
        21 * Real.cot (theta m (k + 1)) ^ 4 + 7 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e14 : 1 / t ^ 14 = (1 / t ^ 2) ^ 7 := by ring
    have e14' : Real.cot t ^ 14 + 7 * Real.cot t ^ 12 + 21 * Real.cot t ^ 10 +
        35 * Real.cot t ^ 8 + 35 * Real.cot t ^ 6 + 21 * Real.cot t ^ 4 +
        7 * Real.cot t ^ 2 + 1 = (1 + q) ^ 7 := by
      simp only [q]; ring
    have e14'' : Real.cot t ^ 14 = q ^ 7 := by simp only [q]; ring
    rw [e14, e14', e14'']
    exact ⟨pow_le_pow_left₀ hq lo.le 7,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 7⟩
  have hs14 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 14 = s14 m := cot14_sum_all m
  have hs12 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 12 = s12 m := cot12_sum_all m
  have hs10 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 10 = s10 m := cot10_sum_all m
  have hs8 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 8 = s8 m := cot8_sum_all m
  have hs6 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 6 = s6 m := cot6_sum_all m
  have hs4 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 4 = s4 m := cot4_sum_all m
  have hs2 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 2 = s2 m := cot_sq_sum_range m
  rw [← hS]
  constructor
  · rw [← hs14]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      ← mul_sum, hs14, hs12, hs10, hs8, hs6, hs4, hs2]; simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G14 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (491520 * a ^ 14 + 3440640 * a ^ 13 * t + 5521408 * a ^ 12 * t ^ 2 -
    11599872 * a ^ 11 * t ^ 3 - 33297408 * a ^ 10 * t ^ 4 + 21847040 * a ^ 9 * t ^ 5 +
    87991296 * a ^ 8 * t ^ 6 - 47290368 * a ^ 7 * t ^ 7 - 139644800 * a ^ 6 * t ^ 8 +
    113541504 * a ^ 5 * t ^ 9 + 113995584 * a ^ 4 * t ^ 10 - 198457344 * a ^ 3 * t ^ 11 +
    101829150 * a ^ 2 * t ^ 12 - 18243225 * a * t ^ 13) / 273648375

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H14 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  7 * t ^ 2 * G12 t + 21 * t ^ 4 * G10 t + 35 * t ^ 6 * G8 t + 35 * t ^ 8 * G6 t +
    21 * t ^ 10 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    7 * t ^ 12 * (a * (2 * a - t) / 3) + t ^ 13 * a

set_option maxHeartbeats 1000000 in
-- `ring` on a degree-14 polynomial in `t`
theorem lower14_eq (m : ℕ) :
    Real.pi ^ 14 / ((2 * m + 1 : ℕ) : ℝ) ^ 14 * s14 m =
      Real.pi ^ 14 * G14 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 14 / ((2 * m + 1 : ℕ) : ℝ) ^ 14 = Real.pi ^ 14 * t ^ 14 := by
    simp only [t]; field_simp
  rw [h1, G14, ← mt_eq m, mul_assoc]; congr 1; simp only [s14]; ring

set_option maxHeartbeats 2000000 in
-- `ring` on a degree-14 polynomial in `t`
theorem upper14_eq (m : ℕ) :
    Real.pi ^ 14 / ((2 * m + 1 : ℕ) : ℝ) ^ 14 *
        (s14 m + 7 * s12 m + 21 * s10 m + 35 * s8 m + 35 * s6 m + 21 * s4 m + 7 * s2 m + m) =
      Real.pi ^ 14 * (G14 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H14 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 14 / ((2 * m + 1 : ℕ) : ℝ) ^ 14 = Real.pi ^ 14 * t ^ 14 := by
    simp only [t]; field_simp
  rw [h1, G14, H14, G12, G10, G8, G6, ← mt_eq m, mul_assoc]; congr 1
  simp only [s14, s12, s10, s8, s6, s4, s2]; ring

theorem G14_cont : Continuous G14 := by unfold G14; fun_prop
theorem H14_cont : Continuous H14 := by unfold H14 G12 G10 G8 G6; fun_prop

/-- The partial sums of `Σ 1/n¹⁴` tend to `2π¹⁴/18243225` (not in the Rocq file). -/
theorem zeta14_partial_tendsto :
    Tendsto zpart14 atTop (𝓝 (2 * Real.pi ^ 14 / 18243225)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 14 * G14 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (2 * Real.pi ^ 14 / 18243225)) := by
    have := ((G14_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 14)
    convert this using 2; simp [G14]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 14 *
      (G14 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H14 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (2 * Real.pi ^ 14 / 18243225)) := by
    have := (((G14_cont.add H14_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 14)
    convert this using 2; simp [G14, H14]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 14 := by positivity
    have hp14 : 0 < Real.pi ^ 14 := by positivity
    obtain ⟨lo, hi⟩ := zpart14_bounds m
    have e : zpart14 m = Real.pi ^ 14 / ((2 * m + 1 : ℕ) : ℝ) ^ 14 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 14 / Real.pi ^ 14 * zpart14 m) := by field_simp
  · simp only []; rw [← lower14_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper14_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta14 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 14)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 14))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n¹⁴ = 2π¹⁴/18243225` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta14 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 14)⁻¹) (2 * Real.pi ^ 14 / 18243225) := by
  have h := summable_zeta14.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta14_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `14` is `2π¹⁴/18243225`. -/
theorem zetaSeries_fourteen :
    TDLean.Zeta.zetaSeries 14 = ((2 * Real.pi ^ 14 / 18243225 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta14.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (14 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta14
