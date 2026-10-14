/-
  TDLean.Spectral.BaselZeta18

  ORACLE: spectral-theory/BaselZeta18.v

  What the Rocq file proves. The eighteenth-power cotangent sum
    `Σ_{k=1}^m cot¹⁸(kπ/(2m+1))`
    `  = (57497354240m¹⁸ + 517476188160m¹⁷ + … − 10257709336875m)/194896477400625`
  (`cot18_sum`, `9 ≤ m`), from Newton's identity for `p₉` (`newton9`, 31 terms), the
  `x^{m−9}` coefficient of `∏ (x − rᵢ)` being `−e₉` (`PFR_tenth`, sign `(−1)⁹`), the `x^{m−9}`
  coefficient of the Basel polynomial being `−C(2m+1,19)` (`Plist_tenth`) and binomial
  arithmetic (`fact_down18`, `C_ratio19`), giving `e₉` of the roots `cot²(kπ/(2m+1))`
  (`cot_e9`, expanded: `cot_e9_exp`); these feed the polynomial identity
  `BaselZeta18Poly.cot18_poly_id`. Despite the header ("toward ζ(18)", "ζ(18) =
  43867π¹⁸/38979295480125"), the Rocq file proves nothing about `ζ(18)`.

  mathlib identifications.
  * `e9 rs` is `Multiset.esymm rs 9` (`e9_eq_esymm`); `PFR_tenth` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 9` through `BaselVieta.toPoly_PFR`
    (sign `(−1)⁹`).
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there); `fact_down18` is
    `Nat.factorial_succ` unfolded eighteen times.

  Beyond the Rocq file (no ORACLE tag): ζ(18) = 43867π¹⁸/38979295480125. The squeeze
  `cot¹⁸x < 1/x¹⁸ < (1 + cot²x)⁹` on `(0, π/2)` (`BaselTrig.cot_sq_bounds`), summed with
  `cot18_sum_all` and the ζ(2)…ζ(16) cotangent sums of waves 4–10, sandwiches
  `Σ_{k<m} 1/(k+1)¹⁸`; the bounds are polynomials in `t = 1/(2m+1)` (`lower18_eq`,
  `upper18_eq`) tending to `43867π¹⁸/38979295480125` (`zeta18_partial_tendsto`,
  `hasSum_zeta18`), and the repository's from-scratch Dirichlet series has
  `TDLean.Zeta.zetaSeries 18 = 43867π¹⁸/38979295480125` (`zetaSeries_eighteen`). No
  `ZetaValues` / `LSeries`.

  Findings. All statements are true as stated. `cot18_sum`'s hypothesis `9 ≤ m` is not
  needed: it holds for every `m` (`cot18_sum_all`; `cot_e9_all` holds for all `m` because
  `e₉` of a list of length `< 9` is `0` and the right side has the factor
  `2m(2m−2)⋯(2m−16)`). Likewise `cot_e9_exp` holds for every `m`. The Rocq file stops at the
  cotangent sum; it does not contain the limit.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta16
import TDLean.Spectral.BaselZeta18Poly

namespace TDLean.Spectral.BaselZeta18

open Finset Polynomial Filter Topology
open TDLean.Spectral.BaselCotPoly (binC binC_eq_choose)
open TDLean.Spectral.BaselVieta
open TDLean.Spectral.BaselZeta4 (e2 e2_eq_esymm vieta_coeff cot4_sum_all)
open TDLean.Spectral.BaselZeta6 (e3 e3_eq_esymm cot_e3_all cot_e2_all sum_cotRoots_all s6 s4
  s2 cot6_sum_all mt_eq tendsto_t G6)
open TDLean.Spectral.BaselZeta8 (e4 e4_eq_esymm cot_e4_all s8 cot8_sum_all G8)
open TDLean.Spectral.BaselZeta10 (e5 e5_eq_esymm cot_e5_all s10 cot10_sum_all G10)
open TDLean.Spectral.BaselZeta12 (e6 e6_eq_esymm cot_e6_all s12 cot12_sum_all G12)
open TDLean.Spectral.BaselZeta14 (e7 e7_eq_esymm cot_e7_all s14 cot14_sum_all G14)
open TDLean.Spectral.BaselZeta16 (e8 e8_eq_esymm cot_e8_all s16 cot16_sum_all G16)

/-! ## The ninth elementary symmetric function -/

/-- ORACLE: spectral-theory/BaselZeta18.v : e9. -/
noncomputable def e9 : List ℝ → ℝ
  | [] => 0
  | r :: p => e9 p + r * e8 p

/-- Bridge: `e9` is mathlib's `Multiset.esymm _ 9`. -/
theorem e9_eq_esymm (rs : List ℝ) : e9 rs = (rs : Multiset ℝ).esymm 9 := by
  induction rs with
  | nil => simp [e9, Multiset.esymm]
  | cons r p ih =>
    rw [e9, ih, e8_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 8, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e9_of_length_lt (rs : List ℝ) (h : rs.length < 9) : e9 rs = 0 := by
  rw [e9_eq_esymm, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using h)]
  simp

set_option maxHeartbeats 4000000 in
-- `ring` on Newton's identity for `p₉` (31 terms)
/-- ORACLE: spectral-theory/BaselZeta18.v : newton9. Newton's identity for `p₉` in terms of
`p₁ = Σ rᵢ` and `e₂, …, e₉`. -/
theorem newton9 (rs : List ℝ) :
    (rs.map fun r => r * r * r * r * r * r * r * r * r).sum =
      rs.sum ^ 9 - 9 * rs.sum ^ 7 * e2 rs + 27 * rs.sum ^ 5 * e2 rs ^ 2 + 9 * rs.sum ^ 6 * e3 rs -
        30 * rs.sum ^ 3 * e2 rs ^ 3 - 45 * rs.sum ^ 4 * e2 rs * e3 rs - 9 * rs.sum ^ 5 * e4 rs + 9
        * rs.sum * e2 rs ^ 4 + 54 * rs.sum ^ 2 * e2 rs ^ 2 * e3 rs + 18 * rs.sum ^ 3 * e3 rs ^ 2 +
        36 * rs.sum ^ 3 * e2 rs * e4 rs + 9 * rs.sum ^ 4 * e5 rs - 9 * e2 rs ^ 3 * e3 rs - 27 *
        rs.sum * e2 rs * e3 rs ^ 2 - 27 * rs.sum * e2 rs ^ 2 * e4 rs - 27 * rs.sum ^ 2 * e3 rs * e4
        rs - 27 * rs.sum ^ 2 * e2 rs * e5 rs - 9 * rs.sum ^ 3 * e6 rs + 3 * e3 rs ^ 3 + 18 * e2 rs
        * e3 rs * e4 rs + 9 * e2 rs ^ 2 * e5 rs + 9 * rs.sum * e4 rs ^ 2 + 18 * rs.sum * e3 rs * e5
        rs + 18 * rs.sum * e2 rs * e6 rs + 9 * rs.sum ^ 2 * e7 rs - 9 * e4 rs * e5 rs - 9 * e3 rs *
        e6 rs - 9 * e2 rs * e7 rs - 9 * rs.sum * e8 rs + 9 * e9 rs := by
  induction rs with
  | nil => simp [e2, e3, e4, e5, e6, e7, e8, e9]
  | cons r p ih =>
    simp only [List.map_cons, List.sum_cons, e2, e3, e4, e5, e6, e7, e8, e9, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta18.v : PFR_tenth. The `x^{m−9}` coefficient of
`∏ (x − rᵢ)` is `−e₉`; from mathlib's `Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_tenth (rs : List ℝ) (h : 9 ≤ rs.length) :
    (PFR rs).getD (rs.length - 9) 0 = - e9 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e9_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 9) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 9) = 9 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta18.v : Plist_tenth. -/
theorem Plist_tenth (m : ℕ) (hm : 9 ≤ m) :
    (Plist m).getD (m - 9) 0 = - binC (2 * m + 1) 19 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 9 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 9) = 9 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta18.v : fact_down18. -/
theorem fact_down18 (m : ℕ) (hm : 9 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) * ((2 * m - 5) * ((2 * m -
        6) * ((2 * m - 7) * ((2 * m - 8) * ((2 * m - 9) * ((2 * m - 10) * ((2 * m - 11) * ((2 * m -
        12) * ((2 * m - 13) * ((2 * m - 14) * ((2 * m - 15) * ((2 * m - 16) * ((2 * m - 17) * (2 *
        m - 18).factorial))))))))))))))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  rw [show 2 * (k + 9) = 2 * k + 18 by ring, show 2 * k + 18 - 1 = 2 * k + 17 by omega, show 2 * k
    + 18 - 2 = 2 * k + 16 by omega, show 2 * k + 18 - 3 = 2 * k + 15 by omega, show 2 * k + 18 - 4
    = 2 * k + 14 by omega, show 2 * k + 18 - 5 = 2 * k + 13 by omega, show 2 * k + 18 - 6 = 2 * k +
    12 by omega, show 2 * k + 18 - 7 = 2 * k + 11 by omega, show 2 * k + 18 - 8 = 2 * k + 10 by
    omega, show 2 * k + 18 - 9 = 2 * k + 9 by omega, show 2 * k + 18 - 10 = 2 * k + 8 by omega,
    show 2 * k + 18 - 11 = 2 * k + 7 by omega, show 2 * k + 18 - 12 = 2 * k + 6 by omega, show 2 *
    k + 18 - 13 = 2 * k + 5 by omega, show 2 * k + 18 - 14 = 2 * k + 4 by omega, show 2 * k + 18 -
    15 = 2 * k + 3 by omega, show 2 * k + 18 - 16 = 2 * k + 2 by omega, show 2 * k + 18 - 17 = 2 *
    k + 1 by omega, show 2 * k + 18 - 18 = 2 * k by omega]
  simp [Nat.factorial_succ]

set_option maxHeartbeats 2000000 in
-- casting a product of nineteen factors to `ℝ`
/-- ORACLE: spectral-theory/BaselZeta18.v : C_ratio19. -/
theorem C_ratio19 (m : ℕ) (hm : 9 ≤ m) :
    binC (2 * m + 1) 19 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) * (2 * m -
        6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) * (2 * m - 12) *
        (2 * m - 13) * (2 * m - 14) * (2 * m - 15) * (2 * m - 16) * (2 * m - 17) /
        121645100408832000 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  have h19 : (2 * (k + 9) + 1).choose 19 * 121645100408832000 = (2 * k + 19) * (2 * k + 18) * (2 *
      k + 17) * (2 * k + 16) * (2 * k + 15) * (2 * k + 14) * (2 * k + 13) * (2 * k + 12) * (2 * k +
      11) * (2 * k + 10) * (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2
      * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
    rw [show 2 * (k + 9) + 1 = 2 * k + 19 by ring,
      show (121645100408832000 : ℕ) = Nat.factorial 19 by decide,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show 2 * k + 19 - 18 = 2 * k + 1 by omega, show 2 * k + 19 - 17 = 2 * k + 2 by omega, show
      2 * k + 19 - 16 = 2 * k + 3 by omega, show 2 * k + 19 - 15 = 2 * k + 4 by omega, show 2 * k +
      19 - 14 = 2 * k + 5 by omega, show 2 * k + 19 - 13 = 2 * k + 6 by omega, show 2 * k + 19 - 12
      = 2 * k + 7 by omega, show 2 * k + 19 - 11 = 2 * k + 8 by omega, show 2 * k + 19 - 10 = 2 * k
      + 9 by omega, show 2 * k + 19 - 9 = 2 * k + 10 by omega, show 2 * k + 19 - 8 = 2 * k + 11 by
      omega, show 2 * k + 19 - 7 = 2 * k + 12 by omega, show 2 * k + 19 - 6 = 2 * k + 13 by omega,
      show 2 * k + 19 - 5 = 2 * k + 14 by omega, show 2 * k + 19 - 4 = 2 * k + 15 by omega, show 2
      * k + 19 - 3 = 2 * k + 16 by omega, show 2 * k + 19 - 2 = 2 * k + 17 by omega, show 2 * k +
      19 - 1 = 2 * k + 18 by omega, show 2 * k + 19 - 0 = 2 * k + 19 by omega]
    ring
  have h19' : ((2 * (k + 9) + 1).choose 19 : ℝ) = (2 * k + 19) * (2 * k + 18) * (2 * k + 17) * (2 *
      k + 16) * (2 * k + 15) * (2 * k + 14) * (2 * k + 13) * (2 * k + 12) * (2 * k + 11) * (2 * k +
      10) * (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2
      * k + 3) * (2 * k + 2) * (2 * k + 1) / 121645100408832000 := by
    rw [eq_div_iff (by norm_num)]
    have h := congrArg (Nat.cast : ℕ → ℝ) h19
    push_cast at h
    linarith
  rw [h19']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta18.v : cot_e9. `e₉` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e9 (m : ℕ) (hm : 9 ≤ m) :
    e9 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m
      - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) *
      (2 * m - 12) * (2 * m - 13) * (2 * m - 14) * (2 * m - 15) * (2 * m - 16) * (2 * m - 17) /
      121645100408832000 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 9)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_tenth _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_tenth m hm,
    Plist_leading] at hV
  rw [← C_ratio19 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e9` for every `m` (both sides vanish for `m < 9`). -/
theorem cot_e9_all (m : ℕ) :
    e9 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m
      - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) *
      (2 * m - 12) * (2 * m - 13) * (2 * m - 14) * (2 * m - 15) * (2 * m - 16) * (2 * m - 17) /
      121645100408832000 := by
  rcases lt_or_ge m 9 with h | h
  · rw [e9_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e9 m h

/-- ORACLE: spectral-theory/BaselZeta18.v : cot_e9_exp. (`9 ≤ m` unnecessary.) -/
theorem cot_e9_exp (m : ℕ) (_hm : 9 ≤ m) :
    e9 (cotRoots m) = (262144 * (m : ℝ) ^ 18 - 20054016 * m ^ 17 + 708575232 * m ^ 16 - 15341322240
      * m ^ 15 + 227681599488 * m ^ 14 - 2454739402752 * m ^ 13 + 19878800441344 * m ^ 12 -
      123295117271040 * m ^ 11 + 591795092308992 * m ^ 10 - 2205749914587648 * m ^ 9 +
      6367192396271616 * m ^ 8 - 14109243671577600 * m ^ 7 + 23616809551000576 * m ^ 6 -
      29097596987011584 * m ^ 5 + 25333023611639808 * m ^ 4 - 14572819556997120 * m ^ 3 +
      4893622362316800 * m ^ 2 - 711374856192000 * m) / 121645100408832000 := by
  rw [cot_e9_all]; ring

theorem sum_cotRoots_pow9 (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r * r * r * r * r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 18 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot18_sum`. -/
noncomputable def s18 (m : ℕ) : ℝ :=
  (57497354240 * (m : ℝ) ^ 18 + 517476188160 * m ^ 17 + 1348049829888 * m ^ 16 - 945061625856 * m ^
    15 - 8729222676480 * m ^ 14 - 3512869355520 * m ^ 13 + 27870040670208 * m ^ 12 + 17404258222080
    * m ^ 11 - 63854225021952 * m ^ 10 - 30585496898560 * m ^ 9 + 114647373646848 * m ^ 8 +
    11944485550080 * m ^ 7 - 151382565118080 * m ^ 6 + 58945806642816 * m ^ 5 + 114858861928128 * m
    ^ 4 - 140954177203200 * m ^ 3 + 62637378970950 * m ^ 2 - 10257709336875 * m) / 194896477400625

set_option maxHeartbeats 16000000 in
-- normalising a degree-18 polynomial identity with large numerals
/-- Finding: `cot18_sum` holds for every `m` (stated with `range m`). The last step is the
Rocq polynomial identity `BaselZeta18Poly.cot18_poly_id`. -/
theorem cot18_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 18 =
      s18 m := by
  rw [← sum_cotRoots_pow9, newton9, sum_cotRoots_all, cot_e2_all, cot_e3_all, cot_e4_all,
    cot_e5_all, cot_e6_all, cot_e7_all, cot_e8_all, cot_e9_all, s18]
  have h := BaselZeta18Poly.cot18_poly_id (m : ℝ)
  unfold BaselZeta18Poly.rhs at h
  linear_combination h

/-- ORACLE: spectral-theory/BaselZeta18.v : cot18_sum.
`Σ_{k=1}^m cot¹⁸(kπ/(2m+1)) = (57497354240m¹⁸ + … − 10257709336875m)/194896477400625` (Coq's
`sum_f_R0 _ (m-1)`). The hypothesis `9 ≤ m` is unnecessary (`cot18_sum_all`). -/
theorem cot18_sum (m : ℕ) (hm : 9 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 18 =
      (57497354240 * (m : ℝ) ^ 18 + 517476188160 * m ^ 17 + 1348049829888 * m ^ 16 - 945061625856 *
        m ^ 15 - 8729222676480 * m ^ 14 - 3512869355520 * m ^ 13 + 27870040670208 * m ^ 12 +
        17404258222080 * m ^ 11 - 63854225021952 * m ^ 10 - 30585496898560 * m ^ 9 +
        114647373646848 * m ^ 8 + 11944485550080 * m ^ 7 - 151382565118080 * m ^ 6 + 58945806642816
        * m ^ 5 + 114858861928128 * m ^ 4 - 140954177203200 * m ^ 3 + 62637378970950 * m ^ 2 -
        10257709336875 * m) / 194896477400625 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot18_sum_all m

/-! ## Beyond the Rocq file: ζ(18) = 43867π¹⁸/38979295480125 -/

/-- `Σ_{k<m} 1/(k+1)¹⁸`. -/
noncomputable def zpart18 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 18)⁻¹

/-- The sandwich `S₁₈ ≤ (2m+1)¹⁸/π¹⁸ · Σ_{k<m} 1/(k+1)¹⁸ ≤ S₁₈ + 9S₁₆ + 36S₁₄ + 84S₁₂ + 126S₁₀
+ 126S₈ + 84S₆ + 36S₄ + 9S₂ + m`. -/
theorem zpart18_bounds (m : ℕ) :
    s18 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 18 / Real.pi ^ 18 * zpart18 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 18 / Real.pi ^ 18 * zpart18 m ≤
        s18 m + 9 * s16 m + 36 * s14 m + 84 * s12 m + 126 * s10 m + 126 * s8 m + 84 * s6 m +
          36 * s4 m + 9 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 18 =
      c ^ 18 / Real.pi ^ 18 * (((k + 1 : ℕ) : ℝ) ^ 18)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 18 = c ^ 18 / Real.pi ^ 18 * zpart18 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 18 ≤ 1 / theta m (k + 1) ^ 18 ∧
      1 / theta m (k + 1) ^ 18 ≤ Real.cot (theta m (k + 1)) ^ 18 +
        9 * Real.cot (theta m (k + 1)) ^ 16 + 36 * Real.cot (theta m (k + 1)) ^ 14 +
        84 * Real.cot (theta m (k + 1)) ^ 12 + 126 * Real.cot (theta m (k + 1)) ^ 10 +
        126 * Real.cot (theta m (k + 1)) ^ 8 + 84 * Real.cot (theta m (k + 1)) ^ 6 +
        36 * Real.cot (theta m (k + 1)) ^ 4 + 9 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e18 : 1 / t ^ 18 = (1 / t ^ 2) ^ 9 := by ring
    have e18' : Real.cot t ^ 18 + 9 * Real.cot t ^ 16 + 36 * Real.cot t ^ 14 +
        84 * Real.cot t ^ 12 + 126 * Real.cot t ^ 10 + 126 * Real.cot t ^ 8 +
        84 * Real.cot t ^ 6 + 36 * Real.cot t ^ 4 + 9 * Real.cot t ^ 2 + 1 = (1 + q) ^ 9 := by
      simp only [q]; ring
    have e18'' : Real.cot t ^ 18 = q ^ 9 := by simp only [q]; ring
    rw [e18, e18', e18'']
    exact ⟨pow_le_pow_left₀ hq lo.le 9,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 9⟩
  have hs18 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 18 = s18 m := cot18_sum_all m
  have hs16 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 16 = s16 m := cot16_sum_all m
  have hs14 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 14 = s14 m := cot14_sum_all m
  have hs12 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 12 = s12 m := cot12_sum_all m
  have hs10 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 10 = s10 m := cot10_sum_all m
  have hs8 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 8 = s8 m := cot8_sum_all m
  have hs6 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 6 = s6 m := cot6_sum_all m
  have hs4 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 4 = s4 m := cot4_sum_all m
  have hs2 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 2 = s2 m := cot_sq_sum_range m
  rw [← hS]
  constructor
  · rw [← hs18]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    simp only [sum_add_distrib, ← mul_sum, hs18, hs16, hs14, hs12, hs10, hs8, hs6, hs4, hs2]
    simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G18 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (57497354240 * a ^ 18 + 517476188160 * a ^ 17 * t + 1348049829888 * a ^ 16 * t ^ 2 - 945061625856
    * a ^ 15 * t ^ 3 - 8729222676480 * a ^ 14 * t ^ 4 - 3512869355520 * a ^ 13 * t ^ 5 +
    27870040670208 * a ^ 12 * t ^ 6 + 17404258222080 * a ^ 11 * t ^ 7 - 63854225021952 * a ^ 10 * t
    ^ 8 - 30585496898560 * a ^ 9 * t ^ 9 + 114647373646848 * a ^ 8 * t ^ 10 + 11944485550080 * a ^
    7 * t ^ 11 - 151382565118080 * a ^ 6 * t ^ 12 + 58945806642816 * a ^ 5 * t ^ 13 +
    114858861928128 * a ^ 4 * t ^ 14 - 140954177203200 * a ^ 3 * t ^ 15 + 62637378970950 * a ^ 2 *
    t ^ 16 - 10257709336875 * a * t ^ 17) / 194896477400625

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H18 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  9 * t ^ 2 * G16 t + 36 * t ^ 4 * G14 t + 84 * t ^ 6 * G12 t + 126 * t ^ 8 * G10 t +
    126 * t ^ 10 * G8 t + 84 * t ^ 12 * G6 t +
    36 * t ^ 14 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    9 * t ^ 16 * (a * (2 * a - t) / 3) + t ^ 17 * a

set_option maxHeartbeats 4000000 in
-- `ring` on a degree-18 polynomial in `t`
theorem lower18_eq (m : ℕ) :
    Real.pi ^ 18 / ((2 * m + 1 : ℕ) : ℝ) ^ 18 * s18 m =
      Real.pi ^ 18 * G18 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 18 / ((2 * m + 1 : ℕ) : ℝ) ^ 18 = Real.pi ^ 18 * t ^ 18 := by
    simp only [t]; field_simp
  rw [h1, G18, ← mt_eq m, mul_assoc]; congr 1; simp only [s18]; ring

set_option maxHeartbeats 8000000 in
-- `ring` on a degree-18 polynomial in `t`
theorem upper18_eq (m : ℕ) :
    Real.pi ^ 18 / ((2 * m + 1 : ℕ) : ℝ) ^ 18 *
        (s18 m + 9 * s16 m + 36 * s14 m + 84 * s12 m + 126 * s10 m + 126 * s8 m + 84 * s6 m +
          36 * s4 m + 9 * s2 m + m) =
      Real.pi ^ 18 * (G18 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H18 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 18 / ((2 * m + 1 : ℕ) : ℝ) ^ 18 = Real.pi ^ 18 * t ^ 18 := by
    simp only [t]; field_simp
  rw [h1, G18, H18, G16, G14, G12, G10, G8, G6, ← mt_eq m, mul_assoc]; congr 1
  simp only [s18, s16, s14, s12, s10, s8, s6, s4, s2]; ring

theorem G18_cont : Continuous G18 := by unfold G18; fun_prop
theorem H18_cont : Continuous H18 := by unfold H18 G16 G14 G12 G10 G8 G6; fun_prop

/-- The partial sums of `Σ 1/n¹⁸` tend to `43867π¹⁸/38979295480125` (not in the Rocq file). -/
theorem zeta18_partial_tendsto :
    Tendsto zpart18 atTop (𝓝 (43867 * Real.pi ^ 18 / 38979295480125)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 18 * G18 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (43867 * Real.pi ^ 18 / 38979295480125)) := by
    have := ((G18_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 18)
    convert this using 2; simp [G18]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 18 *
      (G18 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H18 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (43867 * Real.pi ^ 18 / 38979295480125)) := by
    have := (((G18_cont.add H18_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 18)
    convert this using 2; simp [G18, H18]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 18 := by positivity
    have hp18 : 0 < Real.pi ^ 18 := by positivity
    obtain ⟨lo, hi⟩ := zpart18_bounds m
    have e : zpart18 m = Real.pi ^ 18 / ((2 * m + 1 : ℕ) : ℝ) ^ 18 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 18 / Real.pi ^ 18 * zpart18 m) := by field_simp
  · simp only []; rw [← lower18_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper18_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta18 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 18)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 18))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n¹⁸ = 43867π¹⁸/38979295480125` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta18 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 18)⁻¹)
      (43867 * Real.pi ^ 18 / 38979295480125) := by
  have h := summable_zeta18.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta18_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `18` is `43867π¹⁸/38979295480125`. -/
theorem zetaSeries_eighteen :
    TDLean.Zeta.zetaSeries 18 = ((43867 * Real.pi ^ 18 / 38979295480125 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta18.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (18 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta18
