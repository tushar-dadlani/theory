/-
  TDLean.Spectral.BaselZeta16

  ORACLE: spectral-theory/BaselZeta16.v

  What the Rocq file proves. The sixteenth-power cotangent sum
    `Σ_{k=1}^m cot¹⁶(kπ/(2m+1))`
    `  = (355565568m¹⁶ + 2844524544m¹⁵ + … + 28733079375m)/488462349375`
  (`cot16_sum`, `8 ≤ m`), from Newton's identity for `p₈` (`newton8`), the `x^{m−8}`
  coefficient of `∏ (x − rᵢ)` being `e₈` (`PFR_ninth`, sign `(−1)⁸`), the `x^{m−8}`
  coefficient of the Basel polynomial being `C(2m+1,17)` (`Plist_ninth`) and binomial
  arithmetic (`fact_down16`, `C_ratio17`), giving `e₈` of the roots `cot²(kπ/(2m+1))`
  (`cot_e8`, expanded: `cot_e8_exp`); these feed the polynomial identity
  `BaselZeta16Poly.cot16_poly_id`. Despite the header ("toward ζ(16)", "ζ(16) =
  3617π¹⁶/325641566250"), the Rocq file proves nothing about `ζ(16)`.

  mathlib identifications.
  * `e8 rs` is `Multiset.esymm rs 8` (`e8_eq_esymm`); `PFR_ninth` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 8` through `BaselVieta.toPoly_PFR`.
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there); `fact_down16` is
    `Nat.factorial_succ` unfolded sixteen times.

  Beyond the Rocq file (no ORACLE tag): ζ(16) = 3617π¹⁶/325641566250. The squeeze
  `cot¹⁶x < 1/x¹⁶ < (1 + cot²x)⁸` on `(0, π/2)` (`BaselTrig.cot_sq_bounds`), summed with
  `cot16_sum_all` and the ζ(2)…ζ(14) cotangent sums of waves 4–9, sandwiches
  `Σ_{k<m} 1/(k+1)¹⁶`; the bounds are polynomials in `t = 1/(2m+1)` (`lower16_eq`,
  `upper16_eq`) tending to `3617π¹⁶/325641566250` (`zeta16_partial_tendsto`,
  `hasSum_zeta16`), and the repository's from-scratch Dirichlet series has
  `TDLean.Zeta.zetaSeries 16 = 3617π¹⁶/325641566250` (`zetaSeries_sixteen`). No
  `ZetaValues` / `LSeries`.

  Findings. All statements are true as stated. `cot16_sum`'s hypothesis `8 ≤ m` is not
  needed: it holds for every `m` (`cot16_sum_all`; `cot_e8_all` holds for all `m` because
  `e₈` of a list of length `< 8` is `0` and the right side has the factor
  `2m(2m−2)⋯(2m−14)`). Likewise `cot_e8_exp` holds for every `m`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta14
import TDLean.Spectral.BaselZeta16Poly

namespace TDLean.Spectral.BaselZeta16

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

/-! ## The eighth elementary symmetric function -/

/-- ORACLE: spectral-theory/BaselZeta16.v : e8. -/
noncomputable def e8 : List ℝ → ℝ
  | [] => 0
  | r :: p => e8 p + r * e7 p

/-- Bridge: `e8` is mathlib's `Multiset.esymm _ 8`. -/
theorem e8_eq_esymm (rs : List ℝ) : e8 rs = (rs : Multiset ℝ).esymm 8 := by
  induction rs with
  | nil => simp [e8, Multiset.esymm]
  | cons r p ih =>
    rw [e8, ih, e7_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 7, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e8_of_length_lt (rs : List ℝ) (h : rs.length < 8) : e8 rs = 0 := by
  rw [e8_eq_esymm, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using h)]
  simp

set_option maxHeartbeats 1000000 in
-- `ring` on Newton's identity for `p₈` (22 terms)
/-- ORACLE: spectral-theory/BaselZeta16.v : newton8. Newton's identity for `p₈` in terms of
`p₁ = Σ rᵢ` and `e₂, …, e₈`. -/
theorem newton8 (rs : List ℝ) :
    (rs.map fun r => r * r * r * r * r * r * r * r).sum =
      rs.sum ^ 8 - 8 * rs.sum ^ 6 * e2 rs + 20 * rs.sum ^ 4 * e2 rs ^ 2 +
        8 * rs.sum ^ 5 * e3 rs - 16 * rs.sum ^ 2 * e2 rs ^ 3 -
        32 * rs.sum ^ 3 * e2 rs * e3 rs - 8 * rs.sum ^ 4 * e4 rs + 2 * e2 rs ^ 4 +
        24 * rs.sum * e2 rs ^ 2 * e3 rs + 12 * rs.sum ^ 2 * e3 rs ^ 2 +
        24 * rs.sum ^ 2 * e2 rs * e4 rs + 8 * rs.sum ^ 3 * e5 rs - 8 * e2 rs * e3 rs ^ 2 -
        8 * e2 rs ^ 2 * e4 rs - 16 * rs.sum * e3 rs * e4 rs - 16 * rs.sum * e2 rs * e5 rs -
        8 * rs.sum ^ 2 * e6 rs + 4 * e4 rs ^ 2 + 8 * e3 rs * e5 rs + 8 * e2 rs * e6 rs +
        8 * rs.sum * e7 rs - 8 * e8 rs := by
  induction rs with
  | nil => simp [e2, e3, e4, e5, e6, e7, e8]
  | cons r p ih =>
    simp only [List.map_cons, List.sum_cons, e2, e3, e4, e5, e6, e7, e8, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta16.v : PFR_ninth. The `x^{m−8}` coefficient of
`∏ (x − rᵢ)` is `e₈`; from mathlib's `Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_ninth (rs : List ℝ) (h : 8 ≤ rs.length) :
    (PFR rs).getD (rs.length - 8) 0 = e8 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e8_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 8) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 8) = 8 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta16.v : Plist_ninth. -/
theorem Plist_ninth (m : ℕ) (hm : 8 ≤ m) :
    (Plist m).getD (m - 8) 0 = binC (2 * m + 1) 17 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 8 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 8) = 8 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta16.v : fact_down16. -/
theorem fact_down16 (m : ℕ) (hm : 8 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) *
        ((2 * m - 5) * ((2 * m - 6) * ((2 * m - 7) * ((2 * m - 8) * ((2 * m - 9) *
          ((2 * m - 10) * ((2 * m - 11) * ((2 * m - 12) * ((2 * m - 13) *
            ((2 * m - 14) * ((2 * m - 15) * (2 * m - 16).factorial))))))))))))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  rw [show 2 * (k + 8) = 2 * k + 16 by ring, show 2 * k + 16 - 1 = 2 * k + 15 by omega,
    show 2 * k + 16 - 2 = 2 * k + 14 by omega, show 2 * k + 16 - 3 = 2 * k + 13 by omega,
    show 2 * k + 16 - 4 = 2 * k + 12 by omega, show 2 * k + 16 - 5 = 2 * k + 11 by omega,
    show 2 * k + 16 - 6 = 2 * k + 10 by omega, show 2 * k + 16 - 7 = 2 * k + 9 by omega,
    show 2 * k + 16 - 8 = 2 * k + 8 by omega, show 2 * k + 16 - 9 = 2 * k + 7 by omega,
    show 2 * k + 16 - 10 = 2 * k + 6 by omega, show 2 * k + 16 - 11 = 2 * k + 5 by omega,
    show 2 * k + 16 - 12 = 2 * k + 4 by omega, show 2 * k + 16 - 13 = 2 * k + 3 by omega,
    show 2 * k + 16 - 14 = 2 * k + 2 by omega, show 2 * k + 16 - 15 = 2 * k + 1 by omega,
    show 2 * k + 16 - 16 = 2 * k by omega]
  simp [Nat.factorial_succ]

set_option maxHeartbeats 1000000 in
-- casting a product of seventeen factors to `ℝ`
/-- ORACLE: spectral-theory/BaselZeta16.v : C_ratio17. -/
theorem C_ratio17 (m : ℕ) (hm : 8 ≤ m) :
    binC (2 * m + 1) 17 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) *
        (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) *
          (2 * m - 12) * (2 * m - 13) * (2 * m - 14) * (2 * m - 15) / 355687428096000 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  have h17 : (2 * (k + 8) + 1).choose 17 * 355687428096000 =
      (2 * k + 17) * (2 * k + 16) * (2 * k + 15) * (2 * k + 14) * (2 * k + 13) *
        (2 * k + 12) * (2 * k + 11) * (2 * k + 10) * (2 * k + 9) * (2 * k + 8) *
          (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) *
            (2 * k + 2) * (2 * k + 1) := by
    rw [show 2 * (k + 8) + 1 = 2 * k + 17 by ring,
      show (355687428096000 : ℕ) = Nat.factorial 17 by decide,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show 2 * k + 17 - 16 = 2 * k + 1 by omega, show 2 * k + 17 - 15 = 2 * k + 2 by omega,
      show 2 * k + 17 - 14 = 2 * k + 3 by omega, show 2 * k + 17 - 13 = 2 * k + 4 by omega,
      show 2 * k + 17 - 12 = 2 * k + 5 by omega, show 2 * k + 17 - 11 = 2 * k + 6 by omega,
      show 2 * k + 17 - 10 = 2 * k + 7 by omega, show 2 * k + 17 - 9 = 2 * k + 8 by omega,
      show 2 * k + 17 - 8 = 2 * k + 9 by omega, show 2 * k + 17 - 7 = 2 * k + 10 by omega,
      show 2 * k + 17 - 6 = 2 * k + 11 by omega, show 2 * k + 17 - 5 = 2 * k + 12 by omega,
      show 2 * k + 17 - 4 = 2 * k + 13 by omega, show 2 * k + 17 - 3 = 2 * k + 14 by omega,
      show 2 * k + 17 - 2 = 2 * k + 15 by omega, show 2 * k + 17 - 1 = 2 * k + 16 by omega,
      show 2 * k + 17 - 0 = 2 * k + 17 by omega]
    ring
  have h17' : ((2 * (k + 8) + 1).choose 17 : ℝ) =
      (2 * k + 17) * (2 * k + 16) * (2 * k + 15) * (2 * k + 14) * (2 * k + 13) *
        (2 * k + 12) * (2 * k + 11) * (2 * k + 10) * (2 * k + 9) * (2 * k + 8) *
          (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) *
            (2 * k + 2) * (2 * k + 1) / 355687428096000 := by
    rw [eq_div_iff (by norm_num)]
    have h := congrArg (Nat.cast : ℕ → ℝ) h17
    push_cast at h
    linarith
  rw [h17']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta16.v : cot_e8. `e₈` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e8 (m : ℕ) (hm : 8 ≤ m) :
    e8 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) *
        (2 * m - 11) * (2 * m - 12) * (2 * m - 13) * (2 * m - 14) * (2 * m - 15) /
          355687428096000 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 8)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_ninth _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_ninth m hm,
    Plist_leading] at hV
  rw [← C_ratio17 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e8` for every `m` (both sides vanish for `m < 8`). -/
theorem cot_e8_all (m : ℕ) :
    e8 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) *
        (2 * m - 11) * (2 * m - 12) * (2 * m - 13) * (2 * m - 14) * (2 * m - 15) /
          355687428096000 := by
  rcases lt_or_ge m 8 with h | h
  · rw [e8_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e8 m h

/-- ORACLE: spectral-theory/BaselZeta16.v : cot_e8_exp. (`8 ≤ m` unnecessary.) -/
theorem cot_e8_exp (m : ℕ) (_hm : 8 ≤ m) :
    e8 (cotRoots m) = (65536 * (m : ℝ) ^ 16 - 3932160 * m ^ 15 + 107806720 * m ^ 14 -
      1789132800 * m ^ 13 + 20068851712 * m ^ 12 - 160887767040 * m ^ 11 +
      950370037760 * m ^ 10 - 4202305536000 * m ^ 9 + 13985569165568 * m ^ 8 -
      34918810967040 * m ^ 7 + 64619014853120 * m ^ 6 - 86618027059200 * m ^ 5 +
      80911931261184 * m ^ 4 - 49326540917760 * m ^ 3 + 17356652006400 * m ^ 2 -
      2615348736000 * m) / 355687428096000 := by
  rw [cot_e8_all]; ring

theorem sum_cotRoots_pow8 (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r * r * r * r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 16 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot16_sum`. -/
noncomputable def s16 (m : ℕ) : ℝ :=
  (355565568 * (m : ℝ) ^ 16 + 2844524544 * m ^ 15 + 5987696640 * m ^ 14 -
    7865303040 * m ^ 13 - 37908242432 * m ^ 12 + 4225351680 * m ^ 11 +
    113821052928 * m ^ 10 + 3943976960 * m ^ 9 - 229552173312 * m ^ 8 +
    36110638080 * m ^ 7 + 320686408960 * m ^ 6 - 178793005824 * m ^ 5 -
    249204536352 * m ^ 4 + 355069137600 * m ^ 3 - 168379722000 * m ^ 2 +
    28733079375 * m) / 488462349375

set_option maxHeartbeats 8000000 in
-- normalising a degree-16 polynomial identity with large numerals
/-- Finding: `cot16_sum` holds for every `m` (stated with `range m`). The last step is the
Rocq polynomial identity `BaselZeta16Poly.cot16_poly_id`. -/
theorem cot16_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 16 =
      s16 m := by
  rw [← sum_cotRoots_pow8, newton8, sum_cotRoots_all, cot_e2_all, cot_e3_all, cot_e4_all,
    cot_e5_all, cot_e6_all, cot_e7_all, cot_e8_all, s16]
  have h := BaselZeta16Poly.cot16_poly_id (m : ℝ)
  unfold BaselZeta16Poly.rhs at h
  linear_combination h

/-- ORACLE: spectral-theory/BaselZeta16.v : cot16_sum.
`Σ_{k=1}^m cot¹⁶(kπ/(2m+1)) = (355565568m¹⁶ + … + 28733079375m)/488462349375` (Coq's
`sum_f_R0 _ (m-1)`). The hypothesis `8 ≤ m` is unnecessary (`cot16_sum_all`). -/
theorem cot16_sum (m : ℕ) (hm : 8 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 16 =
      (355565568 * (m : ℝ) ^ 16 + 2844524544 * m ^ 15 + 5987696640 * m ^ 14 -
        7865303040 * m ^ 13 - 37908242432 * m ^ 12 + 4225351680 * m ^ 11 +
        113821052928 * m ^ 10 + 3943976960 * m ^ 9 - 229552173312 * m ^ 8 +
        36110638080 * m ^ 7 + 320686408960 * m ^ 6 - 178793005824 * m ^ 5 -
        249204536352 * m ^ 4 + 355069137600 * m ^ 3 - 168379722000 * m ^ 2 +
        28733079375 * m) / 488462349375 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot16_sum_all m

/-! ## Beyond the Rocq file: ζ(16) = 3617π¹⁶/325641566250 -/

/-- `Σ_{k<m} 1/(k+1)¹⁶`. -/
noncomputable def zpart16 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 16)⁻¹

/-- The sandwich `S₁₆ ≤ (2m+1)¹⁶/π¹⁶ · Σ_{k<m} 1/(k+1)¹⁶ ≤ S₁₆ + 8S₁₄ + 28S₁₂ + 56S₁₀ + 70S₈
+ 56S₆ + 28S₄ + 8S₂ + m`. -/
theorem zpart16_bounds (m : ℕ) :
    s16 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 16 / Real.pi ^ 16 * zpart16 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 16 / Real.pi ^ 16 * zpart16 m ≤
        s16 m + 8 * s14 m + 28 * s12 m + 56 * s10 m + 70 * s8 m + 56 * s6 m + 28 * s4 m +
          8 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 16 =
      c ^ 16 / Real.pi ^ 16 * (((k + 1 : ℕ) : ℝ) ^ 16)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 16 = c ^ 16 / Real.pi ^ 16 * zpart16 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 16 ≤ 1 / theta m (k + 1) ^ 16 ∧
      1 / theta m (k + 1) ^ 16 ≤ Real.cot (theta m (k + 1)) ^ 16 +
        8 * Real.cot (theta m (k + 1)) ^ 14 + 28 * Real.cot (theta m (k + 1)) ^ 12 +
        56 * Real.cot (theta m (k + 1)) ^ 10 + 70 * Real.cot (theta m (k + 1)) ^ 8 +
        56 * Real.cot (theta m (k + 1)) ^ 6 + 28 * Real.cot (theta m (k + 1)) ^ 4 +
        8 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e16 : 1 / t ^ 16 = (1 / t ^ 2) ^ 8 := by ring
    have e16' : Real.cot t ^ 16 + 8 * Real.cot t ^ 14 + 28 * Real.cot t ^ 12 +
        56 * Real.cot t ^ 10 + 70 * Real.cot t ^ 8 + 56 * Real.cot t ^ 6 +
        28 * Real.cot t ^ 4 + 8 * Real.cot t ^ 2 + 1 = (1 + q) ^ 8 := by
      simp only [q]; ring
    have e16'' : Real.cot t ^ 16 = q ^ 8 := by simp only [q]; ring
    rw [e16, e16', e16'']
    exact ⟨pow_le_pow_left₀ hq lo.le 8,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 8⟩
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
  · rw [← hs16]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    simp only [sum_add_distrib, ← mul_sum, hs16, hs14, hs12, hs10, hs8, hs6, hs4, hs2]
    simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G16 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (355565568 * a ^ 16 + 2844524544 * a ^ 15 * t + 5987696640 * a ^ 14 * t ^ 2 -
    7865303040 * a ^ 13 * t ^ 3 - 37908242432 * a ^ 12 * t ^ 4 +
    4225351680 * a ^ 11 * t ^ 5 + 113821052928 * a ^ 10 * t ^ 6 +
    3943976960 * a ^ 9 * t ^ 7 - 229552173312 * a ^ 8 * t ^ 8 +
    36110638080 * a ^ 7 * t ^ 9 + 320686408960 * a ^ 6 * t ^ 10 -
    178793005824 * a ^ 5 * t ^ 11 - 249204536352 * a ^ 4 * t ^ 12 +
    355069137600 * a ^ 3 * t ^ 13 - 168379722000 * a ^ 2 * t ^ 14 +
    28733079375 * a * t ^ 15) / 488462349375

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H16 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  8 * t ^ 2 * G14 t + 28 * t ^ 4 * G12 t + 56 * t ^ 6 * G10 t + 70 * t ^ 8 * G8 t +
    56 * t ^ 10 * G6 t +
    28 * t ^ 12 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    8 * t ^ 14 * (a * (2 * a - t) / 3) + t ^ 15 * a

set_option maxHeartbeats 2000000 in
-- `ring` on a degree-16 polynomial in `t`
theorem lower16_eq (m : ℕ) :
    Real.pi ^ 16 / ((2 * m + 1 : ℕ) : ℝ) ^ 16 * s16 m =
      Real.pi ^ 16 * G16 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 16 / ((2 * m + 1 : ℕ) : ℝ) ^ 16 = Real.pi ^ 16 * t ^ 16 := by
    simp only [t]; field_simp
  rw [h1, G16, ← mt_eq m, mul_assoc]; congr 1; simp only [s16]; ring

set_option maxHeartbeats 4000000 in
-- `ring` on a degree-16 polynomial in `t`
theorem upper16_eq (m : ℕ) :
    Real.pi ^ 16 / ((2 * m + 1 : ℕ) : ℝ) ^ 16 *
        (s16 m + 8 * s14 m + 28 * s12 m + 56 * s10 m + 70 * s8 m + 56 * s6 m + 28 * s4 m +
          8 * s2 m + m) =
      Real.pi ^ 16 * (G16 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H16 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 16 / ((2 * m + 1 : ℕ) : ℝ) ^ 16 = Real.pi ^ 16 * t ^ 16 := by
    simp only [t]; field_simp
  rw [h1, G16, H16, G14, G12, G10, G8, G6, ← mt_eq m, mul_assoc]; congr 1
  simp only [s16, s14, s12, s10, s8, s6, s4, s2]; ring

theorem G16_cont : Continuous G16 := by unfold G16; fun_prop
theorem H16_cont : Continuous H16 := by unfold H16 G14 G12 G10 G8 G6; fun_prop

/-- The partial sums of `Σ 1/n¹⁶` tend to `3617π¹⁶/325641566250` (not in the Rocq file). -/
theorem zeta16_partial_tendsto :
    Tendsto zpart16 atTop (𝓝 (3617 * Real.pi ^ 16 / 325641566250)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 16 * G16 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (3617 * Real.pi ^ 16 / 325641566250)) := by
    have := ((G16_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 16)
    convert this using 2; simp [G16]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 16 *
      (G16 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H16 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (3617 * Real.pi ^ 16 / 325641566250)) := by
    have := (((G16_cont.add H16_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 16)
    convert this using 2; simp [G16, H16]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 16 := by positivity
    have hp16 : 0 < Real.pi ^ 16 := by positivity
    obtain ⟨lo, hi⟩ := zpart16_bounds m
    have e : zpart16 m = Real.pi ^ 16 / ((2 * m + 1 : ℕ) : ℝ) ^ 16 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 16 / Real.pi ^ 16 * zpart16 m) := by field_simp
  · simp only []; rw [← lower16_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper16_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta16 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 16)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 16))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n¹⁶ = 3617π¹⁶/325641566250` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta16 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 16)⁻¹) (3617 * Real.pi ^ 16 / 325641566250) := by
  have h := summable_zeta16.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta16_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `16` is `3617π¹⁶/325641566250`. -/
theorem zetaSeries_sixteen :
    TDLean.Zeta.zetaSeries 16 = ((3617 * Real.pi ^ 16 / 325641566250 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta16.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (16 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta16
