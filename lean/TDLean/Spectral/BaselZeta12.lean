/-
  TDLean.Spectral.BaselZeta12

  ORACLE: spectral-theory/BaselZeta12.v

  What the Rocq file proves. The twelfth-power cotangent sum
    `Σ_{k=1}^m cot¹²(kπ/(2m+1)) = (2830336m¹² + 16982016m¹¹ + … + 49116375m)/638512875`
  (`cot12_sum`, `6 ≤ m`), from Newton's identity for `p₆` (`newton6`), the `x^{m−6}`
  coefficient of `∏ (x − rᵢ)` being `e₆` (`PFR_seventh`), the `x^{m−6}` coefficient of the
  Basel polynomial being `C(2m+1,13)` (`Plist_seventh`) and binomial arithmetic
  (`fact_down12`, `C_ratio13`), giving `e₆` of the roots `cot²(kπ/(2m+1))` (`cot_e6`); the
  expanded forms `cot_e2_exp` … `cot_e6_exp` feed the polynomial identity
  `BaselZeta12Poly.cot12_poly_id`. Despite the header ("toward ζ(12)"), the Rocq file proves
  nothing about `ζ(12)`; the leading coefficient `2830336 = 691 · 4096` is what carries the
  Bernoulli prime `691`.

  mathlib identifications.
  * `e6 rs` is `Multiset.esymm rs 6` (`e6_eq_esymm`); `PFR_seventh` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 6` through `BaselVieta.toPoly_PFR`.
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there); `fact_down12` is
    `Nat.factorial_succ` unfolded twelve times.

  Beyond the Rocq file (no ORACLE tag): ζ(12) = 691π¹²/638512875. The squeeze
  `cot¹²x < 1/x¹² < (1 + cot²x)⁶` on `(0, π/2)` (`BaselTrig.cot_sq_bounds`), summed with
  `cot12_sum_all` and the ζ(2)…ζ(10) cotangent sums of waves 4–7, sandwiches
  `Σ_{k<m} 1/(k+1)¹²`; the bounds are polynomials in `t = 1/(2m+1)` (`lower12_eq`,
  `upper12_eq`) tending to `691π¹²/638512875` (`zeta12_partial_tendsto`, `hasSum_zeta12`),
  and the repository's from-scratch Dirichlet series has
  `TDLean.Zeta.zetaSeries 12 = 691π¹²/638512875` (`zetaSeries_twelve`). No `ZetaValues` /
  `LSeries`.

  Findings. All statements are true as stated. `cot12_sum`'s hypothesis `6 ≤ m` is not
  needed: it holds for every `m` (`cot12_sum_all`; `cot_e6_all` holds for all `m` because
  `e₆` of a list of length `< 6` is `0` and the right side has the factor
  `2m(2m−2)(2m−4)(2m−6)(2m−8)(2m−10)`). Likewise the `_exp` lemmas hold for every `m`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta10
import TDLean.Spectral.BaselZeta12Poly

namespace TDLean.Spectral.BaselZeta12

open Finset Polynomial Filter Topology
open TDLean.Spectral.BaselCotPoly (binC binC_eq_choose)
open TDLean.Spectral.BaselVieta
open TDLean.Spectral.BaselZeta4 (e2 e2_eq_esymm vieta_coeff cot4_sum_all)
open TDLean.Spectral.BaselZeta6 (e3 e3_eq_esymm cot_e3_all cot_e2_all sum_cotRoots_all s6 s4
  s2 cot6_sum_all mt_eq tendsto_t G6)
open TDLean.Spectral.BaselZeta8 (e4 e4_eq_esymm cot_e4_all s8 cot8_sum_all G8)
open TDLean.Spectral.BaselZeta10 (e5 e5_eq_esymm cot_e5_all s10 cot10_sum_all G10)

/-! ## The sixth elementary symmetric function -/

/-- ORACLE: spectral-theory/BaselZeta12.v : e6. -/
noncomputable def e6 : List ℝ → ℝ
  | [] => 0
  | r :: p => e6 p + r * e5 p

/-- Bridge: `e6` is mathlib's `Multiset.esymm _ 6`. -/
theorem e6_eq_esymm (rs : List ℝ) : e6 rs = (rs : Multiset ℝ).esymm 6 := by
  induction rs with
  | nil => simp [e6, Multiset.esymm]
  | cons r p ih =>
    rw [e6, ih, e5_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 5, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e6_of_length_lt (rs : List ℝ) (h : rs.length < 6) : e6 rs = 0 := by
  rw [e6_eq_esymm, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using h)]
  simp

/-- ORACLE: spectral-theory/BaselZeta12.v : newton6.
`Σ rᵢ⁶ = p₁⁶ − 6p₁⁴e₂ + 6p₁³e₃ + 9p₁²e₂² − 6p₁²e₄ − 12p₁e₂e₃ + 6p₁e₅ − 2e₂³ + 6e₂e₄ + 3e₃²
− 6e₆`. -/
theorem newton6 (rs : List ℝ) :
    (rs.map fun r => r * r * r * r * r * r).sum =
      rs.sum ^ 6 - 6 * rs.sum ^ 4 * e2 rs + 6 * rs.sum ^ 3 * e3 rs + 9 * rs.sum ^ 2 * e2 rs ^ 2 -
        6 * rs.sum ^ 2 * e4 rs - 12 * rs.sum * e2 rs * e3 rs + 6 * rs.sum * e5 rs -
        2 * e2 rs ^ 3 + 6 * e2 rs * e4 rs + 3 * e3 rs ^ 2 - 6 * e6 rs := by
  induction rs with
  | nil => simp [e2, e3, e4, e5, e6]
  | cons r p ih => simp only [List.map_cons, List.sum_cons, e2, e3, e4, e5, e6, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta12.v : PFR_seventh. The `x^{m−6}` coefficient of
`∏ (x − rᵢ)` is `e₆`; from mathlib's `Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_seventh (rs : List ℝ) (h : 6 ≤ rs.length) :
    (PFR rs).getD (rs.length - 6) 0 = e6 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e6_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 6) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 6) = 6 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta12.v : Plist_seventh. -/
theorem Plist_seventh (m : ℕ) (hm : 6 ≤ m) :
    (Plist m).getD (m - 6) 0 = binC (2 * m + 1) 13 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 6 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 6) = 6 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta12.v : fact_down12. -/
theorem fact_down12 (m : ℕ) (hm : 6 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) *
        ((2 * m - 5) * ((2 * m - 6) * ((2 * m - 7) * ((2 * m - 8) * ((2 * m - 9) *
          ((2 * m - 10) * ((2 * m - 11) * (2 * m - 12).factorial))))))))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  rw [show 2 * (k + 6) = 2 * k + 12 by ring, show 2 * k + 12 - 1 = 2 * k + 11 by omega,
    show 2 * k + 12 - 2 = 2 * k + 10 by omega, show 2 * k + 12 - 3 = 2 * k + 9 by omega,
    show 2 * k + 12 - 4 = 2 * k + 8 by omega, show 2 * k + 12 - 5 = 2 * k + 7 by omega,
    show 2 * k + 12 - 6 = 2 * k + 6 by omega, show 2 * k + 12 - 7 = 2 * k + 5 by omega,
    show 2 * k + 12 - 8 = 2 * k + 4 by omega, show 2 * k + 12 - 9 = 2 * k + 3 by omega,
    show 2 * k + 12 - 10 = 2 * k + 2 by omega, show 2 * k + 12 - 11 = 2 * k + 1 by omega,
    show 2 * k + 12 - 12 = 2 * k by omega]
  simp [Nat.factorial_succ]

/-- ORACLE: spectral-theory/BaselZeta12.v : C_ratio13. -/
theorem C_ratio13 (m : ℕ) (hm : 6 ≤ m) :
    binC (2 * m + 1) 13 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) *
        (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) /
          6227020800 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  have h13 : (2 * (k + 6) + 1).choose 13 * 6227020800 =
      (2 * k + 13) * (2 * k + 12) * (2 * k + 11) * (2 * k + 10) * (2 * k + 9) * (2 * k + 8) *
        (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) *
          (2 * k + 1) := by
    rw [show 2 * (k + 6) + 1 = 2 * k + 13 by ring,
      show (6227020800 : ℕ) = Nat.factorial 13 by rfl,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]; ring
  have h13' : ((2 * (k + 6) + 1).choose 13 : ℝ) =
      (2 * k + 13) * (2 * k + 12) * (2 * k + 11) * (2 * k + 10) * (2 * k + 9) * (2 * k + 8) *
        (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) *
          (2 * k + 1) / 6227020800 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast h13
  rw [h13']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta12.v : cot_e6. `e₆` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e6 (m : ℕ) (hm : 6 ≤ m) :
    e6 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) *
        (2 * m - 11) / 6227020800 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 6)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_seventh _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_seventh m hm,
    Plist_leading] at hV
  rw [← C_ratio13 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e6` for every `m` (both sides vanish for `m < 6`). -/
theorem cot_e6_all (m : ℕ) :
    e6 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) *
        (2 * m - 11) / 6227020800 := by
  rcases lt_or_ge m 6 with h | h
  · rw [e6_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e6 m h

/-! ## Pre-expanded forms (hold for every `m`) -/

/-- ORACLE: spectral-theory/BaselZeta12.v : cot_e2_exp. (`2 ≤ m` unnecessary.) -/
theorem cot_e2_exp (m : ℕ) (_hm : 2 ≤ m) :
    e2 (cotRoots m) = (16 * (m : ℝ) ^ 4 - 48 * m ^ 3 + 44 * m ^ 2 - 12 * m) / 120 := by
  rw [cot_e2_all]; ring

/-- ORACLE: spectral-theory/BaselZeta12.v : cot_e3_exp. (`3 ≤ m` unnecessary.) -/
theorem cot_e3_exp (m : ℕ) (_hm : 3 ≤ m) :
    e3 (cotRoots m) = (64 * (m : ℝ) ^ 6 - 480 * m ^ 5 + 1360 * m ^ 4 - 1800 * m ^ 3 +
      1096 * m ^ 2 - 240 * m) / 5040 := by
  rw [cot_e3_all]; ring

/-- ORACLE: spectral-theory/BaselZeta12.v : cot_e4_exp. (`4 ≤ m` unnecessary.) -/
theorem cot_e4_exp (m : ℕ) (_hm : 4 ≤ m) :
    e4 (cotRoots m) = (256 * (m : ℝ) ^ 8 - 3584 * m ^ 7 + 20608 * m ^ 6 - 62720 * m ^ 5 +
      108304 * m ^ 4 - 105056 * m ^ 3 + 52272 * m ^ 2 - 10080 * m) / 362880 := by
  rw [cot_e4_all]; ring

/-- ORACLE: spectral-theory/BaselZeta12.v : cot_e5_exp. (`5 ≤ m` unnecessary.) -/
theorem cot_e5_exp (m : ℕ) (_hm : 5 ≤ m) :
    e5 (cotRoots m) = (1024 * (m : ℝ) ^ 10 - 23040 * m ^ 9 + 222720 * m ^ 8 -
      1209600 * m ^ 7 + 4049472 * m ^ 6 - 8618400 * m ^ 5 + 11578880 * m ^ 4 -
      9381600 * m ^ 3 + 4106304 * m ^ 2 - 725760 * m) / 39916800 := by
  rw [cot_e5_all]; ring

/-- ORACLE: spectral-theory/BaselZeta12.v : cot_e6_exp. (`6 ≤ m` unnecessary.) -/
theorem cot_e6_exp (m : ℕ) (_hm : 6 ≤ m) :
    e6 (cotRoots m) = (4096 * (m : ℝ) ^ 12 - 135168 * m ^ 11 + 1971200 * m ^ 10 -
      16727040 * m ^ 9 + 91500288 * m ^ 8 - 337607424 * m ^ 7 + 853730240 * m ^ 6 -
      1471863360 * m ^ 5 + 1684129216 * m ^ 4 - 1207343808 * m ^ 3 + 482175360 * m ^ 2 -
      79833600 * m) / 6227020800 := by
  rw [cot_e6_all]; ring

theorem sum_cotRoots_pow6 (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r * r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 12 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot12_sum`. -/
noncomputable def s12 (m : ℕ) : ℝ :=
  (2830336 * (m : ℝ) ^ 12 + 16982016 * m ^ 11 + 18745344 * m ^ 10 - 61941760 * m ^ 9 -
    104698368 * m ^ 8 + 139659264 * m ^ 7 + 218421760 * m ^ 6 - 280499712 * m ^ 5 -
    195670872 * m ^ 4 + 456378192 * m ^ 3 - 258446700 * m ^ 2 + 49116375 * m) / 638512875

/-- Finding: `cot12_sum` holds for every `m` (stated with `range m`). The last step is the
Rocq polynomial identity `BaselZeta12Poly.cot12_poly_id`. -/
theorem cot12_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 12 =
      s12 m := by
  rw [← sum_cotRoots_pow6, newton6, sum_cotRoots_all, cot_e2_all, cot_e3_all, cot_e4_all,
    cot_e5_all, cot_e6_all, s12]
  have h := BaselZeta12Poly.cot12_poly_id (m : ℝ)
  unfold BaselZeta12Poly.rhs at h
  linear_combination h

/-- ORACLE: spectral-theory/BaselZeta12.v : cot12_sum.
`Σ_{k=1}^m cot¹²(kπ/(2m+1)) = (2830336m¹² + … + 49116375m)/638512875` (Coq's
`sum_f_R0 _ (m-1)`). The hypothesis `6 ≤ m` is unnecessary (`cot12_sum_all`). -/
theorem cot12_sum (m : ℕ) (hm : 6 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 12 =
      (2830336 * (m : ℝ) ^ 12 + 16982016 * m ^ 11 + 18745344 * m ^ 10 - 61941760 * m ^ 9 -
        104698368 * m ^ 8 + 139659264 * m ^ 7 + 218421760 * m ^ 6 - 280499712 * m ^ 5 -
        195670872 * m ^ 4 + 456378192 * m ^ 3 - 258446700 * m ^ 2 + 49116375 * m) /
        638512875 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot12_sum_all m

/-! ## Beyond the Rocq file: ζ(12) = 691π¹²/638512875 -/

/-- `Σ_{k<m} 1/(k+1)¹²`. -/
noncomputable def zpart12 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 12)⁻¹

/-- The sandwich `S₁₂ ≤ (2m+1)¹²/π¹² · Σ_{k<m} 1/(k+1)¹² ≤ S₁₂ + 6S₁₀ + 15S₈ + 20S₆ + 15S₄
+ 6S₂ + m`. -/
theorem zpart12_bounds (m : ℕ) :
    s12 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 12 / Real.pi ^ 12 * zpart12 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 12 / Real.pi ^ 12 * zpart12 m ≤
        s12 m + 6 * s10 m + 15 * s8 m + 20 * s6 m + 15 * s4 m + 6 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 12 =
      c ^ 12 / Real.pi ^ 12 * (((k + 1 : ℕ) : ℝ) ^ 12)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 12 = c ^ 12 / Real.pi ^ 12 * zpart12 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 12 ≤ 1 / theta m (k + 1) ^ 12 ∧
      1 / theta m (k + 1) ^ 12 ≤ Real.cot (theta m (k + 1)) ^ 12 +
        6 * Real.cot (theta m (k + 1)) ^ 10 + 15 * Real.cot (theta m (k + 1)) ^ 8 +
        20 * Real.cot (theta m (k + 1)) ^ 6 + 15 * Real.cot (theta m (k + 1)) ^ 4 +
        6 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e12 : 1 / t ^ 12 = (1 / t ^ 2) ^ 6 := by ring
    have e12' : Real.cot t ^ 12 + 6 * Real.cot t ^ 10 + 15 * Real.cot t ^ 8 +
        20 * Real.cot t ^ 6 + 15 * Real.cot t ^ 4 + 6 * Real.cot t ^ 2 + 1 = (1 + q) ^ 6 := by
      simp only [q]; ring
    have e12'' : Real.cot t ^ 12 = q ^ 6 := by simp only [q]; ring
    rw [e12, e12', e12'']
    exact ⟨pow_le_pow_left₀ hq lo.le 6,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 6⟩
  have hs12 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 12 = s12 m := cot12_sum_all m
  have hs10 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 10 = s10 m := cot10_sum_all m
  have hs8 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 8 = s8 m := cot8_sum_all m
  have hs6 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 6 = s6 m := cot6_sum_all m
  have hs4 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 4 = s4 m := cot4_sum_all m
  have hs2 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 2 = s2 m := cot_sq_sum_range m
  rw [← hS]
  constructor
  · rw [← hs12]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hs12, hs10, hs8,
      hs6, hs4, hs2]; simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G12 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (2830336 * a ^ 12 + 16982016 * a ^ 11 * t + 18745344 * a ^ 10 * t ^ 2 -
    61941760 * a ^ 9 * t ^ 3 - 104698368 * a ^ 8 * t ^ 4 + 139659264 * a ^ 7 * t ^ 5 +
    218421760 * a ^ 6 * t ^ 6 - 280499712 * a ^ 5 * t ^ 7 - 195670872 * a ^ 4 * t ^ 8 +
    456378192 * a ^ 3 * t ^ 9 - 258446700 * a ^ 2 * t ^ 10 + 49116375 * a * t ^ 11) /
    638512875

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H12 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  6 * t ^ 2 * G10 t + 15 * t ^ 4 * G8 t + 20 * t ^ 6 * G6 t +
    15 * t ^ 8 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    6 * t ^ 10 * (a * (2 * a - t) / 3) + t ^ 11 * a

theorem lower12_eq (m : ℕ) :
    Real.pi ^ 12 / ((2 * m + 1 : ℕ) : ℝ) ^ 12 * s12 m =
      Real.pi ^ 12 * G12 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 12 / ((2 * m + 1 : ℕ) : ℝ) ^ 12 = Real.pi ^ 12 * t ^ 12 := by
    simp only [t]; field_simp
  rw [h1, G12, ← mt_eq m, mul_assoc]; congr 1; simp only [s12]; ring

theorem upper12_eq (m : ℕ) :
    Real.pi ^ 12 / ((2 * m + 1 : ℕ) : ℝ) ^ 12 *
        (s12 m + 6 * s10 m + 15 * s8 m + 20 * s6 m + 15 * s4 m + 6 * s2 m + m) =
      Real.pi ^ 12 * (G12 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H12 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 12 / ((2 * m + 1 : ℕ) : ℝ) ^ 12 = Real.pi ^ 12 * t ^ 12 := by
    simp only [t]; field_simp
  rw [h1, G12, H12, G10, G8, G6, ← mt_eq m, mul_assoc]; congr 1
  simp only [s12, s10, s8, s6, s4, s2]; ring

theorem G12_cont : Continuous G12 := by unfold G12; fun_prop
theorem H12_cont : Continuous H12 := by unfold H12 G10 G8 G6; fun_prop

/-- The partial sums of `Σ 1/n¹²` tend to `691π¹²/638512875` (not in the Rocq file). -/
theorem zeta12_partial_tendsto :
    Tendsto zpart12 atTop (𝓝 (691 * Real.pi ^ 12 / 638512875)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 12 * G12 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (691 * Real.pi ^ 12 / 638512875)) := by
    have := ((G12_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 12)
    convert this using 2; simp [G12]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 12 *
      (G12 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H12 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (691 * Real.pi ^ 12 / 638512875)) := by
    have := (((G12_cont.add H12_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 12)
    convert this using 2; simp [G12, H12]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 12 := by positivity
    have hp12 : 0 < Real.pi ^ 12 := by positivity
    obtain ⟨lo, hi⟩ := zpart12_bounds m
    have e : zpart12 m = Real.pi ^ 12 / ((2 * m + 1 : ℕ) : ℝ) ^ 12 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 12 / Real.pi ^ 12 * zpart12 m) := by field_simp
  · simp only []; rw [← lower12_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper12_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta12 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 12)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 12))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n¹² = 691π¹²/638512875` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta12 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 12)⁻¹) (691 * Real.pi ^ 12 / 638512875) := by
  have h := summable_zeta12.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta12_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `12` is `691π¹²/638512875`. -/
theorem zetaSeries_twelve :
    TDLean.Zeta.zetaSeries 12 = ((691 * Real.pi ^ 12 / 638512875 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta12.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (12 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta12
