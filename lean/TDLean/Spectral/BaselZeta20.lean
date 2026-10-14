/-
  TDLean.Spectral.BaselZeta20

  ORACLE: spectral-theory/BaselZeta20.v

  What the Rocq file proves. The twentieth-power cotangent sum
    `Σ_{k=1}^m cot²⁰(kπ/(2m+1))`
    `  = (3844950982656m²⁰ + 38449509826560m¹⁹ + … + 1531329465290625m)/32157918771103125`
  (`cot20_sum`, `10 ≤ m`), from Newton's identity for `p₁₀` (`newton10`, 42 terms), the
  `x^{m−10}` coefficient of `∏ (x − rᵢ)` being `e₁₀` (`PFR_eleventh`, sign `(−1)¹⁰ = +`), the
  `x^{m−10}` coefficient of the Basel polynomial being `C(2m+1,21)` (`Plist_eleventh`) and
  binomial arithmetic (`fact_down20`, `C_ratio21`), giving `e₁₀` of the roots
  `cot²(kπ/(2m+1))` (`cot_e10`, expanded: `cot_e10_exp`); these feed the polynomial identity
  `BaselZeta20Poly.cot20_poly_id`. Despite the header ("toward ζ(20)", "ζ(20) =
  174611π²⁰/1531329465290625"), the Rocq file proves nothing about `ζ(20)`.

  mathlib identifications.
  * `e10 rs` is `Multiset.esymm rs 10` (`e10_eq_esymm`); `PFR_eleventh` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 10` through `BaselVieta.toPoly_PFR`.
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there); `fact_down20` is
    `Nat.factorial_succ` unfolded twenty times.

  Beyond the Rocq file (no ORACLE tag): ζ(20) = 174611π²⁰/1531329465290625. The squeeze
  `cot²⁰x < 1/x²⁰ < (1 + cot²x)¹⁰` on `(0, π/2)` (`BaselTrig.cot_sq_bounds`), summed with
  `cot20_sum_all` and the ζ(2)…ζ(18) cotangent sums of waves 4–11, sandwiches
  `Σ_{k<m} 1/(k+1)²⁰`; the bounds are polynomials in `t = 1/(2m+1)` (`lower20_eq`,
  `upper20_eq`) tending to `174611π²⁰/1531329465290625` (`zeta20_partial_tendsto`,
  `hasSum_zeta20`), and the repository's from-scratch Dirichlet series has
  `TDLean.Zeta.zetaSeries 20 = 174611π²⁰/1531329465290625` (`zetaSeries_twenty`). No
  `ZetaValues` / `LSeries`.

  Findings. All statements are true as stated. `cot20_sum`'s hypothesis `10 ≤ m` is not
  needed: it holds for every `m` (`cot20_sum_all`; `cot_e10_all` holds for all `m` because
  `e₁₀` of a list of length `< 10` is `0` and the right side has the factor
  `2m(2m−2)⋯(2m−18)`). Likewise `cot_e10_exp` holds for every `m`. The Rocq file stops at the
  cotangent sum; it does not contain the limit.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta18
import TDLean.Spectral.BaselZeta20Poly

namespace TDLean.Spectral.BaselZeta20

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
open TDLean.Spectral.BaselZeta18 (e9 e9_eq_esymm cot_e9_all s18 cot18_sum_all G18)

/-! ## The tenth elementary symmetric function -/

/-- ORACLE: spectral-theory/BaselZeta20.v : e10. -/
noncomputable def e10 : List ℝ → ℝ
  | [] => 0
  | r :: p => e10 p + r * e9 p

/-- Bridge: `e10` is mathlib's `Multiset.esymm _ 10`. -/
theorem e10_eq_esymm (rs : List ℝ) : e10 rs = (rs : Multiset ℝ).esymm 10 := by
  induction rs with
  | nil => simp [e10, Multiset.esymm]
  | cons r p ih =>
    rw [e10, ih, e9_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 9, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e10_of_length_lt (rs : List ℝ) (h : rs.length < 10) : e10 rs = 0 := by
  rw [e10_eq_esymm, Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using h)]
  simp

set_option maxHeartbeats 8000000 in
-- `ring` on Newton's identity for `p₁₀` (42 terms)
/-- ORACLE: spectral-theory/BaselZeta20.v : newton10. Newton's identity for `p₁₀` in terms of
`p₁ = Σ rᵢ` and `e₂, …, e₁₀`. -/
theorem newton10 (rs : List ℝ) :
    (rs.map fun r => r * r * r * r * r * r * r * r * r * r).sum =
      rs.sum ^ 10 - 10 * rs.sum ^ 8 * e2 rs + 35 * rs.sum ^ 6 * e2 rs ^ 2 + 10 * rs.sum ^ 7 * e3 rs
        - 50 * rs.sum ^ 4 * e2 rs ^ 3 - 60 * rs.sum ^ 5 * e2 rs * e3 rs - 10 * rs.sum ^ 6 * e4 rs +
        25 * rs.sum ^ 2 * e2 rs ^ 4 + 100 * rs.sum ^ 3 * e2 rs ^ 2 * e3 rs + 25 * rs.sum ^ 4 * e3 rs
        ^ 2 + 50 * rs.sum ^ 4 * e2 rs * e4 rs + 10 * rs.sum ^ 5 * e5 rs - 2 * e2 rs ^ 5 - 40 *
        rs.sum * e2 rs ^ 3 * e3 rs - 60 * rs.sum ^ 2 * e2 rs * e3 rs ^ 2 - 60 * rs.sum ^ 2 * e2 rs ^
        2 * e4 rs - 40 * rs.sum ^ 3 * e3 rs * e4 rs - 40 * rs.sum ^ 3 * e2 rs * e5 rs - 10 * rs.sum
        ^ 4 * e6 rs + 15 * e2 rs ^ 2 * e3 rs ^ 2 + 10 * e2 rs ^ 3 * e4 rs + 10 * rs.sum * e3 rs ^ 3
        + 60 * rs.sum * e2 rs * e3 rs * e4 rs + 30 * rs.sum * e2 rs ^ 2 * e5 rs + 15 * rs.sum ^ 2 *
        e4 rs ^ 2 + 30 * rs.sum ^ 2 * e3 rs * e5 rs + 30 * rs.sum ^ 2 * e2 rs * e6 rs + 10 * rs.sum
        ^ 3 * e7 rs - 10 * e3 rs ^ 2 * e4 rs - 10 * e2 rs * e4 rs ^ 2 - 20 * e2 rs * e3 rs * e5 rs -
        10 * e2 rs ^ 2 * e6 rs - 20 * rs.sum * e4 rs * e5 rs - 20 * rs.sum * e3 rs * e6 rs - 20 *
        rs.sum * e2 rs * e7 rs - 10 * rs.sum ^ 2 * e8 rs + 5 * e5 rs ^ 2 + 10 * e4 rs * e6 rs + 10 *
        e3 rs * e7 rs + 10 * e2 rs * e8 rs + 10 * rs.sum * e9 rs - 10 * e10 rs := by
  induction rs with
  | nil => simp [e2, e3, e4, e5, e6, e7, e8, e9, e10]
  | cons r p ih =>
    simp only [List.map_cons, List.sum_cons, e2, e3, e4, e5, e6, e7, e8, e9, e10, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta20.v : PFR_eleventh. The `x^{m−10}` coefficient of
`∏ (x − rᵢ)` is `e₁₀`; from mathlib's `Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_eleventh (rs : List ℝ) (h : 10 ≤ rs.length) :
    (PFR rs).getD (rs.length - 10) 0 = e10 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e10_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 10) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 10) = 10 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta20.v : Plist_eleventh. -/
theorem Plist_eleventh (m : ℕ) (hm : 10 ≤ m) :
    (Plist m).getD (m - 10) 0 = binC (2 * m + 1) 21 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 10 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 10) = 10 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta20.v : fact_down20. -/
theorem fact_down20 (m : ℕ) (hm : 10 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) * ((2 * m - 5) * ((2 * m -
        6) * ((2 * m - 7) * ((2 * m - 8) * ((2 * m - 9) * ((2 * m - 10) * ((2 * m - 11) * ((2 * m -
        12) * ((2 * m - 13) * ((2 * m - 14) * ((2 * m - 15) * ((2 * m - 16) * ((2 * m - 17) * ((2 *
        m - 18) * ((2 * m - 19) * (2 * m - 20).factorial))))))))))))))))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  rw [show 2 * (k + 10) = 2 * k + 20 by ring,
    show 2 * k + 20 - 1 = 2 * k + 19 by omega, show 2 * k + 20 - 2 = 2 * k + 18 by omega, show 2 * k
    + 20 - 3 = 2 * k + 17 by omega, show 2 * k + 20 - 4 = 2 * k + 16 by omega, show 2 * k + 20 - 5 =
    2 * k + 15 by omega, show 2 * k + 20 - 6 = 2 * k + 14 by omega, show 2 * k + 20 - 7 = 2 * k + 13
    by omega, show 2 * k + 20 - 8 = 2 * k + 12 by omega, show 2 * k + 20 - 9 = 2 * k + 11 by omega,
    show 2 * k + 20 - 10 = 2 * k + 10 by omega, show 2 * k + 20 - 11 = 2 * k + 9 by omega, show 2 *
    k + 20 - 12 = 2 * k + 8 by omega, show 2 * k + 20 - 13 = 2 * k + 7 by omega, show 2 * k + 20 -
    14 = 2 * k + 6 by omega, show 2 * k + 20 - 15 = 2 * k + 5 by omega, show 2 * k + 20 - 16 = 2 * k
    + 4 by omega, show 2 * k + 20 - 17 = 2 * k + 3 by omega, show 2 * k + 20 - 18 = 2 * k + 2 by
    omega, show 2 * k + 20 - 19 = 2 * k + 1 by omega, show 2 * k + 20 - 20 = 2 * k + 0 by omega]
  simp [Nat.factorial_succ]

set_option maxHeartbeats 4000000 in
-- casting a product of twenty-one factors to `ℝ`
/-- ORACLE: spectral-theory/BaselZeta20.v : C_ratio21. -/
theorem C_ratio21 (m : ℕ) (hm : 10 ≤ m) :
    binC (2 * m + 1) 21 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) * (2 * m -
        6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) * (2 * m - 12) *
        (2 * m - 13) * (2 * m - 14) * (2 * m - 15) * (2 * m - 16) * (2 * m - 17) * (2 * m - 18) * (2
        * m - 19) /
        51090942171709440000 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have h21 : (2 * (k + 10) + 1).choose 21 * 51090942171709440000 =
      (2 * k + 21) * (2 * k + 20) * (2 * k + 19) * (2 * k + 18) * (2 * k + 17) * (2 * k + 16) * (2 *
        k + 15) * (2 * k + 14) * (2 * k + 13) * (2 * k + 12) * (2 * k + 11) * (2 * k + 10) * (2 * k
        + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) *
        (2 * k + 2) * (2 * k + 1) := by
    rw [show 2 * (k + 10) + 1 = 2 * k + 21 by ring,
      show (51090942171709440000 : ℕ) = Nat.factorial 21 by decide,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show 2 * k + 21 - 20 = 2 * k + 1 by omega, show 2 * k + 21 - 19 = 2 * k + 2 by omega, show 2
      * k + 21 - 18 = 2 * k + 3 by omega, show 2 * k + 21 - 17 = 2 * k + 4 by omega, show 2 * k + 21
      - 16 = 2 * k + 5 by omega, show 2 * k + 21 - 15 = 2 * k + 6 by omega, show 2 * k + 21 - 14 = 2
      * k + 7 by omega, show 2 * k + 21 - 13 = 2 * k + 8 by omega, show 2 * k + 21 - 12 = 2 * k + 9
      by omega, show 2 * k + 21 - 11 = 2 * k + 10 by omega, show 2 * k + 21 - 10 = 2 * k + 11 by
      omega, show 2 * k + 21 - 9 = 2 * k + 12 by omega, show 2 * k + 21 - 8 = 2 * k + 13 by omega,
      show 2 * k + 21 - 7 = 2 * k + 14 by omega, show 2 * k + 21 - 6 = 2 * k + 15 by omega, show 2 *
      k + 21 - 5 = 2 * k + 16 by omega, show 2 * k + 21 - 4 = 2 * k + 17 by omega, show 2 * k + 21 -
      3 = 2 * k + 18 by omega, show 2 * k + 21 - 2 = 2 * k + 19 by omega, show 2 * k + 21 - 1 = 2 *
      k + 20 by omega, show 2 * k + 21 - 0 = 2 * k + 21 by omega]
    ring
  have h21' : ((2 * (k + 10) + 1).choose 21 : ℝ) =
      (2 * k + 21) * (2 * k + 20) * (2 * k + 19) * (2 * k + 18) * (2 * k + 17) * (2 * k + 16) * (2 *
        k + 15) * (2 * k + 14) * (2 * k + 13) * (2 * k + 12) * (2 * k + 11) * (2 * k + 10) * (2 * k
        + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3) *
        (2 * k + 2) * (2 * k + 1) / 51090942171709440000 := by
    rw [eq_div_iff (by norm_num)]
    have h := congrArg (Nat.cast : ℕ → ℝ) h21
    push_cast at h
    linarith
  rw [h21']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta20.v : cot_e10. `e₁₀` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e10 (m : ℕ) (hm : 10 ≤ m) :
    e10 (cotRoots m) =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) * (2 * m -
        6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) * (2 * m - 12) *
        (2 * m - 13) * (2 * m - 14) * (2 * m - 15) * (2 * m - 16) * (2 * m - 17) * (2 * m - 18) * (2
        * m - 19) /
        51090942171709440000 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 10)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_eleventh _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_eleventh m hm,
    Plist_leading] at hV
  rw [← C_ratio21 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e10` for every `m` (both sides vanish for `m < 10`). -/
theorem cot_e10_all (m : ℕ) :
    e10 (cotRoots m) =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) * (2 * m -
        6) * (2 * m - 7) * (2 * m - 8) * (2 * m - 9) * (2 * m - 10) * (2 * m - 11) * (2 * m - 12) *
        (2 * m - 13) * (2 * m - 14) * (2 * m - 15) * (2 * m - 16) * (2 * m - 17) * (2 * m - 18) * (2
        * m - 19) /
        51090942171709440000 := by
  rcases lt_or_ge m 10 with h | h
  · rw [e10_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e10 m h

set_option maxHeartbeats 4000000 in
-- `ring` on a product of twenty linear factors
/-- ORACLE: spectral-theory/BaselZeta20.v : cot_e10_exp. (`10 ≤ m` unnecessary.) -/
theorem cot_e10_exp (m : ℕ) (_hm : 10 ≤ m) :
    e10 (cotRoots m) =
      (1048576 * (m : ℝ) ^ 20 - 99614720 * m ^ 19 + 4407951360 * m ^ 18 - 120658329600 * m ^ 17 +
        2288316973056 * m ^ 16 - 31914128179200 * m ^ 15 + 339033024593920 * m ^ 14 -
        2803732577484800 * m ^ 13 + 18289568798232576 * m ^ 12 - 94782766595911680 * m ^ 11 +
        391088184834247680 * m ^ 10 - 1281975682799385600 * m ^ 9 + 3316131069425637376 * m ^ 8 -
        6689395630401628160 * m ^ 7 + 10331503137927613440 * m ^ 6 - 11884313195047296000 * m ^ 5 +
        9761857211847868416 * m ^ 4 - 5348877842729226240 * m ^ 3 + 1726260587270553600 * m ^ 2 -
        243290200817664000 * m) /
        51090942171709440000 := by
  rw [cot_e10_all]; ring

theorem sum_cotRoots_pow10 (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r * r * r * r * r * r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 20 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot20_sum`. -/
noncomputable def s20 (m : ℕ) : ℝ :=
  (3844950982656 * (m : ℝ) ^ 20 + 38449509826560 * m ^ 19 + 119388082012160 * m ^ 18 -
    21318291947520 * m ^ 17 - 771123004047360 * m ^ 16 - 718092745310208 * m ^ 15 + 2467296918896640
    * m ^ 14 + 3308066966077440 * m ^ 13 - 5889732931153920 * m ^ 12 - 7865002973306880 * m ^ 11 +
    12213336262662144 * m ^ 10 + 11220114565253120 * m ^ 9 - 21448526762288640 * m ^ 8 -
    7029281395845120 * m ^ 7 + 28018193075781120 * m ^ 6 - 7417429978747392 * m ^ 5 -
    21102679424539800 * m ^ 4 + 23032396562850000 * m ^ 3 - 9688684255267500 * m ^ 2 +
    1531329465290625 * m) / 32157918771103125

set_option maxHeartbeats 32000000 in
-- normalising a degree-20 polynomial identity with large numerals
/-- Finding: `cot20_sum` holds for every `m` (stated with `range m`). The last step is the
Rocq polynomial identity `BaselZeta20Poly.cot20_poly_id`. -/
theorem cot20_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 20 =
      s20 m := by
  rw [← sum_cotRoots_pow10, newton10, sum_cotRoots_all, cot_e2_all, cot_e3_all, cot_e4_all,
    cot_e5_all, cot_e6_all, cot_e7_all, cot_e8_all, cot_e9_all, cot_e10_all, s20]
  have h := BaselZeta20Poly.cot20_poly_id (m : ℝ)
  unfold BaselZeta20Poly.rhs at h
  linear_combination h

/-- ORACLE: spectral-theory/BaselZeta20.v : cot20_sum.
`Σ_{k=1}^m cot²⁰(kπ/(2m+1)) = (3844950982656m²⁰ + … + 1531329465290625m)/32157918771103125`
(Coq's `sum_f_R0 _ (m-1)`). The hypothesis `10 ≤ m` is unnecessary (`cot20_sum_all`). -/
theorem cot20_sum (m : ℕ) (hm : 10 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 20 =
      (3844950982656 * (m : ℝ) ^ 20 + 38449509826560 * m ^ 19 + 119388082012160 * m ^ 18 -
        21318291947520 * m ^ 17 - 771123004047360 * m ^ 16 - 718092745310208 * m ^ 15 +
        2467296918896640 * m ^ 14 + 3308066966077440 * m ^ 13 - 5889732931153920 * m ^ 12 -
        7865002973306880 * m ^ 11 + 12213336262662144 * m ^ 10 + 11220114565253120 * m ^ 9 -
        21448526762288640 * m ^ 8 - 7029281395845120 * m ^ 7 + 28018193075781120 * m ^ 6 -
        7417429978747392 * m ^ 5 - 21102679424539800 * m ^ 4 + 23032396562850000 * m ^ 3 -
        9688684255267500 * m ^ 2 + 1531329465290625 * m) / 32157918771103125 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot20_sum_all m

/-! ## Beyond the Rocq file: ζ(20) = 174611π²⁰/1531329465290625 -/

/-- `Σ_{k<m} 1/(k+1)²⁰`. -/
noncomputable def zpart20 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 20)⁻¹

/-- The sandwich `S₂₀ ≤ (2m+1)²⁰/π²⁰ · Σ_{k<m} 1/(k+1)²⁰ ≤ S₂₀ + 10S₁₈ + 45S₁₆ + 120S₁₄
+ 210S₁₂ + 252S₁₀ + 210S₈ + 120S₆ + 45S₄ + 10S₂ + m`. -/
theorem zpart20_bounds (m : ℕ) :
    s20 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 20 / Real.pi ^ 20 * zpart20 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 20 / Real.pi ^ 20 * zpart20 m ≤
        s20 m + 10 * s18 m + 45 * s16 m + 120 * s14 m + 210 * s12 m + 252 * s10 m +
          210 * s8 m + 120 * s6 m + 45 * s4 m + 10 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 20 =
      c ^ 20 / Real.pi ^ 20 * (((k + 1 : ℕ) : ℝ) ^ 20)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 20 = c ^ 20 / Real.pi ^ 20 * zpart20 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 20 ≤ 1 / theta m (k + 1) ^ 20 ∧
      1 / theta m (k + 1) ^ 20 ≤ Real.cot (theta m (k + 1)) ^ 20 +
        10 * Real.cot (theta m (k + 1)) ^ 18 + 45 * Real.cot (theta m (k + 1)) ^ 16 +
        120 * Real.cot (theta m (k + 1)) ^ 14 + 210 * Real.cot (theta m (k + 1)) ^ 12 +
        252 * Real.cot (theta m (k + 1)) ^ 10 + 210 * Real.cot (theta m (k + 1)) ^ 8 +
        120 * Real.cot (theta m (k + 1)) ^ 6 + 45 * Real.cot (theta m (k + 1)) ^ 4 +
        10 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e20 : 1 / t ^ 20 = (1 / t ^ 2) ^ 10 := by ring
    have e20' : Real.cot t ^ 20 + 10 * Real.cot t ^ 18 + 45 * Real.cot t ^ 16 +
        120 * Real.cot t ^ 14 + 210 * Real.cot t ^ 12 + 252 * Real.cot t ^ 10 +
        210 * Real.cot t ^ 8 + 120 * Real.cot t ^ 6 + 45 * Real.cot t ^ 4 +
        10 * Real.cot t ^ 2 + 1 = (1 + q) ^ 10 := by
      simp only [q]; ring
    have e20'' : Real.cot t ^ 20 = q ^ 10 := by simp only [q]; ring
    rw [e20, e20', e20'']
    exact ⟨pow_le_pow_left₀ hq lo.le 10,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 10⟩
  have hs20 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 20 = s20 m := cot20_sum_all m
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
  · rw [← hs20]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    simp only [sum_add_distrib, ← mul_sum, hs20, hs18, hs16, hs14, hs12, hs10, hs8, hs6, hs4,
      hs2]
    simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G20 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (3844950982656 * a ^ 20 + 38449509826560 * a ^ 19 * t + 119388082012160 * a ^ 18 * t ^ 2 -
    21318291947520 * a ^ 17 * t ^ 3 - 771123004047360 * a ^ 16 * t ^ 4 - 718092745310208 * a ^ 15 *
    t ^ 5 + 2467296918896640 * a ^ 14 * t ^ 6 + 3308066966077440 * a ^ 13 * t ^ 7 - 5889732931153920
    * a ^ 12 * t ^ 8 - 7865002973306880 * a ^ 11 * t ^ 9 + 12213336262662144 * a ^ 10 * t ^ 10 +
    11220114565253120 * a ^ 9 * t ^ 11 - 21448526762288640 * a ^ 8 * t ^ 12 - 7029281395845120 * a ^
    7 * t ^ 13 + 28018193075781120 * a ^ 6 * t ^ 14 - 7417429978747392 * a ^ 5 * t ^ 15 -
    21102679424539800 * a ^ 4 * t ^ 16 + 23032396562850000 * a ^ 3 * t ^ 17 - 9688684255267500 * a ^
    2 * t ^ 18 + 1531329465290625 * a * t ^ 19) / 32157918771103125

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H20 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  10 * t ^ 2 * G18 t + 45 * t ^ 4 * G16 t + 120 * t ^ 6 * G14 t + 210 * t ^ 8 * G12 t +
    252 * t ^ 10 * G10 t + 210 * t ^ 12 * G8 t + 120 * t ^ 14 * G6 t +
    45 * t ^ 16 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    10 * t ^ 18 * (a * (2 * a - t) / 3) + t ^ 19 * a

set_option maxHeartbeats 8000000 in
-- `ring` on a degree-20 polynomial in `t`
theorem lower20_eq (m : ℕ) :
    Real.pi ^ 20 / ((2 * m + 1 : ℕ) : ℝ) ^ 20 * s20 m =
      Real.pi ^ 20 * G20 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 20 / ((2 * m + 1 : ℕ) : ℝ) ^ 20 = Real.pi ^ 20 * t ^ 20 := by
    simp only [t]; field_simp
  rw [h1, G20, ← mt_eq m, mul_assoc]; congr 1; simp only [s20]; ring

set_option maxHeartbeats 16000000 in
-- `ring` on a degree-20 polynomial in `t`
theorem upper20_eq (m : ℕ) :
    Real.pi ^ 20 / ((2 * m + 1 : ℕ) : ℝ) ^ 20 *
        (s20 m + 10 * s18 m + 45 * s16 m + 120 * s14 m + 210 * s12 m + 252 * s10 m +
          210 * s8 m + 120 * s6 m + 45 * s4 m + 10 * s2 m + m) =
      Real.pi ^ 20 * (G20 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H20 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 20 / ((2 * m + 1 : ℕ) : ℝ) ^ 20 = Real.pi ^ 20 * t ^ 20 := by
    simp only [t]; field_simp
  rw [h1, G20, H20, G18, G16, G14, G12, G10, G8, G6, ← mt_eq m, mul_assoc]; congr 1
  simp only [s20, s18, s16, s14, s12, s10, s8, s6, s4, s2]; ring

theorem G20_cont : Continuous G20 := by unfold G20; fun_prop
theorem H20_cont : Continuous H20 := by unfold H20 G18 G16 G14 G12 G10 G8 G6; fun_prop

/-- The partial sums of `Σ 1/n²⁰` tend to `174611π²⁰/1531329465290625` (not in the Rocq
file). -/
theorem zeta20_partial_tendsto :
    Tendsto zpart20 atTop (𝓝 (174611 * Real.pi ^ 20 / 1531329465290625)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 20 * G20 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (174611 * Real.pi ^ 20 / 1531329465290625)) := by
    have := ((G20_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 20)
    convert this using 2; simp [G20]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 20 *
      (G20 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H20 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (174611 * Real.pi ^ 20 / 1531329465290625)) := by
    have := (((G20_cont.add H20_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 20)
    convert this using 2; simp [G20, H20]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 20 := by positivity
    have hp20 : 0 < Real.pi ^ 20 := by positivity
    obtain ⟨lo, hi⟩ := zpart20_bounds m
    have e : zpart20 m = Real.pi ^ 20 / ((2 * m + 1 : ℕ) : ℝ) ^ 20 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 20 / Real.pi ^ 20 * zpart20 m) := by field_simp
  · simp only []; rw [← lower20_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper20_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta20 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 20)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 20))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n²⁰ = 174611π²⁰/1531329465290625` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta20 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 20)⁻¹)
      (174611 * Real.pi ^ 20 / 1531329465290625) := by
  have h := summable_zeta20.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta20_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `20` is `174611π²⁰/1531329465290625`. -/
theorem zetaSeries_twenty :
    TDLean.Zeta.zetaSeries 20 = ((174611 * Real.pi ^ 20 / 1531329465290625 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta20.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (20 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta20
