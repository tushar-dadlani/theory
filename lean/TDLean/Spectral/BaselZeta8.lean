/-
  TDLean.Spectral.BaselZeta8

  ORACLE: spectral-theory/BaselZeta8.v

  What the Rocq file proves. The eighth-power cotangent sum
    `Σ_{k=1}^m cot⁸(kπ/(2m+1))
       = (384m⁸+1536m⁷+128m⁶−4992m⁵−528m⁴+9056m³−6984m²+1575m)/14175`
  (`cot8_sum`, `4 ≤ m`), from Newton's identity
  `Σ rᵢ⁴ = p₁⁴ − 4p₁²e₂ + 4p₁e₃ + 2e₂² − 4e₄` (`newton4`), the `x^{m−4}` coefficient of
  `∏ (x − rᵢ)` being `e₄` (`PFR_fifth`), the `x^{m−4}` coefficient of the Basel polynomial
  being `C(2m+1,9)` (`Plist_fifth`) and binomial arithmetic (`fact_down8`, `C_ratio9`),
  giving `e₄` of the roots `cot²(kπ/(2m+1))` (`cot_e4`). Despite the header ("toward ζ(8)"),
  the Rocq file proves nothing about `ζ(8)`.

  mathlib identifications.
  * `e4 rs` is `Multiset.esymm rs 4` (`e4_eq_esymm`); `PFR_fifth` is mathlib's
    `Multiset.prod_X_sub_C_coeff` at `k = card − 4` through `BaselVieta.toPoly_PFR`.
  * `vieta_coeff` is `BaselZeta4.vieta_coeff`; the root list is `BaselVieta.cotRoots m`;
    Rocq's real `Binomial.C` is `BaselCotPoly.binC` (`= Nat.choose` there); `fact_down8` is
    `Nat.factorial_succ` unfolded eight times.

  Beyond the Rocq file (no ORACLE tag): ζ(8) = π⁸/9450. The squeeze
  `cot⁸x < 1/x⁸ < (1 + cot²x)⁴` on `(0, π/2)` (from `BaselTrig.cot_sq_bounds`), summed with
  `cot8_sum_all` and the ζ(2), ζ(4), ζ(6) cotangent sums, sandwiches `Σ_{k<m} 1/(k+1)⁸`;
  the bounds are polynomials in `t = 1/(2m+1)` (`lower8_eq`, `upper8_eq`) tending to
  `π⁸/9450` (`zeta8_partial_tendsto`, `hasSum_zeta8`), and the repository's from-scratch
  Dirichlet series has `TDLean.Zeta.zetaSeries 8 = π⁸/9450` (`zetaSeries_eight`). No
  `ZetaValues` / `LSeries`.

  Findings. All statements are true as stated. `cot8_sum`'s hypothesis `4 ≤ m` is not
  needed: it holds for every `m` (`cot8_sum_all`; `cot_e4_all` holds for all `m` because
  `e₄` of a list of length `< 4` is `0` and the right side has the factor
  `2m(2m−2)(2m−4)(2m−6)`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta6

namespace TDLean.Spectral.BaselZeta8

open Finset Polynomial Filter Topology
open TDLean.Spectral.BaselCotPoly (binC binC_eq_choose)
open TDLean.Spectral.BaselVieta
open TDLean.Spectral.BaselZeta4 (e2 e2_eq_esymm vieta_coeff cot4_sum_all)
open TDLean.Spectral.BaselZeta6 (e3 e3_eq_esymm cot_e3_all cot_e2_all sum_cotRoots_all s6 s4
  s2 cot6_sum_all mt_eq tendsto_t)

/-! ## The fourth elementary symmetric function -/

/-- ORACLE: spectral-theory/BaselZeta8.v : e4. -/
noncomputable def e4 : List ℝ → ℝ
  | [] => 0
  | r :: p => e4 p + r * e3 p

/-- Bridge: `e4` is mathlib's `Multiset.esymm _ 4`. -/
theorem e4_eq_esymm (rs : List ℝ) : e4 rs = (rs : Multiset ℝ).esymm 4 := by
  induction rs with
  | nil => simp [e4, Multiset.esymm]
  | cons r p ih =>
    rw [e4, ih, e3_eq_esymm, ← Multiset.cons_coe]
    unfold Multiset.esymm
    rw [Multiset.powersetCard_cons 3, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    simp only [Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e4_of_length_lt (rs : List ℝ) (h : rs.length < 4) : e4 rs = 0 := by
  match rs, h with
  | [], _ => rfl
  | [a], _ => simp [e4, e3]
  | [a, b], _ => simp [e4, e3, e2]
  | [a, b, c], _ => simp [e4, e3, e2]

/-- ORACLE: spectral-theory/BaselZeta8.v : newton4.
`Σ rᵢ⁴ = p₁⁴ − 4p₁²e₂ + 4p₁e₃ + 2e₂² − 4e₄`. -/
theorem newton4 (rs : List ℝ) :
    (rs.map fun r => r * r * r * r).sum =
      rs.sum ^ 4 - 4 * rs.sum ^ 2 * e2 rs + 4 * rs.sum * e3 rs + 2 * e2 rs ^ 2 - 4 * e4 rs := by
  induction rs with
  | nil => simp [e2, e3, e4]
  | cons r p ih => simp only [List.map_cons, List.sum_cons, e2, e3, e4, ih]; ring

/-- ORACLE: spectral-theory/BaselZeta8.v : PFR_fifth. The `x^{m−4}` coefficient of
`∏ (x − rᵢ)` is `e₄`; from mathlib's `Multiset.prod_X_sub_C_coeff`. -/
theorem PFR_fifth (rs : List ℝ) (h : 4 ≤ rs.length) :
    (PFR rs).getD (rs.length - 4) 0 = e4 rs := by
  rw [← coeff_toPoly, toPoly_PFR, e4_eq_esymm]
  have := Multiset.prod_X_sub_C_coeff (rs : Multiset ℝ) (k := rs.length - 4) (by simp)
  simp only [Multiset.coe_card, Multiset.map_coe, Multiset.prod_coe] at this
  rw [this, show rs.length - (rs.length - 4) = 4 by omega]; ring

/-- ORACLE: spectral-theory/BaselZeta8.v : Plist_fifth. -/
theorem Plist_fifth (m : ℕ) (hm : 4 ≤ m) :
    (Plist m).getD (m - 4) 0 = binC (2 * m + 1) 9 := by
  rw [binC_eq_choose (by omega)]
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 4 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 4) = 4 by omega]; norm_num

/-- ORACLE: spectral-theory/BaselZeta8.v : fact_down8. -/
theorem fact_down8 (m : ℕ) (hm : 4 ≤ m) :
    (2 * m).factorial =
      2 * m * ((2 * m - 1) * ((2 * m - 2) * ((2 * m - 3) * ((2 * m - 4) *
        ((2 * m - 5) * ((2 * m - 6) * ((2 * m - 7) * (2 * m - 8).factorial))))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [show 2 * (k + 4) = 2 * k + 8 by ring, show 2 * k + 8 - 1 = 2 * k + 7 by omega,
    show 2 * k + 8 - 2 = 2 * k + 6 by omega, show 2 * k + 8 - 3 = 2 * k + 5 by omega,
    show 2 * k + 8 - 4 = 2 * k + 4 by omega, show 2 * k + 8 - 5 = 2 * k + 3 by omega,
    show 2 * k + 8 - 6 = 2 * k + 2 by omega, show 2 * k + 8 - 7 = 2 * k + 1 by omega,
    show 2 * k + 8 - 8 = 2 * k by omega]
  simp [Nat.factorial_succ]

/-- ORACLE: spectral-theory/BaselZeta8.v : C_ratio9. -/
theorem C_ratio9 (m : ℕ) (hm : 4 ≤ m) :
    binC (2 * m + 1) 9 / binC (2 * m + 1) 1 =
      2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) * (2 * m - 5) *
        (2 * m - 6) * (2 * m - 7) / 362880 := by
  rw [binC_eq_choose (by omega), binC_eq_choose (by omega), Nat.choose_one_right]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  have h9 : (2 * (k + 4) + 1).choose 9 * 362880 =
      (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) *
        (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
    rw [show 2 * (k + 4) + 1 = 2 * k + 9 by ring, show (362880 : ℕ) = Nat.factorial 9 by rfl,
      mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]; ring
  have h9' : ((2 * (k + 4) + 1).choose 9 : ℝ) =
      (2 * k + 9) * (2 * k + 8) * (2 * k + 7) * (2 * k + 6) * (2 * k + 5) * (2 * k + 4) *
        (2 * k + 3) * (2 * k + 2) * (2 * k + 1) / 362880 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast h9
  rw [h9']; push_cast; field_simp; ring

/-- ORACLE: spectral-theory/BaselZeta8.v : cot_e4. `e₄` of the roots `cot²(kπ/(2m+1))`. -/
theorem cot_e4 (m : ℕ) (hm : 4 ≤ m) :
    e4 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) / 362880 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_coeff (Plist m) (cotRoots m) ((cotRoots m).length - 4)
    (by rw [Plist_length, cotRoots_length]) hne (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [PFR_fifth _ (by rw [cotRoots_length]; exact hm), cotRoots_length, Plist_fifth m hm,
    Plist_leading] at hV
  rw [← C_ratio9 m hm, binC_eq_choose (by omega : 1 ≤ 2 * m + 1)]
  have : ((2 * m + 1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  rw [eq_div_iff this]; linarith

/-- `cot_e4` for every `m` (both sides vanish for `m < 4`). -/
theorem cot_e4_all (m : ℕ) :
    e4 (cotRoots m) = 2 * (m : ℝ) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4) *
      (2 * m - 5) * (2 * m - 6) * (2 * m - 7) / 362880 := by
  rcases lt_or_ge m 4 with h | h
  · rw [e4_of_length_lt _ (by rw [cotRoots_length]; exact h)]
    interval_cases m <;> norm_num
  · exact cot_e4 m h

theorem sum_cotRoots_pow4 (m : ℕ) :
    ((cotRoots m).map fun r => r * r * r * r).sum =
      ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 8 := by
  rw [cotRoots, List.map_map, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp only [Function.comp, theta]; push_cast; ring_nf

/-- The right side of `cot8_sum`. -/
noncomputable def s8 (m : ℕ) : ℝ :=
  (384 * (m : ℝ) ^ 8 + 1536 * m ^ 7 + 128 * m ^ 6 - 4992 * m ^ 5 - 528 * m ^ 4 +
    9056 * m ^ 3 - 6984 * m ^ 2 + 1575 * m) / 14175

/-- Finding: `cot8_sum` holds for every `m` (stated with `range m`). -/
theorem cot8_sum_all (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 8 =
      s8 m := by
  rw [← sum_cotRoots_pow4, newton4, sum_cotRoots_all, cot_e2_all, cot_e3_all, cot_e4_all, s8]
  ring

/-- ORACLE: spectral-theory/BaselZeta8.v : cot8_sum.
`Σ_{k=1}^m cot⁸(kπ/(2m+1)) = (384m⁸+…+1575m)/14175` (Coq's `sum_f_R0 _ (m-1)`). The
hypothesis `4 ≤ m` is unnecessary (`cot8_sum_all`). -/
theorem cot8_sum (m : ℕ) (hm : 4 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 8 =
      (384 * (m : ℝ) ^ 8 + 1536 * m ^ 7 + 128 * m ^ 6 - 4992 * m ^ 5 - 528 * m ^ 4 +
        9056 * m ^ 3 - 6984 * m ^ 2 + 1575 * m) / 14175 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact cot8_sum_all m

/-! ## Beyond the Rocq file: ζ(8) = π⁸/9450 -/

/-- `Σ_{k<m} 1/(k+1)⁸`. -/
noncomputable def zpart8 (m : ℕ) : ℝ := ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ 8)⁻¹

/-- The sandwich `S₈ ≤ (2m+1)⁸/π⁸ · Σ_{k<m} 1/(k+1)⁸ ≤ S₈ + 4S₆ + 6S₄ + 4S₂ + m`. -/
theorem zpart8_bounds (m : ℕ) :
    s8 m ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 8 / Real.pi ^ 8 * zpart8 m ∧
      ((2 * m + 1 : ℕ) : ℝ) ^ 8 / Real.pi ^ 8 * zpart8 m ≤
        s8 m + 4 * s6 m + 6 * s4 m + 4 * s2 m + m := by
  have hpi := Real.pi_pos
  set c : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : ∀ k ∈ range m, 1 / theta m (k + 1) ^ 8 =
      c ^ 8 / Real.pi ^ 8 * (((k + 1 : ℕ) : ℝ) ^ 8)⁻¹ := by
    intro k _
    simp only [theta]; rw [← hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hS : ∑ k ∈ range m, 1 / theta m (k + 1) ^ 8 = c ^ 8 / Real.pi ^ 8 * zpart8 m := by
    rw [sum_congr rfl hmid, ← mul_sum]; rfl
  have hb : ∀ k ∈ range m,
      Real.cot (theta m (k + 1)) ^ 8 ≤ 1 / theta m (k + 1) ^ 8 ∧
      1 / theta m (k + 1) ^ 8 ≤ Real.cot (theta m (k + 1)) ^ 8 +
        4 * Real.cot (theta m (k + 1)) ^ 6 + 6 * Real.cot (theta m (k + 1)) ^ 4 +
        4 * Real.cot (theta m (k + 1)) ^ 2 + 1 := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := theta_pos m (k + 1) (by omega)
    have h2 := theta_lt m (k + 1) (by omega)
    obtain ⟨lo, hi⟩ := BaselTrig.cot_sq_bounds _ h1 h2
    rw [BaselTrig.Rcot_eq_cot] at lo hi
    set t := theta m (k + 1)
    set q := Real.cot t ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    have e8 : 1 / t ^ 8 = (1 / t ^ 2) ^ 4 := by ring
    have e8' : Real.cot t ^ 8 + 4 * Real.cot t ^ 6 + 6 * Real.cot t ^ 4 +
        4 * Real.cot t ^ 2 + 1 = (1 + q) ^ 4 := by simp only [q]; ring
    have e8'' : Real.cot t ^ 8 = q ^ 4 := by simp only [q]; ring
    rw [e8, e8', e8'']
    exact ⟨pow_le_pow_left₀ hq lo.le 4,
      pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / t ^ 2) hi.le 4⟩
  have hs8 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 8 = s8 m := cot8_sum_all m
  have hs6 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 6 = s6 m := cot6_sum_all m
  have hs4 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 4 = s4 m := cot4_sum_all m
  have hs2 : ∑ k ∈ range m, Real.cot (theta m (k + 1)) ^ 2 = s2 m := cot_sq_sum_range m
  rw [← hS]
  constructor
  · rw [← hs8]; exact sum_le_sum fun k hk => (hb k hk).1
  · refine (sum_le_sum fun k hk => (hb k hk).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, hs8, hs6, hs4, hs2]; simp

/-- The lower bound as a polynomial in `t = 1/(2m+1)` (with `m t = (1 − t)/2`). -/
noncomputable def G8 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  (384 * a ^ 8 + 1536 * a ^ 7 * t + 128 * a ^ 6 * t ^ 2 - 4992 * a ^ 5 * t ^ 3 -
    528 * a ^ 4 * t ^ 4 + 9056 * a ^ 3 * t ^ 5 - 6984 * a ^ 2 * t ^ 6 + 1575 * a * t ^ 7) /
    14175

/-- The extra terms of the upper bound, as a polynomial in `t`. -/
noncomputable def H8 (t : ℝ) : ℝ :=
  let a := (1 - t) / 2
  4 * t ^ 2 * ((64 * a ^ 6 + 192 * a ^ 5 * t - 96 * a ^ 4 * t ^ 2 - 512 * a ^ 3 * t ^ 3 +
      522 * a ^ 2 * t ^ 4 - 135 * a * t ^ 5) / 945) +
    6 * t ^ 4 * (a * (2 * a - t) * (4 * a ^ 2 + 10 * a * t - 9 * t ^ 2) / 45) +
    4 * t ^ 6 * (a * (2 * a - t) / 3) + t ^ 7 * a

theorem lower8_eq (m : ℕ) :
    Real.pi ^ 8 / ((2 * m + 1 : ℕ) : ℝ) ^ 8 * s8 m =
      Real.pi ^ 8 * G8 (((2 * m + 1 : ℕ) : ℝ))⁻¹ := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 8 / ((2 * m + 1 : ℕ) : ℝ) ^ 8 = Real.pi ^ 8 * t ^ 8 := by
    simp only [t]; field_simp
  rw [h1, G8, ← mt_eq m, mul_assoc]; congr 1; simp only [s8]; ring

theorem upper8_eq (m : ℕ) :
    Real.pi ^ 8 / ((2 * m + 1 : ℕ) : ℝ) ^ 8 * (s8 m + 4 * s6 m + 6 * s4 m + 4 * s2 m + m) =
      Real.pi ^ 8 * (G8 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H8 (((2 * m + 1 : ℕ) : ℝ))⁻¹) := by
  set t := (((2 * m + 1 : ℕ) : ℝ))⁻¹
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Real.pi ^ 8 / ((2 * m + 1 : ℕ) : ℝ) ^ 8 = Real.pi ^ 8 * t ^ 8 := by
    simp only [t]; field_simp
  rw [h1, G8, H8, ← mt_eq m, mul_assoc]; congr 1; simp only [s8, s6, s4, s2]; ring

theorem G8_cont : Continuous G8 := by unfold G8; fun_prop
theorem H8_cont : Continuous H8 := by unfold H8; fun_prop

/-- The partial sums of `Σ 1/n⁸` tend to `π⁸/9450` (not in the Rocq file). -/
theorem zeta8_partial_tendsto : Tendsto zpart8 atTop (𝓝 (Real.pi ^ 8 / 9450)) := by
  have hpi := Real.pi_pos
  have hG : Tendsto (fun m : ℕ => Real.pi ^ 8 * G8 (((2 * m + 1 : ℕ) : ℝ))⁻¹) atTop
      (𝓝 (Real.pi ^ 8 / 9450)) := by
    have := ((G8_cont.tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 8)
    convert this using 2; simp [G8]; ring
  have hU : Tendsto (fun m : ℕ => Real.pi ^ 8 *
      (G8 (((2 * m + 1 : ℕ) : ℝ))⁻¹ + H8 (((2 * m + 1 : ℕ) : ℝ))⁻¹)) atTop
      (𝓝 (Real.pi ^ 8 / 9450)) := by
    have := (((G8_cont.add H8_cont).tendsto 0).comp tendsto_t).const_mul (Real.pi ^ 8)
    convert this using 2; simp [G8, H8]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hU (fun m => ?_) (fun m => ?_)
  all_goals
    have hc : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 8 := by positivity
    have hp8 : 0 < Real.pi ^ 8 := by positivity
    obtain ⟨lo, hi⟩ := zpart8_bounds m
    have e : zpart8 m = Real.pi ^ 8 / ((2 * m + 1 : ℕ) : ℝ) ^ 8 *
        (((2 * m + 1 : ℕ) : ℝ) ^ 8 / Real.pi ^ 8 * zpart8 m) := by field_simp
  · simp only []; rw [← lower8_eq, e]; exact mul_le_mul_of_nonneg_left lo (by positivity)
  · simp only []; rw [← upper8_eq, e]; exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem summable_zeta8 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 8)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 8))
  exact this.congr fun k => by simp

/-- `Σ_{n ≥ 1} 1/n⁸ = π⁸/9450` (not in the Rocq file; no `ZetaValues`). -/
theorem hasSum_zeta8 :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 8)⁻¹) (Real.pi ^ 8 / 9450) := by
  have h := summable_zeta8.hasSum
  have ht := h.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht zeta8_partial_tendsto] at h

/-- The repository's from-scratch `zetaSeries` at `8` is `π⁸/9450`. -/
theorem zetaSeries_eight : TDLean.Zeta.zetaSeries 8 = ((Real.pi ^ 8 / 9450 : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, ← hasSum_zeta8.tsum_eq, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (8 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp

end TDLean.Spectral.BaselZeta8
