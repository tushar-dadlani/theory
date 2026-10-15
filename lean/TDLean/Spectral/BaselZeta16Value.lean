/-
  TDLean.Spectral.BaselZeta16Value

  ORACLE: spectral-theory/BaselZeta16Value.v

  What the Rocq file proves. `ζ(16) = 3617π¹⁶/325641566250` for the Euler–Maclaurin
  continuation `zeta_cont` (`zeta_cont_16`), by Cauchy's squeeze at the sixteenth power:
  `cot¹⁶x ≤ 1/x¹⁶ ≤ (1 + cot²x)⁸` on `(0, π/2)` (`cot16_lo`, `cot16_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, …, `Σcot¹⁶` (`cot16_sum_ge1`, extending `cot16_sum` to
  `m = 1, …, 7` with `e8_short`), sandwiches `zpart16 N = Σ_{k≤N} 1/(k+1)¹⁶`
  (`zpart16_bounds`) between two explicit sequences tending to `3617π¹⁶/325641566250`
  (`lowb16_cv`, `upb16_cv`, `zpart16_cv`); `Zpart 16 = zpart16` (`Zpart16_eq`) and
  `zeta_hookup` give `zeta_cont 16 = 3617π¹⁶/325641566250`. `3617` is the numerator of `B₁₆`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e8` is `Multiset.esymm _ 8` (`BaselZeta16.e8_eq_esymm`). `zpart16 N =
  BaselZeta16.zpart16 (N+1)` (`zpart16_eq_BaselZeta16`); `c16 m = BaselZeta16.s16 m`
  (`c16_eq_s16`). Beyond the Rocq file: `HasSum zterm16 (3617π¹⁶/325641566250)`
  (`hasSum_zterm16`), for the repository's holomorphic continuation
  `TDLean.Zeta.zetaCont 16 = 3617π¹⁶/325641566250` (`zetaCont_sixteen`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 16 Hs0 Hs1` carries proof arguments;
  `Ell2ZetaCont.zeta_cont` is the hypothesis-free form, so they are kept as unused hypotheses.
  The convergence proofs go through `BaselZeta16`'s continuous polynomials `G16`, `H16` in
  `t = 1/(2m+1)` rather than Rocq's explicit `π¹⁶/M` error bound.

  Findings. All statements are true as stated. `cot16_sum_ge1`'s hypothesis `1 ≤ m` is only
  needed for the `m - 1` indexing (`BaselZeta16.cot16_sum_all` holds for all `m`);
  `e8_short` is the `length < 8` vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta16
import TDLean.Spectral.BaselZeta14Value

namespace TDLean.Spectral.BaselZeta16Value

open Finset Filter Topology
open TDLean.Spectral.BaselZeta6 (tendsto_t)
open TDLean.Spectral.BaselZeta16 (e8 s16 G16 H16 G16_cont H16_cont)
open TDLean.Spectral.BaselZeta6Value (c6 c4 c2 c6_eq_s6 c4_eq_s4 c2_eq_s2)
open TDLean.Spectral.BaselZeta8Value (c8 c8_eq_s8)
open TDLean.Spectral.BaselZeta10Value (c10 c10_eq_s10)
open TDLean.Spectral.BaselZeta12Value (c12 c12_eq_s12)
open TDLean.Spectral.BaselZeta14Value (c14 c14_eq_s14)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta16Value.v : zterm16. `1/(k+1)¹⁶`. -/
noncomputable def zterm16 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 16)⁻¹

/-- ORACLE: spectral-theory/BaselZeta16Value.v : zpart16. `Σ_{k ≤ N} 1/(k+1)¹⁶`. -/
noncomputable def zpart16 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm16 k

theorem zpart16_eq_BaselZeta16 (N : ℕ) : zpart16 N = BaselZeta16.zpart16 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta16Value.v : e8_short. `e₈` vanishes on lists of length
`≤ 7`. -/
theorem e8_short (rs : List ℝ) (hl : rs.length ≤ 7) : e8 rs = 0 :=
  BaselZeta16.e8_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta16Value.v : cot16_sum_ge1.
`Σ_{k=1}^m cot¹⁶(kπ/(2m+1)) = (355565568m¹⁶+…+28733079375m)/488462349375` for `m ≥ 1`
(Coq's `sum_f_R0 _ (m-1)`; for all `m` in `range m` form: `BaselZeta16.cot16_sum_all`). -/
theorem cot16_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 16 =
      (355565568 * (m : ℝ) ^ 16 + 2844524544 * m ^ 15 + 5987696640 * m ^ 14 -
        7865303040 * m ^ 13 - 37908242432 * m ^ 12 + 4225351680 * m ^ 11 +
        113821052928 * m ^ 10 + 3943976960 * m ^ 9 - 229552173312 * m ^ 8 +
        36110638080 * m ^ 7 + 320686408960 * m ^ 6 - 178793005824 * m ^ 5 -
        249204536352 * m ^ 4 + 355069137600 * m ^ 3 - 168379722000 * m ^ 2 +
        28733079375 * m) / 488462349375 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta16.cot16_sum_all m

/-- ORACLE: spectral-theory/BaselZeta16Value.v : cot16_lo. `cot¹⁶x ≤ 1/x¹⁶` on `(0, π/2)`. -/
theorem cot16_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 16 ≤ (x ^ 16)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 16 = (Real.cot x ^ 2) ^ 8 := by ring
  have e2 : (x ^ 16)⁻¹ = (1 / x ^ 2) ^ 8 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 8

/-- ORACLE: spectral-theory/BaselZeta16Value.v : cot16_hi.
`1/x¹⁶ ≤ 1 + 8cot²x + 28cot⁴x + 56cot⁶x + 70cot⁸x + 56cot¹⁰x + 28cot¹²x + 8cot¹⁴x + cot¹⁶x`
on `(0, π/2)`. -/
theorem cot16_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 16)⁻¹ ≤ 1 + 8 * Real.cot x ^ 2 + 28 * Real.cot x ^ 4 + 56 * Real.cot x ^ 6 +
      70 * Real.cot x ^ 8 + 56 * Real.cot x ^ 10 + 28 * Real.cot x ^ 12 +
      8 * Real.cot x ^ 14 + Real.cot x ^ 16 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 8 * Real.cot x ^ 2 + 28 * Real.cot x ^ 4 + 56 * Real.cot x ^ 6 +
      70 * Real.cot x ^ 8 + 56 * Real.cot x ^ 10 + 28 * Real.cot x ^ 12 +
      8 * Real.cot x ^ 14 + Real.cot x ^ 16 = (1 + Real.cot x ^ 2) ^ 8 := by ring
  have e2 : (x ^ 16)⁻¹ = (1 / x ^ 2) ^ 8 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 8

/-- ORACLE: spectral-theory/BaselZeta16Value.v : c16. -/
noncomputable def c16 (M : ℝ) : ℝ :=
  (355565568 * M ^ 16 + 2844524544 * M ^ 15 + 5987696640 * M ^ 14 -
    7865303040 * M ^ 13 - 37908242432 * M ^ 12 + 4225351680 * M ^ 11 +
    113821052928 * M ^ 10 + 3943976960 * M ^ 9 - 229552173312 * M ^ 8 +
    36110638080 * M ^ 7 + 320686408960 * M ^ 6 - 178793005824 * M ^ 5 -
    249204536352 * M ^ 4 + 355069137600 * M ^ 3 - 168379722000 * M ^ 2 +
    28733079375 * M) / 488462349375

theorem c16_eq_s16 (m : ℕ) : c16 m = s16 m := rfl

/-- ORACLE: spectral-theory/BaselZeta16Value.v : lowb16. -/
noncomputable def lowb16 (n : ℕ) : ℝ :=
  c16 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 16 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 16)

/-- ORACLE: spectral-theory/BaselZeta16Value.v : upb16. -/
noncomputable def upb16 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 8 * c2 ((n + 1 : ℕ) : ℝ) + 28 * c4 ((n + 1 : ℕ) : ℝ) +
      56 * c6 ((n + 1 : ℕ) : ℝ) + 70 * c8 ((n + 1 : ℕ) : ℝ) + 56 * c10 ((n + 1 : ℕ) : ℝ) +
      28 * c12 ((n + 1 : ℕ) : ℝ) + 8 * c14 ((n + 1 : ℕ) : ℝ) + c16 ((n + 1 : ℕ) : ℝ)) *
    (Real.pi ^ 16 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 16)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta16Value.v : zpart16_bounds. -/
theorem zpart16_bounds (n : ℕ) : lowb16 n ≤ zpart16 n ∧ zpart16 n ≤ upb16 n := by
  obtain ⟨lo, hi⟩ := BaselZeta16.zpart16_bounds (n + 1)
  rw [← zpart16_eq_BaselZeta16, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 16 := by positivity
  have hp16 : 0 < Real.pi ^ 16 := by positivity
  have e : zpart16 n =
      Real.pi ^ 16 / (2 * M + 1) ^ 16 * ((2 * M + 1) ^ 16 / Real.pi ^ 16 * zpart16 n) := by
    field_simp
  constructor
  · rw [e, lowb16, ← hM, mul_comm _ (Real.pi ^ 16 / _), hM, c16_eq_s16]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb16, ← hM, mul_comm _ (Real.pi ^ 16 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c16_eq_s16, c14_eq_s14, c12_eq_s12, c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4,
      c2_eq_s2]; ring

private theorem lowb16_eq (n : ℕ) :
    lowb16 n = Real.pi ^ 16 * G16 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta16.lower16_eq, lowb16, den_cast, c16_eq_s16]; ring

private theorem upb16_eq (n : ℕ) :
    upb16 n = Real.pi ^ 16 * (G16 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H16 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta16.upper16_eq, upb16, den_cast, c16_eq_s16, c14_eq_s14, c12_eq_s12,
    c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta16Value.v : lowb16_cv.
`lowb16 → 3617π¹⁶/325641566250`. -/
theorem lowb16_cv : Tendsto lowb16 atTop (𝓝 (3617 * Real.pi ^ 16 / 325641566250)) := by
  have := ((G16_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 16)
  convert this using 2
  · exact lowb16_eq _
  · simp [G16]; ring

/-- ORACLE: spectral-theory/BaselZeta16Value.v : upb16_cv.
`upb16 → 3617π¹⁶/325641566250`. -/
theorem upb16_cv : Tendsto upb16 atTop (𝓝 (3617 * Real.pi ^ 16 / 325641566250)) := by
  have := (((G16_cont.add H16_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 16)
  convert this using 2
  · exact upb16_eq _
  · simp [G16, H16]; ring

/-- ORACLE: spectral-theory/BaselZeta16Value.v : zpart16_cv.
`Σ_{k≤N} 1/(k+1)¹⁶ → 3617π¹⁶/325641566250`. -/
theorem zpart16_cv : Tendsto zpart16 atTop (𝓝 (3617 * Real.pi ^ 16 / 325641566250)) :=
  BaselTrig.Un_cv_squeeze lowb16 zpart16 upb16 _ lowb16_cv upb16_cv zpart16_bounds

/-- ORACLE: spectral-theory/BaselZeta16Value.v : Zpart16_eq. `Zpart 16 N = zpart16 N`. -/
theorem Zpart16_eq (N : ℕ) : Zpart 16 N = zpart16 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm16, show (-(16 : ℝ)) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta16Value.v : zeta_cont_16.
`ζ(16) = 3617π¹⁶/325641566250` for the Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_16 (_Hs0 : (0 : ℝ) < 16) (_Hs1 : (16 : ℝ) ≠ 1) :
    zeta_cont 16 = 3617 * Real.pi ^ 16 / 325641566250 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 16 (by norm_num) (by norm_num) (by norm_num))
    (zpart16_cv.congr fun N => (Zpart16_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)¹⁶ = 3617π¹⁶/325641566250` as a mathlib `HasSum`. -/
theorem hasSum_zterm16 : HasSum zterm16 (3617 * Real.pi ^ 16 / 325641566250) :=
  BaselZeta16.hasSum_zeta16

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `16`. -/
theorem zetaCont_sixteen :
    TDLean.Zeta.zetaCont (16 : ℂ) = ((3617 * Real.pi ^ 16 / 325641566250 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 16 (by norm_num)
  rw [zeta_cont_16 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta16Value
