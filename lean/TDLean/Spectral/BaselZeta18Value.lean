/-
  TDLean.Spectral.BaselZeta18Value

  ORACLE: spectral-theory/BaselZeta18Value.v

  What the Rocq file proves. `ζ(18) = 43867π¹⁸/38979295480125` for the Euler–Maclaurin
  continuation `zeta_cont` (`zeta_cont_18`), by Cauchy's squeeze at the eighteenth power:
  `cot¹⁸x ≤ 1/x¹⁸ ≤ (1 + cot²x)⁹` on `(0, π/2)` (`cot18_lo`, `cot18_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, …, `Σcot¹⁸` (`cot18_sum_ge1`, extending `cot18_sum` to
  `m = 1, …, 8` with `e9_short`), sandwiches `zpart18 N = Σ_{k≤N} 1/(k+1)¹⁸`
  (`zpart18_bounds`) between two explicit sequences tending to `43867π¹⁸/38979295480125`
  (`lowb18_cv`, `upb18_cv`, `zpart18_cv`); `Zpart 18 = zpart18` (`Zpart18_eq`) and
  `zeta_hookup` give `zeta_cont 18 = 43867π¹⁸/38979295480125`. `43867` is the numerator of
  `B₁₈`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e9` is `Multiset.esymm _ 9` (`BaselZeta18.e9_eq_esymm`). `zpart18 N =
  BaselZeta18.zpart18 (N+1)` (`zpart18_eq_BaselZeta18`); `c18 m = BaselZeta18.s18 m`
  (`c18_eq_s18`). Beyond the Rocq file: `HasSum zterm18 (43867π¹⁸/38979295480125)`
  (`hasSum_zterm18`), for the repository's holomorphic continuation
  `TDLean.Zeta.zetaCont 18 = 43867π¹⁸/38979295480125` (`zetaCont_eighteen`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 18 Hs0 Hs1` carries proof arguments;
  `Ell2ZetaCont.zeta_cont` is the hypothesis-free form, so they are kept as unused hypotheses.
  The convergence proofs go through `BaselZeta18`'s continuous polynomials `G18`, `H18` in
  `t = 1/(2m+1)` rather than Rocq's explicit `π¹⁸/M` error bound.

  Findings. All statements are true as stated. `cot18_sum_ge1`'s hypothesis `1 ≤ m` is only
  needed for the `m - 1` indexing (`BaselZeta18.cot18_sum_all` holds for all `m`);
  `e9_short` is the `length < 9` vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta18
import TDLean.Spectral.BaselZeta16Value

namespace TDLean.Spectral.BaselZeta18Value

open Finset Filter Topology
open TDLean.Spectral.BaselZeta6 (tendsto_t)
open TDLean.Spectral.BaselZeta18 (e9 s18 G18 H18 G18_cont H18_cont)
open TDLean.Spectral.BaselZeta6Value (c6 c4 c2 c6_eq_s6 c4_eq_s4 c2_eq_s2)
open TDLean.Spectral.BaselZeta8Value (c8 c8_eq_s8)
open TDLean.Spectral.BaselZeta10Value (c10 c10_eq_s10)
open TDLean.Spectral.BaselZeta12Value (c12 c12_eq_s12)
open TDLean.Spectral.BaselZeta14Value (c14 c14_eq_s14)
open TDLean.Spectral.BaselZeta16Value (c16 c16_eq_s16)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta18Value.v : zterm18. `1/(k+1)¹⁸`. -/
noncomputable def zterm18 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 18)⁻¹

/-- ORACLE: spectral-theory/BaselZeta18Value.v : zpart18. `Σ_{k ≤ N} 1/(k+1)¹⁸`. -/
noncomputable def zpart18 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm18 k

theorem zpart18_eq_BaselZeta18 (N : ℕ) : zpart18 N = BaselZeta18.zpart18 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta18Value.v : e9_short. `e₉` vanishes on lists of length
`≤ 8`. -/
theorem e9_short (rs : List ℝ) (hl : rs.length ≤ 8) : e9 rs = 0 :=
  BaselZeta18.e9_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta18Value.v : cot18_sum_ge1.
`Σ_{k=1}^m cot¹⁸(kπ/(2m+1)) = (57497354240m¹⁸+…−10257709336875m)/194896477400625` for
`m ≥ 1` (Coq's `sum_f_R0 _ (m-1)`; for all `m` in `range m` form:
`BaselZeta18.cot18_sum_all`). -/
theorem cot18_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 18 =
      (57497354240 * (m : ℝ) ^ 18 + 517476188160 * m ^ 17 + 1348049829888 * m ^ 16 -
        945061625856 * m ^ 15 - 8729222676480 * m ^ 14 - 3512869355520 * m ^ 13 +
        27870040670208 * m ^ 12 + 17404258222080 * m ^ 11 - 63854225021952 * m ^ 10 -
        30585496898560 * m ^ 9 + 114647373646848 * m ^ 8 + 11944485550080 * m ^ 7 -
        151382565118080 * m ^ 6 + 58945806642816 * m ^ 5 + 114858861928128 * m ^ 4 -
        140954177203200 * m ^ 3 + 62637378970950 * m ^ 2 - 10257709336875 * m) /
        194896477400625 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta18.cot18_sum_all m

/-- ORACLE: spectral-theory/BaselZeta18Value.v : cot18_lo. `cot¹⁸x ≤ 1/x¹⁸` on `(0, π/2)`. -/
theorem cot18_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 18 ≤ (x ^ 18)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 18 = (Real.cot x ^ 2) ^ 9 := by ring
  have e2 : (x ^ 18)⁻¹ = (1 / x ^ 2) ^ 9 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 9

/-- ORACLE: spectral-theory/BaselZeta18Value.v : cot18_hi.
`1/x¹⁸ ≤ (1 + cot²x)⁹`, expanded, on `(0, π/2)`. -/
theorem cot18_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 18)⁻¹ ≤ 1 + 9 * Real.cot x ^ 2 + 36 * Real.cot x ^ 4 + 84 * Real.cot x ^ 6 +
      126 * Real.cot x ^ 8 + 126 * Real.cot x ^ 10 + 84 * Real.cot x ^ 12 +
      36 * Real.cot x ^ 14 + 9 * Real.cot x ^ 16 + Real.cot x ^ 18 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 9 * Real.cot x ^ 2 + 36 * Real.cot x ^ 4 + 84 * Real.cot x ^ 6 +
      126 * Real.cot x ^ 8 + 126 * Real.cot x ^ 10 + 84 * Real.cot x ^ 12 +
      36 * Real.cot x ^ 14 + 9 * Real.cot x ^ 16 + Real.cot x ^ 18 =
      (1 + Real.cot x ^ 2) ^ 9 := by ring
  have e2 : (x ^ 18)⁻¹ = (1 / x ^ 2) ^ 9 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 9

/-- ORACLE: spectral-theory/BaselZeta18Value.v : c18. -/
noncomputable def c18 (M : ℝ) : ℝ :=
  (57497354240 * M ^ 18 + 517476188160 * M ^ 17 + 1348049829888 * M ^ 16 -
    945061625856 * M ^ 15 - 8729222676480 * M ^ 14 - 3512869355520 * M ^ 13 +
    27870040670208 * M ^ 12 + 17404258222080 * M ^ 11 - 63854225021952 * M ^ 10 -
    30585496898560 * M ^ 9 + 114647373646848 * M ^ 8 + 11944485550080 * M ^ 7 -
    151382565118080 * M ^ 6 + 58945806642816 * M ^ 5 + 114858861928128 * M ^ 4 -
    140954177203200 * M ^ 3 + 62637378970950 * M ^ 2 - 10257709336875 * M) /
    194896477400625

theorem c18_eq_s18 (m : ℕ) : c18 m = s18 m := rfl

/-- ORACLE: spectral-theory/BaselZeta18Value.v : lowb18. -/
noncomputable def lowb18 (n : ℕ) : ℝ :=
  c18 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 18 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 18)

/-- ORACLE: spectral-theory/BaselZeta18Value.v : upb18. -/
noncomputable def upb18 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 9 * c2 ((n + 1 : ℕ) : ℝ) + 36 * c4 ((n + 1 : ℕ) : ℝ) +
      84 * c6 ((n + 1 : ℕ) : ℝ) + 126 * c8 ((n + 1 : ℕ) : ℝ) + 126 * c10 ((n + 1 : ℕ) : ℝ) +
      84 * c12 ((n + 1 : ℕ) : ℝ) + 36 * c14 ((n + 1 : ℕ) : ℝ) + 9 * c16 ((n + 1 : ℕ) : ℝ) +
      c18 ((n + 1 : ℕ) : ℝ)) *
    (Real.pi ^ 18 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 18)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta18Value.v : zpart18_bounds. -/
theorem zpart18_bounds (n : ℕ) : lowb18 n ≤ zpart18 n ∧ zpart18 n ≤ upb18 n := by
  obtain ⟨lo, hi⟩ := BaselZeta18.zpart18_bounds (n + 1)
  rw [← zpart18_eq_BaselZeta18, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 18 := by positivity
  have hp18 : 0 < Real.pi ^ 18 := by positivity
  have e : zpart18 n =
      Real.pi ^ 18 / (2 * M + 1) ^ 18 * ((2 * M + 1) ^ 18 / Real.pi ^ 18 * zpart18 n) := by
    field_simp
  constructor
  · rw [e, lowb18, ← hM, mul_comm _ (Real.pi ^ 18 / _), hM, c18_eq_s18]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb18, ← hM, mul_comm _ (Real.pi ^ 18 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c18_eq_s18, c16_eq_s16, c14_eq_s14, c12_eq_s12, c10_eq_s10, c8_eq_s8, c6_eq_s6,
      c4_eq_s4, c2_eq_s2]; ring

private theorem lowb18_eq (n : ℕ) :
    lowb18 n = Real.pi ^ 18 * G18 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta18.lower18_eq, lowb18, den_cast, c18_eq_s18]; ring

private theorem upb18_eq (n : ℕ) :
    upb18 n = Real.pi ^ 18 * (G18 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H18 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta18.upper18_eq, upb18, den_cast, c18_eq_s18, c16_eq_s16, c14_eq_s14,
    c12_eq_s12, c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta18Value.v : lowb18_cv.
`lowb18 → 43867π¹⁸/38979295480125`. -/
theorem lowb18_cv : Tendsto lowb18 atTop (𝓝 (43867 * Real.pi ^ 18 / 38979295480125)) := by
  have := ((G18_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 18)
  convert this using 2
  · exact lowb18_eq _
  · simp [G18]; ring

/-- ORACLE: spectral-theory/BaselZeta18Value.v : upb18_cv.
`upb18 → 43867π¹⁸/38979295480125`. -/
theorem upb18_cv : Tendsto upb18 atTop (𝓝 (43867 * Real.pi ^ 18 / 38979295480125)) := by
  have := (((G18_cont.add H18_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 18)
  convert this using 2
  · exact upb18_eq _
  · simp [G18, H18]; ring

/-- ORACLE: spectral-theory/BaselZeta18Value.v : zpart18_cv.
`Σ_{k≤N} 1/(k+1)¹⁸ → 43867π¹⁸/38979295480125`. -/
theorem zpart18_cv : Tendsto zpart18 atTop (𝓝 (43867 * Real.pi ^ 18 / 38979295480125)) :=
  BaselTrig.Un_cv_squeeze lowb18 zpart18 upb18 _ lowb18_cv upb18_cv zpart18_bounds

/-- ORACLE: spectral-theory/BaselZeta18Value.v : Zpart18_eq. `Zpart 18 N = zpart18 N`. -/
theorem Zpart18_eq (N : ℕ) : Zpart 18 N = zpart18 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm18, show (-(18 : ℝ)) = ((-18 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta18Value.v : zeta_cont_18.
`ζ(18) = 43867π¹⁸/38979295480125` for the Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_18 (_Hs0 : (0 : ℝ) < 18) (_Hs1 : (18 : ℝ) ≠ 1) :
    zeta_cont 18 = 43867 * Real.pi ^ 18 / 38979295480125 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 18 (by norm_num) (by norm_num) (by norm_num))
    (zpart18_cv.congr fun N => (Zpart18_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)¹⁸ = 43867π¹⁸/38979295480125` as a mathlib `HasSum`. -/
theorem hasSum_zterm18 : HasSum zterm18 (43867 * Real.pi ^ 18 / 38979295480125) :=
  BaselZeta18.hasSum_zeta18

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `18`. -/
theorem zetaCont_eighteen :
    TDLean.Zeta.zetaCont (18 : ℂ) = ((43867 * Real.pi ^ 18 / 38979295480125 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 18 (by norm_num)
  rw [zeta_cont_18 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta18Value
