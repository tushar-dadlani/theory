/-
  TDLean.Spectral.BaselZeta20Value

  ORACLE: spectral-theory/BaselZeta20Value.v

  What the Rocq file proves. `ζ(20) = 174611π²⁰/1531329465290625` for the Euler–Maclaurin
  continuation `zeta_cont` (`zeta_cont_20`), by Cauchy's squeeze at the twentieth power:
  `cot²⁰x ≤ 1/x²⁰ ≤ (1 + cot²x)¹⁰` on `(0, π/2)` (`cot20_lo`, `cot20_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, …, `Σcot²⁰` (`cot20_sum_ge1`, extending `cot20_sum` to
  `m = 1, …, 9` with `e10_short`), sandwiches `zpart20 N = Σ_{k≤N} 1/(k+1)²⁰`
  (`zpart20_bounds`) between two explicit sequences tending to `174611π²⁰/1531329465290625`
  (`lowb20_cv`, `upb20_cv`, `zpart20_cv`); `Zpart 20 = zpart20` (`Zpart20_eq`) and
  `zeta_hookup` give `zeta_cont 20 = 174611π²⁰/1531329465290625`. `174611` is the numerator
  of `B₂₀`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e10` is `Multiset.esymm _ 10` (`BaselZeta20.e10_eq_esymm`). `zpart20 N =
  BaselZeta20.zpart20 (N+1)` (`zpart20_eq_BaselZeta20`); `c20 m = BaselZeta20.s20 m`
  (`c20_eq_s20`). Beyond the Rocq file: `HasSum zterm20 (174611π²⁰/1531329465290625)`
  (`hasSum_zterm20`), for the repository's holomorphic continuation
  `TDLean.Zeta.zetaCont 20 = 174611π²⁰/1531329465290625` (`zetaCont_twenty`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 20 Hs0 Hs1` carries proof arguments;
  `Ell2ZetaCont.zeta_cont` is the hypothesis-free form, so they are kept as unused hypotheses.
  The convergence proofs go through `BaselZeta20`'s continuous polynomials `G20`, `H20` in
  `t = 1/(2m+1)` rather than Rocq's explicit `π²⁰/M` error bound.

  Findings. All statements are true as stated. `cot20_sum_ge1`'s hypothesis `1 ≤ m` is only
  needed for the `m - 1` indexing (`BaselZeta20.cot20_sum_all` holds for all `m`);
  `e10_short` is the `length < 10` vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta20
import TDLean.Spectral.BaselZeta18Value

namespace TDLean.Spectral.BaselZeta20Value

open Finset Filter Topology
open TDLean.Spectral.BaselZeta6 (tendsto_t)
open TDLean.Spectral.BaselZeta20 (e10 s20 G20 H20 G20_cont H20_cont)
open TDLean.Spectral.BaselZeta6Value (c6 c4 c2 c6_eq_s6 c4_eq_s4 c2_eq_s2)
open TDLean.Spectral.BaselZeta8Value (c8 c8_eq_s8)
open TDLean.Spectral.BaselZeta10Value (c10 c10_eq_s10)
open TDLean.Spectral.BaselZeta12Value (c12 c12_eq_s12)
open TDLean.Spectral.BaselZeta14Value (c14 c14_eq_s14)
open TDLean.Spectral.BaselZeta16Value (c16 c16_eq_s16)
open TDLean.Spectral.BaselZeta18Value (c18 c18_eq_s18)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta20Value.v : zterm20. `1/(k+1)²⁰`. -/
noncomputable def zterm20 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 20)⁻¹

/-- ORACLE: spectral-theory/BaselZeta20Value.v : zpart20. `Σ_{k ≤ N} 1/(k+1)²⁰`. -/
noncomputable def zpart20 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm20 k

theorem zpart20_eq_BaselZeta20 (N : ℕ) : zpart20 N = BaselZeta20.zpart20 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta20Value.v : e10_short. `e₁₀` vanishes on lists of
length `≤ 9`. -/
theorem e10_short (rs : List ℝ) (hl : rs.length ≤ 9) : e10 rs = 0 :=
  BaselZeta20.e10_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta20Value.v : cot20_sum_ge1.
`Σ_{k=1}^m cot²⁰(kπ/(2m+1)) = (3844950982656m²⁰+…+1531329465290625m)/32157918771103125`
for `m ≥ 1` (Coq's `sum_f_R0 _ (m-1)`; for all `m` in `range m` form:
`BaselZeta20.cot20_sum_all`). -/
theorem cot20_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 20 =
      (3844950982656 * (m : ℝ) ^ 20 + 38449509826560 * m ^ 19 + 119388082012160 * m ^ 18 -
        21318291947520 * m ^ 17 - 771123004047360 * m ^ 16 - 718092745310208 * m ^ 15 +
        2467296918896640 * m ^ 14 + 3308066966077440 * m ^ 13 - 5889732931153920 * m ^ 12 -
        7865002973306880 * m ^ 11 + 12213336262662144 * m ^ 10 + 11220114565253120 * m ^ 9 -
        21448526762288640 * m ^ 8 - 7029281395845120 * m ^ 7 + 28018193075781120 * m ^ 6 -
        7417429978747392 * m ^ 5 - 21102679424539800 * m ^ 4 + 23032396562850000 * m ^ 3 -
        9688684255267500 * m ^ 2 + 1531329465290625 * m) / 32157918771103125 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta20.cot20_sum_all m

/-- ORACLE: spectral-theory/BaselZeta20Value.v : cot20_lo. `cot²⁰x ≤ 1/x²⁰` on `(0, π/2)`. -/
theorem cot20_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 20 ≤ (x ^ 20)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 20 = (Real.cot x ^ 2) ^ 10 := by ring
  have e2 : (x ^ 20)⁻¹ = (1 / x ^ 2) ^ 10 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 10

/-- ORACLE: spectral-theory/BaselZeta20Value.v : cot20_hi.
`1/x²⁰ ≤ (1 + cot²x)¹⁰`, expanded, on `(0, π/2)`. -/
theorem cot20_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 20)⁻¹ ≤ 1 + 10 * Real.cot x ^ 2 + 45 * Real.cot x ^ 4 + 120 * Real.cot x ^ 6 +
      210 * Real.cot x ^ 8 + 252 * Real.cot x ^ 10 + 210 * Real.cot x ^ 12 +
      120 * Real.cot x ^ 14 + 45 * Real.cot x ^ 16 + 10 * Real.cot x ^ 18 +
      Real.cot x ^ 20 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 10 * Real.cot x ^ 2 + 45 * Real.cot x ^ 4 + 120 * Real.cot x ^ 6 +
      210 * Real.cot x ^ 8 + 252 * Real.cot x ^ 10 + 210 * Real.cot x ^ 12 +
      120 * Real.cot x ^ 14 + 45 * Real.cot x ^ 16 + 10 * Real.cot x ^ 18 +
      Real.cot x ^ 20 = (1 + Real.cot x ^ 2) ^ 10 := by ring
  have e2 : (x ^ 20)⁻¹ = (1 / x ^ 2) ^ 10 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 10

/-- ORACLE: spectral-theory/BaselZeta20Value.v : c20. -/
noncomputable def c20 (M : ℝ) : ℝ :=
  (3844950982656 * M ^ 20 + 38449509826560 * M ^ 19 + 119388082012160 * M ^ 18 -
    21318291947520 * M ^ 17 - 771123004047360 * M ^ 16 - 718092745310208 * M ^ 15 +
    2467296918896640 * M ^ 14 + 3308066966077440 * M ^ 13 - 5889732931153920 * M ^ 12 -
    7865002973306880 * M ^ 11 + 12213336262662144 * M ^ 10 + 11220114565253120 * M ^ 9 -
    21448526762288640 * M ^ 8 - 7029281395845120 * M ^ 7 + 28018193075781120 * M ^ 6 -
    7417429978747392 * M ^ 5 - 21102679424539800 * M ^ 4 + 23032396562850000 * M ^ 3 -
    9688684255267500 * M ^ 2 + 1531329465290625 * M) / 32157918771103125

theorem c20_eq_s20 (m : ℕ) : c20 m = s20 m := rfl

/-- ORACLE: spectral-theory/BaselZeta20Value.v : lowb20. -/
noncomputable def lowb20 (n : ℕ) : ℝ :=
  c20 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 20 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 20)

/-- ORACLE: spectral-theory/BaselZeta20Value.v : upb20. -/
noncomputable def upb20 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 10 * c2 ((n + 1 : ℕ) : ℝ) + 45 * c4 ((n + 1 : ℕ) : ℝ) +
      120 * c6 ((n + 1 : ℕ) : ℝ) + 210 * c8 ((n + 1 : ℕ) : ℝ) + 252 * c10 ((n + 1 : ℕ) : ℝ) +
      210 * c12 ((n + 1 : ℕ) : ℝ) + 120 * c14 ((n + 1 : ℕ) : ℝ) +
      45 * c16 ((n + 1 : ℕ) : ℝ) + 10 * c18 ((n + 1 : ℕ) : ℝ) + c20 ((n + 1 : ℕ) : ℝ)) *
    (Real.pi ^ 20 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 20)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta20Value.v : zpart20_bounds. -/
theorem zpart20_bounds (n : ℕ) : lowb20 n ≤ zpart20 n ∧ zpart20 n ≤ upb20 n := by
  obtain ⟨lo, hi⟩ := BaselZeta20.zpart20_bounds (n + 1)
  rw [← zpart20_eq_BaselZeta20, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 20 := by positivity
  have hp20 : 0 < Real.pi ^ 20 := by positivity
  have e : zpart20 n =
      Real.pi ^ 20 / (2 * M + 1) ^ 20 * ((2 * M + 1) ^ 20 / Real.pi ^ 20 * zpart20 n) := by
    field_simp
  constructor
  · rw [e, lowb20, ← hM, mul_comm _ (Real.pi ^ 20 / _), hM, c20_eq_s20]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb20, ← hM, mul_comm _ (Real.pi ^ 20 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c20_eq_s20, c18_eq_s18, c16_eq_s16, c14_eq_s14, c12_eq_s12, c10_eq_s10,
      c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem lowb20_eq (n : ℕ) :
    lowb20 n = Real.pi ^ 20 * G20 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta20.lower20_eq, lowb20, den_cast, c20_eq_s20]; ring

private theorem upb20_eq (n : ℕ) :
    upb20 n = Real.pi ^ 20 * (G20 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H20 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta20.upper20_eq, upb20, den_cast, c20_eq_s20, c18_eq_s18, c16_eq_s16,
    c14_eq_s14, c12_eq_s12, c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta20Value.v : lowb20_cv.
`lowb20 → 174611π²⁰/1531329465290625`. -/
theorem lowb20_cv :
    Tendsto lowb20 atTop (𝓝 (174611 * Real.pi ^ 20 / 1531329465290625)) := by
  have := ((G20_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 20)
  convert this using 2
  · exact lowb20_eq _
  · simp [G20]; ring

/-- ORACLE: spectral-theory/BaselZeta20Value.v : upb20_cv.
`upb20 → 174611π²⁰/1531329465290625`. -/
theorem upb20_cv :
    Tendsto upb20 atTop (𝓝 (174611 * Real.pi ^ 20 / 1531329465290625)) := by
  have := (((G20_cont.add H20_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 20)
  convert this using 2
  · exact upb20_eq _
  · simp [G20, H20]; ring

/-- ORACLE: spectral-theory/BaselZeta20Value.v : zpart20_cv.
`Σ_{k≤N} 1/(k+1)²⁰ → 174611π²⁰/1531329465290625`. -/
theorem zpart20_cv :
    Tendsto zpart20 atTop (𝓝 (174611 * Real.pi ^ 20 / 1531329465290625)) :=
  BaselTrig.Un_cv_squeeze lowb20 zpart20 upb20 _ lowb20_cv upb20_cv zpart20_bounds

/-- ORACLE: spectral-theory/BaselZeta20Value.v : Zpart20_eq. `Zpart 20 N = zpart20 N`. -/
theorem Zpart20_eq (N : ℕ) : Zpart 20 N = zpart20 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm20, show (-(20 : ℝ)) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta20Value.v : zeta_cont_20.
`ζ(20) = 174611π²⁰/1531329465290625` for the Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_20 (_Hs0 : (0 : ℝ) < 20) (_Hs1 : (20 : ℝ) ≠ 1) :
    zeta_cont 20 = 174611 * Real.pi ^ 20 / 1531329465290625 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 20 (by norm_num) (by norm_num) (by norm_num))
    (zpart20_cv.congr fun N => (Zpart20_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)²⁰ = 174611π²⁰/1531329465290625` as a mathlib `HasSum`. -/
theorem hasSum_zterm20 : HasSum zterm20 (174611 * Real.pi ^ 20 / 1531329465290625) :=
  BaselZeta20.hasSum_zeta20

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `20`. -/
theorem zetaCont_twenty :
    TDLean.Zeta.zetaCont (20 : ℂ) = ((174611 * Real.pi ^ 20 / 1531329465290625 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 20 (by norm_num)
  rw [zeta_cont_20 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta20Value
