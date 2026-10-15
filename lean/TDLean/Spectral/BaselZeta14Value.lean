/-
  TDLean.Spectral.BaselZeta14Value

  ORACLE: spectral-theory/BaselZeta14Value.v

  What the Rocq file proves. `ζ(14) = 2π¹⁴/18243225` for the Euler–Maclaurin continuation
  `zeta_cont` (`zeta_cont_14`), by Cauchy's squeeze at the fourteenth power:
  `cot¹⁴x ≤ 1/x¹⁴ ≤ (1 + cot²x)⁷` on `(0, π/2)` (`cot14_lo`, `cot14_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, …, `Σcot¹⁴` (`cot14_sum_ge1`, extending `cot14_sum` to
  `m = 1, …, 6` with `e7_short`), sandwiches `zpart14 N = Σ_{k≤N} 1/(k+1)¹⁴`
  (`zpart14_bounds`) between two explicit sequences tending to `2π¹⁴/18243225`
  (`lowb14_cv`, `upb14_cv`, `zpart14_cv`); `Zpart 14 = zpart14` (`Zpart14_eq`) and
  `zeta_hookup` give `zeta_cont 14 = 2π¹⁴/18243225`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e7` is `Multiset.esymm _ 7` (`BaselZeta14.e7_eq_esymm`). `zpart14 N =
  BaselZeta14.zpart14 (N+1)` (`zpart14_eq_BaselZeta14`); `c14 m = BaselZeta14.s14 m`
  (`c14_eq_s14`). Beyond the Rocq file: `HasSum zterm14 (2π¹⁴/18243225)`
  (`hasSum_zterm14`) and, for the repository's holomorphic continuation,
  `TDLean.Zeta.zetaCont 14 = 2π¹⁴/18243225` (`zetaCont_fourteen`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 14 Hs0 Hs1` carries proof arguments;
  `Ell2ZetaCont.zeta_cont` is the hypothesis-free form, so they are kept as unused hypotheses.
  The convergence proofs go through `BaselZeta14`'s continuous polynomials `G14`, `H14` in
  `t = 1/(2m+1)` rather than Rocq's explicit `π¹⁴/M` error bound.

  Findings. All statements are true as stated. `cot14_sum_ge1`'s hypothesis `1 ≤ m` is only
  needed for the `m - 1` indexing (`BaselZeta14.cot14_sum_all` holds for all `m`);
  `e7_short` is the `length < 7` vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta14
import TDLean.Spectral.BaselZeta12Value

namespace TDLean.Spectral.BaselZeta14Value

open Finset Filter Topology
open TDLean.Spectral.BaselZeta6 (tendsto_t)
open TDLean.Spectral.BaselZeta14 (e7 s14 G14 H14 G14_cont H14_cont)
open TDLean.Spectral.BaselZeta6Value (c6 c4 c2 c6_eq_s6 c4_eq_s4 c2_eq_s2)
open TDLean.Spectral.BaselZeta8Value (c8 c8_eq_s8)
open TDLean.Spectral.BaselZeta10Value (c10 c10_eq_s10)
open TDLean.Spectral.BaselZeta12Value (c12 c12_eq_s12)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta14Value.v : zterm14. `1/(k+1)¹⁴`. -/
noncomputable def zterm14 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 14)⁻¹

/-- ORACLE: spectral-theory/BaselZeta14Value.v : zpart14. `Σ_{k ≤ N} 1/(k+1)¹⁴`. -/
noncomputable def zpart14 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm14 k

theorem zpart14_eq_BaselZeta14 (N : ℕ) : zpart14 N = BaselZeta14.zpart14 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta14Value.v : e7_short. `e₇` vanishes on lists of length
`≤ 6`. -/
theorem e7_short (rs : List ℝ) (hl : rs.length ≤ 6) : e7 rs = 0 :=
  BaselZeta14.e7_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta14Value.v : cot14_sum_ge1.
`Σ_{k=1}^m cot¹⁴(kπ/(2m+1)) = (491520m¹⁴+…−18243225m)/273648375` for `m ≥ 1`
(Coq's `sum_f_R0 _ (m-1)`; for all `m` in `range m` form: `BaselZeta14.cot14_sum_all`). -/
theorem cot14_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 14 =
      (491520 * (m : ℝ) ^ 14 + 3440640 * m ^ 13 + 5521408 * m ^ 12 - 11599872 * m ^ 11 -
        33297408 * m ^ 10 + 21847040 * m ^ 9 + 87991296 * m ^ 8 - 47290368 * m ^ 7 -
        139644800 * m ^ 6 + 113541504 * m ^ 5 + 113995584 * m ^ 4 - 198457344 * m ^ 3 +
        101829150 * m ^ 2 - 18243225 * m) / 273648375 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta14.cot14_sum_all m

/-- ORACLE: spectral-theory/BaselZeta14Value.v : cot14_lo. `cot¹⁴x ≤ 1/x¹⁴` on `(0, π/2)`. -/
theorem cot14_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 14 ≤ (x ^ 14)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 14 = (Real.cot x ^ 2) ^ 7 := by ring
  have e2 : (x ^ 14)⁻¹ = (1 / x ^ 2) ^ 7 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 7

/-- ORACLE: spectral-theory/BaselZeta14Value.v : cot14_hi.
`1/x¹⁴ ≤ 1 + 7cot²x + 21cot⁴x + 35cot⁶x + 35cot⁸x + 21cot¹⁰x + 7cot¹²x + cot¹⁴x`
on `(0, π/2)`. -/
theorem cot14_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 14)⁻¹ ≤ 1 + 7 * Real.cot x ^ 2 + 21 * Real.cot x ^ 4 + 35 * Real.cot x ^ 6 +
      35 * Real.cot x ^ 8 + 21 * Real.cot x ^ 10 + 7 * Real.cot x ^ 12 + Real.cot x ^ 14 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 7 * Real.cot x ^ 2 + 21 * Real.cot x ^ 4 + 35 * Real.cot x ^ 6 +
      35 * Real.cot x ^ 8 + 21 * Real.cot x ^ 10 + 7 * Real.cot x ^ 12 + Real.cot x ^ 14 =
      (1 + Real.cot x ^ 2) ^ 7 := by ring
  have e2 : (x ^ 14)⁻¹ = (1 / x ^ 2) ^ 7 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 7

/-- ORACLE: spectral-theory/BaselZeta14Value.v : c14. -/
noncomputable def c14 (M : ℝ) : ℝ :=
  (491520 * M ^ 14 + 3440640 * M ^ 13 + 5521408 * M ^ 12 - 11599872 * M ^ 11 -
    33297408 * M ^ 10 + 21847040 * M ^ 9 + 87991296 * M ^ 8 - 47290368 * M ^ 7 -
    139644800 * M ^ 6 + 113541504 * M ^ 5 + 113995584 * M ^ 4 - 198457344 * M ^ 3 +
    101829150 * M ^ 2 - 18243225 * M) / 273648375

theorem c14_eq_s14 (m : ℕ) : c14 m = s14 m := rfl

/-- ORACLE: spectral-theory/BaselZeta14Value.v : lowb14. -/
noncomputable def lowb14 (n : ℕ) : ℝ :=
  c14 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 14 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 14)

/-- ORACLE: spectral-theory/BaselZeta14Value.v : upb14. -/
noncomputable def upb14 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 7 * c2 ((n + 1 : ℕ) : ℝ) + 21 * c4 ((n + 1 : ℕ) : ℝ) +
      35 * c6 ((n + 1 : ℕ) : ℝ) + 35 * c8 ((n + 1 : ℕ) : ℝ) + 21 * c10 ((n + 1 : ℕ) : ℝ) +
      7 * c12 ((n + 1 : ℕ) : ℝ) + c14 ((n + 1 : ℕ) : ℝ)) *
    (Real.pi ^ 14 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 14)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta14Value.v : zpart14_bounds. -/
theorem zpart14_bounds (n : ℕ) : lowb14 n ≤ zpart14 n ∧ zpart14 n ≤ upb14 n := by
  obtain ⟨lo, hi⟩ := BaselZeta14.zpart14_bounds (n + 1)
  rw [← zpart14_eq_BaselZeta14, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 14 := by positivity
  have hp14 : 0 < Real.pi ^ 14 := by positivity
  have e : zpart14 n =
      Real.pi ^ 14 / (2 * M + 1) ^ 14 * ((2 * M + 1) ^ 14 / Real.pi ^ 14 * zpart14 n) := by
    field_simp
  constructor
  · rw [e, lowb14, ← hM, mul_comm _ (Real.pi ^ 14 / _), hM, c14_eq_s14]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb14, ← hM, mul_comm _ (Real.pi ^ 14 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c14_eq_s14, c12_eq_s12, c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem lowb14_eq (n : ℕ) :
    lowb14 n = Real.pi ^ 14 * G14 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta14.lower14_eq, lowb14, den_cast, c14_eq_s14]; ring

private theorem upb14_eq (n : ℕ) :
    upb14 n = Real.pi ^ 14 * (G14 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H14 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta14.upper14_eq, upb14, den_cast, c14_eq_s14, c12_eq_s12, c10_eq_s10, c8_eq_s8,
    c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta14Value.v : lowb14_cv. `lowb14 → 2π¹⁴/18243225`. -/
theorem lowb14_cv : Tendsto lowb14 atTop (𝓝 (2 * Real.pi ^ 14 / 18243225)) := by
  have := ((G14_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 14)
  convert this using 2
  · exact lowb14_eq _
  · simp [G14]; ring

/-- ORACLE: spectral-theory/BaselZeta14Value.v : upb14_cv. `upb14 → 2π¹⁴/18243225`. -/
theorem upb14_cv : Tendsto upb14 atTop (𝓝 (2 * Real.pi ^ 14 / 18243225)) := by
  have := (((G14_cont.add H14_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 14)
  convert this using 2
  · exact upb14_eq _
  · simp [G14, H14]; ring

/-- ORACLE: spectral-theory/BaselZeta14Value.v : zpart14_cv.
`Σ_{k≤N} 1/(k+1)¹⁴ → 2π¹⁴/18243225`. -/
theorem zpart14_cv : Tendsto zpart14 atTop (𝓝 (2 * Real.pi ^ 14 / 18243225)) :=
  BaselTrig.Un_cv_squeeze lowb14 zpart14 upb14 _ lowb14_cv upb14_cv zpart14_bounds

/-- ORACLE: spectral-theory/BaselZeta14Value.v : Zpart14_eq. `Zpart 14 N = zpart14 N`. -/
theorem Zpart14_eq (N : ℕ) : Zpart 14 N = zpart14 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm14, show (-(14 : ℝ)) = ((-14 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta14Value.v : zeta_cont_14. `ζ(14) = 2π¹⁴/18243225` for
the Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_14 (_Hs0 : (0 : ℝ) < 14) (_Hs1 : (14 : ℝ) ≠ 1) :
    zeta_cont 14 = 2 * Real.pi ^ 14 / 18243225 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 14 (by norm_num) (by norm_num) (by norm_num))
    (zpart14_cv.congr fun N => (Zpart14_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)¹⁴ = 2π¹⁴/18243225` as a mathlib `HasSum`. -/
theorem hasSum_zterm14 : HasSum zterm14 (2 * Real.pi ^ 14 / 18243225) :=
  BaselZeta14.hasSum_zeta14

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `14`. -/
theorem zetaCont_fourteen :
    TDLean.Zeta.zetaCont (14 : ℂ) = ((2 * Real.pi ^ 14 / 18243225 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 14 (by norm_num)
  rw [zeta_cont_14 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta14Value
