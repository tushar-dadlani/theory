/-
  TDLean.Spectral.BaselZeta10Value

  ORACLE: spectral-theory/BaselZeta10Value.v

  What the Rocq file proves. `ζ(10) = π¹⁰/93555` for the Euler–Maclaurin continuation
  `zeta_cont` (`zeta_cont_10`), by Cauchy's squeeze at the tenth power:
  `cot¹⁰x ≤ 1/x¹⁰ ≤ (1 + cot²x)⁵` on `(0, π/2)` (`cot10_lo`, `cot10_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, …, `Σcot¹⁰` (`cot10_sum_ge1`, extending `cot10_sum` to
  `m = 1, …, 4` with `e5_short`), sandwiches `zpart10 N = Σ_{k≤N} 1/(k+1)¹⁰`
  (`zpart10_bounds`) between two explicit sequences tending to `π¹⁰/93555` (`lowb10_cv`,
  `upb10_cv`, `zpart10_cv`); `Zpart 10 = zpart10` (`Zpart10_eq`) and `zeta_hookup` give
  `zeta_cont 10 = π¹⁰/93555`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e5` is `Multiset.esymm _ 5` (`BaselZeta10.e5_eq_esymm`). `zpart10 N =
  BaselZeta10.zpart10 (N+1)` (`zpart10_eq_BaselZeta10`); `c10 m = BaselZeta10.s10 m`
  (`c10_eq_s10`). Beyond the Rocq file: `HasSum zterm10 (π¹⁰/93555)` (`hasSum_zterm10`) and,
  for the repository's holomorphic continuation, `TDLean.Zeta.zetaCont 10 = π¹⁰/93555`
  (`zetaCont_ten`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 10 Hs0 Hs1` carries proof arguments;
  `Ell2ZetaCont.zeta_cont` is the hypothesis-free form, so they are kept as unused hypotheses.
  The convergence proofs go through `BaselZeta10`'s continuous polynomials `G10`, `H10` in
  `t = 1/(2m+1)` rather than Rocq's explicit `π¹⁰/M` error bound.

  Findings. All statements are true as stated. `cot10_sum_ge1`'s hypothesis `1 ≤ m` is only
  needed for the `m - 1` indexing (`BaselZeta10.cot10_sum_all` holds for all `m`);
  `e5_short` is the `length < 5` vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta10
import TDLean.Spectral.BaselZeta8Value

namespace TDLean.Spectral.BaselZeta10Value

open Finset Filter Topology
open TDLean.Spectral.BaselZeta6 (tendsto_t)
open TDLean.Spectral.BaselZeta10 (e5 s10 G10 H10 G10_cont H10_cont)
open TDLean.Spectral.BaselZeta6Value (c6 c4 c2 c6_eq_s6 c4_eq_s4 c2_eq_s2)
open TDLean.Spectral.BaselZeta8Value (c8 c8_eq_s8)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta10Value.v : zterm10. `1/(k+1)¹⁰`. -/
noncomputable def zterm10 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 10)⁻¹

/-- ORACLE: spectral-theory/BaselZeta10Value.v : zpart10. `Σ_{k ≤ N} 1/(k+1)¹⁰`. -/
noncomputable def zpart10 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm10 k

theorem zpart10_eq_BaselZeta10 (N : ℕ) : zpart10 N = BaselZeta10.zpart10 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta10Value.v : e5_short. `e₅` vanishes on lists of length
`≤ 4`. -/
theorem e5_short (rs : List ℝ) (hl : rs.length ≤ 4) : e5 rs = 0 :=
  BaselZeta10.e5_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta10Value.v : cot10_sum_ge1.
`Σ_{k=1}^m cot¹⁰(kπ/(2m+1)) = (1024m¹⁰+…−8505m)/93555` for `m ≥ 1`
(Coq's `sum_f_R0 _ (m-1)`; for all `m` in `range m` form: `BaselZeta10.cot10_sum_all`). -/
theorem cot10_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 10 =
      (1024 * (m : ℝ) ^ 10 + 5120 * m ^ 9 + 3072 * m ^ 8 - 18432 * m ^ 7 - 15424 * m ^ 6 +
        39744 * m ^ 5 + 16736 * m ^ 4 - 64512 * m ^ 3 + 41562 * m ^ 2 - 8505 * m) / 93555 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta10.cot10_sum_all m

/-- ORACLE: spectral-theory/BaselZeta10Value.v : cot10_lo. `cot¹⁰x ≤ 1/x¹⁰` on `(0, π/2)`. -/
theorem cot10_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 10 ≤ (x ^ 10)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 10 = (Real.cot x ^ 2) ^ 5 := by ring
  have e2 : (x ^ 10)⁻¹ = (1 / x ^ 2) ^ 5 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 5

/-- ORACLE: spectral-theory/BaselZeta10Value.v : cot10_hi.
`1/x¹⁰ ≤ 1 + 5cot²x + 10cot⁴x + 10cot⁶x + 5cot⁸x + cot¹⁰x` on `(0, π/2)`. -/
theorem cot10_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 10)⁻¹ ≤ 1 + 5 * Real.cot x ^ 2 + 10 * Real.cot x ^ 4 + 10 * Real.cot x ^ 6 +
      5 * Real.cot x ^ 8 + Real.cot x ^ 10 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 5 * Real.cot x ^ 2 + 10 * Real.cot x ^ 4 + 10 * Real.cot x ^ 6 +
      5 * Real.cot x ^ 8 + Real.cot x ^ 10 = (1 + Real.cot x ^ 2) ^ 5 := by ring
  have e2 : (x ^ 10)⁻¹ = (1 / x ^ 2) ^ 5 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 5

/-- ORACLE: spectral-theory/BaselZeta10Value.v : c10. -/
noncomputable def c10 (M : ℝ) : ℝ :=
  (1024 * M ^ 10 + 5120 * M ^ 9 + 3072 * M ^ 8 - 18432 * M ^ 7 - 15424 * M ^ 6 +
    39744 * M ^ 5 + 16736 * M ^ 4 - 64512 * M ^ 3 + 41562 * M ^ 2 - 8505 * M) / 93555

theorem c10_eq_s10 (m : ℕ) : c10 m = s10 m := rfl

/-- ORACLE: spectral-theory/BaselZeta10Value.v : lowb10. -/
noncomputable def lowb10 (n : ℕ) : ℝ :=
  c10 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 10 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 10)

/-- ORACLE: spectral-theory/BaselZeta10Value.v : upb10. -/
noncomputable def upb10 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 5 * c2 ((n + 1 : ℕ) : ℝ) + 10 * c4 ((n + 1 : ℕ) : ℝ) +
      10 * c6 ((n + 1 : ℕ) : ℝ) + 5 * c8 ((n + 1 : ℕ) : ℝ) + c10 ((n + 1 : ℕ) : ℝ)) *
    (Real.pi ^ 10 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 10)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta10Value.v : zpart10_bounds. -/
theorem zpart10_bounds (n : ℕ) : lowb10 n ≤ zpart10 n ∧ zpart10 n ≤ upb10 n := by
  obtain ⟨lo, hi⟩ := BaselZeta10.zpart10_bounds (n + 1)
  rw [← zpart10_eq_BaselZeta10, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 10 := by positivity
  have hp10 : 0 < Real.pi ^ 10 := by positivity
  have e : zpart10 n =
      Real.pi ^ 10 / (2 * M + 1) ^ 10 * ((2 * M + 1) ^ 10 / Real.pi ^ 10 * zpart10 n) := by
    field_simp
  constructor
  · rw [e, lowb10, ← hM, mul_comm _ (Real.pi ^ 10 / _), hM, c10_eq_s10]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb10, ← hM, mul_comm _ (Real.pi ^ 10 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem lowb10_eq (n : ℕ) :
    lowb10 n = Real.pi ^ 10 * G10 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta10.lower10_eq, lowb10, den_cast, c10_eq_s10]; ring

private theorem upb10_eq (n : ℕ) :
    upb10 n = Real.pi ^ 10 * (G10 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H10 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta10.upper10_eq, upb10, den_cast, c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4,
    c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta10Value.v : lowb10_cv. `lowb10 → π¹⁰/93555`. -/
theorem lowb10_cv : Tendsto lowb10 atTop (𝓝 (Real.pi ^ 10 / 93555)) := by
  have := ((G10_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 10)
  convert this using 2
  · exact lowb10_eq _
  · simp [G10]; ring

/-- ORACLE: spectral-theory/BaselZeta10Value.v : upb10_cv. `upb10 → π¹⁰/93555`. -/
theorem upb10_cv : Tendsto upb10 atTop (𝓝 (Real.pi ^ 10 / 93555)) := by
  have := (((G10_cont.add H10_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 10)
  convert this using 2
  · exact upb10_eq _
  · simp [G10, H10]; ring

/-- ORACLE: spectral-theory/BaselZeta10Value.v : zpart10_cv.
`Σ_{k≤N} 1/(k+1)¹⁰ → π¹⁰/93555`. -/
theorem zpart10_cv : Tendsto zpart10 atTop (𝓝 (Real.pi ^ 10 / 93555)) :=
  BaselTrig.Un_cv_squeeze lowb10 zpart10 upb10 _ lowb10_cv upb10_cv zpart10_bounds

/-- ORACLE: spectral-theory/BaselZeta10Value.v : Zpart10_eq. `Zpart 10 N = zpart10 N`. -/
theorem Zpart10_eq (N : ℕ) : Zpart 10 N = zpart10 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm10, show (-(10 : ℝ)) = ((-10 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta10Value.v : zeta_cont_10. `ζ(10) = π¹⁰/93555` for the
Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_10 (_Hs0 : (0 : ℝ) < 10) (_Hs1 : (10 : ℝ) ≠ 1) :
    zeta_cont 10 = Real.pi ^ 10 / 93555 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 10 (by norm_num) (by norm_num) (by norm_num))
    (zpart10_cv.congr fun N => (Zpart10_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)¹⁰ = π¹⁰/93555` as a mathlib `HasSum`. -/
theorem hasSum_zterm10 : HasSum zterm10 (Real.pi ^ 10 / 93555) := BaselZeta10.hasSum_zeta10

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `10`. -/
theorem zetaCont_ten :
    TDLean.Zeta.zetaCont (10 : ℂ) = ((Real.pi ^ 10 / 93555 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 10 (by norm_num)
  rw [zeta_cont_10 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta10Value
