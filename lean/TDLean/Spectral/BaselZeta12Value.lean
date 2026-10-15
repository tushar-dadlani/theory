/-
  TDLean.Spectral.BaselZeta12Value

  ORACLE: spectral-theory/BaselZeta12Value.v

  What the Rocq file proves. `ζ(12) = 691π¹²/638512875` for the Euler–Maclaurin continuation
  `zeta_cont` (`zeta_cont_12`), by Cauchy's squeeze at the twelfth power:
  `cot¹²x ≤ 1/x¹² ≤ (1 + cot²x)⁶` on `(0, π/2)` (`cot12_lo`, `cot12_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, …, `Σcot¹²` (`cot12_sum_ge1`, extending `cot12_sum` to
  `m = 1, …, 5` with `e6_short`), sandwiches `zpart12 N = Σ_{k≤N} 1/(k+1)¹²`
  (`zpart12_bounds`) between two explicit sequences tending to `691π¹²/638512875`
  (`lowb12_cv`, `upb12_cv`, `zpart12_cv`); `Zpart 12 = zpart12` (`Zpart12_eq`) and
  `zeta_hookup` give `zeta_cont 12 = 691π¹²/638512875`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e6` is `Multiset.esymm _ 6` (`BaselZeta12.e6_eq_esymm`). `zpart12 N =
  BaselZeta12.zpart12 (N+1)` (`zpart12_eq_BaselZeta12`); `c12 m = BaselZeta12.s12 m`
  (`c12_eq_s12`). Beyond the Rocq file: `HasSum zterm12 (691π¹²/638512875)`
  (`hasSum_zterm12`) and, for the repository's holomorphic continuation,
  `TDLean.Zeta.zetaCont 12 = 691π¹²/638512875` (`zetaCont_twelve`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 12 Hs0 Hs1` carries proof arguments;
  `Ell2ZetaCont.zeta_cont` is the hypothesis-free form, so they are kept as unused hypotheses.
  The convergence proofs go through `BaselZeta12`'s continuous polynomials `G12`, `H12` in
  `t = 1/(2m+1)` rather than Rocq's explicit `π¹²/M` error bound.

  Findings. All statements are true as stated. `cot12_sum_ge1`'s hypothesis `1 ≤ m` is only
  needed for the `m - 1` indexing (`BaselZeta12.cot12_sum_all` holds for all `m`);
  `e6_short` is the `length < 6` vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta12
import TDLean.Spectral.BaselZeta10Value

namespace TDLean.Spectral.BaselZeta12Value

open Finset Filter Topology
open TDLean.Spectral.BaselZeta6 (tendsto_t)
open TDLean.Spectral.BaselZeta12 (e6 s12 G12 H12 G12_cont H12_cont)
open TDLean.Spectral.BaselZeta6Value (c6 c4 c2 c6_eq_s6 c4_eq_s4 c2_eq_s2)
open TDLean.Spectral.BaselZeta8Value (c8 c8_eq_s8)
open TDLean.Spectral.BaselZeta10Value (c10 c10_eq_s10)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta12Value.v : zterm12. `1/(k+1)¹²`. -/
noncomputable def zterm12 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 12)⁻¹

/-- ORACLE: spectral-theory/BaselZeta12Value.v : zpart12. `Σ_{k ≤ N} 1/(k+1)¹²`. -/
noncomputable def zpart12 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm12 k

theorem zpart12_eq_BaselZeta12 (N : ℕ) : zpart12 N = BaselZeta12.zpart12 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta12Value.v : e6_short. `e₆` vanishes on lists of length
`≤ 5`. -/
theorem e6_short (rs : List ℝ) (hl : rs.length ≤ 5) : e6 rs = 0 :=
  BaselZeta12.e6_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta12Value.v : cot12_sum_ge1.
`Σ_{k=1}^m cot¹²(kπ/(2m+1)) = (2830336m¹²+…+49116375m)/638512875` for `m ≥ 1`
(Coq's `sum_f_R0 _ (m-1)`; for all `m` in `range m` form: `BaselZeta12.cot12_sum_all`). -/
theorem cot12_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 12 =
      (2830336 * (m : ℝ) ^ 12 + 16982016 * m ^ 11 + 18745344 * m ^ 10 - 61941760 * m ^ 9 -
        104698368 * m ^ 8 + 139659264 * m ^ 7 + 218421760 * m ^ 6 - 280499712 * m ^ 5 -
        195670872 * m ^ 4 + 456378192 * m ^ 3 - 258446700 * m ^ 2 + 49116375 * m) /
        638512875 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta12.cot12_sum_all m

/-- ORACLE: spectral-theory/BaselZeta12Value.v : cot12_lo. `cot¹²x ≤ 1/x¹²` on `(0, π/2)`. -/
theorem cot12_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 12 ≤ (x ^ 12)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 12 = (Real.cot x ^ 2) ^ 6 := by ring
  have e2 : (x ^ 12)⁻¹ = (1 / x ^ 2) ^ 6 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 6

/-- ORACLE: spectral-theory/BaselZeta12Value.v : cot12_hi.
`1/x¹² ≤ 1 + 6cot²x + 15cot⁴x + 20cot⁶x + 15cot⁸x + 6cot¹⁰x + cot¹²x` on `(0, π/2)`. -/
theorem cot12_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 12)⁻¹ ≤ 1 + 6 * Real.cot x ^ 2 + 15 * Real.cot x ^ 4 + 20 * Real.cot x ^ 6 +
      15 * Real.cot x ^ 8 + 6 * Real.cot x ^ 10 + Real.cot x ^ 12 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 6 * Real.cot x ^ 2 + 15 * Real.cot x ^ 4 + 20 * Real.cot x ^ 6 +
      15 * Real.cot x ^ 8 + 6 * Real.cot x ^ 10 + Real.cot x ^ 12 =
      (1 + Real.cot x ^ 2) ^ 6 := by ring
  have e2 : (x ^ 12)⁻¹ = (1 / x ^ 2) ^ 6 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 6

/-- ORACLE: spectral-theory/BaselZeta12Value.v : c12. -/
noncomputable def c12 (M : ℝ) : ℝ :=
  (2830336 * M ^ 12 + 16982016 * M ^ 11 + 18745344 * M ^ 10 - 61941760 * M ^ 9 -
    104698368 * M ^ 8 + 139659264 * M ^ 7 + 218421760 * M ^ 6 - 280499712 * M ^ 5 -
    195670872 * M ^ 4 + 456378192 * M ^ 3 - 258446700 * M ^ 2 + 49116375 * M) / 638512875

theorem c12_eq_s12 (m : ℕ) : c12 m = s12 m := rfl

/-- ORACLE: spectral-theory/BaselZeta12Value.v : lowb12. -/
noncomputable def lowb12 (n : ℕ) : ℝ :=
  c12 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 12 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 12)

/-- ORACLE: spectral-theory/BaselZeta12Value.v : upb12. -/
noncomputable def upb12 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 6 * c2 ((n + 1 : ℕ) : ℝ) + 15 * c4 ((n + 1 : ℕ) : ℝ) +
      20 * c6 ((n + 1 : ℕ) : ℝ) + 15 * c8 ((n + 1 : ℕ) : ℝ) + 6 * c10 ((n + 1 : ℕ) : ℝ) +
      c12 ((n + 1 : ℕ) : ℝ)) *
    (Real.pi ^ 12 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 12)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta12Value.v : zpart12_bounds. -/
theorem zpart12_bounds (n : ℕ) : lowb12 n ≤ zpart12 n ∧ zpart12 n ≤ upb12 n := by
  obtain ⟨lo, hi⟩ := BaselZeta12.zpart12_bounds (n + 1)
  rw [← zpart12_eq_BaselZeta12, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 12 := by positivity
  have hp12 : 0 < Real.pi ^ 12 := by positivity
  have e : zpart12 n =
      Real.pi ^ 12 / (2 * M + 1) ^ 12 * ((2 * M + 1) ^ 12 / Real.pi ^ 12 * zpart12 n) := by
    field_simp
  constructor
  · rw [e, lowb12, ← hM, mul_comm _ (Real.pi ^ 12 / _), hM, c12_eq_s12]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb12, ← hM, mul_comm _ (Real.pi ^ 12 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c12_eq_s12, c10_eq_s10, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem lowb12_eq (n : ℕ) :
    lowb12 n = Real.pi ^ 12 * G12 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta12.lower12_eq, lowb12, den_cast, c12_eq_s12]; ring

private theorem upb12_eq (n : ℕ) :
    upb12 n = Real.pi ^ 12 * (G12 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H12 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta12.upper12_eq, upb12, den_cast, c12_eq_s12, c10_eq_s10, c8_eq_s8, c6_eq_s6,
    c4_eq_s4, c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta12Value.v : lowb12_cv. `lowb12 → 691π¹²/638512875`. -/
theorem lowb12_cv : Tendsto lowb12 atTop (𝓝 (691 * Real.pi ^ 12 / 638512875)) := by
  have := ((G12_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 12)
  convert this using 2
  · exact lowb12_eq _
  · simp [G12]; ring

/-- ORACLE: spectral-theory/BaselZeta12Value.v : upb12_cv. `upb12 → 691π¹²/638512875`. -/
theorem upb12_cv : Tendsto upb12 atTop (𝓝 (691 * Real.pi ^ 12 / 638512875)) := by
  have := (((G12_cont.add H12_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 12)
  convert this using 2
  · exact upb12_eq _
  · simp [G12, H12]; ring

/-- ORACLE: spectral-theory/BaselZeta12Value.v : zpart12_cv.
`Σ_{k≤N} 1/(k+1)¹² → 691π¹²/638512875`. -/
theorem zpart12_cv : Tendsto zpart12 atTop (𝓝 (691 * Real.pi ^ 12 / 638512875)) :=
  BaselTrig.Un_cv_squeeze lowb12 zpart12 upb12 _ lowb12_cv upb12_cv zpart12_bounds

/-- ORACLE: spectral-theory/BaselZeta12Value.v : Zpart12_eq. `Zpart 12 N = zpart12 N`. -/
theorem Zpart12_eq (N : ℕ) : Zpart 12 N = zpart12 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm12, show (-(12 : ℝ)) = ((-12 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta12Value.v : zeta_cont_12. `ζ(12) = 691π¹²/638512875` for
the Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_12 (_Hs0 : (0 : ℝ) < 12) (_Hs1 : (12 : ℝ) ≠ 1) :
    zeta_cont 12 = 691 * Real.pi ^ 12 / 638512875 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 12 (by norm_num) (by norm_num) (by norm_num))
    (zpart12_cv.congr fun N => (Zpart12_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)¹² = 691π¹²/638512875` as a mathlib `HasSum`. -/
theorem hasSum_zterm12 : HasSum zterm12 (691 * Real.pi ^ 12 / 638512875) :=
  BaselZeta12.hasSum_zeta12

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `12`. -/
theorem zetaCont_twelve :
    TDLean.Zeta.zetaCont (12 : ℂ) = ((691 * Real.pi ^ 12 / 638512875 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 12 (by norm_num)
  rw [zeta_cont_12 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta12Value
