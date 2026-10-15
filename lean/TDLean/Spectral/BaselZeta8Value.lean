/-
  TDLean.Spectral.BaselZeta8Value

  ORACLE: spectral-theory/BaselZeta8Value.v

  What the Rocq file proves. `ζ(8) = π⁸/9450` for the Euler–Maclaurin continuation
  `zeta_cont` (`zeta_cont_8`), by Cauchy's squeeze at the eighth power:
  `cot⁸x ≤ 1/x⁸ ≤ (1 + cot²x)⁴` on `(0, π/2)` (`cot8_lo`, `cot8_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, …, `Σcot⁸` (`cot8_sum_ge1`, extending `cot8_sum` to
  `m = 1, 2, 3` with `e4_short`), sandwiches `zpart8 N = Σ_{k≤N} 1/(k+1)⁸` (`zpart8_bounds`)
  between two explicit sequences tending to `π⁸/9450` (`lowb8_cv`, `upb8_cv`, `zpart8_cv`);
  `Zpart 8 = zpart8` (`Zpart8_eq`) and `zeta_hookup` give `zeta_cont 8 = π⁸/9450`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e4` is `Multiset.esymm _ 4` (`BaselZeta8.e4_eq_esymm`). `zpart8 N = BaselZeta8.zpart8 (N+1)`
  (`zpart8_eq_BaselZeta8`); `c8 m = BaselZeta8.s8 m` (`c8_eq_s8`). Beyond the Rocq file:
  `HasSum zterm8 (π⁸/9450)` (`hasSum_zterm8`) and, for the repository's holomorphic
  continuation, `TDLean.Zeta.zetaCont 8 = π⁸/9450` (`zetaCont_eight`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 8 Hs0 Hs1` carries proof arguments; `Ell2ZetaCont.zeta_cont`
  is the hypothesis-free form, so they are kept as unused hypotheses. The convergence proofs go
  through `BaselZeta8`'s continuous polynomials `G8`, `H8` in `t = 1/(2m+1)` rather than
  Rocq's explicit `π⁸/M` error bound.

  Findings. All statements are true as stated. `cot8_sum_ge1`'s hypothesis `1 ≤ m` is not
  needed (`BaselZeta8.cot8_sum_all`); `e4_short` is the `length < 4` vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta8
import TDLean.Spectral.BaselZeta6Value

namespace TDLean.Spectral.BaselZeta8Value

open Finset Filter Topology
open TDLean.Spectral.BaselZeta6 (s6 s4 s2 tendsto_t)
open TDLean.Spectral.BaselZeta8 (e4 s8 G8 H8 G8_cont H8_cont)
open TDLean.Spectral.BaselZeta6Value (c6 c4 c2 c6_eq_s6 c4_eq_s4 c2_eq_s2)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta8Value.v : zterm8. `1/(k+1)⁸`. -/
noncomputable def zterm8 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 8)⁻¹

/-- ORACLE: spectral-theory/BaselZeta8Value.v : zpart8. `Σ_{k ≤ N} 1/(k+1)⁸`. -/
noncomputable def zpart8 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm8 k

theorem zpart8_eq_BaselZeta8 (N : ℕ) : zpart8 N = BaselZeta8.zpart8 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta8Value.v : e4_short. `e₄` vanishes on lists of length
`≤ 3`. -/
theorem e4_short (rs : List ℝ) (hl : rs.length ≤ 3) : e4 rs = 0 :=
  BaselZeta8.e4_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta8Value.v : cot8_sum_ge1.
`Σ_{k=1}^m cot⁸(kπ/(2m+1)) = (384m⁸+…+1575m)/14175` for `m ≥ 1`
(the hypothesis is unnecessary: `BaselZeta8.cot8_sum_all`). -/
theorem cot8_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 8 =
      (384 * (m : ℝ) ^ 8 + 1536 * m ^ 7 + 128 * m ^ 6 - 4992 * m ^ 5 - 528 * m ^ 4 +
        9056 * m ^ 3 - 6984 * m ^ 2 + 1575 * m) / 14175 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta8.cot8_sum_all m

/-- ORACLE: spectral-theory/BaselZeta8Value.v : cot8_lo. `cot⁸x ≤ 1/x⁸` on `(0, π/2)`. -/
theorem cot8_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 8 ≤ (x ^ 8)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 8 = (Real.cot x ^ 2) ^ 4 := by ring
  have e2 : (x ^ 8)⁻¹ = (1 / x ^ 2) ^ 4 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 4

/-- ORACLE: spectral-theory/BaselZeta8Value.v : cot8_hi.
`1/x⁸ ≤ 1 + 4cot²x + 6cot⁴x + 4cot⁶x + cot⁸x` on `(0, π/2)`. -/
theorem cot8_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 8)⁻¹ ≤ 1 + 4 * Real.cot x ^ 2 + 6 * Real.cot x ^ 4 + 4 * Real.cot x ^ 6 +
      Real.cot x ^ 8 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 4 * Real.cot x ^ 2 + 6 * Real.cot x ^ 4 + 4 * Real.cot x ^ 6 +
      Real.cot x ^ 8 = (1 + Real.cot x ^ 2) ^ 4 := by ring
  have e2 : (x ^ 8)⁻¹ = (1 / x ^ 2) ^ 4 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 4

/-- ORACLE: spectral-theory/BaselZeta8Value.v : c8. -/
noncomputable def c8 (M : ℝ) : ℝ :=
  (384 * M ^ 8 + 1536 * M ^ 7 + 128 * M ^ 6 - 4992 * M ^ 5 - 528 * M ^ 4 + 9056 * M ^ 3 -
    6984 * M ^ 2 + 1575 * M) / 14175

theorem c8_eq_s8 (m : ℕ) : c8 m = s8 m := rfl

/-- ORACLE: spectral-theory/BaselZeta8Value.v : lowb8. -/
noncomputable def lowb8 (n : ℕ) : ℝ :=
  c8 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 8 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 8)

/-- ORACLE: spectral-theory/BaselZeta8Value.v : upb8. -/
noncomputable def upb8 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 4 * c2 ((n + 1 : ℕ) : ℝ) + 6 * c4 ((n + 1 : ℕ) : ℝ) +
      4 * c6 ((n + 1 : ℕ) : ℝ) + c8 ((n + 1 : ℕ) : ℝ)) *
    (Real.pi ^ 8 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 8)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta8Value.v : zpart8_bounds. -/
theorem zpart8_bounds (n : ℕ) : lowb8 n ≤ zpart8 n ∧ zpart8 n ≤ upb8 n := by
  obtain ⟨lo, hi⟩ := BaselZeta8.zpart8_bounds (n + 1)
  rw [← zpart8_eq_BaselZeta8, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 8 := by positivity
  have hp8 : 0 < Real.pi ^ 8 := by positivity
  have e : zpart8 n =
      Real.pi ^ 8 / (2 * M + 1) ^ 8 * ((2 * M + 1) ^ 8 / Real.pi ^ 8 * zpart8 n) := by
    field_simp
  constructor
  · rw [e, lowb8, ← hM, mul_comm _ (Real.pi ^ 8 / _), hM, c8_eq_s8]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb8, ← hM, mul_comm _ (Real.pi ^ 8 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem lowb8_eq (n : ℕ) :
    lowb8 n = Real.pi ^ 8 * G8 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta8.lower8_eq, lowb8, den_cast, c8_eq_s8]; ring

private theorem upb8_eq (n : ℕ) :
    upb8 n = Real.pi ^ 8 * (G8 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H8 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta8.upper8_eq, upb8, den_cast, c8_eq_s8, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta8Value.v : lowb8_cv. `lowb8 → π⁸/9450`. -/
theorem lowb8_cv : Tendsto lowb8 atTop (𝓝 (Real.pi ^ 8 / 9450)) := by
  have := ((G8_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 8)
  convert this using 2
  · exact lowb8_eq _
  · simp [G8]; ring

/-- ORACLE: spectral-theory/BaselZeta8Value.v : upb8_cv. `upb8 → π⁸/9450`. -/
theorem upb8_cv : Tendsto upb8 atTop (𝓝 (Real.pi ^ 8 / 9450)) := by
  have := (((G8_cont.add H8_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 8)
  convert this using 2
  · exact upb8_eq _
  · simp [G8, H8]; ring

/-- ORACLE: spectral-theory/BaselZeta8Value.v : zpart8_cv. `Σ_{k≤N} 1/(k+1)⁸ → π⁸/9450`. -/
theorem zpart8_cv : Tendsto zpart8 atTop (𝓝 (Real.pi ^ 8 / 9450)) :=
  BaselTrig.Un_cv_squeeze lowb8 zpart8 upb8 _ lowb8_cv upb8_cv zpart8_bounds

/-- ORACLE: spectral-theory/BaselZeta8Value.v : Zpart8_eq. `Zpart 8 N = zpart8 N`. -/
theorem Zpart8_eq (N : ℕ) : Zpart 8 N = zpart8 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm8, show (-(8 : ℝ)) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta8Value.v : zeta_cont_8. `ζ(8) = π⁸/9450` for the
Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_8 (_Hs0 : (0 : ℝ) < 8) (_Hs1 : (8 : ℝ) ≠ 1) :
    zeta_cont 8 = Real.pi ^ 8 / 9450 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 8 (by norm_num) (by norm_num) (by norm_num))
    (zpart8_cv.congr fun N => (Zpart8_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)⁸ = π⁸/9450` as a mathlib `HasSum`. -/
theorem hasSum_zterm8 : HasSum zterm8 (Real.pi ^ 8 / 9450) := BaselZeta8.hasSum_zeta8

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `8`. -/
theorem zetaCont_eight :
    TDLean.Zeta.zetaCont (8 : ℂ) = ((Real.pi ^ 8 / 9450 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 8 (by norm_num)
  rw [zeta_cont_8 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta8Value
