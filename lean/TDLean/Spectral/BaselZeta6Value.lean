/-
  TDLean.Spectral.BaselZeta6Value

  ORACLE: spectral-theory/BaselZeta6Value.v

  What the Rocq file proves. `ζ(6) = π⁶/945` for the Euler–Maclaurin continuation
  `zeta_cont` (`zeta_cont_6`), by Cauchy's squeeze at the sixth power:
  `cot⁶x ≤ 1/x⁶ ≤ (1 + cot²x)³` on `(0, π/2)` (`cot6_lo`, `cot6_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot²`, `Σcot⁴` and `Σcot⁶` (`cot6_sum_ge1`, extending `cot6_sum` to
  `m = 1, 2` with `e2_short`, `e3_short`), sandwiches `zpart6 N = Σ_{k≤N} 1/(k+1)⁶`
  (`zpart6_bounds`) between two explicit sequences tending to `π⁶/945` (`lowb6_cv`, `upb6_cv`,
  `zpart6_cv`); `Zpart 6 = zpart6` (`Zpart6_eq`) and `zeta_hookup` give `zeta_cont 6 = π⁶/945`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`, `Un_cv` is `Tendsto … atTop`,
  `e2`/`e3` are `Multiset.esymm _ 2`/`_ 3` (`BaselZeta4.e2_eq_esymm`, `BaselZeta6.e3_eq_esymm`).
  `zpart6 N = BaselZeta6.zpart6 (N+1)` (`zpart6_eq_BaselZeta6`); `c6`, `c4`, `c2` at `m` are
  `BaselZeta6.s6 m`, `s4 m`, `s2 m`. Beyond the Rocq file: `HasSum zterm6 (π⁶/945)`
  (`hasSum_zterm6`) and, for the repository's holomorphic continuation,
  `TDLean.Zeta.zetaCont 6 = π⁶/945` (`zetaCont_six`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 6 Hs0 Hs1` carries proof arguments; `Ell2ZetaCont.zeta_cont`
  is the hypothesis-free `tsum` form, so the proof arguments are kept as unused hypotheses.
  The convergence proofs go through `BaselZeta6`'s continuous polynomials in `t = 1/(2m+1)`
  rather than Rocq's explicit `π⁶/M` error bound.

  Findings. All statements are true as stated. `cot6_sum_ge1`'s hypothesis `1 ≤ m` is not
  needed (`BaselZeta6.cot6_sum_all`); `e2_short`, `e3_short` are the `length < 2`, `< 3`
  vanishing of `esymm`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta6
import TDLean.Spectral.ZetaCompleted

namespace TDLean.Spectral.BaselZeta6Value

open Finset Filter Topology
open TDLean.Spectral.BaselVieta (theta theta_pos theta_lt)
open TDLean.Spectral.BaselZeta4 (e2)
open TDLean.Spectral.BaselZeta6 (e3 s6 s4 s2 G6 H6 G6_cont H6_cont tendsto_t)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta6Value.v : zterm6. `1/(k+1)⁶`. -/
noncomputable def zterm6 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 6)⁻¹

/-- ORACLE: spectral-theory/BaselZeta6Value.v : zpart6. `Σ_{k ≤ N} 1/(k+1)⁶`. -/
noncomputable def zpart6 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm6 k

theorem zpart6_eq_BaselZeta6 (N : ℕ) : zpart6 N = BaselZeta6.zpart6 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta6Value.v : e2_short. `e₂` vanishes on lists of length
`≤ 1`. -/
theorem e2_short (rs : List ℝ) (hl : rs.length ≤ 1) : e2 rs = 0 := by
  match rs, hl with
  | [], _ => rfl
  | [r], _ => simp [e2]

/-- ORACLE: spectral-theory/BaselZeta6Value.v : e3_short. `e₃` vanishes on lists of length
`≤ 2`. -/
theorem e3_short (rs : List ℝ) (hl : rs.length ≤ 2) : e3 rs = 0 :=
  BaselZeta6.e3_of_length_lt rs (by omega)

/-- ORACLE: spectral-theory/BaselZeta6Value.v : cot6_sum_ge1.
`Σ_{k=1}^m cot⁶(kπ/(2m+1)) = (64m⁶+192m⁵−96m⁴−512m³+522m²−135m)/945` for `m ≥ 1`
(the hypothesis is unnecessary: `BaselZeta6.cot6_sum_all`). -/
theorem cot6_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 6 =
      (64 * (m : ℝ) ^ 6 + 192 * m ^ 5 - 96 * m ^ 4 - 512 * m ^ 3 + 522 * m ^ 2 - 135 * m) /
        945 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta6.cot6_sum_all m

/-- ORACLE: spectral-theory/BaselZeta6Value.v : cot6_lo. `cot⁶x ≤ 1/x⁶` on `(0, π/2)`. -/
theorem cot6_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 6 ≤ (x ^ 6)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 6 = (Real.cot x ^ 2) ^ 3 := by ring
  have e2 : (x ^ 6)⁻¹ = (1 / x ^ 2) ^ 3 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 3

/-- ORACLE: spectral-theory/BaselZeta6Value.v : cot6_hi.
`1/x⁶ ≤ 1 + 3cot²x + 3cot⁴x + cot⁶x` on `(0, π/2)`. -/
theorem cot6_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 6)⁻¹ ≤ 1 + 3 * Real.cot x ^ 2 + 3 * Real.cot x ^ 4 + Real.cot x ^ 6 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 3 * Real.cot x ^ 2 + 3 * Real.cot x ^ 4 + Real.cot x ^ 6 =
      (1 + Real.cot x ^ 2) ^ 3 := by ring
  have e2 : (x ^ 6)⁻¹ = (1 / x ^ 2) ^ 3 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 3

/-- ORACLE: spectral-theory/BaselZeta6Value.v : c6. -/
noncomputable def c6 (M : ℝ) : ℝ :=
  (64 * M ^ 6 + 192 * M ^ 5 - 96 * M ^ 4 - 512 * M ^ 3 + 522 * M ^ 2 - 135 * M) / 945

/-- ORACLE: spectral-theory/BaselZeta6Value.v : c4. -/
noncomputable def c4 (M : ℝ) : ℝ := M * (2 * M - 1) * (4 * M ^ 2 + 10 * M - 9) / 45

/-- ORACLE: spectral-theory/BaselZeta6Value.v : c2. -/
noncomputable def c2 (M : ℝ) : ℝ := M * (2 * M - 1) / 3

theorem c6_eq_s6 (m : ℕ) : c6 m = s6 m := rfl
theorem c4_eq_s4 (m : ℕ) : c4 m = s4 m := rfl
theorem c2_eq_s2 (m : ℕ) : c2 m = s2 m := rfl

/-- ORACLE: spectral-theory/BaselZeta6Value.v : lowb6. -/
noncomputable def lowb6 (n : ℕ) : ℝ :=
  c6 ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 6 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 6)

/-- ORACLE: spectral-theory/BaselZeta6Value.v : upb6. -/
noncomputable def upb6 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 3 * c2 ((n + 1 : ℕ) : ℝ) + 3 * c4 ((n + 1 : ℕ) : ℝ) +
      c6 ((n + 1 : ℕ) : ℝ)) * (Real.pi ^ 6 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 6)

private theorem den_cast (n : ℕ) :
    ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/BaselZeta6Value.v : zpart6_bounds. -/
theorem zpart6_bounds (n : ℕ) : lowb6 n ≤ zpart6 n ∧ zpart6 n ≤ upb6 n := by
  obtain ⟨lo, hi⟩ := BaselZeta6.zpart6_bounds (n + 1)
  rw [← zpart6_eq_BaselZeta6, den_cast] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 6 := by positivity
  have hp6 : 0 < Real.pi ^ 6 := by positivity
  have e : zpart6 n =
      Real.pi ^ 6 / (2 * M + 1) ^ 6 * ((2 * M + 1) ^ 6 / Real.pi ^ 6 * zpart6 n) := by
    field_simp
  constructor
  · rw [e, lowb6, ← hM, mul_comm _ (Real.pi ^ 6 / _), hM, c6_eq_s6]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb6, ← hM, mul_comm _ (Real.pi ^ 6 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    rw [hM, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem lowb6_eq (n : ℕ) :
    lowb6 n = Real.pi ^ 6 * G6 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  rw [← BaselZeta6.lower6_eq, lowb6, den_cast, c6_eq_s6]; ring

private theorem upb6_eq (n : ℕ) :
    upb6 n = Real.pi ^ 6 * (G6 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹ +
      H6 (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) := by
  rw [← BaselZeta6.upper6_eq, upb6, den_cast, c6_eq_s6, c4_eq_s4, c2_eq_s2]; ring

private theorem tendsto_t' :
    Tendsto (fun n : ℕ => (((2 * (n + 1) + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_t.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/BaselZeta6Value.v : lowb6_cv. `lowb6 → π⁶/945`. -/
theorem lowb6_cv : Tendsto lowb6 atTop (𝓝 (Real.pi ^ 6 / 945)) := by
  have := ((G6_cont.tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 6)
  convert this using 2
  · exact lowb6_eq _
  · simp [G6]; ring

/-- ORACLE: spectral-theory/BaselZeta6Value.v : upb6_cv. `upb6 → π⁶/945`. -/
theorem upb6_cv : Tendsto upb6 atTop (𝓝 (Real.pi ^ 6 / 945)) := by
  have := (((G6_cont.add H6_cont).tendsto 0).comp tendsto_t').const_mul (Real.pi ^ 6)
  convert this using 2
  · exact upb6_eq _
  · simp [G6, H6]; ring

/-- ORACLE: spectral-theory/BaselZeta6Value.v : zpart6_cv. `Σ_{k≤N} 1/(k+1)⁶ → π⁶/945`. -/
theorem zpart6_cv : Tendsto zpart6 atTop (𝓝 (Real.pi ^ 6 / 945)) :=
  BaselTrig.Un_cv_squeeze lowb6 zpart6 upb6 _ lowb6_cv upb6_cv zpart6_bounds

/-- ORACLE: spectral-theory/BaselZeta6Value.v : Zpart6_eq. `Zpart 6 N = zpart6 N`. -/
theorem Zpart6_eq (N : ℕ) : Zpart 6 N = zpart6 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm6, show (-(6 : ℝ)) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta6Value.v : zeta_cont_6. `ζ(6) = π⁶/945` for the
Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_6 (_Hs0 : (0 : ℝ) < 6) (_Hs1 : (6 : ℝ) ≠ 1) :
    zeta_cont 6 = Real.pi ^ 6 / 945 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 6 (by norm_num) (by norm_num) (by norm_num))
    (zpart6_cv.congr fun N => (Zpart6_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)⁶ = π⁶/945` as a mathlib `HasSum`. -/
theorem hasSum_zterm6 : HasSum zterm6 (Real.pi ^ 6 / 945) := BaselZeta6.hasSum_zeta6

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `6`. -/
theorem zetaCont_six : TDLean.Zeta.zetaCont (6 : ℂ) = ((Real.pi ^ 6 / 945 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 6 (by norm_num)
  rw [zeta_cont_6 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta6Value
