/-
  TDLean.Spectral.CLLineTools

  ORACLE: spectral-theory/CLLineTools.v

  WHAT IS PROVED. All three Rocq results.
  * `dchar_index_mod`: the character index matters only mod `p − 1`:
    `dchar p g a = dchar p g (a mod (p − 1))` (for `p ≥ 2`).
  * `L_mod_le_zeta`: the pole bound `|L(s, χ_A)| ≤ zeta_cont (Re s)` on `Re s > 1`, for every
    index `A` (the triangle inequality against `|χ| ≤ 1` and the majorant `Σ n^{−Re s}`).
  * `tfo_contradiction`: the generic 3-4-1 bookkeeping. If on `(1, 1 + d) ∩ (1, 2]`
    `1 ≤ F³ G⁴ H`, `0 ≤ F ≤ 2/(σ−1)`, `0 ≤ G ≤ C(σ−1)`, `0 ≤ H ≤ M`, then `False`.

  TRANSCRIPTION. Rocq's `zeta_cont σ H0 H1` (with proof arguments) is `Ell2ZetaCont.zeta_cont σ`
  (a `tsum`, no proof arguments); `Cseries_cv` is `CSeries.Cseries_cv`; `Cmod` is `‖·‖`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `dcharMC_index_mod`: the same periodicity for the mathlib `DirichletCharacter ℂ p`
    `dcharMC … a` (it is `χ_g ^ a` with `χ_g` of order `p − 1`).
  * `norm_LC_le_zeta_cont`: `‖CLSeries.LC p g A s‖ ≤ zeta_cont (Re s)`, and
    `norm_LC_le_zetaSeries`: `≤ Re ζ(Re s)` with the repository's `TDLean.Zeta.zetaSeries`.

  FINDINGS. All true, none vacuous. `L_mod_le_zeta` uses none of `Hg`, `Hord`, `0 < Re s`,
  `Re s ≠ 1` (they are kept as arguments for fidelity; `‖χ(n)‖ ≤ 1` holds for every `p, g, A`,
  `CharModulus.Cmod_dchar_le`, and `1 < Re s` implies the other two). In `tfo_contradiction`
  the hypothesis `0 ≤ Cc` is not used at all (`Cc⁴ ≥ 0` regardless) and `0 ≤ Mm` follows
  from the bounds on `H`; both are harmless. The theorem is pure real bookkeeping; nothing in
  this file proves `L(1 + it, χ) ≠ 0`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLSeries
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.CTwistedSmooth
import TDLean.Spectral.CTwistPerPrime

namespace TDLean.Spectral.CLLineTools

open Filter Topology Finset
open TDLean.Spectral.CSeries (Cseries_cv Cseries_cv_iff)
open TDLean.Spectral.CLSeries (Lterm)
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_eq_dcharMC Cpow_w_mod)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## 1. the character index only matters mod `p − 1` -/

/-- ORACLE: spectral-theory/CLLineTools.v : dchar_index_mod. -/
theorem dchar_index_mod (p g a n : ℕ) (Hp1 : 0 < p - 1) :
    dchar p g a n = dchar p g (a % (p - 1)) n := by
  unfold dchar
  split_ifs with h
  · rfl
  · rw [Cpow_w_mod (p - 1) _ Hp1, Cpow_w_mod (p - 1) (a % (p - 1) * _) Hp1, Nat.mod_mul_mod]

/-- The mathlib Dirichlet character `dcharMC … a` depends only on `a mod (p − 1)`. -/
theorem dcharMC_index_mod (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (a : ℕ) :
    dcharMC p g hp hg hord a = dcharMC p g hp hg hord (a % (p - 1)) := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine MulChar.ext fun u => ?_
  rw [← ZMod.natCast_zmod_val (u : ZMod p), ← dchar_eq_dcharMC, ← dchar_eq_dcharMC,
    dchar_index_mod p g a _ hp1]

/-! ## 2. the pole bound: `|L(s, χ_A)| ≤ zeta_cont (Re s)` -/

theorem sum_range_succ_eq_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, f (i + 1) = ∑ n ∈ Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/CLLineTools.v : L_mod_le_zeta.
`|L| ≤ zeta_cont (Re s)` for any sum `L` of `Σ χ_A(n) n^{−s}`, `Re s > 1`, every index `A`. -/
theorem L_mod_le_zeta (p g A : ℕ) (s L : ℂ) (_Hg : 1 ≤ g ∧ g ≤ p - 1)
    (_Hord : ord p g = p - 1) (_H0 : 0 < s.re) (_H1 : s.re ≠ 1) (Hs : 1 < s.re)
    (HL : Cseries_cv (Lterm p g A s) L) : ‖L‖ ≤ zeta_cont s.re := by
  have hL := ((Cseries_cv_iff _ _).1 HL).norm
  have hz := Ell2ZetaCont.operator_zeta_eq_cont s.re Hs
  refine le_of_tendsto_of_tendsto' hL hz fun N => ?_
  rw [Ell2Zeta.diag_trace_eq, ← sum_range_succ_eq_Icc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact CTwistedCoeff.Gchi_mod_le A s (i + 1)

/-- `‖L(s, χ)‖ ≤ zeta_cont (Re s)` for the `tsum` `CLSeries.LC`, `Re s > 1`, no hypotheses. -/
theorem norm_LC_le_zeta_cont (p g A : ℕ) (s : ℂ) (Hs : 1 < s.re) :
    ‖CLSeries.LC p g A s‖ ≤ zeta_cont s.re := by
  have HL := CLSeries.L_is_series_coq p g A s Hs
  have hL := ((Cseries_cv_iff _ _).1 HL).norm
  have hz := Ell2ZetaCont.operator_zeta_eq_cont s.re Hs
  refine le_of_tendsto_of_tendsto' hL hz fun N => ?_
  rw [Ell2Zeta.diag_trace_eq, ← sum_range_succ_eq_Icc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact CTwistedCoeff.Gchi_mod_le A s (i + 1)

/-- `‖L(s, χ)‖ ≤ Re ζ(Re s)` (`TDLean.Zeta.zetaSeries`) for `Re s > 1`. -/
theorem norm_LC_le_zetaSeries (p g A : ℕ) (s : ℂ) (Hs : 1 < s.re) :
    ‖CLSeries.LC p g A s‖ ≤ (TDLean.Zeta.zetaSeries s.re).re :=
  (Ell2ZetaCont.zeta_cont_eq_zetaSeries Hs) ▸ norm_LC_le_zeta_cont p g A s Hs

/-! ## 3. the 3-4-1 contradiction, as a statement about real functions -/

/-- ORACLE: spectral-theory/CLLineTools.v : tfo_contradiction. -/
theorem tfo_contradiction (F G H : ℝ → ℝ) (Cc Mm d : ℝ) (Hd : 0 < d)
    (Htfo : ∀ sg, 1 < sg → sg ≤ 2 → sg - 1 < d → 1 ≤ F sg ^ 3 * G sg ^ 4 * H sg)
    (HF : ∀ sg, 1 < sg → sg ≤ 2 → sg - 1 < d → 0 ≤ F sg ∧ F sg ≤ 2 / (sg - 1))
    (HG : ∀ sg, 1 < sg → sg ≤ 2 → sg - 1 < d → 0 ≤ G sg ∧ G sg ≤ Cc * (sg - 1))
    (HH : ∀ sg, 1 < sg → sg ≤ 2 → sg - 1 < d → 0 ≤ H sg ∧ H sg ≤ Mm)
    (_HC0 : 0 ≤ Cc) (HM0 : 0 ≤ Mm) : False := by
  set K := 8 * Cc ^ 4 * Mm + 1 with hK
  have hK0 : 0 ≤ 8 * Cc ^ 4 * Mm := by positivity
  have hKpos : 0 < K := by linarith
  set e := min (min (d / 2) 1) (1 / (2 * K)) with he
  have he0 : 0 < e := lt_min (lt_min (by linarith) one_pos) (by positivity)
  have hed : e < d := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have he1 : e ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have heK : e ≤ 1 / (2 * K) := min_le_right _ _
  have hs1 : 1 < 1 + e := by linarith
  have hs2 : 1 + e ≤ 2 := by linarith
  have hsd : 1 + e - 1 < d := by linarith
  have Ht := Htfo _ hs1 hs2 hsd
  obtain ⟨HF0, HFb⟩ := HF _ hs1 hs2 hsd
  obtain ⟨HG0, HGb⟩ := HG _ hs1 hs2 hsd
  obtain ⟨HH0, HHb⟩ := HH _ hs1 hs2 hsd
  rw [add_sub_cancel_left] at HFb HGb
  have HF3 : F (1 + e) ^ 3 ≤ (2 / e) ^ 3 := pow_le_pow_left₀ HF0 HFb 3
  have HG4 : G (1 + e) ^ 4 ≤ (Cc * e) ^ 4 := pow_le_pow_left₀ HG0 HGb 4
  have Hchain : F (1 + e) ^ 3 * G (1 + e) ^ 4 * H (1 + e) ≤ (2 / e) ^ 3 * (Cc * e) ^ 4 * Mm :=
    mul_le_mul (mul_le_mul HF3 HG4 (by positivity) (by positivity)) HHb HH0 (by positivity)
  have Hval : (2 / e) ^ 3 * (Cc * e) ^ 4 * Mm = 8 * Cc ^ 4 * Mm * e := by
    field_simp; ring
  have hKe : K * e ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left heK hKpos.le
    rwa [show K * (1 / (2 * K)) = 1 / 2 by field_simp] at h
  have h8 : 8 * Cc ^ 4 * Mm * e ≤ K * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
  linarith

end TDLean.Spectral.CLLineTools
