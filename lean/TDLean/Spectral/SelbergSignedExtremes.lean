/-
  TDLean.Spectral.SelbergSignedExtremes

  ORACLE: spectral-theory/SelbergSignedExtremes.v

  WHAT IS PROVED. All 9 Rocq results. With `Vsig n = (ψ(n) − n)/n`
  (`SelbergAverageSigned.Vsig`) and `Vrem n = |Vsig n|` (`SelbergAverage.Vrem`):
  `inv_INR_nonneg`; `is_limsup_mono` (limsup is monotone in the sequence); the sandwich
  `Vsig_le_Vrem`, `negVrem_le_Vsig`, `Vrem_eq_absVsig`; and, for `V = limsup Vsig`,
  `v = liminf Vsig`, `α = limsup Vrem` (relational, `LimSup.is_limsup`/`LimInf.is_liminf`),
  `V_le_alpha`, `negalpha_le_v`, `alpha_le_max` and **`alpha_eq_max`**: `α = max V (−v)`.
  The Rocq `Section Extremes` hypotheses become explicit arguments (only those used).

  BEYOND ROCQ.
  * `alpha_eq_max_general`: `limsup |u| = max (limsup u) (−liminf u)` for every real
    sequence `u` (the Rocq proof uses nothing about `Vsig`).
  * `alpha_eq_max_filter`: the same over mathlib's `Filter.limsup`/`Filter.liminf`.
  * `Vsig_is_limsup_zero`, `Vsig_is_liminf_zero`, `Vrem_is_limsup_zero`, and
    `extremes_eq_zero`: `V = v = α = 0`, from the repository's prime number theorem
    (`SelbergAverage.Vrem_tendsto_zero`, Newman's route).

  FINDINGS. All true; none vacuous. `alpha_eq_max` is a fact about any real sequence and its
  absolute value, not about Selberg. The header's "deeper fact V = −v = α" (the next rung)
  holds, with common value `0`, by the PNT (`extremes_eq_zero`); the file does not prove it.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.LimInf

namespace TDLean.Spectral.SelbergSignedExtremes

open Filter Topology
open TDLean.Spectral.LimSup (is_limsup is_limsup_limsup)
open TDLean.Spectral.LimInf (is_liminf is_liminf_liminf)
open TDLean.Spectral.SelbergEndgame (Rem)
open TDLean.Spectral.SelbergAverageSigned (Vsig)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_eq_abs_Vsig Vrem_tendsto_zero)

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : inv_INR_nonneg. -/
theorem inv_INR_nonneg (n : ℕ) : 0 ≤ ((n : ℝ))⁻¹ := inv_nonneg.2 n.cast_nonneg

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : is_limsup_mono. -/
theorem is_limsup_mono (u w : ℕ → ℝ) (Lu Lw : ℝ) (hu : is_limsup u Lu) (hw : is_limsup w Lw)
    (Hle : ∀ n, u n ≤ w n) : Lu ≤ Lw := by
  by_contra h
  push_neg at h
  obtain ⟨N0, hN0⟩ := hw.1 ((Lu - Lw) / 2) (by linarith)
  obtain ⟨k, hk, hgt⟩ := hu.2 ((Lu - Lw) / 2) (by linarith) N0
  linarith [hN0 k hk, Hle k]

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : Vrem_eq_absVsig. -/
theorem Vrem_eq_absVsig (n : ℕ) : Vrem n = |Vsig n| := Vrem_eq_abs_Vsig n

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : Vsig_le_Vrem. -/
theorem Vsig_le_Vrem (n : ℕ) : Vsig n ≤ Vrem n := by
  rw [Vrem_eq_absVsig]; exact le_abs_self _

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : negVrem_le_Vsig. -/
theorem negVrem_le_Vsig (n : ℕ) : -Vrem n ≤ Vsig n := by
  rw [Vrem_eq_absVsig]; exact neg_abs_le _

/-! ## The extremes of an arbitrary sequence (beyond Rocq: the proofs only use `|·|`) -/

theorem V_le_alpha_general (u : ℕ → ℝ) (V α : ℝ) (HV : is_limsup u V)
    (Hα : is_limsup (fun n => |u n|) α) : V ≤ α :=
  is_limsup_mono _ _ _ _ HV Hα fun _ => le_abs_self _

theorem negalpha_le_v_general (u : ℕ → ℝ) (v α : ℝ) (Hv : is_liminf u v)
    (Hα : is_limsup (fun n => |u n|) α) : -α ≤ v := by
  by_contra hc
  push_neg at hc
  obtain ⟨N0, hN0⟩ := Hα.1 ((-α - v) / 2) (by linarith)
  obtain ⟨k, hk, hlt⟩ := Hv.2 ((-α - v) / 2) (by linarith) N0
  linarith [hN0 k hk, neg_abs_le (u k)]

theorem alpha_le_max_general (u : ℕ → ℝ) (V v α : ℝ) (HV : is_limsup u V)
    (Hv : is_liminf u v) (Hα : is_limsup (fun n => |u n|) α) : α ≤ max V (-v) := by
  by_contra h
  push_neg at h
  set ε := (α - max V (-v)) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨N1, hN1⟩ := HV.1 ε hε
  obtain ⟨N2, hN2⟩ := Hv.1 ε hε
  obtain ⟨k, hk, hgt⟩ := Hα.2 ε hε (max N1 N2)
  have h1 := hN1 k (le_of_max_le_left hk)
  have h2 := hN2 k (le_of_max_le_right hk)
  have hb : |u k| < max V (-v) + ε :=
    abs_lt.2 ⟨by linarith [le_max_right V (-v)], by linarith [le_max_left V (-v)]⟩
  simp only [ε] at hgt hb; linarith

/-- `limsup |u| = max (limsup u) (−liminf u)` for every real sequence (relational form). -/
theorem alpha_eq_max_general (u : ℕ → ℝ) (V v α : ℝ) (HV : is_limsup u V)
    (Hv : is_liminf u v) (Hα : is_limsup (fun n => |u n|) α) : α = max V (-v) :=
  le_antisymm (alpha_le_max_general u V v α HV Hv Hα)
    (max_le (V_le_alpha_general u V α HV Hα) (by linarith [negalpha_le_v_general u v α Hv Hα]))

/-- The same over mathlib's `Filter.limsup` / `Filter.liminf`. -/
theorem alpha_eq_max_filter (u : ℕ → ℝ) (V v α : ℝ) (HV : is_limsup u V)
    (Hv : is_liminf u v) (Hα : is_limsup (fun n => |u n|) α) :
    Filter.limsup (fun n => |u n|) atTop
      = max (Filter.limsup u atTop) (-Filter.liminf u atTop) := by
  rw [is_limsup_limsup _ _ HV, is_liminf_liminf _ _ Hv, is_limsup_limsup _ _ Hα]
  exact alpha_eq_max_general u V v α HV Hv Hα

/-! ## The Rocq section `Extremes` -/

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : V_le_alpha. -/
theorem V_le_alpha (V alpha : ℝ) (HV : is_limsup Vsig V) (Halpha : is_limsup Vrem alpha) :
    V ≤ alpha :=
  is_limsup_mono Vsig Vrem V alpha HV Halpha Vsig_le_Vrem

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : negalpha_le_v. -/
theorem negalpha_le_v (v alpha : ℝ) (Hv : is_liminf Vsig v) (Halpha : is_limsup Vrem alpha) :
    -alpha ≤ v := by
  refine negalpha_le_v_general Vsig v alpha Hv ?_
  simpa only [← Vrem_eq_absVsig] using Halpha

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : alpha_le_max. -/
theorem alpha_le_max (V v alpha : ℝ) (HV : is_limsup Vsig V) (Hv : is_liminf Vsig v)
    (Halpha : is_limsup Vrem alpha) : alpha ≤ max V (-v) := by
  refine alpha_le_max_general Vsig V v alpha HV Hv ?_
  simpa only [← Vrem_eq_absVsig] using Halpha

/-- ORACLE: spectral-theory/SelbergSignedExtremes.v : alpha_eq_max.
    `limsup Vrem = max (limsup Vsig) (−liminf Vsig)`. -/
theorem alpha_eq_max (V v alpha : ℝ) (HV : is_limsup Vsig V) (Hv : is_liminf Vsig v)
    (Halpha : is_limsup Vrem alpha) : alpha = max V (-v) := by
  refine alpha_eq_max_general Vsig V v alpha HV Hv ?_
  simpa only [← Vrem_eq_absVsig] using Halpha

/-! ## Beyond Rocq: by the PNT all three extremes are `0` -/

theorem Vsig_tendsto_zero : Tendsto Vsig atTop (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (Vrem_tendsto_zero.congr fun n => ?_)
  exact Vrem_eq_abs_Vsig n

theorem is_limsup_of_tendsto (u : ℕ → ℝ) (L : ℝ) (h : Tendsto u atTop (𝓝 L)) :
    is_limsup u L := by
  refine ⟨fun ε hε => ?_, fun ε hε N => ?_⟩
  · obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (lt_add_of_pos_right L hε)))
    exact ⟨N0, hN0⟩
  · obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (sub_lt_self L hε)))
    exact ⟨max N N0, le_max_left _ _, hN0 _ (le_max_right _ _)⟩

theorem is_liminf_of_tendsto (u : ℕ → ℝ) (L : ℝ) (h : Tendsto u atTop (𝓝 L)) :
    is_liminf u L := by
  refine ⟨fun ε hε => ?_, fun ε hε N => ?_⟩
  · obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (sub_lt_self L hε)))
    exact ⟨N0, hN0⟩
  · obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (lt_add_of_pos_right L hε)))
    exact ⟨max N N0, le_max_left _ _, hN0 _ (le_max_right _ _)⟩

/-- `limsup Vsig = 0` (PNT). -/
theorem Vsig_is_limsup_zero : is_limsup Vsig 0 := is_limsup_of_tendsto _ _ Vsig_tendsto_zero

/-- `liminf Vsig = 0` (PNT). -/
theorem Vsig_is_liminf_zero : is_liminf Vsig 0 := is_liminf_of_tendsto _ _ Vsig_tendsto_zero

/-- `limsup Vrem = 0` (PNT). -/
theorem Vrem_is_limsup_zero : is_limsup Vrem 0 := is_limsup_of_tendsto _ _ Vrem_tendsto_zero

/-- The header's "next rung" `V = −v = α`, with common value `0` (PNT, Newman's route): any
    `V, v, α` as in `alpha_eq_max` are all `0`. -/
theorem extremes_eq_zero (V v alpha : ℝ) (HV : is_limsup Vsig V) (Hv : is_liminf Vsig v)
    (Halpha : is_limsup Vrem alpha) : V = 0 ∧ v = 0 ∧ alpha = 0 :=
  ⟨LimSup.is_limsup_unique _ _ _ HV Vsig_is_limsup_zero,
    LimInf.is_liminf_unique _ _ _ Hv Vsig_is_liminf_zero,
    LimSup.is_limsup_unique _ _ _ Halpha Vrem_is_limsup_zero⟩

end TDLean.Spectral.SelbergSignedExtremes
