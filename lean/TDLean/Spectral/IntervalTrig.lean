/-
  TDLean.Spectral.IntervalTrig

  ORACLE: spectral-theory/IntervalTrig.v

  WHAT IS PROVED. Rational interval enclosures of `cos` and `sin` at an argument known only
  to an interval `j = [lo, hi]`:
  * `cos_lip`: `|cos a − cos b| ≤ |a − b|`;
  * `Imid j = (lo + hi)/2`, `Irad j = (hi − lo)/2` with their real casts (`Q2R_Imid`,
    `Q2R_Irad`) and `mid_rad`: `x ∈ j ⇒ |x − mid| ≤ rad`;
  * `Icos_itv_sound`: `Icos_itv p m n j = Icos_pt p m n (mid) + [−rad, rad]` contains `cos x`
    for `x ∈ j` (Rocq: when `|mid / 2^m| ≤ π/2`);
  * `sin_as_cos`: `sin x = cos (x − π/2)`; `Isin_itv_sound`: `Isin_itv = Icos_itv (j − π/2)`
    contains `sin x` (with the certified enclosure `IntervalAtan.Ihalfpi` of `π/2`).
  All 7 results ported (and the 4 definitions).

  MATHLIB IDENTIFICATIONS. `cos_lip` is mathlib's `Real.abs_cos_sub_cos_le`; `sin_as_cos` is
  `Real.cos_sub_pi_div_two`. `Q2R` is the cast `ℚ → ℝ`; `Icontains` is membership in
  `Set.Icc` (`IntervalArith.Icontains_iff_mem_Icc`), so `mid_rad` reads
  `x ∈ Icc lo hi → x ∈ closedBall mid rad` (`mid_rad_closedBall`).

  FINDINGS. All true. The range hypotheses of `Icos_itv_sound` and `Isin_itv_sound`
  (`|mid / 2^m| ≤ π/2`) are unnecessary — they come from `IntervalCos.Icos_pt_sound`, whose
  enclosure holds at every rational point (`Icos_pt_sound'`); the hypothesis-free versions
  are `Icos_itv_sound'`, `Isin_itv_sound'`. Axioms: L1.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalCos
import TDLean.Spectral.IntervalAtan
import TDLean.Spectral.CertifiedPi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace TDLean.Spectral.IntervalTrig

open Real TDLean.Spectral.IntervalArith TDLean.Spectral.IntervalCos
  TDLean.Spectral.IntervalAtan

/-- ORACLE: spectral-theory/IntervalTrig.v : cos_lip. -/
theorem cos_lip (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := Real.abs_cos_sub_cos_le a b

/-- ORACLE (definition): spectral-theory/IntervalTrig.v : Imid. -/
def Imid (j : Itv) : ℚ := (j.ilo + j.ihi) / 2

/-- ORACLE (definition): spectral-theory/IntervalTrig.v : Irad. -/
def Irad (j : Itv) : ℚ := (j.ihi - j.ilo) / 2

/-- ORACLE: spectral-theory/IntervalTrig.v : Q2R_Imid. -/
theorem Q2R_Imid (j : Itv) : ((Imid j : ℚ) : ℝ) = ((j.ilo : ℝ) + (j.ihi : ℝ)) / 2 := by
  simp [Imid]

/-- ORACLE: spectral-theory/IntervalTrig.v : Q2R_Irad. -/
theorem Q2R_Irad (j : Itv) : ((Irad j : ℚ) : ℝ) = ((j.ihi : ℝ) - (j.ilo : ℝ)) / 2 := by
  simp [Irad]

/-- ORACLE: spectral-theory/IntervalTrig.v : mid_rad. -/
theorem mid_rad (j : Itv) (x : ℝ) (hx : Icontains j x) :
    |x - (Imid j : ℝ)| ≤ (Irad j : ℝ) := by
  rw [Q2R_Imid, Q2R_Irad, abs_le]
  obtain ⟨h1, h2⟩ := hx
  constructor <;> linarith

/-- `mid_rad` as `Icc ⊆ closedBall`. -/
theorem mid_rad_closedBall (j : Itv) :
    Set.Icc (j.ilo : ℝ) (j.ihi : ℝ) ⊆ Metric.closedBall ((Imid j : ℚ) : ℝ) (Irad j : ℝ) :=
  fun x hx => by rw [Metric.mem_closedBall, Real.dist_eq]; exact mid_rad j x hx

/-- ORACLE (definition): spectral-theory/IntervalTrig.v : Icos_itv. -/
def Icos_itv (p m n : ℕ) (j : Itv) : Itv :=
  Iadd (Icos_pt p m n (Imid j)) ⟨-Irad j, Irad j⟩

/-- `Icos_itv_sound` with no range hypothesis. -/
theorem Icos_itv_sound' (p m n : ℕ) (j : Itv) (x : ℝ) (hx : Icontains j x) :
    Icontains (Icos_itv p m n j) (Real.cos x) := by
  have h := (cos_lip x (Imid j : ℝ)).trans (mid_rad j x hx)
  rw [abs_le] at h
  have e : Real.cos x = Real.cos (Imid j : ℝ) + (Real.cos x - Real.cos (Imid j : ℝ)) := by ring
  rw [e]
  refine Iadd_sound _ _ _ _ (Icos_pt_sound' p m n _) ⟨?_, ?_⟩
  · push_cast; linarith [h.1]
  · exact h.2

/-- ORACLE: spectral-theory/IntervalTrig.v : Icos_itv_sound. -/
theorem Icos_itv_sound (p m n : ℕ) (j : Itv) (x : ℝ) (hx : Icontains j x)
    (_hlo : -π / 2 ≤ (Imid j : ℝ) / ((2 ^ m : ℕ) : ℝ))
    (_hhi : (Imid j : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ π / 2) :
    Icontains (Icos_itv p m n j) (Real.cos x) :=
  Icos_itv_sound' p m n j x hx

/-- ORACLE: spectral-theory/IntervalTrig.v : sin_as_cos. -/
theorem sin_as_cos (x : ℝ) : Real.sin x = Real.cos (x - π / 2) :=
  (Real.cos_sub_pi_div_two x).symm

/-- ORACLE (definition): spectral-theory/IntervalTrig.v : Isin_itv. -/
def Isin_itv (p m n : ℕ) (j : Itv) : Itv := Icos_itv p m n (Isub j Ihalfpi)

/-- `Isin_itv_sound` with no range hypothesis. -/
theorem Isin_itv_sound' (p m n : ℕ) (j : Itv) (x : ℝ) (hx : Icontains j x) :
    Icontains (Isin_itv p m n j) (Real.sin x) := by
  rw [sin_as_cos]
  exact Icos_itv_sound' p m n _ _ (Isub_sound _ _ _ _ hx Ihalfpi_sound)

/-- ORACLE: spectral-theory/IntervalTrig.v : Isin_itv_sound. -/
theorem Isin_itv_sound (p m n : ℕ) (j : Itv) (x : ℝ) (hx : Icontains j x)
    (_hlo : -π / 2 ≤ (Imid (Isub j Ihalfpi) : ℝ) / ((2 ^ m : ℕ) : ℝ))
    (_hhi : (Imid (Isub j Ihalfpi) : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ π / 2) :
    Icontains (Isin_itv p m n j) (Real.sin x) :=
  Isin_itv_sound' p m n j x hx

end TDLean.Spectral.IntervalTrig
