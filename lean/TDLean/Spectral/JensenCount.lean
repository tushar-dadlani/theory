/-
  TDLean.Spectral.JensenCount

  ORACLE: spectral-theory/JensenCount.v

  WHAT THE ROCQ FILE PROVES. Jensen's counting inequality for a finite zero list. For
  `F(z) = (∏_{ρ ∈ l} (z − ρ)) · G(z)` with `G` entire and zero-free, all `0 < |ρ| < R`:
    `#{ρ ∈ l : |ρ| ≤ R/2} · ln 2 ≤ (1/2π) ∫₀^{2π} ln |F(R e^{it})| dt − ln |F(0)|`
  (`jensen_count`), from `JensenMultiZero.jensen_multi_zero` and the per-zero bound
  `count_bound` (`#{|ρ| ≤ R/2} ln 2 ≤ #l ln R − ln |∏(−ρ)|`). Helpers `ln_le_loc`
  (monotonicity of `ln`), `prodfac_C0_ne0`, and the counting function `count_le`. All 4 Rocq
  results and the definition `count_le` are ported.

  TRANSCRIPTION. As in `JensenMultiZero`: `Cmod` is `‖·‖`, `In` is `∈`, `INR` is the cast,
  `RiemannInt pr` is the interval integral (`RiemannInt.RiemannInt_eq`, every witness); Rocq's
  `ln` is `Real.log` (all arguments are positive). `count_le r l` is `l.countP (‖·‖ ≤ r)`
  (`count_le_eq_countP`).

  MATHLIB IDENTIFICATIONS / HONEST FORMS (beyond Rocq).
  * `count_bound_gen`: for every radius `r > 0`, `#{|ρ| ≤ r} · log (R/r) ≤ #l log R −
    log |∏(−ρ)|` (Rocq's is `r = R/2`).
  * `jensen_count_circleAverage`: the inequality with mathlib's
    `Real.circleAverage (log ‖F‖) 0 R` and only `Differentiable ℂ G`, `G ≠ 0`, every `r > 0`:
    `#{|ρ| ≤ r} · log (R/r) ≤ circleAverage (log ‖F‖) 0 R − log ‖F 0‖`.

  FINDINGS. True as stated, not vacuous. The hypotheses on `Gp` (holomorphy of `Gp`,
  `CcontC (Gp/G)`) are redundant. Despite the header, nothing about `ξ` or `n(r) = O(r)` is
  proved: the theorem concerns an abstract zero-free entire `G` and a finite list of zeros;
  no zero of `ζ` or `ξ` appears. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenMultiZero

namespace TDLean.Spectral.JensenCount

open Complex Real TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.RiemannInt TDLean.Spectral.JensenMultiZero

/-- ORACLE: spectral-theory/JensenCount.v : ln_le_loc. -/
theorem ln_le_loc (x y : ℝ) (Hx : 0 < x) (Hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log Hx Hxy

/-- ORACLE (definition): spectral-theory/JensenCount.v : count_le.
The number of `ρ ∈ l` (with multiplicity) with `‖ρ‖ ≤ r`. -/
noncomputable def count_le (r : ℝ) : List ℂ → ℕ
  | [] => 0
  | rho :: l => (if ‖rho‖ ≤ r then 1 else 0) + count_le r l

/-- `count_le r l` is `List.countP (‖·‖ ≤ r) l`. -/
theorem count_le_eq_countP (r : ℝ) (l : List ℂ) :
    count_le r l = l.countP fun ρ => decide (‖ρ‖ ≤ r) := by
  induction l with
  | nil => rfl
  | cons ρ l ih =>
    rw [count_le, ih, List.countP_cons]
    by_cases h : ‖ρ‖ ≤ r <;> simp [h, add_comm]

/-- ORACLE: spectral-theory/JensenCount.v : prodfac_C0_ne0.
`∏ (0 − ρ) ≠ 0` when every `‖ρ‖ > 0`. -/
theorem prodfac_C0_ne0 (l : List ℂ) (Hin : ∀ rho ∈ l, 0 < ‖rho‖) : prodfac l 0 ≠ 0 :=
  prodfac_zero_ne l fun r hr => norm_pos_iff.1 (Hin r hr)

/-- The counting bound at any radius `r > 0`. -/
theorem count_bound_gen (Rr r : ℝ) (l : List ℂ) (hr : 0 < r)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr) :
    (count_le r l : ℝ) * Real.log (Rr / r)
      ≤ (l.length : ℝ) * Real.log Rr - Real.log ‖prodfac l 0‖ := by
  induction l with
  | nil => simp [count_le, prodfac]
  | cons ρ l ih =>
    have hρ := Hin ρ (by simp)
    have ih := ih fun x hx => Hin x (by simp [hx])
    have hne : prodfac l 0 ≠ 0 :=
      prodfac_C0_ne0 l fun x hx => (Hin x (by simp [hx])).1
    have hR : 0 < Rr := hρ.1.trans hρ.2
    simp only [count_le, prodfac, List.length_cons]
    rw [norm_mul, zero_sub, norm_neg, Real.log_mul hρ.1.ne' (norm_ne_zero_iff.2 hne)]
    push_cast
    rw [add_mul]
    have hterm : (if ‖ρ‖ ≤ r then (1 : ℝ) else 0) * Real.log (Rr / r)
        ≤ Real.log Rr - Real.log ‖ρ‖ := by
      split_ifs with h
      · rw [one_mul, Real.log_div hR.ne' hr.ne']
        have := Real.log_le_log hρ.1 h; linarith
      · rw [zero_mul]
        have := Real.log_le_log hρ.1 hρ.2.le; linarith
    linarith

/-- ORACLE: spectral-theory/JensenCount.v : count_bound.
`#{ρ ∈ l : |ρ| ≤ R/2} · ln 2 ≤ #l · ln R − ln |∏ (−ρ)|` for `0 < |ρ| < R`. -/
theorem count_bound (Rr : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr) :
    (count_le (Rr / 2) l : ℝ) * Real.log 2
      ≤ (l.length : ℝ) * Real.log Rr - Real.log ‖prodfac l 0‖ := by
  have h := count_bound_gen Rr (Rr / 2) l (by positivity) Hin
  rwa [show Rr / (Rr / 2) = 2 by field_simp] at h

/-- ORACLE: spectral-theory/JensenCount.v : jensen_count.
**Jensen's counting inequality**: for `F = (∏_{ρ ∈ l} (z − ρ)) · G`, `G` entire zero-free,
`0 < |ρ| < R`: `#{|ρ| ≤ R/2} · ln 2 ≤ (1/2π) ∫₀^{2π} ln |F(R e^{it})| dt − ln |F(0)|`. -/
theorem jensen_count (G Gp : ℂ → ℂ) (Rr : ℝ) (l : List ℂ)
    (HGhol : ∀ z, HasDerivAt G (Gp z) z) (HGphol : ∀ z, ∃ d, HasDerivAt Gp d z)
    (HGne0 : ∀ z, G z ≠ 0) (HcontG : CcontC fun w => Gp w * (G w)⁻¹) (HR : 0 < Rr)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr)
    (pr : Riemann_integrable
      (fun t => Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖) 0 (2 * π)) :
    (count_le (Rr / 2) l : ℝ) * Real.log 2
      ≤ RiemannInt pr / (2 * π) - Real.log ‖prodfac l 0 * G 0‖ := by
  rw [jensen_multi_zero G Gp Rr HGhol HGphol HGne0 HcontG HR l (fun r hr => (Hin r hr).2) pr]
  have hne := prodfac_C0_ne0 l fun r hr => (Hin r hr).1
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hne) (norm_ne_zero_iff.2 (HGne0 0))]
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hpi]
  have := count_bound Rr l HR Hin
  linarith

/-- **Jensen's counting inequality, mathlib form**: `G` entire zero-free, `0 < |ρ| < R`, any
`r > 0`: `#{|ρ| ≤ r} · log (R/r) ≤ circleAverage (log ‖F‖) 0 R − log ‖F 0‖`. -/
theorem jensen_count_circleAverage {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hne : ∀ z, G z ≠ 0) {Rr r : ℝ} (HR : 0 < Rr) (hr : 0 < r) (l : List ℂ)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr) :
    (count_le r l : ℝ) * Real.log (Rr / r)
      ≤ Real.circleAverage (fun z => Real.log ‖prodfac l z * G z‖) 0 Rr
        - Real.log ‖prodfac l 0 * G 0‖ := by
  rw [circleAverage_log_norm_multi_zero hG hne HR l fun r hr => (Hin r hr).2]
  have hp := prodfac_C0_ne0 l fun r hr => (Hin r hr).1
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 (hne 0))]
  have := count_bound_gen Rr r l hr Hin
  linarith

end TDLean.Spectral.JensenCount
