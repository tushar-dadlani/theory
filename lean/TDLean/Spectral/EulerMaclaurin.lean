/-
  TDLean.Spectral.EulerMaclaurin

  ORACLE: spectral-theory/EulerMaclaurin.v

  WHAT IS PROVED. All three Rocq results. With `Q(t) = ln² t - 2 ln t`,
  `h(t) = (2 ln t - 2)/t` and `h_p(t) = (4 - 2 ln t)/t²`: `Q' = h` (`dQ`) and `h' = h_p` (`dh`)
  on `t > 0`; and the per-step Euler–Maclaurin defect `b(m) = h(m) - (Q(m) - Q(m-1))` obeys
  `|b(m)| ≤ 16 (ln m + 1)/m²` for `m ≥ 2` (`b_bound`, two nested mean value theorems).

  MATHLIB IDENTIFICATIONS. Rocq `ln` is `Real.log` on positive arguments,
  `derivable_pt_lim = HasDerivAt` (`CoqReals.derivable_pt_lim_iff`), `MVT_cor2` is
  `exists_hasDerivAt_eq_slope`. The defect is the right-endpoint Euler–Maclaurin
  remainder in integral form: `b(m) = ∫_{m-1}^m (h(m) - h(t)) dt` (`bdefect_eq_integral`,
  via `intervalIntegral.integral_eq_sub_of_hasDerivAt`). Added: the bound is summable, so
  `∑ b(m)` converges absolutely (`summable_b_bound`, `summable_bdefect`) — the use the Rocq
  header announces ("a summable bound") but does not prove.

  FINDINGS. True and correctly stated. The constant is loose: the proof gives
  `(16 + 8 ln m)/m²`. Axioms: the standard three.
-/
import TDLean.Spectral.ChebyshevBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries

namespace TDLean.Spectral.EulerMaclaurin

open Real Set

/-- ORACLE: spectral-theory/EulerMaclaurin.v : Qfun. `ln² t - 2 ln t`. -/
noncomputable def Qfun (t : ℝ) : ℝ := log t * log t - 2 * log t

/-- ORACLE: spectral-theory/EulerMaclaurin.v : hfun. `(2 ln t - 2)/t`. -/
noncomputable def hfun (t : ℝ) : ℝ := (2 * log t - 2) / t

/-- ORACLE: spectral-theory/EulerMaclaurin.v : hp. `(4 - 2 ln t)/t²`. -/
noncomputable def hp (t : ℝ) : ℝ := (4 - 2 * log t) / (t * t)

/-- ORACLE: spectral-theory/EulerMaclaurin.v : dQ. -/
theorem dQ (t : ℝ) (ht : 0 < t) : HasDerivAt Qfun (hfun t) t := by
  have hl := hasDerivAt_log ht.ne'
  have := (hl.mul hl).sub (hl.const_mul 2)
  convert this using 1
  rw [hfun]; field_simp; ring

/-- ORACLE: spectral-theory/EulerMaclaurin.v : dh. -/
theorem dh (t : ℝ) (ht : 0 < t) : HasDerivAt hfun (hp t) t := by
  have hl := hasDerivAt_log ht.ne'
  have := ((hl.const_mul 2).sub_const 2).div (hasDerivAt_id t) ht.ne'
  convert this using 1
  rw [hp]; simp only [id]; field_simp; ring

/-- ORACLE: spectral-theory/EulerMaclaurin.v : bdefect. `h(m) - (Q(m) - Q(m-1))`
    (Rocq's natural-number subtraction `m - 1`). -/
noncomputable def bdefect (m : ℕ) : ℝ :=
  hfun m - (Qfun m - Qfun ((m - 1 : ℕ) : ℝ))

/-- ORACLE: spectral-theory/EulerMaclaurin.v : b_bound.
    `|b(m)| ≤ 16 (ln m + 1)/m²` for `m ≥ 2`. -/
theorem b_bound (m : ℕ) (hm : 2 ≤ m) :
    |bdefect m| ≤ 16 * (log m + 1) / ((m : ℝ) * m) := by
  unfold bdefect
  set a : ℝ := ((m - 1 : ℕ) : ℝ) with ha_def
  set c : ℝ := (m : ℝ) with hc_def
  have hca : c = a + 1 := by
    rw [ha_def, hc_def, Nat.cast_sub (by omega)]; push_cast; ring
  have ha1 : 1 ≤ a := by rw [ha_def]; exact_mod_cast (by omega : 1 ≤ m - 1)
  have hac : a < c := by linarith
  -- MVT on Q over [a, c]
  obtain ⟨xi, hxi, hQ⟩ := exists_hasDerivAt_eq_slope Qfun hfun hac
    (fun x hx => (dQ x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => dQ x (by linarith [hx.1]))
  rw [show c - a = 1 by linarith, div_one] at hQ
  rw [← hQ]
  -- MVT on h over [xi, c]
  obtain ⟨eta, heta, hh⟩ := exists_hasDerivAt_eq_slope hfun hp hxi.2
    (fun x hx => (dh x (by linarith [hx.1, hxi.1])).continuousAt.continuousWithinAt)
    (fun x hx => dh x (by linarith [hx.1, hxi.1]))
  have hcxi : 0 < c - xi := by linarith [hxi.2]
  have hdiff : hfun c - hfun xi = hp eta * (c - xi) := by
    rw [hh]; field_simp
  rw [hdiff, abs_mul, abs_of_pos hcxi]
  have heta1 : 1 < eta := by linarith [heta.1, hxi.1]
  have hlc : 0 ≤ log c := log_nonneg (by linarith)
  have hle : 0 ≤ log eta := log_nonneg heta1.le
  have hlec : log eta ≤ log c := log_le_log (by linarith) heta.2.le
  have hee : a * a ≤ eta * eta := by nlinarith [heta.1, hxi.1]
  have hcc : c * c ≤ 4 * (a * a) := by nlinarith
  have hcpos : 0 < c * c := by nlinarith
  have hapos : 0 < a * a := by nlinarith
  have hhp : |hp eta| ≤ (16 + 8 * log c) / (c * c) := by
    rw [hp, abs_div, abs_of_pos (by nlinarith : 0 < eta * eta)]
    rw [div_le_div_iff₀ (by nlinarith) hcpos]
    have h1 : |4 - 2 * log eta| ≤ 4 + 2 * log c := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : 0 ≤ |4 - 2 * log eta| := abs_nonneg _
    nlinarith
  have hcx1 : c - xi ≤ 1 := by linarith [hxi.1]
  calc |hp eta| * (c - xi) ≤ |hp eta| * 1 := mul_le_mul_of_nonneg_left hcx1 (abs_nonneg _)
    _ ≤ (16 + 8 * log c) / (c * c) := by rw [mul_one]; exact hhp
    _ ≤ 16 * (log c + 1) / (c * c) := by
        apply div_le_div_of_nonneg_right _ hcpos.le; nlinarith

/-- The defect is an integral of the oscillation of `h` over the step. -/
theorem bdefect_eq_integral (m : ℕ) (hm : 2 ≤ m) :
    bdefect m = ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (hfun m - hfun t) := by
  have ha1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  have hle : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  have hpos : ∀ x ∈ uIcc ((m - 1 : ℕ) : ℝ) (m : ℝ), 0 < x := by
    intro x hx; rw [uIcc_of_le hle] at hx; linarith [hx.1]
  have hcont : ContinuousOn hfun (uIcc ((m - 1 : ℕ) : ℝ) (m : ℝ)) := fun x hx =>
    (dh x (hpos x hx)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => dQ x (hpos x hx))
      hcont.intervalIntegrable, bdefect,
    Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast; ring

/-- The bound in `b_bound` is summable. -/
theorem summable_b_bound :
    Summable fun m : ℕ => 16 * (log m + 1) / ((m : ℝ) * m) := by
  have hs : Summable fun m : ℕ => 48 * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    (summable_nat_rpow_inv.2 (by norm_num)).mul_left 48
  refine hs.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : log m ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div (x := m) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    linarith [show (m : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (m : ℝ) ^ (1 / 2 : ℝ) by ring]
  have hsq : 1 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  have hmm : (m : ℝ) * m = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num; ring
  have hp32 : 0 < (m : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hp12 : 0 < (m : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have key : 48 * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ))
      = 48 * (m : ℝ) ^ (1 / 2 : ℝ) := by field_simp
  rw [hmm, div_le_iff₀ (by positivity), key]
  nlinarith

/-- The Euler–Maclaurin defects are absolutely summable. -/
theorem summable_bdefect : Summable fun m : ℕ => |bdefect (m + 2)| := by
  refine ((summable_nat_add_iff 2).2 summable_b_bound).of_nonneg_of_le
    (fun _ => abs_nonneg _) fun m => ?_
  have := b_bound (m + 2) (by omega)
  simpa using this

end TDLean.Spectral.EulerMaclaurin
