/-
  TDLean.Spectral.MellinTailSeries

  ORACLE: spectral-theory/MellinTailSeries.v

  WHAT IS PROVED. All 13 Rocq results and the definitions `gtl`, `Em`, `Wpartial`: the tail
  interchange `T(s) = Σ_{k≥0} gtail (s/2) (π(k+1)²)` (`tail_series`), i.e.
  `∫₁^∞ t^{s/2−1} Σ_n e^{−πn²t} dt = Σ_n ∫₁^∞ t^{s/2−1} e^{−πn²t} dt`. On `[1, ∞)` the theta
  tail is uniformly geometric: `ψ(t) − θ_M(t) ≤ E_M e^{−πt}`, `E_M = e^{−π(M+1)}/(1 − e^{−π})`
  (`theta_tail_factor`), `E_M → 0` (`Em_cv`); the finite partial sum `Wpartial` integrates
  termwise (`Wcv`) and is sandwiched (`wker_Wpartial_lo/_hi`), giving
  `0 ≤ T(s) − Σ_{k≤M} gtl s k ≤ E_M · gtail (s/2) π` (`bound_M`).

  TRANSCRIPTION. `sum_f_R0 f M` is `∑ k ∈ range (M+1), f k`; `Un_cv` is `Tendsto`;
  `INR (S k)` is `(k : ℝ) + 1` (as in `JacobiTheta.theta_term`). `gtail`, `T` are the Lebesgue
  integrals over `(1, ∞)` (`GammaReal`, `MellinTail`), so `PIn2_pos k` is no longer a witness
  of `gtl`. `continuity` is `Continuous`, `Riemann_integrable` is `IntervalIntegrable`,
  `ImproperCv1` is the repository's (`ImproperCv1_iff`). `bound_M` is proved with Lebesgue set
  integrals (`setIntegral_mono`), not the Rocq per-`[1, A]` sequence argument.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * **`hasSum_gtl`: `HasSum (gtl s) (T s)`** (nonnegative terms, so the series is absolutely
    summable), `T_eq_tsum_gtl`;
  * `gtl_eq_integral`: `gtl s k = ∫_{(1,∞)} t^{s/2−1} e^{−π(k+1)²t} dt`.

  FINDINGS. All true; none vacuous. The hypothesis `1 < s` of `bound_M` and `tail_series` is
  unnecessary: both hold for every real `s` (`T(s)` converges for every `s`, `MellinTail`), and
  are stated so here.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.RiemannPsiCont
import TDLean.Spectral.MellinTail
import TDLean.Spectral.MellinElem
import TDLean.Spectral.GammaReal
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.MellinKernel
import TDLean.Spectral.GaussPeriodSum
import TDLean.Spectral.GaussPeriodDeriv

namespace TDLean.Spectral.MellinTailSeries

open Real Filter Topology MeasureTheory Set Finset
open TDLean.Spectral.JacobiTheta (theta_term theta_partial theta_term_le' theta_ratio_lt1
  summable_theta_term theta_term_pos)
open TDLean.Spectral.RiemannPsi (Psi Psi_eq_tsum)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos)
open TDLean.Spectral.GammaReal (gtk gtail cont_gtk gtk_nonneg gtail_pos integrableOn_gtk gtail_eq)
open TDLean.Spectral.MellinTail (wker T)
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_of_integrableOn)

/-- ORACLE: spectral-theory/MellinTailSeries.v : PIn2_pos. -/
theorem PIn2_pos (k : ℕ) : 0 < π * ((k : ℝ) + 1) ^ 2 := by positivity

/-- ORACLE: spectral-theory/MellinTailSeries.v : gtl. `gtail (s/2) (π(k+1)²)`. -/
noncomputable def gtl (s : ℝ) (k : ℕ) : ℝ := gtail (s / 2) (π * ((k : ℝ) + 1) ^ 2)

/-- ORACLE: spectral-theory/MellinTailSeries.v : Un_cv_sum_f_R0. -/
theorem Un_cv_sum_f_R0 (a : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (M : ℕ)
    (Ha : ∀ k, Tendsto (fun n => a k n) atTop (𝓝 (L k))) :
    Tendsto (fun n => ∑ k ∈ range (M + 1), a k n) atTop (𝓝 (∑ k ∈ range (M + 1), L k)) :=
  tendsto_finset_sum _ fun k _ => Ha k

/-! ## The uniform `M`-tail factor -/

/-- ORACLE: spectral-theory/MellinTailSeries.v : Em. `e^{−π(M+1)}/(1 − e^{−π})`. -/
noncomputable def Em (M : ℕ) : ℝ := exp (-π) ^ (M + 1) / (1 - exp (-π))

private theorem q_lt_one : exp (-π) < 1 := by
  have := theta_ratio_lt1 1 one_pos; rwa [mul_one] at this

/-- ORACLE: spectral-theory/MellinTailSeries.v : one_minus_pos. -/
theorem one_minus_pos : 0 < 1 - exp (-π) := by linarith [q_lt_one]

/-- ORACLE: spectral-theory/MellinTailSeries.v : Em_cv. `E_M → 0`. -/
theorem Em_cv : Tendsto Em atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-π)).le q_lt_one).comp
    (tendsto_add_atTop_nat 1)
  simpa [Em, Function.comp_def] using h.div_const (1 - exp (-π))

theorem Em_nonneg (M : ℕ) : 0 ≤ Em M := div_nonneg (by positivity) one_minus_pos.le

/-- ORACLE: spectral-theory/MellinTailSeries.v : theta_tail_factor.
`ψ(t) − θ_M(t) ≤ E_M e^{−πt}` for `t ≥ 1`. -/
theorem theta_tail_factor (M : ℕ) (t : ℝ) (Ht : 1 ≤ t) :
    Psi t - theta_partial t M ≤ Em M * exp (-(π * t)) := by
  have ht0 : 0 < t := by linarith
  set w := exp (-(π * t)) with hw
  set q := exp (-π)
  have hw0 : 0 ≤ w := (exp_pos _).le
  have hw1 : w < 1 := theta_ratio_lt1 t ht0
  have hwq : w ≤ q := exp_le_exp.2 (by nlinarith [pi_pos])
  have hsum := summable_theta_term t ht0
  have hsplit := hsum.sum_add_tsum_nat_add (M + 1)
  have hgeo : Summable fun n : ℕ => w ^ (M + 2) * w ^ n :=
    (summable_geometric_of_lt_one hw0 hw1).mul_left _
  have hle : ∑' n, theta_term t (n + (M + 1)) ≤ ∑' n : ℕ, w ^ (M + 2) * w ^ n := by
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff (M + 1)).2 hsum) hgeo
    refine (theta_term_le' t _ ht0).trans (le_of_eq ?_)
    rw [← pow_add]; congr 1; ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one hw0 hw1] at hle
  rw [Psi_eq_tsum, ← hsplit, theta_partial]
  simp only [add_sub_cancel_left]
  refine hle.trans ?_
  have h1w : 0 < 1 - w := by linarith
  have h1q : 0 < 1 - q := one_minus_pos
  have hpow : w ^ (M + 1) ≤ q ^ (M + 1) := pow_le_pow_left₀ hw0 hwq _
  calc w ^ (M + 2) * (1 - w)⁻¹ = w * (w ^ (M + 1) / (1 - w)) := by ring
    _ ≤ w * (q ^ (M + 1) / (1 - q)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hpow h1q (by linarith)) hw0
    _ = Em M * w := by rw [Em]; ring

/-! ## The finite partial-sum integrand -/

/-- ORACLE: spectral-theory/MellinTailSeries.v : Wpartial. `Σ_{k≤M} gtk (s/2) (π(k+1)²) u`. -/
noncomputable def Wpartial (s : ℝ) (M : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range (M + 1), gtk (s / 2) (π * ((k : ℝ) + 1) ^ 2) u

/-- ORACLE: spectral-theory/MellinTailSeries.v : cont_Wpartial. -/
theorem cont_Wpartial (s : ℝ) (M : ℕ) : Continuous (Wpartial s M) :=
  continuous_finset_sum _ fun _ _ => cont_gtk _ _

/-- ORACLE: spectral-theory/MellinTailSeries.v : Wpartial_int. -/
theorem Wpartial_int (s : ℝ) (M : ℕ) (x y : ℝ) :
    IntervalIntegrable (Wpartial s M) volume x y :=
  (cont_Wpartial s M).intervalIntegrable x y

/-- ORACLE: spectral-theory/MellinTailSeries.v : Wpartial_eq. -/
theorem Wpartial_eq (s : ℝ) (M : ℕ) (u : ℝ) :
    Wpartial s M u = clamp u ^ (s / 2 - 1) * theta_partial (clamp u) M := by
  simp only [Wpartial, theta_partial, theta_term, gtk, Finset.mul_sum]

private theorem integrableOn_gtk_k (s : ℝ) (k : ℕ) :
    IntegrableOn (gtk (s / 2) (π * ((k : ℝ) + 1) ^ 2)) (Ioi 1) :=
  integrableOn_gtk _ _ (PIn2_pos k)

private theorem integrableOn_Wpartial (s : ℝ) (M : ℕ) : IntegrableOn (Wpartial s M) (Ioi 1) := by
  have := integrable_finset_sum (range (M + 1)) fun k _ => integrableOn_gtk_k s k
  refine this.congr (ae_of_all _ fun u => ?_)
  simp [Wpartial]

private theorem integral_Wpartial (s : ℝ) (M : ℕ) :
    ∫ u in Ioi (1 : ℝ), Wpartial s M u = ∑ k ∈ range (M + 1), gtl s k := by
  simp only [Wpartial]
  rw [integral_finset_sum _ fun k _ => integrableOn_gtk_k s k]
  rfl

/-- ORACLE: spectral-theory/MellinTailSeries.v : Wcv. `∫₁^∞ Wpartial s M = Σ_{k≤M} gtl s k`. -/
theorem Wcv (s : ℝ) (M : ℕ) : ImproperCv1 (Wpartial s M) (∑ k ∈ range (M + 1), gtl s k) := by
  rw [← integral_Wpartial]; exact ImproperCv1_of_integrableOn (integrableOn_Wpartial s M)

/-! ## The pointwise sandwich -/

/-- ORACLE: spectral-theory/MellinTailSeries.v : wker_Wpartial_lo. -/
theorem wker_Wpartial_lo (s : ℝ) (M : ℕ) (u : ℝ) : Wpartial s M u ≤ wker s u := by
  rw [Wpartial_eq, wker]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (clamp_pos u).le _)
  rw [Psi_eq_tsum, theta_partial]
  exact (summable_theta_term _ (clamp_pos u)).sum_le_tsum _ fun i _ => (theta_term_pos _ i).le

/-- ORACLE: spectral-theory/MellinTailSeries.v : wker_Wpartial_hi. -/
theorem wker_Wpartial_hi (s : ℝ) (M : ℕ) (u : ℝ) :
    wker s u ≤ Wpartial s M u + Em M * gtk (s / 2) π u := by
  rw [Wpartial_eq, wker, gtk]
  have hR : 0 ≤ clamp u ^ (s / 2 - 1) := rpow_nonneg (clamp_pos u).le _
  have ht := theta_tail_factor M (clamp u) (clamp_ge1 u)
  have : clamp u ^ (s / 2 - 1) * Psi (clamp u)
      ≤ clamp u ^ (s / 2 - 1) * (theta_partial (clamp u) M + Em M * exp (-(π * clamp u))) :=
    mul_le_mul_of_nonneg_left (by linarith) hR
  linarith

/-! ## The per-`M` sandwich and the interchange -/

/-- ORACLE: spectral-theory/MellinTailSeries.v : bound_M.
`0 ≤ T(s) − Σ_{k≤M} gtl s k ≤ E_M · gtail (s/2) π`, every real `s` (Rocq assumes `1 < s`). -/
theorem bound_M (s : ℝ) (M : ℕ) :
    0 ≤ T s - ∑ k ∈ range (M + 1), gtl s k ∧
      T s - ∑ k ∈ range (M + 1), gtl s k ≤ Em M * gtail (s / 2) π := by
  have hW := integrableOn_Wpartial s M
  have hT := MellinTail.integrableOn_wker s
  have hdiff : T s - ∑ k ∈ range (M + 1), gtl s k
      = ∫ u in Ioi (1 : ℝ), (wker s u - Wpartial s M u) := by
    rw [integral_sub hT hW, integral_Wpartial]; rfl
  rw [hdiff]
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun u _ => sub_nonneg.2 (wker_Wpartial_lo s M u)
  · have hg : IntegrableOn (fun u => Em M * gtk (s / 2) π u) (Ioi 1) :=
      (integrableOn_gtk _ _ pi_pos).const_mul _
    calc ∫ u in Ioi (1 : ℝ), (wker s u - Wpartial s M u)
        ≤ ∫ u in Ioi (1 : ℝ), Em M * gtk (s / 2) π u :=
          setIntegral_mono (hT.sub hW) hg fun u => by
            have := wker_Wpartial_hi s M u; simp only; linarith
      _ = Em M * gtail (s / 2) π := by rw [integral_const_mul]; rfl

/-- ORACLE: spectral-theory/MellinTailSeries.v : tail_series.
**`Σ_{k≤M} gtail (s/2) (π(k+1)²) → T(s)`**, every real `s` (Rocq assumes `1 < s`). -/
theorem tail_series (s : ℝ) :
    Tendsto (fun M => ∑ k ∈ range (M + 1), gtl s k) atTop (𝓝 (T s)) := by
  have h0 : Tendsto (fun M => T s - ∑ k ∈ range (M + 1), gtl s k) atTop (𝓝 0) := by
    have hE : Tendsto (fun M => Em M * gtail (s / 2) π) atTop (𝓝 0) := by
      simpa using Em_cv.mul_const (gtail (s / 2) π)
    exact squeeze_zero (fun M => (bound_M s M).1) (fun M => (bound_M s M).2) hE
  have := (tendsto_const_nhds (x := T s)).sub h0
  simpa using this

/-! ## Beyond Rocq -/

/-- **`T(s) = Σ_{k≥0} gtl s k` as a `HasSum`** (nonnegative terms), every real `s`. -/
theorem hasSum_gtl (s : ℝ) : HasSum (gtl s) (T s) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => gtail_pos _ _) _).2 ?_
  exact (tendsto_add_atTop_iff_nat 1).1 (tail_series s)

theorem T_eq_tsum_gtl (s : ℝ) : T s = ∑' k, gtl s k := (hasSum_gtl s).tsum_eq.symm

/-- `gtl s k = ∫_{(1,∞)} t^{s/2−1} e^{−π(k+1)²t} dt`. -/
theorem gtl_eq_integral (s : ℝ) (k : ℕ) :
    gtl s k = ∫ t in Ioi (1 : ℝ), t ^ (s / 2 - 1) * exp (-(π * ((k : ℝ) + 1) ^ 2 * t)) := by
  rw [gtl, gtail_eq]; rfl

end TDLean.Spectral.MellinTailSeries
