/-
  TDLean.Spectral.TGrowthBound

  ORACLE: spectral-theory/TGrowthBound.v

  WHAT IS PROVED. All 14 Rocq results and the definition `edkr`. The growth bound for the
  real Mellin tail `T(s) = ∫₁^∞ u^{s/2−1} ψ(u) du` (`MellinTail.T`):
      `T(s) ≤ (1 − e^{−π})⁻¹ · (s/π)^{s/2} e^{−s/2} · e^{−π/2}/(π/2)`      (`T_growth`),
  from the maximum of `u^m e^{−au}` (`pow_exp_max`: `≤ (m/a)^m e^{−m}`, via `log t ≤ t − 1`,
  `ln_le_sub1`), the pointwise domination `wker s u ≤ C · e^{−πu/2}` (`wker_dom`), and the
  explicit tail `∫₁^∞ e^{−ru} du = e^{−r}/r` (`edkr_improper`). `T` is monotone (`T_mono`).

  TRANSCRIPTION. `Rpower` is `rpow` (positive bases only occur); `derivable_pt_lim f x l` is
  `HasDerivAt f l x`; `continuity` is `Continuous`; Riemann integrability is
  `IntervalIntegrable`; `pint1 f Hf A` is `∫ x in 1..A, f x`; `ImproperCv1` is
  `ImproperCv1.ImproperCv1` (`ImproperCv1_iff`); `Un_cv` is `Tendsto … atTop (𝓝 ·)`;
  `INR (S k)` is `((k + 1 : ℕ) : ℝ)`.

  BEYOND ROCQ.
  * `edkr_integral_Ioi`: `∫ x in Ioi 1, e^{−rx} = e^{−r}/r` (the Lebesgue value).
  * `wker_dom_pos`, `T_growth_pos`: the hypothesis `1/2 ≤ s` is only used as `0 < s`; both
    bounds hold for every `s > 0`.
  * `T_monotone`: `Monotone MellinTail.T`.

  FINDINGS. All true as stated, none vacuous. `edkr_deriv_self` needs no `0 < r`, and
  `edkr_deriv` needs only `r ≠ 0`. The "`exp(O(σ ln σ))`" of the header is the shape of the
  constant `(s/π)^{s/2} e^{−s/2}`; no asymptotic statement is made in Rocq or here.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ThetaTailBounds
import TDLean.Spectral.MellinTail
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.LogGeomSeries

namespace TDLean.Spectral.TGrowthBound

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id)
open TDLean.Spectral.MellinTail (wker T T_spec wker_int wker_nonneg)
open TDLean.Spectral.RiemannPsi (Psi Psi_nonneg)

/-- ORACLE: spectral-theory/TGrowthBound.v : ln_le_sub1. `log t ≤ t − 1` for `t > 0`. -/
theorem ln_le_sub1 (t : ℝ) (ht : 0 < t) : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht

/-- ORACLE: spectral-theory/TGrowthBound.v : pow_exp_max.
`u^m e^{−au} ≤ (m/a)^m e^{−m}` for `a, m, u > 0` (the maximum is at `u = m/a`). -/
theorem pow_exp_max (a m u : ℝ) (ha : 0 < a) (hm : 0 < m) (hu : 0 < u) :
    u ^ m * Real.exp (-(a * u)) ≤ (m / a) ^ m * Real.exp (-m) := by
  have hma : 0 < m / a := div_pos hm ha
  rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hma, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  set t := a * u / m with ht_def
  have ht : 0 < t := by positivity
  have hln := ln_le_sub1 t ht
  have hu_eq : u = t * (m / a) := by rw [ht_def]; field_simp
  have hlnu : Real.log u = Real.log t + Real.log (m / a) := by
    rw [hu_eq, Real.log_mul ht.ne' hma.ne']
  have hau : a * u = t * m := by rw [ht_def]; field_simp
  rw [hlnu, hau]
  nlinarith

/-- ORACLE: spectral-theory/TGrowthBound.v : edkr. `e^{−ru}`. -/
noncomputable def edkr (r u : ℝ) : ℝ := Real.exp (-(r * u))

/-- ORACLE: spectral-theory/TGrowthBound.v : edkr_deriv.
`d/dy (−r⁻¹ e^{−ry}) = e^{−ry}` (`r ≠ 0` suffices). -/
theorem edkr_deriv (r x : ℝ) (hr : 0 < r) :
    HasDerivAt (fun y => -r⁻¹ * Real.exp (-(r * y))) (edkr r x) x := by
  have h := (((hasDerivAt_id x).const_mul r).neg.exp).const_mul (-r⁻¹)
  convert h using 1
  simp only [edkr, id, Pi.neg_apply]
  field_simp

/-- ORACLE: spectral-theory/TGrowthBound.v : edkr_deriv_self. -/
theorem edkr_deriv_self (r x : ℝ) : HasDerivAt (edkr r) (edkr r x * -r) x := by
  have h := ((hasDerivAt_id x).const_mul r).neg.exp
  convert h using 1
  simp [edkr]

/-- ORACLE: spectral-theory/TGrowthBound.v : cont_edkr. -/
theorem cont_edkr (r : ℝ) : Continuous (edkr r) := by
  unfold edkr; fun_prop

/-- ORACLE: spectral-theory/TGrowthBound.v : edkr_int. -/
theorem edkr_int (r x y : ℝ) : IntervalIntegrable (edkr r) volume x y :=
  (cont_edkr r).intervalIntegrable x y

/-- ORACLE: spectral-theory/TGrowthBound.v : edkr_pint.
`∫₁^A e^{−ru} du = (−r⁻¹ e^{−rA}) − (−r⁻¹ e^{−r})`. -/
theorem edkr_pint (r A : ℝ) (hr : 0 < r) (_hA : 1 ≤ A) :
    ∫ x in (1 : ℝ)..A, edkr r x
      = -r⁻¹ * Real.exp (-(r * A)) - -r⁻¹ * Real.exp (-(r * 1)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => edkr_deriv r x hr)
    (edkr_int r 1 A)

/-- ORACLE: spectral-theory/TGrowthBound.v : exp_neg_pow_r. -/
theorem exp_neg_pow_r (r : ℝ) (n : ℕ) : Real.exp (-(r * n)) = Real.exp (-r) ^ n := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- ORACLE: spectral-theory/TGrowthBound.v : edkr_seq_cv0. `e^{−r(k+1)} → 0`. -/
theorem edkr_seq_cv0 (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => Real.exp (-(r * ((k + 1 : ℕ) : ℝ)))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hr)

/-- `∫₁^A e^{−ru} du → e^{−r}/r` as `A → ∞`. -/
theorem edkr_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun A => ∫ x in (1 : ℝ)..A, edkr r x) atTop (𝓝 (Real.exp (-r) / r)) := by
  have h0 : Tendsto (fun A : ℝ => Real.exp (-(r * A))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have h := (h0.const_mul (-r⁻¹)).sub_const (-r⁻¹ * Real.exp (-(r * 1)))
  rw [show -r⁻¹ * (0 : ℝ) - -r⁻¹ * Real.exp (-(r * 1)) = Real.exp (-r) / r by
    rw [mul_one]; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  exact (edkr_pint r A hr hA).symm

/-- ORACLE: spectral-theory/TGrowthBound.v : edkr_improper. `∫₁^∞ e^{−ru} du = e^{−r}/r`. -/
theorem edkr_improper (r : ℝ) (hr : 0 < r) : ImproperCv1 (edkr r) (Real.exp (-r) / r) :=
  (ImproperCv1_iff _ _).2 (edkr_tendsto r hr)

/-- Beyond Rocq: the Lebesgue value `∫ x in Ioi 1, e^{−rx} = e^{−r}/r`. -/
theorem edkr_integral_Ioi (r : ℝ) (hr : 0 < r) :
    IntegrableOn (edkr r) (Ioi 1) ∧ ∫ x in Ioi (1 : ℝ), edkr r x = Real.exp (-r) / r :=
  (ImproperCv1.ImproperCv1_iff_integral_Ioi (edkr_int r) (fun _ _ => (Real.exp_pos _).le)
    _).1 (edkr_improper r hr)

/-- ORACLE: spectral-theory/TGrowthBound.v : Rpower_exp_le.
`u^a ≤ u^b` for `u ≥ 1`, `a ≤ b`. -/
theorem Rpower_exp_le (u a b : ℝ) (hu : 1 ≤ u) (hab : a ≤ b) : u ^ a ≤ u ^ b :=
  Real.rpow_le_rpow_of_exponent_le hu hab

/-- The constant `(1 − e^{−π})⁻¹ (s/π)^{s/2} e^{−s/2}` of the domination. -/
theorem wker_dom_pos (s u : ℝ) (hs : 0 < s) (hu : 1 ≤ u) :
    wker s u ≤ (1 - Real.exp (-π))⁻¹ * ((s / π) ^ (s / 2) * Real.exp (-(s / 2)))
      * edkr (π / 2) u := by
  have hpi := Real.pi_pos
  have hD : 0 < 1 - Real.exp (-π) := by linarith [ThetaTailBounds.exp_neg_pi_lt_one]
  have hu0 : 0 < u := by linarith
  set m := s / 2 with hm_def
  have hm : 0 < m := by positivity
  rw [wker, clamp_id u hu, edkr]
  have hE : Real.exp (-(π * u)) = Real.exp (-(π / 2 * u)) * Real.exp (-(π / 2 * u)) := by
    rw [← Real.exp_add]; ring_nf
  have hmax := pow_exp_max (π / 2) m u (by positivity) hm hu0
  rw [show m / (π / 2) = s / π by rw [hm_def]; field_simp] at hmax
  have hP := ThetaTailBounds.Psi_upper1 u hu
  have hpow : u ^ (s / 2 - 1) ≤ u ^ m := Rpower_exp_le u _ _ hu (by rw [hm_def]; linarith)
  have hR0 : 0 ≤ u ^ (s / 2 - 1) := Real.rpow_nonneg hu0.le _
  have he0 : 0 ≤ Real.exp (-(π / 2 * u)) := (Real.exp_pos _).le
  calc u ^ (s / 2 - 1) * Psi u
      ≤ u ^ (s / 2 - 1) * (Real.exp (-(π * u)) / (1 - Real.exp (-π))) :=
        mul_le_mul_of_nonneg_left hP hR0
    _ ≤ u ^ m * (Real.exp (-(π * u)) / (1 - Real.exp (-π))) :=
        mul_le_mul_of_nonneg_right hpow (div_nonneg (Real.exp_pos _).le hD.le)
    _ = (1 - Real.exp (-π))⁻¹ * (u ^ m * Real.exp (-(π / 2 * u)))
          * Real.exp (-(π / 2 * u)) := by rw [hE]; field_simp
    _ ≤ (1 - Real.exp (-π))⁻¹ * ((s / π) ^ m * Real.exp (-m)) * Real.exp (-(π / 2 * u)) := by
        gcongr

/-- ORACLE: spectral-theory/TGrowthBound.v : wker_dom.
`wker s u ≤ (1 − e^{−π})⁻¹ (s/π)^{s/2} e^{−s/2} · e^{−πu/2}` for `s ≥ 1/2`, `u ≥ 1`. -/
theorem wker_dom (s u : ℝ) (hs : 1 / 2 ≤ s) (hu : 1 ≤ u) :
    wker s u ≤ (1 - Real.exp (-π))⁻¹ * ((s / π) ^ (s / 2) * Real.exp (-(s / 2)))
      * edkr (π / 2) u :=
  wker_dom_pos s u (by linarith) hu

/-- `T_growth` for every `s > 0`. -/
theorem T_growth_pos (s : ℝ) (hs : 0 < s) :
    T s ≤ (1 - Real.exp (-π))⁻¹ * ((s / π) ^ (s / 2) * Real.exp (-(s / 2)))
      * (Real.exp (-(π / 2)) / (π / 2)) := by
  have hpi := Real.pi_pos
  set C := (1 - Real.exp (-π))⁻¹ * ((s / π) ^ (s / 2) * Real.exp (-(s / 2)))
  exact CImproperIntegral.improper_mono (wker s) (fun u => C * edkr (π / 2) u) (wker_int s)
    (fun x y => (edkr_int _ x y).const_mul C) (fun x hx => wker_dom_pos s x hs hx)
    ((ImproperCv1_iff _ _).1 (T_spec s))
    (CImproperIntegral.improper_scal _ C (edkr_tendsto (π / 2) (by positivity)))

/-- ORACLE: spectral-theory/TGrowthBound.v : T_growth.
**`T(s) ≤ (1 − e^{−π})⁻¹ · (s/π)^{s/2} e^{−s/2} · e^{−π/2}/(π/2)`** for `s ≥ 1/2`. -/
theorem T_growth (s : ℝ) (hs : 1 / 2 ≤ s) :
    T s ≤ (1 - Real.exp (-π))⁻¹ * ((s / π) ^ (s / 2) * Real.exp (-(s / 2)))
      * (Real.exp (-(π / 2)) / (π / 2)) :=
  T_growth_pos s (by linarith)

/-- ORACLE: spectral-theory/TGrowthBound.v : T_mono. `a ≤ b → T a ≤ T b`. -/
theorem T_mono (a b : ℝ) (hab : a ≤ b) : T a ≤ T b :=
  CImproperIntegral.improper_mono (wker a) (wker b) (wker_int a) (wker_int b)
    (fun u _ => mul_le_mul_of_nonneg_right
      (Rpower_exp_le _ _ _ (clamp_ge1 u) (by linarith)) (Psi_nonneg _))
    ((ImproperCv1_iff _ _).1 (T_spec a)) ((ImproperCv1_iff _ _).1 (T_spec b))

/-- `T` is monotone. -/
theorem T_monotone : Monotone T := fun a b hab => T_mono a b hab

end TDLean.Spectral.TGrowthBound
