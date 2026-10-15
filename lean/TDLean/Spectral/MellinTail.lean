/-
  TDLean.Spectral.MellinTail

  ORACLE: spectral-theory/MellinTail.v

  WHAT IS PROVED. All 10 Rocq results and the definitions `wker`, `T`. The tail integral
  `T(s) = ∫₁^∞ t^{s/2−1} ψ(t) dt` converges for every real `s` (`T_exists`, `T_spec`).
  Route: `ψ` decays faster than any power, `ψ(t) ≤ C t^{−(k+1)}` on `[1, ∞)`
  (`Psi_power_bound`, from `Psi_upper` and `e^{−πt} ≤ (k+1)^{k+1} π^{−(k+1)} t^{−(k+1)}`,
  `exp_decay_power`, one term of the exponential series with `(k+1)! ≤ (k+1)^{k+1}`); choosing
  `k + 1 > s/2` (`nat_gt`) dominates the clamped integrand `wker s` by `C · eker b` with
  `b < −1` (`w_dom`), whose integral over `(1, ∞)` is finite (`MellinElem.eker_improper`).
  The clamp lemmas `wker_nonneg`, `cont_wker`, `wker_int`, and `improper_zero` are ported.

  TRANSCRIPTION. `ImproperCv1 f I` is `ImproperCv1.ImproperCv1` (the limit of `∫₁^A f`,
  `ImproperCv1_iff`); Rocq's witness `wker_int s : ∀ x y, Riemann_integrable …` becomes
  interval integrability (implied by continuity); `Rpower` is `rpow` (`wker_eq_coq`); `INR (S k)`
  is `((k + 1 : ℕ) : ℝ)`; `{n | …}`, `{C | …}`, `{I | …}` are `∃`. Rocq's
  `T s := proj1_sig (T_exists s)` is here the Lebesgue integral `∫ x in Ioi 1, wker s x`
  (the limit is unique, so this is the same number; `T_spec` is the Rocq statement). The
  route of `T_exists` differs: instead of the bounded-monotone `improper_bounded_cv`, the
  domination gives Lebesgue integrability on `(1, ∞)` (`integrableOn_wker`) directly.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `T_eq_integral`: `T s = ∫ x in Ioi 1, x^{s/2−1} ψ(x)` (no clamp).
  * `T_eq_psiNat`: `(T s : ℂ) = ∫ x in Ioi 1, x^{s/2−1} · TDLean.FE.psiNat x`, the tail
    integral of the repository's functional-equation proof (`TDLean.FE`), at real `s`.

  FINDINGS. All true as stated, none vacuous. "Psi decays faster than any power" is exactly
  `Psi_power_bound`; the header's "No new axioms" holds.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MellinElem
import TDLean.Spectral.RiemannPsiCont

namespace TDLean.Spectral.MellinTail

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff ImproperCv1_of_integrableOn)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id cont_clamp eker eker_pos
  cont_eker eker_int)
open TDLean.Spectral.RiemannPsi (Psi Psi_nonneg Psi_upper)

/-- ORACLE: spectral-theory/MellinTail.v : nat_gt. -/
theorem nat_gt (x : ℝ) : ∃ n : ℕ, x < ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, by push_cast; linarith⟩

/-- ORACLE: spectral-theory/MellinTail.v : exp_decay_power.
`e^{−πt} ≤ (k+1)^{k+1} / π^{k+1} · t^{−(k+1)}` for `t ≥ 1`. -/
theorem exp_decay_power (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    Real.exp (-(π * t)) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) / π ^ (k + 1)
      * t ^ (-((k + 1 : ℕ) : ℝ)) := by
  have hpi := Real.pi_pos
  have ht0 : 0 < t := by linarith
  set Q : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1) with hQ
  set P : ℝ := (π * t) ^ (k + 1) with hP
  have hQ0 : 0 < Q := by positivity
  have hP0 : 0 < P := by positivity
  have hfac : ((k + 1).factorial : ℝ) ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.factorial_le_pow (k + 1)
  have hlb : P / Q ≤ Real.exp (π * t) :=
    (div_le_div_of_nonneg_left hP0.le (by positivity) hfac).trans
      (Real.pow_div_factorial_le_exp (π * t) (by positivity) (k + 1))
  have hinv : Real.exp (-(π * t)) ≤ Q / P := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) hlb
  refine hinv.trans (le_of_eq ?_)
  rw [Real.rpow_neg ht0.le, Real.rpow_natCast, hP, mul_pow]
  field_simp

/-- ORACLE: spectral-theory/MellinTail.v : Psi_power_bound.
`ψ` decays faster than any power: `ψ(t) ≤ C t^{−(k+1)}` on `[1, ∞)`. -/
theorem Psi_power_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → Psi t ≤ C * t ^ (-((k + 1 : ℕ) : ℝ)) := by
  have hpi := Real.pi_pos
  have hD : 0 < 1 - Real.exp (-π) := by
    have := JacobiTheta.theta_ratio_lt1 1 one_pos; rw [mul_one] at this; linarith
  set C0 : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1) / π ^ (k + 1) with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨C0 / (1 - Real.exp (-π)), div_nonneg hC00 hD.le, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hde := exp_decay_power k t ht
  have hmono : Real.exp (-(π * t)) ≤ Real.exp (-π) := Real.exp_le_exp.2 (by nlinarith)
  calc Psi t ≤ Real.exp (-(π * t)) / (1 - Real.exp (-(π * t))) := Psi_upper t ht0
    _ ≤ Real.exp (-(π * t)) / (1 - Real.exp (-π)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hD (by linarith)
    _ ≤ C0 * t ^ (-((k + 1 : ℕ) : ℝ)) / (1 - Real.exp (-π)) :=
        div_le_div_of_nonneg_right hde hD.le
    _ = C0 / (1 - Real.exp (-π)) * t ^ (-((k + 1 : ℕ) : ℝ)) := by ring

/-- ORACLE: spectral-theory/MellinTail.v : wker.
The clamped tail integrand `(max 1 u)^{s/2−1} ψ(max 1 u)`. -/
noncomputable def wker (s u : ℝ) : ℝ := clamp u ^ (s / 2 - 1) * Psi (clamp u)

/-- Bridge: Rocq's `Rpower` form is `wker` (the base `max 1 u` is positive). -/
theorem wker_eq_coq (s u : ℝ) :
    CoqReals.Rpower (clamp u) (s / 2 - 1) * Psi (clamp u) = wker s u := by
  rw [MellinElem.eker_eq_Rpower, wker, eker]

/-- ORACLE: spectral-theory/MellinTail.v : wker_nonneg. -/
theorem wker_nonneg (s u : ℝ) : 0 ≤ wker s u :=
  mul_nonneg (Real.rpow_nonneg (clamp_pos u).le _) (Psi_nonneg _)

/-- ORACLE: spectral-theory/MellinTail.v : cont_wker. -/
theorem cont_wker (s : ℝ) : Continuous (wker s) :=
  (cont_eker (s / 2 - 1)).mul ((RiemannPsiCont.Psi_continuousOn_Ici 1 one_pos).comp_continuous
    cont_clamp fun u => mem_Ici.2 (clamp_ge1 u))

/-- ORACLE: spectral-theory/MellinTail.v : wker_int.
(Rocq: Riemann integrable on every interval; here interval integrability.) -/
theorem wker_int (s x y : ℝ) : IntervalIntegrable (wker s) volume x y :=
  (cont_wker s).intervalIntegrable x y

/-- ORACLE: spectral-theory/MellinTail.v : w_dom.
`wker s u ≤ C · u^{s/2−1−(n+1)}` on `[1, ∞)` from `ψ(t) ≤ C t^{−(n+1)}`. -/
theorem w_dom (s : ℝ) (n : ℕ) (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ t, 1 ≤ t → Psi t ≤ C * t ^ (-((n + 1 : ℕ) : ℝ))) (u : ℝ) (hu : 1 ≤ u) :
    wker s u ≤ C * eker (s / 2 - 1 - ((n + 1 : ℕ) : ℝ)) u := by
  have hu0 : 0 < u := by linarith
  rw [wker, eker, clamp_id u hu, sub_eq_add_neg (s / 2 - 1), Real.rpow_add hu0]
  calc u ^ (s / 2 - 1) * Psi u ≤ u ^ (s / 2 - 1) * (C * u ^ (-((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbound u hu) (Real.rpow_nonneg hu0.le _)
    _ = C * (u ^ (s / 2 - 1) * u ^ (-((n + 1 : ℕ) : ℝ))) := by ring

/-- ORACLE: spectral-theory/MellinTail.v : improper_zero. `∫₁^∞ 0 = 0`. -/
theorem improper_zero : ImproperCv1 (fun _ : ℝ => (0 : ℝ)) 0 :=
  (ImproperCv1_iff _ _).2 (by simp)

/-- `wker s` is Lebesgue integrable on `(1, ∞)` for every real `s`. -/
theorem integrableOn_wker (s : ℝ) : IntegrableOn (wker s) (Ioi 1) := by
  obtain ⟨n, hn⟩ := nat_gt (s / 2)
  set b := s / 2 - 1 - ((n + 1 : ℕ) : ℝ) with hb_def
  have hb : b < -1 := by rw [hb_def]; linarith
  obtain ⟨C, hC0, hC⟩ := Psi_power_bound n
  have hE : IntegrableOn (eker b) (Ioi 1) :=
    ((ImproperCv1.ImproperCv1_iff_integral_Ioi (fun x y => eker_int b x y)
      (fun x _ => (eker_pos b x).le) _).1 (MellinElem.eker_improper b hb)).1
  refine Integrable.mono' (hE.const_mul C) (cont_wker s).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (wker_nonneg s x)]
  exact w_dom s n C hC0 hC x (le_of_lt hx)

/-- ORACLE: spectral-theory/MellinTail.v : T_exists.
`T(s) = ∫₁^∞ t^{s/2−1} ψ(t) dt` converges for every real `s`. -/
theorem T_exists (s : ℝ) : ∃ I, ImproperCv1 (wker s) I :=
  ⟨_, ImproperCv1_of_integrableOn (integrableOn_wker s)⟩

/-- ORACLE: spectral-theory/MellinTail.v : T.
The tail integral `T(s) = ∫₁^∞ wker s` (as the Lebesgue integral over `(1, ∞)`). -/
noncomputable def T (s : ℝ) : ℝ := ∫ x in Ioi (1 : ℝ), wker s x

/-- ORACLE: spectral-theory/MellinTail.v : T_spec. `∫₁^A wker s → T(s)`. -/
theorem T_spec (s : ℝ) : ImproperCv1 (wker s) (T s) :=
  ImproperCv1_of_integrableOn (integrableOn_wker s)

/-! ## Beyond Rocq -/

/-- `T(s) = ∫_{(1,∞)} x^{s/2−1} ψ(x) dx`, without the clamp. -/
theorem T_eq_integral (s : ℝ) : T s = ∫ x in Ioi (1 : ℝ), x ^ (s / 2 - 1) * Psi x :=
  setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    simp only [wker, clamp_id x (le_of_lt hx)]

/-- `T(s)` is the tail integral `∫_{(1,∞)} x^{s/2−1} ψ(x) dx` of the repository's functional
equation, with `ψ = TDLean.FE.psiNat`. -/
theorem T_eq_psiNat (s : ℝ) :
    (T s : ℂ) = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ ((s : ℂ) / 2 - 1) * TDLean.FE.psiNat x := by
  rw [T_eq_integral, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans one_pos hx)
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0, RiemannPsi.Psi_eq_psiNat]
  push_cast; rfl

end TDLean.Spectral.MellinTail
