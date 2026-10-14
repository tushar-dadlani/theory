/-
  TDLean.Spectral.CArgPathInt

  ORACLE: spectral-theory/CArgPathInt.v

  WHAT IS PROVED. All seven Rocq results. Along a path `γ` on `[a, b]` (`a ≤ b`) with
  `F' = Fd`, `F(γ u) ≠ 0`, and `q1, q2` (the components of `Fd(γ u)/F(γ u) · γ'(u)`)
  continuous on `[a, b]` — exactly `CArgPath`'s hypotheses — plus continuity of the
  integrand (Rocq's `Ccont` witness for `pathint`), the log-derivative integral is
    `∫_γ Fd/F = (Lgfun b − Lgfun a) + i (phfun b − phfun a)`        (`path_logderiv_int`),
  its real part is `log ‖F(γ b)‖ − log ‖F(γ a)‖`                     (`path_logderiv_mod`),
  its imaginary part is `phfun b − argseed (F(γ a))`               (`path_logderiv_phase`),
  and on a closed path (`γ b = γ a`) it is `i (phfun b − argseed (F(γ a)))`
  (`path_logderiv_closed`). Helpers: `Cmod_of_polar` (`c = e(cos t, sin t)`, `e > 0` ⇒
  `‖c‖ = e`), `Hintq` (the integrand is `q1 + i q2`, definitionally), `Cmod_along`
  (`‖F(γ u)‖ = e^{Lgfun u}`).

  TRANSCRIPTION. As in `CArgPath`: `HgR`/`HgI` are `HasDerivAt γ (γ' u) u` on `[a, b]`,
  `is_Cderiv ↔ HasDerivAt`, `continuity_pt ↔ ContinuousAt`, `Cmod = ‖·‖`, Rocq's `ln` of a
  positive modulus is `Real.log`, `mkC x y = ⟨x, y⟩`, `Cinv = ⁻¹`. Rocq's `pathint … Hf` with
  `Hf : Ccont …` is `CPathIntegral.pathint` with `Continuous …` (`CIntegral2.Ccont_iff`).

  MATHLIB IDENTIFICATIONS. `Cmod_of_polar` is `‖e · exp(t i)‖ = e` (`norm_ofReal_mul_exp`);
  `pathint` is `∫ u in a..b, Fd(γ u)/F(γ u) · γ' u` (`CPathIntegral.pathint_eq`); the phase
  part is `phfun b − Complex.arg (F(γ a))` (`path_logderiv_phase_arg`, via
  `CArgSeed.argseed_eq_arg`).

  BEYOND THE ROCQ FILE (no ORACLE tag). On a closed path the turning is an integer number of
  full turns: `∫_γ Fd/F = 2π i n` for some `n : ℤ` (`path_logderiv_closed_int`), because
  `phfun` is a lift of `Complex.arg` (`CArgPath.phfun_coe_angle`), so `phfun b ≡ phfun a`
  mod `2π` when `γ b = γ a`. The Rocq file stops at "i times a real turning".

  FINDINGS. All true as stated, none vacuous. `HgR`, `HgI`, `HF`, `Hne` are only used for the
  modulus and closed-path results (`path_logderiv_int` needs only `Hab`, `Hq1`, `Hq2` and the
  integrand's continuity), as in Rocq. Axioms: the standard three.
-/
import TDLean.Spectral.CArgPath
import TDLean.Spectral.CPolarPath

namespace TDLean.Spectral.CArgPathInt

open Complex Set TDLean.Spectral.CPathLift TDLean.Spectral.CArgSeed TDLean.Spectral.CArgPath
  TDLean.Spectral.CPathIntegral

/-- ORACLE: spectral-theory/CArgPathInt.v : Cmod_of_polar.
    `Re c = e cos t`, `Im c = e sin t`, `e > 0` ⇒ `‖c‖ = e`. -/
theorem Cmod_of_polar (c : ℂ) (e t : ℝ) (He : 0 < e) (HR : c.re = e * Real.cos t)
    (HI : c.im = e * Real.sin t) : ‖c‖ = e := by
  have hc : c = (e : ℂ) * Complex.exp ((t : ℂ) * I) := by
    apply Complex.ext
    · rw [HR]; simp [Complex.exp_ofReal_mul_I_re]
    · rw [HI]; simp [Complex.exp_ofReal_mul_I_im]
  rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg He.le]

/-- mathlib form of `Cmod_of_polar`: `‖e · exp(t i)‖ = e` for `e ≥ 0`. -/
theorem norm_ofReal_mul_exp (e t : ℝ) (He : 0 ≤ e) :
    ‖(e : ℂ) * Complex.exp ((t : ℂ) * I)‖ = e := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg He]

section ArgPathInt

variable (F Fd : ℂ → ℂ) (gam gam' : ℝ → ℂ) {a b : ℝ} (Hab : a ≤ b)
  (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
  (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
  (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
  (Hq1 : ∀ u ∈ Icc a b, ContinuousAt (q1 F Fd gam gam') u)
  (Hq2 : ∀ u ∈ Icc a b, ContinuousAt (q2 F Fd gam gam') u)

/-- ORACLE: spectral-theory/CArgPathInt.v : Hintq.
    The integrand is `q1 + i q2` (definitionally). -/
theorem Hintq (u : ℝ) (_hu : u ∈ Icc a b) :
    Fd (gam u) * (F (gam u))⁻¹ * gam' u = ⟨q1 F Fd gam gam' u, q2 F Fd gam gam' u⟩ :=
  Complex.ext rfl rfl

include Hq1 Hq2 in
/-- ORACLE: spectral-theory/CArgPathInt.v : path_logderiv_int.
    `∫_γ Fd/F = (Lgfun b − Lgfun a) + i (phfun b − phfun a)`. -/
theorem path_logderiv_int (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) :
    pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b
      = ⟨Lgfun F Fd gam gam' Hab b - Lgfun F Fd gam gam' Hab a,
         phfun F Fd gam gam' Hab b - phfun F Fd gam gam' Hab a⟩ :=
  path_polar_lift_phase F Fd gam gam' _ _ a b Hab (HLd F Fd gam gam' Hab Hq1)
    (Hpd F Fd gam gam' Hab Hq2) Hf

include Hq1 Hq2 Hne Hg HF in
/-- ORACLE: spectral-theory/CArgPathInt.v : Cmod_along. `‖F(γ u)‖ = e^{Lgfun u}`. -/
theorem Cmod_along (u : ℝ) (hu : u ∈ Icc a b) :
    ‖F (gam u)‖ = Real.exp (Lgfun F Fd gam gam' Hab u) := by
  obtain ⟨HR, HI⟩ := path_arg F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF u hu
  exact Cmod_of_polar _ _ _ (Real.exp_pos _) HR HI

include Hab Hq1 Hq2 Hne Hg HF in
/-- ORACLE: spectral-theory/CArgPathInt.v : path_logderiv_mod.
    `Re ∫_γ Fd/F = log ‖F(γ b)‖ − log ‖F(γ a)‖` — proved, not assumed. -/
theorem path_logderiv_mod (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) :
    (pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b).re
      = Real.log ‖F (gam b)‖ - Real.log ‖F (gam a)‖ := by
  rw [path_logderiv_int F Fd gam gam' Hab Hq1 Hq2 Hf,
    Cmod_along F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 b ⟨Hab, le_rfl⟩,
    Cmod_along F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 a ⟨le_rfl, Hab⟩,
    Real.log_exp, Real.log_exp]

include Hq1 Hq2 in
/-- ORACLE: spectral-theory/CArgPathInt.v : path_logderiv_phase.
    `Im ∫_γ Fd/F = phfun b − argseed (F(γ a))`. -/
theorem path_logderiv_phase (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) :
    (pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b).im
      = phfun F Fd gam gam' Hab b - argseed (F (gam a)) := by
  rw [path_logderiv_int F Fd gam gam' Hab Hq1 Hq2 Hf, phfun_a]

include Hq1 Hq2 Hne in
/-- The phase part with mathlib's principal argument: `phfun b − arg (F(γ a))`. -/
theorem path_logderiv_phase_arg
    (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) :
    (pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b).im
      = phfun F Fd gam gam' Hab b - arg (F (gam a)) := by
  rw [path_logderiv_phase F Fd gam gam' Hab Hq1 Hq2 Hf,
    argseed_eq_arg _ (Fa_ne0 F gam Hab Hne)]

include Hq1 Hq2 Hne Hg HF in
/-- ORACLE: spectral-theory/CArgPathInt.v : path_logderiv_closed.
    On a closed path the modulus part cancels: `∫_γ Fd/F = i (phfun b − argseed (F(γ a)))`. -/
theorem path_logderiv_closed (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u)
    (Hcl : gam b = gam a) :
    pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b
      = ⟨0, phfun F Fd gam gam' Hab b - argseed (F (gam a))⟩ := by
  apply Complex.ext
  · rw [path_logderiv_mod F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hf, Hcl, sub_self]
  · exact path_logderiv_phase F Fd gam gam' Hab Hq1 Hq2 Hf

include Hab Hq1 Hq2 Hne Hg HF in
/-- Beyond Rocq: on a closed path the log-derivative integral is `2π i n` for an integer `n`
    (the turning `phfun b − phfun a` is a whole number of turns). -/
theorem path_logderiv_closed_int
    (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) (Hcl : gam b = gam a) :
    ∃ n : ℤ, pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b = 2 * Real.pi * n * I := by
  have hb := phfun_coe_angle F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF b ⟨Hab, le_rfl⟩
  have ha := phfun_coe_angle F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF a ⟨le_rfl, Hab⟩
  rw [Hcl, ← ha, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hb
  obtain ⟨n, hn⟩ := hb
  refine ⟨n, ?_⟩
  rw [path_logderiv_closed F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hf Hcl,
    ← phfun_a F Fd gam gam' Hab, hn]
  apply Complex.ext <;> simp

end ArgPathInt

end TDLean.Spectral.CArgPathInt
