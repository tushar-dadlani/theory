/-
  TDLean.Spectral.MellinCoV

  ORACLE: spectral-theory/MellinCoV.v

  WHAT IS PROVED. All 12 Rocq lemmas/theorems and the definition `rk`. The decreasing
  substitution `t = 1/u`:
      `∫₁^B f(1/u) / u² du = ∫_{1/B}^1 f`    (`cov_recip`, `f` continuous on `[1/B, 1]`),
  and its application to the `k`-th reciprocal θ-term
      `rk s k u = e^{−π(k+1)²/u} u^{−s/2−1}`    (clamped at `u = 1`):
  `∫₁^B rk = ∫_{1/B}^1 t^{s/2−1} e^{−π(k+1)² t} dt` (`rk_pint_eq`), hence
  `∫₁^∞ rk s k = gnear (s/2) (π(k+1)²)` (`recip_eq_gnear`).

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt`, `continuity_pt` is `ContinuousAt`,
  `Riemann_integrable` is `IntervalIntegrable`, `RiemannInt` is `∫ x in a..b`, `Rpower` is
  `rpow` (all bases here positive), `PI * INR (S k) ^ 2` is `π * (k + 1) ^ 2`. The Riemann
  witnesses `prL`, `prR` are dropped. Rocq proves `cov_recip` by FTC on both sides; here it is
  mathlib's `intervalIntegral.integral_comp_mul_deriv''` with `g = (·)⁻¹` (no monotonicity is
  needed, so the "decreasing" obstacle of the Rocq header does not arise). `gnear` has no
  proof arguments (`GammaReal`); `recip_eq_gnear` keeps `Hs2`, `Hc` as hypotheses.

  BEYOND ROCQ. `recip_eq_gnear_Ioi`: `rk s k` is Lebesgue integrable on `(1, ∞)` and
  `∫_{(1,∞)} rk s k = gnear (s/2) (π(k+1)²)`.

  FINDINGS. All true as stated, none vacuous. `rk_pint_eq` does not need `0 < s` (the
  integrand is continuous on `(0, ∞)` for every `s`); `recip_eq_gnear` needs `Hc` only as
  `0 ≤ π(k+1)²`, which always holds. `recip_deriv` holds for every `u ≠ 0`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.RiemannPsiCont
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace TDLean.Spectral.MellinCoV

open Real Filter Topology MeasureTheory Set Interval
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff)
open TDLean.Spectral.ImproperCv0 (ImproperCv0_iff rint01 rint01_of_mem)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id cont_clamp)
open TDLean.Spectral.JacobiTheta (theta_term theta_term_pos)
open TDLean.Spectral.GammaReal (gnk cont_gnk gnear gnear_spec)

/-! ## The reciprocal substitution -/

/-- ORACLE: spectral-theory/MellinCoV.v : recip_deriv. `(1/x)' = −1/u²` at `u > 0`. -/
theorem recip_deriv (u : ℝ) (hu : 0 < u) : HasDerivAt (fun x : ℝ => x⁻¹) (-(u * u)⁻¹) u := by
  have := hasDerivAt_inv hu.ne'
  rwa [← sq]

/-- ORACLE: spectral-theory/MellinCoV.v : cont_recip_integrand. -/
theorem cont_recip_integrand (f : ℝ → ℝ) (u : ℝ) (hu : 0 < u) (hcf : ContinuousAt f u⁻¹) :
    ContinuousAt (fun u => f u⁻¹ * (u * u)⁻¹) u :=
  (hcf.comp (continuousAt_inv₀ hu.ne')).mul
    ((continuousAt_id.mul continuousAt_id).inv₀ (mul_pos hu hu).ne')

/-- ORACLE: spectral-theory/MellinCoV.v : cov_recip.
`∫₁^B f(1/u)/u² du = ∫_{1/B}^1 f` for `B ≥ 1`, `f` continuous on `[1/B, 1]`. -/
theorem cov_recip (f : ℝ → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hcf : ∀ x, B⁻¹ ≤ x → x ≤ 1 → ContinuousAt f x) :
    ∫ u in (1 : ℝ)..B, f u⁻¹ * (u * u)⁻¹ = ∫ x in B⁻¹..1, f x := by
  have hpos : ∀ x ∈ [[(1 : ℝ), B]], 0 < x := fun x hx => by
    rw [uIcc_of_le hB] at hx; linarith [hx.1]
  have hmem : ∀ x ∈ [[(1 : ℝ), B]], B⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ 1 := fun x hx => by
    rw [uIcc_of_le hB] at hx
    exact ⟨inv_anti₀ (by linarith [hx.1]) hx.2, inv_le_one_of_one_le₀ hx.1⟩
  have key := intervalIntegral.integral_comp_mul_deriv'' (a := 1) (b := B) (f := fun x => x⁻¹)
    (f' := fun x => -(x * x)⁻¹) (g := f)
    (fun x hx => (continuousAt_inv₀ (hpos x hx).ne').continuousWithinAt)
    (fun x hx => (recip_deriv x (hpos x (Ioo_subset_Icc_self hx))).hasDerivWithinAt)
    (fun x hx => ((continuousAt_id.mul continuousAt_id).inv₀
      (mul_pos (hpos x hx) (hpos x hx)).ne').neg.continuousWithinAt)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hcf _ (hmem x hx).1 (hmem x hx).2).continuousWithinAt)
  simp only [Function.comp_def, inv_one, mul_neg, intervalIntegral.integral_neg] at key
  rw [intervalIntegral.integral_symm 1 B⁻¹, ← key, neg_neg]

/-! ## The `k`-th reciprocal θ-term -/

/-- ORACLE: spectral-theory/MellinCoV.v : Rpower_inv_base. `(1/u)^a = u^{−a}` for `u > 0`. -/
theorem Rpower_inv_base (u a : ℝ) (hu : 0 < u) : u⁻¹ ^ a = u ^ (-a) := by
  rw [inv_rpow hu.le, rpow_neg hu.le]

/-- ORACLE: spectral-theory/MellinCoV.v : rk.
`e^{−π(k+1)²/w} · w^{−s/2−1}` at `w = max 1 u`. -/
noncomputable def rk (s : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  theta_term (clamp u)⁻¹ k * clamp u ^ (-(s / 2) - 1)

/-- ORACLE: spectral-theory/MellinCoV.v : cont_theta_term_recip. -/
theorem cont_theta_term_recip (k : ℕ) (w : ℝ) (hw : 0 < w) :
    ContinuousAt (fun w : ℝ => theta_term w⁻¹ k) w :=
  (RiemannPsiCont.cont_theta_term k).continuousAt.comp (continuousAt_inv₀ hw.ne')

/-- ORACLE: spectral-theory/MellinCoV.v : cont_rk. -/
theorem cont_rk (s : ℝ) (k : ℕ) : Continuous (rk s k) :=
  ((RiemannPsiCont.cont_theta_term k).comp (cont_clamp.inv₀ fun u => (clamp_pos u).ne')).mul
    (MellinElem.cont_eker (-(s / 2) - 1))

/-- ORACLE: spectral-theory/MellinCoV.v : rk_int. -/
theorem rk_int (s : ℝ) (k : ℕ) (x y : ℝ) : IntervalIntegrable (rk s k) volume x y :=
  (cont_rk s k).intervalIntegrable x y

/-- ORACLE: spectral-theory/MellinCoV.v : rk_nonneg. -/
theorem rk_nonneg (s : ℝ) (k : ℕ) (u : ℝ) : 0 ≤ rk s k u :=
  mul_nonneg (theta_term_pos _ k).le (rpow_nonneg (clamp_pos u).le _)

/-- ORACLE: spectral-theory/MellinCoV.v : rk_key. `(1/u)^{a−1} / u² = u^{−a−1}`. -/
theorem rk_key (u a : ℝ) (hu : 0 < u) : u⁻¹ ^ (a - 1) * (u * u)⁻¹ = u ^ (-a - 1) := by
  rw [Rpower_inv_base u _ hu, ← sq, ← rpow_natCast, ← rpow_neg hu.le, ← rpow_add hu]
  congr 1; push_cast; ring

/-- ORACLE: spectral-theory/MellinCoV.v : rk_eq_pt.
`rk s k u = gnk (s/2) (π(k+1)²) (1/u) / u²` for `u ≥ 1`. -/
theorem rk_eq_pt (s : ℝ) (k : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    rk s k u = gnk (s / 2) (π * ((k : ℝ) + 1) ^ 2) u⁻¹ * (u * u)⁻¹ := by
  rw [rk, gnk, clamp_id u hu, theta_term, ← rk_key u (s / 2) (by linarith)]
  ring

/-- ORACLE: spectral-theory/MellinCoV.v : rk_pint_eq.
`∫₁^B rk s k = ∫_{1/B}^1 gnk (s/2) (π(k+1)²)` (`0 < s` is not needed). -/
theorem rk_pint_eq (s : ℝ) (k : ℕ) (B : ℝ) (hB : 1 ≤ B) (_hs : 0 < s) :
    ∫ u in (1 : ℝ)..B, rk s k u = rint01 (gnk (s / 2) (π * ((k : ℝ) + 1) ^ 2)) B⁻¹ := by
  have hB0 : 0 < B⁻¹ := inv_pos.2 (by linarith)
  rw [rint01_of_mem _ hB0 (inv_le_one_of_one_le₀ hB),
    ← cov_recip _ B hB fun x hx _ => cont_gnk _ _ x (hB0.trans_le hx)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hB] at hu
  exact rk_eq_pt s k u hu.1

/-- `∫₁^A rk s k → gnear (s/2) (π(k+1)²)` as `A → ∞` (limit form, every `s > 0`). -/
theorem tendsto_rk (s : ℝ) (k : ℕ) (hs : 0 < s) :
    Tendsto (fun A => ∫ u in (1 : ℝ)..A, rk s k u) atTop
      (𝓝 (gnear (s / 2) (π * ((k : ℝ) + 1) ^ 2))) := by
  have h0 := (ImproperCv0_iff _ _).1 (gnear_spec (s / 2) (π * ((k : ℝ) + 1) ^ 2)
    (by linarith) (by positivity))
  refine (h0.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  rw [Function.comp_apply, rk_pint_eq s k A hA hs,
    rint01_of_mem _ (inv_pos.2 (by linarith)) (inv_le_one_of_one_le₀ hA)]

/-- ORACLE: spectral-theory/MellinCoV.v : recip_eq_gnear.
**`∫₁^∞ rk s k = gnear (s/2) (π(k+1)²)`**, the Gamma near-piece `∫₀¹ t^{s/2−1} e^{−π(k+1)²t}`. -/
theorem recip_eq_gnear (s : ℝ) (k : ℕ) (Hs2 : 0 < s / 2) (_Hc : 0 < π * ((k : ℝ) + 1) ^ 2) :
    ImproperCv1 (rk s k) (gnear (s / 2) (π * ((k : ℝ) + 1) ^ 2)) :=
  (ImproperCv1_iff _ _).2 (tendsto_rk s k (by linarith))

/-- Lebesgue form: `rk s k ∈ L¹(1, ∞)` and `∫_{(1,∞)} rk s k = gnear (s/2) (π(k+1)²)`. -/
theorem recip_eq_gnear_Ioi (s : ℝ) (k : ℕ) (hs : 0 < s) :
    IntegrableOn (rk s k) (Ioi 1) ∧
      ∫ u in Ioi (1 : ℝ), rk s k u = gnear (s / 2) (π * ((k : ℝ) + 1) ^ 2) :=
  (ImproperCv1.ImproperCv1_iff_integral_Ioi (rk_int s k) (fun u _ => rk_nonneg s k u) _).1
    (recip_eq_gnear s k (by linarith) (by positivity))

end TDLean.Spectral.MellinCoV
