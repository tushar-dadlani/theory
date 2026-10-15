/-
  TDLean.Spectral.NewmanGLeft

  ORACLE: spectral-theory/NewmanGLeft.v

  WHAT IS PROVED. All four Rocq results. With `cexpzt z T = e^{zT}` (`CExpKernel`) and the
  Newman kernel `K_R z = 1/z + z/R²` (`CNewmanKernel.newman_kernel`):
  * `gleft_decay`: if `‖g_z‖ ≤ M`, `‖z‖ = R > 0`, `Re z ≤ −δ`, `T ≥ 0`, then
    `‖g_z e^{zT} K_R(z)‖ ≤ (2M/R) e^{−δT}`;
  * `Cnorm2_arc`: `normSq (arc R u) = R²`;
  * `gleft_arc_decay`: on a sub-arc `[a, b]` of the circle `‖z‖ = R` where `Re z ≤ −δ` and
    `‖g‖ ≤ M`, `‖∫_a^b g(z) e^{zT} K_R(z) dz‖ ≤ 2 (2M/R e^{−δT} R)(b − a)`;
  * `exp_le` (monotonicity of `exp`).

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`, `Cnorm2` is `Complex.normSq`, `Cmul` is `*`,
  `arc R = circleMap 0 R`, `arc' R = deriv (circleMap 0 R)` (`CPathIntegral`), and
  `pathint (arc R) (arc' R) f a b` is `∫ u in a..b, f (circleMap 0 R u) * deriv … u`
  (`CPathIntegral.pathint_eq`). `gleft_arc_decay` is stated on the interval integral (no
  continuity hypothesis needed); `gleft_arc_decay_pathint` is the literal Rocq form on
  `pathint` with the Rocq continuity witness.

  BEYOND ROCQ.
  * `gleft_arc_decay_sharp`: the bound without the Re/Im factor `2`: `2M e^{−δT}(b − a)`.
  * **`tendsto_gleft_arc`**: the sub-arc integral, written as the repository's
    `TDLean.Newman.arcIntegralOn (g · e^{zT} · newmanKernel R) R a b`, tends to `0` as
    `T → ∞` — the conclusion the Rocq footer describes in words ("→ 0 as T → ∞") but does not
    state. (Compare `TDLean.Newman.tendsto_arcIntegralOn_g_zero`, proved by dominated
    convergence under `cos < 0` on the open arc; here a uniform rate `e^{−δT}`.)

  FINDINGS. All true. The hypothesis `0 < δ` of `gleft_decay` and `gleft_arc_decay` is
  unnecessary (`Re z ≤ −δ` and `T ≥ 0` already give `Re z · T ≤ −δT`); it is kept in the
  Rocq-named statements and dropped in `gleft_decay'`. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CExpKernel
import TDLean.Spectral.CNewmanKernel
import TDLean.Spectral.CSegInt
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.NewmanArcML
import TDLean.Newman.Split

namespace TDLean.Spectral.NewmanGLeft

open Complex Real Filter Topology
open TDLean.Spectral.CExpKernel (cexpzt Cmod_cexpzt)
open TDLean.Spectral.CNewmanKernel (newman_kernel Cmod_newman_kernel newman_kernel_eq)
open TDLean.Spectral.CPathIntegral (pathint pathint_eq arc arc' arc_eq_circleMap
  arc'_eq_deriv_circleMap)

/-- ORACLE: spectral-theory/NewmanGLeft.v : exp_le. -/
theorem exp_le (a b : ℝ) (hab : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 hab

/-- `gleft_decay` without `0 < δ`. -/
theorem gleft_decay' (gz z : ℂ) (delta M T R : ℝ) (HT : 0 ≤ T) (Hz : z.re ≤ -delta)
    (HM : ‖gz‖ ≤ M) (HR : 0 < R) (Hcirc : Complex.normSq z = R * R) :
    ‖gz * (cexpzt z T * newman_kernel R z)‖ ≤ 2 * M / R * Real.exp (-delta * T) := by
  have HMnn : 0 ≤ M := (norm_nonneg _).trans HM
  have hnz : ‖z‖ = R := (CNewmanKernel.normSq_eq_iff_norm_eq HR z).1 Hcirc
  have HReR : |z.re| ≤ R := hnz ▸ Complex.abs_re_le_norm z
  rw [norm_mul, norm_mul, Cmod_cexpzt, Cmod_newman_kernel R z HR Hcirc]
  have he : Real.exp (z.re * T) ≤ Real.exp (-delta * T) :=
    exp_le _ _ (mul_le_mul_of_nonneg_right Hz HT)
  have hk : 2 * |z.re| / (R * R) ≤ 2 / R := by
    rw [div_le_div_iff₀ (by positivity) HR]; nlinarith
  calc ‖gz‖ * (Real.exp (z.re * T) * (2 * |z.re| / (R * R)))
      ≤ M * (Real.exp (-delta * T) * (2 / R)) := by gcongr
    _ = 2 * M / R * Real.exp (-delta * T) := by ring

/-- ORACLE: spectral-theory/NewmanGLeft.v : gleft_decay.
`‖g_z e^{zT} K_R(z)‖ ≤ (2M/R) e^{−δT}` when `‖g_z‖ ≤ M`, `normSq z = R²`, `Re z ≤ −δ`, `T ≥ 0`.
(`0 < δ` is unused: `gleft_decay'`.) -/
theorem gleft_decay (gz z : ℂ) (delta M T R : ℝ) (_Hd : 0 < delta) (HT : 0 ≤ T)
    (Hz : z.re ≤ -delta) (HM : ‖gz‖ ≤ M) (HR : 0 < R) (Hcirc : Complex.normSq z = R * R) :
    ‖gz * (cexpzt z T * newman_kernel R z)‖ ≤ 2 * M / R * Real.exp (-delta * T) :=
  gleft_decay' gz z delta M T R HT Hz HM HR Hcirc

/-- ORACLE: spectral-theory/NewmanGLeft.v : Cnorm2_arc. `normSq (arc R u) = R²`. -/
theorem Cnorm2_arc (R u : ℝ) : Complex.normSq (circleMap 0 R u) = R * R := by
  rw [← Complex.sq_norm, norm_circleMap_zero, sq_abs, sq]

/-- The sub-arc bound without the Rocq factor `2`: `2M e^{−δT} (b − a)`. -/
theorem gleft_arc_decay_sharp (g : ℂ → ℂ) (R delta M T a b : ℝ) (HR : 0 < R) (HT : 0 ≤ T)
    (Hab : a ≤ b) (HRez : ∀ u, a ≤ u → u ≤ b → (circleMap 0 R u).re ≤ -delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (circleMap 0 R u)‖ ≤ M) :
    ‖∫ u in a..b, g (circleMap 0 R u) * (cexpzt (circleMap 0 R u) T
        * newman_kernel R (circleMap 0 R u)) * deriv (circleMap 0 R) u‖
      ≤ 2 * M * Real.exp (-delta * T) * (b - a) := by
  have h := NewmanArcML.arc_ML_sharp (fun z => g z * (cexpzt z T * newman_kernel R z)) R a b
    (2 * M / R * Real.exp (-delta * T)) HR.le Hab fun u h1 h2 =>
      gleft_decay' _ _ delta M T R HT (HRez u h1 h2) (HgM u h1 h2) HR (Cnorm2_arc R u)
  calc _ ≤ _ := h
    _ = 2 * M * Real.exp (-delta * T) * (b - a) := by field_simp

/-- ORACLE: spectral-theory/NewmanGLeft.v : gleft_arc_decay.
On a sub-arc `[a, b]` of `‖z‖ = R` with `Re z ≤ −δ` and `‖g‖ ≤ M`:
`‖∫_a^b g(z) e^{zT} K_R(z) dz‖ ≤ 2 (2M/R e^{−δT} R)(b − a)`. -/
theorem gleft_arc_decay (g : ℂ → ℂ) (R delta M T a b : ℝ) (HR : 0 < R) (_Hd : 0 < delta)
    (HT : 0 ≤ T) (Hab : a ≤ b) (HRez : ∀ u, a ≤ u → u ≤ b → (circleMap 0 R u).re ≤ -delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (circleMap 0 R u)‖ ≤ M) :
    ‖∫ u in a..b, g (circleMap 0 R u) * (cexpzt (circleMap 0 R u) T
        * newman_kernel R (circleMap 0 R u)) * deriv (circleMap 0 R) u‖
      ≤ 2 * (2 * M / R * Real.exp (-delta * T) * R) * (b - a) :=
  NewmanArcML.arc_ML (fun z => g z * (cexpzt z T * newman_kernel R z)) R a b
    (2 * M / R * Real.exp (-delta * T)) HR.le Hab fun u h1 h2 =>
      gleft_decay' _ _ delta M T R HT (HRez u h1 h2) (HgM u h1 h2) HR (Cnorm2_arc R u)

/-- `gleft_arc_decay`, literally on the Rocq `pathint (arc R) (arc' R)` with the Rocq
continuity witness. -/
theorem gleft_arc_decay_pathint (g : ℂ → ℂ) (R delta M T a b : ℝ)
    (Hf : Continuous fun u => g (arc R u) * (cexpzt (arc R u) T
        * newman_kernel R (arc R u)) * arc' R u)
    (HR : 0 < R) (Hd : 0 < delta) (HT : 0 ≤ T) (Hab : a ≤ b)
    (HRez : ∀ u, a ≤ u → u ≤ b → (arc R u).re ≤ -delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (arc R u)‖ ≤ M) :
    ‖pathint (arc R) (arc' R) (fun z => g z * (cexpzt z T * newman_kernel R z)) a b‖
      ≤ 2 * (2 * M / R * Real.exp (-delta * T) * R) * (b - a) := by
  rw [pathint_eq ((CIntegral2.Ccont_iff _).2 Hf), arc_eq_circleMap, arc'_eq_deriv_circleMap]
  rw [arc_eq_circleMap] at HRez HgM
  exact gleft_arc_decay g R delta M T a b HR Hd HT Hab HRez HgM

/-- **The away-from-axis `g`-left piece vanishes as `T → ∞`**, uniformly at rate `e^{−δT}`:
`TDLean.Newman.arcIntegralOn (g · e^{zT} · K_R) R a b → 0` (any `δ > 0`). -/
theorem tendsto_gleft_arc (g : ℂ → ℂ) (R delta M a b : ℝ) (HR : 0 < R) (Hd : 0 < delta)
    (Hab : a ≤ b) (HRez : ∀ u, a ≤ u → u ≤ b → (circleMap 0 R u).re ≤ -delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (circleMap 0 R u)‖ ≤ M) :
    Tendsto (fun T : ℝ => TDLean.Newman.arcIntegralOn
      (fun z => g z * Complex.exp (z * (T : ℂ)) * TDLean.Newman.newmanKernel R z) R a b)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun T : ℝ => 2 * M * Real.exp (-delta * T) * (b - a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-delta * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).2 tendsto_id)
    simpa using (h1.const_mul (2 * M)).mul_const (b - a)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with T hT
  have h := gleft_arc_decay_sharp g R delta M T a b HR hT Hab HRez HgM
  refine le_of_eq_of_le ?_ h
  rw [TDLean.Newman.arcIntegralOn]
  congr 2
  funext u
  rw [newman_kernel_eq, cexpzt]
  ring

end TDLean.Spectral.NewmanGLeft
