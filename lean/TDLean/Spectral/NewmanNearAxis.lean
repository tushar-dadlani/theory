/-
  TDLean.Spectral.NewmanNearAxis

  ORACLE: spectral-theory/NewmanNearAxis.v

  WHAT IS PROVED. Both Rocq results. With `cexpzt z T = e^{zT}` (`CExpKernel`) and the Newman
  kernel `K_R z = 1/z + z/R²` (`CNewmanKernel.newman_kernel`):
  * `gleft_nearaxis`: if `‖g_z‖ ≤ M`, `normSq z = R²`, `R > 0`, `Re z ≤ 0`, `|Re z| ≤ δ`,
    `T ≥ 0`, then `‖g_z e^{zT} K_R(z)‖ ≤ 2Mδ/R²`;
  * `gleft_nearaxis_arc`: on a sub-arc `[a, b]` of `‖z‖ = R` where those hold,
    `‖∫_a^b g(z) e^{zT} K_R(z) dz‖ ≤ 2 (2Mδ/R² · R)(b − a)`.

  TRANSCRIPTION. As in `NewmanGLeft`: `Cmod` is `‖·‖`, `Cnorm2` is `Complex.normSq`,
  `arc R = circleMap 0 R`, `arc' R = deriv (circleMap 0 R)`; `gleft_nearaxis_arc` is stated on
  the interval integral (no continuity hypothesis needed), `gleft_nearaxis_arc_pathint` is the
  literal Rocq form on `pathint` with the Rocq continuity witness.

  BEYOND ROCQ.
  * `gleft_nearaxis_arc_sharp`: without the Re/Im factor `2`, `2Mδ(b − a)/R`.
  * `gleft_nearaxis_arcIntegralOn`: the same bound on the repository's
    `TDLean.Newman.arcIntegralOn (g · e^{zT} · newmanKernel R) R a b`, uniformly in `T ≥ 0`;
    `tendsto_gleft_nearaxis`: hence any family of such pieces with `δ → 0⁺` tends to `0`
    (the "→ 0 as δ → 0" of the Rocq header, which the file does not state).

  FINDINGS. All true. The hypothesis `0 ≤ δ` is unnecessary (it follows from `|Re z| ≤ δ`); it
  is kept in the Rocq-named statements and dropped in `gleft_nearaxis'`. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanGLeft

namespace TDLean.Spectral.NewmanNearAxis

open Complex Real Filter Topology
open TDLean.Spectral.CExpKernel (cexpzt Cmod_cexpzt)
open TDLean.Spectral.CNewmanKernel (newman_kernel Cmod_newman_kernel newman_kernel_eq)
open TDLean.Spectral.CPathIntegral (pathint pathint_eq arc arc' arc_eq_circleMap
  arc'_eq_deriv_circleMap)
open TDLean.Spectral.NewmanGLeft (Cnorm2_arc)

/-- `gleft_nearaxis` without `0 ≤ δ`. -/
theorem gleft_nearaxis' (gz z : ℂ) (delta M T R : ℝ) (HT : 0 ≤ T) (Hz : z.re ≤ 0)
    (Hzd : |z.re| ≤ delta) (HM : ‖gz‖ ≤ M) (HR : 0 < R) (Hcirc : Complex.normSq z = R * R) :
    ‖gz * (cexpzt z T * newman_kernel R z)‖ ≤ 2 * M * delta / (R * R) := by
  have HMnn : 0 ≤ M := (norm_nonneg _).trans HM
  rw [norm_mul, norm_mul, Cmod_cexpzt, Cmod_newman_kernel R z HR Hcirc]
  have he : Real.exp (z.re * T) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg Hz HT)
  have hRR : 0 < R * R := mul_pos HR HR
  have hk : 2 * |z.re| / (R * R) ≤ 2 * delta / (R * R) := by gcongr
  have hk0 : 0 ≤ 2 * |z.re| / (R * R) := by positivity
  calc ‖gz‖ * (Real.exp (z.re * T) * (2 * |z.re| / (R * R)))
      ≤ M * (1 * (2 * delta / (R * R))) := by
        gcongr
    _ = 2 * M * delta / (R * R) := by ring

/-- ORACLE: spectral-theory/NewmanNearAxis.v : gleft_nearaxis.
`‖g_z e^{zT} K_R(z)‖ ≤ 2Mδ/R²` when `‖g_z‖ ≤ M`, `normSq z = R²`, `R > 0`, `Re z ≤ 0`,
`|Re z| ≤ δ`, `T ≥ 0`. (`0 ≤ δ` is unused: `gleft_nearaxis'`.) -/
theorem gleft_nearaxis (gz z : ℂ) (delta M T R : ℝ) (_Hd : 0 ≤ delta) (HT : 0 ≤ T)
    (Hz : z.re ≤ 0) (Hzd : |z.re| ≤ delta) (HM : ‖gz‖ ≤ M) (HR : 0 < R)
    (Hcirc : Complex.normSq z = R * R) :
    ‖gz * (cexpzt z T * newman_kernel R z)‖ ≤ 2 * M * delta / (R * R) :=
  gleft_nearaxis' gz z delta M T R HT Hz Hzd HM HR Hcirc

/-- The sub-arc bound without the Rocq factor `2`: `2Mδ(b − a)/R`. -/
theorem gleft_nearaxis_arc_sharp (g : ℂ → ℂ) (R delta M T a b : ℝ) (HR : 0 < R)
    (HT : 0 ≤ T) (Hab : a ≤ b) (HRe : ∀ u, a ≤ u → u ≤ b → (circleMap 0 R u).re ≤ 0)
    (HRabs : ∀ u, a ≤ u → u ≤ b → |(circleMap 0 R u).re| ≤ delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (circleMap 0 R u)‖ ≤ M) :
    ‖∫ u in a..b, g (circleMap 0 R u) * (cexpzt (circleMap 0 R u) T
        * newman_kernel R (circleMap 0 R u)) * deriv (circleMap 0 R) u‖
      ≤ 2 * M * delta * (b - a) / R := by
  have h := NewmanArcML.arc_ML_sharp (fun z => g z * (cexpzt z T * newman_kernel R z)) R a b
    (2 * M * delta / (R * R)) HR.le Hab fun u h1 h2 =>
      gleft_nearaxis' _ _ delta M T R HT (HRe u h1 h2) (HRabs u h1 h2) (HgM u h1 h2) HR
        (Cnorm2_arc R u)
  calc _ ≤ _ := h
    _ = 2 * M * delta * (b - a) / R := by field_simp

/-- ORACLE: spectral-theory/NewmanNearAxis.v : gleft_nearaxis_arc.
On a sub-arc `[a, b]` of `‖z‖ = R` with `Re z ≤ 0`, `|Re z| ≤ δ` and `‖g‖ ≤ M`:
`‖∫_a^b g(z) e^{zT} K_R(z) dz‖ ≤ 2 (2Mδ/R² · R)(b − a)`. -/
theorem gleft_nearaxis_arc (g : ℂ → ℂ) (R delta M T a b : ℝ) (HR : 0 < R) (_Hd : 0 ≤ delta)
    (HT : 0 ≤ T) (Hab : a ≤ b) (HRe : ∀ u, a ≤ u → u ≤ b → (circleMap 0 R u).re ≤ 0)
    (HRabs : ∀ u, a ≤ u → u ≤ b → |(circleMap 0 R u).re| ≤ delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (circleMap 0 R u)‖ ≤ M) :
    ‖∫ u in a..b, g (circleMap 0 R u) * (cexpzt (circleMap 0 R u) T
        * newman_kernel R (circleMap 0 R u)) * deriv (circleMap 0 R) u‖
      ≤ 2 * (2 * M * delta / (R * R) * R) * (b - a) :=
  NewmanArcML.arc_ML (fun z => g z * (cexpzt z T * newman_kernel R z)) R a b
    (2 * M * delta / (R * R)) HR.le Hab fun u h1 h2 =>
      gleft_nearaxis' _ _ delta M T R HT (HRe u h1 h2) (HRabs u h1 h2) (HgM u h1 h2) HR
        (Cnorm2_arc R u)

/-- `gleft_nearaxis_arc`, literally on the Rocq `pathint (arc R) (arc' R)` with the Rocq
continuity witness. -/
theorem gleft_nearaxis_arc_pathint (g : ℂ → ℂ) (R delta M T a b : ℝ)
    (Hf : Continuous fun u => g (arc R u) * (cexpzt (arc R u) T
        * newman_kernel R (arc R u)) * arc' R u)
    (HR : 0 < R) (Hd : 0 ≤ delta) (HT : 0 ≤ T) (Hab : a ≤ b)
    (HRe : ∀ u, a ≤ u → u ≤ b → (arc R u).re ≤ 0)
    (HRabs : ∀ u, a ≤ u → u ≤ b → |(arc R u).re| ≤ delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (arc R u)‖ ≤ M) :
    ‖pathint (arc R) (arc' R) (fun z => g z * (cexpzt z T * newman_kernel R z)) a b‖
      ≤ 2 * (2 * M * delta / (R * R) * R) * (b - a) := by
  rw [pathint_eq ((CIntegral2.Ccont_iff _).2 Hf), arc_eq_circleMap, arc'_eq_deriv_circleMap]
  rw [arc_eq_circleMap] at HRe HRabs HgM
  exact gleft_nearaxis_arc g R delta M T a b HR Hd HT Hab HRe HRabs HgM

/-- The near-axis bound on the repository's `TDLean.Newman.arcIntegralOn`, uniform in
`T ≥ 0`: `‖∫_a^b g(z) e^{zT} K_R(z) dz‖ ≤ 2Mδ(b − a)/R`. -/
theorem gleft_nearaxis_arcIntegralOn (g : ℂ → ℂ) (R delta M T a b : ℝ) (HR : 0 < R)
    (HT : 0 ≤ T) (Hab : a ≤ b) (HRe : ∀ u, a ≤ u → u ≤ b → (circleMap 0 R u).re ≤ 0)
    (HRabs : ∀ u, a ≤ u → u ≤ b → |(circleMap 0 R u).re| ≤ delta)
    (HgM : ∀ u, a ≤ u → u ≤ b → ‖g (circleMap 0 R u)‖ ≤ M) :
    ‖TDLean.Newman.arcIntegralOn
      (fun z => g z * Complex.exp (z * (T : ℂ)) * TDLean.Newman.newmanKernel R z) R a b‖
      ≤ 2 * M * delta * (b - a) / R := by
  refine le_of_eq_of_le ?_ (gleft_nearaxis_arc_sharp g R delta M T a b HR HT Hab HRe HRabs HgM)
  rw [TDLean.Newman.arcIntegralOn]
  congr 2
  funext u
  rw [newman_kernel_eq, cexpzt]
  ring

/-- **The near-axis pieces vanish as `δ → 0⁺`**: if for each `δ` the sub-arc `[a δ, b δ]`
satisfies the hypotheses, then the integrals tend to `0`, uniformly in `T ≥ 0`. -/
theorem tendsto_gleft_nearaxis (g : ℂ → ℂ) (R M : ℝ) (a b : ℝ → ℝ) (T : ℝ → ℝ)
    (HR : 0 < R) (HT : ∀ d, 0 ≤ T d) (Hab : ∀ d, a d ≤ b d)
    (HL : ∀ d, b d - a d ≤ 2 * Real.pi)
    (HRe : ∀ d u, a d ≤ u → u ≤ b d → (circleMap 0 R u).re ≤ 0)
    (HRabs : ∀ d u, a d ≤ u → u ≤ b d → |(circleMap 0 R u).re| ≤ d)
    (HgM : ∀ d u, a d ≤ u → u ≤ b d → ‖g (circleMap 0 R u)‖ ≤ M) :
    Tendsto (fun d : ℝ => TDLean.Newman.arcIntegralOn
      (fun z => g z * Complex.exp (z * (T d : ℂ)) * TDLean.Newman.newmanKernel R z)
        R (a d) (b d)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun d : ℝ => 2 * M * d * (2 * Real.pi) / R) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun d : ℝ => 2 * M * d * (2 * Real.pi) / R) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun d : ℝ => 2 * M * d * (2 * Real.pi) / R := by fun_prop
      simpa using hc.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with d hd
  have h := gleft_nearaxis_arcIntegralOn g R d M (T d) (a d) (b d) HR (HT d) (Hab d)
    (HRe d) (HRabs d) (HgM d)
  refine h.trans ?_
  have hM : 0 ≤ M := by
    have := HgM d (a d) le_rfl (Hab d)
    exact (norm_nonneg _).trans this
  have hd' : (0 : ℝ) ≤ d := le_of_lt hd
  gcongr
  exact HL d

end TDLean.Spectral.NewmanNearAxis
