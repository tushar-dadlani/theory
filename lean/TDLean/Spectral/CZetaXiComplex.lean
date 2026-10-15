/-
  TDLean.Spectral.CZetaXiComplex

  ORACLE: spectral-theory/CZetaXiComplex.v

  WHAT THE ROCQ FILE PROVES. With `RHSz z = ½ z (z − 1) · Cpw π (−z/2) · GammaC (z/2) · zF z`
  (`prefac`, `archexp`, `halfz`, `mhalfz` are the affine/elementary pieces):
  * holomorphy: `archexp_holo` (everywhere), `prefac_holo` (everywhere), `gammahalf_holo`
    (`Re z > 0`), `RHSz_holo`, `Dz_holo` (`Re z > 1`), `Fsh_holo`, `Fsh_ptcont` (`Re z > 0`,
    for the shift `Fsh z = Dz (z + 1)`, `Dz = XiC − RHSz`);
  * `Fsh_ray`: `Fsh s = 0` for real `s > 0` (from `ZetaXiLink.XiC_is_completed_zeta`);
  * `XiC_completed_complex`: `XiC z = RHSz z` for every `Re z > 1` (by `CWalk.reach`).
  All 9 results are ported with the same statements (`is_Cderiv` as `HasDerivAt`, `Cmod` as
  the norm, `mkC s 0` as `⟨s, 0⟩`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `RHSz_eq`: `RHSz z = z (z − 1)/2 · π^{−z/2} Γ(z/2) ζ(z)` with mathlib's `cpow` and
    `Complex.Gamma` and the repository's `TDLean.Zeta.zetaCont`, on `Re z > 0`, `z ≠ 1`.
  * `XiC_eq_RHSz`: `XiC z = RHSz z` on all of `{Re z > 0} \ {1}`, not only `Re z > 1`; it is
    `TDLean.FE.completedZeta_eq_zetaCont` (`Λ = π^{−s/2}Γ(s/2)ζ(s)` in the strip) plus
    `XiC = z(z − 1)/2 · Λ` (`RiemannXiEntire.XiC_eq_completedZeta`). So `Dz = 0` there
    (`Dz_eq_zero`) and the identity-theorem walk is not needed.

  FINDINGS. All true, none vacuous; the Rocq proof is the identity theorem along the ray.
  The domain `Re z > 1` is conservative: the identity holds on `{Re z > 0} \ {1}`. It fails
  at `z = 1` (`RHSz 1 = 0`, `XiC 1 = ½`: `RHSz_one`), the removable singularity of
  `(z − 1)ζ(z)` not being filled in by `zF 1 = 0`; and for `Re z < 0` (`RHSz = 0` since `zF`
  and the `Re ≤ 0` branch vanish, while `XiC ≠ 0` off the strip: `RHSz_ne_XiC_of_re_neg`).
  Nothing here locates a zero of ζ.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CPower
import TDLean.Spectral.GammaC
import TDLean.Spectral.GammaCFE
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaXiLink
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.CZeta
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.GammaReal
import TDLean.Spectral.CWalk
import TDLean.FE.Transfer

namespace TDLean.Spectral.CZetaXiComplex

open Complex
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma hasDerivAt_GammaC)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.ZetaFn (zF inDom)

/-! ## The pieces -/

/-- ORACLE (definition): spectral-theory/CZetaXiComplex.v : halfz. `z/2` (affine form). -/
noncomputable def halfz (z : ℂ) : ℂ := ((2⁻¹ : ℝ) : ℂ) * z + 0

/-- ORACLE (definition): spectral-theory/CZetaXiComplex.v : mhalfz. `−z/2` (affine form). -/
noncomputable def mhalfz (z : ℂ) : ℂ := ((-2⁻¹ : ℝ) : ℂ) * z + 0

/-- ORACLE (definition): spectral-theory/CZetaXiComplex.v : archexp. `π^{−z/2}`. -/
noncomputable def archexp (z : ℂ) : ℂ := Cpw Real.pi (mhalfz z)

/-- ORACLE (definition): spectral-theory/CZetaXiComplex.v : prefac. `½ z (z − 1)`. -/
noncomputable def prefac (z : ℂ) : ℂ := ((2⁻¹ : ℝ) : ℂ) * (z * (z - 1))

/-- ORACLE (definition): spectral-theory/CZetaXiComplex.v : RHSz.
`½ z (z − 1) · π^{−z/2} · GammaC (z/2) · zF z`. -/
noncomputable def RHSz (z : ℂ) : ℂ := prefac z * (archexp z * GammaC (halfz z)) * zF z

/-- ORACLE (definition): spectral-theory/CZetaXiComplex.v : Dz. `XiC − RHSz`. -/
noncomputable def Dz (z : ℂ) : ℂ := XiC z - RHSz z

/-- ORACLE (definition): spectral-theory/CZetaXiComplex.v : Fsh. `Dz (1·z + 1)`. -/
noncomputable def Fsh (z : ℂ) : ℂ := Dz (1 * z + 1)

theorem halfz_eq (z : ℂ) : halfz z = z / 2 := by unfold halfz; push_cast; ring

theorem mhalfz_eq (z : ℂ) : mhalfz z = -z / 2 := by unfold mhalfz; push_cast; ring

/-- `archexp z = π^{−z/2}` (mathlib's `cpow`). -/
theorem archexp_eq (z : ℂ) : archexp z = ((Real.pi : ℝ) : ℂ) ^ (-z / 2) := by
  rw [archexp, Cpw_eq_cpow Real.pi_pos, mhalfz_eq]

theorem prefac_eq (z : ℂ) : prefac z = z * (z - 1) / 2 := by unfold prefac; push_cast; ring

/-! ## Holomorphy -/

/-- ORACLE: spectral-theory/CZetaXiComplex.v : archexp_holo. `π^{−z/2}` is entire. -/
theorem archexp_holo (z : ℂ) : ∃ d, HasDerivAt archexp d z := by
  have h : archexp = fun w => Complex.exp (mhalfz w * (TDLean.Spectral.CoqReals.ln Real.pi : ℂ)) :=
    funext fun w => CPower.Cpw_eq_exp _ _
  rw [h]
  exact ⟨_, (by unfold mhalfz; fun_prop : DifferentiableAt ℂ _ z).hasDerivAt⟩

/-- ORACLE: spectral-theory/CZetaXiComplex.v : prefac_holo. `½ z (z − 1)` is entire. -/
theorem prefac_holo (z : ℂ) : ∃ d, HasDerivAt prefac d z :=
  ⟨_, (by unfold prefac; fun_prop : DifferentiableAt ℂ prefac z).hasDerivAt⟩

/-- ORACLE: spectral-theory/CZetaXiComplex.v : gammahalf_holo.
`w ↦ GammaC (w/2)` is complex differentiable at every `Re z > 0`. -/
theorem gammahalf_holo (z : ℂ) (Hz : 0 < z.re) :
    ∃ d, HasDerivAt (fun w => GammaC (halfz w)) d z := by
  have hh : HasDerivAt halfz ((2⁻¹ : ℝ) : ℂ) z := by
    have := ((hasDerivAt_id' z).const_mul ((2⁻¹ : ℝ) : ℂ)).add_const 0
    simpa only [mul_one] using this
  have hre : 0 < (halfz z).re := by rw [halfz_eq]; simp; linarith
  exact ⟨_, (hasDerivAt_GammaC _ hre).comp z hh⟩

/-- Holomorphy of `RHSz` on the whole zeta domain `Re z > 0`, `z ≠ 1`. -/
theorem RHSz_holo_inDom (z : ℂ) (Hz : inDom z) : ∃ d, HasDerivAt RHSz d z := by
  obtain ⟨d1, h1⟩ := prefac_holo z
  obtain ⟨d2, h2⟩ := archexp_holo z
  obtain ⟨d3, h3⟩ := gammahalf_holo z Hz.1
  exact ⟨_, (h1.mul (h2.mul h3)).mul (ZetaFn.zF_hasDerivAt Hz)⟩

theorem inDom_of_one_lt (z : ℂ) (Hz : 1 < z.re) : inDom z := by
  refine ⟨by linarith, fun h => ?_⟩
  have := congrArg Complex.re h
  simp at this; linarith

/-- ORACLE: spectral-theory/CZetaXiComplex.v : RHSz_holo. `RHSz` is holomorphic on `Re z > 1`
(true on `Re z > 0`, `z ≠ 1`: `RHSz_holo_inDom`). -/
theorem RHSz_holo (z : ℂ) (Hz : 1 < z.re) : ∃ d, HasDerivAt RHSz d z :=
  RHSz_holo_inDom z (inDom_of_one_lt z Hz)

/-- ORACLE: spectral-theory/CZetaXiComplex.v : Dz_holo. `Dz` is holomorphic on `Re z > 1`. -/
theorem Dz_holo (z : ℂ) (Hz : 1 < z.re) : ∃ d, HasDerivAt Dz d z := by
  obtain ⟨d, h⟩ := RHSz_holo z Hz
  exact ⟨_, (RiemannXiEntire.differentiable_XiC z).hasDerivAt.sub h⟩

/-- ORACLE: spectral-theory/CZetaXiComplex.v : Fsh_holo. `Fsh` is holomorphic on `Re z > 0`. -/
theorem Fsh_holo (z : ℂ) (Hz : 0 < z.re) : ∃ d, HasDerivAt Fsh d z := by
  have hz1 : 1 < (1 * z + 1).re := by simp; linarith
  obtain ⟨d, h⟩ := Dz_holo _ hz1
  have ha : HasDerivAt (fun w : ℂ => 1 * w + 1) 1 z := by
    simpa using (hasDerivAt_id' z).add_const (1 : ℂ)
  exact ⟨_, h.comp z ha⟩

/-- ORACLE: spectral-theory/CZetaXiComplex.v : Fsh_ptcont.
`Fsh` is (ε–δ) continuous at every `Re z > 0`. -/
theorem Fsh_ptcont (z : ℂ) (Hz : 0 < z.re) (e : ℝ) (He : 0 < e) :
    ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖Fsh z' - Fsh z‖ < e := by
  obtain ⟨d, h⟩ := Fsh_holo z Hz
  obtain ⟨del, hdel, H⟩ := Metric.continuousAt_iff.1 h.continuousAt e He
  exact ⟨del, hdel, fun z' hz' => by
    have := H (by rwa [dist_eq_norm]); rwa [dist_eq_norm] at this⟩

/-! ## The identity, on the whole domain `{Re z > 0} \ {1}` (beyond Rocq) -/

/-- **`RHSz` in mathlib's terms**: `RHSz z = z (z − 1)/2 · π^{−z/2} Γ(z/2) ζ(z)` on
`Re z > 0`, `z ≠ 1` (`Complex.Gamma`, `cpow`, `TDLean.Zeta.zetaCont`). -/
theorem RHSz_eq (z : ℂ) (Hz : 0 < z.re) (H1 : z ≠ 1) :
    RHSz z = z * (z - 1) / 2 *
      (((Real.pi : ℝ) : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) * TDLean.Zeta.zetaCont z) := by
  have hdom : inDom z := (ZetaFn.inDom_iff z).2 ⟨Hz, H1⟩
  have hre : 0 < (halfz z).re := by rw [halfz_eq]; simp; linarith
  rw [RHSz, prefac_eq, archexp_eq, GammaC_eq_Gamma _ hre, halfz_eq,
    ZetaFn.zF_eq_zetaCont hdom]
  ring

/-- **`XiC = RHSz` on `{Re z > 0} \ {1}`** (Rocq: only `Re z > 1`). -/
theorem XiC_eq_RHSz (z : ℂ) (Hz : 0 < z.re) (H1 : z ≠ 1) : XiC z = RHSz z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at Hz
  rw [RHSz_eq z Hz H1, RiemannXiEntire.XiC_eq_completedZeta h0 H1,
    TDLean.FE.completedZeta_eq_zetaCont Hz H1]

/-- `Dz = 0` on `{Re z > 0} \ {1}`. -/
theorem Dz_eq_zero (z : ℂ) (Hz : 0 < z.re) (H1 : z ≠ 1) : Dz z = 0 := by
  rw [Dz, XiC_eq_RHSz z Hz H1, sub_self]

/-- At `z = 1` the identity fails: `RHSz 1 = 0` while `XiC 1 = ½`. -/
theorem RHSz_one : RHSz 1 = 0 ∧ XiC 1 = 1 / 2 ∧ XiC 1 ≠ RHSz 1 := by
  have h : RHSz 1 = 0 := by rw [RHSz, prefac_eq]; ring
  refine ⟨h, RiemannXiEntire.XiC_zero_one.2, ?_⟩
  rw [h, RiemannXiEntire.XiC_zero_one.2]; norm_num

/-- Off the half-plane the identity fails too: for `Re z < 0`, `RHSz z = 0 ≠ XiC z`. -/
theorem RHSz_ne_XiC_of_re_neg (z : ℂ) (Hz : z.re < 0) : RHSz z = 0 ∧ XiC z ≠ RHSz z := by
  have hz : zF z = 0 := by
    unfold zF; rw [dif_neg (not_lt.2 Hz.le)]
  have h : RHSz z = 0 := by rw [RHSz, hz, mul_zero]
  refine ⟨h, fun hx => ?_⟩
  rw [h] at hx
  have := (RiemannXiEntire.XiC_zeros_in_strip hx).1
  linarith

/-! ## The Rocq statements -/

/-- ORACLE: spectral-theory/CZetaXiComplex.v : XiC_completed_complex.
`XiC z = ½ z (z − 1) π^{−z/2} GammaC(z/2) zF(z)` for every `Re z > 1`
(true on `{Re z > 0} \ {1}`: `XiC_eq_RHSz`). -/
theorem XiC_completed_complex (z : ℂ) (Hz : 1 < z.re) : XiC z = RHSz z :=
  XiC_eq_RHSz z (by linarith) fun h => by rw [h] at Hz; simp at Hz

/-- ORACLE: spectral-theory/CZetaXiComplex.v : Fsh_ray. `Fsh s = 0` for real `s > 0`. -/
theorem Fsh_ray (s : ℝ) (Hs : 0 < s) : Fsh ⟨s, 0⟩ = 0 := by
  rw [Fsh, Dz, XiC_completed_complex _ (by simp; linarith), sub_self]

/-- The Rocq route, kept: `XiC_completed_complex` from `Fsh_ray` and `CWalk.reach`. -/
theorem XiC_completed_complex_via_reach (z : ℂ) (Hz : 1 < z.re) : XiC z = RHSz z := by
  have h := CWalk.reach Fsh Fsh_ptcont Fsh_holo Fsh_ray (z - 1) (by simp; linarith)
  rw [Fsh, show 1 * (z - 1) + 1 = z by ring, Dz] at h
  exact sub_eq_zero.1 h

/-- With mathlib's `Γ` and `cpow`: `ξ(z) = z (z − 1)/2 · π^{−z/2} Γ(z/2) ζ(z)` on
`{Re z > 0} \ {1}` (`XiC = TDLean.FE.xi`). -/
theorem xi_eq_completed (z : ℂ) (Hz : 0 < z.re) (H1 : z ≠ 1) :
    TDLean.FE.xi z = z * (z - 1) / 2 *
      (((Real.pi : ℝ) : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) * TDLean.Zeta.zetaCont z) := by
  rw [← RiemannXiEntire.XiC_eq_xi, XiC_eq_RHSz z Hz H1, RHSz_eq z Hz H1]

end TDLean.Spectral.CZetaXiComplex
