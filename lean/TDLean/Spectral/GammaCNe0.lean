/-
  TDLean.Spectral.GammaCNe0

  ORACLE: spectral-theory/GammaCNe0.v

  WHAT THE ROCQ FILE PROVES. In a Section parametrised by `Lf : ℂ → ℂ`, holomorphic on
  `Re z > 0` (`Lf_holo`) and equal to the real `Winf s` on `s > 0` (`Lf_agree`):
  * `Pc z = z e^{γz} e^{Lf z}` is holomorphic on `Re z > 0` (`egz_holo`, `Pc_holo`) and
    `Pc s = Pval s` for real `s > 0` (`Pc_agree`);
  * `Fc = GammaC · Pc − 1` is holomorphic and continuous on `Re z > 0` (`Fc_holo`, `Fc_ptc`)
    and vanishes on the positive real ray (`Fc_ray`, from `GammaReal`'s
    `real_weierstrass: Γ(s) Pval s = 1`), so the identity theorem `CWalk.reach` gives
    `GammaC · Pc = 1`, hence **`GammaC w ≠ 0` on `Re w > 0`** (`GammaC_ne0`);
  * `XiC z = 0 ↔ ζ(z) = 0` on `0 < Re z < 1` (`XiC_zero_iff_zetaC_zero_uncond`), discharging
    `CZetaStripId.XiC_zero_iff_zetaC_zero`'s hypothesis `GammaC(z/2) ≠ 0`.
  The Section is then instantiated with `GammaCLogSum.Lf` (`GammaC_ne0_final`,
  `XiC_zero_iff_zetaC_zero_final`). All 10 Rocq results and the definitions `Pc`, `Fc` are
  ported.

  TRANSCRIPTION (`DICTIONARY.md`). `Cexpf` is `Complex.exp` (`CexpFull.Cexpf_eq`), `is_Cderiv`
  is `HasDerivAt`, `Cmod` is `‖·‖`, `mkC s 0` is `⟨s, 0⟩`, `Cminus C1 z ≠ C0` is `1 − z ≠ 0`,
  `Winf s Hs`/`Pval s Hs` are `Winf s`/`Pval s` (no witness). Section variables are explicit
  arguments `Lf Lf_holo Lf_agree`, so `Pc`, `Fc` take `Lf` as first argument.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Pc_final_eq_inv_Gamma`: for the concrete `GammaCLogSum.Lf`, `Pc z = 1/Γ(z)` (mathlib's
    `Complex.Gamma`) on `Re z > 0`; `GammaC_mul_Pc`: `GammaC · Pc = 1` there (any admissible
    `Lf`).
  * `GammaC_ne0_final_iff`: `GammaC w ≠ 0` is `Complex.Gamma w ≠ 0`
    (`Complex.Gamma_ne_zero_of_re_pos`).
  * `XiC_zero_iff_zetaC_zero_strip`: the equivalence without `Re z < 1`, and
    `xi_eq_zero_iff_zetaCont`: in terms of `TDLean.FE.xi` and `TDLean.Zeta.zetaCont`.

  FINDINGS. All true, none vacuous (the Section hypotheses are met by `GammaCLogSum.Lf`).
  `GammaC_ne0` was already available as `GammaCLogSum.GammaC_ne_zero`, and is
  `Complex.Gamma_ne_zero_of_re_pos` for mathlib's `Γ`. In `XiC_zero_iff_zetaC_zero_uncond` the
  hypothesis `Re z < 1` is redundant (`XiC_zero_iff_zetaC_zero_strip`). `Fc_ptc` is a
  consequence of `Fc_holo`. Nothing about the location of ζ's zeros is proved.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaCLogSum
import TDLean.Spectral.CWalk
import TDLean.Spectral.CZetaStripId

namespace TDLean.Spectral.GammaCNe0

open Complex
open TDLean.Spectral.GammaC (GammaC GammaC_agree GammaC_eq_Gamma)
open TDLean.Spectral.GammaWeierstrass (Winf Pval real_weierstrass)
open TDLean.Spectral.EulerMascheroni (gamma)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CZetaXiComplex (halfz)
open TDLean.Spectral.CZeta (zetaC)

section Section
variable (Lf : ℂ → ℂ)

/-- ORACLE (definition): spectral-theory/GammaCNe0.v : Pc.
The reciprocal Weierstrass factor `z e^{γz} e^{Lf z}`. -/
noncomputable def Pc (z : ℂ) : ℂ := z * Complex.exp ((gamma : ℂ) * z) * Complex.exp (Lf z)

/-- ORACLE: spectral-theory/GammaCNe0.v : egz_holo. `w ↦ e^{γw}` is differentiable
everywhere. -/
theorem egz_holo (z : ℂ) : ∃ d, HasDerivAt (fun w => Complex.exp ((gamma : ℂ) * w)) d z :=
  ⟨_, ((hasDerivAt_id z).const_mul (gamma : ℂ)).cexp⟩

/-- ORACLE: spectral-theory/GammaCNe0.v : Pc_holo. `Pc` is holomorphic on `Re z > 0`. -/
theorem Pc_holo (Lf_holo : ∀ z, 0 < z.re → ∃ d, HasDerivAt Lf d z)
    (z : ℂ) (Hz : 0 < z.re) : ∃ d, HasDerivAt (Pc Lf) d z := by
  obtain ⟨d1, H1⟩ := egz_holo z
  obtain ⟨dL, HL⟩ := Lf_holo z Hz
  exact ⟨_, ((hasDerivAt_id z).mul H1).mul HL.cexp⟩

/-- ORACLE: spectral-theory/GammaCNe0.v : Pc_agree. `Pc s = Pval s = s e^{Winf s} e^{γs}`
for real `s > 0`. -/
theorem Pc_agree (Lf_agree : ∀ s : ℝ, 0 < s → Lf (s : ℂ) = (Winf s : ℂ))
    (s : ℝ) (Hs : 0 < s) : Pc Lf (s : ℂ) = (Pval s : ℂ) := by
  rw [Pc, Lf_agree s Hs, Pval]
  push_cast
  rw [mul_comm (s : ℂ) (gamma : ℂ)]
  ring

/-- ORACLE (definition): spectral-theory/GammaCNe0.v : Fc. `GammaC · Pc − 1`. -/
noncomputable def Fc (z : ℂ) : ℂ := GammaC z * Pc Lf z - 1

/-- ORACLE: spectral-theory/GammaCNe0.v : Fc_holo. `Fc` is holomorphic on `Re z > 0`. -/
theorem Fc_holo (Lf_holo : ∀ z, 0 < z.re → ∃ d, HasDerivAt Lf d z)
    (z : ℂ) (Hz : 0 < z.re) : ∃ d, HasDerivAt (Fc Lf) d z := by
  obtain ⟨dP, HP⟩ := Pc_holo Lf Lf_holo z Hz
  have HG := (Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 (GammaC.GammaC_entire z Hz)
  exact ⟨_, (HG.mul HP).sub_const 1⟩

/-- ORACLE: spectral-theory/GammaCNe0.v : Fc_ptc. `Fc` is continuous at each point of
`Re z > 0` (ε–δ form; a consequence of `Fc_holo`). -/
theorem Fc_ptc (Lf_holo : ∀ z, 0 < z.re → ∃ d, HasDerivAt Lf d z)
    (z : ℂ) (Hz : 0 < z.re) (e : ℝ) (He : 0 < e) :
    ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖Fc Lf z' - Fc Lf z‖ < e := by
  obtain ⟨d, Hd⟩ := Fc_holo Lf Lf_holo z Hz
  obtain ⟨del, Hdel, H⟩ := Metric.continuousAt_iff.1 Hd.continuousAt e He
  exact ⟨del, Hdel, fun z' hz' => by
    have := H (x := z') (by rwa [dist_eq_norm]); rwa [dist_eq_norm] at this⟩

/-- ORACLE: spectral-theory/GammaCNe0.v : Fc_ray. `Fc s = 0` for real `s > 0`. -/
theorem Fc_ray (Lf_agree : ∀ s : ℝ, 0 < s → Lf (s : ℂ) = (Winf s : ℂ))
    (s : ℝ) (Hs : 0 < s) : Fc Lf ⟨s, 0⟩ = 0 := by
  have hs : (⟨s, 0⟩ : ℂ) = (s : ℂ) := rfl
  rw [Fc, hs, GammaC_agree s Hs, Pc_agree Lf Lf_agree s Hs, ← ofReal_mul,
    real_weierstrass Hs]
  simp

/-- Beyond Rocq: `GammaC · Pc = 1` on `Re z > 0` (the identity `CWalk.reach` delivers). -/
theorem GammaC_mul_Pc (Lf_holo : ∀ z, 0 < z.re → ∃ d, HasDerivAt Lf d z)
    (Lf_agree : ∀ s : ℝ, 0 < s → Lf (s : ℂ) = (Winf s : ℂ)) (w : ℂ) (Hw : 0 < w.re) :
    GammaC w * Pc Lf w = 1 := by
  have HF := CWalk.reach (Fc Lf) (Fc_ptc Lf Lf_holo) (Fc_holo Lf Lf_holo)
    (Fc_ray Lf Lf_agree) w Hw
  rw [Fc] at HF
  exact sub_eq_zero.1 HF

/-- ORACLE: spectral-theory/GammaCNe0.v : GammaC_ne0. `GammaC w ≠ 0` on `Re w > 0`, given an
admissible `Lf`. -/
theorem GammaC_ne0 (Lf_holo : ∀ z, 0 < z.re → ∃ d, HasDerivAt Lf d z)
    (Lf_agree : ∀ s : ℝ, 0 < s → Lf (s : ℂ) = (Winf s : ℂ)) (w : ℂ) (Hw : 0 < w.re) :
    GammaC w ≠ 0 := by
  intro Hc
  have := GammaC_mul_Pc Lf Lf_holo Lf_agree w Hw
  rw [Hc, zero_mul] at this
  exact zero_ne_one this

/-- ORACLE: spectral-theory/GammaCNe0.v : XiC_zero_iff_zetaC_zero_uncond.
`XiC z = 0 ↔ ζ(z) = 0` on `0 < Re z < 1`, given an admissible `Lf`. -/
theorem XiC_zero_iff_zetaC_zero_uncond (Lf_holo : ∀ z, 0 < z.re → ∃ d, HasDerivAt Lf d z)
    (Lf_agree : ∀ s : ℝ, 0 < s → Lf (s : ℂ) = (Winf s : ℂ))
    (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) (Hlt : z.re < 1) :
    XiC z = 0 ↔ zetaC z H0 H1 = 0 := by
  refine CZetaStripId.XiC_zero_iff_zetaC_zero z H0 H1 Hlt
    (GammaC_ne0 Lf Lf_holo Lf_agree _ ?_)
  rw [CZetaXiComplex.halfz_eq]; simp; linarith

end Section

/-! ## The Section discharged with `GammaCLogSum.Lf` -/

/-- ORACLE: spectral-theory/GammaCNe0.v : GammaC_ne0_final.
**`GammaC w ≠ 0` on `Re w > 0`**, unconditionally. -/
theorem GammaC_ne0_final (w : ℂ) (Hw : 0 < w.re) : GammaC w ≠ 0 :=
  GammaC_ne0 GammaCLogSum.Lf GammaCLogSum.Lf_holo GammaCLogSum.Lf_agree w Hw

/-- ORACLE: spectral-theory/GammaCNe0.v : XiC_zero_iff_zetaC_zero_final.
`XiC z = 0 ↔ ζ(z) = 0` on `0 < Re z < 1`, unconditionally. -/
theorem XiC_zero_iff_zetaC_zero_final (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0)
    (Hlt : z.re < 1) : XiC z = 0 ↔ zetaC z H0 H1 = 0 :=
  XiC_zero_iff_zetaC_zero_uncond GammaCLogSum.Lf GammaCLogSum.Lf_holo GammaCLogSum.Lf_agree
    z H0 H1 Hlt

/-! ## Beyond Rocq: mathlib identifications -/

/-- For `GammaCLogSum.Lf`, **`Pc z = 1/Γ(z)`** (mathlib's `Complex.Gamma`) on `Re z > 0`. -/
theorem Pc_final_eq_inv_Gamma (z : ℂ) (H : 0 < z.re) :
    Pc GammaCLogSum.Lf z = (Complex.Gamma z)⁻¹ := by
  rw [GammaCLogSum.inv_Gamma_eq_exp_Lf z H, Pc, Complex.exp_add, mul_assoc]

/-- `GammaC_ne0_final` is mathlib's `Γ(w) ≠ 0` on `Re w > 0`. -/
theorem GammaC_ne0_final_iff (w : ℂ) (Hw : 0 < w.re) :
    GammaC w ≠ 0 ↔ Complex.Gamma w ≠ 0 := by
  rw [GammaC_eq_Gamma w Hw]

/-- `Complex.Gamma w ≠ 0` on `Re w > 0`, re-derived through `GammaC_ne0_final`. -/
theorem Gamma_ne_zero_of_re_pos (w : ℂ) (Hw : 0 < w.re) : Complex.Gamma w ≠ 0 :=
  (GammaC_ne0_final_iff w Hw).1 (GammaC_ne0_final w Hw)

/-- **`XiC z = 0 ↔ ζ(z) = 0` on `{Re z > 0} \ {1}`**: the hypothesis `Re z < 1` of
`XiC_zero_iff_zetaC_zero_final` is redundant. -/
theorem XiC_zero_iff_zetaC_zero_strip (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    XiC z = 0 ↔ zetaC z H0 H1 = 0 := by
  rw [RiemannXiEntire.XiC_eq_xi, CZeta.zetaC_eq_zetaCont]
  exact CZetaStripId.xi_eq_zero_iff_zetaCont_eq_zero z H0 fun h => H1 (by rw [h, sub_self])

/-- `ξ(z) = 0 ↔ ζ(z) = 0` on `{Re z > 0} \ {1}` (`TDLean.FE.xi`, `TDLean.Zeta.zetaCont`). -/
theorem xi_eq_zero_iff_zetaCont (z : ℂ) (H0 : 0 < z.re) (H1 : z ≠ 1) :
    TDLean.FE.xi z = 0 ↔ TDLean.Zeta.zetaCont z = 0 :=
  CZetaStripId.xi_eq_zero_iff_zetaCont_eq_zero z H0 H1

end TDLean.Spectral.GammaCNe0
