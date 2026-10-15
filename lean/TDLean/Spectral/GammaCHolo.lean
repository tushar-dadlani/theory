/-
  TDLean.Spectral.GammaCHolo

  ORACLE: spectral-theory/GammaCHolo.v

  WHAT THE ROCQ FILE PROVES. The Weierstrass factor `wfac n w = (1 + w/n) e^{−w/n}` has a
  complex derivative at every point, for every `n : ℂ` (`wfac_deriv`); it is the factor
  `wcf w (m+1)` of `GammaCWeierstrass` (`wcf_wfac`, `wcf_holo`), so every finite partial
  product `Pprod (wcf w) N = ∏_{k ≤ N} wcf w k` is holomorphic in `w` (`Pprod_wcf_holo`).
  The Rocq header names the holomorphy of the infinite product `Wc` as "the remaining step".

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cexpf` is `Complex.exp`, `Cdiv` is `/`
  (`w / 0 = 0` in both, so `wfac 0 = 1`), `is_Cderiv F z d` is `HasDerivAt F d z`; Rocq's
  `{ d : C | … }` is the subtype `{d : ℂ // …}`. `RtoC (INR (S m))` is `((m+1 : ℕ) : ℂ)`.

  BEYOND ROCQ (mathlib identifications).
  * `hasDerivAt_wfac`: the derivative is `−(w/n²) e^{−w/n}` (also at `n = 0`).
  * **`Wc_eq`: `Wc z = e^{−γz} / Γ(z + 1)`** for every `z ∈ ℂ` (mathlib's `Complex.Gamma`,
    from `GammaCWeierstrass.Pc_eq_inv_Gamma`), hence **`differentiable_Wc`: the infinite
    product `Wc = ∏' wcf · k` is entire** — the "remaining step" of the header, closed.

  FINDINGS. All statements true as stated, none vacuous; `wfac_deriv` holds for every
  `n : ℂ` including `n = 0`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CexpfDeriv
import TDLean.Spectral.CInfProd
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace TDLean.Spectral.GammaCHolo

open Finset
open TDLean.Spectral.CInfProd (Pprod Pprod_S)
open TDLean.Spectral.GammaCWeierstrass (wcf Wc Pc Pc_eq_inv_Gamma)
open TDLean.Spectral.EulerMascheroni (gamma)

/-- ORACLE (definition): spectral-theory/GammaCHolo.v : wfac. `(1 + w/n) e^{−w/n}`. -/
noncomputable def wfac (n w : ℂ) : ℂ := (1 + w / n) * Complex.exp (-(w / n))

/-- The derivative of `wfac n` is `−(w/n²) e^{−w/n}` (every `n`, `n = 0` included). -/
theorem hasDerivAt_wfac (n z : ℂ) :
    HasDerivAt (wfac n) (-(z * n⁻¹ * n⁻¹) * Complex.exp (-(z / n))) z := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + w / n) (1 / n) z :=
    ((hasDerivAt_id z).div_const n).const_add 1
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-(w / n))) (Complex.exp (-(z / n)) * -(1 / n))
      z := ((hasDerivAt_id z).div_const n).neg.cexp
  convert h1.mul h2 using 1
  ring

/-- ORACLE: spectral-theory/GammaCHolo.v : wfac_deriv.
Each factor `(1 + w/n) e^{−w/n}` has a complex derivative at every `z`. -/
noncomputable def wfac_deriv (n z : ℂ) : {d : ℂ // HasDerivAt (wfac n) d z} :=
  ⟨_, hasDerivAt_wfac n z⟩

/-- ORACLE: spectral-theory/GammaCHolo.v : wcf_wfac. -/
theorem wcf_wfac (w : ℂ) (m : ℕ) : wcf w (m + 1) = wfac ((m + 1 : ℕ) : ℂ) w := rfl

/-- ORACLE: spectral-theory/GammaCHolo.v : wcf_holo. -/
noncomputable def wcf_holo (m : ℕ) (z : ℂ) :
    {d : ℂ // HasDerivAt (fun w => wcf w (m + 1)) d z} :=
  ⟨_, hasDerivAt_wfac ((m + 1 : ℕ) : ℂ) z⟩

theorem differentiable_wcf (k : ℕ) : Differentiable ℂ fun w => wcf w k := by
  rcases k with _ | m
  · exact differentiable_const _
  · exact fun z => (wcf_holo m z).2.differentiableAt

theorem differentiable_Pprod_wcf (N : ℕ) : Differentiable ℂ fun w => Pprod (wcf w) N := by
  induction N with
  | zero => simp [Pprod, wcf]
  | succ N ih =>
    have : (fun w => Pprod (wcf w) (N + 1)) = fun w => Pprod (wcf w) N * wcf w (N + 1) :=
      funext fun w => Pprod_S _ N
    rw [this]; exact ih.mul (differentiable_wcf (N + 1))

/-- ORACLE: spectral-theory/GammaCHolo.v : Pprod_wcf_holo.
Every finite partial product `∏_{k ≤ N} wcf w k` has a complex derivative at every `z`. -/
noncomputable def Pprod_wcf_holo (N : ℕ) (z : ℂ) :
    {d : ℂ // HasDerivAt (fun w => Pprod (wcf w) N) d z} :=
  ⟨_, ((differentiable_Pprod_wcf N) z).hasDerivAt⟩

/-! ## Beyond Rocq: the infinite product is entire -/

theorem wcf_zero (k : ℕ) : wcf 0 k = 1 := by
  rcases k with _ | m <;> simp [wcf]

/-- **`Wc z = e^{−γz} / Γ(z + 1)`** for every `z ∈ ℂ` (mathlib's `Complex.Gamma`). -/
theorem Wc_eq (z : ℂ) :
    Wc z = Complex.exp (-((gamma : ℂ) * z)) * (Complex.Gamma (z + 1))⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · have : Wc 0 = 1 := by simp [Wc, wcf_zero]
    simp [this]
  · have h := Pc_eq_inv_Gamma z
    rw [Pc] at h
    rw [Complex.Gamma_add_one z hz, mul_inv, ← h, Complex.exp_neg]
    have he := Complex.exp_ne_zero ((gamma : ℂ) * z)
    field_simp

/-- **The infinite Weierstrass product `Wc = ∏' k, wcf · k` is entire.** -/
theorem differentiable_Wc : Differentiable ℂ Wc := by
  have hG : Differentiable ℂ fun z : ℂ => (Complex.Gamma (z + 1))⁻¹ := by
    have := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))
    simpa [Function.comp_def, one_div] using this
  have : Wc = fun z => Complex.exp (-((gamma : ℂ) * z)) * (Complex.Gamma (z + 1))⁻¹ :=
    funext Wc_eq
  rw [this]
  exact ((differentiable_const _ |>.mul differentiable_id).neg.cexp).mul hG

end TDLean.Spectral.GammaCHolo
