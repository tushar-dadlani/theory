import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Existence and smoothness of the Navier–Stokes equations

The Clay statement (C. Fefferman, *Existence and smoothness of the Navier–Stokes equation*). The
unknowns are a velocity `u(x, t) ∈ ℝ³` and a pressure `p(x, t) ∈ ℝ`, for `x ∈ ℝ³`, `t ≥ 0`:

  ∂uᵢ/∂t + Σⱼ uⱼ ∂uᵢ/∂xⱼ = ν Δuᵢ − ∂p/∂xᵢ + fᵢ(x, t)    (1)
  div u = Σᵢ ∂uᵢ/∂xᵢ = 0                                  (2)
  u(x, 0) = u⁰(x)                                         (3)

with viscosity `ν > 0`. The problem is solved by a proof of any one of (A), (B), (C), (D):

* (A) existence on ℝ³: for every divergence-free Schwartz `u⁰` and `f ≡ 0` there are smooth
  `p`, `u` on `ℝ³ × [0, ∞)` solving (1)–(3) with bounded energy `∫ |u(x, t)|² dx < C`;
* (B) existence on the torus: the same with `u⁰`, `u`, `p` periodic of period 1 in each `xⱼ`;
* (C) breakdown on ℝ³: some Schwartz divergence-free `u⁰` and some `f` with Schwartz-type decay
  in `(x, t)` have no such solution;
* (D) breakdown on the torus.

Formal choices, each matching the paper:
* Fefferman's decay (4) for `u⁰`, `|∂^α u⁰(x)| ≤ C_{αK}(1 + |x|)^{−K}`, says exactly that `u⁰` is
  a Schwartz function, so `u⁰ : 𝓢(ℝ³, ℝ³)` (mathlib's `SchwartzMap`).
* "smooth on `ℝ³ × [0, ∞)`" is `ContDiffOn ℝ ∞` on `univ ×ˢ Ici 0`.
* (1) is imposed for `t > 0`; by smoothness up to `t = 0` it then holds at `t = 0` too.
* The energy bound carries integrability explicitly: a Bochner integral of a non-integrable
  function is `0`, so without it the bound would be vacuous.
* Partial derivatives are `fderiv` applied to basis vectors; the smoothness hypotheses make them
  the classical ones.

Sanity (`zero_solves`): `u = 0`, `p = 0` solve the system with `u⁰ = 0`, `f = 0`. It checks
that the equations are stated consistently, nothing more.
-/

namespace TDLean.Millennium.NavierStokes

open MeasureTheory Set
open scoped ContDiff SchwartzMap

/-- Space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `∂g/∂xⱼ` at `x`. -/
noncomputable def pdx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (g : E3 → F) (x : E3) : F :=
  fderiv ℝ g x (EuclideanSpace.single j 1)

/-- `Δg = Σⱼ ∂²g/∂xⱼ²`. -/
noncomputable def lap (g : E3 → ℝ) (x : E3) : ℝ :=
  ∑ j, pdx j (pdx j g) x

/-- `div v = 0` everywhere. -/
def DivFree (v : E3 → E3) : Prop :=
  ∀ x, ∑ j, pdx j (fun y => v y j) x = 0

/-- Period 1 in each coordinate. -/
def Periodic {F : Type*} (g : E3 → F) : Prop :=
  ∀ x (j : Fin 3), g (x + EuclideanSpace.single j 1) = g x

/-- The closed half space `ℝ³ × [0, ∞)`. -/
def Half : Set (E3 × ℝ) := univ ×ˢ Ici 0

/-- Smooth on `ℝ³ × [0, ∞)`, for a function of `(x, t)`. -/
def SmoothHalf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E3 → ℝ → F) : Prop :=
  ContDiffOn ℝ ∞ (fun z : E3 × ℝ => g z.1 z.2) Half

/-- Equations (1)–(3), with viscosity `ν`, force `f` and initial velocity `u0`. -/
def Solves (ν : ℝ) (f : E3 → ℝ → E3) (u0 : E3 → E3) (u : E3 → ℝ → E3) (p : E3 → ℝ → ℝ) :
    Prop :=
  (∀ x t, 0 < t → ∀ i : Fin 3,
      deriv (fun s => u x s i) t + ∑ j, u x t j * pdx j (fun y => u y t i) x =
        ν * lap (fun y => u y t i) x - pdx i (fun y => p y t) x + f x t i) ∧
  (∀ t, 0 ≤ t → DivFree (fun x => u x t)) ∧
  (∀ x, u x 0 = u0 x)

/-- Bounded energy (7): `∫ |u(x, t)|² dx < C` for all `t ≥ 0`, with the integrand integrable. -/
def BoundedEnergy (u : E3 → ℝ → E3) : Prop :=
  ∃ C : ℝ, ∀ t, 0 ≤ t → Integrable (fun x => ‖u x t‖ ^ 2) ∧ ∫ x, ‖u x t‖ ^ 2 < C

/-- Fefferman's decay (5) for the force on ℝ³: smooth on `ℝ³ × [0, ∞)` and
`|∂ₓ^α ∂ₜ^m f(x, t)| ≤ C_{αmK} (1 + |x| + t)^{−K}`, all orders at once through the iterated
derivative. -/
def ForceDecay (f : E3 → ℝ → E3) : Prop :=
  SmoothHalf f ∧ ∀ (n K : ℕ), ∃ C : ℝ, ∀ x t, 0 ≤ t →
    ‖iteratedFDerivWithin ℝ n (fun z : E3 × ℝ => f z.1 z.2) Half (x, t)‖ ≤
      C / (1 + ‖x‖ + t) ^ K

/-- Fefferman's (9) for the force on the torus: smooth, periodic in `x`, and
`|∂ₓ^α ∂ₜ^m f(x, t)| ≤ C_{αmK} (1 + t)^{−K}`. -/
def ForceDecayPer (f : E3 → ℝ → E3) : Prop :=
  SmoothHalf f ∧ (∀ t, Periodic (fun x => f x t)) ∧ ∀ (n K : ℕ), ∃ C : ℝ, ∀ x t, 0 ≤ t →
    ‖iteratedFDerivWithin ℝ n (fun z : E3 × ℝ => f z.1 z.2) Half (x, t)‖ ≤ C / (1 + t) ^ K

/-- **(A) Existence and smoothness on ℝ³.** -/
def StatementA : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u0 : 𝓢(E3, E3), DivFree u0 →
    ∃ (u : E3 → ℝ → E3) (p : E3 → ℝ → ℝ),
      SmoothHalf u ∧ SmoothHalf p ∧ Solves ν (fun _ _ => 0) u0 u p ∧ BoundedEnergy u

/-- **(B) Existence and smoothness on the torus ℝ³/ℤ³.** -/
def StatementB : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u0 : E3 → E3, ContDiff ℝ ∞ u0 → DivFree u0 → Periodic u0 →
    ∃ (u : E3 → ℝ → E3) (p : E3 → ℝ → ℝ),
      SmoothHalf u ∧ SmoothHalf p ∧ Solves ν (fun _ _ => 0) u0 u p ∧
      (∀ t, 0 ≤ t → Periodic (fun x => u x t)) ∧ (∀ t, 0 ≤ t → Periodic (fun x => p x t))

/-- **(C) Breakdown on ℝ³.** -/
def StatementC : Prop :=
  ∃ ν : ℝ, 0 < ν ∧ ∃ (u0 : 𝓢(E3, E3)) (f : E3 → ℝ → E3), DivFree u0 ∧ ForceDecay f ∧
    ¬ ∃ (u : E3 → ℝ → E3) (p : E3 → ℝ → ℝ),
      SmoothHalf u ∧ SmoothHalf p ∧ Solves ν f u0 u p ∧ BoundedEnergy u

/-- **(D) Breakdown on the torus.** -/
def StatementD : Prop :=
  ∃ ν : ℝ, 0 < ν ∧ ∃ (u0 : E3 → E3) (f : E3 → ℝ → E3),
    ContDiff ℝ ∞ u0 ∧ DivFree u0 ∧ Periodic u0 ∧ ForceDecayPer f ∧
    ¬ ∃ (u : E3 → ℝ → E3) (p : E3 → ℝ → ℝ),
      SmoothHalf u ∧ SmoothHalf p ∧ Solves ν f u0 u p ∧
      (∀ t, 0 ≤ t → Periodic (fun x => u x t)) ∧ (∀ t, 0 ≤ t → Periodic (fun x => p x t))

/-- **The Millennium problem**: prove one of (A), (B), (C), (D). -/
def Millennium : Prop := StatementA ∨ StatementB ∨ StatementC ∨ StatementD

/-! ## Sanity -/

theorem pdx_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin 3) (c : F)
    (x : E3) : pdx j (fun _ => c) x = 0 := by
  simp [pdx]

theorem zero_solves (ν : ℝ) :
    Solves ν (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun x t _ i => ?_, fun t _ x => ?_, fun x => rfl⟩
  · have h1 : ∀ j, pdx j (fun _ : E3 => (0 : ℝ)) = fun _ => 0 := fun j => funext (pdx_const j 0)
    simp [lap, h1, pdx_const]
  · simp [pdx]

theorem zero_smooth : SmoothHalf (fun (_ : E3) (_ : ℝ) => (0 : E3)) := contDiffOn_const

theorem zero_energy : BoundedEnergy (fun (_ : E3) (_ : ℝ) => (0 : E3)) :=
  ⟨1, fun _ _ => by simp⟩

end TDLean.Millennium.NavierStokes
