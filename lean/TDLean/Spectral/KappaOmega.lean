/-
  TDLean.Spectral.KappaOmega

  ORACLE: spectral-theory/KappaOmega.v

  What the Rocq file contains. A record `FlowSystem` (a `ClosedSystem` together with two
  positive reals `fs_nu`, "kinematic viscosity", and `fs_grad_u_norm`, "norm of the velocity
  gradient"), the number `kappa_omega F := √(ν / ‖∇u‖)`, one lemma `kappa_omega_pos`, and a
  `Definition … : Prop` (formerly an `Axiom`, never used) `kappa_omega_lower_bound`:
  `∀ F, kappa_omega F ≥ cs_Delta (fs_base F)`.

  mathlib identifications. `kappa_omega F = Real.sqrt (ν / ‖∇u‖)`; it takes every positive real
  value (`range_kappa_omega`). No fluid is present: `ν` and `‖∇u‖` are two positive reals,
  not attached to any velocity field or PDE. "Kolmogorov scale" is the name only.

  Findings.
  * `kappa_omega_lower_bound` is **false** (`not_kappa_omega_lower_bound`): `ν`, `‖∇u‖` are
    independent of the base system, so `ν = 1/4`, `‖∇u‖ = 1` over `TerminalCS` gives
    `kappa_omega = 1/2 < 1 = cs_Delta TerminalCS`. More strongly, for every base system
    there is a flow system over it violating the bound (`kappa_omega_lower_bound_fails_over`).
  Axioms: the standard three, entering through `ℝ`.
-/
import TDLean.Spectral.ClosedSystems
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Spectral.KappaOmega

open TDLean.Spectral.KappaInvariant (cs_Delta cs_Delta_pos)

/-- ORACLE (definition): spectral-theory/KappaOmega.v : FlowSystem. A closed system with two
positive reals `fs_nu`, `fs_grad_u_norm`. -/
structure FlowSystem : Type 1 where
  fs_base : ClosedSystems.ClosedSystem
  fs_nu : ℝ
  fs_grad_u_norm : ℝ
  fs_nu_pos : fs_nu > 0
  fs_grad_pos : fs_grad_u_norm > 0

/-- ORACLE (definition): spectral-theory/KappaOmega.v : kappa_omega. `√(ν / ‖∇u‖)`. -/
noncomputable def kappa_omega (F : FlowSystem) : ℝ :=
  Real.sqrt (F.fs_nu / F.fs_grad_u_norm)

/-- ORACLE: spectral-theory/KappaOmega.v : kappa_omega_pos. -/
theorem kappa_omega_pos (F : FlowSystem) : kappa_omega F > 0 :=
  Real.sqrt_pos.2 (div_pos F.fs_nu_pos F.fs_grad_pos)

/-- `kappa_omega` takes exactly the positive reals as values (over any fixed base). -/
theorem range_kappa_omega (C : ClosedSystems.ClosedSystem) :
    Set.range (fun F : {F : FlowSystem // F.fs_base = C} => kappa_omega F.1) = Set.Ioi 0 := by
  ext r
  constructor
  · rintro ⟨F, rfl⟩
    exact kappa_omega_pos F.1
  · intro hr
    have hr : 0 < r := hr
    refine ⟨⟨⟨C, r ^ 2, 1, pow_pos hr 2, one_pos⟩, rfl⟩, ?_⟩
    simp [kappa_omega, Real.sqrt_sq hr.le]

/-- ORACLE (definition): spectral-theory/KappaOmega.v : kappa_omega_lower_bound.
The former Rocq `Axiom`, stated as a `Prop`. It is false (`not_kappa_omega_lower_bound`). -/
def kappa_omega_lower_bound : Prop :=
  ∀ F : FlowSystem, kappa_omega F ≥ cs_Delta F.fs_base

/-- Over every base system some flow system violates the "Kolmogorov lower bound":
take `ν = (cs_Delta C / 2)²`, `‖∇u‖ = 1`. -/
theorem kappa_omega_lower_bound_fails_over (C : ClosedSystems.ClosedSystem) :
    ∃ F : FlowSystem, F.fs_base = C ∧ kappa_omega F < cs_Delta F.fs_base := by
  have hD := cs_Delta_pos C
  have h2 : 0 < cs_Delta C / 2 := by positivity
  refine ⟨⟨C, (cs_Delta C / 2) ^ 2, 1, pow_pos h2 2, one_pos⟩, rfl, ?_⟩
  simp only [kappa_omega, div_one, Real.sqrt_sq h2.le]
  linarith

/-- ORACLE: spectral-theory/KappaOmega.v : kappa_omega_lower_bound.
**FALSE.** The former axiom fails (`kappa_omega_lower_bound_fails_over`, at `TerminalCS`). -/
theorem not_kappa_omega_lower_bound : ¬ kappa_omega_lower_bound := by
  intro h
  obtain ⟨F, -, hF⟩ := kappa_omega_lower_bound_fails_over ClosedSystems.TerminalCS
  exact absurd (h F) (not_le.2 hF)

end TDLean.Spectral.KappaOmega
