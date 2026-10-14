/-
  TDLean.Spectral.RemSpike

  ORACLE: spectral-theory/RemSpike.v

  WHAT IS PROVED. All 4 Rocq results, about `Rem N = ψ(N) − N`
  (`SelbergEndgame.Rem`): since `ψ` is nondecreasing (`ChebyshevBound.psi_mono`), for
  `N ≤ M`, `Rem N − (M − N) ≤ Rem M` (`Rem_mono_lb`), its backward reading
  (`Rem_mono_ub_back`), and the two "spike persistence" corollaries `Rem_spike_forward`,
  `Rem_spike_backward`.

  REPOSITORY IDENTIFICATIONS. `Rem N = TDLean.PNT.psi N − N`
  (`SelbergEndgame.Rem_eq_PNT`); the headline over the repository's real-variable `ψ` is
  `Rem_mono_lb_PNT`: `x ↦ ψ(x) − x` drops by at most the step length, for all reals
  `x ≤ y` (`TDLean.PNT.psi` is monotone). mathlib's `NumberTheory.Chebyshev` is not used.

  FINDINGS. All true as stated and not vacuous; they are one-line consequences of the
  monotonicity of `ψ`. Nothing about Erdős–Selberg or the limsup of `Rem/N` is proved in the
  file ("Rung 2" is the name of a step in an unwritten argument).
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergEndgame

namespace TDLean.Spectral.RemSpike

open TDLean.Spectral.Chebyshev TDLean.Spectral.ChebyshevBound TDLean.Spectral.SelbergEndgame

/-- ORACLE: spectral-theory/RemSpike.v : Rem_mono_lb.
    `Rem` cannot drop faster than the step length. -/
theorem Rem_mono_lb (N M : ℕ) (H : N ≤ M) : Rem N - ((M : ℝ) - N) ≤ Rem M := by
  unfold Rem; have := psi_mono N M H; linarith

/-- ORACLE: spectral-theory/RemSpike.v : Rem_mono_ub_back. -/
theorem Rem_mono_ub_back (m N : ℕ) (H : m ≤ N) : Rem m ≤ Rem N + ((N : ℝ) - m) := by
  have := Rem_mono_lb m N H; linarith

/-- ORACLE: spectral-theory/RemSpike.v : Rem_spike_forward. -/
theorem Rem_spike_forward (N M : ℕ) (c : ℝ) (H : N ≤ M) (Hc : c ≤ Rem N) :
    c - ((M : ℝ) - N) ≤ Rem M := by
  have := Rem_mono_lb N M H; linarith

/-- ORACLE: spectral-theory/RemSpike.v : Rem_spike_backward. -/
theorem Rem_spike_backward (m N : ℕ) (c : ℝ) (H : m ≤ N) (Hc : Rem N ≤ c) :
    Rem m ≤ c + ((N : ℝ) - m) := by
  have := Rem_mono_ub_back m N H; linarith

/-- The real-variable form over the repository's `ψ`: for `x ≤ y`,
    `(ψ(x) − x) − (y − x) ≤ ψ(y) − y`. -/
theorem Rem_mono_lb_PNT (x y : ℝ) (h : x ≤ y) :
    (TDLean.PNT.psi x - x) - (y - x) ≤ TDLean.PNT.psi y - y := by
  rw [PNT_psi_floor x, PNT_psi_floor y]
  have := psi_mono _ _ (Nat.floor_le_floor h)
  linarith

end TDLean.Spectral.RemSpike
