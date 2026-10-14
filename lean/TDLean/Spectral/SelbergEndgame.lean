/-
  TDLean.Spectral.SelbergEndgame

  ORACLE: spectral-theory/SelbergEndgame.v

  WHAT IS PROVED. Only the setup of the Erdős–Selberg endgame, and only unconditional
  Chebyshev facts. With the remainder `Rem N = ψ(N) − N` (`Rem`), the three Rocq results:
  * `psi_nonneg`: `0 ≤ ψ(N)`;
  * `ln2_pos`: `0 < log 2`;
  * `Rem_bound`: `|ψ(N) − N| ≤ (Kup − 1) N` for every `N`, with `Kup = 2 log 2 + 2`
    (`ChebyshevBound.Kup`), from `ChebyshevBound.psi_upper` and `ψ ≥ 0`.
  The Rocq file does NOT contain Selberg's symmetry formula, Selberg's inequality, or the
  limit argument; it is not a conditional "Selberg ⇒ PNT" endgame either. Its header says so:
  the limit argument "is a large further development gated on the summatory Selberg
  inequality". Nothing about the prime number theorem is proved in it.

  REPOSITORY IDENTIFICATIONS. Rocq `psi` is `TDLean.PNT.psi` at `x = N`
  (`Chebyshev.psi_eq_PNT_psi`), so `Rem N = TDLean.PNT.psi N − N` (`Rem_eq_PNT`). The
  conclusion the Erdős–Selberg argument aims at, `Rem N = o(N)`, is proved here
  (`Rem_div_tendsto_zero`, `Rem_isLittleO`) — not by Selberg's route but from the
  repository's prime number theorem `TDLean.PNT.tendsto_psi` (`ψ(x)/x → 1`, Newman's
  analytic proof via `TDLean.Newman.*`). mathlib's `NumberTheory.Chebyshev` / `PrimeCounting`
  are not used.

  FINDINGS. All three true as stated, not vacuous. In `Rem_bound` only the upper side uses
  Chebyshev: the lower side `−(Kup − 1) N ≤ ψ(N) − N` is just `ψ ≥ 0` and `Kup − 1 ≥ 1`.
  The name is aspirational: nothing in the file is specific to Selberg.
  Axioms: `[propext, Classical.choice, Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.ChebyshevBound
import TDLean.PNT.Squeeze

namespace TDLean.Spectral.SelbergEndgame

open Filter Topology Finset ArithmeticFunction TDLean.Spectral.Chebyshev
  TDLean.Spectral.ChebyshevBound

/-- ORACLE: spectral-theory/SelbergEndgame.v : Rem. The remainder `ψ(N) − N`. -/
noncomputable def Rem (N : ℕ) : ℝ := psi N - N

/-- ORACLE: spectral-theory/SelbergEndgame.v : psi_nonneg. -/
theorem psi_nonneg (N : ℕ) : 0 ≤ psi N :=
  Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

/-- ORACLE: spectral-theory/SelbergEndgame.v : ln2_pos. -/
theorem ln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- ORACLE: spectral-theory/SelbergEndgame.v : Rem_bound.
    The unconditional Chebyshev bound `|ψ(N) − N| ≤ (Kup − 1) N`, `Kup = 2 log 2 + 2`. -/
theorem Rem_bound (N : ℕ) : |Rem N| ≤ (Kup - 1) * N := by
  unfold Rem
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have hup := psi_upper N
  have hlo := psi_nonneg N
  have hK : 1 ≤ Kup - 1 := by unfold Kup; linarith [ln2_pos]
  rw [abs_le]; constructor <;> nlinarith

/-- `Rem N` is the repository's `ψ(N) − N`. -/
theorem Rem_eq_PNT (N : ℕ) : Rem N = TDLean.PNT.psi N - N := by
  rw [Rem, psi_eq_PNT_psi]

/-- `Rem N / N → 0`: the goal of the Erdős–Selberg endgame, here from the repository's
    prime number theorem `TDLean.PNT.tendsto_psi` (Newman's route), not from Selberg. -/
theorem Rem_div_tendsto_zero : Tendsto (fun N : ℕ => Rem N / N) atTop (𝓝 0) := by
  have h := (TDLean.PNT.tendsto_psi.comp tendsto_natCast_atTop_atTop).sub_const 1
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Function.comp_apply, Rem_eq_PNT]
  field_simp

/-- `Rem N = o(N)`, i.e. `ψ(N) ~ N`. -/
theorem Rem_isLittleO : Asymptotics.IsLittleO atTop Rem (fun N : ℕ => (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto]
  · exact Rem_div_tendsto_zero
  · intro N hN; simp [Rem, show N = 0 by exact_mod_cast hN, psi]

end TDLean.Spectral.SelbergEndgame
