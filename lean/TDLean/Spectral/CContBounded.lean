/-
  TDLean.Spectral.CContBounded

  ORACLE: spectral-theory/CContBounded.v

  What the Rocq file proves. `‖c‖ ≤ |Re c| + |Im c|` (`Cmod_le_ReIm`); `lo ≤ x ≤ hi` implies
  `|x| ≤ |lo| + |hi|` (`abs_bound_between`); a continuous `f : ℝ → ℂ` is bounded on every
  `[a, b]` with `a ≤ b` (`Ccont_bounded`).

  mathlib identification. `Ccont f ↔ Continuous f` (`CIntegral2.Ccont_iff`), `Cmod = ‖·‖`.
  `Cmod_le_ReIm` is `Complex.norm_le_abs_re_add_abs_im`; `Ccont_bounded` is
  `IsCompact.exists_bound_of_continuousOn` on `isCompact_Icc`.

  Findings. `Ccont_bounded`'s hypothesis `a ≤ b` is unnecessary (for `b < a` the interval is
  empty); the version without it is `Ccont_bounded_any`. No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CIntegral2
import Mathlib.Topology.Order.Compact

namespace TDLean.Spectral.CContBounded

open TDLean.Spectral.CIntegral2 Set

/-- ORACLE: spectral-theory/CContBounded.v : Cmod_le_ReIm. -/
theorem Cmod_le_ReIm (c : ℂ) : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c

/-- ORACLE: spectral-theory/CContBounded.v : abs_bound_between. -/
theorem abs_bound_between (x lo hi : ℝ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x| ≤ |lo| + |hi| := by
  rw [abs_le]
  constructor <;> cases abs_cases lo <;> cases abs_cases hi <;> linarith

/-- Bounded on every `[a, b]`, no order hypothesis. -/
theorem Ccont_bounded_any {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    ∃ M, ∀ u ∈ Icc a b, ‖f u‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn

/-- ORACLE: spectral-theory/CContBounded.v : Ccont_bounded.
Stated over `Continuous f` (`CIntegral2.Ccont_iff`). The hypothesis `a ≤ b` is not needed
(`Ccont_bounded_any`). -/
theorem Ccont_bounded {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) (_hab : a ≤ b) :
    ∃ M, ∀ u, a ≤ u ∧ u ≤ b → ‖f u‖ ≤ M :=
  Ccont_bounded_any hf a b

/-- The literal Rocq statement, hypothesis `Ccont f`. -/
theorem Ccont_bounded_Ccont {f : ℝ → ℂ} (hf : Ccont f) (a b : ℝ) (hab : a ≤ b) :
    ∃ M, ∀ u, a ≤ u ∧ u ≤ b → ‖f u‖ ≤ M :=
  Ccont_bounded ((Ccont_iff f).1 hf) a b hab

end TDLean.Spectral.CContBounded
