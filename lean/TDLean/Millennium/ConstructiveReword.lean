/-
  TDLean.Millennium.ConstructiveReword -- constructive counterpart (step 2 of
  `docs/constructive/README.md`) of `Millennium.PvsNP.P_ne_NP_iff : P_ne_NP ↔ ¬ P_eq_NP`,
  whose backward direction is `¬ ∀ → ∃ ¬`.

  Without hypotheses: `P_ne_NP → ¬ P_eq_NP`, and `¬ P_ne_NP ↔ ∀ L, InNP L → ¬¬ InP L`
  (`P_ne_NP_iff_weak`). If membership in P is stable under double negation (for instance
  when it is decidable), `¬¬ P_ne_NP ↔ ¬ P_eq_NP` (`P_ne_NP_iff_nn`).
-/
import TDLean.Millennium.PvsNP

namespace TDLean.Millennium.ConstructiveReword

open TDLean.Millennium.PvsNP

/-- Counterpart of `P_ne_NP_iff` (double-neg, no hypothesis). -/
theorem P_ne_NP_iff_weak :
    (P_ne_NP → ¬ P_eq_NP) ∧ (¬ P_ne_NP ↔ ∀ L : Language, InNP L → ¬ ¬ InP L) :=
  ⟨fun ⟨L, hN, hP⟩ h => hP (h L hN),
    ⟨fun h L hN hP => h ⟨L, hN, hP⟩, fun h ⟨L, hN, hP⟩ => h L hN hP⟩⟩

/-- Counterpart of `P_ne_NP_iff` (double-neg, with `InP` stable under double negation). -/
theorem P_ne_NP_iff_nn (hst : ∀ L : Language, ¬ ¬ InP L → InP L) :
    ¬ ¬ P_ne_NP ↔ ¬ P_eq_NP :=
  ⟨fun hnn h => hnn fun ⟨L, hN, hP⟩ => hP (h L hN),
    fun h hn => h fun L hN => hst L ((P_ne_NP_iff_weak.2.1 hn) L hN)⟩

end TDLean.Millennium.ConstructiveReword
