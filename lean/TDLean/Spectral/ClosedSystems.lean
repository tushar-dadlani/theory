/-
  TDLean.Spectral.ClosedSystems

  ORACLE: 00-foundations/ClosedSystems.v

  What the Rocq file contains. A record `ClosedSystem` (a state type and three positive reals
  `Z`, `N`, `geometry`), bare morphisms `CSMorphism` (just a map of state types), two
  `Lemma`s producing data — `cs_id` and `cs_compose` — the object `TerminalCS` (state `unit`,
  all reals `1`), and one global `Axiom terminal_universal : ∀ C, CSMorphism C TerminalCS`.

  Reuse. These definitions were already transcribed in `TDLean.Spectral.KappaInvariant`
  (which `Require`s this file); they are re-exported here, not duplicated.

  mathlib identifications. `ClosedSystem` with `CSMorphism` is a category
  (`KappaInvariant.instCategory`, laws definitional); `TerminalCS` is a terminal object in it
  (`terminalCS_isTerminal`, `CategoryTheory.Limits.IsTerminal`).

  Findings.
  * `terminal_universal` is a Rocq `Axiom`, but it is provable: the constant map to `unit`.
    Moreover the bare morphism is unique (`terminal_morphism_unique`), so `TerminalCS` is
    terminal in the categorical sense.
  * The header mentions `CSKappaMorphism` and `kappa`; neither is defined in this file (they
    live in `KappaInvariant.v`). The reals `Z`, `N`, `geometry` play no role in any morphism.
  Axioms: none beyond Lean's standard ones (Rocq's file adds `terminal_universal`).
-/
import TDLean.Spectral.KappaInvariant
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

namespace TDLean.Spectral.ClosedSystems

open CategoryTheory CategoryTheory.Limits

/-- ORACLE (definition): 00-foundations/ClosedSystems.v : ClosedSystem. A state type with three
positive reals (shared with `KappaInvariant.ClosedSystem`). -/
abbrev ClosedSystem := KappaInvariant.ClosedSystem

/-- ORACLE (definition): 00-foundations/ClosedSystems.v : CSMorphism. A map of state types. -/
abbrev CSMorphism (C1 C2 : ClosedSystem) := KappaInvariant.CSMorphism C1 C2

/-- ORACLE (definition): 00-foundations/ClosedSystems.v : TerminalCS. State `Unit`, all reals
`1`. -/
abbrev TerminalCS : ClosedSystem := KappaInvariant.TerminalCS

/-- ORACLE: 00-foundations/ClosedSystems.v : cs_id. (A Rocq `Lemma` producing data.) The
identity state map. -/
def cs_id (C : ClosedSystem) : CSMorphism C C := KappaInvariant.cs_id C

/-- ORACLE: 00-foundations/ClosedSystems.v : cs_compose. (A Rocq `Lemma` producing data.)
Composition of state maps. -/
def cs_compose (C1 C2 C3 : ClosedSystem) (f : CSMorphism C1 C2) (g : CSMorphism C2 C3) :
    CSMorphism C1 C3 :=
  KappaInvariant.cs_compose C1 C2 C3 f g

/-- ORACLE: 00-foundations/ClosedSystems.v : terminal_universal. A Rocq `Axiom`; here a
definition: the constant map to `Unit`. -/
def terminal_universal (C : ClosedSystem) : CSMorphism C TerminalCS :=
  KappaInvariant.terminal_universal C

/-- `cs_id` and `cs_compose` satisfy the category laws, definitionally. -/
theorem cs_category_laws {C1 C2 C3 C4 : ClosedSystem} (f : CSMorphism C1 C2)
    (g : CSMorphism C2 C3) (h : CSMorphism C3 C4) :
    cs_compose _ _ _ (cs_id C1) f = f ∧ cs_compose _ _ _ f (cs_id C2) = f ∧
      cs_compose _ _ _ (cs_compose _ _ _ f g) h = cs_compose _ _ _ f (cs_compose _ _ _ g h) :=
  ⟨rfl, rfl, rfl⟩

/-- Every bare morphism into `TerminalCS` equals `terminal_universal`. -/
theorem terminal_morphism_unique (C : ClosedSystem) (m : CSMorphism C TerminalCS) :
    m = terminal_universal C := by
  cases m; rfl

/-- `TerminalCS` is a terminal object of the category of closed systems. -/
def terminalCS_isTerminal : IsTerminal TerminalCS :=
  IsTerminal.ofUniqueHom (fun C => terminal_universal C) terminal_morphism_unique

/-- Nonempty form: for every `C` there is exactly one bare morphism `C ⟶ TerminalCS`. -/
theorem terminal_hom_subsingleton (C : ClosedSystem) :
    Nonempty (CSMorphism C TerminalCS) ∧ Subsingleton (CSMorphism C TerminalCS) :=
  ⟨⟨terminal_universal C⟩, ⟨fun a b => (terminal_morphism_unique C a).trans
    (terminal_morphism_unique C b).symm⟩⟩

end TDLean.Spectral.ClosedSystems
