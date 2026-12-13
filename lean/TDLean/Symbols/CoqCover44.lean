/-
  TDLean.Symbols.CoqCover44 -- unnamed results of `03-symbol-triangle/HumanTriple.v`.

  Records `Body`, `Mind`, `Biology`, `HumanBeing` over `FormalSystem = (domain, kernel)`, with
  zone fields fixed by equations, transcribed verbatim. The file then postulates six axioms that
  "directly encode the conclusions" (its own NOTE). Every one of them is refutable from the
  record definitions alone: nothing in `Body` or `Mind` forces a nonempty kernel, and nothing in
  `Biology` bounds its domain. So:

  * `zones_distinct`, `BODY_IS_CAUSE`, `MIND_IS_EFFECT`, `HUMAN_IS_OBSERVER`,
    `HUMAN_BETWEEN_BODY_AND_MIND`, `HUMAN_IS_COMPLETE_TRIPLE` read record fields: PORTED.
  * `BIOLOGY_EXPLAINS_BODY`, `BIOLOGY_CANNOT_EXPLAIN_MIND`, `HARD_PROBLEM_IS_STRUCTURAL`,
    `HUMAN_TRIPLE` are FALSE (each refuted below by an explicit body/mind/biology).
  * The six axioms are refuted as well (`axioms_refuted`).

  Tier: L1.
-/
import Mathlib.Order.Basic

namespace TDLean.Symbols.CoqCover44

/-- ORACLE: 03-symbol-triangle/HumanTriple.v : Zone, verbatim. -/
inductive Zone | Cause | Observer | Effect
  deriving DecidableEq

open Zone

/-- ORACLE: HumanTriple.v : FormalSystem, verbatim. -/
structure FormalSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop

/-- ORACLE: HumanTriple.v : is_finite_system, verbatim. -/
def IsFinite (F : FormalSystem) : Prop := ∃ n, ∀ p, p ≥ n → ¬ F.domain p
/-- ORACLE: HumanTriple.v : is_infinite_system, verbatim. -/
def IsInfinite (F : FormalSystem) : Prop := ∀ n, ∃ p, p ≥ n ∧ F.domain p
/-- ORACLE: HumanTriple.v : fully_explains, verbatim. -/
def FullyExplains (E S : FormalSystem) : Prop := ∀ p, S.kernel p → E.domain p
/-- ORACLE: HumanTriple.v : self_explains, verbatim. -/
def SelfExplains (F : FormalSystem) : Prop := FullyExplains F F

/-- ORACLE: HumanTriple.v : Body, verbatim. -/
structure Body where
  sys : FormalSystem
  finite : IsFinite sys
  zone : Zone
  in_cause : zone = Cause

/-- ORACLE: HumanTriple.v : Mind, verbatim. -/
structure Mind where
  sys : FormalSystem
  infinite : IsInfinite sys
  zone : Zone
  in_effect : zone = Effect

/-- ORACLE: HumanTriple.v : Biology, verbatim. -/
structure Biology where
  sys : FormalSystem
  zone : Zone
  in_effect : zone = Effect

/-- ORACLE: HumanTriple.v : HumanBeing, verbatim. -/
structure HumanBeing where
  body : Body
  mind : Mind
  zone : Zone
  is_obs : zone = Observer
  between : body.zone = Cause ∧ mind.zone = Effect ∧ zone = Observer

/-- ORACLE: 03-symbol-triangle/HumanTriple.v : zones_distinct BODY_IS_CAUSE MIND_IS_EFFECT HUMAN_IS_OBSERVER HUMAN_BETWEEN_BODY_AND_MIND HUMAN_IS_COMPLETE_TRIPLE
  Same statements; each reads a record field. -/
theorem human_fields :
    (Cause ≠ Observer ∧ Cause ≠ Effect ∧ Observer ≠ Effect) ∧ (∀ b : Body, b.zone = Cause) ∧
    (∀ m : Mind, m.zone = Effect) ∧ (∀ h : HumanBeing, h.zone = Observer) ∧
    (∀ h : HumanBeing, h.zone ≠ h.body.zone ∧ h.zone ≠ h.mind.zone) ∧
    (∀ h : HumanBeing, h.body.zone = Cause ∧ h.zone = Observer ∧ h.mind.zone = Effect ∧
      Cause ≠ Observer ∧ Observer ≠ Effect ∧ Cause ≠ Effect) :=
  ⟨by decide, fun b => b.in_cause, fun m => m.in_effect, fun h => h.is_obs,
   fun h => by rw [h.is_obs, h.body.in_cause, h.mind.in_effect]; decide,
   fun h => ⟨h.body.in_cause, h.is_obs, h.mind.in_effect, by decide⟩⟩

/-- A body with empty domain and full kernel. -/
def fullKernelBody : Body := ⟨⟨fun _ => False, fun _ => True⟩, ⟨0, fun _ _ h => h⟩, Cause, rfl⟩
/-- A body with empty kernel. -/
def emptyBody : Body := ⟨⟨fun _ => False, fun _ => False⟩, ⟨0, fun _ _ h => h⟩, Cause, rfl⟩
/-- A mind with full domain and empty kernel. -/
def emptyKernelMind : Mind := ⟨⟨fun _ => True, fun _ => False⟩, fun n => ⟨n, Nat.le_refl n, trivial⟩,
  Effect, rfl⟩
/-- A biology with empty domain. -/
def emptyBio : Biology := ⟨⟨fun _ => False, fun _ => False⟩, Effect, rfl⟩
/-- A biology with full domain. -/
def fullBio : Biology := ⟨⟨fun _ => True, fun _ => False⟩, Effect, rfl⟩

/-- ORACLE: 03-symbol-triangle/HumanTriple.v : BIOLOGY_EXPLAINS_BODY
  FALSE (it is `Axiom biology_covers_body` restated): an empty-domain biology does not explain
  a body whose kernel is everything. -/
theorem BIOLOGY_EXPLAINS_BODY_false :
    ¬ ∀ (bio : Biology) (b : Body), FullyExplains bio.sys b.sys :=
  fun h => h emptyBio fullKernelBody 0 trivial

/-- ORACLE: 03-symbol-triangle/HumanTriple.v : BIOLOGY_CANNOT_EXPLAIN_MIND
  FALSE: a mind with empty kernel is fully explained by anything. -/
theorem BIOLOGY_CANNOT_EXPLAIN_MIND_false :
    ¬ ∀ (bio : Biology) (m : Mind), ¬ FullyExplains bio.sys m.sys :=
  fun h => h emptyBio emptyKernelMind (fun _ hp => False.elim hp)

/-- ORACLE: 03-symbol-triangle/HumanTriple.v : HARD_PROBLEM_IS_STRUCTURAL
  FALSE: a mind with empty kernel has no kernel element (and explains itself). -/
theorem HARD_PROBLEM_IS_STRUCTURAL_false :
    ¬ ∀ m : Mind, (∃ p, m.sys.kernel p) ∧ ¬ SelfExplains m.sys ∧ ¬ FullyExplains m.sys m.sys :=
  fun h => let ⟨_, hp⟩ := (h emptyKernelMind).1; False.elim hp

/-- ORACLE: 03-symbol-triangle/HumanTriple.v : HUMAN_TRIPLE
  FALSE: its fifth conjunct is `BIOLOGY_EXPLAINS_BODY`. -/
theorem HUMAN_TRIPLE_false :
    ¬ ((∀ b : Body, b.zone = Cause) ∧ (∀ m : Mind, m.zone = Effect) ∧
      (∀ h : HumanBeing, h.zone = Observer) ∧
      (∀ h : HumanBeing, h.zone ≠ h.body.zone ∧ h.zone ≠ h.mind.zone) ∧
      (∀ (bio : Biology) (b : Body), FullyExplains bio.sys b.sys) ∧
      (∀ (bio : Biology) (m : Mind), ¬ FullyExplains bio.sys m.sys) ∧
      (∀ m : Mind, (∃ p, m.sys.kernel p) ∧ ¬ SelfExplains m.sys)) :=
  fun h => BIOLOGY_EXPLAINS_BODY_false h.2.2.2.2.1

/-- The six axioms of `HumanTriple.v` (`body_has_kernel`, `biology_covers_body`,
  `mind_has_kernel`, `finite_cannot_explain_infinite`, `mind_cannot_self_explain`,
  `biology_is_finite`) are each false. -/
theorem axioms_refuted :
    (¬ ∀ b : Body, ∃ p, b.sys.kernel p) ∧
    (¬ ∀ (bio : Biology) (b : Body), FullyExplains bio.sys b.sys) ∧
    (¬ ∀ m : Mind, ∃ p, m.sys.kernel p) ∧
    (¬ ∀ F S : FormalSystem, IsFinite F → IsInfinite S → ¬ FullyExplains F S) ∧
    (¬ ∀ m : Mind, ¬ SelfExplains m.sys) ∧
    (¬ ∀ bio : Biology, IsFinite bio.sys) :=
  ⟨fun h => let ⟨_, hp⟩ := h emptyBody; hp, BIOLOGY_EXPLAINS_BODY_false,
   fun h => let ⟨_, hp⟩ := h emptyKernelMind; False.elim hp,
   fun h => h emptyBio.sys emptyKernelMind.sys ⟨0, fun _ _ hp => hp⟩ emptyKernelMind.infinite
     (fun _ hp => False.elim hp),
   fun h => h emptyKernelMind (fun _ hp => False.elim hp),
   fun h => let ⟨n, hn⟩ := h fullBio; hn n (Nat.le_refl n) trivial⟩

end TDLean.Symbols.CoqCover44
