/-
  TDLean.AIML.Agents -- the "coding agent invariant" (`ai-ml/AgentInvariant.v`), the
  explorer chatbot spec (`ai-ml/explorer.v`) and the generated Stratum pipeline
  (`ai-ml/agent_pipeline.v`).

  ORACLE: ai-ml/AgentInvariant.v, ai-ml/explorer.v, ai-ml/agent_pipeline.v

  WHAT THE ROCQ FILES DO. `AgentInvariant.v` declares 10 `Parameter`s (vectors, algebras,
  transforms, `residual`, `compose`, `in_span`, ...) and 3 `Axiom`s
  (`span_closed_under_addition`, `compose_residual_additive`, `tower_domain_in_span`), and
  builds a "tower" of formal systems `tower_tfs` whose step is
  `domain' = domain ∨ kernel`, `kernel' = kernel ∧ ¬ domain`. `explorer.v` is a chatbot
  state machine (enumerations and lookup tables) with six "system invariants", of which it
  proves four. `agent_pipeline.v` is compiler output: literal rational inequalities
  (`9/10 ≥ 1/128`, `1 ≥ 1/3`, ...) and identity string transforms.

  FINDINGS.
  * The tower is **stationary** (`tower_domain_iff`, `tower_kernel_succ_empty`): since
    `kernel ⊆ domain`, the step leaves the domain unchanged and empties the kernel at once.
    "Progress: the agent can always learn more" (`AgentInvariant.v:232`) is therefore
    vacuous: the advanced agent's transforms are exactly the transforms whose residual is
    in the span, at every level (`advance_transforms_iff`).
  * `AgentInvariant.v:275 Axiom tower_domain_in_span` is a **theorem**
    (`tower_domain_in_span`); `AGENT_INVARIANT` holds with only the two SpectralAlgebra
    hypotheses (additive residuals, span closed under addition), here explicit hypotheses
    (`agent_invariant`). The axiom set is consistent (all hypotheses hold with
    `in_span := True`).
  * `explorer.v:480` invariant I5 (`return_function_honored`: "crystallize is never forced
    when entity is low") is stated but never proved, and it is **false** for the turns
    `build_turn` produces: world `Hunger` selects `Crystallize` whatever the factors are
    (`return_function_violated`).
-/
import Mathlib.Logic.Basic
import Mathlib.Data.Nat.Notation

namespace TDLean.AIML.Agents

/-! ## The formal-system tower (shared with `TDLean.AIML.Memory`) -/

/-- A formal system on `α`: a domain and a kernel contained in it (`TransformFS` in
  `AgentInvariant.v`, `MemFormalSystem` in `MemoryTriple.v`). -/
structure FormalSys (α : Type*) where
  domain : α → Prop
  kernel : α → Prop
  kernel_in_domain : ∀ t, kernel t → domain t

/-- The tower step: `domain' = domain ∨ kernel`, `kernel' = kernel ∧ ¬ domain`. -/
def FormalSys.step {α : Type*} (F : FormalSys α) : FormalSys α where
  domain t := F.domain t ∨ F.kernel t
  kernel t := F.kernel t ∧ ¬ F.domain t
  kernel_in_domain _ h := Or.inr h.1

/-- `tower_tfs F0 n`: `n` tower steps from `F0`. -/
def tower {α : Type*} (F0 : FormalSys α) : ℕ → FormalSys α
  | 0 => F0
  | n + 1 => (tower F0 n).step

/-- **The tower is stationary on domains**: every level has the domain of `F0`.
  ORACLE: ai-ml/AgentInvariant.v : domain_monotone, base_domain_in_tower -/
theorem tower_domain_iff {α : Type*} (F0 : FormalSys α) (n : ℕ) (t : α) :
    (tower F0 n).domain t ↔ F0.domain t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tower F0 n).domain t ∨ (tower F0 n).kernel t ↔ _
    exact ⟨fun h => h.elim ih.1 fun hk => ih.1 ((tower F0 n).kernel_in_domain t hk),
      fun h => Or.inl (ih.2 h)⟩

/-- **The kernel is empty from level 1 on** (the kernel is inside the domain, so
  `kernel ∧ ¬ domain` is empty); "vanishing unit" moves nothing.
  ORACLE: ai-ml/AgentInvariant.v : vanishing_unit, advance_expands_with_kernel -/
theorem tower_kernel_succ_empty {α : Type*} (F0 : FormalSys α) (n : ℕ) (t : α) :
    ¬ (tower F0 (n + 1)).kernel t := fun h =>
  h.2 ((tower F0 n).kernel_in_domain t h.1)

/-! ## The agent invariant -/

section Agent

variable {Transform RVec Alg Eps : Type*} (residual : Transform → RVec)
  (inSpan : Alg → Eps → RVec → Prop)

/-- A coding agent (`Agent` in `AgentInvariant.v`): transforms, a level, an algebra, a
  tolerance, and a formal system whose domain is "residual in the span". -/
structure Agent where
  transforms : Transform → Prop
  level : ℕ
  algebra : Alg
  eps : Eps
  formal : FormalSys Transform
  domain_iff_in_span : ∀ t, formal.domain t ↔ inSpan algebra eps (residual t)

variable {residual inSpan}

/-- `spectrally_sound`: transforms have residual in the span, the set of transforms is
  nonempty and not everything. -/
def SpectrallySound (A : Agent residual inSpan) : Prop :=
  (∀ t, A.transforms t → inSpan A.algebra A.eps (residual t)) ∧
    (∃ t, A.transforms t) ∧ (∃ t, ¬ A.transforms t)

/-- `advance_agent`: transforms become the domain at level `n + 1`. -/
def advance (A : Agent residual inSpan) : Agent residual inSpan :=
  { A with
    transforms := fun t => (tower A.formal (A.level + 1)).domain t
    level := A.level + 1 }

/-- **`tower_domain_in_span` is a theorem**, not an axiom.
  ORACLE: ai-ml/AgentInvariant.v : tower_domain_in_span -/
theorem tower_domain_in_span (A : Agent residual inSpan) (t : Transform) (n : ℕ) :
    (tower A.formal n).domain t ↔ inSpan A.algebra A.eps (residual t) :=
  (tower_domain_iff A.formal n t).trans (A.domain_iff_in_span t)

/-- **Advancing changes nothing**: the advanced agent's transforms are exactly those with
  residual in the span (the level plays no role).
  ORACLE: ai-ml/AgentInvariant.v : advance_preserves_transforms -/
theorem advance_transforms_iff (A : Agent residual inSpan) (t : Transform) :
    (advance A).transforms t ↔ inSpan A.algebra A.eps (residual t) :=
  tower_domain_in_span A t (A.level + 1)

/-- `tower_preservation`: a sound agent's transforms are in the domain at level `n + 1`.
  ORACLE: ai-ml/AgentInvariant.v : tower_preservation, in_span_implies_domain -/
theorem tower_preservation (A : Agent residual inSpan) (hA : SpectrallySound A)
    {t : Transform} (ht : A.transforms t) : (tower A.formal (A.level + 1)).domain t :=
  (tower_domain_in_span A t _).2 (hA.1 t ht)

/-- `advance_is_sound`, proved without `tower_domain_in_span` as an axiom.
  ORACLE: ai-ml/AgentInvariant.v : advance_is_sound -/
theorem advance_is_sound (A : Agent residual inSpan) (hA : SpectrallySound A)
    (hinc : ∃ t, ¬ (tower A.formal (A.level + 1)).domain t) :
    SpectrallySound (advance A) := by
  obtain ⟨t0, ht0⟩ := hA.2.1
  refine ⟨fun t ht => (advance_transforms_iff A t).1 ht, ⟨t0, ?_⟩, hinc⟩
  exact tower_preservation A hA ht0

/-- **`AGENT_INVARIANT`**, with the two SpectralAlgebra axioms as explicit hypotheses
  (`hadd`: residuals of compositions add; `hclosed`: the span is closed under addition).
  ORACLE: ai-ml/AgentInvariant.v : AGENT_INVARIANT, composition_safety,
  span_closed_under_addition, compose_residual_additive -/
theorem agent_invariant (add : RVec → RVec → RVec) (compose : Transform → Transform → Transform)
    (hclosed : ∀ (a : Alg) (e : Eps) v w, inSpan a e v → inSpan a e w → inSpan a e (add v w))
    (hadd : ∀ t₁ t₂, residual (compose t₁ t₂) = add (residual t₁) (residual t₂))
    (A : Agent residual inSpan) (hA : SpectrallySound A)
    (hinc : ∃ t, ¬ (tower A.formal (A.level + 1)).domain t) :
    (∀ t, A.transforms t → (tower A.formal (A.level + 1)).domain t) ∧
    (∀ t₁ t₂, A.transforms t₁ → A.transforms t₂ →
      inSpan A.algebra A.eps (residual (compose t₁ t₂))) ∧
    SpectrallySound (advance A) :=
  ⟨fun _ ht => tower_preservation A hA ht,
    fun t₁ t₂ h₁ h₂ => hadd t₁ t₂ ▸ hclosed _ _ _ _ (hA.1 t₁ h₁) (hA.1 t₂ h₂),
    advance_is_sound A hA hinc⟩

end Agent

/-! ## The explorer spec: invariant I5 fails -/

/-- The ten worlds of `explorer.v`. -/
inductive WorldState
  | hell | hunger | animality | asura | humanity | heaven | learning | realization
  | bodhisattva | buddhahood
  deriving DecidableEq

/-- Perturbation types of `explorer.v`. -/
inductive Perturbation
  | none | extend | challenge | return_ | crystallize
  deriving DecidableEq

/-- `select_perturbation` (`explorer.v:263`); it ignores the factors argument. -/
def selectPerturbation : WorldState → Perturbation
  | .hell => .return_ | .hunger => .crystallize | .animality => .challenge
  | .asura => .return_ | .humanity => .extend | .heaven => .challenge
  | .learning => .extend | .realization => .crystallize | .bodhisattva => .extend
  | .buddhahood => .none

/-- **Invariant I5 (`return_function_honored`) is false for `build_turn`**: the response
  perturbation of `build_turn` is `select_perturbation w f`, which ignores the factors, so a
  moment in world `Hunger` with entity `EnergyLow` gets `Crystallize`, and
  `Hunger ≠ Realization`. (`buddhahood_unit_perturbation` is the last clause.)
  ORACLE: ai-ml/explorer.v : return_function_honored, build_turn,
  buddhahood_unit_perturbation -/
theorem return_function_violated :
    ¬ ∀ w, selectPerturbation w ≠ .crystallize ∨ w = .realization := fun h => by
  rcases h .hunger with h | h <;> simp [selectPerturbation] at h

/-- `buddhahood_unit_perturbation` (confirmed, a table lookup).
  ORACLE: ai-ml/explorer.v : buddhahood_unit_perturbation, unit_perturbation_holds -/
theorem buddhahood_unit_perturbation : selectPerturbation .buddhahood = .none := rfl

end TDLean.AIML.Agents
