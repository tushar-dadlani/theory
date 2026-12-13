/-
  TDLean.Packages.CoqCover4 -- the unnamed results of `packages/Stratum/StratumCore.v`
  (phase 2 of the Coq migration).

  The full kind/type/term grammar of `StratumCore.v` and its typing judgment `HasType`,
  transcribed verbatim; the `#[local] Parameter G : GodelSystem` becomes an argument. The
  kind facts are computations of `kindOf`; the two "not typeable" facts are inversions
  (`TmAxiom` is typed only by `TyAxiom`/`TyTrichotomyCause`, `TmReflect` only by
  `TyReflect`/`TyTrichotomyEffect`). `lift_is_unique_bridge` is just the rule `TyLift`:
  its name ("unique") is not what it states; the uniqueness actually true is the inversion
  `lift_inversion` (every typing of `TmLift cp ev` comes from `TyLift`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `PackagesWave1`.
-/
import TDLean.Packages.Stratum

namespace TDLean.Packages.CoqCover4

open TDLean.Packages.Stratum (GodelSystem EffectProof CauseProof)

/-- `StratumCore.v : Kind`. -/
inductive Kind | effect | cause | wall | located | prop
  deriving DecidableEq

/-- `StratumCore.v : Depth`. -/
structure Depth where
  numer : ℕ
  denom : ℕ
  denom_pos : 0 < denom

/-- `StratumCore.v : BaseType`. -/
inductive BaseType | tNat | tBool | tString | tUnit | tVoid

/-- `StratumCore.v : StratumType`. -/
inductive StratumType
  | base : BaseType → StratumType
  | atD : StratumType → Depth → StratumType
  | effect : StratumType → StratumType
  | concrete : StratumType → StratumType
  | arrow : StratumType → StratumType → StratumType
  | prod : StratumType → StratumType → StratumType
  | sum : StratumType → StratumType → StratumType
  | cause : StratumType → StratumType
  | proof : Prop → StratumType
  | causeProof : Prop → StratumType
  | unknownPf : Prop → StratumType
  | located : StratumType → StratumType
  | wall : StratumType → StratumType → StratumType
  | transition : StratumType → StratumType

/-- `StratumCore.v : kindOf`, verbatim (first match wins). -/
def kindOf : StratumType → Kind
  | .base _ => .effect
  | .atD _ _ => .located
  | .effect _ => .effect
  | .concrete _ => .effect
  | .arrow _ B => kindOf B
  | .prod A B =>
    match kindOf A, kindOf B with
    | .effect, .effect => .effect
    | .cause, _ => .cause
    | _, .cause => .cause
    | _, _ => .effect
  | .sum A B =>
    match kindOf A, kindOf B with
    | .effect, .effect => .effect
    | _, _ => .wall
  | .cause _ => .cause
  | .proof _ => .prop
  | .causeProof _ => .cause
  | .unknownPf _ => .wall
  | .located _ => .located
  | .wall _ _ => .wall
  | .transition _ => .effect

/-- `StratumCore.v : Term`. -/
inductive Term
  | var : ℕ → Term
  | nat : ℕ → Term
  | bool : Bool → Term
  | unit : Term
  | abs : ℕ → StratumType → Term → Term
  | app : Term → Term → Term
  | pair : Term → Term → Term
  | fst : Term → Term
  | snd : Term → Term
  | atD : Term → Depth → Term
  | obsGet : Term
  | obsDep : Depth → Term → Term
  | reflect : Prop → Term
  | axiom' : Prop → Term
  | lift : Term → Term → Term
  | obsCause : Term
  | transition : Depth → Term → Term

/-- `StratumCore.v : lookup`. -/
def lookup : List (ℕ × StratumType) → ℕ → Option StratumType
  | [], _ => none
  | (y, T) :: rest, x => if x = y then some T else lookup rest x

/-- `StratumCore.v : HasType`, verbatim, with the section's `G` as a parameter. -/
inductive HasType (G : GodelSystem) : List (ℕ × StratumType) → Term → StratumType → Prop
  | var ctx x T : lookup ctx x = some T → HasType G ctx (.var x) T
  | nat ctx n : HasType G ctx (.nat n) (.base .tNat)
  | bool ctx b : HasType G ctx (.bool b) (.base .tBool)
  | unit ctx : HasType G ctx .unit (.base .tUnit)
  | abs ctx x A B e : HasType G ((x, A) :: ctx) e B → HasType G ctx (.abs x A e) (.arrow A B)
  | app ctx f e A B : HasType G ctx f (.arrow A B) → HasType G ctx e A →
      HasType G ctx (.app f e) B
  | pair ctx e1 e2 A B : HasType G ctx e1 A → HasType G ctx e2 B →
      HasType G ctx (.pair e1 e2) (.prod A B)
  | atD ctx e T d : HasType G ctx e T → HasType G ctx (.atD e d) (.atD T d)
  | reflect ctx P : EffectProof G P → HasType G ctx (.reflect P) (.proof P)
  | axiom' ctx P : CauseProof G P → HasType G ctx (.axiom' P) (.causeProof P)
  | lift ctx cp ev P Q : HasType G ctx cp (.causeProof P) → HasType G ctx ev (.proof (P → Q)) →
      HasType G ctx (.lift cp ev) (.proof Q)
  | trichEffect ctx P : EffectProof G P → HasType G ctx (.reflect P) (.proof P)
  | trichCause ctx P : CauseProof G P → HasType G ctx (.axiom' P) (.causeProof P)
  | obsGet ctx d : HasType G ctx .obsGet (.atD (.base .tUnit) d)
  | obsCause ctx : HasType G ctx .obsCause (.cause (.base .tUnit))

/-- The kind computations of `StratumCore.v` (the `EffectProof`/`CauseProof` hypotheses of
  `reflect_has_prop_kind` / `axiom_has_cause_kind` are unused).
  ORACLE: packages/Stratum/StratumCore.v : cause_proof_has_cause_kind effect_proof_has_prop_kind cause_proof_not_effect_kind reflect_has_prop_kind axiom_has_cause_kind -/
theorem kind_facts (P : Prop) :
    kindOf (.causeProof P) = .cause ∧ kindOf (.proof P) = .prop ∧
    kindOf (.causeProof P) ≠ .effect :=
  ⟨rfl, rfl, fun h => Kind.noConfusion h⟩

/-- `TmAxiom P` never has type `Proof<P>`, `TmReflect P` never has type `cause<Proof<P>>`,
  and `lift` is the rule `TyLift`.
  ORACLE: packages/Stratum/StratumCore.v : cause_proof_not_typeable_as_effect reflect_not_typeable_as_cause lift_is_unique_bridge -/
theorem typing_facts (G : GodelSystem) (ctx : List (ℕ × StratumType)) (P Q : Prop)
    (cp ev : Term) :
    ¬ HasType G ctx (.axiom' P) (.proof P) ∧ ¬ HasType G ctx (.reflect P) (.causeProof P) ∧
    (HasType G ctx cp (.causeProof P) → HasType G ctx ev (.proof (P → Q)) →
      HasType G ctx (.lift cp ev) (.proof Q)) :=
  ⟨fun h => (by cases h), fun h => (by cases h),
    fun h1 h2 => HasType.lift _ _ _ P Q h1 h2⟩

/-- The true "unique bridge" statement: every typing of `TmLift cp ev` is an instance of
  `TyLift` (absent in Rocq). -/
theorem lift_inversion (G : GodelSystem) (ctx : List (ℕ × StratumType)) (cp ev : Term)
    (T : StratumType) (h : HasType G ctx (.lift cp ev) T) :
    ∃ P Q, T = .proof Q ∧ HasType G ctx cp (.causeProof P) ∧ HasType G ctx ev (.proof (P → Q)) := by
  cases h with
  | lift _ _ _ P Q h1 h2 => exact ⟨P, Q, rfl, h1, h2⟩

end TDLean.Packages.CoqCover4
