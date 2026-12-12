/-
  TDLean.Packages.Stratum -- the Stratum package (`packages/Stratum/`): Gödel systems with
  no Gödel theorem, and a "sound" type theory whose preservation fails.

  ORACLE: packages/Stratum/StratumTypes.v, packages/Stratum/StratumCore.v

  (`packages/Stratum/TowerConstruction.v` is already ported in
  `TDLean/Spectral/TowerConstruction.lean`: the tower is constant from step 1.)

  WHAT THE ROCQ FILES PROVE.
  * `StratumTypes.v`: a record `GodelSystem` (`provable`, `encode : Prop → ℕ`, `truth`,
    soundness `provable ⊆ truth`, `truth (encode P) ↔ P`), `EffectProof G P :=
    provable (encode P)`, `CauseProof G P := P ∧ ¬ EffectProof G P`, and one-line
    consequences (exclusivity, effect proofs are true, trichotomy by `classic`). All
    confirmed. It defines `has_godel_sentence` and `consistent` but never proves the
    former; it is in fact independent: the complete system (`provable := truth`) is
    consistent and has no Gödel sentence (`complete_system`). No incompleteness theorem is
    present in the package.
  * `StratumCore.v`: a typing judgment `HasType` and a reduction `Reduces` over a term
    language; the banner says it proves "type soundness". No soundness statement exists,
    and **preservation is false**: `RedBeta` reduces `(fun x:ℕ => x) 5` to the bare body
    `x` (the rule has no substitution), which is untypeable in the empty context
    (`preservation_false`). Its `#[local] Parameter G : GodelSystem` is a global axiom
    (banner: "Parameters: 0").
-/
import Mathlib.Logic.Basic
import Mathlib.Order.Basic

namespace TDLean.Packages.Stratum

/-! ## `StratumTypes.v` -/

/-- ORACLE: packages/Stratum/StratumTypes.v : GodelSystem (identical record in
  05-higher-symbols/TheoryTower.v and StratumCore.v) -/
structure GodelSystem where
  provable : ℕ → Prop
  encode : Prop → ℕ
  truth : ℕ → Prop
  soundness : ∀ n, provable n → truth n
  encode_truth : ∀ P, truth (encode P) ↔ P

/-- ORACLE: packages/Stratum/StratumTypes.v : EffectProof -/
def EffectProof (G : GodelSystem) (P : Prop) : Prop := G.provable (G.encode P)

/-- ORACLE: packages/Stratum/StratumTypes.v : CauseProof -/
def CauseProof (G : GodelSystem) (P : Prop) : Prop := P ∧ ¬ G.provable (G.encode P)

/-- ORACLE: packages/Stratum/StratumTypes.v : consistent -/
def Consistent (G : GodelSystem) : Prop := ∃ P : Prop, ¬ G.provable (G.encode P)

/-- ORACLE: packages/Stratum/StratumTypes.v : has_godel_sentence -/
def HasGodelSentence (G : GodelSystem) : Prop := ∃ P : Prop, CauseProof G P

/-- The one-line consequences of the record, together.
  ORACLE: packages/Stratum/StratumTypes.v : effect_cause_exclusive, effect_proof_is_true,
  cause_proof_is_true, cause_proof_is_unprovable, cause_proof_not_in_effect,
  stratum_proof_trichotomy, false_has_no_proof, unprovable_true_is_godel,
  cause_proof_true_part_lifts, stratum_type_system_properties -/
theorem stratum_basics (G : GodelSystem) (P Q : Prop) :
    (EffectProof G P → ¬ CauseProof G P) ∧ (EffectProof G P → P) ∧
    (CauseProof G P → P ∧ ¬ EffectProof G P) ∧ (P → EffectProof G P ∨ CauseProof G P) ∧
    (¬ P → ¬ EffectProof G P ∧ ¬ CauseProof G P) ∧
    (CauseProof G P → (P → Q) → ¬ EffectProof G Q → CauseProof G Q) := by
  have eff : EffectProof G P → P := fun h => (G.encode_truth P).1 (G.soundness _ h)
  refine ⟨fun he hc => hc.2 he, eff, fun h => h, fun hp => ?_, fun hn => ⟨fun he => hn (eff he),
    fun hc => hn hc.1⟩, fun hc hpq hq => ⟨hpq hc.1, hq⟩⟩
  by_cases h : G.provable (G.encode P)
  · exact Or.inl h
  · exact Or.inr ⟨hp, h⟩

open Classical in
/-- The complete Gödel system: `provable := truth`, with `encode` the classical indicator.
  (Inhabiting `GodelSystem` at all needs `encode` to decide every `Prop`.) -/
noncomputable def completeSystem : GodelSystem where
  provable n := n = 1
  encode P := if P then 1 else 0
  truth n := n = 1
  soundness _ h := h
  encode_truth P := by by_cases h : P <;> simp [h]

/-- **`has_godel_sentence` is independent of the record** (absent in Rocq, which defines
  it and never proves it): the complete system is consistent and has no Gödel sentence.
  So nothing in `Stratum` is an incompleteness theorem.
  ORACLE: packages/Stratum/StratumTypes.v : has_godel_sentence, consistent -/
theorem complete_system : Consistent completeSystem ∧ ¬ HasGodelSentence completeSystem := by
  refine ⟨⟨False, fun h => ?_⟩, fun ⟨P, hP, hn⟩ => hn ?_⟩
  · exact (completeSystem.encode_truth False).1 h
  · exact (completeSystem.encode_truth P).2 hP

/-! ## `StratumCore.v` -- preservation fails -/

/-- The fragment of `StratumCore.v`'s `BaseType` used below. -/
inductive BaseType | tNat | tUnit
  deriving DecidableEq

/-- The fragment of `StratumType` used below.
  ORACLE: packages/Stratum/StratumCore.v : StratumType -/
inductive Ty | base : BaseType → Ty | arrow : Ty → Ty → Ty
  deriving DecidableEq

/-- The fragment of `Term` used below.
  ORACLE: packages/Stratum/StratumCore.v : Term -/
inductive Term | var : ℕ → Term | nat : ℕ → Term | unit : Term
  | abs : ℕ → Ty → Term → Term | app : Term → Term → Term

/-- ORACLE: packages/Stratum/StratumCore.v : lookup -/
def lookup : List (ℕ × Ty) → ℕ → Option Ty
  | [], _ => none
  | (y, T) :: rest, x => if x = y then some T else lookup rest x

/-- The typing rules of the fragment, verbatim (`TyVar`, `TyNat`, `TyUnit`, `TyAbs`,
  `TyApp`). In the full calculus these are also the only rules for these term formers.
  ORACLE: packages/Stratum/StratumCore.v : HasType -/
inductive HasType : List (ℕ × Ty) → Term → Ty → Prop
  | var {ctx x T} : lookup ctx x = some T → HasType ctx (.var x) T
  | nat {ctx n} : HasType ctx (.nat n) (.base .tNat)
  | unit {ctx} : HasType ctx .unit (.base .tUnit)
  | abs {ctx x A B e} : HasType ((x, A) :: ctx) e B → HasType ctx (.abs x A e) (.arrow A B)
  | app {ctx f e A B} : HasType ctx f (.arrow A B) → HasType ctx e A → HasType ctx (.app f e) B

/-- `RedBeta`, verbatim: "simplified: no substitution here".
  ORACLE: packages/Stratum/StratumCore.v : Reduces -/
inductive Reduces : Term → Term → Prop
  | beta {x A e v} : Reduces (.app (.abs x A e) v) e

/-- **Subject reduction fails** (the banner claims "type soundness"; no soundness theorem
  is stated): `(fun x:ℕ => x) 5 : ℕ` in the empty context reduces by `RedBeta` to the
  free variable `x`, which has no type there. (In the full calculus, `RedReflect` also
  breaks it: `reflect P : Proof P` reduces to `tt : Unit`.)
  ORACLE: packages/Stratum/StratumCore.v : Reduces, HasType, axiom_is_a_value -/
theorem preservation_false :
    ¬ ∀ e e' T, HasType [] e T → Reduces e e' → HasType [] e' T := by
  intro h
  have ht : HasType [] (.app (.abs 0 (.base .tNat) (.var 0)) (.nat 5)) (.base .tNat) :=
    .app (.abs (.var (by simp [lookup]))) .nat
  cases h _ _ _ ht .beta with
  | var hl => simp [lookup] at hl

end TDLean.Packages.Stratum
