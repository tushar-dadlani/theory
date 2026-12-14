/-
  TDLean.AIML.Language -- the language-theory files of `ai-ml/`.

  ORACLE: ai-ml/LanguageFunctor.v, ai-ml/Language.v, ai-ml/gen_lang_model.v

  WHAT THE ROCQ FILES DO. `LanguageFunctor.v` models each programming language as a partial
  "collapse" functor from a 7-construct substrate; the kernel (constructs mapped to `None`)
  is the language's structural exception set. `Language.v` is a dependent typing judgment
  `has_type` for a "Stratum DSL" with soundness theorems. `gen_lang_model.v` is a narrative
  coinductive file.

  FINDINGS.
  * `LanguageFunctor.v` is genuine finite combinatorics and ports cleanly (`kernel_*`,
    `kernel_size`, `language_incompleteness_order`, adjustments, `language_derivation_master`),
    all by `decide`. NOTE: the file's header banner claims `ker(F_SQL)` has 3 elements, but
    the proved `kernel_SQL`/`sql_kernel_size` give 2 ({Cause, Lift}); the theorems (ported)
    are correct, the banner overstates.
  * `Language.v` trust levels form a genuine meet-semilattice (`trust_min_le_left/right`,
    commutative, idempotent) — ported by `decide`.
  * `Language.v : type_zone_partition` is **false** (and `Admitted`): it claims every term in
    every context is typable in some zone, but a free variable in the empty context is
    untypable. Refuted (`type_zone_partition_false`) over a faithful typing fragment; the
    soundness theorems (`zone_preservation`, `consume_invalidates`, `classify_exhaustive`,
    `io_outward_requires_located`) are genuine single-constructor inversions, ported.
  * `gen_lang_model.v` has no mathematical content: its theorems are structure-field
    projections over a coinductive witness stream, and `standard_lm_cannot_close_gap` is an
    `Admitted` claim about equality of two such streams, independent of the abstract fields
    (not ported).
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.AIML.Language

set_option linter.unusedVariables false

/-! ## I. The collapse functor and language kernels (LanguageFunctor.v) -/

/-- The 7 substrate constructs. Coq `SubstrateConstruct`. -/
inductive Sub where
  | Effect | Cause | Reflect | Axiom | Lift | Observer | Unlocated
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sub :=
  ⟨Sub.enumList, fun x => List.mem_of_getElem? (Sub.enumList_getElem?_ctorIdx_eq x)⟩

open Sub

inductive RustC where | Fn | Unsafe | Extern | BorrowScope | FFI deriving DecidableEq
inductive PyC where | Def | Raise | Import deriving DecidableEq
inductive CoqC where | Theorem | Axiom | Admit | Section deriving DecidableEq
inductive SQLC where | Query | Procedure | Transaction deriving DecidableEq

/-- Coq `Collapse_Rust`. -/
def collapseRust : Sub → Option RustC
  | Effect => some .Fn | Cause => none | Reflect => some .Fn | Axiom => some .Extern
  | Lift => some .FFI | Observer => some .BorrowScope | Unlocated => some .Extern
/-- Coq `Collapse_Python`. -/
def collapsePy : Sub → Option PyC
  | Effect => some .Def | Cause => none | Reflect => some .Def | Axiom => some .Raise
  | Lift => none | Observer => none | Unlocated => some .Import
/-- Coq `Collapse_Coq`. -/
def collapseCoq : Sub → Option CoqC
  | Effect => some .Theorem | Cause => some .Axiom | Reflect => some .Theorem
  | Axiom => some .Axiom | Lift => some .Admit | Observer => some .Section | Unlocated => none
/-- Coq `Collapse_SQL`. -/
def collapseSQL : Sub → Option SQLC
  | Effect => some .Query | Cause => none | Reflect => some .Query | Axiom => some .Procedure
  | Lift => none | Observer => some .Transaction | Unlocated => some .Procedure

/-- A construct is in the kernel when it maps to `none`. Coq `kernel`. -/
abbrev inKernel {L : Type} (F : Sub → Option L) (c : Sub) : Prop := F c = none

/-- Coq `count_none`. -/
def countNone {L : Type} : Option L → ℕ | none => 1 | some _ => 0
/-- Coq `kernel_size`. -/
def kernelSize {L : Type} (F : Sub → Option L) : ℕ :=
  countNone (F Effect) + countNone (F Cause) + countNone (F Reflect) + countNone (F Axiom)
    + countNone (F Lift) + countNone (F Observer) + countNone (F Unlocated)

/-- **Language kernels, computed exactly.** Stratum (identity) has empty kernel; Rust and
  Coq miss one construct, SQL two, Python three.
  ORACLE: ai-ml/LanguageFunctor.v : kernel_Rust, kernel_Python, kernel_Coq, kernel_SQL -/
theorem kernels :
    (∀ c, inKernel collapseRust c ↔ c = Cause) ∧
    (∀ c, inKernel collapsePy c ↔ (c = Cause ∨ c = Lift ∨ c = Observer)) ∧
    (∀ c, inKernel collapseCoq c ↔ c = Unlocated) ∧
    (∀ c, inKernel collapseSQL c ↔ (c = Cause ∨ c = Lift)) := by decide

/-- **Kernel sizes are totally ordered: Rust = Coq (1) < SQL (2) < Python (3).**
  ORACLE: ai-ml/LanguageFunctor.v : rust_kernel_size, coq_kernel_size, sql_kernel_size,
  python_kernel_size, language_incompleteness_order, language_derivation_master -/
theorem kernel_size_order :
    kernelSize collapseRust = 1 ∧ kernelSize collapseCoq = 1 ∧
    kernelSize collapseSQL = 2 ∧ kernelSize collapsePy = 3 ∧
    kernelSize collapseRust < kernelSize collapseSQL ∧
    kernelSize collapseSQL < kernelSize collapsePy := by decide

/-- Rust extended with a first-class cause type (Coq `Collapse_Rust_Plus`). -/
def collapseRustPlus : Sub → Option (RustC ⊕ Unit)
  | Cause => some (.inr ()) | Effect => some (.inl .Fn) | Reflect => some (.inl .Fn)
  | Axiom => some (.inl .Extern) | Lift => some (.inl .FFI)
  | Observer => some (.inl .BorrowScope) | Unlocated => some (.inl .Extern)

/-- **An adjustment closes the kernel**: `Rust⁺` has empty kernel.
  ORACLE: ai-ml/LanguageFunctor.v : rust_plus_smaller_kernel, rust_plus_reduces_kernel -/
theorem rust_plus_empty_kernel : ∀ c, ¬ inKernel collapseRustPlus c := by decide

/-! ## II. Trust levels form a meet-semilattice (Language.v) -/

/-- Coq `TrustLevel`. -/
inductive Trust where | High | Medium | Low | CauseZone deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Trust :=
  ⟨Trust.enumList, fun x => List.mem_of_getElem? (Trust.enumList_getElem?_ctorIdx_eq x)⟩

open Trust

/-- Coq `trust_le`, as a Bool predicate. -/
def trustLe : Trust → Trust → Bool
  | CauseZone, _ => true
  | Low, CauseZone => false
  | Low, _ => true
  | Medium, High => true | Medium, Medium => true | Medium, _ => false
  | High, High => true | High, _ => false

/-- Coq `trust_min`. -/
def trustMin : Trust → Trust → Trust
  | CauseZone, _ => CauseZone | _, CauseZone => CauseZone
  | Low, _ => Low | _, Low => Low
  | Medium, _ => Medium | _, Medium => Medium
  | High, High => High

/-- **`trust_min` is the meet**: below both arguments, commutative, idempotent.
  ORACLE: ai-ml/Language.v : trust_min_le_left, trust_min_le_right, trust_min_commutative,
  trust_min_idempotent -/
theorem trust_min_meet :
    (∀ a b, trustLe (trustMin a b) a) ∧ (∀ a b, trustLe (trustMin a b) b) ∧
    (∀ a b, trustMin a b = trustMin b a) ∧ (∀ a, trustMin a a = a) := by decide

/-! ## III. The Stratum typing judgment — a faithful fragment (Language.v) -/

/-- Coq `SType` (fragment). -/
inductive SType where
  | TUnit | TString | TObserver | TCause
  | TLocated (_ : SType) | TEffect (_ : SType) | TUnlocated (_ : SType) | TStrata (_ : ℕ)
  deriving DecidableEq

/-- Coq `LinState`. -/
inductive Lin where | Available | Consumed deriving DecidableEq

/-- Coq `STerm` (fragment). -/
inductive STerm where
  | SLitUnit
  | SVar (name : String)
  | SEffectNew (v : STerm) (dEff : ℤ) (obs : String)
  | SConsume (cause : String)
  | SClassify (scrut : String) (arms : List STerm)
  | SCrossOut (src : STerm)

open STerm SType

abbrev Ctx := List (String × SType × ℤ × Lin)

/-- Coq `lookup`. -/
def lookup : Ctx → String → Option (SType × ℤ × Lin)
  | [], _ => none
  | (n, ty, d, ls) :: rest, name => if n = name then some (ty, d, ls) else lookup rest name

/-- The typing judgment `HasType iez G e T d`, parameterised by the effect-zone relation
  `iez` (Coq's `in_effect_zone`, left abstract). Faithful fragment of Coq `has_type`. -/
inductive HasType (iez : ℤ → ℤ → Prop) : Ctx → STerm → SType → ℤ → Prop
  | T_Unit {G d} : HasType iez G SLitUnit TUnit d
  | T_Var {G x T d} : lookup G x = some (T, d, Lin.Available) → HasType iez G (SVar x) T d
  | T_Effect {G v T dEff obs dObs} :
      HasType iez G v T dEff →
      lookup G obs = some (TObserver, dObs, Lin.Available) →
      iez dEff dObs →
      HasType iez G (SEffectNew v dEff obs) (TEffect T) dEff
  | T_Consume {G cause d} :
      lookup G cause = some (TCause, d, Lin.Available) →
      HasType iez G (SConsume cause) TUnit d
  | T_Classify {G scrut arms T n d} :
      lookup G scrut = some (TStrata n, d, Lin.Available) →
      arms.length = n →
      (∀ arm ∈ arms, HasType iez G arm T d) →
      HasType iez G (SClassify scrut arms) T d
  | T_CrossOut {G src T d} :
      HasType iez G src (TLocated T) d →
      HasType iez G (SCrossOut src) TUnit d

variable {iez : ℤ → ℤ → Prop}

/-- **Zone preservation**: a well-typed effect carries an in-zone observer.
  ORACLE: ai-ml/Language.v : zone_preservation -/
theorem zone_preservation {G v T dEff obs}
    (h : HasType iez G (SEffectNew v dEff obs) (TEffect T) dEff) :
    ∃ dObs, lookup G obs = some (TObserver, dObs, Lin.Available) ∧ iez dEff dObs := by
  cases h with | T_Effect _ hl hz => exact ⟨_, hl, hz⟩

/-- **Consume invalidates**: a well-typed `consume` had an available cause.
  ORACLE: ai-ml/Language.v : consume_invalidates -/
theorem consume_invalidates {G cause d}
    (h : HasType iez G (SConsume cause) TUnit d) :
    lookup G cause = some (TCause, d, Lin.Available) := by
  cases h with | T_Consume hl => exact hl

/-- **Classify is exhaustive**: arm count equals the number of strata variants.
  ORACLE: ai-ml/Language.v : classify_exhaustive -/
theorem classify_exhaustive {G scrut arms T d}
    (h : HasType iez G (SClassify scrut arms) T d) :
    ∃ n, lookup G scrut = some (TStrata n, d, Lin.Available) ∧ arms.length = n := by
  cases h with | T_Classify hl hlen _ => exact ⟨_, hl, hlen⟩

/-- **IO outward requires a located value.**
  ORACLE: ai-ml/Language.v : io_outward_requires_located -/
theorem io_outward_requires_located {G src d}
    (h : HasType iez G (SCrossOut src) TUnit d) :
    ∃ T, HasType iez G src (TLocated T) d := by
  cases h with | T_CrossOut hs => exact ⟨_, hs⟩

/-- A free variable in the empty context is untypable (no rule applies). -/
theorem svar_empty_untypable (x : String) (T : SType) (d : ℤ) :
    ¬ HasType iez [] (SVar x) T d := by
  intro h
  cases h with | T_Var hl => simp [lookup] at hl

/-- **`type_zone_partition` is false.** It claims every term in every context falls into
  one of the zones (Located / Unlocated / Cause / other-typed), but `SVar "x"` in the empty
  context is untypable, so no disjunct holds.
  ORACLE: ai-ml/Language.v : type_zone_partition -/
theorem type_zone_partition_false :
    ¬ ∀ (G : Ctx) (e : STerm) (d : ℤ),
        (∃ T, HasType iez G e (TLocated T) d) ∨
        (∃ T, HasType iez G e (TUnlocated T) d) ∨
        (HasType iez G e TCause d) ∨
        (∃ T, HasType iez G e T d ∧ T ≠ TLocated T) := by
  intro h
  rcases h [] (SVar "x") 0 with ⟨T, hT⟩ | ⟨T, hT⟩ | hT | ⟨T, hT, _⟩ <;>
    exact svar_empty_untypable "x" _ _ hT

end TDLean.AIML.Language
