/-
  TDLean.Foundations.CoqCover7 -- unnamed results of `00-foundations/` (part F3a): the
  logic-shaped files. `closed_info_system.v`, `coinductive_hidden_witness.v`,
  `declared_contradiction.v`, `collapse.v`, `cas_core.v`, `BoundaryTheorem.v`,
  `StructuralAssumption.v`, `ObserverInstability.v`, `mul_as_wit_comp.v`,
  `rays_make_measurement.v`, `generative_law.v`, `first_observation.v`, `ObserverPosition.v`,
  `InvariantHierarchy.v`.

  Each theorem carries the Coq names it accounts for on one `ORACLE:` line. Dispositions of
  the rest: `docs/migration/dispositions/00-foundations.tsv`.
-/
import Mathlib.Data.Stream.Defs
import Mathlib.Data.Stream.Init
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TDLean.Foundations.AxiomSets
import TDLean.Synthesis.Tower
import TDLean.Symbols.Triangle
import TDLean.Symbols.Refutations

namespace TDLean.Foundations.CoqCover7

open TDLean.Synthesis.Tower

/-! ## `closed_info_system.v` -- the stationary tower of `Synthesis.Tower` -/

/-- The limit system has empty kernel (by definition of `IS_limit`).
  ORACLE: 00-foundations/closed_info_system.v : IS_limit_closed -/
theorem IS_limit_closed {α : Type*} (F0 : KSystem α) (e : α) : ¬ F0.limit.kernel e :=
  fun h => h

/-- Every kernel element is in the domain at stage 1; the reachability hypothesis of the
  Coq statement is not needed (`kernel ⊆ domain` is a field).
  ORACLE: 00-foundations/closed_info_system.v : three_things_suffice -/
theorem three_things_suffice {α : Type*} (F0 : KSystem α) (e : α) (hk : F0.kernel e) :
    (F0.tower 1).domain e :=
  (KSystem.tower_domain F0 1 e).2 (F0.kernel_in_domain e hk)

/-! ## `coinductive_hidden_witness.v` -- `MapOperator A` is `Stream' A` -/

/-- Eta for streams. ORACLE: 00-foundations/coinductive_hidden_witness.v : unfold_op_eq -/
theorem unfold_op_eq {A : Type*} (m : Stream' A) : m = Stream'.cons m.head m.tail :=
  (Stream'.eta m).symm

/-- The constant stream absorbs its head. ORACLE: 00-foundations/coinductive_hidden_witness.v : map_absorbs_witness -/
theorem map_absorbs_witness {A : Type*} (x : A) : ∃ op : Stream' A, op = Stream'.cons x op :=
  ⟨Stream'.const x, Stream'.const_eq x⟩

/-! ## `declared_contradiction.v` -/

/-- Two of the four axioms already give `proves F_C False`, classically.
  ORACLE: 00-foundations/declared_contradiction.v : the_contradiction -/
theorem the_contradiction {Sys : Type*} (proves : Sys → Prop → Prop) (F_C : Sys)
    (godel_sentence : Sys → Prop) (F_C_proves_godel : proves F_C (godel_sentence F_C))
    (godel_second : ∀ F, ¬ proves F False → ¬ proves F (godel_sentence F)) :
    proves F_C False := by
  by_contra h
  exact godel_second F_C h F_C_proves_godel

/-- The other two give `¬ proves F_C False`; with `the_contradiction` the four axioms are
  inconsistent (`AxiomSets.DeclaredContradiction.false`).
  ORACLE: 00-foundations/declared_contradiction.v : F_C_consistent -/
theorem F_C_consistent {Sys : Type*} (A : AxiomSets.DeclaredContradiction Sys) :
    ¬ A.proves A.F_C False :=
  A.model_implies_consistent A.F_C A.F_C_has_model

/-! ## `collapse.v` -- collapse states -/

/-- ORACLE: 00-foundations/collapse.v : CollapseState, verbatim (seed as a `Bool`). -/
structure CollapseState where
  rank : ℕ
  seed : Bool
  advance : ℕ

/-- ORACLE: 00-foundations/collapse.v : collapse, verbatim (the stuck context is ignored). -/
def collapse (rank : ℕ) (_stuck seed : Bool) : CollapseState := ⟨rank, seed, rank + 1⟩

/-- ORACLE: 00-foundations/collapse.v : multi_collapse, verbatim. -/
def multiCollapse : ℕ → Bool → List Bool → ℕ
  | rank, _, [] => rank
  | rank, ctx, s :: rest => multiCollapse (collapse rank ctx s).advance s rest

/-- ORACLE: 00-foundations/collapse.v : collapse_advances_rank -/
theorem collapse_advances_rank (rank : ℕ) (stuck seed : Bool) :
    (collapse rank stuck seed).advance > (collapse rank stuck seed).rank :=
  Nat.lt_succ_self rank

/-- `multi_collapse` adds the length of the seed list: the closed form the Coq file proves
  only inside `learning_with_collapse_is_complete`. -/
theorem multiCollapse_eq (seeds : List Bool) : ∀ (rank : ℕ) (ctx : Bool),
    multiCollapse rank ctx seeds = rank + seeds.length := by
  induction seeds with
  | nil => intro rank ctx; rfl
  | cons s rest ih =>
    intro rank ctx
    simp only [multiCollapse, collapse, ih, List.length_cons]
    omega

/-- ORACLE: 00-foundations/collapse.v : multi_collapse_advances -/
theorem multi_collapse_advances (seeds : List Bool) (rank : ℕ) (ctx : Bool) :
    multiCollapse rank ctx seeds ≥ rank := by
  rw [multiCollapse_eq]; exact Nat.le_add_right _ _

/-- ORACLE: 00-foundations/collapse.v : collapse_swap_symmetric -/
theorem collapse_swap_symmetric (rank : ℕ) (stuck seed : Bool) :
    (collapse rank stuck seed).advance = (collapse rank (!stuck) (!seed)).advance := rfl

/-- ORACLE: 00-foundations/collapse.v : learning_with_collapse_is_complete -/
theorem learning_with_collapse_is_complete (target start : ℕ) (_h : start ≤ target) :
    ∃ (seeds : List Bool) (ctx : Bool), multiCollapse start ctx seeds ≥ target :=
  ⟨List.replicate (target - start) false, false, by
    rw [multiCollapse_eq, List.length_replicate]; omega⟩

/-! ## `cas_core.v` -- the axioms as hypotheses -/

/-- The parameters and axioms of `cas_core.v` used by its theorems. `injH` is
  `collision_resistant` for SHA-256; it is refuted for any finite digest type by
  `Tables.not_injective_of_finite_hash`. -/
structure CAS (Data PublicKey PrivateKey Signature : Type*) where
  KeyPair : PublicKey → PrivateKey → Prop
  H : Data → ℕ
  apply_cas : ℕ → ℕ → ℕ
  Sign : PrivateKey → ℕ → Signature
  Verify : PublicKey → ℕ → Signature → Bool
  hash_triple : ℕ → ℕ → ℕ → ℕ
  concat : Data → Data → Data
  sign_unforgeable : ∀ pk m s, Verify pk m s = true → ∃ sk, KeyPair pk sk ∧ s = Sign sk m

namespace CAS

variable {Data PublicKey PrivateKey Signature : Type*}
  (C : CAS Data PublicKey PrivateKey Signature)

/-- ORACLE: 00-foundations/cas_core.v : Receipt (hash algorithm field dropped: unused). -/
structure Receipt (PublicKey Signature : Type*) where
  function : ℕ
  input : ℕ
  output : ℕ
  operator : PublicKey
  sig : Signature

/-- ORACLE: 00-foundations/cas_core.v : receipt_valid, verbatim. -/
def valid (r : Receipt PublicKey Signature) : Prop :=
  C.Verify r.operator (C.hash_triple r.function r.input r.output) r.sig = true ∧
    C.apply_cas r.function r.input = r.output

/-- ORACLE: 00-foundations/cas_core.v : non_repudiation -/
theorem non_repudiation (r : Receipt PublicKey Signature) (h : C.valid r) :
    ∃ sk, C.KeyPair r.operator sk ∧
      r.sig = C.Sign sk (C.hash_triple r.function r.input r.output) :=
  C.sign_unforgeable _ _ _ h.1

/-- Needs no axiom: `apply_cas` is a function.
  ORACLE: 00-foundations/cas_core.v : cross_party_reproducibility -/
theorem cross_party_reproducibility (r1 r2 : Receipt PublicKey Signature) (h1 : C.valid r1)
    (h2 : C.valid r2) (hf : r1.function = r2.function) (hi : r1.input = r2.input) :
    r1.output = r2.output := by
  rw [← h1.2, ← h2.2, hf, hi]

/-- ORACLE: 00-foundations/cas_core.v : seeded_receipt_valid, verbatim. -/
def seededValid (r : Receipt PublicKey Signature) (x seed : Data) : Prop :=
  r.input = C.H (C.concat x seed) ∧ C.valid r

/-- ORACLE: 00-foundations/cas_core.v : seeded_is_deterministic -/
theorem seeded_is_deterministic (r : Receipt PublicKey Signature) (x seed : Data)
    (h : C.seededValid r x seed) : C.valid r := h.2

/-- Uses an injective hash (`collision_resistant`), which no finite digest has
  (`Tables.not_injective_of_finite_hash`); the honest hypothesis is that `H ∘ concat` factors
  through `(H x, H seed)`. ORACLE: 00-foundations/cas_core.v : seeded_cross_party_reproducibility -/
theorem seeded_cross_party_reproducibility (injH : Function.Injective C.H)
    (r1 r2 : Receipt PublicKey Signature) (x1 x2 s1 s2 : Data) (h1 : C.seededValid r1 x1 s1)
    (h2 : C.seededValid r2 x2 s2) (hf : r1.function = r2.function) (hx : C.H x1 = C.H x2)
    (hs : C.H s1 = C.H s2) : r1.output = r2.output := by
  have := injH hx; have := injH hs; subst x2; subst s2
  exact C.cross_party_reproducibility r1 r2 h1.2 h2.2 hf (h1.1.trans h2.1.symm)

end CAS

/-! ## `BoundaryTheorem.v` -- the category of boundary theorems is thin -/

/-- ORACLE: 00-foundations/BoundaryTheorem.v : BoundaryTheorem, verbatim. -/
structure BT where
  problem : Prop
  boundary : Prop
  gap : boundary → problem
  gap_dual : ¬ boundary → ¬ problem

/-- ORACLE: 00-foundations/BoundaryTheorem.v : BTMorphism, verbatim. -/
structure BTMorphism (A B : BT) where
  onBoundary : A.boundary → B.boundary
  onProblem : A.problem → B.problem

/-- Both fields are proofs, so there is at most one morphism between two boundary theorems:
  every category law below is an instance of this. -/
instance (A B : BT) : Subsingleton (BTMorphism A B) := ⟨fun ⟨_, _⟩ ⟨_, _⟩ => rfl⟩

/-- ORACLE: 00-foundations/BoundaryTheorem.v : btmorph_eq -/
theorem btmorph_eq {A B : BT} (f g : BTMorphism A B) (_ : f.onBoundary = g.onBoundary)
    (_ : f.onProblem = g.onProblem) : f = g := Subsingleton.elim f g

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_id, verbatim. -/
def btId (A : BT) : BTMorphism A A := ⟨id, id⟩

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_compose, verbatim. -/
def btComp {A B C : BT} (f : BTMorphism A B) (g : BTMorphism B C) : BTMorphism A C :=
  ⟨g.onBoundary ∘ f.onBoundary, g.onProblem ∘ f.onProblem⟩

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_left_id ; 00-foundations/BoundaryAudit.v : id_proj_hodge -/
theorem bt_left_id {A B : BT} (f : BTMorphism A B) : btComp (btId A) f = f := rfl

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_right_id ; 00-foundations/BoundaryAudit.v : proj_hodge_id -/
theorem bt_right_id {A B : BT} (f : BTMorphism A B) : btComp f (btId B) = f := rfl

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_assoc -/
theorem bt_assoc {A B C D : BT} (f : BTMorphism A B) (g : BTMorphism B C) (h : BTMorphism C D) :
    btComp (btComp f g) h = btComp f (btComp g h) := rfl

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_product (the dual by classical case split). -/
def btProduct (A B : BT) : BT where
  problem := A.problem ∧ B.problem
  boundary := A.boundary ∧ B.boundary
  gap h := ⟨A.gap h.1, B.gap h.2⟩
  gap_dual nb p := nb ⟨by_contra fun h => A.gap_dual h p.1, by_contra fun h => B.gap_dual h p.2⟩

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_proj1, verbatim. -/
def btProj1 (A B : BT) : BTMorphism (btProduct A B) A := ⟨And.left, And.left⟩
/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_proj2, verbatim. -/
def btProj2 (A B : BT) : BTMorphism (btProduct A B) B := ⟨And.right, And.right⟩
/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_pair, verbatim. -/
def btPair {A B C : BT} (f : BTMorphism C A) (g : BTMorphism C B) :
    BTMorphism C (btProduct A B) :=
  ⟨fun b => ⟨f.onBoundary b, g.onBoundary b⟩, fun p => ⟨f.onProblem p, g.onProblem p⟩⟩

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_product_universal_1 bt_product_universal_2 -/
theorem bt_product_universal {A B C : BT} (f : BTMorphism C A) (g : BTMorphism C B) :
    btComp (btPair f g) (btProj1 A B) = f ∧ btComp (btPair f g) (btProj2 A B) = g :=
  ⟨rfl, rfl⟩

/-- Uniqueness needs none of the four hypotheses of the Coq statement.
  ORACLE: 00-foundations/BoundaryTheorem.v : bt_product_unique -/
theorem bt_product_unique {A B C : BT} (f : BTMorphism C A) (g : BTMorphism C B)
    (h : BTMorphism C (btProduct A B)) : h = btPair f g := Subsingleton.elim _ _

/-! ## `StructuralAssumption.v` -/

/-- ORACLE: 00-foundations/StructuralAssumption.v : AssumedInfoSystem, verbatim. -/
structure AIS where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  assumed : ℕ → Prop
  kid : ∀ p, kernel p → domain p

/-- ORACLE: 00-foundations/StructuralAssumption.v : reveals_assumption, verbatim. -/
def revealsAssumption (F : AIS) (d : ℕ → ℚ) (p : ℕ) : Prop := F.assumed p ∧ d p = 1 - d p

/-- ORACLE: 00-foundations/StructuralAssumption.v : absorb, verbatim. -/
def absorb (F : AIS) (p0 : ℕ) : AIS where
  domain p := F.domain p ∨ p = p0
  kernel p := F.kernel p ∧ p ≠ p0
  assumed p := F.assumed p ∧ p ≠ p0
  kid p h := Or.inl (F.kid p h.1)

/-- ORACLE: 00-foundations/StructuralAssumption.v : fully_absorbed, verbatim. -/
def fullyAbsorbed (F : AIS) : Prop := ∀ p, ¬ F.assumed p

/-- ORACLE: 00-foundations/StructuralAssumption.v : half_reveals_assumption -/
theorem half_reveals_assumption (F : AIS) (d : ℕ → ℚ) (p : ℕ) (h : revealsAssumption F d p) :
    d p = 1 / 2 := by
  have := h.2; linarith

/-- ORACLE: 00-foundations/StructuralAssumption.v : absorb_removes_assumption -/
theorem absorb_removes_assumption (F : AIS) (p0 : ℕ) : ¬ (absorb F p0).assumed p0 :=
  fun h => h.2 rfl

/-- ORACLE: 00-foundations/StructuralAssumption.v : absorb_adds_to_domain -/
theorem absorb_adds_to_domain (F : AIS) (p0 : ℕ) : (absorb F p0).domain p0 := Or.inr rfl

/-- ORACLE: 00-foundations/StructuralAssumption.v : absorb_clears_half_step -/
theorem absorb_clears_half_step (F : AIS) (d : ℕ → ℚ) (p0 : ℕ) :
    ¬ revealsAssumption (absorb F p0) d p0 := fun h => h.1.2 rfl

/-- ORACLE: 00-foundations/StructuralAssumption.v : fully_absorbed_no_reveal -/
theorem fully_absorbed_no_reveal (F : AIS) (d : ℕ → ℚ) (hF : fullyAbsorbed F) (p : ℕ) :
    ¬ revealsAssumption F d p := fun h => hF p h.1

/-- ORACLE: 00-foundations/StructuralAssumption.v : half_step_is_assumption_diagnostic -/
theorem half_step_is_assumption_diagnostic (F : AIS) (d : ℕ → ℚ) :
    (∀ p, revealsAssumption F d p → d p = 1 / 2) ∧
    (∀ p, F.assumed p → ¬ revealsAssumption (absorb F p) d p) ∧
    (fullyAbsorbed F → ∀ p, ¬ revealsAssumption F d p) :=
  ⟨half_reveals_assumption F d, fun p _ => absorb_clears_half_step F d p,
   fully_absorbed_no_reveal F d⟩

/-! ## `ObserverInstability.v` -- the true theorems, and the false ones refuted -/

open AxiomSets AxiomSets.FS

/-- ORACLE: 00-foundations/ObserverInstability.v : sees_kernel, verbatim. -/
def SeesKernel (F : FS) : Prop := ∀ p, F.kernel p → ∃ q, F.domain q ∧ (F.domain q → F.kernel p)

/-- The axiom `observer_reveals_kernel` is provable (the domain is nonempty at a boundary).
  ORACLE: 00-foundations/ObserverInstability.v : OBSERVER_REVEALS_ALL -/
theorem OBSERVER_REVEALS_ALL (F : FS) (h : F.AtBoundary) : SeesKernel F :=
  fun p hp => let ⟨q, hq⟩ := h.2.1; ⟨q, hq, fun _ => hp⟩

/-- The axiom `stability_requires_vanishing` is provable.
  ORACLE: 00-foundations/ObserverInstability.v : INSTABILITY_IS_UNAVOIDABLE -/
theorem INSTABILITY_IS_UNAVOIDABLE (F : FS) (h : F.AtBoundary) : ¬ F.ObserverStable :=
  fun hs => h.2.2 hs.1

/-- ORACLE: 00-foundations/ObserverInstability.v : tower_step, verbatim (its kernel has a
  `∧ False` conjunct, so it is always empty). -/
def towerStep (F : FS) : FS := ⟨fun p => F.domain p ∨ F.kernel p, fun p => F.kernel p ∧ ¬ F.domain p ∧ False⟩

/-- True without the (never satisfiable) hypothesis `has_kernel (tower_step F)`.
  ORACLE: 00-foundations/ObserverInstability.v : PRACTICE_IS_THE_PATH -/
theorem PRACTICE_IS_THE_PATH (F : FS) (h : F.AtBoundary) :
    ∃ p, F.kernel p ∧ ¬ (towerStep F).kernel p :=
  let ⟨p, hp⟩ := h.1; ⟨p, hp, fun hk => hk.2.2⟩

/-- ORACLE: 00-foundations/ObserverInstability.v : EVERYONE_TOUCHES_NONE_HOLDS -/
theorem EVERYONE_TOUCHES_NONE_HOLDS (F : FS) (h : F.AtBoundary) :
    F.HasKernel ∧ ¬ F.ObserverStable ∧ (F.HasKernel ↔ ¬ F.IsFixedPoint) := by
  refine ⟨h.1, INSTABILITY_IS_UNAVOIDABLE F h, fun ⟨p, hp⟩ hf => hf p hp, fun hn => ?_⟩
  by_contra hk
  exact hn fun p hp => hk ⟨p, hp⟩

/-- False (`AxiomSets.cause_perturbation_false`).
  ORACLE: 00-foundations/ObserverInstability.v : OBSERVER_IS_UNSTABLE_EQUILIBRIUM -/
theorem OBSERVER_IS_UNSTABLE_EQUILIBRIUM_false :
    ¬ ∀ (F : FS) (p : ℕ), F.AtBoundary → F.kernel p →
      ¬ (F.perturbCause p).HasKernel ∧ (F.perturbEffect p).IsFixedPoint :=
  fun h => cause_perturbation_false fun F p hb hk => (h F p hb hk).1

/-- False (`AxiomSets.self_observation_false`).
  ORACLE: 00-foundations/ObserverInstability.v : OBSERVER_CANNOT_HOLD_ITSELF -/
theorem OBSERVER_CANNOT_HOLD_ITSELF_false :
    ¬ ∀ F : FS, F.AtBoundary → ¬ (F.perturbCause 0).ObserverStable :=
  self_observation_false

/-- The master theorem's second clause is false, so the master theorem is.
  ORACLE: 00-foundations/ObserverInstability.v : OBSERVER_INSTABILITY_MASTER -/
theorem OBSERVER_INSTABILITY_MASTER_false :
    ¬ ((∀ F : FS, F.AtBoundary → SeesKernel F) ∧
      (∀ (F : FS) (p : ℕ), F.AtBoundary → F.kernel p →
        ¬ (F.perturbCause p).HasKernel ∧ (F.perturbEffect p).IsFixedPoint)) :=
  fun h => OBSERVER_IS_UNSTABLE_EQUILIBRIUM_false h.2

/-! ## `mul_as_wit_comp.v` -- its `Nat` is empty -/

/-- `mul_as_wit_comp.v`'s `Nat`, with `MapOperator Nat` read as `Stream' Nat = ℕ → Nat`. -/
inductive WNat
  | zero : (ℕ → WNat) → WNat
  | succ : WNat → (ℕ → WNat) → WNat

/-- Every constructor of the file's `Nat` needs an element of `Nat`, so the type is empty:
  `Axiom zero_witness : MapOperator Nat` posits an element of an empty type (in the
  well-founded reading), and `zero`, `one`, `mul` are about nothing. The file's comment
  (`:23`) already notes `MapOperator Nat` has no closed inhabitant.
  ORACLE: 00-foundations/mul_as_wit_comp.v : Nat zero_witness -/
theorem wnat_empty : IsEmpty WNat := ⟨fun n => by
  induction n with
  | zero _ ih => exact ih 0
  | succ _ _ ih _ => exact ih⟩

/-! ## `rays_make_measurement.v` -/

/-- ORACLE: 00-foundations/rays_make_measurement.v : map_fixed_iff_on_G -/
theorem map_fixed_iff_on_G (p : ℕ × ℕ) : p.swap = p ↔ p.1 = p.2 :=
  TDLean.Symbols.Refutations.swap_fixed_iff_diag p

/-- ORACLE: 00-foundations/rays_make_measurement.v : measurement_lives_on_Ray_G -/
theorem measurement_lives_on_Ray_G (p : ℕ × ℕ) : ∃ q : ℕ × ℕ, p.swap = q ∧ q.swap = p :=
  ⟨p.swap, rfl, Prod.swap_swap p⟩

/-- ORACLE: 00-foundations/rays_make_measurement.v : norm_symmetric norm_map_invariant -/
theorem norm_symmetric (a b : ℕ) : a * a + b * b = b * b + a * a := Nat.add_comm _ _

/-! ## `generative_law.v` -/

/-- ORACLE: 00-foundations/generative_law.v : prod_length_eq -/
theorem prod_length_eq {A B : Type*} (la : List A) (lb : List B) :
    (la.flatMap fun a => lb.map fun b => (a, b)).length = la.length * lb.length := by
  induction la with
  | nil => simp
  | cons a la ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- ORACLE: 00-foundations/generative_law.v : sq_gt_self -/
theorem sq_gt_self (n : ℕ) (h : n ≥ 2) : n * n > n :=
  by have : n * 2 ≤ n * n := Nat.mul_le_mul_left n h; omega

/-- ORACLE: 00-foundations/generative_law.v : Fin9, verbatim. -/
inductive Fin9 | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7 | f8
  deriving DecidableEq

open Fin9 in
/-- ORACLE: 00-foundations/generative_law.v : Fin9_all, verbatim. -/
def Fin9.all : List Fin9 := [f0, f1, f2, f3, f4, f5, f6, f7, f8]

open Fin9 in
/-- ORACLE: 00-foundations/generative_law.v : tgen, verbatim. -/
def tgen : Fin9 → Fin9
  | f0 => f0 | f1 => f1 | f2 => f1 | f3 => f0 | f4 => f1
  | f5 => f1 | f6 => f0 | f7 => f1 | f8 => f1

open Fin9 in
/-- ORACLE: 00-foundations/generative_law.v : tatt, verbatim. -/
def tatt : Fin9 → Fin9
  | f0 => f1 | f1 => f1 | f2 => f2 | f3 => f1 | f4 => f1
  | f5 => f2 | f6 => f1 | f7 => f1 | f8 => f2

open Fin9 in
/-- The triadic instance, checked by evaluation. `f1` is the only joint fixed point of
  `tgen`, `tatt` (the comment at `:291` that `f0` is one too is wrong: `tatt f0 = f1`), and
  `(f0, f2)` is not in the image of `x ↦ (tgen x, tatt x)`.
  ORACLE: 00-foundations/generative_law.v : Fin9_complete Fin9_nodup triadic_unique triadic_gap triadic_card triadic_generative_law -/
theorem triadic_table :
    (∀ x : Fin9, x ∈ Fin9.all) ∧ Fin9.all.Nodup ∧
    (∀ x : Fin9, tgen x = x → tatt x = x → x = f1) ∧
    (¬ ∃ x : Fin9, (tgen x, tatt x) = (f0, f2)) ∧ Fin9.all.length ≥ 2 ∧
    (Fin9.all.flatMap fun a => Fin9.all.map fun b => (a, b)).length > Fin9.all.length := by
  refine ⟨fun x => by cases x <;> decide, by decide, fun x => by cases x <;> decide,
    fun ⟨x, hx⟩ => by cases x <;> simp_all [tgen, tatt], by decide, by decide⟩

/-! ## `first_observation.v` -/

open TDLean.Symbols.Triangle in
/-- `field3` is `Triangle.Sym3.compose3`.
  ORACLE: 00-foundations/first_observation.v : axis_fixed_I axis_inv_N axis_abs_F -/
theorem axis_table :
    Sym3.compose3 .I .I = .I ∧ Sym3.compose3 .N .N = .I ∧ Sym3.compose3 .F .F = .F :=
  ⟨rfl, rfl, rfl⟩

/-- ORACLE: 00-foundations/first_observation.v : Direction, verbatim. -/
inductive Direction | Iplus | Iminus | Nplus | Nminus | Fplus | Fminus
  deriving DecidableEq

/-- ORACLE: 00-foundations/first_observation.v : opposite, verbatim. -/
def Direction.opposite : Direction → Direction
  | .Iplus => .Iminus | .Iminus => .Iplus | .Nplus => .Nminus
  | .Nminus => .Nplus | .Fplus => .Fminus | .Fminus => .Fplus

/-- ORACLE: 00-foundations/first_observation.v : opposite_involutive -/
theorem opposite_involutive (d : Direction) : d.opposite.opposite = d := by cases d <;> rfl

/-! ## `ObserverPosition.v` -/

/-- ORACLE: 00-foundations/ObserverPosition.v : Sym7, verbatim. -/
inductive Sym7 | Iin | Nin | Fin | Map | Iout | Nout | Fout
  deriving DecidableEq

/-- ORACLE: 00-foundations/ObserverPosition.v : compose, verbatim (first matching clause). -/
def Sym7.compose : Sym7 → Sym7 → Sym7
  | .Fin, _ => .Fin
  | _, .Fin => .Fin
  | .Fout, _ => .Fout
  | _, .Fout => .Fout
  | .Iin, .Iin => .Iin
  | .Nin, .Nin => .Iin
  | .Iout, .Iout => .Iout
  | .Nout, .Nout => .Iout
  | .Map, .Map => .Iin
  | .Map, .Iin => .Iout
  | .Map, .Nin => .Nout
  | .Map, .Iout => .Iin
  | .Map, .Nout => .Nin
  | _, _ => .Iin

/-- ORACLE: 00-foundations/ObserverPosition.v : sym7, verbatim. -/
def sym7 (n : ℕ) : Sym7 :=
  if n % 3 = 0 then .Fin else if n % 2 = 0 then .Iin else .Nin

/-- ORACLE: 00-foundations/ObserverPosition.v : triple, verbatim. -/
def triple (r c k : ℕ) : Sym7 := (sym7 r).compose ((sym7 c).compose (sym7 k))

/-- ORACLE: 00-foundations/ObserverPosition.v : Gauge, verbatim. -/
inductive Gauge | Linear | Gaussian | ThreeStep | Omega
  deriving DecidableEq

/-- ORACLE: 00-foundations/ObserverPosition.v : observer_gauge, verbatim. -/
def observerGauge (r c k : ℕ) : Gauge :=
  match triple r c k with
  | .Fin => .Linear
  | .Iin => .Gaussian
  | _ => .Omega

theorem sym7_cases (n : ℕ) : sym7 n = .Fin ∨ sym7 n = .Iin ∨ sym7 n = .Nin := by
  unfold sym7; split_ifs <;> simp

/-- Everything about `triple` is a 27-case table over `{F, I, N}^3` -- note `I∘N = I` in
  `compose` (the catch-all clause), which is why `N` never appears.
  ORACLE: 00-foundations/ObserverPosition.v : triple_domain_restricted triple_never_N F_body_absorbs_triple_R F_body_absorbs_triple_C F_body_absorbs_triple_K BC_resonance triple_after_BC_resonance triple_I_observer triple_N_row_resonance gauge_binary MNY_cell_2_2_5 MZY_cell_2_2_0 OBSERVER_POSITION -/
theorem observer_position_table (r c k : ℕ) :
    (triple r c k = .Fin ∨ triple r c k = .Iin) ∧ triple r c k ≠ .Nin ∧
    (sym7 r = .Fin → triple r c k = .Fin) ∧ (sym7 c = .Fin → triple r c k = .Fin) ∧
    (sym7 k = .Fin → triple r c k = .Fin) ∧
    (sym7 c = .Nin → sym7 k = .Nin → (sym7 c).compose (sym7 k) = .Iin) ∧
    (sym7 c = .Nin → sym7 k = .Nin → triple r c k = (sym7 r).compose .Iin) ∧
    (sym7 r = .Iin → sym7 c = .Nin → sym7 k = .Nin → triple r c k = .Iin) ∧
    (sym7 r = .Nin → sym7 c = .Nin → sym7 k = .Nin → triple r c k = .Iin) ∧
    (observerGauge r c k = .Linear ∨ observerGauge r c k = .Gaussian) ∧
    triple 2 2 5 = .Iin ∧ triple 2 2 0 = .Fin := by
  unfold observerGauge triple
  rcases sym7_cases r with hr | hr | hr <;> rcases sym7_cases c with hc | hc | hc <;>
    rcases sym7_cases k with hk | hk | hk <;> simp only [hr, hc, hk] <;> decide

/-! ## `InvariantHierarchy.v` -/

/-- ORACLE: 00-foundations/InvariantHierarchy.v : in_cons_preserved -/
theorem in_cons_preserved {A : Type*} (x y : A) (l : List A) (h : x ∈ l) : x ∈ y :: l :=
  List.mem_cons_of_mem y h

end TDLean.Foundations.CoqCover7
