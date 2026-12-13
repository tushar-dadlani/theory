/-
  TDLean.Foundations.Diagonal -- the honest core of the witnessing / Gödelian / holonomy files.

  `00-foundations/` talks about diagonals, self-application, "a type isomorphic to its own
  endomorphisms", "the Gödel sentence is true but unprovable" and "collapse". Every one of these
  is postulated there (`Axiom`, `Parameter`, `Variable`, record field); none is derived. The
  mathematics behind them is a handful of short, classical facts, proved here:

  * **Lawvere's fixed-point theorem** (`lawvere`): if `e : A → (A → B)` is surjective, every
    `f : B → B` has a fixed point. It is not in mathlib. This is the repo's one proof of it:
    `TDLean.Category.Lawvere.lawvere_fixed_point` (the `category-topos/` oracle name) is a
    restatement of `lawvere` with the map explicit. Consequences:
    - `cascade_conservation.v:28-32` (`Hom_iso`, `Hom_iso_inv`, `A3_apply`) and
      `holonomy_conjecture.v:93 DiagonalCondition` are Lawvere's hypothesis, so they force the
      type to have at most one point (`subsingleton_of_reflexive`, `unique_of_diagonal`).
      `holonomy_axiom_reduction.v:110 Axiom ReflexiveType` (said to be "unprovable in CIC") is
      therefore provable, by `Unit` (`reflexiveType_unit`), and has no other model.
    - Cantor (`Function.cantor_surjective`) is the case `B = Prop`, `f = Not`; the naive
      comprehension interface of `03-symbol-triangle/triadic_set_theory.v:52-56`
      (`mkTSet`, `smembers_mkTSet`) is Russell's paradox (`naive_comprehension_false`).
  * **The diagonal sentence of a sound predicate** (`godel_of_sound`): if `Prov P → P` and
    `G ↔ ¬ Prov G`, then `G ∧ ¬ Prov G`. For an explosive predicate (one proving everything,
    as `CollapseStability.v:88 F_C_collapses` makes `F_C`), `G` is false (`godel_of_explosive`).
  * **Retractions** (`GodelianSpace.v:141 Collapse`): a retraction `C → D` exists iff a surjection
    does, and every injection `D ↪ C` with `D` nonempty has one. So `GodelianSpace.v:400 Axiom
    permanent_wall` ("no collapse of NP onto P", P nonempty) is false as soon as P ⊆ NP.
  * **Idempotents** (`ParadoxResolver.v`): the range of an idempotent map is its fixed-point set.
  * **Boundary theorems** (`BoundaryTheorem.v`): a `gap : B → P` with a `dual : ¬B → ¬P` is just
    `B ↔ P`, so the "gap width" is always 0.
  * **Contractible hom-sets** (`holonomy_conjecture.v:59-68`): `A → B` has exactly one element iff
    `A` is empty or `B` has exactly one element.
  * **No surjection `X → X × X`** for a finite `X` with two points (`generative_law.v`).
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Unique
import Mathlib.Logic.IsEmpty
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.FixedPoints.Basic

namespace TDLean.Foundations.Diagonal

open Function

/-! ## Lawvere's fixed-point theorem -/

/-- **Lawvere's fixed-point theorem.** A surjection `A → (A → B)` gives every endomap of `B` a
  fixed point. ORACLE: 00-foundations/VanishingPoint.v : diagonal_is_disagreement (names the
  diagonal, never uses surjectivity); `cascade_conservation.v:32 A3_apply` is its hypothesis. -/
theorem lawvere {A B : Type*} {e : A → A → B} (he : Surjective e) (f : B → B) :
    ∃ b, f b = b := by
  obtain ⟨a, ha⟩ := he fun x => f (e x x)
  exact ⟨e a a, by conv_rhs => rw [ha]⟩

/-- Cantor from Lawvere: `Not` has no fixed point, so nothing surjects onto `A → Prop`. -/
theorem not_surjective_prop {A : Type*} (e : A → A → Prop) : ¬ Surjective e := fun he => by
  obtain ⟨b, hb⟩ := lawvere he Not
  exact (iff_not_self (Iff.of_eq hb.symm))

/-- ORACLE: 00-foundations/cascade_conservation.v : A3_apply -- a "reflexive" type
  (`lam : (G → G) → G`, `app (lam f) = f`) gives every `f : G → G` a fixed point. -/
theorem fixedPoint_of_reflexive {G : Type*} (lam : (G → G) → G) (app : G → G → G)
    (h : ∀ f x, app (lam f) x = f x) (f : G → G) : ∃ x, f x = x :=
  lawvere (e := app) (fun g => ⟨lam g, funext (h g)⟩) f

/-- The `cascade_conservation.v` axioms `Hom_iso`/`Hom_iso_inv`/`A3_apply` force `G` to have at
  most one element (classically): with `a ≠ b`, `x ↦ if x = a then b else a` has no fixed point.
  ORACLE: 00-foundations/cascade_conservation.v : A3_apply -/
theorem subsingleton_of_reflexive {G : Type*} (lam : (G → G) → G) (app : G → G → G)
    (h : ∀ f x, app (lam f) x = f x) : Subsingleton G := by
  classical
  refine ⟨fun a b => by_contra fun hab => ?_⟩
  obtain ⟨x, hx⟩ := fixedPoint_of_reflexive lam app h fun x => if x = a then b else a
  by_cases hxa : x = a
  · rw [if_pos hxa] at hx; exact hab (hxa ▸ hx).symm
  · rw [if_neg hxa] at hx; exact hxa hx.symm

/-- ORACLE: 00-foundations/holonomy_conjecture.v : DiagonalCondition, verbatim: a type with a
  retraction pair onto its own endomorphisms. -/
structure DiagonalCondition (T : Type*) where
  toEndo : T → (T → T)
  fromEndo : (T → T) → T
  retract : ∀ x, fromEndo (toEndo x) = x
  section_ : ∀ f, toEndo (fromEndo f) = f

/-- A `DiagonalCondition` forces a subsingleton: the "infinity-groupoid" of
  `holonomy_conjecture.v:100 infgpd_diagonal` is at most a point. -/
theorem subsingleton_of_diagonal {T : Type*} (d : DiagonalCondition T) : Subsingleton T :=
  subsingleton_of_reflexive d.fromEndo d.toEndo fun f x => by rw [d.section_]

/-- A `DiagonalCondition` on a nonempty type: the type is a point. -/
theorem unique_of_diagonal {T : Type*} [Nonempty T] (d : DiagonalCondition T) :
    Nonempty (Unique T) :=
  haveI := subsingleton_of_diagonal d
  ⟨{ default := Classical.arbitrary T, uniq := fun _ => Subsingleton.elim _ _ }⟩

/-- ORACLE: 00-foundations/holonomy_axiom_reduction.v : ReflexiveType -- stated there as an
  `Axiom` "that cannot be proved in CIC". `Unit` satisfies it (and, by `unique_of_diagonal`, so
  does nothing larger). -/
def reflexiveType_unit : DiagonalCondition Unit where
  toEndo _ := id
  fromEndo _ := ()
  retract _ := rfl
  section_ _ := funext fun _ => rfl

/-- ORACLE: 03-symbol-triangle/triadic_set_theory.v : smembers_mkTSet -- the axiomatised
  interface (any `mk : (T → Prop) → T` with `mem (mk f) = f`) is naive comprehension, hence
  Russell's paradox: it proves `False`. -/
theorem naive_comprehension_false {T : Type*} (mem : T → T → Prop) (mk : (T → Prop) → T)
    (h : ∀ f, mem (mk f) = f) : False :=
  not_surjective_prop mem fun f => ⟨mk f, h f⟩

/-- The phase-tagged version used in `triadic_set_theory.v:52-56`, verbatim shape. -/
theorem tset_interface_false {T P : Type*} (mem : T → T → Prop) (mk : (T → Prop) → P → T)
    (h : ∀ f p, mem (mk f p) = f) (p : P) : False :=
  naive_comprehension_false mem (fun f => mk f p) fun f => h f p

/-! ## The diagonal sentence of a provability predicate -/

/-- If a provability predicate is sound and `G ↔ ¬ Prov G`, then `G` is true and unprovable.
  ORACLE: 00-foundations/CollapseStability.v : G_fixed_point (postulated there; the honest
  content is this one line). -/
theorem godel_of_sound {Prov : Prop → Prop} (sound : ∀ P, Prov P → P) {G : Prop}
    (hG : G ↔ ¬ Prov G) : G ∧ ¬ Prov G := by
  have hn : ¬ Prov G := fun hp => hG.1 (sound G hp) hp
  exact ⟨hG.2 hn, hn⟩

/-- An explosive predicate (proving everything) makes its diagonal sentence false: this is
  `CollapseStability.v`'s "collapse: G is FALSE", which holds because `F_C_collapses` (`:88`)
  proves every proposition. -/
theorem godel_of_explosive {Prov : Prop → Prop} (h : ∀ P, Prov P) {G : Prop}
    (hG : G ↔ ¬ Prov G) : ¬ G := fun g => hG.1 g (h G)

/-! ## Retractions -/

/-- A retraction `C → D` (`GodelianSpace.v:141 Collapse`: `c ∘ s = id`) exists iff a surjection
  does. ORACLE: 00-foundations/GodelianSpace.v : permanent_wall -/
theorem retraction_iff_surjective {C D : Type*} :
    (∃ (c : C → D) (s : D → C), LeftInverse c s) ↔ ∃ c : C → D, Surjective c :=
  ⟨fun ⟨c, _, h⟩ => ⟨c, h.surjective⟩,
   fun ⟨c, hc⟩ => ⟨c, surjInv hc, rightInverse_surjInv hc⟩⟩

/-- Every injection from a nonempty type has a retraction. So `GodelianSpace.v:400 Axiom
  permanent_wall` (P nonempty, no retraction NP → P) is false whenever P embeds in NP.
  ORACLE: 00-foundations/GodelianSpace.v : permanent_wall -/
theorem retraction_of_injective {C D : Type*} [Nonempty D] {i : D → C} (hi : Injective i) :
    ∃ c : C → D, LeftInverse c i :=
  ⟨invFun i, leftInverse_invFun hi⟩

/-! ## Idempotents, boundary theorems, contractible hom-sets -/

/-- The range of an idempotent map is exactly its set of fixed points (mathlib has `⊇` only).
  ORACLE: 00-foundations/ParadoxResolver.v : master_paradox_resolver -/
theorem range_eq_fixedPoints_of_idempotent {α : Type*} {f : α → α} (h : ∀ x, f (f x) = f x) :
    Set.range f = fixedPoints f :=
  Set.Subset.antisymm (fun _ ⟨x, hx⟩ => hx ▸ h x) fixedPoints_subset_range

/-- ORACLE: 00-foundations/BoundaryTheorem.v : bt_gap, bt_dual -- a gap `B → P` with a dual
  `¬B → ¬P` is an equivalence `B ↔ P`, so every boundary theorem has "width" 0. -/
theorem iff_of_gap_dual {B P : Prop} (gap : B → P) (dual : ¬ B → ¬ P) : B ↔ P :=
  ⟨gap, not_imp_not.1 dual⟩

/-- `A → B` has exactly one element iff `A` is empty or `B` has exactly one element.
  ORACLE: 00-foundations/holonomy_conjecture.v : witness_unique (the five `Contr (A → B)`
  hypotheses force each pair to be empty-or-point). -/
theorem unique_fun_iff {A B : Type*} :
    Nonempty (Unique (A → B)) ↔ IsEmpty A ∨ Nonempty (Unique B) := by
  constructor
  · rintro ⟨u⟩
    by_cases hA : IsEmpty A
    · exact Or.inl hA
    · right
      obtain ⟨a⟩ := not_isEmpty_iff.1 hA
      exact ⟨{ default := (default : A → B) a
               uniq := fun b => congrFun (u.uniq fun _ => b) a }⟩
  · rintro (hA | hu)
    · exact ⟨{ default := isEmptyElim, uniq := fun _ => funext isEmptyElim }⟩
    · obtain ⟨u⟩ := hu
      exact ⟨{ default := fun _ => default, uniq := fun _ => funext fun _ => u.uniq _ }⟩

/-- `kron x = (gen x, att x)` is never onto `X × X` when `X` is finite with two points.
  ORACLE: 00-foundations/generative_law.v : kron_type_strictly_larger -/
theorem not_surjective_to_prod_self {X : Type*} [Fintype X] (h : 2 ≤ Fintype.card X)
    (f : X → X × X) : ¬ Surjective f := fun hf => by
  have := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_prod] at this
  have h1 : 2 * Fintype.card X ≤ Fintype.card X * Fintype.card X :=
    Nat.mul_le_mul_right _ h
  omega

end TDLean.Foundations.Diagonal
