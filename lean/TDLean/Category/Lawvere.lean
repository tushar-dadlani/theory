/-
  TDLean.Category.Lawvere -- the honest core of `category-topos/`: Lawvere's fixed-point
  theorem and Cantor's theorem; and why no three-valued "Ω" in the directory is a topos's
  truth-value object.

  ORACLE: category-topos/CategoryInterval.v, category-topos/SelfReferentialTopos.v,
          category-topos/TriadicToposArithmetic.v, category-topos/triadic_predicate_algebra.v

  WHAT THE ROCQ FILES PROVE. No file of `category-topos/` instantiates a category, a functor,
  a monad law-abiding beyond `rfl`, a limit or a topos: `CategoryInterval.v`'s `Category`
  record is never instantiated, and "Ω" is `Prop` (with funext + propext, which is all
  `subobject_classifier_ext` says). The genuine theorems are Cantor and Lawvere, proved
  twice (`CategoryInterval.v`, `SelfReferentialTopos.v`); confirmed here in general form.

  THE THREE-VALUED "Ω"s. `TriadicToposArithmetic.v:123` calls `{True, False, Fixed}` with
  the involution `om_not` (which fixes `Fixed`) "a topos subobject classifier". In a topos,
  `Ω` is an internal Heyting algebra and its global points form a Heyting algebra with `¬`
  as negation; in any nontrivial Heyting algebra no element is its own negation
  (`compl_ne_self`). So `om_not` is the negation of no Heyting algebra on those three points
  (`om_not_not_heyting`). `triadic_predicate_algebra.v`'s `meet`/`join` are not a lattice at
  all: both absorption laws, which it Admits, are false (`absorption_false`; the context is
  inconsistent); `meet` is `max` on the chain `I < N < F`, `join` is `max` on `N < I < F`.
  `SelfReferentialTopos.v`'s `map_is_endo`, `fwd_bwd_cancel` (Admitted) and its capstone are
  false (`map_is_endo_false`, `fwd_bwd_cancel_false`), and its `comp7` is not associative,
  so there is no category, let alone a topos; its banner says "ZERO Admitted".

  LAWVERE IS PROVED ONCE. `lawvere_fixed_point` below is a restatement of
  `TDLean.Foundations.Diagonal.lawvere` (same hypotheses and conclusion; only the
  map `φ` is explicit here), which is the choice-free primary proof.
-/
import TDLean.Foundations.Diagonal
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Nat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Category.Lawvere

/-! ## Lawvere and Cantor -/

/-- **Lawvere's fixed-point theorem**: if `φ : A → (A → B)` is surjective, every
  `g : B → B` has a fixed point.

  This is the same statement as `TDLean.Foundations.Diagonal.lawvere` (there the map is an
  implicit argument), and it is now proved as that theorem's restatement, so the repo has
  one proof of Lawvere. The statement and the explicit-`φ` argument order are kept for the
  existing callers (`Category.CoqCover1`). Axiom tier unchanged: no axioms (`CategoryWave1`).
  ORACLE: category-topos/CategoryInterval.v : lawvere_fixed_point;
  category-topos/SelfReferentialTopos.v : lawvere -/
theorem lawvere_fixed_point {A B : Type*} (φ : A → A → B) (hφ : Function.Surjective φ)
    (g : B → B) : ∃ b, g b = b :=
  TDLean.Foundations.Diagonal.lawvere hφ g

/-- ORACLE: category-topos/CategoryInterval.v : lawvere_no_surjection -/
theorem lawvere_no_surjection {A B : Type*} (g : B → B) (hg : ∀ b, g b ≠ b) (φ : A → A → B) :
    ¬ Function.Surjective φ :=
  fun hφ => let ⟨b, hb⟩ := lawvere_fixed_point φ hφ g; hg b hb

/-- ORACLE: category-topos/CategoryInterval.v : negation_no_fixpoint;
  category-topos/SelfReferentialTopos.v : negation_no_fixedpoint -/
theorem not_ne_self (P : Prop) : (¬ P) ≠ P := fun h => by
  have : P ↔ ¬ P := by rw [h]
  exact (iff_not_self this.symm.symm).elim

/-- **Cantor**: no `A → (A → Prop)` is surjective (Lawvere with `g = Not`).
  ORACLE: category-topos/CategoryInterval.v : cantor, no_set_reflexive_prop;
  category-topos/SelfReferentialTopos.v : cantor_no_surjection -/
theorem cantor {A : Type*} (f : A → A → Prop) : ¬ Function.Surjective f :=
  lawvere_no_surjection Not not_ne_self f

/-- ORACLE: category-topos/CategoryInterval.v : no_set_reflexive_prop -/
theorem no_equiv_pred (A : Type*) : IsEmpty (A ≃ (A → Prop)) :=
  ⟨fun e => cantor e e.surjective⟩

/-! ## No element of a nontrivial Heyting algebra is its own negation -/

/-- In any nontrivial Heyting algebra, `aᶜ ≠ a`: from `aᶜ = a` follow `a = a ⊓ aᶜ = ⊥` and
  then `⊤ = ⊥ᶜ = ⊥`. -/
theorem compl_ne_self {α : Type*} [HeytingAlgebra α] [Nontrivial α] (a : α) : aᶜ ≠ a := by
  intro h
  have ha : a = ⊥ := by
    have := inf_compl_self a
    rwa [h, inf_idem] at this
  apply bot_ne_top (α := α)
  rw [← compl_bot, ← ha, h, ha]

/-- ORACLE: category-topos/TriadicToposArithmetic.v : Omega3 -/
inductive Omega3 | omTrue | omFalse | omFixed
  deriving DecidableEq, Fintype

/-- ORACLE: category-topos/TriadicToposArithmetic.v : om_not -/
def omNot : Omega3 → Omega3
  | .omTrue => .omFalse | .omFalse => .omTrue | .omFixed => .omFixed

/-- **`{True, False, Fixed}` with `om_not` is not a truth-value object**: no Heyting algebra
  structure on `Omega3` (nontrivial, since it has three points) has `om_not` as its
  negation, because `om_not` has a fixed point.
  ORACLE: category-topos/TriadicToposArithmetic.v : om_double_neg, om_fixed_is_self_neg,
  three_truth_values -/
theorem om_not_not_heyting (H : HeytingAlgebra Omega3) : ¬ ∀ a, H.compl a = omNot a := by
  intro h
  letI := H
  haveI : Nontrivial Omega3 := ⟨⟨.omTrue, .omFalse, by decide⟩⟩
  exact compl_ne_self Omega3.omFixed (h _)

/-- ORACLE: category-topos/TriadicToposArithmetic.v : rat_phase -/
def ratPhase (q : ℕ) : Omega3 :=
  if q = 2 then .omFixed else if q % 3 = 0 then .omFalse else .omTrue

/-- `rat_phase` does not detect terminating decimals, as its comments claim: `1/7`
  repeats (`7` is not of the form `2ᵃ5ᵇ`) but gets the "exact" I-phase.
  ORACLE: category-topos/TriadicToposArithmetic.v : rat_phase -/
theorem ratPhase_seven : ratPhase 7 = .omTrue ∧ ¬ ∃ a b : ℕ, 7 = 2 ^ a * 5 ^ b := by
  refine ⟨rfl, fun ⟨a, b, h⟩ => ?_⟩
  have h2 : ¬ (2 ∣ 7) := by decide
  have h5 : ¬ (5 ∣ 7) := by decide
  rcases a with _ | a
  · rcases b with _ | b
    · simp at h
    · exact h5 ⟨5 ^ b, by rw [h]; ring⟩
  · exact h2 ⟨2 ^ a * 5 ^ b, by rw [h]; ring⟩

/-- **The wheel mod 30** (absent in Rocq, which checks a literal list and `φ(30)` by a
  list length): `φ(30) = 8`, the units of `ℤ/30` are the eight residues of the wheel, and
  every prime `p > 5` lies on it.
  ORACLE: category-topos/TriadicToposArithmetic.v : euler_phi_30, master_235_topos -/
theorem wheel_thirty :
    Nat.totient 30 = 8 ∧
    (∀ r < 30, Nat.Coprime r 30 ↔ r ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ)) ∧
    ∀ p : ℕ, p.Prime → 5 < p → p % 30 ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  have hw : ∀ r < 30, Nat.Coprime r 30 ↔ r ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    decide
  refine ⟨by decide, hw, fun p hp h5 => ?_⟩
  have hc : Nat.Coprime p 30 := by
    refine hp.coprime_iff_not_dvd.2 fun hd => ?_
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | omega | (norm_num at hp)
  have hc' : Nat.Coprime (p % 30) 30 := by
    rw [Nat.Coprime, ← Nat.gcd_rec 30 p, Nat.gcd_comm]; exact hc
  exact (hw _ (Nat.mod_lt _ (by decide))).1 hc'

/-! ## `triadic_predicate_algebra.v` -- not a lattice -/

/-- ORACLE: category-topos/triadic_predicate_algebra.v : TVal -/
inductive TVal | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum TVal :=
  ⟨TVal.enumList, fun x => List.mem_of_getElem? (TVal.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: category-topos/triadic_predicate_algebra.v : meet -/
def meet : TVal → TVal → TVal
  | .F, _ => .F | _, .F => .F | .I, .I => .I | .N, _ => .N | _, .N => .N

/-- ORACLE: category-topos/triadic_predicate_algebra.v : join -/
def join : TVal → TVal → TVal
  | .F, _ => .F | _, .F => .F | .I, _ => .I | _, .I => .I | .N, .N => .N

/-- Rank on the chain `I < N < F` and on the chain `N < I < F`. -/
def rankM : TVal → ℕ | .I => 0 | .N => 1 | .F => 2
/-- Rank on the chain `N < I < F`. -/
def rankJ : TVal → ℕ | .N => 0 | .I => 1 | .F => 2

/-- What the two operations are: `meet` is `max` for `I < N < F`, `join` is `max` for
  `N < I < F`. The two orders disagree on `{I, N}`, which is why no lattice results.
  ORACLE: category-topos/triadic_predicate_algebra.v : meet_idem, join_idem, meet_comm,
  join_comm, meet_assoc, join_assoc -/
theorem meet_join_are_max :
    (∀ a b, rankM (meet a b) = max (rankM a) (rankM b)) ∧
    (∀ a b, rankJ (join a b) = max (rankJ a) (rankJ b)) := by
  decide

/-- **Both absorption laws (Admitted in Rocq) are false**: `join N (meet N I) = N ≠ I =
  join N I` and `meet I (join I N) = I ≠ N = meet I N`. Admitting them makes the file's
  context inconsistent; the header's "bounded distributive lattice", "De Morgan" and
  "Kleene algebra" are therefore not available.
  ORACLE: category-topos/triadic_predicate_algebra.v : join_meet_absorption,
  meet_join_absorption -/
theorem absorption_false :
    join .N (meet .N .I) ≠ join .N .I ∧ meet .I (join .I .N) ≠ meet .I .N := by
  decide

/-- The header's "exactly 3 endomorphisms": six maps preserve both operations.
  ORACLE: category-topos/triadic_predicate_algebra.v : meet, join -/
theorem bihom_count :
    (Finset.univ.filter (fun f : TVal → TVal =>
      ∀ a b, f (meet a b) = meet (f a) (f b) ∧ f (join a b) = join (f a) (f b))).card = 6 := by
  decide

/-! ## `SelfReferentialTopos.v` -/

/-- ORACLE: category-topos/SelfReferentialTopos.v : Sym7 -/
inductive Sym7 | DI | DN | DF | Map | CI | CN | CF
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym7 :=
  ⟨Sym7.enumList, fun x => List.mem_of_getElem? (Sym7.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: category-topos/SelfReferentialTopos.v : comp7, verbatim (first match wins) -/
def comp7 : Sym7 → Sym7 → Sym7
  | .DI, .DI => .DI | .DI, .DN => .DN | .DI, .DF => .DF
  | .DN, .DI => .DN | .DN, .DN => .DI | .DN, .DF => .DF
  | .DF, _ => .DF
  | .Map, .Map => .DI
  | .Map, .DI => .CI | .Map, .DN => .CN | .Map, .DF => .CF
  | .Map, .CI => .DI | .Map, .CN => .DN | .Map, .CF => .DF
  | .CI, .CI => .CI | .CI, .CN => .CN | .CI, .CF => .CF
  | .CN, .CI => .CN | .CN, .CN => .CI | .CN, .CF => .CF
  | .CF, _ => .CF
  | .DI, .Map => .Map | .DN, .Map => .Map
  | .CI, .Map => .Map | .CN, .Map => .Map
  | _, .DI => .DI | _, .CI => .CI
  | _, _ => .DI

/-- **`map_is_endo` (Admitted, and item 13 of the capstone `SELF_REFERENTIAL_TOPOS_ALGEBRA`)
  is false** at `s = Map`: `Map ∘ (Map ∘ Map) = Map ∘ D_I = C_I`, while `D_I ∘ Map = Map`.
  Also `comp7` is not associative and `D_I` is not a left identity.
  ORACLE: category-topos/SelfReferentialTopos.v : map_is_endo,
  SELF_REFERENTIAL_TOPOS_ALGEBRA, comp7 -/
theorem map_is_endo_false :
    comp7 .Map (comp7 .Map .Map) ≠ comp7 .DI .Map ∧
    comp7 (comp7 .Map .Map) .Map ≠ comp7 .Map (comp7 .Map .Map) ∧ comp7 .DI .CN ≠ .CN := by
  decide

/-- ORACLE: category-topos/SelfReferentialTopos.v : MorType -/
inductive MorType | id | fwd | bwd | comp

/-- ORACLE: category-topos/SelfReferentialTopos.v : apply_mor -/
def applyMor (s : Sym7) : MorType → Sym7
  | .id => s | .fwd => comp7 .Map s | .bwd => comp7 .Map s | .comp => comp7 s s

/-- **`fwd_bwd_cancel` (Admitted) is false** at `s = Map`: forward then backward gives
  `C_I`, which is neither `Map` nor `Map ∘ Map = D_I`.
  ORACLE: category-topos/SelfReferentialTopos.v : fwd_bwd_cancel -/
theorem fwd_bwd_cancel_false :
    ¬ ∀ s, applyMor (applyMor s .fwd) .bwd = applyMor s .comp ∨
      applyMor (applyMor s .fwd) .bwd = s := by
  intro h; rcases h .Map with h | h <;> exact absurd h (by decide)

end TDLean.Category.Lawvere
