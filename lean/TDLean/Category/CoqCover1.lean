/-
  TDLean.Category.CoqCover1 -- the unnamed results of `category-topos/SelfReferentialTopos.v`
  (phase 2 of the Coq migration: every Coq result gets a checked or recorded outcome).

  * `tri` (the `{I, N, F}` table) is the multiplicative monoid `{1, -1, 0} ⊆ ℤ`
    (`tri_sign`): `I = 1`, `N = -1`, `F = 0`. Its table facts are one `decide` batch.
  * `comp7`, `apply_mor` are `Lawvere.comp7`, `Lawvere.applyMor` (verbatim transcriptions);
    the file's `comp7` facts are one batch. The false Admitted `map_is_endo`, `fwd_bwd_cancel`
    and the capstone are refuted in `Lawvere`.
  * `heyting` on `ToposVal` is the same table again (`heyting_eq_tri`). The file says it
    "makes the 3×3 table a HEYTING ALGEBRA" with `heyting` "the internal Heyting meet/join";
    it is neither: `heyting TV_not TV_not = TV_top ≠ TV_not`, so `heyting` is not idempotent
    and is the meet or join of no lattice on `ToposVal` (`heyting_not_lattice_op`).
  * Cantor, Lawvere and "negation has no fixed point" are restated from `Lawvere`.
  * The literal arithmetic (`3 * 3 = 9`, `3 + 1 + 3 = 7`, `7 * 4 = 28`, ...) is NOT-PORTED.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import TDLean.Category.Lawvere
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Category.CoqCover1

open TDLean.Category.Lawvere (Sym7 comp7 MorType applyMor)

/-! ### Part 1: the three symbols -/

/-- ORACLE: category-topos/SelfReferentialTopos.v : Sym3 -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: category-topos/SelfReferentialTopos.v : tri (verbatim; first match wins) -/
def tri : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- The nine table entries, associativity, identity, involution, absorption, closure, and
  the "diagonal construction" (which is `tri F (f F) = F` by absorption, for any `f`).
  ORACLE: category-topos/SelfReferentialTopos.v : table_II table_IN table_IF table_NI table_NN table_NF table_FI table_FN table_FF tri_assoc tri_identity tri_N_involution tri_F_absorbs tri_closed F_is_bottom -/
theorem tri_table :
    tri .I .I = .I ∧ tri .I .N = .N ∧ tri .I .F = .F ∧ tri .N .I = .N ∧ tri .N .N = .I ∧
    tri .N .F = .F ∧ tri .F .I = .F ∧ tri .F .N = .F ∧ tri .F .F = .F ∧
    (∀ a b c, tri (tri a b) c = tri a (tri b c)) ∧ (∀ s, tri .I s = s ∧ tri s .I = s) ∧
    (∀ s, tri .F s = .F ∧ tri s .F = .F) ∧
    (∀ a b, tri a b = .I ∨ tri a b = .N ∨ tri a b = .F) := by
  decide

/-- ORACLE: category-topos/SelfReferentialTopos.v : diagonal_construct -/
def diagonalConstruct (f : Sym3 → Sym3) : Sym3 := tri .F (f .F)

/-- ORACLE: category-topos/SelfReferentialTopos.v : diagonal_hits_bottom -/
theorem diagonal_hits_bottom (f : Sym3 → Sym3) : diagonalConstruct f = .F := by
  unfold diagonalConstruct; cases f .F <;> rfl

/-- The sign model: `I ↦ 1`, `N ↦ -1`, `F ↦ 0`. -/
def sign : Sym3 → ℤ | .I => 1 | .N => -1 | .F => 0

/-- **What `tri` is** (absent in Rocq): an isomorphic copy of the multiplicative monoid
  `({1, -1, 0}, ×)`; in particular it is commutative.
  ORACLE: category-topos/SelfReferentialTopos.v : tri -/
theorem tri_sign :
    (∀ a b, sign (tri a b) = sign a * sign b) ∧ Function.Injective sign ∧
    (∀ a b, tri a b = tri b a) := by
  refine ⟨by decide, fun a b h => ?_, by decide⟩
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ### Part 2: the seven symbols (`Lawvere.comp7`) -/

/-- ORACLE: category-topos/SelfReferentialTopos.v : phase_law -/
def phaseLaw (phase : Sym3) (m : MorType) (s : Sym7) : Sym7 :=
  match phase with
  | .I => applyMor s m
  | .N => comp7 .Map (applyMor s m)
  | .F => .DF

/-- The `comp7` table facts of Parts 2, 5, 6.
  ORACLE: category-topos/SelfReferentialTopos.v : map_classifies_I map_classifies_N map_classifies_F map_adjoint_I map_adjoint_N map_adjoint_F domain_I_fixed domain_N_resolves domain_F_absorbs codomain_mirrors_domain map_is_true_morphism internal_language_complete diag_self_ref -/
theorem comp7_table :
    comp7 .Map .DI = .CI ∧ comp7 .Map .DN = .CN ∧ comp7 .Map .DF = .CF ∧
    comp7 .Map .CI = .DI ∧ comp7 .Map .CN = .DN ∧ comp7 .Map .CF = .DF ∧
    comp7 .DI .DI = .DI ∧ comp7 .DN .DN = .DI ∧ (∀ s, comp7 .DF s = .DF) ∧
    (comp7 .CI .CI = .CI ∧ comp7 .CN .CN = .CI ∧ comp7 .CF .CF = .CF) ∧
    comp7 .Map .Map = .DI ∧
    (∀ s : Sym7, s = .DI ∨ s = .DN ∨ s = .DF ∨ s = .Map ∨ s = .CI ∨ s = .CN ∨ s = .CF) ∧
    (applyMor .Map .comp = comp7 .Map .Map ∧ comp7 .Map .Map = .DI) := by
  decide

/-- The morphism-type facts of Parts 6, 7.
  ORACLE: category-topos/SelfReferentialTopos.v : id_mor_fixed f_phase_absorbs in_phase_double -/
theorem mor_facts :
    (∀ s, applyMor s .id = s) ∧ (∀ m s, phaseLaw .F m s = .DF) ∧
    (∀ m s, phaseLaw .N m (phaseLaw .N m s) =
      comp7 .Map (comp7 .Map (applyMor (applyMor s m) m))) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun m s => ?_⟩
  cases m <;> cases s <;> rfl

/-- **The Admitted capstone is false**: its conjunct 13 (`map_is_endo`) fails at `s = Map`
  (`Map ∘ (Map ∘ Map) = C_I`, `D_I ∘ Map = Map`), so the whole conjunction is false.
  ORACLE: category-topos/SelfReferentialTopos.v : SELF_REFERENTIAL_TOPOS_ALGEBRA -/
theorem SELF_REFERENTIAL_TOPOS_ALGEBRA_false :
    ¬ ∀ s : Sym7, comp7 .Map (comp7 .Map s) = comp7 .DI s :=
  fun h => TDLean.Category.Lawvere.map_is_endo_false.1 (h .Map)

/-! ### Part 3: `Ω` and `ToposVal` -/

/-- `Ω := Prop`; extensionality is funext + propext.
  ORACLE: category-topos/SelfReferentialTopos.v : omega_ext -/
theorem omega_ext (X : Type*) (P Q : X → Prop) (H : ∀ x, P x ↔ Q x) : P = Q :=
  funext fun x => propext (H x)

/-- ORACLE: category-topos/SelfReferentialTopos.v : ToposVal -/
inductive ToposVal | top | not | bottom
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum ToposVal :=
  ⟨ToposVal.enumList, fun x => List.mem_of_getElem? (ToposVal.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: category-topos/SelfReferentialTopos.v : heyting (verbatim) -/
def heyting : ToposVal → ToposVal → ToposVal
  | .top, x => x
  | x, .top => x
  | .not, .not => .top
  | .bottom, _ => .bottom
  | _, .bottom => .bottom

/-- The `heyting` table facts.
  ORACLE: category-topos/SelfReferentialTopos.v : heyting_is_tri omega_three_fold omega_self_hom_top omega_double_neg omega_bottom_absorbs topos_consistent bottom_unique -/
theorem heyting_table :
    (heyting .top .top = .top ∧ heyting .top .not = .not ∧ heyting .top .bottom = .bottom ∧
      heyting .not .top = .not ∧ heyting .not .not = .top ∧ heyting .not .bottom = .bottom ∧
      heyting .bottom .top = .bottom ∧ heyting .bottom .not = .bottom ∧
      heyting .bottom .bottom = .bottom) ∧
    (∃ top bot gap : ToposVal, top = .top ∧ bot = .not ∧ gap = .bottom ∧
      top ≠ bot ∧ bot ≠ gap ∧ top ≠ gap) ∧
    heyting .top .top = .top ∧ heyting .not .not = .top ∧
    (∀ v, heyting .bottom v = .bottom) ∧ ToposVal.top ≠ .bottom ∧
    (∀ v : ToposVal, (∀ w, heyting v w = v) → v = .bottom) := by
  decide

/-- The transport `top ↦ I`, `not ↦ N`, `bottom ↦ F`. -/
def toSym3 : ToposVal → Sym3 | .top => .I | .not => .N | .bottom => .F

/-- `heyting` is `tri` (what `heyting_is_tri` means), transported along a bijection.
  ORACLE: category-topos/SelfReferentialTopos.v : heyting_is_tri -/
theorem heyting_eq_tri :
    Function.Bijective toSym3 ∧ ∀ a b, toSym3 (heyting a b) = tri (toSym3 a) (toSym3 b) := by
  refine ⟨⟨fun a b h => ?_, fun s => ?_⟩, by decide⟩
  · cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · cases s
    exacts [⟨.top, rfl⟩, ⟨.not, rfl⟩, ⟨.bottom, rfl⟩]

/-- **`heyting` is neither the meet nor the join of any lattice on `ToposVal`** (the file's
  "this makes the 3×3 table a HEYTING ALGEBRA ... tri = the internal Heyting meet/join"):
  both are idempotent, while `heyting not not = top`.
  ORACLE: category-topos/SelfReferentialTopos.v : heyting omega_double_neg -/
theorem heyting_not_lattice_op [Lattice ToposVal] :
    ¬ (∀ a b : ToposVal, a ⊓ b = heyting a b) ∧ ¬ (∀ a b : ToposVal, a ⊔ b = heyting a b) := by
  have hne : heyting .not .not ≠ .not := by decide
  have ei : (ToposVal.not ⊓ ToposVal.not : ToposVal) = .not := by simp
  have es : (ToposVal.not ⊔ ToposVal.not : ToposVal) = .not := by simp
  exact ⟨fun h => hne ((h .not .not).symm.trans ei), fun h => hne ((h .not .not).symm.trans es)⟩

/-! ### Part 4: Cantor and Lawvere (from `Category.Lawvere`) -/

/-- ORACLE: category-topos/SelfReferentialTopos.v : cantor_no_surjection -/
theorem cantor_no_surjection (A : Type*) (f : A → A → Prop) :
    ¬ ∀ P : A → Prop, ∃ a, f a = P :=
  TDLean.Category.Lawvere.cantor f

/-- ORACLE: category-topos/SelfReferentialTopos.v : lawvere -/
theorem lawvere (A B : Type*) (phi : A → A → B) (hsurj : ∀ f : A → B, ∃ a, phi a = f)
    (g : B → B) : ∃ b, g b = b :=
  TDLean.Category.Lawvere.lawvere_fixed_point phi hsurj g

/-- ORACLE: category-topos/SelfReferentialTopos.v : negation_no_fixedpoint -/
theorem negation_no_fixedpoint : ¬ ∃ P : Prop, (¬ P) = P :=
  fun ⟨P, h⟩ => TDLean.Category.Lawvere.not_ne_self P h

end TDLean.Category.CoqCover1
