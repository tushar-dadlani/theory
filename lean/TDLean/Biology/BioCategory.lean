/-
  TDLean.Biology.BioCategory -- "BioProt": sign vectors with sign-preserving partial maps of
  positions, its "limits", and the "Dirac tower" on its morphisms.

  ORACLE: biology/bio_bioproto_category.v, biology/bio_category_limits.v,
          biology/bio_dirac_tower.v

  WHAT THE ROCQ FILES PROVE.
  * `bio_bioproto_category.v`: objects are lists of signs (`Ordered`/`Transition`), read with
    default `Transition` past the end; morphisms are partial maps `ℕ → Option ℕ` that preserve
    the sign. Identity, composition and the category laws are proved (Kleisli composition for
    `Option`). Two lemmas are `Admitted` (`flip_at_changes_sign`, `SignFlipBreaksSelfMap`); both
    are true and proved here. `is_self_referential` ("G = Hom(G,G)") is satisfied by EVERY sign
    vector, through the empty partial map (`selfReferential_trivial`), so it distinguishes
    nothing. The claim that a sign flip yields a non-isomorphic object is true but never proved
    in Rocq beyond "the identity is not sign-preserving"; here it follows from the invariant
    `isoInvariant`: isomorphic objects have the same number of ordered positions.
  * `bio_category_limits.v`: `{Ordered, Transition}` with meet/join/neg is the two-element
    Boolean algebra `Bool` (`signEquivBool`). "Product" and "coproduct" are the pointwise
    meet and join; no universal property is stated. `double_mutation_involution` (Admitted) is
    true, even without its bound hypothesis. The summary's "neg(core) = interface" is false
    (`neg_core_ne_interface`). `naturality_away_from_site` never uses its morphism `f`.
  * `bio_dirac_tower.v`: `morphism_stability` is `±stab i` by definition (`+` if the signs
    agree, `−` if not, `0` if unmapped). "D(End(G)) ≅ G" (`CategorySelfApplication`) and
    "the tower stabilises" (levels 2 and 3 only) restate that definition. Here the tower is
    proved at every finite depth (`tower_converges`).
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.Ring.Int

namespace TDLean.Biology.BioCategory

/-! ## Objects and morphisms (`bio_bioproto_category.v`) -/

/-- ORACLE: biology/bio_bioproto_category.v : SignClass -/
inductive SignClass
  | ordered | transition
  deriving DecidableEq, Repr

open SignClass

/-- ORACLE: biology/bio_bioproto_category.v : SignVec -/
abbrev SignVec := List SignClass

/-- ORACLE: biology/bio_bioproto_category.v : sign_at -/
def signAt (v : SignVec) (i : ℕ) : SignClass := v.getD i transition

/-- ORACLE: biology/bio_bioproto_category.v : BioMorphism -/
abbrev BioMorphism := ℕ → Option ℕ

/-- ORACLE: biology/bio_bioproto_category.v : id_bio -/
def idBio : BioMorphism := fun i => some i

/-- First `f`, then `g`. ORACLE: biology/bio_bioproto_category.v : compose_bio -/
def compose (f g : BioMorphism) : BioMorphism := fun i => (f i).bind g

/-- ORACLE: biology/bio_bioproto_category.v : sign_preserving -/
def SignPreserving (src dst : SignVec) (f : BioMorphism) : Prop :=
  ∀ i j, f i = some j → signAt src i = signAt dst j

/-- The category laws and closure.
  ORACLE: biology/bio_bioproto_category.v : id_sign_preserving, compose_sign_preserving,
  compose_left_id, compose_right_id, compose_assoc, bioproto_is_category, Spec_functorial -/
theorem bioproto_is_category :
    (∀ σ, SignPreserving σ σ idBio) ∧
    (∀ a b c f g, SignPreserving a b f → SignPreserving b c g →
      SignPreserving a c (compose f g)) ∧
    (∀ f, compose idBio f = f) ∧ (∀ f, compose f idBio = f) ∧
    (∀ f g h, compose (compose f g) h = compose f (compose g h)) := by
  refine ⟨fun σ i j h => by cases h; rfl, ?_, fun f => rfl, ?_, ?_⟩
  · intro a b c f g hf hg i k h
    simp only [compose] at h
    cases hfi : f i with
    | none => simp [hfi] at h
    | some j => simp only [hfi, Option.bind_some] at h; exact (hf i j hfi).trans (hg j k h)
  · intro f; funext i; simp [compose, idBio]
  · intro f g h; funext i; simp only [compose]; cases f i <;> rfl

/-- ORACLE: biology/bio_bioproto_category.v : bioproto_iso -/
def Iso (a b : SignVec) : Prop :=
  ∃ f g : BioMorphism, SignPreserving a b f ∧ SignPreserving b a g ∧
    compose f g = idBio ∧ compose g f = idBio

/-- ORACLE: biology/bio_bioproto_category.v : reflexive_iso, iso_symmetric, iso_transitive -/
theorem iso_equivalence : Equivalence Iso where
  refl σ := ⟨idBio, idBio, bioproto_is_category.1 σ, bioproto_is_category.1 σ, rfl, rfl⟩
  symm := fun ⟨f, g, hf, hg, h1, h2⟩ => ⟨g, f, hg, hf, h2, h1⟩
  trans := fun ⟨f, g, hf, hg, h1, h2⟩ ⟨f', g', hf', hg', h1', h2'⟩ => by
    obtain ⟨-, hc, -, -, ha⟩ := bioproto_is_category
    refine ⟨compose f f', compose g' g, hc _ _ _ _ _ hf hf', hc _ _ _ _ _ hg' hg, ?_, ?_⟩
    · rw [ha, ← ha f' g' g, h1', bioproto_is_category.2.2.1, h1]
    · rw [ha, ← ha g f f', h2, bioproto_is_category.2.2.1, h2']

/-- "G = Hom(G,G)": a non-identity idempotent sign-preserving self-map.
  ORACLE: biology/bio_bioproto_category.v : is_self_referential -/
def SelfReferential (σ : SignVec) : Prop :=
  ∃ f : BioMorphism, f ≠ idBio ∧ SignPreserving σ σ f ∧ compose f f = f

/-- Every sign vector is "self-referential", via the empty partial map.
  ORACLE: biology/bio_bioproto_category.v : is_self_referential -/
theorem selfReferential_trivial (σ : SignVec) : SelfReferential σ :=
  ⟨fun _ => none, fun h => by simpa [idBio] using congrFun h 0,
    fun _ _ h => by simp at h, rfl⟩

/-- ORACLE: biology/bio_bioproto_category.v : TransitionResidues_are_FixedPoint,
  OrderedResidues_are_FixedPoint -/
theorem residues_preserved {σ : SignVec} {f : BioMorphism} (hf : SignPreserving σ σ f)
    {i j : ℕ} (h : f i = some j) : signAt σ j = signAt σ i := (hf i j h).symm

/-! ### Sign flips -/

/-- ORACLE: biology/bio_bioproto_category.v : flip_at, set_sign_at -/
def neg : SignClass → SignClass
  | ordered => transition
  | transition => ordered

/-- ORACLE: biology/bio_bioproto_category.v : flip_at -/
def flipAt (v : SignVec) (p : ℕ) : SignVec :=
  v.take p ++ [neg (signAt v p)] ++ v.drop (p + 1)

/-- ORACLE: biology/bio_bioproto_category.v -- auxiliary to this port -/
theorem flipAt_eq_set {v : SignVec} {p : ℕ} (hp : p < v.length) :
    flipAt v p = v.set p (neg (signAt v p)) := by
  rw [List.set_eq_take_append_cons_drop, if_pos hp, flipAt, List.append_assoc]; rfl

/-- ORACLE: biology/bio_bioproto_category.v -- auxiliary to this port -/
theorem signAt_set (v : SignVec) (p : ℕ) (s : SignClass) (hp : p < v.length) (i : ℕ) :
    signAt (v.set p s) i = if p = i then s else signAt v i := by
  simp only [signAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h
  · subst h; simp
  · rfl

/-- Proved; `Admitted` in Rocq. ORACLE: biology/bio_bioproto_category.v : flip_at_changes_sign -/
theorem flipAt_changes_sign {v : SignVec} {p : ℕ} (hp : p < v.length) :
    signAt (flipAt v p) p ≠ signAt v p := by
  rw [flipAt_eq_set hp, signAt_set _ _ _ hp, if_pos rfl]
  cases signAt v p <;> decide

/-- Proved; `Admitted` in Rocq. ORACLE: biology/bio_bioproto_category.v : SignFlipBreaksSelfMap -/
theorem signFlip_breaks_selfMap {v : SignVec} {p : ℕ} (hp : p < v.length) :
    ¬ SignPreserving v (flipAt v p) idBio :=
  fun h => flipAt_changes_sign hp (h p p rfl).symm

/-! ### The isomorphism invariant -/

/-- Ordered positions.
  ORACLE: biology/bio_bioproto_category.v -- auxiliary to this port -/
def ordPos (σ : SignVec) : Finset ℕ := (Finset.range σ.length).filter (signAt σ · = ordered)

/-- ORACLE: biology/bio_bioproto_category.v -- auxiliary to this port -/
theorem mem_ordPos {σ : SignVec} {i : ℕ} : i ∈ ordPos σ ↔ signAt σ i = ordered := by
  simp only [ordPos, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  by_contra hl
  simp only [signAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : σ.length ≤ i),
    Option.getD_none] at h
  cases h

/-- ORACLE: biology/bio_bioproto_category.v -- auxiliary to this port -/
theorem iso_parts {f g : BioMorphism} (h : compose f g = idBio) (i : ℕ) :
    ∃ j, f i = some j ∧ g j = some i := by
  have := congrFun h i
  simp only [compose, idBio] at this
  cases hfi : f i with
  | none => simp [hfi] at this
  | some j => exact ⟨j, rfl, by simpa [hfi] using this⟩

/-- ORACLE: biology/bio_bioproto_category.v -- auxiliary to this port -/
theorem ordPos_card_le {a b : SignVec} {f g : BioMorphism} (hf : SignPreserving a b f)
    (h : compose f g = idBio) : (ordPos a).card ≤ (ordPos b).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun i => (f i).getD 0)
  · intro i hi
    obtain ⟨j, hj, -⟩ := iso_parts h i
    simp only [Finset.mem_coe, mem_ordPos, hj, Option.getD_some] at hi ⊢
    rw [← hf i j hj, hi]
  · intro i _ i' _ e
    obtain ⟨j, hj, hgj⟩ := iso_parts h i
    obtain ⟨j', hj', hgj'⟩ := iso_parts h i'
    simp only [hj, hj', Option.getD_some] at e
    subst e
    exact Option.some.inj (hgj.symm.trans hgj')

/-- Isomorphic objects have the same number of ordered positions. Absent in Rocq.
  ORACLE: biology/bio_bioproto_category.v : bioproto_iso -/
theorem isoInvariant {a b : SignVec} (h : Iso a b) : (ordPos a).card = (ordPos b).card := by
  obtain ⟨f, g, hf, hg, h1, h2⟩ := h
  exact le_antisymm (ordPos_card_le hf h1) (ordPos_card_le hg h2)

/-- A sign flip changes the isomorphism class (Rocq shows only that the identity alignment
  fails). ORACLE: biology/bio_bioproto_category.v : SignFlipBreaksSelfMap -/
theorem signFlip_not_iso {v : SignVec} {p : ℕ} (hp : p < v.length) : ¬ Iso v (flipAt v p) := by
  intro h
  have hc := isoInvariant h
  rw [flipAt_eq_set hp] at hc
  have hlen : (v.set p (neg (signAt v p))).length = v.length := List.length_set ..
  cases hs : signAt v p with
  | ordered =>
    have : ordPos (v.set p transition) = (ordPos v).erase p := by
      ext i; rw [Finset.mem_erase, mem_ordPos, mem_ordPos, signAt_set _ _ _ hp]
      by_cases e : p = i
      · subst e; simp
      · simp [e, Ne.symm e]
    rw [hs] at hc; simp only [neg] at hc
    rw [this, Finset.card_erase_of_mem (mem_ordPos.2 hs)] at hc
    have : 0 < (ordPos v).card := Finset.card_pos.2 ⟨p, mem_ordPos.2 hs⟩
    omega
  | transition =>
    have : ordPos (v.set p ordered) = insert p (ordPos v) := by
      ext i; rw [Finset.mem_insert, mem_ordPos, mem_ordPos, signAt_set _ _ _ hp]
      by_cases e : p = i
      · subst e; simp
      · simp [e, Ne.symm e]
    rw [hs] at hc; simp only [neg] at hc
    rw [this, Finset.card_insert_of_notMem (by rw [mem_ordPos, hs]; decide)] at hc
    omega

/-- Isomorphism is coarser than equality: positions may be permuted.
  ORACLE: biology/bio_bioproto_category.v -- auxiliary to this port -/
theorem iso_swap : Iso [ordered, transition] [transition, ordered] := by
  let f : BioMorphism := fun i => if i = 0 then some 1 else if i = 1 then some 0 else some i
  have hff : compose f f = idBio := by
    funext i
    rcases i with _ | _ | i <;> rfl
  have hp : ∀ a b : SignVec, a = [ordered, transition] ∧ b = [transition, ordered] ∨
      a = [transition, ordered] ∧ b = [ordered, transition] → SignPreserving a b f := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) i j h <;>
      rcases i with _ | _ | i <;> obtain rfl := Option.some.inj h <;> rfl
  exact ⟨f, f, hp _ _ (Or.inl ⟨rfl, rfl⟩), hp _ _ (Or.inr ⟨rfl, rfl⟩), hff, hff⟩

/-! ## "Limits" (`bio_category_limits.v`) -/

/-- ORACLE: biology/bio_category_limits.v : sign_meet -/
def meet : SignClass → SignClass → SignClass
  | ordered, ordered => ordered
  | _, _ => transition

/-- ORACLE: biology/bio_category_limits.v : sign_join -/
def join : SignClass → SignClass → SignClass
  | transition, transition => transition
  | _, _ => ordered

/-- `{Ordered, Transition}` is `Bool`, with meet = `&&`, join = `||`, neg = `!`: every lattice,
  distributivity, complement and De Morgan law of the file is a `Bool` law.
  ORACLE: biology/bio_category_limits.v : meet_comm, meet_assoc, meet_idem, meet_identity,
  meet_absorb, join_comm, join_assoc, join_idem, join_identity, join_absorb, meet_join_absorb,
  join_meet_absorb, meet_distributes_join, join_distributes_meet, meet_complement,
  join_complement, neg_involution, demorgan_meet, demorgan_join -/
def signEquivBool : SignClass ≃ Bool where
  toFun | ordered => true | transition => false
  invFun | true => ordered | false => transition
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

/-- ORACLE: biology/bio_category_limits.v -- auxiliary to this port -/
theorem signEquivBool_ops (a b : SignClass) :
    signEquivBool (meet a b) = (signEquivBool a && signEquivBool b) ∧
      signEquivBool (join a b) = (signEquivBool a || signEquivBool b) ∧
      signEquivBool (neg a) = !signEquivBool a := by
  cases a <;> cases b <;> decide

/-- ORACLE: biology/bio_category_limits.v : vec_meet -/
def vecMeet (a b : SignVec) : SignVec := List.zipWith meet a b

/-- ORACLE: biology/bio_category_limits.v : vec_join, shared_interface -/
def vecJoin (a b : SignVec) : SignVec := List.zipWith join a b

/-- ORACLE: biology/bio_category_limits.v : vec_neg -/
def vecNeg (a : SignVec) : SignVec := a.map neg

/-- ORACLE: biology/bio_category_limits.v : vec_meet_length, vec_join_length, vec_neg_length,
  vec_meet_comm, vec_neg_involution -/
theorem vec_ops (a b : SignVec) :
    (vecMeet a b).length = min a.length b.length ∧ (vecJoin a b).length = min a.length b.length ∧
      (vecNeg a).length = a.length ∧ vecMeet a b = vecMeet b a ∧ vecNeg (vecNeg a) = a := by
  refine ⟨by simp [vecMeet], by simp [vecJoin], by simp [vecNeg], ?_, ?_⟩
  · unfold vecMeet; rw [List.zipWith_comm]; congr; funext x y; cases x <;> cases y <;> rfl
  · simp only [vecNeg, List.map_map]
    conv_rhs => rw [← List.map_id a]
    congr; funext x; cases x <;> rfl

/-- `List.getD_eq_getElem` through core lemmas only (the mathlib proof uses `Classical.choice`). -/
private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {n : ℕ} (h : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- `List.getD_eq_default` through core lemmas only. -/
private theorem getD_eq_default' {α : Type} (l : List α) (d : α) {n : ℕ} (h : l.length ≤ n) :
    l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- ORACLE: biology/bio_category_limits.v -- auxiliary to this port -/
theorem signAt_zipWith (op : SignClass → SignClass → SignClass) :
    ∀ (a b : SignVec) (i : ℕ), i < min a.length b.length →
      signAt (List.zipWith op a b) i = op (signAt a i) (signAt b i)
  | [], _, _, h => absurd h (by rw [List.length_nil, Nat.zero_min]; exact Nat.not_lt_zero _)
  | _ :: _, [], _, h => absurd h (by rw [List.length_nil, Nat.min_zero]; exact Nat.not_lt_zero _)
  | x :: xs, y :: ys, 0, _ => rfl
  | x :: xs, y :: ys, i + 1, h => by
      simp only [List.length_cons] at h
      exact signAt_zipWith op xs ys i (by omega)

/-- ORACLE: biology/bio_category_limits.v : shared_interface_correct, vec_join_nth -/
theorem shared_interface_correct (a b : SignVec) (i : ℕ) (hi : i < min a.length b.length) :
    signAt (vecJoin a b) i = transition ↔
      signAt a i = transition ∧ signAt b i = transition := by
  rw [vecJoin, signAt_zipWith _ _ _ _ hi]
  cases signAt a i <;> cases signAt b i <;> decide

/-- ORACLE: biology/bio_category_limits.v : morphism_into_meet -/
theorem morphism_into_meet {x a b : SignVec} {f : BioMorphism}
    (hf : SignPreserving x (vecMeet a b) f) {i j : ℕ} (hij : f i = some j)
    (ho : signAt x i = ordered) : signAt a j = ordered ∧ signAt b j = ordered := by
  have h := (hf i j hij).symm.trans ho
  by_cases hj : j < min a.length b.length
  · rw [vecMeet, signAt_zipWith _ _ _ _ hj] at h
    revert h; cases signAt a j <;> cases signAt b j <;> decide
  · simp only [vecMeet, signAt] at h
    rw [getD_eq_default' _ _ (by rw [List.length_zipWith]; omega)] at h
    cases h

/-- The summary's "neg(core) = interface" (with core = meet, interface = join) is false.
  ORACLE: biology/bio_category_limits.v : structural_core, shared_interface -/
theorem neg_core_ne_interface :
    vecNeg (vecMeet [ordered] [ordered]) ≠ vecJoin [ordered] [ordered] := by decide

/-- ORACLE: biology/bio_category_limits.v : apply_sign_at -/
def applySignAt : SignVec → ℕ → SignClass → SignVec
  | [], _, _ => []
  | _ :: vs, 0, s => s :: vs
  | x :: vs, p + 1, s => x :: applySignAt vs p s

/-- ORACLE: biology/bio_category_limits.v -- auxiliary to this port -/
theorem applySignAt_eq_set : ∀ (v : SignVec) (p : ℕ) (s : SignClass), applySignAt v p s = v.set p s
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: vs, p + 1, s => by simp [applySignAt, applySignAt_eq_set vs p s]

/-- ORACLE: biology/bio_category_limits.v : mutate_sign -/
def mutateSign (σ : SignVec) (p : ℕ) (flip : Bool) : SignVec :=
  if flip then applySignAt σ p (neg (signAt σ p)) else σ

/-- ORACLE: biology/bio_category_limits.v : non_flip_is_identity, apply_sign_at_length,
  mutate_sign_length, apply_sign_at_other, naturality_away_from_site -/
theorem mutate_facts (σ : SignVec) (p : ℕ) (flip : Bool) :
    mutateSign σ p false = σ ∧ (mutateSign σ p flip).length = σ.length ∧
      ∀ i, i ≠ p → signAt (mutateSign σ p flip) i = signAt σ i := by
  refine ⟨rfl, ?_, ?_⟩
  · cases flip <;> simp [mutateSign, applySignAt_eq_set]
  · intro i hi
    cases flip
    · rfl
    · simp only [mutateSign, if_true, applySignAt_eq_set, signAt, List.getD_eq_getElem?_getD,
        List.getElem?_set, Ne.symm hi, if_false]

/-- Proved for every `p` (the bound hypothesis is not needed); `Admitted` in Rocq.
  ORACLE: biology/bio_category_limits.v : double_mutation_involution -/
theorem double_mutation_involution (σ : SignVec) (p : ℕ) :
    mutateSign (mutateSign σ p true) p true = σ := by
  simp only [mutateSign, if_true, applySignAt_eq_set]
  by_cases hp : p < σ.length
  · rw [List.set_set, signAt_set _ _ _ hp, if_pos rfl]
    apply List.ext_getElem (List.length_set ..)
    intro n h1 _
    simp only [List.getElem_set]
    split_ifs with h
    · subst h; simp only [signAt, getD_eq_getElem' _ _ hp]; cases σ[p] <;> rfl
    · rfl
  · simp only [List.set_eq_of_length_le (show σ.length ≤ p by omega)]

/-- ORACLE: biology/bio_category_limits.v : sign_agreement -/
def agreement : SignVec → SignVec → ℕ
  | x :: xs, y :: ys => (if x = y then 1 else 0) + agreement xs ys
  | _, _ => 0

/-- ORACLE: biology/bio_category_limits.v : agreement_comm, self_agreement, agreement_bounded -/
theorem agreement_self : ∀ a : SignVec, agreement a a = a.length
  | [] => rfl
  | x :: xs => by simp only [agreement, if_true, agreement_self xs, List.length_cons]; omega

/-- ORACLE: biology/bio_category_limits.v -- auxiliary to this port -/
theorem agreement_facts : ∀ a b : SignVec,
    agreement a b = agreement b a ∧ agreement a a = a.length ∧
      agreement a b ≤ min a.length b.length
  | [], [] => ⟨rfl, rfl, Nat.le_refl _⟩
  | [], _ :: _ => ⟨rfl, rfl, Nat.zero_le _⟩
  | x :: xs, [] => ⟨rfl, agreement_self _, Nat.zero_le _⟩
  | x :: xs, y :: ys => by
      obtain ⟨h1, -, h3⟩ := agreement_facts xs ys
      refine ⟨?_, agreement_self _, ?_⟩
      · simp only [agreement, h1]
        by_cases h : x = y
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      · simp only [agreement, List.length_cons]
        split_ifs <;> omega

/-! ## The "Dirac tower" (`bio_dirac_tower.v`) -/

/-- ORACLE: biology/bio_dirac_tower.v : morphism_stability -/
def morphismStability (stab : ℕ → ℤ) (src dst : SignVec) (f : BioMorphism) (i : ℕ) : ℤ :=
  match f i with
  | none => 0
  | some j => if signAt src i = signAt dst j then stab i else -stab i

/-- The whole content of the file: `D(f)` is `stab`, `−stab` or `0` according as `f` keeps
  the sign at `i`, flips it, or leaves `i` unmapped.
  ORACLE: biology/bio_dirac_tower.v : DiracFixedPoint, SignFlipNegation, UnmappedZero,
  IdentityFixedPoint, StabilityDelta_preserved, StabilityDelta_flipped, StabilityDelta_dichotomy,
  SpectralGapPreserved, SpectralGapViolation, CategoryGoF, CategoryLoF, DoubleFlipComposition,
  DoubleFlipViaCompose, DiracComposition -/
theorem morphismStability_cases (stab : ℕ → ℤ) (src dst : SignVec) (f : BioMorphism) (i : ℕ) :
    (f i = none → morphismStability stab src dst f i = 0) ∧
    (∀ j, f i = some j → signAt src i = signAt dst j →
      morphismStability stab src dst f i = stab i) ∧
    (∀ j, f i = some j → signAt src i ≠ signAt dst j →
      morphismStability stab src dst f i = -stab i) := by
  refine ⟨fun h => by simp [morphismStability, h], fun j h e => ?_, fun j h e => ?_⟩ <;>
    simp [morphismStability, h, e]

/-- The tower `D^n` along a list of endomorphisms (outermost first).
  ORACLE: biology/bio_dirac_tower.v : tower_level2, tower_level3, endo_stability -/
def tower (stab : ℕ → ℤ) (sv : SignVec) : List BioMorphism → ℕ → ℤ
  | [] => stab
  | f :: fs => morphismStability (tower stab sv fs) sv sv f

/-- The tower is constant at every finite depth, for sign-preserving endomorphisms defined at
  `i` (Rocq: depths 2 and 3, "pattern extends inductively").
  ORACLE: biology/bio_dirac_tower.v : TowerConvergence, TowerLevel3Convergence, TowerIdentity -/
theorem tower_converges (stab : ℕ → ℤ) (sv : SignVec) (i : ℕ) :
    ∀ fs : List BioMorphism, (∀ f ∈ fs, SignPreserving sv sv f ∧ (f i).isSome) →
      tower stab sv fs i = stab i
  | [], _ => rfl
  | f :: fs, h => by
      obtain ⟨hsp, hdef⟩ := h f (List.mem_cons_self ..)
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hdef
      simp only [tower]
      rw [(morphismStability_cases _ _ _ f i).2.1 j hj (hsp i j hj)]
      exact tower_converges stab sv i fs (fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- ORACLE: biology/bio_dirac_tower.v : endo_sign -/
def endoSign (stab : ℕ → ℤ) (sv : SignVec) (f : BioMorphism) (i : ℕ) : SignClass :=
  if 0 < morphismStability stab sv sv f i then ordered else transition

/-- "D(End(G)) ≅ G": if `sv` is the sign of `stab` at `i`, a sign-preserving endomorphism
  defined at `i` reproduces it. A restatement of `morphismStability_cases`.
  ORACLE: biology/bio_dirac_tower.v : CategorySelfApplication, EndoSignReproduction_ordered,
  EndoSignReproduction_transition, well_formed -/
theorem category_self_application (stab : ℕ → ℤ) (sv : SignVec) (f : BioMorphism) (i j : ℕ)
    (hwf : signAt sv i = if 0 < stab i then ordered else transition)
    (hij : f i = some j) (hf : SignPreserving sv sv f) : endoSign stab sv f i = signAt sv i := by
  rw [endoSign, (morphismStability_cases _ _ _ f i).2.1 j hij (hf i j hij), hwf]

end TDLean.Biology.BioCategory
