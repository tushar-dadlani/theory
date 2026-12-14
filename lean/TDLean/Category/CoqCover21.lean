/-
  TDLean.Category.CoqCover21 -- the unnamed results of `category-topos/CategoryInterval.v`,
  `CapsuleCorrespondence.v`, `UnifiedMonad.v` and `SOL.v` (phase 2 of the Coq migration).

  * `CategoryInterval.v`: "Ω = Prop" with funext + propext; the classifying maps of
    `(0,1]` and `[0,1]` differ exactly at `0`; curry/uncurry are inverse; the `Partial`
    lifting (`Option`) absorbs on `Undefined`. `no_reflexive_in_Set` is Cantor
    (`Lawvere.cantor`). The `Category` record is never instantiated in the file.
  * `CapsuleCorrespondence.v`: the "capsule network correspondence" is `Nat.mul_mod`,
    `Nat.add_mod`, `Nat.mod_small` and a three-way case split; nothing about capsule
    networks or routing is proved.
  * `UnifiedMonad.v`: `mbind P f := fun cell => f (P cell) cell` is the reader monad's bind
    on `Cell → Value`; the "monad laws" are `rfl`.
  * `SOL.v`: `Axiom kernel_monotone` is a theorem (a complete system on the composed
    observation set exists); `sol_check_total` (Admitted) is true by the same construction.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import Mathlib.Data.Real.Basic
import TDLean.Category.Lawvere

namespace TDLean.Category.CoqCover21

/-! ### `CategoryInterval.v` -/

/-- `GeometryInterval.v : affine_interval` `(0,1]`. -/
def affineI (x : ℝ) : Prop := 0 < x ∧ x ≤ 1

/-- `GeometryInterval.v : projective_interval` `[0,1]`. -/
def projectiveI (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- `CategoryInterval.v : Partial`. -/
inductive Partial (A : Type*) | defined (a : A) | undefined

/-- `CategoryInterval.v : partial_apply`. -/
def partialApply {A : Type*} : Partial (A → Partial A) → Partial A → Partial A
  | .defined g, .defined a => g a
  | _, _ => .undefined

/-- The honest content of `CategoryInterval.v` Parts 2-4, 6: predicate extensionality
  ("subobject classifier"), the classifier gap at `0`, the curry/uncurry bijection, the
  absorption of `Undefined`, and Cantor for `Iso G (G → Prop)` (via `Lawvere.cantor`).
  ORACLE: category-topos/CategoryInterval.v : subobject_classifier_ext classifier_gap curry_uncurry uncurry_curry no_reflexive_in_Set undefined_absorbs_left undefined_absorbs_right -/
theorem categoryInterval_facts :
    (∀ (X : Type) (P Q : X → Prop), (∀ x, P x ↔ Q x) → P = Q) ∧
    (affineI ≠ projectiveI ∧ ∀ x, x ≠ 0 → (affineI x ↔ projectiveI x)) ∧
    (∀ (A B C : Type) (f : A → B → C), Function.curry (Function.uncurry f) = f) ∧
    (∀ (A B C : Type) (f : A × B → C), Function.uncurry (Function.curry f) = f) ∧
    (∀ G : Type, Nonempty G → ¬ ∃ (toF : G → (G → Prop)) (fr : (G → Prop) → G),
      (∀ b, toF (fr b) = b) ∧ ∀ a, fr (toF a) = a) ∧
    (∀ (A : Type) (x : Partial A), partialApply .undefined x = .undefined) ∧
    (∀ (A : Type) (f : Partial (A → Partial A)), partialApply f .undefined = .undefined) := by
  refine ⟨fun X P Q h => funext fun x => propext (h x), ⟨fun h => ?_, fun x hx => ?_⟩,
    fun _ _ _ _ => rfl, fun _ _ _ f => Function.uncurry_curry f,
    fun G _ ⟨toF, fr, h1, _⟩ => Lawvere.cantor toF fun b => ⟨fr b, h1 b⟩,
    fun _ x => by cases x <;> rfl, fun _ f => by cases f <;> rfl⟩
  · have : projectiveI 0 := ⟨le_rfl, zero_le_one⟩
    rw [← h] at this
    exact lt_irrefl _ this.1
  · exact ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩⟩

/-! ### `CapsuleCorrespondence.v` -/

/-- `CapsuleCorrespondence.v : SymType`. -/
inductive SymType | I | N | F
  deriving DecidableEq

/-- `CapsuleCorrespondence.v : classify_residue` (ignores `p`). -/
def classifyResidue (_p r : ℕ) : SymType :=
  if r = 0 then .F else if r % 2 = 0 then .I else .N

/-- `CAPSULE_CORRESPONDENCE` (minus `capsule_equality`, which is `id` injective since
  `pose := id`): residues commute with `*` and `+`, `classify_residue` is total, and a
  residue below `p` is its own remainder. The hypotheses `p > 0` are not needed.
  ORACLE: category-topos/CapsuleCorrespondence.v : capsule_equivariance_mul capsule_equivariance_add residue_at_definite_position CAPSULE_CORRESPONDENCE -/
theorem capsule_correspondence :
    (∀ p a x : ℕ, a * x % p = a % p * (x % p) % p) ∧
    (∀ p a x : ℕ, (a + x) % p = (a % p + x % p) % p) ∧
    (∀ p r, classifyResidue p r = .I ∨ classifyResidue p r = .N ∨ classifyResidue p r = .F) ∧
    (∀ p r : ℕ, r < p → r % p = r) := by
  refine ⟨fun p a x => Nat.mul_mod a x p, fun p a x => Nat.add_mod a x p, fun p r => ?_,
    fun _ _ h => Nat.mod_eq_of_lt h⟩
  unfold classifyResidue
  split_ifs <;> simp

/-! ### `UnifiedMonad.v` -/

/-- `UnifiedMonad.v : Value`. -/
inductive Value | vBool (b : Bool) | vColor (c : ℕ)

/-- `UnifiedMonad.v : extract_equals`. -/
def extractEquals (E : ℕ → Value) (t : ℕ) : ℕ → Value := fun cell =>
  match E cell with
  | .vColor c => .vBool (c == t)
  | .vBool _ => .vBool false

/-- `UnifiedMonad.v : if_else`. -/
def ifElse (P E1 E2 : ℕ → Value) : ℕ → Value := fun cell =>
  match P cell with
  | .vBool true => E1 cell
  | _ => E2 cell

/-- `UnifiedMonad.v : mbind` (reader-monad bind). -/
def mbind (P : ℕ → Value) (f : Value → ℕ → Value) : ℕ → Value := fun cell => f (P cell) cell

/-- The "unified monad" laws (all `rfl`: the reader monad on `Cell → Value`) and the
  extract/predicate round trip.
  ORACLE: category-topos/UnifiedMonad.v : extract_pred_roundtrip left_unit right_unit associativity UNIFIED_MONAD -/
theorem unified_monad :
    (∀ (c : ℕ) (f : Value → ℕ → Value) cell, mbind (fun _ => .vColor c) f cell = f (.vColor c) cell) ∧
    (∀ m cell, mbind m (fun v _ => v) cell = m cell) ∧
    (∀ m (f g : Value → ℕ → Value) cell,
      mbind (mbind m f) g cell = mbind m (fun v => mbind (f v) g) cell) ∧
    (∀ (E : ℕ → Value) c Ed cell, E cell = .vColor c →
      ifElse (extractEquals E c) E Ed cell = E cell) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun E c Ed cell h => ?_⟩
  have hc : (c == c) = true := beq_iff_eq.2 rfl
  simp only [ifElse, extractEquals, h, hc]

/-! ### `SOL.v` -/

/-- `SOL.v : DiscoveredSystem` (observation set = its positive size; predicates dropped). -/
structure DiscoveredSystem where
  obsSize : ℕ
  obsPos : 0 < obsSize
  complete : Bool
  kernelSize : ℕ
  complete_iff : complete = true ↔ kernelSize = 0

/-- The complete system on `n > 0` observations. -/
def completeOn (n : ℕ) (h : 0 < n) : DiscoveredSystem :=
  ⟨n, h, true, 0, ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- `Axiom kernel_monotone` is a theorem, and so are `compose_complete` (no hypotheses
  needed), `sol_check_total` (Admitted in Rocq), `sol_incomplete_is_informative` and
  `sol_composition_helps`.
  ORACLE: category-topos/SOL.v : kernel_monotone compose_complete sol_check_total sol_incomplete_is_informative sol_composition_helps -/
theorem sol_facts :
    (∀ sa sb : DiscoveredSystem, ∃ sc : DiscoveredSystem,
      sc.obsSize = sa.obsSize + sb.obsSize ∧ sc.kernelSize ≤ sa.kernelSize + sb.kernelSize) ∧
    (∃ sc : DiscoveredSystem, sc.complete = true) ∧
    (∀ n, 0 < n → ∃ sys : DiscoveredSystem, sys.obsSize = n) ∧
    (∀ sys : DiscoveredSystem, sys.complete = false → 0 < sys.kernelSize) := by
  refine ⟨fun sa sb => ⟨completeOn _ (Nat.lt_of_lt_of_le sa.obsPos (Nat.le_add_right _ _)), rfl, Nat.zero_le _⟩,
    ⟨completeOn 1 Nat.one_pos, rfl⟩, fun n h => ⟨completeOn n h, rfl⟩, fun sys h => ?_⟩
  rcases Nat.eq_zero_or_pos sys.kernelSize with h0 | h0
  · rw [sys.complete_iff.2 h0] at h; exact absurd h (by decide)
  · exact h0

end TDLean.Category.CoqCover21
