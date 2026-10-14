/-
  TDLean.Spectral.FiniteTopology -- a continuous map between two finite Alexandrov spaces.

  ORACLE: spectral-theory/FiniteTopology.v

  WHAT IS PROVED. On `two = {L, R}` with `L ≤ R` and the chain `three = {A, B, C}`: the order
  relations are reflexive and transitive (`le2_refl`, `le2_trans`, `le3_refl`, `le3_trans`),
  the carriers are enumerated (`finite2`, `finite3`), `{R}`, `two` and `{C}` are up-sets
  (`open_R`, `open_full2`, `open_C3`), `{L}` is not (`not_open_L`), the map
  `f : A, B ↦ L, C ↦ R` is monotone (`f_mono`) hence pulls up-sets back to up-sets
  (`f_continuous`), and `f⁻¹{R} = {C}` (`preim_R_is_C`); `finite_topology` bundles all ten.
  All 14 Rocq results are ported, over `PosetTopology.Op`.

  MATHLIB IDENTIFICATIONS.
  * `le2`, `le3` are made the `≤` of `PartialOrder` instances (antisymmetry, which Rocq does
    not state, holds), and both types carry mathlib's upper-set (Alexandrov) topology
    `Topology.IsUpperSet`, so `Op le2 U ↔ IsOpen {x | U x}` (`Op_le2_iff_isOpen`, via
    `PosetTopology.Op_iff_isOpen`); `Fintype` instances with cards 2 and 3.
  * `two` is mathlib's Sierpiński space: `twoOrderIsoProp : two ≃o Prop` (`L ↦ False`,
    `R ↦ True`) and `twoHomeomorphProp : two ≃ₜ Prop` (mathlib's `Prop` topology is
    `generateFrom {{True}}`, which is the upper-set topology). `three ≃o Fin 3`
    (`threeOrderIsoFin`).
  * `f_continuous'`: `Continuous f` in mathlib's sense, from
    `Topology.IsUpperSet.monotone_iff_continuous`; `not_isOpen_L : ¬ IsOpen {L}` — the
    topology is not discrete, so `two` is not `DiscreteTopology`.

  FINDINGS. All statements are true as stated; nothing vacuous. The header's "every finite
  topology is Alexandrov" is not a theorem of the file (mathlib: `Finite.toAlexandrovDiscrete`
  -- not used here). `f_continuous` is literally `PosetTopology.continuous_of_monotone` at
  `f_mono`, as the Rocq comment says. Axioms: Rocq closed; `finite_topology` and `not_isOpen_L`
  report `[propext]` only; the continuity/homeomorphism bridges are L1.
-/
import TDLean.Spectral.PosetTopology
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.DeriveFintype

namespace TDLean.Spectral.FiniteTopology

open TDLean.Spectral.PosetTopology

/-! ## 1. Two finite posets -/

/-- Rocq `two`. -/
inductive two | L | R
  deriving DecidableEq, Fintype

/-- Rocq `three`. -/
inductive three | A | B | C
  deriving DecidableEq, Fintype

open two three

/-- Rocq `le2`. -/
def le2 : two → two → Prop
  | L, _ => True
  | R, R => True
  | R, L => False

/-- Rocq `le3`. -/
def le3 : three → three → Prop
  | A, _ => True
  | B, A => False
  | B, _ => True
  | C, C => True
  | C, _ => False

/-- ORACLE: spectral-theory/FiniteTopology.v : le2_refl. -/
theorem le2_refl (x : two) : le2 x x := by cases x <;> trivial

/-- ORACLE: spectral-theory/FiniteTopology.v : le2_trans. -/
theorem le2_trans (x y z : two) : le2 x y → le2 y z → le2 x z := by
  cases x <;> cases y <;> cases z <;> simp [le2]

/-- ORACLE: spectral-theory/FiniteTopology.v : le3_refl. -/
theorem le3_refl (x : three) : le3 x x := by cases x <;> trivial

/-- ORACLE: spectral-theory/FiniteTopology.v : le3_trans. -/
theorem le3_trans (x y z : three) : le3 x y → le3 y z → le3 x z := by
  cases x <;> cases y <;> cases z <;> simp [le3]

/-- Rocq `elts2`. -/
def elts2 : List two := [L, R]

/-- Rocq `elts3`. -/
def elts3 : List three := [A, B, C]

/-- ORACLE: spectral-theory/FiniteTopology.v : finite2. -/
theorem finite2 (x : two) : x ∈ elts2 := by cases x <;> simp [elts2]

/-- ORACLE: spectral-theory/FiniteTopology.v : finite3. -/
theorem finite3 (x : three) : x ∈ elts3 := by cases x <;> simp [elts3]

/-! ## 2. The Alexandrov opens -/

/-- ORACLE: spectral-theory/FiniteTopology.v : open_R. -/
theorem open_R : Op le2 (fun z => z = R) := by
  intro x y hx hxy; subst hx; cases y
  · exact hxy.elim
  · rfl

/-- ORACLE: spectral-theory/FiniteTopology.v : open_full2. -/
theorem open_full2 : Op le2 (fun _ => True) := fun _ _ _ _ => trivial

/-- ORACLE: spectral-theory/FiniteTopology.v : not_open_L. -/
theorem not_open_L : ¬ Op le2 (fun z => z = L) := fun h => by
  have := h L R rfl trivial; cases this

/-- ORACLE: spectral-theory/FiniteTopology.v : open_C3. -/
theorem open_C3 : Op le3 (fun z => z = C) := by
  intro x y hx hxy; subst hx; cases y <;> first | rfl | exact hxy.elim

/-! ## 3. The map and its continuity -/

/-- Rocq `f`. -/
def f : three → two
  | A => L
  | B => L
  | C => R

/-- ORACLE: spectral-theory/FiniteTopology.v : f_mono. -/
theorem f_mono (a b : three) : le3 a b → le2 (f a) (f b) := by
  cases a <;> cases b <;> simp [le3, le2, f]

/-- Rocq `preimf`. -/
def preimf (V : two → Prop) : three → Prop := fun x => V (f x)

/-- ORACLE: spectral-theory/FiniteTopology.v : f_continuous.
    Exactly `PosetTopology.continuous_of_monotone le3 le2 f f_mono`. -/
theorem f_continuous (V : two → Prop) (hV : Op le2 V) : Op le3 (preimf V) :=
  continuous_of_monotone le3 le2 f f_mono V hV

/-- ORACLE: spectral-theory/FiniteTopology.v : preim_R_is_C. -/
theorem preim_R_is_C (x : three) : preimf (fun z => z = R) x ↔ x = C := by
  cases x <;> simp [preimf, f]

/-- ORACLE: spectral-theory/FiniteTopology.v : finite_topology. -/
theorem finite_topology :
    (∀ x, le2 x x) ∧ (∀ x y z, le2 x y → le2 y z → le2 x z)
    ∧ (∀ x, le3 x x) ∧ (∀ x y z, le3 x y → le3 y z → le3 x z)
    ∧ (∀ x, x ∈ elts2) ∧ (∀ x, x ∈ elts3)
    ∧ (¬ Op le2 (fun z => z = L))
    ∧ (∀ a b, le3 a b → le2 (f a) (f b))
    ∧ (∀ V, Op le2 V → Op le3 (preimf V))
    ∧ (∀ x, preimf (fun z => z = R) x ↔ x = C) :=
  ⟨le2_refl, le2_trans, le3_refl, le3_trans, finite2, finite3, not_open_L, f_mono,
    f_continuous, preim_R_is_C⟩

/-! ## mathlib: partial orders, upper-set topology, Sierpiński space -/

instance : PartialOrder two where
  le := le2
  le_refl := le2_refl
  le_trans := le2_trans
  le_antisymm a b := by cases a <;> cases b <;> simp [le2]

instance : PartialOrder three where
  le := le3
  le_refl := le3_refl
  le_trans := le3_trans
  le_antisymm a b := by cases a <;> cases b <;> simp [le3]

instance : TopologicalSpace two := Topology.upperSet two
instance : Topology.IsUpperSet two := ⟨rfl⟩
instance : TopologicalSpace three := Topology.upperSet three
instance : Topology.IsUpperSet three := ⟨rfl⟩

theorem card_two : Fintype.card two = 2 := rfl
theorem card_three : Fintype.card three = 3 := rfl

/-- Rocq's opens of `two` are mathlib's open sets of the upper-set topology. -/
theorem Op_le2_iff_isOpen (U : two → Prop) : Op le2 U ↔ IsOpen {x | U x} :=
  Op_iff_isOpen (X := two) U

/-- Rocq's opens of `three` are mathlib's open sets of the upper-set topology. -/
theorem Op_le3_iff_isOpen (U : three → Prop) : Op le3 U ↔ IsOpen {x | U x} :=
  Op_iff_isOpen (X := three) U

/-- `not_open_L` in mathlib's terms: `{L}` is not open (the topology is not discrete). -/
theorem not_isOpen_L : ¬ IsOpen ({L} : Set two) := by
  rw [show ({L} : Set two) = {x | x = L} from rfl, ← Op_le2_iff_isOpen]
  exact not_open_L

/-- `f` is continuous in mathlib's sense. -/
theorem f_continuous' : Continuous f :=
  Topology.IsUpperSet.monotone_iff_continuous.1 f_mono

/-- `three` is the chain `Fin 3`. -/
def threeOrderIsoFin : three ≃o Fin 3 where
  toFun | A => 0 | B => 1 | C => 2
  invFun i := if i = 0 then A else if i = 1 then B else C
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    change _ ↔ le3 a b
    cases a <;> cases b <;> simp only [Equiv.coe_fn_mk, le3] <;> decide

/-- `two` is the Sierpiński order `False ≤ True`. -/
noncomputable def twoOrderIsoProp : two ≃o Prop where
  toFun | L => False | R => True
  invFun p := by classical exact if p then R else L
  left_inv x := by cases x <;> simp
  right_inv p := by by_cases hp : p <;> simp [hp]
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [LE.le, le2]

/-- `two` is mathlib's Sierpiński space `Prop` (an order isomorphism of upper-set spaces is a
    homeomorphism). -/
noncomputable def twoHomeomorphProp : two ≃ₜ Prop where
  toEquiv := twoOrderIsoProp.toEquiv
  continuous_toFun := Topology.IsUpperSet.monotone_iff_continuous.1 twoOrderIsoProp.monotone
  continuous_invFun :=
    Topology.IsUpperSet.monotone_iff_continuous.1 twoOrderIsoProp.symm.monotone

end TDLean.Spectral.FiniteTopology
