/-
  TDLean.Spectral.PosetTopology

  ORACLE: spectral-theory/PosetTopology.v

  WHAT IS PROVED. For relations `leX`, `leY` (reflexive and transitive where Rocq assumes it):
  the up-sets `Op leX` contain `∅`, the whole space, and are closed under binary intersections
  and arbitrary unions; principal up-sets are open; `leX x y` iff every open set containing
  `x` contains `y`; preimages of up-sets under a monotone map are up-sets; for a Galois
  connection `leY (alpha x) y ↔ leX x (gamma y)`, `cl = gamma ∘ alpha` is extensive, monotone
  and idempotent up to `leX`-equivalence (`poset_topology`). Instance: `FreeDivMeet.fle`.

  MATHLIB IDENTIFICATIONS (for a `Preorder`, `le = (· ≤ ·)`).
  * `Op (· ≤ ·) U ↔ IsUpperSet {x | U x}` (`Op_iff_isUpperSet`), and for the upper-set
    (Alexandrov) topology `Topology.IsUpperSet X`, `Op (· ≤ ·) U ↔ IsOpen {x | U x}`
    (`Op_iff_isOpen`). That topology is `AlexandrovDiscrete` in mathlib (opens are also
    closed under arbitrary intersections, which the Rocq file does not state).
  * `specialization` is `Topology.IsUpperSet.specializes_iff_le`: `x ≤ y ↔ y ⤳ x`
    (`le_iff_specializes`).
  * `continuous_of_monotone` is one half of `Topology.IsUpperSet.monotone_iff_continuous`
    (`monotone_iff_continuous`).
  * `cl` is mathlib's `GaloisConnection.closureOperator` (`cl_eq_closureOperator`), a bundled
    `ClosureOperator X` for a partial order.
  * `fle` is the product order on `ℕ × ℕ` (`FreeDivMeet.fle_iff`); its principal opens are
    `Set.Ici a` (`divisibility_up_open_mathlib`).

  FINDINGS.
  * All 18 Rocq results are correct as stated. Each result here carries only the Section
    hypotheses it uses: `open_empty/full/inter/union` need none, `open_up` only `leX_trans`,
    `counit` only `leX_refl`, `cl_extensive` only `leY_refl`.
  * The header's claim that the fixed points of `cl` "form the closed sets" of a topology is
    not a theorem of the file, and is not true in general: fixed points of a closure operator
    form a Moore family (closed under meets), not under finite joins. Nothing about the
    fixed points is proved in Rocq.
  * Rocq: "Closed under the global context". Here the relational transcriptions use no
    axioms beyond what the elaborator inserts; bridges to topology are tier L1.
-/
import TDLean.Spectral.FreeDivMeet
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Order.Closure

namespace TDLean.Spectral.PosetTopology

open TDLean.Spectral.FreeDivMeet

/-- ORACLE: spectral-theory/PosetTopology.v : Op. -/
def Op {X : Type*} (le : X → X → Prop) (U : X → Prop) : Prop :=
  ∀ x y, U x → le x y → U y

section PosetTop

variable {X Y : Type*} (leX : X → X → Prop) (leY : Y → Y → Prop)

/-! ### 1. The Alexandrov topology -/

/-- ORACLE: spectral-theory/PosetTopology.v : open_empty. -/
theorem open_empty : Op leX (fun _ => False) := fun _ _ h _ => h

/-- ORACLE: spectral-theory/PosetTopology.v : open_full. -/
theorem open_full : Op leX (fun _ => True) := fun _ _ _ _ => trivial

/-- ORACLE: spectral-theory/PosetTopology.v : open_inter. -/
theorem open_inter (U V : X → Prop) (hU : Op leX U) (hV : Op leX V) :
    Op leX (fun x => U x ∧ V x) := fun x y h hxy => ⟨hU x y h.1 hxy, hV x y h.2 hxy⟩

/-- ORACLE: spectral-theory/PosetTopology.v : open_union. -/
theorem open_union (I : Type*) (F : I → X → Prop) (hF : ∀ i, Op leX (F i)) :
    Op leX (fun x => ∃ i, F i x) := fun x y ⟨i, hi⟩ hxy => ⟨i, hF i x y hi hxy⟩

/-- ORACLE: spectral-theory/PosetTopology.v : up. -/
def up (a : X) : X → Prop := fun z => leX a z

/-- ORACLE: spectral-theory/PosetTopology.v : open_up. -/
theorem open_up (leX_trans : ∀ x y z, leX x y → leX y z → leX x z) (a : X) :
    Op leX (up leX a) := fun x y hx hxy => leX_trans a x y hx hxy

/-- ORACLE: spectral-theory/PosetTopology.v : specialization. -/
theorem specialization (leX_refl : ∀ x, leX x x)
    (leX_trans : ∀ x y z, leX x y → leX y z → leX x z) (x y : X) :
    leX x y ↔ ∀ U, Op leX U → U x → U y :=
  ⟨fun hxy _ hU hx => hU x y hx hxy, fun h => h (up leX x) (open_up leX leX_trans x) (leX_refl x)⟩

/-! ### 2. Monotone maps are continuous -/

/-- ORACLE: spectral-theory/PosetTopology.v : preim. -/
def preim (f : X → Y) (V : Y → Prop) : X → Prop := fun x => V (f x)

/-- ORACLE: spectral-theory/PosetTopology.v : continuous_of_monotone. -/
theorem continuous_of_monotone (f : X → Y) (f_mono : ∀ a b, leX a b → leY (f a) (f b))
    (V : Y → Prop) (hV : Op leY V) : Op leX (preim f V) :=
  fun x y hx hxy => hV (f x) (f y) hx (f_mono x y hxy)

/-! ### 3. A Galois connection gives a closure operator -/

variable (alpha : X → Y) (gamma : Y → X)

/-- ORACLE: spectral-theory/PosetTopology.v : cl. -/
def cl (x : X) : X := gamma (alpha x)

variable {leX leY alpha gamma}
variable (galois : ∀ x y, leY (alpha x) y ↔ leX x (gamma y))
include galois

/-- ORACLE: spectral-theory/PosetTopology.v : cl_extensive. -/
theorem cl_extensive (leY_refl : ∀ y, leY y y) (x : X) : leX x (cl alpha gamma x) :=
  (galois x (alpha x)).1 (leY_refl _)

/-- ORACLE: spectral-theory/PosetTopology.v : counit. -/
theorem counit (leX_refl : ∀ x, leX x x) (y : Y) : leY (alpha (gamma y)) y :=
  (galois (gamma y) y).2 (leX_refl _)

/-- ORACLE: spectral-theory/PosetTopology.v : gamma_mono. -/
theorem gamma_mono (leX_refl : ∀ x, leX x x) (leY_trans : ∀ a b c, leY a b → leY b c → leY a c)
    (u v : Y) (huv : leY u v) : leX (gamma u) (gamma v) :=
  (galois (gamma u) v).1 (leY_trans _ _ _ (counit galois leX_refl u) huv)

/-- ORACLE: spectral-theory/PosetTopology.v : alpha_mono. -/
theorem alpha_mono (leX_trans : ∀ x y z, leX x y → leX y z → leX x z)
    (leY_refl : ∀ y, leY y y) (a b : X) (hab : leX a b) : leY (alpha a) (alpha b) :=
  (galois a (alpha b)).2 (leX_trans _ _ _ hab (cl_extensive galois leY_refl b))

/-- ORACLE: spectral-theory/PosetTopology.v : cl_monotone. -/
theorem cl_monotone (leX_refl : ∀ x, leX x x) (leX_trans : ∀ x y z, leX x y → leX y z → leX x z)
    (leY_refl : ∀ y, leY y y) (leY_trans : ∀ a b c, leY a b → leY b c → leY a c)
    (a b : X) (hab : leX a b) : leX (cl alpha gamma a) (cl alpha gamma b) :=
  gamma_mono galois leX_refl leY_trans _ _ (alpha_mono galois leX_trans leY_refl a b hab)

/-- ORACLE: spectral-theory/PosetTopology.v : cl_idempotent. -/
theorem cl_idempotent (leX_refl : ∀ x, leX x x) (leY_refl : ∀ y, leY y y)
    (leY_trans : ∀ a b c, leY a b → leY b c → leY a c) (x : X) :
    leX (cl alpha gamma (cl alpha gamma x)) (cl alpha gamma x)
    ∧ leX (cl alpha gamma x) (cl alpha gamma (cl alpha gamma x)) :=
  ⟨gamma_mono galois leX_refl leY_trans _ _ (counit galois leX_refl _),
    cl_extensive galois leY_refl _⟩

omit galois in
/-- ORACLE: spectral-theory/PosetTopology.v : poset_topology. -/
theorem poset_topology (leX_refl : ∀ x, leX x x)
    (leX_trans : ∀ x y z, leX x y → leX y z → leX x z) (leY_refl : ∀ y, leY y y)
    (leY_trans : ∀ a b c, leY a b → leY b c → leY a c)
    (f : X → Y) (f_mono : ∀ a b, leX a b → leY (f a) (f b))
    (galois : ∀ x y, leY (alpha x) y ↔ leX x (gamma y)) :
    (Op leX (fun _ => False) ∧ Op leX (fun _ => True)
      ∧ (∀ U V, Op leX U → Op leX V → Op leX (fun x => U x ∧ V x))
      ∧ (∀ (I : Type) (F : I → X → Prop), (∀ i, Op leX (F i)) → Op leX (fun x => ∃ i, F i x)))
    ∧ (∀ x y, leX x y ↔ ∀ U, Op leX U → U x → U y)
    ∧ (∀ V, Op leY V → Op leX (preim f V))
    ∧ (∀ x, leX x (cl alpha gamma x))
    ∧ (∀ a b, leX a b → leX (cl alpha gamma a) (cl alpha gamma b))
    ∧ (∀ x, leX (cl alpha gamma (cl alpha gamma x)) (cl alpha gamma x)
        ∧ leX (cl alpha gamma x) (cl alpha gamma (cl alpha gamma x))) :=
  ⟨⟨open_empty leX, open_full leX, open_inter leX, fun I F => open_union leX I F⟩,
    specialization leX leX_refl leX_trans, continuous_of_monotone leX leY f f_mono,
    cl_extensive galois leY_refl, cl_monotone galois leX_refl leX_trans leY_refl leY_trans,
    cl_idempotent galois leX_refl leY_refl leY_trans⟩

end PosetTop

/-! ## Mathlib: upper-set (Alexandrov) topology, specialization, closure operators -/

section Mathlib

variable {X Y : Type*} [Preorder X] [Preorder Y]

/-- `Op` for the order relation is mathlib's `IsUpperSet`. -/
theorem Op_iff_isUpperSet (U : X → Prop) : Op (· ≤ ·) U ↔ IsUpperSet {x | U x} :=
  ⟨fun h _ _ hab ha => h _ _ ha hab, fun h _ _ hx hxy => h hxy hx⟩

/-- In the upper-set (Alexandrov) topology, `Op` is exactly `IsOpen`. -/
theorem Op_iff_isOpen [TopologicalSpace X] [Topology.IsUpperSet X] (U : X → Prop) :
    Op (· ≤ ·) U ↔ IsOpen {x | U x} := by
  rw [Op_iff_isUpperSet, Topology.IsUpperSet.isOpen_iff_isUpperSet]

/-- `specialization` in mathlib's language: `x ≤ y ↔ y ⤳ x`. -/
theorem le_iff_specializes [TopologicalSpace X] [Topology.IsUpperSet X] (x y : X) :
    x ≤ y ↔ y ⤳ x :=
  Topology.IsUpperSet.specializes_iff_le.symm

/-- `continuous_of_monotone`, sharpened to mathlib's equivalence. -/
theorem monotone_iff_continuous [TopologicalSpace X] [Topology.IsUpperSet X]
    [TopologicalSpace Y] [Topology.IsUpperSet Y] (f : X → Y) : Monotone f ↔ Continuous f :=
  Topology.IsUpperSet.monotone_iff_continuous

/-- `cl` is mathlib's closure operator of the Galois connection. -/
theorem cl_eq_closureOperator {X : Type*} [PartialOrder X] {alpha : X → Y} {gamma : Y → X}
    (gc : GaloisConnection alpha gamma) (x : X) : cl alpha gamma x = gc.closureOperator x :=
  rfl

/-- The Rocq hypothesis `galois` is mathlib's `GaloisConnection`. -/
theorem galois_iff_galoisConnection (alpha : X → Y) (gamma : Y → X) :
    (∀ x y, alpha x ≤ y ↔ x ≤ gamma y) ↔ GaloisConnection alpha gamma := Iff.rfl

end Mathlib

/-! ## The divisibility lattice instance -/

/-- ORACLE: spectral-theory/PosetTopology.v : fle_refl. -/
theorem fle_refl (u : F) : fle u u := le_refl (a := u)

/-- ORACLE: spectral-theory/PosetTopology.v : fle_trans. -/
theorem fle_trans (u v w : F) (h1 : fle u v) (h2 : fle v w) : fle u w :=
  le_trans (a := u) (b := v) (c := w) h1 h2

/-- ORACLE: spectral-theory/PosetTopology.v : divisibility_up_open. -/
theorem divisibility_up_open (a : F) : Op fle (up fle a) := open_up fle fle_trans a

/-- ORACLE: spectral-theory/PosetTopology.v : divisibility_inter_open. -/
theorem divisibility_inter_open (U V : F → Prop) (hU : Op fle U) (hV : Op fle V) :
    Op fle (fun x => U x ∧ V x) := open_inter fle U V hU hV

/-- `up fle a` is mathlib's `Set.Ici a`, an upper set of `ℕ × ℕ`. -/
theorem divisibility_up_open_mathlib (a : F) :
    {x | up fle a x} = Set.Ici a ∧ IsUpperSet (Set.Ici a) :=
  ⟨rfl, isUpperSet_Ici a⟩

end TDLean.Spectral.PosetTopology
