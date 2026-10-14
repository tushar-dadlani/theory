/-
  TDLean.Spectral.PadicRing

  ORACLE: spectral-theory/PadicRing.v

  WHAT IS PROVED. On `PadicIntegers.Zp p` (coherent residue sequences), pointwise equality
  `Zeq` is an equivalence, the digit read-outs of `Zzero, Zone, Zadd, Zmul` hold by `rfl`, and
  `Zadd, Zmul, Zzero, Zone` satisfy the commutative-semiring laws the Rocq file lists
  (commutativity, associativity, left units, left absorption by `0`, left distributivity),
  bundled as `Zp_comm_semiring`.

  MATHLIB IDENTIFICATIONS.
  * `Zeq X Y ↔ X = Y` (`Zeq_iff_eq`): pointwise digit equality is equality of the subtype,
    so every `Zeq` law is an equation.
  * `PadicIntegers` already gives `Zp p` mathlib's `CommRing` with `+ = Zadd`, `* = Zmul`
    (`instCommRing`, `add_eq_Zadd`, `mul_eq_Zmul`), `Zp p ≃+* lim ZMod (p^n)` and, for `p`
    prime, `Zp p ≃+* ℤ_[p]` (`zpEquivPadicInt`). `Zp_comm_semiring_of_commRing` re-derives
    the bundle from that structure.

  FINDINGS.
  * The Rocq Section hypothesis `Hp : 2 ≤ p` is used only by `redcoh_lt`. Every semiring law,
    including the unit laws, holds for every `p` (including `p = 0, 1`): coherence alone
    gives `a n % p^n = a n` (`redcoh_mod_self`), which is all the unit laws need.
  * The "DEFERRED" note (additive inverses, a full ring) is discharged: `Zp_neg_exists`
    gives `∀ X, ∃ Y, Zeq (Zadd X Y) (Zzero p)` for `p ≠ 0`, from the transported `CommRing`.
  * Rocq: "Closed under the global context". The transcribed laws here use no `Classical`
    reasoning beyond what `simp`/`omega` bring in; the ring structure is tier L1.
-/
import TDLean.Spectral.PadicIntegers

namespace TDLean.Spectral.PadicRing

open TDLean.Spectral.PadicIntegers

variable {p : ℕ}

/-- ORACLE: spectral-theory/PadicRing.v : Zeq. -/
def Zeq (X Y : Zp p) : Prop := ∀ n, digits X n = digits Y n

/-- Pointwise digit equality is equality in `Zp p`. -/
theorem Zeq_iff_eq {X Y : Zp p} : Zeq X Y ↔ X = Y :=
  ⟨fun h => Subtype.ext (funext h), fun h _ => h ▸ rfl⟩

/-- ORACLE: spectral-theory/PadicRing.v : Zeq_refl. -/
theorem Zeq_refl (X : Zp p) : Zeq X X := fun _ => rfl

/-- ORACLE: spectral-theory/PadicRing.v : Zeq_sym. -/
theorem Zeq_sym {X Y : Zp p} (h : Zeq X Y) : Zeq Y X := fun n => (h n).symm

/-- ORACLE: spectral-theory/PadicRing.v : Zeq_trans. -/
theorem Zeq_trans {X Y Z : Zp p} (h1 : Zeq X Y) (h2 : Zeq Y Z) : Zeq X Z :=
  fun n => (h1 n).trans (h2 n)

/-- ORACLE: spectral-theory/PadicRing.v : redcoh_lt. -/
theorem redcoh_lt (Hp : 2 ≤ p) {a : ℕ → ℕ} (ha : redcoh p a) (n : ℕ) : a n < p ^ n := by
  haveI : NeZero p := ⟨by omega⟩
  exact PadicIntegers.redcoh_lt p ha n

/-- What the unit laws actually use, for every `p`: a coherent digit is its own residue. -/
theorem redcoh_mod_self {a : ℕ → ℕ} (ha : redcoh p a) (n : ℕ) : a n % p ^ n = a n := by
  rw [ha n, Nat.mod_mod]

/-- ORACLE: spectral-theory/PadicRing.v : digits_zero. -/
theorem digits_zero (n : ℕ) : digits (Zzero p) n = 0 := rfl

/-- ORACLE: spectral-theory/PadicRing.v : digits_one. -/
theorem digits_one (n : ℕ) : digits (Zone p) n = 1 % p ^ n := rfl

/-- ORACLE: spectral-theory/PadicRing.v : digits_add. -/
theorem digits_add (X Y : Zp p) (n : ℕ) :
    digits (Zadd X Y) n = (digits X n + digits Y n) % p ^ n := rfl

/-- ORACLE: spectral-theory/PadicRing.v : digits_mul. -/
theorem digits_mul (X Y : Zp p) (n : ℕ) :
    digits (Zmul X Y) n = (digits X n * digits Y n) % p ^ n := rfl

/-- ORACLE: spectral-theory/PadicRing.v : Zadd_comm. (Every `p`.) -/
theorem Zadd_comm (X Y : Zp p) : Zeq (Zadd X Y) (Zadd Y X) := fun n => by
  rw [digits_add, digits_add, Nat.add_comm]

/-- ORACLE: spectral-theory/PadicRing.v : Zmul_comm. (Every `p`.) -/
theorem Zmul_comm (X Y : Zp p) : Zeq (Zmul X Y) (Zmul Y X) := fun n => by
  rw [digits_mul, digits_mul, Nat.mul_comm]

/-- ORACLE: spectral-theory/PadicRing.v : Zadd_assoc. (Every `p`.) -/
theorem Zadd_assoc (X Y Z : Zp p) : Zeq (Zadd (Zadd X Y) Z) (Zadd X (Zadd Y Z)) := fun n => by
  simp only [digits_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- ORACLE: spectral-theory/PadicRing.v : Zmul_assoc. (Every `p`.) -/
theorem Zmul_assoc (X Y Z : Zp p) : Zeq (Zmul (Zmul X Y) Z) (Zmul X (Zmul Y Z)) := fun n => by
  simp only [digits_mul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

/-- ORACLE: spectral-theory/PadicRing.v : Zadd_0_l. (Every `p`.) -/
theorem Zadd_0_l (X : Zp p) : Zeq (Zadd (Zzero p) X) X := fun n => by
  rw [digits_add, digits_zero, Nat.zero_add]; exact redcoh_mod_self X.2 n

/-- ORACLE: spectral-theory/PadicRing.v : Zmul_1_l. (Every `p`.) -/
theorem Zmul_1_l (X : Zp p) : Zeq (Zmul (Zone p) X) X := fun n => by
  rw [digits_mul, digits_one, Nat.mod_mul_mod, Nat.one_mul]; exact redcoh_mod_self X.2 n

/-- ORACLE: spectral-theory/PadicRing.v : Zmul_0_l. (Every `p`.) -/
theorem Zmul_0_l (X : Zp p) : Zeq (Zmul (Zzero p) X) (Zzero p) := fun n => by
  rw [digits_mul, digits_zero, Nat.zero_mul, Nat.zero_mod]

/-- ORACLE: spectral-theory/PadicRing.v : Zdistrib_l. (Every `p`.) -/
theorem Zdistrib_l (X Y Z : Zp p) :
    Zeq (Zmul X (Zadd Y Z)) (Zadd (Zmul X Y) (Zmul X Z)) := fun n => by
  simp only [digits_add, digits_mul, Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod_mod,
    Nat.mod_add_mod]

/-- ORACLE: spectral-theory/PadicRing.v : Zp_comm_semiring. Proved for every `p`
(the Rocq hypothesis `2 ≤ p` is not needed). -/
theorem Zp_comm_semiring :
    (∀ X : Zp p, Zeq X X)
    ∧ (∀ X Y : Zp p, Zeq X Y → Zeq Y X)
    ∧ (∀ X Y Z : Zp p, Zeq X Y → Zeq Y Z → Zeq X Z)
    ∧ (∀ X Y : Zp p, Zeq (Zadd X Y) (Zadd Y X))
    ∧ (∀ X Y Z : Zp p, Zeq (Zadd (Zadd X Y) Z) (Zadd X (Zadd Y Z)))
    ∧ (∀ X : Zp p, Zeq (Zadd (Zzero p) X) X)
    ∧ (∀ X Y : Zp p, Zeq (Zmul X Y) (Zmul Y X))
    ∧ (∀ X Y Z : Zp p, Zeq (Zmul (Zmul X Y) Z) (Zmul X (Zmul Y Z)))
    ∧ (∀ X : Zp p, Zeq (Zmul (Zone p) X) X)
    ∧ (∀ X : Zp p, Zeq (Zmul (Zzero p) X) (Zzero p))
    ∧ (∀ X Y Z : Zp p, Zeq (Zmul X (Zadd Y Z)) (Zadd (Zmul X Y) (Zmul X Z))) :=
  ⟨Zeq_refl, fun _ _ => Zeq_sym, fun _ _ _ => Zeq_trans, Zadd_comm, Zadd_assoc, Zadd_0_l,
    Zmul_comm, Zmul_assoc, Zmul_1_l, Zmul_0_l, Zdistrib_l⟩

/-! ## The same laws from mathlib's `CommRing` on `Zp p` -/

section Ring

variable [NeZero p]

/-- The semiring laws as instances of the `CommRing` transported in `PadicIntegers`. -/
theorem Zp_comm_semiring_of_commRing (X Y Z : Zp p) :
    Zadd X Y = Zadd Y X ∧ Zadd (Zadd X Y) Z = Zadd X (Zadd Y Z) ∧ Zadd (Zzero p) X = X
    ∧ Zmul X Y = Zmul Y X ∧ Zmul (Zmul X Y) Z = Zmul X (Zmul Y Z) ∧ Zmul (Zone p) X = X
    ∧ Zmul (Zzero p) X = Zzero p ∧ Zmul X (Zadd Y Z) = Zadd (Zmul X Y) (Zmul X Z) := by
  simp only [← add_eq_Zadd, ← mul_eq_Zmul, ← zero_eq_Zzero, ← one_eq_Zone]
  exact ⟨add_comm X Y, add_assoc X Y Z, zero_add X, mul_comm X Y, mul_assoc X Y Z, one_mul X,
    zero_mul X, mul_add X Y Z⟩

/-- The Rocq file's DEFERRED item: additive inverses exist (for `p ≠ 0`). -/
theorem Zp_neg_exists (X : Zp p) : ∃ Y, Zeq (Zadd X Y) (Zzero p) :=
  ⟨-X, Zeq_iff_eq.mpr (by rw [← add_eq_Zadd, ← zero_eq_Zzero, add_neg_cancel])⟩

end Ring

end TDLean.Spectral.PadicRing
