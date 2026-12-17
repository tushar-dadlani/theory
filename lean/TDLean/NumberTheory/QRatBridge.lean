import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Order.Hom.Basic
import TDLean.Core.QRat

/-!
# Bridge between `TDLean.Core.QRat` and Lean's `ℚ` (layer L4)

`QRat` (Mathlib-free, choice-free) and core `Rat` have the same four fields, so `toRat` and
`ofRat` copy them and are inverse by `rfl`. This module proves that the correspondence respects
everything: `+ − * ⁻¹ / ^`, the casts, `≤`, `<`, `abs`, `max`, `min`; it is packaged as a ring
isomorphism `ringEquiv : QRat ≃+* ℚ` and an order isomorphism `orderIso : QRat ≃o ℚ`.

The proofs use Mathlib's field and order lemmas on `ℚ`, which use `Classical.choice`; the
guards (`TDLean/Audit/CoreQRatBridge.lean`) record it. Choice-free statements about `QRat` are
proved in `TDLean.Core.QRat` and moved to `ℚ` here, as `_of_constructive` corollaries.
-/

namespace TDLean.NumberTheory.QRatBridge

open TDLean.Core

/-- The classical rational with the same fields. -/
def toRat (q : QRat) : ℚ := ⟨q.num, q.den, q.den_nz, q.reduced⟩

/-- The constructive rational with the same fields. -/
def ofRat (r : ℚ) : QRat := ⟨r.num, r.den, r.den_nz, r.reduced⟩

@[simp] theorem toRat_ofRat (r : ℚ) : toRat (ofRat r) = r := rfl
@[simp] theorem ofRat_toRat (q : QRat) : ofRat (toRat q) = q := rfl
@[simp] theorem toRat_num (q : QRat) : (toRat q).num = q.num := rfl
@[simp] theorem toRat_den (q : QRat) : (toRat q).den = q.den := rfl

theorem toRat_injective : Function.Injective toRat := fun a b h => by
  rw [← ofRat_toRat a, h, ofRat_toRat]

theorem toRat_inj {a b : QRat} : toRat a = toRat b ↔ a = b := toRat_injective.eq_iff

theorem ofRat_injective : Function.Injective ofRat := fun a b h => by
  rw [← toRat_ofRat a, h, toRat_ofRat]

/-- `QRat` and `ℚ` as types. -/
def equiv : QRat ≃ ℚ := ⟨toRat, ofRat, ofRat_toRat, toRat_ofRat⟩

theorem toRat_eq_div (q : QRat) : toRat q = (q.num : ℚ) / q.den := (Rat.num_div_den (toRat q)).symm

theorem den_ne_zero_rat (q : QRat) : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz

theorem den_pos_rat (q : QRat) : (0 : ℚ) < q.den := Nat.cast_pos.2 q.den_pos

theorem toRat_normalize (n : ℤ) (d : ℕ) (hd : d ≠ 0) :
    toRat (QRat.normalize n d hd) = (n : ℚ) / d := by
  rw [toRat_eq_div, div_eq_div_iff (den_ne_zero_rat _) (Nat.cast_ne_zero.2 hd)]
  exact_mod_cast QRat.normalize_cross n d hd

theorem toRat_norm (x : QRat.Frac) : toRat x.norm = (x.n : ℚ) / x.d :=
  toRat_normalize x.n x.d x.d_nz

/-! ## Operations -/

@[simp] theorem toRat_zero : toRat 0 = 0 := rfl
@[simp] theorem toRat_one : toRat 1 = 1 := rfl

@[simp] theorem toRat_ofInt (n : ℤ) : toRat (QRat.ofInt n) = n := by
  rw [toRat_eq_div]; simp

@[simp] theorem toRat_intCast (n : ℤ) : toRat (n : QRat) = n := toRat_ofInt n

@[simp] theorem toRat_natCast (n : ℕ) : toRat (n : QRat) = n := by
  rw [QRat.natCast_def, toRat_ofInt]; simp

@[simp] theorem toRat_ofNat (n : ℕ) [n.AtLeastTwo] :
    toRat (no_index (OfNat.ofNat n : QRat)) = (OfNat.ofNat n : ℚ) := by
  rw [QRat.ofNat_eq_natCast, toRat_natCast]; rfl

@[simp] theorem toRat_add (a b : QRat) : toRat (a + b) = toRat a + toRat b := by
  rw [QRat.add_def, toRat_norm, toRat_eq_div a, toRat_eq_div b]
  simp only [QRat.Frac.add, QRat.toFrac]
  have := den_ne_zero_rat a; have := den_ne_zero_rat b
  push_cast; field_simp

@[simp] theorem toRat_mul (a b : QRat) : toRat (a * b) = toRat a * toRat b := by
  rw [QRat.mul_def, toRat_norm, toRat_eq_div a, toRat_eq_div b]
  simp only [QRat.Frac.mul, QRat.toFrac]
  have := den_ne_zero_rat a; have := den_ne_zero_rat b
  push_cast; field_simp

@[simp] theorem toRat_neg (a : QRat) : toRat (-a) = -toRat a := by
  rw [toRat_eq_div, toRat_eq_div a, QRat.neg_num, QRat.neg_den]; push_cast; ring

@[simp] theorem toRat_sub (a b : QRat) : toRat (a - b) = toRat a - toRat b := by
  rw [QRat.sub_def, toRat_add, toRat_neg, sub_eq_add_neg]

@[simp] theorem toRat_inv (a : QRat) : toRat a⁻¹ = (toRat a)⁻¹ := by
  by_cases h : a = 0
  · subst h; rw [QRat.inv_zero, toRat_zero, inv_zero]
  · have e := toRat_mul a a⁻¹
    rw [QRat.mul_inv_cancel h, toRat_one] at e
    exact eq_inv_of_mul_eq_one_right e.symm

@[simp] theorem toRat_div (a b : QRat) : toRat (a / b) = toRat a / toRat b := by
  rw [QRat.div_def, toRat_mul, toRat_inv, div_eq_mul_inv]

@[simp] theorem toRat_pow (a : QRat) (n : ℕ) : toRat (a ^ n) = toRat a ^ n := by
  induction n with
  | zero => rw [QRat.pow_zero, pow_zero, toRat_one]
  | succ n ih => rw [QRat.pow_succ, toRat_mul, ih, pow_succ]

/-! ## Order -/

@[simp] theorem toRat_le {a b : QRat} : toRat a ≤ toRat b ↔ a ≤ b := by
  rw [toRat_eq_div a, toRat_eq_div b, div_le_div_iff₀ (den_pos_rat a) (den_pos_rat b),
    QRat.le_def]
  exact_mod_cast Iff.rfl

@[simp] theorem toRat_lt {a b : QRat} : toRat a < toRat b ↔ a < b := by
  rw [toRat_eq_div a, toRat_eq_div b, div_lt_div_iff₀ (den_pos_rat a) (den_pos_rat b),
    QRat.lt_def]
  exact_mod_cast Iff.rfl

@[simp] theorem toRat_abs (a : QRat) : toRat (QRat.abs a) = |toRat a| := by
  rcases QRat.le_total 0 a with h | h
  · rw [QRat.abs_of_nonneg h, abs_of_nonneg (by rw [← toRat_zero]; exact toRat_le.2 h)]
  · rw [QRat.abs_of_nonpos h, toRat_neg, abs_of_nonpos (by rw [← toRat_zero]; exact toRat_le.2 h)]

@[simp] theorem toRat_max (a b : QRat) : toRat (max a b) = max (toRat a) (toRat b) := by
  rw [QRat.max_def]
  by_cases h : a ≤ b
  · rw [if_pos h, max_eq_right (toRat_le.2 h)]
  · rw [if_neg h, max_eq_left (le_of_lt (toRat_lt.2 (QRat.not_le.1 h)))]

@[simp] theorem toRat_min (a b : QRat) : toRat (min a b) = min (toRat a) (toRat b) := by
  rw [QRat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos h, min_eq_left (toRat_le.2 h)]
  · rw [if_neg h, min_eq_right (le_of_lt (toRat_lt.2 (QRat.not_le.1 h)))]

theorem toRat_floor (a : QRat) : Int.floor (toRat a) = a.floor := by
  rw [Rat.floor_def', toRat_num, toRat_den]; rfl

/-! ## The inverse map -/

@[simp] theorem ofRat_add (r s : ℚ) : ofRat (r + s) = ofRat r + ofRat s :=
  toRat_injective (by simp)
@[simp] theorem ofRat_mul (r s : ℚ) : ofRat (r * s) = ofRat r * ofRat s :=
  toRat_injective (by simp)
@[simp] theorem ofRat_neg (r : ℚ) : ofRat (-r) = -ofRat r := toRat_injective (by simp)
@[simp] theorem ofRat_sub (r s : ℚ) : ofRat (r - s) = ofRat r - ofRat s :=
  toRat_injective (by simp)
@[simp] theorem ofRat_inv (r : ℚ) : ofRat r⁻¹ = (ofRat r)⁻¹ := toRat_injective (by simp)
@[simp] theorem ofRat_div (r s : ℚ) : ofRat (r / s) = ofRat r / ofRat s :=
  toRat_injective (by simp)
@[simp] theorem ofRat_pow (r : ℚ) (n : ℕ) : ofRat (r ^ n) = ofRat r ^ n :=
  toRat_injective (by simp)
@[simp] theorem ofRat_zero : ofRat 0 = 0 := rfl
@[simp] theorem ofRat_one : ofRat 1 = 1 := rfl
@[simp] theorem ofRat_natCast (n : ℕ) : ofRat n = n := toRat_injective (by simp)
@[simp] theorem ofRat_intCast (n : ℤ) : ofRat n = n := toRat_injective (by simp)
@[simp] theorem ofRat_ofNat (n : ℕ) [n.AtLeastTwo] :
    ofRat (no_index (OfNat.ofNat n : ℚ)) = (OfNat.ofNat n : QRat) :=
  toRat_injective (by rw [toRat_ofRat, toRat_ofNat])
@[simp] theorem ofRat_le {r s : ℚ} : ofRat r ≤ ofRat s ↔ r ≤ s := by
  rw [← toRat_le, toRat_ofRat, toRat_ofRat]
@[simp] theorem ofRat_lt {r s : ℚ} : ofRat r < ofRat s ↔ r < s := by
  rw [← toRat_lt, toRat_ofRat, toRat_ofRat]

/-- `QRat ≃+* ℚ`. -/
def ringEquiv : QRat ≃+* ℚ :=
  { equiv with map_mul' := toRat_mul, map_add' := toRat_add }

/-- `QRat ≃o ℚ`. -/
def orderIso : QRat ≃o ℚ := ⟨equiv, toRat_le⟩

/-- Moves a hypothesis about `QRat` (equalities and comparisons of expressions in `+ − * / ⁻¹ ^`,
  literals and casts) to the same statement about `ℚ`, then closes the goal with it. -/
macro "qrat_transfer " h:ident : tactic =>
  `(tactic| (simp only [← toRat_le, ← toRat_lt, ← toRat_inj, toRat_add, toRat_sub, toRat_mul,
    toRat_div, toRat_neg, toRat_inv, toRat_pow, toRat_zero, toRat_one, toRat_ofNat, toRat_natCast,
    toRat_intCast] at $h:ident; exact $h:ident))

end TDLean.NumberTheory.QRatBridge
