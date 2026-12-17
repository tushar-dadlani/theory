import TDLean.Core.Ring

/-!
# `QRat`: normalised rationals without `Classical.choice`

Lean core's `Rat` cannot be used in a choice-free development: its arithmetic (`Rat.normalize`,
hence `Rat.add`, `Rat.mul`, `Rat.sub`, `Rat.div`, `OfScientific`) depends on
`Classical.choice`, and so does every statement that uses it. `QRat` is the same type rebuilt:
the same four fields (`num`, `den`, `den_nz`, `reduced`, with `reduced` the same
`num.natAbs.Coprime den`), so equality is `Eq`, exactly as for `Rat`, and the classical bridge
(`TDLean.NumberTheory.QRatBridge`) is the identity on fields.

* **Normalisation.** `normalize n d` divides by `Nat.gcd n.natAbs d` (core's `Nat.gcd` lemmas are
  within `[propext, Quot.sound]`). Two reduced fractions with equal cross products are equal
  (`eq_of_cross`), by coprimality.
* **Operations** go through `Frac` (a fraction with nonzero denominator, not reduced) and its
  cross-multiplication relation `Frac.R`: `a + b = (Frac.add a.toFrac b.toFrac).norm`, and so on.
  `norm` respects `R` (`norm_congr`), `R` is a congruence for `add`, `mul`, `neg`, `abs`, so every
  law reduces to an identity on `Int`, closed by `iring` (`TDLean.Core.Ring`). Negation,
  inverse and absolute value are defined directly on the reduced form.
* **Order.** `a ≤ b` is `a.num * b.den ≤ b.num * a.den`, decidable; equality is decidable
  (`deriving DecidableEq`), so closed facts about literals are proved by `decide`.
* **What is proved.** Commutative-ring laws; field laws for nonzero elements (`mul_inv_cancel`);
  a linear order compatible with `+` and with multiplication by nonnegatives; `abs` with the
  triangle inequality; the casts `Nat → QRat`, `Int → QRat` as ring and order embeddings;
  powers; `max`/`min`; floor and ceiling; the Archimedean property.

Imports only `TDLean.Core.Ring` (no Mathlib). Every result is within `[propext, Quot.sound]`;
guards in `TDLean/Audit/CoreQRat.lean`.
-/

namespace TDLean.Core

/-- A rational number in lowest terms: `num / den` with `den ≠ 0` and `num`, `den` coprime.
  The fields are those of core's `Rat`. -/
structure QRat where
  /-- Constructor from the reduced fields. -/
  mk' ::
  /-- The numerator. -/
  num : Int
  /-- The denominator, nonzero. -/
  den : Nat := 1
  den_nz : den ≠ 0 := by decide
  reduced : num.natAbs.Coprime den := by decide
  deriving DecidableEq

namespace QRat

theorem den_pos (a : QRat) : 0 < a.den := Nat.pos_of_ne_zero a.den_nz

theorem den_pos_int (a : QRat) : (0 : Int) < a.den := Int.ofNat_lt.2 a.den_pos

theorem den_ne_zero_int (a : QRat) : (a.den : Int) ≠ 0 := Int.ne_of_gt a.den_pos_int

theorem ext {a b : QRat} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a; cases b; cases hn; cases hd; rfl

/-! ## Uniqueness of the reduced form -/

theorem den_dvd_of_cross {a b : QRat} (h : a.num * b.den = b.num * a.den) : a.den ∣ b.den := by
  have h' : a.num.natAbs * b.den = b.num.natAbs * a.den := by
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  have hd : a.den ∣ a.num.natAbs * b.den := ⟨b.num.natAbs, by rw [h', Nat.mul_comm]⟩
  exact Nat.Coprime.dvd_of_dvd_mul_left a.reduced.symm hd

/-- Two reduced fractions with equal cross products are equal. -/
theorem eq_of_cross {a b : QRat} (h : a.num * b.den = b.num * a.den) : a = b := by
  have hd : a.den = b.den := Nat.dvd_antisymm (den_dvd_of_cross h) (den_dvd_of_cross h.symm)
  have hn : a.num = b.num := by
    rw [hd] at h
    exact Int.eq_of_mul_eq_mul_right b.den_ne_zero_int h
  exact ext hn hd

theorem eq_iff_cross {a b : QRat} : a = b ↔ a.num * b.den = b.num * a.den :=
  ⟨fun h => h ▸ rfl, eq_of_cross⟩

/-! ## Normalisation -/

theorem natAbs_ediv_of_dvd {n : Int} {g : Nat} (hg : 0 < g) (h : g ∣ n.natAbs) :
    (n / (g : Int)).natAbs = n.natAbs / g := by
  have hdvd : (g : Int) ∣ n := Int.ofNat_dvd_left.2 h
  have e : n / (g : Int) * g = n := Int.ediv_mul_cancel hdvd
  have : n.natAbs = (n / (g : Int)).natAbs * g := by
    have := congrArg Int.natAbs e
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this.symm
  rw [this, Nat.mul_div_cancel _ hg]

theorem gcd_pos (n : Int) {d : Nat} (hd : d ≠ 0) : 0 < Nat.gcd n.natAbs d :=
  Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)

theorem div_gcd_ne_zero (n : Int) {d : Nat} (hd : d ≠ 0) : d / Nat.gcd n.natAbs d ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
    (Nat.gcd_dvd_right _ _)) (gcd_pos n hd))

/-- `n / d` in lowest terms. -/
def normalize (n : Int) (d : Nat := 1) (hd : d ≠ 0 := by decide) : QRat where
  num := n / (Nat.gcd n.natAbs d : Int)
  den := d / Nat.gcd n.natAbs d
  den_nz := div_gcd_ne_zero n hd
  reduced := by
    show Nat.Coprime (n / (Nat.gcd n.natAbs d : Int)).natAbs (d / Nat.gcd n.natAbs d)
    rw [natAbs_ediv_of_dvd (gcd_pos n hd) (Nat.gcd_dvd_left _ _)]
    exact Nat.coprime_div_gcd_div_gcd (gcd_pos n hd)

/-- `normalize n d` is `n / d`: cross products agree. -/
theorem normalize_cross (n : Int) (d : Nat) (hd : d ≠ 0) :
    (normalize n d hd).num * d = n * (normalize n d hd).den := by
  show n / (Nat.gcd n.natAbs d : Int) * (d : Int) = n * ((d / Nat.gcd n.natAbs d : Nat) : Int)
  have hdvd : ((Nat.gcd n.natAbs d : Nat) : Int) ∣ n := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
  have hn := Int.ediv_mul_cancel hdvd
  have hd' : (d : Int) = ((d / Nat.gcd n.natAbs d : Nat) : Int) * (Nat.gcd n.natAbs d : Int) := by
    rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  generalize n / (Nat.gcd n.natAbs d : Int) = q at hn ⊢
  generalize ((d / Nat.gcd n.natAbs d : Nat) : Int) = D at hd' ⊢
  generalize ((Nat.gcd n.natAbs d : Nat) : Int) = G at hn hd' ⊢
  rw [hd', ← hn]; iring

/-! ## Fractions -/

/-- A fraction `n / d` with `d ≠ 0`, not necessarily reduced: the working form of the
  operations. -/
structure Frac where
  n : Int
  d : Nat
  d_nz : d ≠ 0

namespace Frac

theorem d_pos_int (x : Frac) : (0 : Int) < x.d := Int.ofNat_lt.2 (Nat.pos_of_ne_zero x.d_nz)

theorem d_ne_zero_int (x : Frac) : (x.d : Int) ≠ 0 := Int.ne_of_gt x.d_pos_int

/-- Equality of fractions: equal cross products. -/
def R (x y : Frac) : Prop := x.n * y.d = y.n * x.d

/-- `x ≤ y`. -/
def Le (x y : Frac) : Prop := x.n * y.d ≤ y.n * x.d

/-- `x < y`. -/
def Lt (x y : Frac) : Prop := x.n * y.d < y.n * x.d

theorem R.refl (x : Frac) : R x x := rfl

theorem R.symm {x y : Frac} (h : R x y) : R y x := Eq.symm h

theorem R.trans {x y z : Frac} (h₁ : R x y) (h₂ : R y z) : R x z := by
  unfold R at *
  apply Int.eq_of_mul_eq_mul_right y.d_ne_zero_int
  calc x.n * z.d * y.d = (x.n * y.d) * z.d := by iring
    _ = (y.n * x.d) * z.d := by rw [h₁]
    _ = (y.n * z.d) * x.d := by iring
    _ = (z.n * y.d) * x.d := by rw [h₂]
    _ = z.n * x.d * y.d := by iring

def add (x y : Frac) : Frac := ⟨x.n * y.d + y.n * x.d, x.d * y.d, Nat.mul_ne_zero x.d_nz y.d_nz⟩

def mul (x y : Frac) : Frac := ⟨x.n * y.n, x.d * y.d, Nat.mul_ne_zero x.d_nz y.d_nz⟩

def neg (x : Frac) : Frac := ⟨-x.n, x.d, x.d_nz⟩

def abs (x : Frac) : Frac := ⟨(x.n.natAbs : Int), x.d, x.d_nz⟩

theorem add_congr {x x' y y' : Frac} (hx : R x x') (hy : R y y') : R (add x y) (add x' y') := by
  unfold R add at *
  simp only [Int.natCast_mul]
  calc (x.n * y.d + y.n * x.d) * (x'.d * y'.d)
      = (x.n * x'.d) * y.d * y'.d + (y.n * y'.d) * x.d * x'.d := by iring
    _ = (x'.n * x.d) * y.d * y'.d + (y'.n * y.d) * x.d * x'.d := by rw [hx, hy]
    _ = (x'.n * y'.d + y'.n * x'.d) * (x.d * y.d) := by iring

theorem mul_congr {x x' y y' : Frac} (hx : R x x') (hy : R y y') : R (mul x y) (mul x' y') := by
  unfold R mul at *
  simp only [Int.natCast_mul]
  calc x.n * y.n * (x'.d * y'.d) = (x.n * x'.d) * (y.n * y'.d) := by iring
    _ = (x'.n * x.d) * (y'.n * y.d) := by rw [hx, hy]
    _ = x'.n * y'.n * (x.d * y.d) := by iring

theorem neg_congr {x x' : Frac} (hx : R x x') : R (neg x) (neg x') := by
  unfold R neg at *
  show -x.n * x'.d = -x'.n * x.d
  rw [Int.neg_mul, Int.neg_mul, hx]

theorem abs_congr {x x' : Frac} (hx : R x x') : R (abs x) (abs x') := by
  unfold R abs at *
  show (x.n.natAbs : Int) * x'.d = (x'.n.natAbs : Int) * x.d
  have e1 : ((x.n * x'.d).natAbs : Int) = (x.n.natAbs : Int) * x'.d := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have e2 : ((x'.n * x.d).natAbs : Int) = (x'.n.natAbs : Int) * x.d := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  rw [← e1, ← e2, hx]

theorem le_congr {x x' y y' : Frac} (hx : R x x') (hy : R y y') (h : Le x y) : Le x' y' := by
  unfold R Le at *
  have hp : (0 : Int) < x.d * y.d := Int.mul_pos x.d_pos_int y.d_pos_int
  have hq : (0 : Int) ≤ x'.d * y'.d := Int.le_of_lt (Int.mul_pos x'.d_pos_int y'.d_pos_int)
  apply Int.le_of_mul_le_mul_right _ hp
  calc x'.n * y'.d * (x.d * y.d) = (x.n * x'.d) * (y'.d * y.d) := by rw [hx]; iring
    _ = (x.n * y.d) * (x'.d * y'.d) := by iring
    _ ≤ (y.n * x.d) * (x'.d * y'.d) := Int.mul_le_mul_of_nonneg_right h hq
    _ = (y.n * y'.d) * (x.d * x'.d) := by iring
    _ = y'.n * x'.d * (x.d * y.d) := by rw [hy]; iring

theorem lt_congr {x x' y y' : Frac} (hx : R x x') (hy : R y y') (h : Lt x y) : Lt x' y' := by
  unfold R Lt at *
  have hp : (0 : Int) ≤ x.d * y.d := Int.le_of_lt (Int.mul_pos x.d_pos_int y.d_pos_int)
  have hq : (0 : Int) < x'.d * y'.d := Int.mul_pos x'.d_pos_int y'.d_pos_int
  apply Int.lt_of_mul_lt_mul_right _ hp
  calc x'.n * y'.d * (x.d * y.d) = (x.n * x'.d) * (y'.d * y.d) := by rw [hx]; iring
    _ = (x.n * y.d) * (x'.d * y'.d) := by iring
    _ < (y.n * x.d) * (x'.d * y'.d) := Int.mul_lt_mul_of_pos_right h hq
    _ = (y.n * y'.d) * (x.d * x'.d) := by iring
    _ = y'.n * x'.d * (x.d * y.d) := by rw [hy]; iring

end Frac

/-- The fraction of a rational. -/
def toFrac (a : QRat) : Frac := ⟨a.num, a.den, a.den_nz⟩

/-- The rational of a fraction. -/
def Frac.norm (x : Frac) : QRat := normalize x.n x.d x.d_nz

theorem Frac.norm_R (x : Frac) : Frac.R x.norm.toFrac x := normalize_cross x.n x.d x.d_nz

theorem Frac.norm_congr {x y : Frac} (h : Frac.R x y) : x.norm = y.norm :=
  eq_of_cross ((x.norm_R.trans h).trans y.norm_R.symm)

@[simp] theorem norm_toFrac (a : QRat) : a.toFrac.norm = a := eq_of_cross a.toFrac.norm_R

theorem Frac.norm_eq_iff {x : Frac} {a : QRat} : x.norm = a ↔ Frac.R x a.toFrac :=
  ⟨fun h => h ▸ x.norm_R.symm, fun h => (Frac.norm_congr h).trans (norm_toFrac a)⟩

theorem eq_iff_R {a b : QRat} : a = b ↔ Frac.R a.toFrac b.toFrac := eq_iff_cross

/-! ## Constants, casts and operations -/

/-- The integer `n` as a rational. -/
def ofInt (n : Int) : QRat := ⟨n, 1, by decide, Nat.coprime_one_right _⟩

instance : IntCast QRat := ⟨ofInt⟩
instance : NatCast QRat := ⟨fun n => ofInt n⟩
instance (n : Nat) : OfNat QRat n := ⟨ofInt n⟩

instance : Inhabited QRat := ⟨0⟩

instance : Repr QRat where
  reprPrec a _ := if a.den = 1 then repr a.num else repr a.num ++ "/" ++ repr a.den

instance : ToString QRat where
  toString a := if a.den = 1 then toString a.num else toString a.num ++ "/" ++ toString a.den

@[simp] theorem ofInt_num (n : Int) : (ofInt n).num = n := rfl
@[simp] theorem ofInt_den (n : Int) : (ofInt n).den = 1 := rfl
theorem intCast_def (n : Int) : (n : QRat) = ofInt n := rfl
theorem natCast_def (n : Nat) : (n : QRat) = ofInt n := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : QRat) = ofInt n := rfl
theorem ofNat_eq_natCast (n : Nat) : (OfNat.ofNat n : QRat) = (n : QRat) := rfl
@[simp] theorem zero_num : (0 : QRat).num = 0 := rfl
@[simp] theorem zero_den : (0 : QRat).den = 1 := rfl
@[simp] theorem one_num : (1 : QRat).num = 1 := rfl
@[simp] theorem one_den : (1 : QRat).den = 1 := rfl

/-- Addition. -/
protected def add (a b : QRat) : QRat := (Frac.add a.toFrac b.toFrac).norm

/-- Multiplication. -/
protected def mul (a b : QRat) : QRat := (Frac.mul a.toFrac b.toFrac).norm

/-- Negation (already reduced). -/
protected def neg (a : QRat) : QRat :=
  ⟨-a.num, a.den, a.den_nz, by rw [Int.natAbs_neg]; exact a.reduced⟩

/-- Inverse, with `0⁻¹ = 0` (already reduced). -/
protected def inv (a : QRat) : QRat :=
  if h : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, fun h0 => Int.lt_irrefl 0 (by
        have := Int.natAbs_eq_zero.1 h0; rw [this] at h; exact h),
      by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact a.reduced.symm⟩
  else if h' : 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, fun h0 => Int.lt_irrefl 0 (by
        have := Int.natAbs_eq_zero.1 h0; rw [this] at h'; exact h'),
      by rw [Int.natAbs_natCast]; exact a.reduced.symm⟩
  else a

instance : Add QRat := ⟨QRat.add⟩
instance : Mul QRat := ⟨QRat.mul⟩
instance : Neg QRat := ⟨QRat.neg⟩
instance : Sub QRat := ⟨fun a b => a + -b⟩
instance : Inv QRat := ⟨QRat.inv⟩
instance : Div QRat := ⟨fun a b => a * b⁻¹⟩

/-- Natural powers. -/
protected def pow (a : QRat) : Nat → QRat
  | 0 => 1
  | n + 1 => QRat.pow a n * a

instance : Pow QRat Nat := ⟨QRat.pow⟩

/-- Absolute value (already reduced). -/
def abs (a : QRat) : QRat :=
  ⟨(a.num.natAbs : Int), a.den, a.den_nz, by rw [Int.natAbs_natCast]; exact a.reduced⟩

theorem add_def (a b : QRat) : a + b = (Frac.add a.toFrac b.toFrac).norm := rfl
theorem mul_def (a b : QRat) : a * b = (Frac.mul a.toFrac b.toFrac).norm := rfl
theorem sub_def (a b : QRat) : a - b = a + -b := rfl
theorem div_def (a b : QRat) : a / b = a * b⁻¹ := rfl
@[simp] theorem neg_num (a : QRat) : (-a).num = -a.num := rfl
@[simp] theorem neg_den (a : QRat) : (-a).den = a.den := rfl
@[simp] theorem abs_num (a : QRat) : (abs a).num = (a.num.natAbs : Int) := rfl
@[simp] theorem abs_den (a : QRat) : (abs a).den = a.den := rfl
theorem neg_toFrac (a : QRat) : (-a).toFrac = Frac.neg a.toFrac := rfl
theorem abs_toFrac (a : QRat) : (abs a).toFrac = Frac.abs a.toFrac := rfl
@[simp] theorem pow_zero (a : QRat) : a ^ 0 = 1 := rfl
theorem pow_succ (a : QRat) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

/-- Closes `Frac.R` goals between explicit fractions: unfold, push the casts, `iring`. -/
macro "frac_ring" : tactic =>
  `(tactic| (simp only [Frac.R, Frac.add, Frac.mul, Frac.neg, Frac.abs, toFrac, Int.natCast_mul,
      Int.natCast_one, zero_num, zero_den, one_num, one_den, neg_num, neg_den, ofInt_num,
      ofInt_den]; iring))

theorem norm_add_left (x y : Frac) : (Frac.add x.norm.toFrac y).norm = (Frac.add x y).norm :=
  Frac.norm_congr (Frac.add_congr x.norm_R (Frac.R.refl y))

theorem norm_add_right (x y : Frac) : (Frac.add x y.norm.toFrac).norm = (Frac.add x y).norm :=
  Frac.norm_congr (Frac.add_congr (Frac.R.refl x) y.norm_R)

theorem norm_mul_left (x y : Frac) : (Frac.mul x.norm.toFrac y).norm = (Frac.mul x y).norm :=
  Frac.norm_congr (Frac.mul_congr x.norm_R (Frac.R.refl y))

theorem norm_mul_right (x y : Frac) : (Frac.mul x y.norm.toFrac).norm = (Frac.mul x y).norm :=
  Frac.norm_congr (Frac.mul_congr (Frac.R.refl x) y.norm_R)

theorem neg_norm (x : Frac) : -x.norm = (Frac.neg x).norm := by
  symm; rw [Frac.norm_eq_iff, neg_toFrac]; exact Frac.neg_congr x.norm_R.symm

theorem abs_norm (x : Frac) : abs x.norm = (Frac.abs x).norm := by
  symm; rw [Frac.norm_eq_iff, abs_toFrac]; exact Frac.abs_congr x.norm_R.symm

/-! ## Commutative ring laws -/

theorem add_comm (a b : QRat) : a + b = b + a := by
  rw [add_def, add_def]; exact Frac.norm_congr (by frac_ring)

theorem add_assoc (a b c : QRat) : a + b + c = a + (b + c) := by
  simp only [add_def, norm_add_left, norm_add_right]; exact Frac.norm_congr (by frac_ring)

@[simp] theorem zero_add (a : QRat) : 0 + a = a := by
  rw [add_def, Frac.norm_eq_iff]; frac_ring

@[simp] theorem add_zero (a : QRat) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : QRat) : a + -a = 0 := by
  rw [add_def, Frac.norm_eq_iff]; frac_ring

theorem neg_add_cancel (a : QRat) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem sub_self (a : QRat) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : QRat) : a * b = b * a := by
  rw [mul_def, mul_def]; exact Frac.norm_congr (by frac_ring)

theorem mul_assoc (a b c : QRat) : a * b * c = a * (b * c) := by
  simp only [mul_def, norm_mul_left, norm_mul_right]; exact Frac.norm_congr (by frac_ring)

@[simp] theorem one_mul (a : QRat) : 1 * a = a := by
  rw [mul_def, Frac.norm_eq_iff]; frac_ring

@[simp] theorem mul_one (a : QRat) : a * 1 = a := by rw [mul_comm, one_mul]

@[simp] theorem zero_mul (a : QRat) : 0 * a = 0 := by
  rw [mul_def, Frac.norm_eq_iff]; frac_ring

@[simp] theorem mul_zero (a : QRat) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : QRat) : a * (b + c) = a * b + a * c := by
  simp only [add_def, mul_def, norm_add_left, norm_add_right, norm_mul_right]
  exact Frac.norm_congr (by frac_ring)

theorem add_mul (a b c : QRat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

@[simp] theorem neg_neg (a : QRat) : -(-a) = a := ext (Int.neg_neg a.num) rfl

@[simp] theorem neg_zero : -(0 : QRat) = 0 := rfl

theorem neg_add (a b : QRat) : -(a + b) = -a + -b := by
  rw [add_def, neg_norm, add_def]; exact Frac.norm_congr (by frac_ring)

theorem neg_mul (a b : QRat) : -a * b = -(a * b) := by
  rw [mul_def, mul_def, neg_norm]; exact Frac.norm_congr (by frac_ring)

theorem mul_neg (a b : QRat) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_one_mul (a : QRat) : -1 * a = -a := by rw [neg_mul, one_mul]

theorem add_left_comm (a b c : QRat) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm (a b c : QRat) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem mul_left_comm (a b c : QRat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem sub_add_cancel (a b : QRat) : a - b + b = a := by
  rw [sub_def, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : QRat) : a + b - b = a := by
  rw [sub_def, add_assoc, add_neg_cancel, add_zero]

theorem sub_zero (a : QRat) : a - 0 = a := by rw [sub_def, neg_zero, add_zero]

theorem zero_sub (a : QRat) : 0 - a = -a := by rw [sub_def, zero_add]

theorem neg_sub (a b : QRat) : -(a - b) = b - a := by
  rw [sub_def, neg_add, neg_neg, add_comm, sub_def]

theorem mul_sub (a b c : QRat) : a * (b - c) = a * b - a * c := by
  rw [sub_def, mul_add, mul_neg, sub_def]

theorem sub_mul (a b c : QRat) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : QRat} (h : a + b = a + c) : b = c := by
  have := congrArg (fun x => -a + x) h
  simp only [← add_assoc, neg_add_cancel, zero_add] at this
  exact this

theorem add_right_cancel {a b c : QRat} (h : a + c = b + c) : a = b := by
  rw [add_comm a, add_comm b] at h; exact add_left_cancel h

theorem eq_of_sub_eq_zero {a b : QRat} (h : a - b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [sub_add_cancel, zero_add] at this
  exact this

theorem sub_eq_zero_of_eq {a b : QRat} (h : a = b) : a - b = 0 := h ▸ sub_self a

theorem sub_eq_iff_eq_add {a b c : QRat} : a - b = c ↔ a = c + b :=
  ⟨fun h => by rw [← h, sub_add_cancel], fun h => by rw [h, add_sub_cancel]⟩

theorem two_mul (a : QRat) : 2 * a = a + a := by
  rw [show (2 : QRat) = 1 + 1 by decide, add_mul, one_mul]

/-! ## Field laws -/

theorem eq_zero_iff_num {a : QRat} : a = 0 ↔ a.num = 0 := by
  rw [eq_iff_cross, zero_num, zero_den, Int.zero_mul]
  exact ⟨fun h => by rw [Int.natCast_one, Int.mul_one] at h; exact h,
    fun h => by rw [h, Int.zero_mul]⟩

theorem inv_of_neg {a : QRat} (h : a.num < 0) :
    a⁻¹.num = -(a.den : Int) ∧ a⁻¹.den = a.num.natAbs := by
  show (QRat.inv a).num = _ ∧ (QRat.inv a).den = _
  unfold QRat.inv; rw [dif_pos h]; exact ⟨rfl, rfl⟩

theorem inv_of_pos {a : QRat} (h : 0 < a.num) :
    a⁻¹.num = (a.den : Int) ∧ a⁻¹.den = a.num.natAbs := by
  show (QRat.inv a).num = _ ∧ (QRat.inv a).den = _
  unfold QRat.inv; rw [dif_neg (Int.not_lt.2 (Int.le_of_lt h)), dif_pos h]; exact ⟨rfl, rfl⟩

@[simp] theorem inv_zero : (0 : QRat)⁻¹ = 0 := rfl

theorem mul_inv_cancel {a : QRat} (h : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [mul_def, Frac.norm_eq_iff]
  have hn : a.num ≠ 0 := fun h0 => h (eq_zero_iff_num.2 h0)
  rcases Int.lt_or_gt_of_ne hn with hlt | hgt
  · obtain ⟨h1, h2⟩ := inv_of_neg hlt
    simp only [Frac.R, Frac.mul, toFrac, h1, h2, Int.natCast_mul, one_num, one_den,
      Int.natCast_one]
    rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt)]; iring
  · obtain ⟨h1, h2⟩ := inv_of_pos hgt
    simp only [Frac.R, Frac.mul, toFrac, h1, h2, Int.natCast_mul, one_num, one_den,
      Int.natCast_one]
    rw [Int.natAbs_of_nonneg (Int.le_of_lt hgt)]; iring

theorem inv_mul_cancel {a : QRat} (h : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel h]

theorem div_self {a : QRat} (h : a ≠ 0) : a / a = 1 := mul_inv_cancel h

theorem div_mul_cancel (a : QRat) {b : QRat} (h : b ≠ 0) : a / b * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel h, mul_one]

theorem mul_div_cancel (a : QRat) {b : QRat} (h : b ≠ 0) : a * b / b = a := by
  rw [div_def, mul_assoc, mul_inv_cancel h, mul_one]

theorem eq_div_iff {a b c : QRat} (hc : c ≠ 0) : a = b / c ↔ a * c = b :=
  ⟨fun h => by rw [h, div_mul_cancel _ hc], fun h => by rw [← h, mul_div_cancel _ hc]⟩

theorem div_eq_iff {a b c : QRat} (hb : b ≠ 0) : a / b = c ↔ a = c * b :=
  ⟨fun h => by rw [← h, div_mul_cancel _ hb], fun h => by rw [h, mul_div_cancel _ hb]⟩

theorem mul_eq_zero {a b : QRat} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rw [mul_def, Frac.norm_eq_iff] at h
    simp only [Frac.R, Frac.mul, toFrac, zero_num, zero_den, Int.natCast_one, Int.mul_one,
      Int.zero_mul] at h
    rcases Int.mul_eq_zero.1 h with h | h
    · exact Or.inl (eq_zero_iff_num.2 h)
    · exact Or.inr (eq_zero_iff_num.2 h)
  · rintro (h | h) <;> rw [h]
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : QRat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h =>
  (mul_eq_zero.1 h).elim ha hb

theorem inv_ne_zero {a : QRat} (h : a ≠ 0) : a⁻¹ ≠ 0 := fun h0 => by
  have := mul_inv_cancel h; rw [h0, mul_zero] at this; exact absurd this (by decide)

theorem mul_inv (a b : QRat) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, inv_zero, zero_mul]
  by_cases hb : b = 0
  · rw [hb, mul_zero, inv_zero, mul_zero]
  have hab := mul_ne_zero ha hb
  have e : a * b * (a⁻¹ * b⁻¹) = 1 := by
    rw [mul_assoc, mul_left_comm b, mul_inv_cancel hb, mul_one, mul_inv_cancel ha]
  calc (a * b)⁻¹ = (a * b)⁻¹ * (a * b * (a⁻¹ * b⁻¹)) := by rw [e, mul_one]
    _ = a⁻¹ * b⁻¹ := by rw [← mul_assoc, inv_mul_cancel hab, one_mul]

theorem div_add_div_same (a b c : QRat) : a / c + b / c = (a + b) / c := by
  rw [div_def, div_def, div_def, add_mul]

theorem mul_div_assoc (a b c : QRat) : a * b / c = a * (b / c) := by
  rw [div_def, div_def, mul_assoc]

theorem div_div (a b c : QRat) : a / b / c = a / (b * c) := by
  rw [div_def, div_def, div_def, mul_inv, mul_assoc]

/-! ## Order -/

instance : LE QRat := ⟨fun a b => a.num * b.den ≤ b.num * a.den⟩
instance : LT QRat := ⟨fun a b => a.num * b.den < b.num * a.den⟩

theorem le_def {a b : QRat} : a ≤ b ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl
theorem lt_def {a b : QRat} : a < b ↔ a.num * b.den < b.num * a.den := Iff.rfl

instance decLe (a b : QRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance decLt (a b : QRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem norm_le_norm (x y : Frac) : x.norm ≤ y.norm ↔ Frac.Le x y :=
  ⟨Frac.le_congr x.norm_R y.norm_R, Frac.le_congr x.norm_R.symm y.norm_R.symm⟩

theorem norm_lt_norm (x y : Frac) : x.norm < y.norm ↔ Frac.Lt x y :=
  ⟨Frac.lt_congr x.norm_R y.norm_R, Frac.lt_congr x.norm_R.symm y.norm_R.symm⟩

theorem le_norm_iff (a : QRat) (y : Frac) : a ≤ y.norm ↔ Frac.Le a.toFrac y :=
  ⟨fun h => Frac.le_congr (Frac.R.refl a.toFrac) y.norm_R h,
    fun h => Frac.le_congr (Frac.R.refl a.toFrac) y.norm_R.symm h⟩

theorem lt_norm_iff (a : QRat) (y : Frac) : a < y.norm ↔ Frac.Lt a.toFrac y :=
  ⟨fun h => Frac.lt_congr (Frac.R.refl a.toFrac) y.norm_R h,
    fun h => Frac.lt_congr (Frac.R.refl a.toFrac) y.norm_R.symm h⟩

theorem le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem lt_irrefl (a : QRat) : ¬ a < a := Int.lt_irrefl _

theorem le_of_lt {a b : QRat} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem le_of_eq {a b : QRat} (h : a = b) : a ≤ b := h ▸ le_refl a

theorem not_le {a b : QRat} : ¬ a ≤ b ↔ b < a := Int.not_le

theorem not_lt {a b : QRat} : ¬ a < b ↔ b ≤ a := Int.not_lt

theorem le_total (a b : QRat) : a ≤ b ∨ b ≤ a := Int.le_total _ _

theorem le_antisymm {a b : QRat} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b :=
  eq_of_cross (Int.le_antisymm h₁ h₂)

theorem le_trans {a b c : QRat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  rw [le_def] at *
  apply Int.le_of_mul_le_mul_right _ b.den_pos_int
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by iring
    _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt c.den_pos_int)
    _ = (b.num * c.den) * a.den := by iring
    _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt a.den_pos_int)
    _ = c.num * a.den * b.den := by iring

theorem lt_of_lt_of_le {a b c : QRat} (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  rw [lt_def, le_def] at *
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt b.den_pos_int)
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by iring
    _ < (b.num * a.den) * c.den := Int.mul_lt_mul_of_pos_right h₁ c.den_pos_int
    _ = (b.num * c.den) * a.den := by iring
    _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt a.den_pos_int)
    _ = c.num * a.den * b.den := by iring

theorem lt_of_le_of_lt {a b c : QRat} (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  rw [lt_def, le_def] at *
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt b.den_pos_int)
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by iring
    _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt c.den_pos_int)
    _ = (b.num * c.den) * a.den := by iring
    _ < (c.num * b.den) * a.den := Int.mul_lt_mul_of_pos_right h₂ a.den_pos_int
    _ = c.num * a.den * b.den := by iring

theorem lt_trans {a b c : QRat} (h₁ : a < b) (h₂ : b < c) : a < c :=
  lt_of_lt_of_le h₁ (le_of_lt h₂)

theorem ne_of_lt {a b : QRat} (h : a < b) : a ≠ b := fun e => by subst e; exact lt_irrefl a h

theorem ne_of_gt {a b : QRat} (h : a < b) : b ≠ a := fun e => ne_of_lt h e.symm

theorem lt_or_le (a b : QRat) : a < b ∨ b ≤ a :=
  if h : b ≤ a then Or.inr h else Or.inl (not_le.1 h)

theorem le_or_lt (a b : QRat) : a ≤ b ∨ b < a :=
  if h : a ≤ b then Or.inl h else Or.inr (not_le.1 h)

theorem lt_trichotomy (a b : QRat) : a < b ∨ a = b ∨ b < a := by
  rcases lt_or_le a b with h | h
  · exact Or.inl h
  · rcases lt_or_le b a with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl (le_antisymm h' h))

theorem lt_iff_le_not_le {a b : QRat} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun h => ⟨le_of_lt h, not_le.2 h⟩, fun h => not_le.1 h.2⟩

theorem lt_iff_le_and_ne {a b : QRat} : a < b ↔ a ≤ b ∧ a ≠ b :=
  ⟨fun h => ⟨le_of_lt h, ne_of_lt h⟩, fun ⟨h₁, h₂⟩ =>
    (lt_or_le a b).elim id fun h => absurd (le_antisymm h₁ h) h₂⟩

/-! ## Order and the ring operations -/

theorem add_le_add_left {a b : QRat} (h : a ≤ b) (c : QRat) : c + a ≤ c + b := by
  rw [add_def, add_def, norm_le_norm]
  rw [le_def] at h
  simp only [Frac.Le, Frac.add, toFrac, Int.natCast_mul]
  have e := Int.mul_le_mul_of_nonneg_right h
    (Int.le_of_lt (Int.mul_pos c.den_pos_int c.den_pos_int))
  calc (c.num * a.den + a.num * c.den) * (c.den * b.den)
      = c.num * a.den * c.den * b.den + a.num * b.den * (c.den * c.den) := by iring
    _ ≤ c.num * a.den * c.den * b.den + b.num * a.den * (c.den * c.den) := Int.add_le_add_left e _
    _ = (c.num * b.den + b.num * c.den) * (c.den * a.den) := by iring

theorem add_lt_add_left {a b : QRat} (h : a < b) (c : QRat) : c + a < c + b := by
  rw [add_def, add_def, norm_lt_norm]
  rw [lt_def] at h
  simp only [Frac.Lt, Frac.add, toFrac, Int.natCast_mul]
  have e := Int.mul_lt_mul_of_pos_right h (Int.mul_pos c.den_pos_int c.den_pos_int)
  calc (c.num * a.den + a.num * c.den) * (c.den * b.den)
      = c.num * a.den * c.den * b.den + a.num * b.den * (c.den * c.den) := by iring
    _ < c.num * a.den * c.den * b.den + b.num * a.den * (c.den * c.den) := Int.add_lt_add_left e _
    _ = (c.num * b.den + b.num * c.den) * (c.den * a.den) := by iring

theorem add_le_add_right {a b : QRat} (h : a ≤ b) (c : QRat) : a + c ≤ b + c := by
  rw [add_comm a, add_comm b]; exact add_le_add_left h c

theorem add_lt_add_right {a b : QRat} (h : a < b) (c : QRat) : a + c < b + c := by
  rw [add_comm a, add_comm b]; exact add_lt_add_left h c

theorem add_le_add {a b c d : QRat} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h₁ c) (add_le_add_left h₂ b)

theorem add_lt_add_of_lt_of_le {a b c d : QRat} (h₁ : a < b) (h₂ : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h₁ c) (add_le_add_left h₂ b)

theorem add_lt_add_of_le_of_lt {a b c d : QRat} (h₁ : a ≤ b) (h₂ : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h₁ c) (add_lt_add_left h₂ b)

theorem add_lt_add {a b c d : QRat} (h₁ : a < b) (h₂ : c < d) : a + c < b + d :=
  add_lt_add_of_lt_of_le h₁ (le_of_lt h₂)

theorem le_of_add_le_add_left {a b c : QRat} (h : c + a ≤ c + b) : a ≤ b := by
  have := add_le_add_left h (-c)
  rwa [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at this

theorem lt_of_add_lt_add_left {a b c : QRat} (h : c + a < c + b) : a < b := by
  have := add_lt_add_left h (-c)
  rwa [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at this

theorem add_le_add_iff_left (c : QRat) {a b : QRat} : c + a ≤ c + b ↔ a ≤ b :=
  ⟨le_of_add_le_add_left, fun h => add_le_add_left h c⟩

theorem add_lt_add_iff_left (c : QRat) {a b : QRat} : c + a < c + b ↔ a < b :=
  ⟨lt_of_add_lt_add_left, fun h => add_lt_add_left h c⟩

theorem add_le_add_iff_right (c : QRat) {a b : QRat} : a + c ≤ b + c ↔ a ≤ b := by
  rw [add_comm a, add_comm b]; exact add_le_add_iff_left c

theorem add_lt_add_iff_right (c : QRat) {a b : QRat} : a + c < b + c ↔ a < b := by
  rw [add_comm a, add_comm b]; exact add_lt_add_iff_left c

theorem sub_nonneg {a b : QRat} : 0 ≤ a - b ↔ b ≤ a := by
  rw [← add_le_add_iff_right b, sub_add_cancel, zero_add]

theorem sub_pos {a b : QRat} : 0 < a - b ↔ b < a := by
  rw [← add_lt_add_iff_right b, sub_add_cancel, zero_add]

theorem sub_nonpos {a b : QRat} : a - b ≤ 0 ↔ a ≤ b := by
  rw [← add_le_add_iff_right b, sub_add_cancel, zero_add]

theorem sub_neg {a b : QRat} : a - b < 0 ↔ a < b := by
  rw [← add_lt_add_iff_right b, sub_add_cancel, zero_add]

theorem neg_le_neg {a b : QRat} (h : a ≤ b) : -b ≤ -a := by
  rw [le_def] at *
  show -b.num * a.den ≤ -a.num * b.den
  rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_le_neg h

theorem neg_lt_neg {a b : QRat} (h : a < b) : -b < -a := by
  rw [lt_def] at *
  show -b.num * a.den < -a.num * b.den
  rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_lt_neg h

theorem nonneg_iff_num {a : QRat} : 0 ≤ a ↔ 0 ≤ a.num := by
  show (0 : Int) * a.den ≤ a.num * ((1 : Nat) : Int) ↔ _
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem pos_iff_num {a : QRat} : 0 < a ↔ 0 < a.num := by
  show (0 : Int) * a.den < a.num * ((1 : Nat) : Int) ↔ _
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem nonpos_iff_num {a : QRat} : a ≤ 0 ↔ a.num ≤ 0 := by
  show a.num * ((1 : Nat) : Int) ≤ 0 * a.den ↔ _
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem neg_iff_num {a : QRat} : a < 0 ↔ a.num < 0 := by
  show a.num * ((1 : Nat) : Int) < 0 * a.den ↔ _
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem mul_nonneg {a b : QRat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rw [mul_def, le_norm_iff]
  show (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ a.num * b.num * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_nonneg (nonneg_iff_num.1 ha) (nonneg_iff_num.1 hb)

theorem mul_pos {a b : QRat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [mul_def, lt_norm_iff]
  show (0 : Int) * ((a.den * b.den : Nat) : Int) < a.num * b.num * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_pos (pos_iff_num.1 ha) (pos_iff_num.1 hb)

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_def, mul_def, norm_le_norm]
  rw [le_def] at h
  simp only [Frac.Le, Frac.mul, toFrac, Int.natCast_mul]
  have e := Int.mul_le_mul_of_nonneg_right h
    (Int.mul_nonneg (nonneg_iff_num.1 hc) (Int.le_of_lt c.den_pos_int))
  calc c.num * a.num * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by iring
    _ ≤ (b.num * a.den) * (c.num * c.den) := e
    _ = c.num * b.num * (c.den * a.den) := by iring

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : QRat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [mul_def, mul_def, norm_lt_norm]
  rw [lt_def] at h
  simp only [Frac.Lt, Frac.mul, toFrac, Int.natCast_mul]
  have e := Int.mul_lt_mul_of_pos_right h (Int.mul_pos (pos_iff_num.1 hc) c.den_pos_int)
  calc c.num * a.num * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by iring
    _ < (b.num * a.den) * (c.num * c.den) := e
    _ = c.num * b.num * (c.den * a.den) := by iring

theorem mul_lt_mul_of_pos_right {a b c : QRat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : QRat} (h : 0 < a) : 0 < a⁻¹ := by
  rw [pos_iff_num] at *
  rw [(inv_of_pos h).1]; exact a.den_pos_int

theorem inv_nonneg {a : QRat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  rcases lt_or_le 0 a with h' | h'
  · exact le_of_lt (inv_pos h')
  · rw [le_antisymm h' h, inv_zero]; exact le_refl 0

theorem div_pos {a b : QRat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : QRat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  mul_nonneg ha (inv_nonneg hb)

/-- `0 < a < b → b⁻¹ < a⁻¹`. -/
theorem inv_lt_inv_of_lt {a b : QRat} (ha : 0 < a) (h : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := lt_trans ha h
  rw [pos_iff_num] at ha hb
  rw [lt_def] at *
  rw [(inv_of_pos ha).1, (inv_of_pos ha).2, (inv_of_pos hb).1, (inv_of_pos hb).2,
    Int.natAbs_of_nonneg (Int.le_of_lt ha), Int.natAbs_of_nonneg (Int.le_of_lt hb),
    Int.mul_comm (b.den : Int), Int.mul_comm (a.den : Int)]
  exact h

/-- `0 < a ≤ b → b⁻¹ ≤ a⁻¹`. -/
theorem inv_le_inv_of_le {a b : QRat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha h
  rw [pos_iff_num] at ha hb
  rw [le_def] at *
  rw [(inv_of_pos ha).1, (inv_of_pos ha).2, (inv_of_pos hb).1, (inv_of_pos hb).2,
    Int.natAbs_of_nonneg (Int.le_of_lt ha), Int.natAbs_of_nonneg (Int.le_of_lt hb),
    Int.mul_comm (b.den : Int), Int.mul_comm (a.den : Int)]
  exact h

theorem one_div_lt_one_div_of_lt {a b : QRat} (ha : 0 < a) (h : a < b) : 1 / b < 1 / a := by
  rw [div_def, div_def, one_mul, one_mul]; exact inv_lt_inv_of_lt ha h

theorem div_lt_one {a b : QRat} (hb : 0 < b) : a / b < 1 ↔ a < b := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hb
    rwa [div_mul_cancel _ hb0, one_mul] at this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hb)
    rwa [mul_inv_cancel hb0] at this

/-! ## Absolute value -/

theorem abs_nonneg (a : QRat) : 0 ≤ abs a := nonneg_iff_num.2 (Int.natCast_nonneg _)

theorem abs_of_nonneg {a : QRat} (h : 0 ≤ a) : abs a = a :=
  ext (Int.natAbs_of_nonneg (nonneg_iff_num.1 h)) rfl

theorem abs_of_nonpos {a : QRat} (h : a ≤ 0) : abs a = -a :=
  ext (Int.ofNat_natAbs_of_nonpos (nonpos_iff_num.1 h)) rfl

theorem abs_neg (a : QRat) : abs (-a) = abs a :=
  ext (show ((-a.num).natAbs : Int) = (a.num.natAbs : Int) by rw [Int.natAbs_neg]) rfl

theorem abs_sub_comm (a b : QRat) : abs (a - b) = abs (b - a) := by rw [← neg_sub, abs_neg]

theorem abs_mul (a b : QRat) : abs (a * b) = abs a * abs b := by
  rw [mul_def, abs_norm, mul_def]
  exact Frac.norm_congr (by
    simp only [Frac.R, Frac.abs, Frac.mul, toFrac, abs_num, abs_den, Int.natAbs_mul,
      Int.natCast_mul])

theorem le_abs_self (a : QRat) : a ≤ abs a := by
  rw [le_def, abs_num, abs_den]
  exact Int.mul_le_mul_of_nonneg_right Int.le_natAbs (Int.le_of_lt a.den_pos_int)

theorem neg_abs_le (a : QRat) : -abs a ≤ a := by
  have := neg_le_neg (le_abs_self (-a)); rwa [neg_neg, abs_neg] at this

/-- **Triangle inequality.** -/
theorem abs_add_le (a b : QRat) : abs (a + b) ≤ abs a + abs b := by
  rw [add_def, abs_norm, add_def, norm_le_norm]
  simp only [Frac.Le, Frac.abs, Frac.add, toFrac, abs_num, abs_den, Int.natCast_mul]
  have hna : ((a.num * (b.den : Int)).natAbs : Int) = (a.num.natAbs : Int) * b.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have hnb : ((b.num * (a.den : Int)).natAbs : Int) = (b.num.natAbs : Int) * a.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have tri : ((a.num * b.den + b.num * a.den).natAbs : Int) ≤
      (a.num.natAbs : Int) * b.den + (b.num.natAbs : Int) * a.den := by
    rw [← hna, ← hnb]; exact Int.ofNat_le.2 (Int.natAbs_add_le _ _)
  exact Int.mul_le_mul_of_nonneg_right tri
    (Int.le_of_lt (Int.mul_pos a.den_pos_int b.den_pos_int))

theorem abs_le_of {a b : QRat} (h₁ : -b ≤ a) (h₂ : a ≤ b) : abs a ≤ b := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; exact h₂
  · rw [abs_of_nonpos h]; have := neg_le_neg h₁; rwa [neg_neg] at this

/-! ## Casts -/

theorem ofInt_add (m n : Int) : ofInt (m + n) = ofInt m + ofInt n := by
  rw [add_def]; symm; rw [Frac.norm_eq_iff]; frac_ring

theorem ofInt_mul (m n : Int) : ofInt (m * n) = ofInt m * ofInt n := by
  rw [mul_def]; symm; rw [Frac.norm_eq_iff]; frac_ring

theorem ofInt_neg (n : Int) : ofInt (-n) = -ofInt n := rfl

theorem ofInt_sub (m n : Int) : ofInt (m - n) = ofInt m - ofInt n := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg]; rfl

theorem ofInt_le {m n : Int} : ofInt m ≤ ofInt n ↔ m ≤ n := by
  show m * ((1 : Nat) : Int) ≤ n * ((1 : Nat) : Int) ↔ m ≤ n
  rw [Int.natCast_one, Int.mul_one, Int.mul_one]

theorem ofInt_lt {m n : Int} : ofInt m < ofInt n ↔ m < n := by
  show m * ((1 : Nat) : Int) < n * ((1 : Nat) : Int) ↔ m < n
  rw [Int.natCast_one, Int.mul_one, Int.mul_one]

theorem ofInt_inj {m n : Int} : ofInt m = ofInt n ↔ m = n :=
  ⟨fun h => congrArg QRat.num h, fun h => h ▸ rfl⟩

theorem natCast_add (m n : Nat) : ((m + n : Nat) : QRat) = (m : QRat) + n := by
  rw [natCast_def, Int.natCast_add, ofInt_add]; rfl

theorem natCast_mul (m n : Nat) : ((m * n : Nat) : QRat) = (m : QRat) * n := by
  rw [natCast_def, Int.natCast_mul, ofInt_mul]; rfl

theorem natCast_succ (n : Nat) : ((n + 1 : Nat) : QRat) = (n : QRat) + 1 := natCast_add n 1

theorem natCast_le {m n : Nat} : (m : QRat) ≤ n ↔ m ≤ n :=
  ofInt_le.trans Int.ofNat_le

theorem natCast_lt {m n : Nat} : (m : QRat) < n ↔ m < n :=
  ofInt_lt.trans Int.ofNat_lt

theorem natCast_nonneg (n : Nat) : (0 : QRat) ≤ n := natCast_le.2 (Nat.zero_le n)

theorem intCast_natCast (n : Nat) : (((n : Int)) : QRat) = (n : QRat) := rfl

/-! ## Powers -/

theorem pow_nonneg {a : QRat} (h : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by show (0 : QRat) ≤ 1; decide
  | n + 1 => by rw [pow_succ]; exact mul_nonneg (pow_nonneg h n) h

theorem pow_pos {a : QRat} (h : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by show (0 : QRat) < 1; decide
  | n + 1 => by rw [pow_succ]; exact mul_pos (pow_pos h n) h

theorem one_pow : ∀ n : Nat, (1 : QRat) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, one_pow n, one_mul]

theorem mul_pow (a b : QRat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow a b n, mul_assoc, mul_assoc, mul_left_comm (b ^ n)]

theorem pow_add (a : QRat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by rw [← Nat.add_assoc, pow_succ, pow_succ, pow_add a m n, mul_assoc]

theorem ofInt_pow (m : Int) : ∀ n : Nat, ofInt (m ^ n) = ofInt m ^ n
  | 0 => by rw [Int.pow_zero]; rfl
  | n + 1 => by rw [Int.pow_succ, ofInt_mul, ofInt_pow m n, pow_succ]

theorem pow_ne_zero {a : QRat} (h : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by show (1 : QRat) ≠ 0; decide
  | n + 1 => by rw [pow_succ]; exact mul_ne_zero (pow_ne_zero h n) h

/-! ## `max`, `min` -/

instance : Max QRat := ⟨fun a b => if a ≤ b then b else a⟩
instance : Min QRat := ⟨fun a b => if a ≤ b then a else b⟩

theorem max_def (a b : QRat) : max a b = if a ≤ b then b else a := rfl
theorem min_def (a b : QRat) : min a b = if a ≤ b then a else b := rfl

theorem le_max_left (a b : QRat) : a ≤ max a b := by
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact le_refl a

theorem le_max_right (a b : QRat) : b ≤ max a b := by
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact le_refl b
  · rw [if_neg h]; exact le_of_lt (not_le.1 h)

theorem max_le {a b c : QRat} (h₁ : a ≤ c) (h₂ : b ≤ c) : max a b ≤ c := by
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h₂
  · rw [if_neg h]; exact h₁

theorem min_le_left (a b : QRat) : min a b ≤ a := by
  rw [min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact le_refl a
  · rw [if_neg h]; exact le_of_lt (not_le.1 h)

theorem min_le_right (a b : QRat) : min a b ≤ b := by
  rw [min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact le_refl b

theorem le_min {a b c : QRat} (h₁ : c ≤ a) (h₂ : c ≤ b) : c ≤ min a b := by
  rw [min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h₁
  · rw [if_neg h]; exact h₂

/-! ## Floor, ceiling, Archimedes -/

/-- The greatest integer `≤ a`. -/
def floor (a : QRat) : Int := a.num / a.den

/-- The least integer `≥ a`. -/
def ceil (a : QRat) : Int := -((-a.num) / a.den)

theorem floor_le (a : QRat) : ofInt a.floor ≤ a := by
  show a.num / a.den * (a.den : Int) ≤ a.num * ((1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one]; exact Int.ediv_mul_le _ a.den_ne_zero_int

theorem lt_floor_add_one (a : QRat) : a < ofInt (a.floor + 1) := by
  show a.num * ((1 : Nat) : Int) < (a.num / a.den + 1) * (a.den : Int)
  rw [Int.natCast_one, Int.mul_one]; exact Int.lt_ediv_add_one_mul_self _ a.den_pos_int

theorem le_ceil (a : QRat) : a ≤ ofInt a.ceil := by
  show a.num * ((1 : Nat) : Int) ≤ -((-a.num) / a.den) * (a.den : Int)
  have h := Int.ediv_mul_le (-a.num) a.den_ne_zero_int
  rw [Int.natCast_one, Int.mul_one, Int.neg_mul]
  generalize (-a.num) / (a.den : Int) * (a.den : Int) = P at h ⊢
  omega

theorem ceil_sub_one_lt (a : QRat) : ofInt (a.ceil - 1) < a := by
  show (-((-a.num) / a.den) - 1) * (a.den : Int) < a.num * ((1 : Nat) : Int)
  have h := Int.lt_ediv_add_one_mul_self (-a.num) a.den_pos_int
  rw [Int.natCast_one, Int.mul_one,
    show (-((-a.num) / (a.den : Int)) - 1) * (a.den : Int)
      = -(((-a.num) / (a.den : Int) + 1) * (a.den : Int)) by iring]
  generalize ((-a.num) / (a.den : Int) + 1) * (a.den : Int) = P at h ⊢
  omega

/-- **Archimedes.** -/
theorem exists_nat_gt (a : QRat) : ∃ n : Nat, a < n := by
  refine ⟨a.num.natAbs + 1, ?_⟩
  show a.num * ((1 : Nat) : Int) < ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int)
  have h1 : (1 : Int) ≤ a.den := a.den_pos_int
  have h2 := Int.mul_le_mul_of_nonneg_left h1
    (Int.natCast_nonneg (a.num.natAbs + 1))
  have h3 : a.num ≤ (a.num.natAbs : Int) := Int.le_natAbs
  rw [Int.natCast_one, Int.mul_one]
  rw [Int.mul_one] at h2
  generalize ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) = P at h2 ⊢
  omega

theorem one_div_natCast_succ (n : Nat) :
    1 / ((n : QRat) + 1) = (⟨1, n + 1, Nat.succ_ne_zero n, Nat.coprime_one_left _⟩ : QRat) := by
  have e : (n : QRat) + 1 = ofInt ((n : Int) + 1) := by
    rw [ofInt_add]; rfl
  have hpos : 0 < (ofInt ((n : Int) + 1)).num := by
    show (0 : Int) < (n : Int) + 1; exact Int.ofNat_lt.2 (Nat.succ_pos n)
  rw [e, div_def, one_mul]
  obtain ⟨h1, h2⟩ := inv_of_pos hpos
  apply ext
  · exact h1
  · rw [h2]; show ((n : Int) + 1).natAbs = n + 1; rfl

theorem exists_nat_one_div_lt {ε : QRat} (h : 0 < ε) : ∃ n : Nat, 1 / ((n : QRat) + 1) < ε := by
  refine ⟨ε.den, ?_⟩
  rw [one_div_natCast_succ, lt_def]
  show (1 : Int) * ε.den < ε.num * ((ε.den + 1 : Nat) : Int)
  have hn : (1 : Int) ≤ ε.num := pos_iff_num.1 h
  have h2 := Int.mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (ε.den + 1))
  rw [Int.one_mul] at h2 ⊢
  generalize ε.num * ((ε.den + 1 : Nat) : Int) = P at h2 ⊢
  omega

/-! ## Fixed point of `s ↦ 1 − s` -/

theorem eq_half_of_add_self {s : QRat} (h : s + s = 1) : s = 1 / 2 := by
  rw [eq_div_iff (by decide), mul_comm, two_mul]; exact h

theorem add_self_of_eq_one_sub {s : QRat} (h : s = 1 - s) : s + s = 1 := by
  have := congrArg (· + s) h
  simp only [sub_add_cancel] at this
  exact this

theorem eq_half_of_eq_one_sub {s : QRat} (h : s = 1 - s) : s = 1 / 2 :=
  eq_half_of_add_self (add_self_of_eq_one_sub h)

theorem eq_half_of_two_mul_sub_one {s : QRat} (h : 2 * s - 1 = 0) : s = 1 / 2 := by
  apply eq_half_of_add_self; rw [← two_mul]; exact eq_of_sub_eq_zero h

/-! ## Literals and the `qring` tactic -/

@[simp] theorem ofNat_num (n : Nat) :
    (no_index (OfNat.ofNat n : QRat)).num = (OfNat.ofNat n : Int) :=
  rfl
@[simp] theorem ofNat_den (n : Nat) : (no_index (OfNat.ofNat n : QRat)).den = 1 := rfl
@[simp] theorem natCast_num (n : Nat) : (n : QRat).num = (n : Int) := rfl
@[simp] theorem natCast_den (n : Nat) : (n : QRat).den = 1 := rfl
@[simp] theorem intCast_num (n : Int) : (n : QRat).num = n := rfl
@[simp] theorem intCast_den (n : Int) : (n : QRat).den = 1 := rfl
@[simp] theorem natCast_ofNat_int (n : Nat) :
    ((no_index (OfNat.ofNat n : Nat)) : Int) = (OfNat.ofNat n : Int) := rfl
@[simp] theorem inv_two_num : (2 : QRat)⁻¹.num = 1 := rfl
@[simp] theorem inv_two_den : (2 : QRat)⁻¹.den = 2 := rfl
@[simp] theorem inv_three_num : (3 : QRat)⁻¹.num = 1 := rfl
@[simp] theorem inv_three_den : (3 : QRat)⁻¹.den = 3 := rfl
@[simp] theorem inv_four_num : (4 : QRat)⁻¹.num = 1 := rfl
@[simp] theorem inv_four_den : (4 : QRat)⁻¹.den = 4 := rfl
@[simp] theorem inv_ten_num : (10 : QRat)⁻¹.num = 1 := rfl
@[simp] theorem inv_ten_den : (10 : QRat)⁻¹.den = 10 := rfl

/-- **`qring`**: closes an equation between `QRat` expressions built from atoms, literals,
  `+ − *`, `−`, and division by the literals `2, 3, 4, 10` (other inverses are atoms). Every
  side becomes `(Frac expression).norm` (`add_def`, `mul_def`, `norm_add_left`, ...), and
  `Frac.norm_congr` reduces the goal to an identity on `Int` (cross-multiplied numerators and
  denominators), closed by `iring`. -/
macro "qring" : tactic =>
  `(tactic| (
    simp only [TDLean.Core.QRat.sub_def, TDLean.Core.QRat.div_def, TDLean.Core.QRat.add_def,
      TDLean.Core.QRat.mul_def, TDLean.Core.QRat.neg_norm, TDLean.Core.QRat.norm_add_left,
      TDLean.Core.QRat.norm_add_right, TDLean.Core.QRat.norm_mul_left,
      TDLean.Core.QRat.norm_mul_right]
    first
    | exact TDLean.Core.QRat.Frac.norm_congr (by
        simp only [TDLean.Core.QRat.Frac.R, TDLean.Core.QRat.Frac.add,
          TDLean.Core.QRat.Frac.mul, TDLean.Core.QRat.Frac.neg, TDLean.Core.QRat.toFrac,
          Int.natCast_mul, Int.natCast_one, TDLean.Core.QRat.zero_num,
          TDLean.Core.QRat.zero_den, TDLean.Core.QRat.one_num, TDLean.Core.QRat.one_den,
          TDLean.Core.QRat.neg_num, TDLean.Core.QRat.neg_den, TDLean.Core.QRat.ofInt_num,
          TDLean.Core.QRat.ofInt_den, TDLean.Core.QRat.ofNat_num, TDLean.Core.QRat.ofNat_den,
          TDLean.Core.QRat.natCast_num, TDLean.Core.QRat.natCast_den,
          TDLean.Core.QRat.intCast_num, TDLean.Core.QRat.intCast_den,
          TDLean.Core.QRat.natCast_ofNat_int, TDLean.Core.QRat.inv_two_num,
          TDLean.Core.QRat.inv_two_den, TDLean.Core.QRat.inv_three_num,
          TDLean.Core.QRat.inv_three_den, TDLean.Core.QRat.inv_four_num,
          TDLean.Core.QRat.inv_four_den, TDLean.Core.QRat.inv_ten_num,
          TDLean.Core.QRat.inv_ten_den]
        iring)
    | (apply TDLean.Core.QRat.Frac.norm_eq_iff.2
       simp only [TDLean.Core.QRat.Frac.R, TDLean.Core.QRat.Frac.add,
          TDLean.Core.QRat.Frac.mul, TDLean.Core.QRat.Frac.neg, TDLean.Core.QRat.toFrac,
          Int.natCast_mul, Int.natCast_one, TDLean.Core.QRat.zero_num,
          TDLean.Core.QRat.zero_den, TDLean.Core.QRat.one_num, TDLean.Core.QRat.one_den,
          TDLean.Core.QRat.neg_num, TDLean.Core.QRat.neg_den, TDLean.Core.QRat.ofInt_num,
          TDLean.Core.QRat.ofInt_den, TDLean.Core.QRat.ofNat_num, TDLean.Core.QRat.ofNat_den,
          TDLean.Core.QRat.natCast_num, TDLean.Core.QRat.natCast_den,
          TDLean.Core.QRat.intCast_num, TDLean.Core.QRat.intCast_den,
          TDLean.Core.QRat.natCast_ofNat_int, TDLean.Core.QRat.inv_two_num,
          TDLean.Core.QRat.inv_two_den, TDLean.Core.QRat.inv_three_num,
          TDLean.Core.QRat.inv_three_den, TDLean.Core.QRat.inv_four_num,
          TDLean.Core.QRat.inv_four_den, TDLean.Core.QRat.inv_ten_num,
          TDLean.Core.QRat.inv_ten_den]
       iring)
    | (apply Eq.symm
       apply TDLean.Core.QRat.Frac.norm_eq_iff.2
       simp only [TDLean.Core.QRat.Frac.R, TDLean.Core.QRat.Frac.add,
          TDLean.Core.QRat.Frac.mul, TDLean.Core.QRat.Frac.neg, TDLean.Core.QRat.toFrac,
          Int.natCast_mul, Int.natCast_one, TDLean.Core.QRat.zero_num,
          TDLean.Core.QRat.zero_den, TDLean.Core.QRat.one_num, TDLean.Core.QRat.one_den,
          TDLean.Core.QRat.neg_num, TDLean.Core.QRat.neg_den, TDLean.Core.QRat.ofInt_num,
          TDLean.Core.QRat.ofInt_den, TDLean.Core.QRat.ofNat_num, TDLean.Core.QRat.ofNat_den,
          TDLean.Core.QRat.natCast_num, TDLean.Core.QRat.natCast_den,
          TDLean.Core.QRat.intCast_num, TDLean.Core.QRat.intCast_den,
          TDLean.Core.QRat.natCast_ofNat_int, TDLean.Core.QRat.inv_two_num,
          TDLean.Core.QRat.inv_two_den, TDLean.Core.QRat.inv_three_num,
          TDLean.Core.QRat.inv_three_den, TDLean.Core.QRat.inv_four_num,
          TDLean.Core.QRat.inv_four_den, TDLean.Core.QRat.inv_ten_num,
          TDLean.Core.QRat.inv_ten_den]
       iring)
    | rfl))

end QRat

end TDLean.Core
