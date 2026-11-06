/-
  TDLean.PureReal.BoxArith -- **F8: complex box arithmetic, with no axioms at all.**

  * **products of real intervals** with rational ends of any sign (`R.mul_lo`, `R.mul_hi`): `x y = (x − a) y + a y`
    with `x − a ∈ [0, b − a]` (the enclosures of D5) and `a` rational (a sign case);
  * **boxes** `[re₁, re₂] × [im₁, im₂]` (`TC.PBox`, D5) add, negate, multiply and conjugate (`C.inPB_neg`, `C.inPB_mul`,
    `C.inPB_conj`; sums in E1), and give `n1 z ≤ max|re| + max|im|` (`C.n1_of_box`);
  * **box evaluation of complex expressions** (`CE.box`, `CE.box_sound`): every variable in its box puts the expression in
    the evaluated box.

  Guards: `TDLean/Audit/PureRealWave35.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.EMShift

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Products of real intervals -/

/-- `a y` for `y ∈ [c, d]`: the lower and upper ends. -/
def aLo (a c d : Q) : Q := if Q.Le 0 a then a * c else a * d
def aHi (a c d : Q) : Q := if Q.Le 0 a then a * d else a * c

theorem R.cmul_lo {y : R} {a c d : Q} (hc : R.Le (R.ofQ c) y) (hd : R.Le y (R.ofQ d)) :
    R.Le (R.ofQ (aLo a c d)) (R.ofQ a * y) := by
  unfold aLo
  cases Q.decLe 0 a with
  | isTrue h =>
    rw [if_pos h]
    exact R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE a c)) (R.mul_le_mul_ofQ h hc)
  | isFalse h =>
    rw [if_neg h]
    have u := R.neg_le_neg (R.mul_le_mul_ofQ (neg_nonneg_of_not h) hd)
    refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv u ?_)
    · exact RE.eqv [] (e1 := .const (a * d)) (e2 := .neg (.mul (.const (-a)) (.const d))) fun _ =>
        show Q.Eqv (a * d) (-(-a * d)) by generalize a = A; generalize d = D; pring
    · exact RE.eqv [y] (e1 := .neg (.mul (.const (-a)) (.var 0))) (e2 := .mul (.const a) (.var 0)) fun v =>
        show Q.Eqv (-(-a * v 0)) (a * v 0) by generalize v 0 = e; generalize a = A; pring

theorem R.cmul_hi {y : R} {a c d : Q} (hc : R.Le (R.ofQ c) y) (hd : R.Le y (R.ofQ d)) :
    R.Le (R.ofQ a * y) (R.ofQ (aHi a c d)) := by
  unfold aHi
  cases Q.decLe 0 a with
  | isTrue h =>
    rw [if_pos h]
    exact R.le_of_le_of_eqv (R.mul_le_mul_ofQ h hd) (R.ofQ_mulE a d)
  | isFalse h =>
    rw [if_neg h]
    have u := R.neg_le_neg (R.mul_le_mul_ofQ (neg_nonneg_of_not h) hc)
    refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv u ?_)
    · exact RE.eqv [y] (e1 := .mul (.const a) (.var 0)) (e2 := .neg (.mul (.const (-a)) (.var 0))) fun v =>
        show Q.Eqv (a * v 0) (-(-a * v 0)) by generalize v 0 = e; generalize a = A; pring
    · exact RE.eqv [] (e1 := .neg (.mul (.const (-a)) (.const c))) (e2 := .const (a * c)) fun _ =>
        show Q.Eqv (-(-a * c)) (a * c) by generalize a = A; generalize c = C'; pring

/-- **The product of two intervals**: lower and upper ends. -/
def mulLo (a b c d : Q) : Q := TC.encLo 0 (b - a) c + aLo a c d
def mulHi (a b c d : Q) : Q := TC.encHi 0 (b - a) d + aHi a c d

theorem xy_split (x y : R) (a : Q) : R.Eqv (x * y) ((x + -R.ofQ a) * y + R.ofQ a * y) :=
  RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.add (.var 0) (.neg (.const a))) (.var 1)) (.mul (.const a) (.var 1)))
    fun v => show Q.Eqv (v 0 * v 1) ((v 0 + -a) * v 1 + a * v 1) by generalize v 0 = p; generalize v 1 = q; generalize a = A; pring

theorem R.mul_lo {x y : R} {a b c d : Q} (ha : R.Le (R.ofQ a) x) (hb : R.Le x (R.ofQ b)) (hc : R.Le (R.ofQ c) y)
    (hd : R.Le y (R.ofQ d)) : R.Le (R.ofQ (mulLo a b c d)) (x * y) := by
  have u0 : R.Le (R.ofQ 0) (x + -R.ofQ a) := R.le_of_eqv_of_le (R.eqv_symm (R.add_neg _)) (R.add_le_add ha (R.le_refl _))
  have u1 : R.Le (x + -R.ofQ a) (R.ofQ (b - a)) := R.le_of_le_of_eqv (R.add_le_add hb (R.le_refl _))
    (RE.eqv [] (e1 := .add (.const b) (.neg (.const a))) (e2 := .const (b - a)) fun _ => show Q.Eqv (b + -a) (b - a) by pring)
  refine R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mulLo a b c d))
      (e2 := .add (.const (TC.encLo 0 (b - a) c)) (.const (aLo a c d))) fun _ => Q.eqv_refl' _)
    (R.add_le_add (TC.enc_lo (Q.le_refl 0) u0 u1 hc) (R.cmul_lo hc hd))) (R.eqv_symm (xy_split x y a))

theorem R.mul_hi {x y : R} {a b c d : Q} (ha : R.Le (R.ofQ a) x) (hb : R.Le x (R.ofQ b)) (hc : R.Le (R.ofQ c) y)
    (hd : R.Le y (R.ofQ d)) : R.Le (x * y) (R.ofQ (mulHi a b c d)) := by
  have u0 : R.Le (R.ofQ 0) (x + -R.ofQ a) := R.le_of_eqv_of_le (R.eqv_symm (R.add_neg _)) (R.add_le_add ha (R.le_refl _))
  have u1 : R.Le (x + -R.ofQ a) (R.ofQ (b - a)) := R.le_of_le_of_eqv (R.add_le_add hb (R.le_refl _))
    (RE.eqv [] (e1 := .add (.const b) (.neg (.const a))) (e2 := .const (b - a)) fun _ => show Q.Eqv (b + -a) (b - a) by pring)
  refine R.le_of_eqv_of_le (xy_split x y a) (R.le_of_le_of_eqv (R.add_le_add (TC.enc_hi (Q.le_refl 0) u0 u1 hd)
    (R.cmul_hi hc hd)) ?_)
  exact RE.eqv [] (e1 := .add (.const (TC.encHi 0 (b - a) d)) (.const (aHi a c d))) (e2 := .const (mulHi a b c d)) fun _ => Q.eqv_refl' _

/-! ### Boxes -/

namespace C

def pbNeg (b : TC.PBox) : TC.PBox := ((-b.1.2, -b.1.1), (-b.2.2, -b.2.1))
def pbConj (b : TC.PBox) : TC.PBox := (b.1, (-b.2.2, -b.2.1))
def pbMul (b c : TC.PBox) : TC.PBox :=
  ((mulLo b.1.1 b.1.2 c.1.1 c.1.2 + -mulHi b.2.1 b.2.2 c.2.1 c.2.2, mulHi b.1.1 b.1.2 c.1.1 c.1.2 + -mulLo b.2.1 b.2.2 c.2.1 c.2.2),
   (mulLo b.1.1 b.1.2 c.2.1 c.2.2 + mulLo b.2.1 b.2.2 c.1.1 c.1.2, mulHi b.1.1 b.1.2 c.2.1 c.2.2 + mulHi b.2.1 b.2.2 c.1.1 c.1.2))
def pbQ (q : Q) : TC.PBox := ((q, q), (0, 0))

theorem R.neg_lo {x : R} {b : Q} (h : R.Le x (R.ofQ b)) : R.Le (R.ofQ (-b)) (-x) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-b)) (e2 := .neg (.const b)) fun _ => Q.eqv_refl' _) (R.neg_le_neg h)
theorem R.neg_hi {x : R} {a : Q} (h : R.Le (R.ofQ a) x) : R.Le (-x) (R.ofQ (-a)) :=
  R.le_of_le_of_eqv (R.neg_le_neg h) (RE.eqv [] (e1 := .neg (.const a)) (e2 := .const (-a)) fun _ => Q.eqv_refl' _)

theorem inPB_neg {z : C} {b : TC.PBox} (h : TC.InPB z b) : TC.InPB (-z) (pbNeg b) :=
  ⟨R.neg_lo h.2.1, R.neg_hi h.1, R.neg_lo h.2.2.2, R.neg_hi h.2.2.1⟩

theorem inPB_conj {z : C} {b : TC.PBox} (h : TC.InPB z b) : TC.InPB (conj z) (pbConj b) :=
  ⟨h.1, h.2.1, R.neg_lo h.2.2.2, R.neg_hi h.2.2.1⟩

theorem inPB_q (q : Q) : TC.InPB (ofR (R.ofQ q)) (pbQ q) := ⟨R.le_refl _, R.le_refl _, R.le_refl _, R.le_refl _⟩

theorem lo_sub {X Y : R} {a b : Q} (h1 : R.Le (R.ofQ a) X) (h2 : R.Le Y (R.ofQ b)) : R.Le (R.ofQ (a + -b)) (X + -Y) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (a + -b)) (e2 := .add (.const a) (.neg (.const b))) fun _ => Q.eqv_refl' _)
    (R.add_le_add h1 (R.neg_le_neg h2))
theorem hi_sub {X Y : R} {a b : Q} (h1 : R.Le X (R.ofQ a)) (h2 : R.Le (R.ofQ b) Y) : R.Le (X + -Y) (R.ofQ (a + -b)) :=
  R.le_of_le_of_eqv (R.add_le_add h1 (R.neg_le_neg h2))
    (RE.eqv [] (e1 := .add (.const a) (.neg (.const b))) (e2 := .const (a + -b)) fun _ => Q.eqv_refl' _)

/-- **Boxes multiply.** -/
theorem inPB_mul {z w : C} {b c : TC.PBox} (hz : TC.InPB z b) (hw : TC.InPB w c) : TC.InPB (z * w) (pbMul b c) :=
  ⟨lo_sub (R.mul_lo hz.1 hz.2.1 hw.1 hw.2.1) (R.mul_hi hz.2.2.1 hz.2.2.2 hw.2.2.1 hw.2.2.2),
   hi_sub (R.mul_hi hz.1 hz.2.1 hw.1 hw.2.1) (R.mul_lo hz.2.2.1 hz.2.2.2 hw.2.2.1 hw.2.2.2),
   ofQ_add_le (R.mul_lo hz.1 hz.2.1 hw.2.2.1 hw.2.2.2) (R.mul_lo hz.2.2.1 hz.2.2.2 hw.1 hw.2.1),
   add_ofQ_le (R.mul_hi hz.1 hz.2.1 hw.2.2.1 hw.2.2.2) (R.mul_hi hz.2.2.1 hz.2.2.2 hw.1 hw.2.1)⟩

/-- `max |a| |b|`. -/
def qmaxAbs (a b : Q) : Q := if Q.Le (Q.abs a) (Q.abs b) then Q.abs b else Q.abs a

theorem abs_le_qmax {X : R} {a b : Q} (h1 : R.Le (R.ofQ a) X) (h2 : R.Le X (R.ofQ b)) : R.Le (R.abs X) (R.ofQ (qmaxAbs a b)) := by
  have ha : Q.Le (Q.abs a) (qmaxAbs a b) := by
    unfold qmaxAbs; cases Q.decLe (Q.abs a) (Q.abs b) with
    | isTrue h => rw [if_pos h]; exact h
    | isFalse h => rw [if_neg h]; exact Q.le_refl _
  have hb : Q.Le (Q.abs b) (qmaxAbs a b) := by
    unfold qmaxAbs; cases Q.decLe (Q.abs a) (Q.abs b) with
    | isTrue h => rw [if_pos h]; exact Q.le_refl _
    | isFalse h => rw [if_neg h]; exact Q.le_of_lt (Q.lt_of_not_le h)
  refine R.abs_le_of_two (R.le_trans (R.ofQ_le ?_) h1) (R.le_trans h2 (R.ofQ_le (Q.le_trans (Q.le_abs_self b) hb)))
  have t1 : Q.Le (-a) (Q.abs a) := Q.le_of_le_of_eqv (Q.le_abs_self (-a)) (Q.abs_neg a)
  exact Q.le_trans (Q.neg_le_neg' ha) (Q.le_of_le_of_eqv (Q.neg_le_neg' t1) (show Q.Eqv (-(-a)) a by generalize a = A; pring))

/-- The size bound of a box. -/
def pbN1 (b : TC.PBox) : Q := qmaxAbs b.1.1 b.1.2 + qmaxAbs b.2.1 b.2.2

theorem n1_of_box {z : C} {b : TC.PBox} (h : TC.InPB z b) : R.Le (n1 z) (R.ofQ (pbN1 b)) :=
  R.le_of_le_of_eqv (R.add_le_add (abs_le_qmax h.1 h.2.1) (abs_le_qmax h.2.2.1 h.2.2.2))
    (RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const (pbN1 b)) fun _ => Q.eqv_refl' _)

end C

/-! ### Box evaluation of complex expressions -/

namespace CE

def getB : List TC.PBox → Nat → TC.PBox
  | [], _ => C.pbZero
  | b :: _, 0 => b
  | _ :: l, i + 1 => getB l i

def box (bs : List TC.PBox) : CE → TC.PBox
  | .var i => getB bs i
  | .ofQ q => C.pbQ q
  | .I => ((0, 0), (1, 1))
  | .add a b => C.pbAdd (box bs a) (box bs b)
  | .neg a => C.pbNeg (box bs a)
  | .mul a b => C.pbMul (box bs a) (box bs b)
  | .conj a => C.pbConj (box bs a)

/-- **Box evaluation is sound.** -/
theorem box_sound (l : List C) (bs : List TC.PBox) (h : ∀ i, TC.InPB (get l i) (getB bs i)) :
    ∀ e : CE, TC.InPB (e.toC l) (box bs e)
  | .var i => h i
  | .ofQ q => C.inPB_q q
  | .I => ⟨R.le_refl _, R.le_refl _, R.le_refl _, R.le_refl _⟩
  | .add a b => C.inPB_add (box_sound l bs h a) (box_sound l bs h b)
  | .neg a => C.inPB_neg (box_sound l bs h a)
  | .mul a b => C.inPB_mul (box_sound l bs h a) (box_sound l bs h b)
  | .conj a => C.inPB_conj (box_sound l bs h a)

/-- One variable in its box. -/
theorem in1 {z : C} {b : TC.PBox} (h : TC.InPB z b) : ∀ i, TC.InPB (get [z] i) (getB [b] i)
  | 0 => h
  | _ + 1 => C.inPB_zero

end CE

end TDLean.PureReal
