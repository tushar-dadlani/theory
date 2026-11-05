/-
  TDLean.PureReal.Complex -- **C1: the complex numbers with no axioms at all.**

  A complex number is a pair of axiom-free reals (`TDLean.PureReal.R`, regular sequences of
  rationals); equality is the relation `C.Eqv` (both parts equal as reals), never a quotient.
  * `C`, `Eqv` (an equivalence), `ofR`, `0`, `1`, `i`, `+`, `−`, `×`, `conj`, `normSq`; every
    operation respects equality;
  * **complex identities by reflection**: expressions `CE` with a complex reading `toC` and two real
    readings `reE`, `imE` (the real and imaginary parts, as `RE` expressions over the parts of the
    variables). `CE.re_toR`, `CE.im_toR`: the parts of `e.toC` are the readings. Hence a complex
    identity is two rational identities (`CE.eqv`), each a `pring`;
  * the commutative ring laws, `i² = −1`, `z · conj z = normSq z`, `conj` a ring map;
  * **apartness from zero as data** (`CApart z`: a lower bound `1/(c+1)` for `|z|²` from an index on)
    and **the reciprocal** `z⁻¹ = conj z · (1/|z|²)` with `z · z⁻¹ = 1` (`mul_inv`). There is no
    reciprocal without the evidence: whether `z = 0` is not decidable.

  Guards: `TDLean/Audit/PureRealWave9.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Calculus

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **A complex number**: a pair of reals. -/
structure C where
  re : R
  im : R

namespace C

/-- **Equality of complex numbers**: both parts equal as reals. -/
def Eqv (z w : C) : Prop := R.Eqv z.re w.re ∧ R.Eqv z.im w.im

theorem eqv_refl (z : C) : Eqv z z := ⟨R.eqv_refl _, R.eqv_refl _⟩

theorem eqv_symm {z w : C} (h : Eqv z w) : Eqv w z := ⟨R.eqv_symm h.1, R.eqv_symm h.2⟩

theorem eqv_trans {z w u : C} (h1 : Eqv z w) (h2 : Eqv w u) : Eqv z u :=
  ⟨R.eqv_trans h1.1 h2.1, R.eqv_trans h1.2 h2.2⟩

/-- A real as a complex number. -/
def ofR (x : R) : C := ⟨x, R.ofQ 0⟩

def zero : C := ofR (R.ofQ 0)
def one : C := ofR (R.ofQ 1)
/-- **`i`**. -/
def I : C := ⟨R.ofQ 0, R.ofQ 1⟩

def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C) : C := ⟨-z.re, -z.im⟩
/-- `(a + bi)(c + di) = (ac − bd) + (ad + bc)i`. -/
def mul (z w : C) : C := ⟨z.re * w.re + -(z.im * w.im), z.re * w.im + z.im * w.re⟩
def conj (z : C) : C := ⟨z.re, -z.im⟩
/-- `|z|² = a² + b²`. -/
def normSq (z : C) : R := z.re * z.re + z.im * z.im

instance : Add C := ⟨add⟩
instance : Neg C := ⟨neg⟩
instance : Mul C := ⟨mul⟩

/-! ### Congruence -/

theorem add_respects {z z' w w' : C} (hz : Eqv z z') (hw : Eqv w w') : Eqv (z + w) (z' + w') :=
  ⟨R.add_respects hz.1 hw.1, R.add_respects hz.2 hw.2⟩

theorem neg_respects {z z' : C} (hz : Eqv z z') : Eqv (-z) (-z') :=
  ⟨R.neg_respects hz.1, R.neg_respects hz.2⟩

theorem mul_respects {z z' w w' : C} (hz : Eqv z z') (hw : Eqv w w') : Eqv (z * w) (z' * w') :=
  ⟨R.add_respects (R.mul_respects hz.1 hw.1) (R.neg_respects (R.mul_respects hz.2 hw.2)),
   R.add_respects (R.mul_respects hz.1 hw.2) (R.mul_respects hz.2 hw.1)⟩

theorem conj_respects {z z' : C} (hz : Eqv z z') : Eqv (conj z) (conj z') :=
  ⟨hz.1, R.neg_respects hz.2⟩

theorem normSq_respects {z z' : C} (hz : Eqv z z') : R.Eqv (normSq z) (normSq z') :=
  R.add_respects (R.mul_respects hz.1 hz.1) (R.mul_respects hz.2 hz.2)

theorem ofR_respects {x x' : R} (h : R.Eqv x x') : Eqv (ofR x) (ofR x') := ⟨h, R.eqv_refl _⟩

end C

/-! ### Complex identities by reflection -/

/-- **Expressions over complex variables.** -/
inductive CE : Type
  | var : Nat → CE
  | ofQ : Q → CE
  | I : CE
  | add : CE → CE → CE
  | neg : CE → CE
  | mul : CE → CE → CE
  | conj : CE → CE

namespace CE

/-- The `i`-th variable of a list (`0` beyond). -/
def get : List C → Nat → C
  | [], _ => C.zero
  | z :: _, 0 => z
  | _ :: l, i + 1 => get l i

/-- The complex reading. -/
def toC (l : List C) : CE → C
  | var i => get l i
  | ofQ q => C.ofR (R.ofQ q)
  | I => C.I
  | add a b => a.toC l + b.toC l
  | neg a => -(a.toC l)
  | mul a b => a.toC l * b.toC l
  | conj a => C.conj (a.toC l)

/-- The parts of the variables, as one list of reals: `re z₀, im z₀, re z₁, im z₁, …`. -/
def flat : List C → List R
  | [] => []
  | z :: l => z.re :: z.im :: flat l

/-- The real and imaginary parts as real expressions in the parts of the variables. -/
def parts : CE → RE × RE
  | var i => (.var (2 * i), .var (2 * i + 1))
  | ofQ q => (.const q, .const 0)
  | I => (.const 0, .const 1)
  | add a b => (.add (parts a).1 (parts b).1, .add (parts a).2 (parts b).2)
  | neg a => (.neg (parts a).1, .neg (parts a).2)
  | mul a b => (.add (.mul (parts a).1 (parts b).1) (.neg (.mul (parts a).2 (parts b).2)),
      .add (.mul (parts a).1 (parts b).2) (.mul (parts a).2 (parts b).1))
  | conj a => ((parts a).1, .neg (parts a).2)

def reE (e : CE) : RE := (parts e).1
def imE (e : CE) : RE := (parts e).2

theorem env_flat_re : ∀ (l : List C) (i : Nat), RE.env (flat l) (2 * i) = (get l i).re
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => env_flat_re l i

theorem env_flat_im : ∀ (l : List C) (i : Nat), RE.env (flat l) (2 * i + 1) = (get l i).im
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => env_flat_im l i

/-- **The parts of `e.toC` are its two real readings.** -/
theorem parts_toR (l : List C) : ∀ e : CE,
    R.Eqv (e.toC l).re ((parts e).1.toR (RE.env (flat l))) ∧
    R.Eqv (e.toC l).im ((parts e).2.toR (RE.env (flat l)))
  | var i => ⟨(env_flat_re l i) ▸ R.eqv_refl _, (env_flat_im l i) ▸ R.eqv_refl _⟩
  | ofQ _ => ⟨R.eqv_refl _, R.eqv_refl _⟩
  | I => ⟨R.eqv_refl _, R.eqv_refl _⟩
  | add a b =>
    have ha := parts_toR l a; have hb := parts_toR l b
    ⟨R.add_respects ha.1 hb.1, R.add_respects ha.2 hb.2⟩
  | neg a =>
    have ha := parts_toR l a
    ⟨R.neg_respects ha.1, R.neg_respects ha.2⟩
  | mul a b =>
    have ha := parts_toR l a; have hb := parts_toR l b
    ⟨R.add_respects (R.mul_respects ha.1 hb.1) (R.neg_respects (R.mul_respects ha.2 hb.2)),
     R.add_respects (R.mul_respects ha.1 hb.2) (R.mul_respects ha.2 hb.1)⟩
  | conj a =>
    have ha := parts_toR l a
    ⟨ha.1, R.neg_respects ha.2⟩

/-- **Identities transfer**: two rational identities (real and imaginary parts) give a complex
identity. -/
theorem eqv (l : List C) {e1 e2 : CE}
    (hre : ∀ v : Nat → Q, Q.Eqv ((reE e1).ev v) ((reE e2).ev v))
    (him : ∀ v : Nat → Q, Q.Eqv ((imE e1).ev v) ((imE e2).ev v)) :
    C.Eqv (e1.toC l) (e2.toC l) :=
  ⟨R.eqv_trans (parts_toR l e1).1 (R.eqv_trans (RE.eqv (flat l) hre) (R.eqv_symm (parts_toR l e2).1)),
   R.eqv_trans (parts_toR l e1).2 (R.eqv_trans (RE.eqv (flat l) him) (R.eqv_symm (parts_toR l e2).2))⟩

end CE

/-- One part of a complex identity: unfold the part readings (definitionally) and `pring`. -/
macro "cpart" : tactic => `(tactic| (dsimp only [CE.reE, CE.imE, CE.parts, RE.ev]; pring))

namespace C

open CE (var)

/-! ### The commutative ring laws, each two transferred `pring`s -/

theorem add_comm (a b : C) : Eqv (a + b) (b + a) :=
  CE.eqv [a, b] (e1 := .add (var 0) (var 1)) (e2 := .add (var 1) (var 0)) (fun _ => by cpart) (fun _ => by cpart)

theorem add_assoc (a b c : C) : Eqv (a + b + c) (a + (b + c)) :=
  CE.eqv [a, b, c] (e1 := .add (.add (var 0) (var 1)) (var 2)) (e2 := .add (var 0) (.add (var 1) (var 2)))
    (fun _ => by cpart) (fun _ => by cpart)

theorem add_zero (a : C) : Eqv (a + zero) a :=
  CE.eqv [a] (e1 := .add (var 0) (.ofQ 0)) (e2 := var 0) (fun _ => by cpart) (fun _ => by cpart)

theorem add_neg (a : C) : Eqv (a + -a) zero :=
  CE.eqv [a] (e1 := .add (var 0) (.neg (var 0))) (e2 := .ofQ 0) (fun _ => by cpart) (fun _ => by cpart)

theorem mul_comm (a b : C) : Eqv (a * b) (b * a) :=
  CE.eqv [a, b] (e1 := .mul (var 0) (var 1)) (e2 := .mul (var 1) (var 0)) (fun _ => by cpart) (fun _ => by cpart)

theorem mul_assoc (a b c : C) : Eqv (a * b * c) (a * (b * c)) :=
  CE.eqv [a, b, c] (e1 := .mul (.mul (var 0) (var 1)) (var 2)) (e2 := .mul (var 0) (.mul (var 1) (var 2)))
    (fun _ => by cpart) (fun _ => by cpart)

theorem mul_one (a : C) : Eqv (a * one) a :=
  CE.eqv [a] (e1 := .mul (var 0) (.ofQ 1)) (e2 := var 0) (fun _ => by cpart) (fun _ => by cpart)

theorem mul_add (a b c : C) : Eqv (a * (b + c)) (a * b + a * c) :=
  CE.eqv [a, b, c] (e1 := .mul (var 0) (.add (var 1) (var 2)))
    (e2 := .add (.mul (var 0) (var 1)) (.mul (var 0) (var 2))) (fun _ => by cpart) (fun _ => by cpart)

/-- **`i² = −1`.** -/
theorem I_mul_I : Eqv (I * I) (-one) :=
  CE.eqv [] (e1 := .mul .I .I) (e2 := .neg (.ofQ 1)) (fun _ => by cpart) (fun _ => by cpart)

/-- Every complex number is `re + i·im`. -/
theorem re_add_I_im (z : C) : Eqv z (ofR z.re + I * ofR z.im) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .var 0) (e2 := .add (.var 0) (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.const 1) (.const 0)))))
      (fun _ => by pring),
   RE.eqv [z.re, z.im] (e1 := .var 1) (e2 := .add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 1))))
      (fun _ => by pring)⟩

/-- `conj` is a ring map. -/
theorem conj_add (a b : C) : Eqv (conj (a + b)) (conj a + conj b) :=
  CE.eqv [a, b] (e1 := .conj (.add (var 0) (var 1))) (e2 := .add (.conj (var 0)) (.conj (var 1)))
    (fun _ => by cpart) (fun _ => by cpart)

theorem conj_mul (a b : C) : Eqv (conj (a * b)) (conj a * conj b) :=
  CE.eqv [a, b] (e1 := .conj (.mul (var 0) (var 1))) (e2 := .mul (.conj (var 0)) (.conj (var 1)))
    (fun _ => by cpart) (fun _ => by cpart)

theorem conj_conj (a : C) : Eqv (conj (conj a)) a :=
  CE.eqv [a] (e1 := .conj (.conj (var 0))) (e2 := var 0) (fun _ => by cpart) (fun _ => by cpart)

/-- **`z · conj z = |z|²`.** -/
theorem mul_conj (z : C) : Eqv (z * conj z) (ofR (normSq z)) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.neg (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (fun _ => by pring),
   RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0))) (e2 := .const 0)
      (fun _ => by pring)⟩

/-- `|zw|² = |z|²|w|²`. -/
theorem normSq_mul (z w : C) : R.Eqv (normSq (z * w)) (normSq z * normSq w) :=
  RE.eqv [z.re, z.im, w.re, w.im]
    (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) (fun _ => by pring)

/-! ### Apartness from zero and the reciprocal -/

/-- **`z # 0` as data**: a lower bound `1/(c+1)` for `|z|²` from an index on. -/
abbrev CApart (z : C) : Type := R.PosBound (normSq z)

/-- **The reciprocal** `z⁻¹ = conj z · (1/|z|²)`, given the evidence that `z` is apart from `0`. -/
def inv (z : C) (h : CApart z) : C := conj z * ofR (R.inv (normSq z) h)

/-- `z · (w · ofR r) = (z · w) · ofR r` with the real factor taken out. -/
theorem mul_ofR_assoc (z w : C) (r : R) : Eqv (z * (w * ofR r)) (ofR r * (z * w)) :=
  CE.eqv [z, w, ofR r] (e1 := .mul (var 0) (.mul (var 1) (var 2))) (e2 := .mul (var 2) (.mul (var 0) (var 1)))
    (fun _ => by cpart) (fun _ => by cpart)

/-- `ofR a · ofR b = ofR (a · b)`. -/
theorem ofR_mul (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) (fun _ => by pring),
   RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
      (fun _ => by pring)⟩

/-- **`z · z⁻¹ = 1`.** -/
theorem mul_inv (z : C) (h : CApart z) : Eqv (z * inv z h) one :=
  eqv_trans (mul_ofR_assoc z (conj z) _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_conj z))
      (eqv_trans (ofR_mul _ _)
        (ofR_respects (R.eqv_trans (R.mul_comm _ _) (R.mul_inv (normSq z) h)))))

/-- `i` is apart from `0`: `|i|² = 1 ≥ 1/2` from the start. -/
def I_apart : CApart I where
  K := 0
  c := 1
  bound _ _ := show Q.Le (invSucc 1) ((0 : Q) * 0 + 1 * 1) from by decide

end C

end TDLean.PureReal
