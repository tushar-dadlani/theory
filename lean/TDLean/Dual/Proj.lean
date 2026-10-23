/-
  TDLean.Dual.Proj -- **Direction 4: the boundaries as additive zero and its dual**.

  The completed positive half-line `[0, ∞]` in **projective coordinates**: a point is a pair `(a, b)` read as
  `a/b`, compared by `a d = b c` (`PEq`). Over any commutative semiring every operation is a polynomial:
    `(a,b) ⊕ (c,d) = (ad + bc, bd)`   addition (series)
    `(a,b) ⊞ (c,d) = (ac, ad + bc)`   parallel addition (`xy/(x+y)`)
    `(a,b) · (c,d) = (ac, bd)`        multiplication
    `D (a,b) = (b,a)`                 inversion
  with `z = (0,1)`, `ω = (1,0)`. Nothing is defined by cases, so the following are **derived**:
  * `zero_add`: **`z` is an additive identity**; `add_om`: `ω` absorbs `⊕`; `om_par`: `ω` is the identity of `⊞`;
    `par_z`: `z` absorbs `⊞`; `mul_z`, `mul_om`; `distrib`.
  * **Duality** `D_add`: `D (p ⊕ q) = D p ⊞ D q` — inversion exchanges addition and parallel addition, and with
    them the roles of `z` and `ω` (`D_z`, `D_om`, `D_mul`).
  Over `ℕ` (the projective line over `ℕ` is `ℚ≥0 ∪ {∞}`):
  * **Exactly three indeterminate forms** (`add_degen_iff`, `par_degen_iff`, `mul_degen_iff`): `p ⊕ q` is the
    degenerate pair `(0,0)` iff both are `ω`; `p ⊞ q` iff both are `z`; `p · q` iff `{p, q} = {z, ω}` (`0·∞`).
  * **Uniqueness** (`zero_unique`, `absorb_unique`): an `e` with `e ⊕ 1 = 1` is `z`; an `e` with `e ⊕ 1 = e` is `ω`.
    So `z` is *the* additive zero and `ω` *the* additive infinity, not by naming.
  * The orbit `2ᵏ` (`fwd`, `bwd`, `D_fwd`), and the chart `t = a/(a+b)` into the segment of `Dual.Segment`
    (`chart_z`, `chart_om`, `chart_D`, `chart_fwd`, `chart_bwd`): the boundary points of the algebra are the limits
    `2⁻ⁿ → z`, `2ⁿ → ω` of the segment model.
  Over the Bishop reals: `zero_addR`, `D_addR`, `zero_uniqueR` — the same facts for pairs of constructive reals.
-/
import TDLean.Dual.Segment
import TDLean.Constructive.RAlg
import Mathlib.Tactic.Ring

namespace TDLean.Dual

/-- A point of the projective half-line: `a/b`. -/
structure PL (α : Type) where
  a : α
  b : α

namespace PL

section Generic

variable {α : Type} [CommSemiring α]

theorem ext' {p q : PL α} (h1 : p.a = q.a) (h2 : p.b = q.b) : p = q := by
  cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl

def z : PL α := ⟨0, 1⟩
def om : PL α := ⟨1, 0⟩
def one : PL α := ⟨1, 1⟩

def add (p q : PL α) : PL α := ⟨p.a * q.b + p.b * q.a, p.b * q.b⟩
def par (p q : PL α) : PL α := ⟨p.a * q.a, p.a * q.b + p.b * q.a⟩
def mul (p q : PL α) : PL α := ⟨p.a * q.a, p.b * q.b⟩
def D (p : PL α) : PL α := ⟨p.b, p.a⟩

/-- Projective equality `a/b = c/d`. -/
def PEq (p q : PL α) : Prop := p.a * q.b = p.b * q.a

theorem zero_add (p : PL α) : add z p = p := ext' (by simp [add, z]) (by simp [add, z])
theorem add_comm (p q : PL α) : add p q = add q p := ext' (by simp only [add]; try ring) (by simp only [add]; try ring)
theorem add_assoc (p q r : PL α) : add (add p q) r = add p (add q r) :=
  ext' (by simp only [add]; try ring) (by simp only [add]; try ring)
theorem add_om (p : PL α) : PEq (add om p) om := by simp [PEq, add, om]

theorem om_par (p : PL α) : par om p = p := ext' (by simp [par, om]) (by simp [par, om])
theorem par_comm (p q : PL α) : par p q = par q p := ext' (by simp only [par]; try ring) (by simp only [par]; try ring)
theorem par_z (p : PL α) : PEq (par z p) z := by simp [PEq, par, z]

theorem one_mul (p : PL α) : mul one p = p := ext' (by simp [mul, one]) (by simp [mul, one])
theorem mul_z (p : PL α) : PEq (mul z p) z := by simp [PEq, mul, z]
theorem mul_om (p : PL α) : PEq (mul om p) om := by simp [PEq, mul, om]

/-- Multiplication distributes over addition (projectively). -/
theorem distrib (r p q : PL α) : PEq (mul r (add p q)) (add (mul r p) (mul r q)) := by
  simp only [PEq, mul, add]; ring

theorem D_invol (p : PL α) : D (D p) = p := rfl
theorem D_z : D (z : PL α) = om := rfl
theorem D_om : D (om : PL α) = z := rfl

/-- **Inversion exchanges addition and parallel addition.** -/
theorem D_add (p q : PL α) : D (add p q) = par (D p) (D q) := ext' (by simp only [D, add, par]; try ring)
  (by simp only [D, add, par]; try ring)

theorem D_par (p q : PL α) : D (par p q) = add (D p) (D q) := ext' (by simp only [D, add, par]; try ring)
  (by simp only [D, add, par]; try ring)

theorem D_mul (p q : PL α) : D (mul p q) = mul (D p) (D q) := rfl

end Generic

/-! ### Over `ℕ`: `ℚ≥0 ∪ {∞}` -/

/-- A genuine point: not the pair `(0,0)`. -/
def Nondeg (p : PL Nat) : Prop := 0 < p.a + p.b

theorem mul_zero_left {x y : Nat} (h : x * y = 0) (hx : 0 < x) : y = 0 := by
  cases Nat.mul_eq_zero.mp h with
  | inl h' => omega
  | inr h' => exact h'

/-- **`p ⊕ q` is degenerate iff both are `ω`.** -/
theorem add_degen_iff {p q : PL Nat} (hp : Nondeg p) (hq : Nondeg q) :
    ((add p q).a = 0 ∧ (add p q).b = 0) ↔ (p.b = 0 ∧ q.b = 0) := by
  unfold Nondeg at hp hq
  constructor
  · intro ⟨h1, h2⟩
    simp only [add] at h1 h2
    have e1 : p.a * q.b = 0 := by omega
    have e2 : p.b * q.a = 0 := by omega
    cases Nat.mul_eq_zero.mp h2 with
    | inl hb => exact ⟨hb, mul_zero_left e1 (by omega)⟩
    | inr hd => exact ⟨mul_zero_left (by rw [Nat.mul_comm]; exact e2) (by omega), hd⟩
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> simp only [add, h1, h2, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]

/-- **`p ⊞ q` is degenerate iff both are `z`.** -/
theorem par_degen_iff {p q : PL Nat} (hp : Nondeg p) (hq : Nondeg q) :
    ((par p q).a = 0 ∧ (par p q).b = 0) ↔ (p.a = 0 ∧ q.a = 0) := by
  have h := add_degen_iff (p := D p) (q := D q) (show 0 < p.b + p.a by unfold Nondeg at hp; omega)
    (show 0 < q.b + q.a by unfold Nondeg at hq; omega)
  rw [← D_par] at h
  exact ⟨fun ⟨h1, h2⟩ => h.mp ⟨h2, h1⟩, fun hh => ⟨(h.mpr hh).2, (h.mpr hh).1⟩⟩

/-- **`p · q` is degenerate iff it is `z · ω` or `ω · z`** (the form `0 · ∞`). -/
theorem mul_degen_iff {p q : PL Nat} (hp : Nondeg p) (hq : Nondeg q) :
    ((mul p q).a = 0 ∧ (mul p q).b = 0) ↔ ((p.a = 0 ∧ q.b = 0) ∨ (p.b = 0 ∧ q.a = 0)) := by
  unfold Nondeg at hp hq
  constructor
  · intro ⟨h1, h2⟩
    simp only [mul] at h1 h2
    cases Nat.mul_eq_zero.mp h1 with
    | inl ha =>
      exact .inl ⟨ha, mul_zero_left h2 (by omega)⟩
    | inr hc =>
      exact .inr ⟨mul_zero_left (by rw [Nat.mul_comm]; exact h2) (by omega), hc⟩
  · intro h
    simp only [mul]
    cases h with
    | inl h => rw [h.1, h.2]; exact ⟨Nat.zero_mul _, Nat.mul_zero _⟩
    | inr h => rw [h.1, h.2]; exact ⟨Nat.mul_zero _, Nat.zero_mul _⟩

/-- **The additive zero is unique**: `e ⊕ 1 = 1` forces `e = z`. -/
theorem zero_unique {e : PL Nat} (h : PEq (add e one) one) : e.a = 0 := by
  simp only [PEq, add, one, Nat.mul_one] at h; omega

theorem zero_unique' {e : PL Nat} (he : Nondeg e) (h : PEq (add e one) one) : PEq e z := by
  have := zero_unique h
  unfold Nondeg at he
  simp only [PEq, z, this]; omega

/-- **The additive infinity is unique**: `e ⊕ 1 = e` forces `e = ω`. -/
theorem absorb_unique {e : PL Nat} (h : PEq (add e one) e) : e.b = 0 := by
  simp only [PEq, add, one, Nat.mul_one] at h
  have h2 : e.b * e.b = 0 := by
    have : e.a * e.b + e.b * e.b = e.b * e.a := by rw [← Nat.add_mul]; exact h
    rw [Nat.mul_comm e.b e.a] at this; omega
  cases Nat.mul_eq_zero.mp h2 with
  | inl h3 => exact h3
  | inr h3 => exact h3

/-- **The identity of `⊞` is unique**: `e ⊞ 1 = 1` forces `e = ω`. -/
theorem par_one_unique {e : PL Nat} (h : PEq (par e one) one) : e.b = 0 := by
  simp only [PEq, par, one, Nat.mul_one] at h; omega

/-! ### The orbit of `2` and the chart -/

def fwd (n : Nat) : PL Nat := ⟨2 ^ n, 1⟩
def bwd (n : Nat) : PL Nat := ⟨1, 2 ^ n⟩

theorem D_fwd (n : Nat) : D (fwd n) = bwd n := rfl
theorem fwd_mul (m n : Nat) : mul (fwd m) (fwd n) = fwd (m + n) := by
  simp only [mul, fwd, Nat.pow_add, Nat.mul_one]

open TDLean.Constructive

/-- The chart `t = a/(a+b)` into the segment. -/
def chart (p : PL Nat) (h : Nondeg p) : Q := ⟨(p.a : Int), p.a + p.b, h⟩

theorem chart_z : Q.Eqv (chart z (show (0 : Nat) < 0 + 1 by decide)) 0 := by decide
theorem chart_om : Q.Eqv (chart om (show (0 : Nat) < 1 + 0 by decide)) 1 := by decide

theorem chart_respects {p q : PL Nat} (hp : Nondeg p) (hq : Nondeg q) (h : PEq p q) :
    Q.Eqv (chart p hp) (chart q hq) := by
  unfold Q.Eqv chart PEq at *; simp only
  have : ((p.a * q.b : Nat) : Int) = ((p.b * q.a : Nat) : Int) := congrArg _ h
  push_cast at this ⊢
  have e1 : (p.a : Int) * ((q.a : Int) + q.b) = p.a * q.a + p.a * q.b := by ring
  have e2 : (q.a : Int) * ((p.a : Int) + p.b) = p.a * q.a + p.b * q.a := by ring
  rw [e1, e2, this]

/-- The chart turns inversion into the reflection `1 − t`. -/
theorem chart_D (p : PL Nat) (h : Nondeg p) :
    Q.Eqv (chart (D p) (show 0 < p.b + p.a by unfold Nondeg at h; omega)) (Dual.D (chart p h)) := by
  unfold Q.Eqv chart Dual.D D; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, one_num, one_den]; push_cast; ring

theorem chart_fwd (n : Nat) : Q.Eqv (chart (fwd n) (Nat.succ_pos (2 ^ n))) (fwdP n) := by
  have := Nat.one_le_two_pow (n := n)
  unfold Q.Eqv chart fwd fwdP seg; simp only
  rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega, show 2 ^ n - 1 + 0 + 2 = 2 ^ n + 1 by omega]

theorem chart_bwd (n : Nat) : Q.Eqv (chart (bwd n) (show 0 < 1 + 2 ^ n by rw [Nat.add_comm]; exact Nat.succ_pos _)) (bwdP n) := by
  have := Nat.one_le_two_pow (n := n)
  unfold Q.Eqv chart bwd bwdP seg; simp only
  rw [show 0 + (2 ^ n - 1) + 2 = 1 + 2 ^ n by omega]

end PL

/-! ### Over the Bishop reals -/

namespace PLR

open TDLean.Constructive Q

/-- Ring normalisation of a reflected identity. -/
macro "qrd" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try (push_cast; ring)))

/-- A point of `[0, ∞]` with Bishop-real coordinates. -/
abbrev P := PL R

def z : P := ⟨R.ofQ 0, R.ofQ 1⟩
def om : P := ⟨R.ofQ 1, R.ofQ 0⟩
def one : P := ⟨R.ofQ 1, R.ofQ 1⟩
def add (p q : P) : P := ⟨p.a * q.b + p.b * q.a, p.b * q.b⟩
def par (p q : P) : P := ⟨p.a * q.a, p.a * q.b + p.b * q.a⟩
def D (p : P) : P := ⟨p.b, p.a⟩
def PEq (p q : P) : Prop := R.Eqv (p.a * q.b) (p.b * q.a)
def Eqv (p q : P) : Prop := R.Eqv p.a q.a ∧ R.Eqv p.b q.b

/-- **`z` is an additive identity** for Bishop-real points. -/
theorem zero_addR (p : P) : Eqv (add z p) p :=
  ⟨RE.eqv [p.a, p.b] (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (e2 := .var 0)
      fun v => by qrd,
   RE.eqv [p.b] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrd⟩

/-- **`ω` absorbs addition** (projectively). -/
theorem add_omR (p : P) : PEq (add om p) om :=
  RE.eqv [p.a, p.b] (e1 := .mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0))
    (e2 := .mul (.mul (.const 0) (.var 1)) (.const 1)) fun v => by qrd

/-- **`ω` is the identity of parallel addition.** -/
theorem om_parR (p : P) : Eqv (par om p) p :=
  ⟨RE.eqv [p.a] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrd,
   RE.eqv [p.a, p.b] (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .var 1)
      fun v => by qrd⟩

/-- **Inversion exchanges `⊕` and `⊞`.** -/
theorem D_addR (p q : P) : Eqv (D (add p q)) (par (D p) (D q)) :=
  ⟨R.eqv_refl _, RE.eqv [p.a, p.b, q.a, q.b]
    (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) fun v => by qrd⟩

/-- **Uniqueness of the zero**: `e ⊕ 1 = 1` forces `e.a = 0`, i.e. `e = z` (when `e.b` is apart from `0`). -/
theorem zero_uniqueR {e : P} (h : PEq (add e one) one) : R.Eqv e.a (R.ofQ 0) := by
  have h1 : R.Eqv e.a ((e.a * R.ofQ 1 + e.b * R.ofQ 1) * R.ofQ 1 + -((e.b * R.ofQ 1) * R.ofQ 1)) :=
    RE.eqv [e.a, e.b] (e1 := .var 0)
      (e2 := .add (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 1))) (.const 1))
        (.neg (.mul (.mul (.var 1) (.const 1)) (.const 1)))) fun v => by qrd
  refine R.eqv_trans h1 (R.eqv_trans (R.add_respects h (R.eqv_refl _)) ?_)
  exact RE.eqv [e.b] (e1 := .add (.mul (.mul (.var 0) (.const 1)) (.const 1)) (.neg (.mul (.mul (.var 0) (.const 1)) (.const 1))))
    (e2 := .const 0) fun v => by qrd

end PLR

end TDLean.Dual
