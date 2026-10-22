/-
  TDLean.Factor.PureRat -- **the positive rationals as graphs, with no axioms at all**
  (no `Classical.choice`, no `propext`, no `Quot.sound`; no `Int`, no `Rat`).

  * `ZVec`: a `ℤ`-exponent graph as a pair `(pos, neg)` of `ℕ`-vectors, read `pos / neg`
    (the Grothendieck construction, so no integers are needed);
  * `ZEqv`: `a⁺ + b⁻ = b⁺ + a⁻` pointwise, an equivalence, **decidable** (`decZEqv`);
  * `zmul`, `zone`: a commutative monoid up to `ZEqv`; **`reflect`** swaps the pair:
    an involution, multiplicative, and an inverse (`zmul_reflect`): a group;
  * `embed`: `ℕ`-graphs sit inside, injectively, preserving and reflecting extension;
  * `ZExtends` (decidable): **reflection reverses extension** (`reflect_reverses`) and does not
    preserve it (`reflect_not_monotone`);
  * `reduce`: cancel common exponents; `reduce g ≈ g`, its supports are disjoint, and
    **`g ≈ h ↔ canon g = canon h`** (literal equality of canonical forms, `zeqv_iff_canon`);
  * `evalQ g = (num, den)`: **coprime** (`evalQ_coprime`), cross-multiplication is `ZEqv`
    (`zeqv_iff_cross`), multiplication is fraction multiplication (`evalQ_mul`), reflection swaps
    numerator and denominator (`evalQ_reflect`);
  * `ofFrac n d`: the graph of `n/d`; **`evalQ (ofFrac n d) = (n, d)` for coprime `n, d`**
    (`evalQ_ofFrac`) and `ofFrac` of `evalQ g` is `g` (`ofFrac_evalQ`): graphs are the reduced
    positive fractions, both ways as data.

  Guards: `TDLean/Audit/FactorWave14.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.Factor.PureUnique

namespace TDLean.Factor.Pure

open TDLean.Factor.EuclidLoop

/-! ### Arithmetic -/

theorem add_right_comm' (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

theorem add_add_add_comm' (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

theorem sub_eq_zero_of_le' : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => Nat.zero_sub b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ]; exact sub_eq_zero_of_le' (Nat.le_of_succ_le_succ h)

theorem add_sub_add_right' (x y : Nat) : ∀ k, (x + k) - (y + k) = x - y
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.succ_sub_succ]; exact add_sub_add_right' x y k

/-- `a + d = c + b ⇒ a - b = c - d`. -/
theorem sub_eq_sub {a b c d : Nat} (h : a + d = c + b) : a - b = c - d := by
  rw [← add_sub_add_right' a b d, h, Nat.add_comm b d, add_sub_add_right']

/-- `(a - b) + b = (b - a) + a` (both are `max a b`). -/
theorem sub_add_sym (a b : Nat) : a - b + b = b - a + a := by
  cases Nat.lt_or_ge a b with
  | inl h =>
    rw [sub_eq_zero_of_le' (Nat.le_of_lt h), Nat.zero_add, Nat.add_comm]
    exact (add_sub_of_le' (Nat.le_of_lt h)).symm
  | inr h =>
    rw [sub_eq_zero_of_le' h, Nat.zero_add, Nat.add_comm]
    exact add_sub_of_le' h

/-! ### `ℤ`-exponent graphs -/

/-- **A `ℤ`-exponent graph**: `pos / neg`. -/
structure ZVec where
  pos : Vec
  neg : Vec

/-- **Equality of `ℤ`-graphs**: `a⁺ + b⁻ = b⁺ + a⁻` at every prime. -/
def ZEqv (g h : ZVec) : Prop := ∀ i, get g.pos i + get h.neg i = get h.pos i + get g.neg i

theorem zeqv_refl (g : ZVec) : ZEqv g g := fun _ => rfl

theorem zeqv_symm {g h : ZVec} (e : ZEqv g h) : ZEqv h g := fun i => (e i).symm

theorem perm4 (a b c d : Nat) : a + b + (c + d) = a + d + (c + b) := by
  rw [add_add_add_comm', add_add_add_comm' a d c b, Nat.add_comm b d]

theorem zeqv_trans {f g h : ZVec} (e1 : ZEqv f g) (e2 : ZEqv g h) : ZEqv f h := fun i => by
  have s : get f.pos i + get h.neg i + (get g.pos i + get g.neg i) =
      get h.pos i + get f.neg i + (get g.pos i + get g.neg i) := by
    rw [perm4, e1 i, e2 i, perm4, Nat.add_comm (get g.pos i + get g.neg i)]
  rw [Nat.add_comm _ (get g.pos i + get g.neg i), Nat.add_comm _ (get g.pos i + get g.neg i)] at s
  exact add_left_cancel' s

/-- `ZEqv` is equality of two `ℕ`-graphs: `a⁺·b⁻ ≈ b⁺·a⁻`. -/
theorem zeqv_iff_eqv (g h : ZVec) : ZEqv g h ↔ Eqv (mul g.pos h.neg) (mul h.pos g.neg) :=
  ⟨fun e i => by rw [get_mul, get_mul]; exact e i, fun e i => by have := e i; rw [get_mul, get_mul] at this; exact this⟩

/-- **Equality of `ℤ`-graphs is decidable.** -/
def decZEqv (g h : ZVec) : Decidable (ZEqv g h) :=
  match decEqv (mul g.pos h.neg) (mul h.pos g.neg) with
  | isTrue e => isTrue ((zeqv_iff_eqv g h).mpr e)
  | isFalse e => isFalse fun e' => e ((zeqv_iff_eqv g h).mp e')

/-! ### The group -/

def zmul (g h : ZVec) : ZVec := ⟨mul g.pos h.pos, mul g.neg h.neg⟩
def zone : ZVec := ⟨[], []⟩
/-- **Reflection** `g ↦ g⁻¹`: swap numerator and denominator. -/
def reflect (g : ZVec) : ZVec := ⟨g.neg, g.pos⟩

theorem zmul_respects {g g' h h' : ZVec} (e1 : ZEqv g g') (e2 : ZEqv h h') :
    ZEqv (zmul g h) (zmul g' h') := fun i => by
  show get (mul g.pos h.pos) i + get (mul g'.neg h'.neg) i = get (mul g'.pos h'.pos) i + get (mul g.neg h.neg) i
  rw [get_mul, get_mul, get_mul, get_mul, add_add_add_comm', e1 i, e2 i, add_add_add_comm']

theorem zmul_comm (g h : ZVec) : ZEqv (zmul g h) (zmul h g) := fun i => by
  show get (mul g.pos h.pos) i + get (mul h.neg g.neg) i = get (mul h.pos g.pos) i + get (mul g.neg h.neg) i
  rw [get_mul, get_mul, get_mul, get_mul, Nat.add_comm (get g.pos i), Nat.add_comm (get h.neg i)]

theorem zmul_assoc (f g h : ZVec) : ZEqv (zmul (zmul f g) h) (zmul f (zmul g h)) := fun i => by
  show get (mul (mul f.pos g.pos) h.pos) i + get (mul f.neg (mul g.neg h.neg)) i =
    get (mul f.pos (mul g.pos h.pos)) i + get (mul (mul f.neg g.neg) h.neg) i
  rw [get_mul, get_mul, get_mul, get_mul, get_mul, get_mul, get_mul, get_mul, Nat.add_assoc (get f.pos i),
    Nat.add_assoc (get f.neg i)]

theorem zone_mul (g : ZVec) : ZEqv (zmul zone g) g := fun i => by
  show get (mul [] g.pos) i + get g.neg i = get g.pos i + get (mul [] g.neg) i
  rfl

theorem reflect_reflect (g : ZVec) : reflect (reflect g) = g := rfl
theorem reflect_mul (g h : ZVec) : reflect (zmul g h) = zmul (reflect g) (reflect h) := rfl
theorem reflect_one : reflect zone = zone := rfl

theorem reflect_respects {g h : ZVec} (e : ZEqv g h) : ZEqv (reflect g) (reflect h) := fun i => by
  show get g.neg i + get h.pos i = get h.neg i + get g.pos i
  rw [Nat.add_comm, ← e i, Nat.add_comm]

/-- **Reflection is the inverse**: `g · g⁻¹ ≈ 1`. -/
theorem zmul_reflect (g : ZVec) : ZEqv (zmul g (reflect g)) zone := fun i => by
  show get (mul g.pos g.neg) i + get [] i = get [] i + get (mul g.neg g.pos) i
  rw [get_mul, get_mul, get_nil, Nat.add_zero, Nat.zero_add, Nat.add_comm]

/-! ### `ℕ`-graphs inside, and extension -/

def embed (v : Vec) : ZVec := ⟨v, []⟩

theorem embed_mul (v w : Vec) : ZEqv (embed (mul v w)) (zmul (embed v) (embed w)) := fun i => by
  show get (mul v w) i + get (mul [] []) i = get (mul v w) i + get [] i
  rfl

theorem embed_injective {v w : Vec} (e : ZEqv (embed v) (embed w)) : Eqv v w := fun i => e i

/-- `g` extends to `h`: `h = g·d` with `d` an `ℕ`-graph. -/
def ZExtends (g h : ZVec) : Prop := ∀ i, get g.pos i + get h.neg i ≤ get h.pos i + get g.neg i

theorem zextends_iff (g h : ZVec) : ZExtends g h ↔ Extends (mul g.pos h.neg) (mul h.pos g.neg) :=
  ⟨fun e i => by rw [get_mul, get_mul]; exact e i, fun e i => by have := e i; rw [get_mul, get_mul] at this; exact this⟩

def decZExtends (g h : ZVec) : Decidable (ZExtends g h) :=
  match decExtends (mul g.pos h.neg) (mul h.pos g.neg) with
  | isTrue e => isTrue ((zextends_iff g h).mpr e)
  | isFalse e => isFalse fun e' => e ((zextends_iff g h).mp e')

theorem embed_extends_iff (v w : Vec) : ZExtends (embed v) (embed w) ↔ Extends v w :=
  ⟨fun e i => e i, fun e i => e i⟩

/-- **Reflection reverses extension.** -/
theorem reflect_reverses {g h : ZVec} (e : ZExtends g h) : ZExtends (reflect h) (reflect g) := fun i => by
  show get h.neg i + get g.pos i ≤ get g.neg i + get h.pos i
  rw [Nat.add_comm, Nat.add_comm (get g.neg i)]
  exact e i

/-- **…and does not preserve it**: `1` extends to `2`, but `1` does not extend to `1/2`. -/
theorem reflect_not_monotone : ZExtends zone (embed [1]) ∧ ¬ ZExtends (reflect zone) (reflect (embed [1])) :=
  ⟨fun i => by cases i <;> exact Nat.zero_le _, fun e => absurd (e 0) (Nat.not_succ_le_zero 0)⟩

/-! ### Reduced forms: one canonical pair per class -/

/-- **Reduce**: cancel common exponents. -/
def reduce (g : ZVec) : ZVec := ⟨sub g.pos g.neg, sub g.neg g.pos⟩

theorem reduce_zeqv (g : ZVec) : ZEqv (reduce g) g := fun i => by
  show get (sub g.pos g.neg) i + get g.neg i = get g.pos i + get (sub g.neg g.pos) i
  rw [get_sub, get_sub, sub_add_sym, Nat.add_comm]

/-- The supports of a reduced graph are disjoint. -/
theorem reduce_disjoint (g : ZVec) (i : Nat) :
    get (reduce g).pos i = 0 ∨ get (reduce g).neg i = 0 := by
  show get (sub g.pos g.neg) i = 0 ∨ get (sub g.neg g.pos) i = 0
  rw [get_sub, get_sub]
  cases Nat.lt_or_ge (get g.pos i) (get g.neg i) with
  | inl h => exact .inl (sub_eq_zero_of_le' (Nat.le_of_lt h))
  | inr h => exact .inr (sub_eq_zero_of_le' h)

theorem reduce_respects {g h : ZVec} (e : ZEqv g h) : Eqv (reduce g).pos (reduce h).pos ∧ Eqv (reduce g).neg (reduce h).neg :=
  ⟨fun i => by
    show get (sub g.pos g.neg) i = get (sub h.pos h.neg) i
    rw [get_sub, get_sub]; exact sub_eq_sub (e i),
   fun i => by
    show get (sub g.neg g.pos) i = get (sub h.neg h.pos) i
    rw [get_sub, get_sub]
    exact sub_eq_sub (by rw [Nat.add_comm, ← e i, Nat.add_comm])⟩

/-- **The canonical form**: reduced, trailing zeros dropped. -/
def canon (g : ZVec) : Vec × Vec := (norm (reduce g).pos, norm (reduce g).neg)

/-- **`ZEqv` is literal equality of canonical forms.** -/
theorem zeqv_iff_canon (g h : ZVec) : ZEqv g h ↔ canon g = canon h := by
  constructor
  · intro e
    have r := reduce_respects e
    show (norm (reduce g).pos, norm (reduce g).neg) = (norm (reduce h).pos, norm (reduce h).neg)
    rw [norm_eq_of_eqv r.1, norm_eq_of_eqv r.2]
  · intro e
    have e1 : norm (reduce g).pos = norm (reduce h).pos := congrArg Prod.fst e
    have e2 : norm (reduce g).neg = norm (reduce h).neg := congrArg Prod.snd e
    have p := eqv_of_norm_eq e1
    have n := eqv_of_norm_eq e2
    refine zeqv_trans (zeqv_symm (reduce_zeqv g)) (zeqv_trans ?_ (reduce_zeqv h))
    intro i
    rw [p i, n i]

/-! ### Values: reduced fractions -/

/-- **The fraction of a graph**, reduced. -/
def evalQ (g : ZVec) : Nat × Nat := (eval (reduce g).pos, eval (reduce g).neg)

/-- No prime divides both. -/
def Coprime (a b : Nat) : Prop := ∀ p, IsPrime p → p ∣ a → p ∣ b → False

theorem dvd_eval_get {v : Vec} {p : Nat} (hp : IsPrime p) (h : p ∣ eval v) : 1 ≤ get v (primeIdx p) := by
  have e : eval (single (primeIdx p) 1) = p := by rw [eval_single, primeIdx_spec hp]
  have h' : eval (single (primeIdx p) 1) ∣ eval v := by rw [e]; exact h
  have := (extends_iff_dvd (single (primeIdx p) 1) v).mpr h' (primeIdx p)
  rw [get_single_self] at this
  exact this

theorem get_dvd_eval {v : Vec} {i : Nat} (h : 1 ≤ get v i) : nthPrime i ∣ eval v := by
  rw [← eval_single]
  refine (extends_iff_dvd _ _).mp fun j => ?_
  cases Nat.decEq j i with
  | isTrue e => rw [e, get_single_self]; exact h
  | isFalse ne => rw [get_single_ne 1 ne]; exact Nat.zero_le _

theorem coprime_of_disjoint {a b : Vec} (h : ∀ i, get a i = 0 ∨ get b i = 0) : Coprime (eval a) (eval b) :=
  fun p hp ha hb =>
    match h (primeIdx p) with
    | .inl e => absurd (dvd_eval_get hp ha) (by rw [e]; exact Nat.not_succ_le_zero 0)
    | .inr e => absurd (dvd_eval_get hp hb) (by rw [e]; exact Nat.not_succ_le_zero 0)

/-- **The fraction is reduced.** -/
theorem evalQ_coprime (g : ZVec) : Coprime (evalQ g).1 (evalQ g).2 :=
  coprime_of_disjoint (reduce_disjoint g)

/-- **Cross-multiplication is graph equality**: `a⁺/a⁻ = b⁺/b⁻ ↔ a⁺·b⁻ = b⁺·a⁻`. -/
theorem zeqv_iff_cross (g h : ZVec) :
    ZEqv g h ↔ eval g.pos * eval h.neg = eval h.pos * eval g.neg := by
  constructor
  · intro e
    have c := eval_respects ((zeqv_iff_eqv g h).mp e)
    rw [eval_mul, eval_mul] at c
    exact c
  · intro c
    refine (zeqv_iff_eqv g h).mpr (eval_injective ?_)
    rw [eval_mul, eval_mul]
    exact c

/-- Equal graphs, literally equal reduced fractions. -/
theorem evalQ_respects {g h : ZVec} (e : ZEqv g h) : evalQ g = evalQ h := by
  have r := reduce_respects e
  show (eval (reduce g).pos, eval (reduce g).neg) = (eval (reduce h).pos, eval (reduce h).neg)
  rw [eval_respects r.1, eval_respects r.2]

/-- The reduced fraction equals the unreduced one, by cross-multiplication. -/
theorem evalQ_cross (g : ZVec) : (evalQ g).1 * eval g.neg = eval g.pos * (evalQ g).2 :=
  (zeqv_iff_cross (reduce g) g).mp (reduce_zeqv g)

/-- **Reflection swaps numerator and denominator.** -/
theorem evalQ_reflect (g : ZVec) : evalQ (reflect g) = ((evalQ g).2, (evalQ g).1) := rfl

/-- **Multiplication is fraction multiplication** (as cross-multiplication). -/
theorem evalQ_mul (g h : ZVec) :
    (evalQ (zmul g h)).1 * ((evalQ g).2 * (evalQ h).2) = ((evalQ g).1 * (evalQ h).1) * (evalQ (zmul g h)).2 := by
  have e := zmul_respects (reduce_zeqv g) (reduce_zeqv h)
  have e2 := zeqv_trans (reduce_zeqv (zmul g h)) (zeqv_symm e)
  have c : eval (reduce (zmul g h)).pos * eval (mul (reduce g).neg (reduce h).neg) =
      eval (mul (reduce g).pos (reduce h).pos) * eval (reduce (zmul g h)).neg :=
    (zeqv_iff_cross _ _).mp e2
  rw [eval_mul, eval_mul] at c
  exact c

/-! ### From fractions to graphs -/

/-- **The graph of `n/d`.** -/
def ofFrac (n d : Nat) : ZVec := reduce ⟨ofNat n, ofNat d⟩

theorem disjoint_of_coprime {n d : Nat} (hn : 0 < n) (hd : 0 < d) (h : Coprime n d) (i : Nat) :
    get (ofNat n) i = 0 ∨ get (ofNat d) i = 0 := by
  cases Nat.eq_zero_or_pos (get (ofNat n) i) with
  | inl e => exact .inl e
  | inr hn' =>
    cases Nat.eq_zero_or_pos (get (ofNat d) i) with
    | inl e => exact .inr e
    | inr hd' =>
      have a := get_dvd_eval hn'
      have b := get_dvd_eval hd'
      rw [eval_ofNat hn] at a
      rw [eval_ofNat hd] at b
      exact absurd (h _ (nthPrime_prime i) a b) id

theorem sub_disjoint_left {a b : Vec} (h : ∀ i, get a i = 0 ∨ get b i = 0) : Eqv (sub a b) a := fun i => by
  rw [get_sub]
  match h i with
  | .inl e => rw [e, Nat.zero_sub]
  | .inr e => rw [e, Nat.sub_zero]

/-- **Coprime fractions come back exactly**: `evalQ (ofFrac n d) = (n, d)`. -/
theorem evalQ_ofFrac {n d : Nat} (hn : 0 < n) (hd : 0 < d) (h : Coprime n d) : evalQ (ofFrac n d) = (n, d) := by
  have hj := disjoint_of_coprime hn hd h
  have hj' : ∀ i, get (ofNat d) i = 0 ∨ get (ofNat n) i = 0 := fun i =>
    match hj i with
    | .inl e => .inr e
    | .inr e => .inl e
  show (eval (sub (sub (ofNat n) (ofNat d)) (sub (ofNat d) (ofNat n))),
    eval (sub (sub (ofNat d) (ofNat n)) (sub (ofNat n) (ofNat d)))) = (n, d)
  have r1 : Eqv (sub (sub (ofNat n) (ofNat d)) (sub (ofNat d) (ofNat n))) (ofNat n) := fun i => by
    rw [get_sub, sub_disjoint_left hj i, sub_disjoint_left hj' i]
    match hj i with
    | .inl e => rw [e, Nat.zero_sub]
    | .inr e => rw [e, Nat.sub_zero]
  have r2 : Eqv (sub (sub (ofNat d) (ofNat n)) (sub (ofNat n) (ofNat d))) (ofNat d) := fun i => by
    rw [get_sub, sub_disjoint_left hj' i, sub_disjoint_left hj i]
    match hj' i with
    | .inl e => rw [e, Nat.zero_sub]
    | .inr e => rw [e, Nat.sub_zero]
  rw [eval_respects r1, eval_respects r2, eval_ofNat hn, eval_ofNat hd]

/-- **Every graph is the graph of its fraction.** -/
theorem ofFrac_evalQ (g : ZVec) : ZEqv (ofFrac (evalQ g).1 (evalQ g).2) g := by
  refine zeqv_trans (reduce_zeqv _) (zeqv_trans ?_ (reduce_zeqv g))
  intro i
  show get (ofNat (eval (reduce g).pos)) i + get (reduce g).neg i =
    get (reduce g).pos i + get (ofNat (eval (reduce g).neg)) i
  have a := eval_injective (eval_ofNat (evalFrom_pos 0 (reduce g).pos))
  have b := eval_injective (eval_ofNat (evalFrom_pos 0 (reduce g).neg))
  rw [a i, b i]

/-- `12/18` is the graph of `2/3`: `canon = ([1], [0, 1])`. -/
theorem ofFrac_12_18 : canon (ofFrac 12 18) = ([1], [0, 1]) := by decide

theorem evalQ_12_18 : evalQ (ofFrac 12 18) = (2, 3) := by decide

end TDLean.Factor.Pure
