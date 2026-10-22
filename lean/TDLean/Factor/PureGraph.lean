/-
  TDLean.Factor.PureGraph -- **exponent vectors with no axioms at all** (no `Classical.choice`,
  no `propext`, no `Quot.sound`).

  `TDLean.Factor.FactorGraph` is a `Quotient` of exponent functions, which brings `Quot.sound`,
  and its proofs use `simp`/`omega`, which bring `propext`. Here the same arithmetic is rebuilt
  with **equality carried as data instead of a quotient**:

  * a vector is a `List Nat` (`v[i]` the exponent of the `i`-th prime, `0` past the end);
  * `Eqv v w` (`∀ i, get v i = get w i`) is the equality of graphs; it is an equivalence, and it is
    **decidable** (`decEqv`), so it never needs to be turned into `=` by an axiom;
  * `norm` drops trailing zeros: `Eqv v (norm v)`, and **`Eqv v w → norm v = norm w`**
    (`norm_eq_of_eqv`): each class has one canonical list, so `Eqv` *is* literal equality of
    canonical forms (`eqv_iff_norm`) -- what the quotient did, done by a function;
  * multiplication of graphs is pointwise addition (`mul`), a commutative monoid up to `Eqv`,
    respecting `Eqv`; `single i k` is `pᵢ^k`;
  * `Extends a b` (no exponent decreases) is decidable (`decExtends`), reflexive, transitive,
    antisymmetric up to `Eqv`, and **equivalent to a witness `d` with `b ≈ a · d`**
    (`extends_iff_witness`, with `d = sub b a` as data);
  * `CertExt`: a certified extension stores its witness `d`; extensions compose (`CertExt.comp`).

  Guards: `TDLean/Audit/FactorWave11.lean` (every headline: "does not depend on any axioms").
-/

namespace TDLean.Factor.Pure

/-! ### Vectors and their entries -/

/-- An exponent vector: entry `i` is the exponent of the `i`-th prime; `0` past the end. -/
abbrev Vec := List Nat

def get : Vec → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: v, i + 1 => get v i

theorem get_nil (i : Nat) : get [] i = 0 := by cases i <;> rfl

/-- **Equality of graphs**, as a relation (no quotient). -/
def Eqv (v w : Vec) : Prop := ∀ i, get v i = get w i

theorem eqv_refl (v : Vec) : Eqv v v := fun _ => rfl
theorem eqv_symm {v w : Vec} (h : Eqv v w) : Eqv w v := fun i => (h i).symm
theorem eqv_trans {u v w : Vec} (h1 : Eqv u v) (h2 : Eqv v w) : Eqv u w := fun i => (h1 i).trans (h2 i)

theorem eqv_cons {a b : Nat} {v w : Vec} (h : a = b) (h' : Eqv v w) : Eqv (a :: v) (b :: w)
  | 0 => h
  | i + 1 => h' i

theorem eqv_head {a b : Nat} {v w : Vec} (h : Eqv (a :: v) (b :: w)) : a = b := h 0
theorem eqv_tail {a b : Nat} {v w : Vec} (h : Eqv (a :: v) (b :: w)) : Eqv v w := fun i => h (i + 1)

theorem eqv_nil_cons {b : Nat} {w : Vec} (h : Eqv [] (b :: w)) : b = 0 ∧ Eqv [] w :=
  ⟨(h 0).symm, fun i => (get_nil i).trans ((h (i + 1)).trans rfl)⟩

theorem eqv_nil_cons' {b : Nat} {w : Vec} (hb : b = 0) (hw : Eqv [] w) : Eqv [] (b :: w)
  | 0 => hb.symm
  | i + 1 => (get_nil (i + 1)).trans ((get_nil i).symm.trans (hw i))

/-- Is a vector `Eqv` to `[]`? -/
def decNil : (w : Vec) → Decidable (Eqv [] w)
  | [] => isTrue (eqv_refl [])
  | b :: w =>
    match Nat.decEq b 0, decNil w with
    | isTrue hb, isTrue hw => isTrue (eqv_nil_cons' hb hw)
    | isFalse hb, _ => isFalse fun h => hb (eqv_nil_cons h).1
    | _, isFalse hw => isFalse fun h => hw (eqv_nil_cons h).2

/-- **Graph equality is decidable**: nothing has to be identified by an axiom. -/
def decEqv : (v w : Vec) → Decidable (Eqv v w)
  | [], w => decNil w
  | a :: v, [] =>
    match decNil (a :: v) with
    | isTrue h => isTrue (eqv_symm h)
    | isFalse h => isFalse fun h' => h (eqv_symm h')
  | a :: v, b :: w =>
    match Nat.decEq a b, decEqv v w with
    | isTrue hab, isTrue hvw => isTrue (eqv_cons hab hvw)
    | isFalse hab, _ => isFalse fun h => hab (eqv_head h)
    | _, isFalse hvw => isFalse fun h => hvw (eqv_tail h)

/-! ### Canonical forms: one list per class -/

/-- `a :: []` with a trailing zero dropped. -/
def consNil : Nat → Vec
  | 0 => []
  | a + 1 => [a + 1]

/-- Cons onto a canonical tail. (Non-overlapping matches: an overlapping `match` makes Lean's
match compiler prove its cases apart with `propext`.) -/
def consN (a : Nat) : Vec → Vec
  | [] => consNil a
  | b :: r => a :: b :: r

/-- Drop trailing zeros. -/
def norm : Vec → Vec
  | [] => []
  | a :: v => consN a (norm v)

/-- No trailing zero. -/
def Canon : Vec → Prop
  | [] => True
  | [a] => a ≠ 0
  | _ :: b :: v => Canon (b :: v)

theorem canon_tail {a : Nat} {v : Vec} (h : Canon (a :: v)) : Canon v := by
  cases v with
  | nil => trivial
  | cons b v => exact h

theorem get_consN (a : Nat) : ∀ (r : Vec) (i : Nat), get (consN a r) i = get (a :: r) i
  | [], 0 => by cases a <;> rfl
  | [], i + 1 => by cases a <;> exact (get_nil i).trans (get_nil (i + 1)).symm
  | _ :: _, _ => rfl

theorem get_norm : ∀ (v : Vec) (i : Nat), get (norm v) i = get v i
  | [], _ => rfl
  | a :: v, 0 => (get_consN a (norm v) 0).trans rfl
  | a :: v, i + 1 => (get_consN a (norm v) (i + 1)).trans (get_norm v i)

/-- Every vector is `Eqv` to its canonical form. -/
theorem eqv_norm (v : Vec) : Eqv (norm v) v := get_norm v

theorem canon_consN (a : Nat) : ∀ r : Vec, Canon r → Canon (consN a r)
  | [], _ => by
    cases a with
    | zero => trivial
    | succ a => exact fun h => Nat.noConfusion h
  | _ :: _, h => h

theorem canon_norm : ∀ v : Vec, Canon (norm v)
  | [] => trivial
  | a :: v => canon_consN a (norm v) (canon_norm v)

/-- A canonical vector `Eqv` to `[]` is `[]`. -/
theorem canon_eqv_nil : ∀ {w : Vec}, Canon w → Eqv [] w → w = []
  | [], _, _ => rfl
  | b :: w, hc, h => by
    have ⟨hb, hw⟩ := eqv_nil_cons h
    have hw' := canon_eqv_nil (canon_tail hc) hw
    subst hw'
    exact absurd hb hc

/-- **Canonical forms are unique**: `Eqv` canonical vectors are equal. -/
theorem canon_eq : ∀ {v w : Vec}, Canon v → Canon w → Eqv v w → v = w
  | [], _, _, hw, h => (canon_eqv_nil hw h).symm
  | a :: v, [], hv, _, h => canon_eqv_nil hv (eqv_symm h)
  | a :: v, b :: w, hv, hw, h => by
    rw [eqv_head h, canon_eq (canon_tail hv) (canon_tail hw) (eqv_tail h)]

/-- **`Eqv` is literal equality of canonical forms.** -/
theorem norm_eq_of_eqv {v w : Vec} (h : Eqv v w) : norm v = norm w :=
  canon_eq (canon_norm v) (canon_norm w) (eqv_trans (eqv_norm v) (eqv_trans h (eqv_symm (eqv_norm w))))

theorem eqv_of_norm_eq {v w : Vec} (h : norm v = norm w) : Eqv v w :=
  eqv_trans (eqv_symm (eqv_norm v)) (h ▸ eqv_norm w)

/-! ### Multiplication of graphs: pointwise addition of exponents -/

def mul : Vec → Vec → Vec
  | [], w => w
  | a :: v, [] => a :: v
  | a :: v, b :: w => (a + b) :: mul v w

/-- The identity graph (the integer `1`). -/
def one : Vec := []

theorem get_mul : ∀ (v w : Vec) (i : Nat), get (mul v w) i = get v i + get w i
  | [], w, i => by rw [get_nil, Nat.zero_add]; rfl
  | a :: v, [], i => by rw [get_nil, Nat.add_zero]; rfl
  | a :: v, b :: w, 0 => rfl
  | a :: v, b :: w, i + 1 => get_mul v w i

theorem mul_respects {v v' w w' : Vec} (h1 : Eqv v v') (h2 : Eqv w w') : Eqv (mul v w) (mul v' w') :=
  fun i => by rw [get_mul, get_mul, h1 i, h2 i]

theorem mul_comm (v w : Vec) : Eqv (mul v w) (mul w v) :=
  fun i => by rw [get_mul, get_mul, Nat.add_comm]

theorem mul_assoc (u v w : Vec) : Eqv (mul (mul u v) w) (mul u (mul v w)) :=
  fun i => by rw [get_mul, get_mul, get_mul, get_mul, Nat.add_assoc]

theorem one_mul (v : Vec) : Eqv (mul one v) v := fun _ => rfl

theorem mul_one (v : Vec) : Eqv (mul v one) v := fun i => by rw [get_mul]; exact Nat.add_zero _

/-- `pᵢ^k`. -/
def single : Nat → Nat → Vec
  | 0, k => [k]
  | i + 1, k => 0 :: single i k

theorem get_single_self : ∀ i k, get (single i k) i = k
  | 0, _ => rfl
  | i + 1, k => get_single_self i k

theorem get_single_ne : ∀ {i j : Nat} (k : Nat), j ≠ i → get (single i k) j = 0
  | 0, 0, _, h => absurd rfl h
  | 0, j + 1, _, _ => get_nil j
  | _ + 1, 0, _, _ => rfl
  | i + 1, j + 1, k, h => @get_single_ne i j k fun e => h (congrArg Nat.succ e)

/-! ### Extension: no exponent decreases, with the witness as data -/

/-- **`a` extends to `b`**: no exponent decreases. -/
def Extends (a b : Vec) : Prop := ∀ i, get a i ≤ get b i

theorem extends_refl (a : Vec) : Extends a a := fun _ => Nat.le_refl _

theorem extends_trans {a b c : Vec} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  fun i => Nat.le_trans (h1 i) (h2 i)

theorem extends_antisymm {a b : Vec} (h1 : Extends a b) (h2 : Extends b a) : Eqv a b :=
  fun i => Nat.le_antisymm (h1 i) (h2 i)

theorem extends_respects {a a' b b' : Vec} (ha : Eqv a a') (hb : Eqv b b') (h : Extends a b) :
    Extends a' b' := fun i => by rw [← ha i, ← hb i]; exact h i

theorem extends_mul_left (a d : Vec) : Extends a (mul a d) :=
  fun i => by rw [get_mul]; exact Nat.le_add_right _ _

theorem extends_cons {a b : Nat} {v w : Vec} (h : a ≤ b) (h' : Extends v w) : Extends (a :: v) (b :: w)
  | 0 => h
  | i + 1 => h' i

theorem extends_nil_left (w : Vec) : Extends [] w := fun i => by rw [get_nil]; exact Nat.zero_le _

theorem extends_cons_nil {a : Nat} {v : Vec} (ha : a = 0) (hv : Extends v []) : Extends (a :: v) []
  | 0 => by rw [ha]; exact Nat.le_refl 0
  | i + 1 => hv i

/-- **Extension is decidable.** -/
def decExtends : (v w : Vec) → Decidable (Extends v w)
  | [], w => isTrue (extends_nil_left w)
  | a :: v, [] =>
    match Nat.decEq a 0, decExtends v [] with
    | isTrue ha, isTrue hv => isTrue (extends_cons_nil ha hv)
    | isFalse ha, _ => isFalse fun h => ha (Nat.le_zero.mp (h 0))
    | _, isFalse hv => isFalse fun h => hv fun i => h (i + 1)
  | a :: v, b :: w =>
    match Nat.decLe a b, decExtends v w with
    | isTrue hab, isTrue hvw => isTrue (extends_cons hab hvw)
    | isFalse hab, _ => isFalse fun h => hab (h 0)
    | _, isFalse hvw => isFalse fun h => hvw fun i => h (i + 1)

/-- Truncated pointwise subtraction: the witness `b / a`. -/
def sub : Vec → Vec → Vec
  | [], _ => []
  | b :: w, [] => b :: w
  | b :: w, a :: v => (b - a) :: sub w v

theorem get_sub : ∀ (w v : Vec) (i : Nat), get (sub w v) i = get w i - get v i
  | [], v, i => by show get [] i = get [] i - get v i; rw [get_nil, Nat.zero_sub]
  | b :: w, [], i => by rw [get_nil, Nat.sub_zero]; rfl
  | b :: w, a :: v, 0 => rfl
  | b :: w, a :: v, i + 1 => get_sub w v i

theorem add_sub_of_le' : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add, add_sub_of_le' (Nat.le_of_succ_le_succ h)]

/-- **Extension is a witness**: `Extends a b` iff `b ≈ a · d` for some `d`, and `d = b / a` works. -/
theorem extends_witness {a b : Vec} (h : Extends a b) : Eqv b (mul a (sub b a)) :=
  fun i => by rw [get_mul, get_sub]; exact (add_sub_of_le' (h i)).symm

theorem extends_iff_witness (a b : Vec) : Extends a b ↔ ∃ d, Eqv b (mul a d) :=
  ⟨fun h => ⟨sub b a, extends_witness h⟩,
   fun ⟨d, hd⟩ => extends_respects (eqv_refl a) (eqv_symm hd) (extends_mul_left a d)⟩

/-- **A certified extension**: the witness `d` is stored, not merely asserted to exist. -/
structure CertExt where
  before : Vec
  after : Vec
  d : Vec
  cert : Eqv after (mul before d)

theorem CertExt.extends (E : CertExt) : Extends E.before E.after :=
  extends_respects (eqv_refl _) (eqv_symm E.cert) (extends_mul_left _ _)

/-- Extending by `d`. -/
def extendBy (a d : Vec) : CertExt := ⟨a, mul a d, d, eqv_refl _⟩

/-- From a decided extension to a certified one, with `d = b / a`. -/
def CertExt.ofExtends {a b : Vec} (h : Extends a b) : CertExt := ⟨a, b, sub b a, extends_witness h⟩

/-- **Composition**: witnesses multiply. -/
def CertExt.comp (E F : CertExt) (h : Eqv E.after F.before) : CertExt :=
  ⟨E.before, F.after, mul E.d F.d,
    eqv_trans F.cert (eqv_trans (mul_respects (eqv_trans (eqv_symm h) E.cert) (eqv_refl _))
      (mul_assoc _ _ _))⟩

/-! ### Checks the kernel runs -/

/-- Decide an extension and, if it holds, certify it. -/
def certify (a b : Vec) : Option CertExt :=
  match decExtends a b with
  | isTrue h => some (CertExt.ofExtends h)
  | isFalse _ => none

/-- `12 = 2²·3` extends to `360 = 2³·3²·5`, with witness `30 = 2·3·5`; `12` does not extend to `20`. -/
theorem certify_12_360 : (certify [2, 1] [3, 2, 1]).map CertExt.d = some [1, 1, 1] := rfl
theorem certify_12_20 : (certify [2, 1] [2, 0, 1]).map CertExt.d = none := rfl

theorem norm_example : norm [1, 0, 2, 0, 0] = [1, 0, 2] := rfl

end TDLean.Factor.Pure
