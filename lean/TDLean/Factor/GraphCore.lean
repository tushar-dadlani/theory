/-
  TDLean.Factor.GraphCore -- **factorisation graphs and certified extensions, without Mathlib**
  (core layer).

  The Mathlib-free part of `TDLean.Factor.Graph`, under the same names: representatives `Rep`,
  `FactorGraph` (finitely supported exponents modulo pointwise equality), `one`, `mul` with the
  `One`/`Mul` instances and the commutative-monoid laws (`FactorGraph.mul_assoc`, ...; protected),
  the extension order `Extends`, `CertifiedExtension`, stages `Stage n` with their `One`/`Mul`,
  truncation `restrict`, and the squarefree/primorial ladder.

  `TDLean.Factor.Graph` imports this file and adds the Mathlib structure: the `CommMonoid`
  instances, the monoid homomorphisms `incl`, `transition`, `restrictHom`, the colimit and the
  projective limit.

  Nothing here uses `Classical.choice`.
-/

namespace TDLean.Factor

/-! ## Graphs -/

/-- A representative: exponents `e i` of the `i`-th prime, zero from `len` on. -/
structure Rep where
  e : Nat → Nat
  len : Nat
  vanish : ∀ i, len ≤ i → e i = 0

instance repSetoid : Setoid Rep where
  r a b := ∀ i, a.e i = b.e i
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h1 h2 i => (h1 i).trans (h2 i)⟩

theorem rel_def {a b : Rep} (h : a ≈ b) : ∀ i, a.e i = b.e i := h

/-- **A factorisation graph**: finitely supported exponents modulo pointwise equality. -/
def FactorGraph : Type := Quotient repSetoid

namespace FactorGraph

/-- The graph of a representative. -/
abbrev mk (a : Rep) : FactorGraph := Quotient.mk repSetoid a

/-- The exponent at the `i`-th prime. -/
def exp (g : FactorGraph) (i : Nat) : Nat := Quotient.lift (fun a : Rep => a.e i) (fun _ _ h => rel_def h i) g

@[simp] theorem exp_mk (a : Rep) (i : Nat) : exp (mk a) i = a.e i := rfl

/-- Graphs are equal iff all exponents agree. -/
theorem ext {g h : FactorGraph} (H : ∀ i, exp g i = exp h i) : g = h := by
  induction g using Quotient.ind; induction h using Quotient.ind
  exact Quotient.sound H

/-- Every graph has a bound beyond which it vanishes. -/
theorem bounded (g : FactorGraph) : ∃ n, ∀ i, n ≤ i → exp g i = 0 := by
  induction g using Quotient.ind with
  | _ a => exact ⟨a.len, a.vanish⟩

/-- The identity `1`: the empty graph. -/
def one : FactorGraph := mk ⟨fun _ => 0, 0, fun _ _ => rfl⟩

/-- **Composition = multiplication**: exponents add. -/
def mulRep (a b : Rep) : Rep :=
  ⟨fun i => a.e i + b.e i, a.len + b.len, fun i h => by
    show a.e i + b.e i = 0
    rw [a.vanish i (by omega), b.vanish i (by omega)]⟩

def mul : FactorGraph → FactorGraph → FactorGraph :=
  Quotient.lift₂ (fun a b => mk (mulRep a b)) (fun _ _ _ _ h1 h2 => Quotient.sound fun i => by
    show _ + _ = _ + _; rw [rel_def h1 i, rel_def h2 i])

@[simp] theorem exp_one (i : Nat) : exp one i = 0 := rfl

@[simp] theorem exp_mul (g h : FactorGraph) (i : Nat) : exp (mul g h) i = exp g i + exp h i := by
  induction g using Quotient.ind; induction h using Quotient.ind; rfl

instance : Mul FactorGraph := ⟨mul⟩
instance : One FactorGraph := ⟨one⟩

@[simp] theorem exp_mul' (g h : FactorGraph) (i : Nat) : exp (g * h) i = exp g i + exp h i := exp_mul g h i
@[simp] theorem exp_one' (i : Nat) : exp (1 : FactorGraph) i = 0 := rfl

/-! ### The commutative-monoid laws (protected: Mathlib's `mul_assoc` etc. keep their names) -/

protected theorem mul_assoc (a b c : FactorGraph) : a * b * c = a * (b * c) :=
  ext fun i => by show exp (mul (mul a b) c) i = exp (mul a (mul b c)) i; simp only [exp_mul]; omega
protected theorem one_mul (a : FactorGraph) : 1 * a = a :=
  ext fun i => by show exp (mul one a) i = exp a i; simp only [exp_mul, exp_one]; omega
protected theorem mul_one (a : FactorGraph) : a * 1 = a :=
  ext fun i => by show exp (mul a one) i = exp a i; simp only [exp_mul, exp_one]; omega
protected theorem mul_comm (a b : FactorGraph) : a * b = b * a :=
  ext fun i => by show exp (mul a b) i = exp (mul b a) i; simp only [exp_mul]; omega


/-- The graph with exponent `k` at index `i` only. -/
def single (i k : Nat) : FactorGraph :=
  mk ⟨fun j => if j = i then k else 0, i + 1, fun j h => by
    have : j ≠ i := by omega
    simp only [this, if_false]⟩

theorem exp_single (i k j : Nat) : exp (single i k) j = if j = i then k else 0 := rfl

/-! ## Extension -/

/-- **`a` extends to `b`**: no exponent decreases. -/
def Extends (a b : FactorGraph) : Prop := ∀ i, exp a i ≤ exp b i

theorem extends_refl (a : FactorGraph) : Extends a a := fun _ => Nat.le_refl _

theorem extends_trans {a b c : FactorGraph} (hab : Extends a b) (hbc : Extends b c) : Extends a c :=
  fun i => Nat.le_trans (hab i) (hbc i)

theorem extends_antisymm {a b : FactorGraph} (hab : Extends a b) (hba : Extends b a) : a = b :=
  ext fun i => Nat.le_antisymm (hab i) (hba i)

theorem extends_mul_left (a d : FactorGraph) : Extends a (a * d) := fun i => by
  simp only [exp_mul']; omega

/-- The difference `b − a` (truncated), a graph. -/
def diffRep (b a : Rep) : Rep :=
  ⟨fun i => b.e i - a.e i, b.len, fun i h => by show b.e i - a.e i = 0; rw [b.vanish i h]; exact Nat.zero_sub _⟩

def diff (b a : FactorGraph) : FactorGraph :=
  Quotient.lift₂ (fun b a => mk (diffRep b a)) (fun _ _ _ _ h1 h2 => Quotient.sound fun i => by
    show _ - _ = _ - _; rw [rel_def h1 i, rel_def h2 i]) b a

theorem exp_diff (b a : FactorGraph) (i : Nat) : exp (diff b a) i = exp b i - exp a i := by
  induction b using Quotient.ind; induction a using Quotient.ind; rfl

/-- **Extension is divisibility in the graph monoid**: `Extends a b ↔ ∃ d, b = a * d`. -/
theorem extends_iff_dvd (a b : FactorGraph) : Extends a b ↔ ∃ d, b = a * d :=
  ⟨fun h => ⟨diff b a, ext fun i => by simp only [exp_mul', exp_diff]; have := h i; omega⟩,
    fun ⟨d, hd⟩ => hd ▸ extends_mul_left a d⟩

theorem extends_mul {a b c d : FactorGraph} (h1 : Extends a b) (h2 : Extends c d) : Extends (a * c) (b * d) :=
  fun i => by simp only [exp_mul']; exact Nat.add_le_add (h1 i) (h2 i)

/-- **A certified extension**: two graphs and a proof that no exponent decreases. -/
structure CertifiedExtension where
  before : FactorGraph
  after : FactorGraph
  preserves : Extends before after

/-- Extending by a graph `δ` (multiplying by it). -/
def extendBy (a δ : FactorGraph) : CertifiedExtension := ⟨a, a * δ, extends_mul_left a δ⟩

def CertifiedExtension.id (a : FactorGraph) : CertifiedExtension := ⟨a, a, extends_refl a⟩

/-- Composition of certified extensions. -/
def CertifiedExtension.comp (E F : CertifiedExtension) (h : E.after = F.before) : CertifiedExtension :=
  ⟨E.before, F.after, extends_trans E.preserves (h ▸ F.preserves)⟩

theorem extendBy_comp (a δ ε : FactorGraph) :
    ((extendBy a δ).comp (extendBy (a * δ) ε) rfl).after = (extendBy a (δ * ε)).after := by
  show a * δ * ε = a * (δ * ε); exact FactorGraph.mul_assoc a δ ε

/-! ## Stages: support in the first `n` prime indices -/

/-- `g` lives over the first `n` primes. -/
def InStage (n : Nat) (g : FactorGraph) : Prop := ∀ i, n ≤ i → exp g i = 0

/-- **The `n`-th stage**: graphs over the first `n` primes, any exponents (a submonoid). -/
def Stage (n : Nat) : Type := {g : FactorGraph // InStage n g}

instance (n : Nat) : Mul (Stage n) :=
  ⟨fun x y => ⟨x.1 * y.1, fun i h => by simp only [exp_mul']; rw [x.2 i h, y.2 i h]⟩⟩
instance (n : Nat) : One (Stage n) := ⟨⟨1, fun _ _ => rfl⟩⟩

/-! ## Truncation: global to local -/

def restrictRep (n : Nat) (a : Rep) : Rep :=
  ⟨fun i => if i < n then a.e i else 0, n, fun i h => by
    show (if i < n then a.e i else 0) = 0
    rw [if_neg (by omega)]⟩

/-- **Truncation** to the first `n` primes. -/
def restrict (n : Nat) (g : FactorGraph) : Stage n :=
  ⟨Quotient.lift (fun a => mk (restrictRep n a)) (fun _ _ h => Quotient.sound fun i => by
      show (if i < n then _ else 0) = (if i < n then _ else 0); rw [rel_def h i]) g, by
    induction g using Quotient.ind with
    | _ a => exact (restrictRep n a).vanish⟩

theorem exp_restrict (n : Nat) (g : FactorGraph) (i : Nat) :
    exp (restrict n g).1 i = if i < n then exp g i else 0 := by
  induction g using Quotient.ind; rfl

/-! ## The squarefree tower and the primorial ladder -/

/-- Every exponent is at most `1`. -/
def Squarefree (g : FactorGraph) : Prop := ∀ i, exp g i ≤ 1

/-- The squarefree stage: a set, **not** a submonoid. -/
def SqStage (n : Nat) : Type := {g : FactorGraph // InStage n g ∧ Squarefree g}

theorem sq_not_closed : Squarefree (single 0 1) ∧ ¬ Squarefree (single 0 1 * single 0 1) :=
  ⟨fun i => by rw [exp_single]; split <;> decide, fun h => by
    have := h 0; rw [exp_mul', exp_single, if_pos rfl] at this; exact absurd this (by decide)⟩

/-- Every squarefree graph lies in a squarefree stage. -/
theorem sq_covering (g : FactorGraph) (hg : Squarefree g) : ∃ n, ∃ x : SqStage n, x.1 = g :=
  let ⟨n, hn⟩ := bounded g; ⟨n, ⟨g, hn, hg⟩, rfl⟩

/-- **The primorial graph**: exponent `1` at the first `n` primes. -/
def primorial (n : Nat) : FactorGraph :=
  mk ⟨fun i => if i < n then 1 else 0, n, fun i h => by show (if i < n then 1 else 0) = 0; rw [if_neg (by omega)]⟩

theorem exp_primorial (n i : Nat) : exp (primorial n) i = if i < n then 1 else 0 := rfl

/-- (P1) -/
theorem primorial_zero : primorial 0 = 1 := ext fun i => by rw [exp_primorial, if_neg (Nat.not_lt_zero i)]; rfl

/-- (P2) -/
theorem primorial_succ (n : Nat) : primorial (n + 1) = primorial n * single n 1 := ext fun i => by
  rw [exp_mul', exp_primorial, exp_primorial, exp_single]
  by_cases h : i < n
  · rw [if_pos (by omega), if_pos h, if_neg (by omega)]
  · by_cases h' : i = n
    · rw [if_pos (by omega), if_neg h, if_pos h']
    · rw [if_neg (by omega), if_neg h, if_neg h']

/-- (P3), (P4) -/
theorem primorial_extends {n m : Nat} (h : n ≤ m) : Extends (primorial n) (primorial m) := fun i => by
  rw [exp_primorial, exp_primorial]; split <;> split <;> omega

/-- (P5): support exactly the first `n` primes, multiplicity `1`. -/
theorem primorial_stage (n : Nat) : InStage n (primorial n) ∧ Squarefree (primorial n) ∧
    ∀ i, i < n → exp (primorial n) i = 1 :=
  ⟨fun i h => by rw [exp_primorial, if_neg (by omega)], fun i => by rw [exp_primorial]; split <;> decide,
    fun i h => by rw [exp_primorial, if_pos h]⟩

end FactorGraph

end TDLean.Factor
