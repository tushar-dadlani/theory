/-
  TDLean.Factor.Reflection -- **reflection around `1`: integer exponents and positive rationals**
  (handoff §8).

  * `ZGraph`: finitely supported `ℤ` exponents modulo pointwise equality, a commutative group.
  * `embed : FactorGraph →* ZGraph`, injective, and order-reflecting (`embed_extends_iff`).
  * `reflect g = g⁻¹` (exponents negated): `reflect_reflect`, `reflect_one`, `reflect_mul`. It
    **reverses** the extension order (`reflect_reverses`) and does not preserve it
    (`reflect_not_monotone`).
  * `posPart`, `negPart`: `g = embed g⁺ · (embed g⁻)⁻¹` (`decomp`), with disjoint supports, and
    reflection swaps them.
  * `PosRat`: reduced fractions `n/d` (`n, d > 0`, `gcd n d = 1`); `evalQ g = (eval g⁺, eval g⁻)`.
    **`evalQEquiv : ZGraph ≃ PosRat`** (both directions as data); `evalQ_reflect`: the reciprocal
    swaps numerator and denominator; `evalQ_mul`: multiplication is fraction multiplication
    (cross-multiplied).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.Evaluation

namespace TDLean.Factor

/-! ## Integer sign facts, choice-free -/

theorem toNat_split (z : Int) : z.toNat = 0 ∨ (-z).toNat = 0 := by
  cases z with
  | ofNat n => cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr rfl
  | negSucc n => exact Or.inl rfl

theorem toNat_sub (z : Int) : (z.toNat : Int) - ((-z).toNat : Int) = z := Int.toNat_sub_toNat_neg z

theorem toNat_of_nat (n : Nat) : (n : Int).toNat = n := rfl

theorem toNat_neg_nat (n : Nat) : (-(n : Int)).toNat = 0 := by
  cases n with
  | zero => rfl
  | succ k => rfl

theorem toNat_diff {x y : Nat} (h : x = 0 ∨ y = 0) :
    ((x : Int) + -(y : Int)).toNat = x ∧ (-((x : Int) + -(y : Int))).toNat = y := by
  rcases h with h | h
  · subst h
    have e1 : ((0 : Nat) : Int) + -(y : Int) = -(y : Int) := by omega
    rw [e1, Int.neg_neg]; exact ⟨toNat_neg_nat y, rfl⟩
  · subst h
    have e1 : (x : Int) + -((0 : Nat) : Int) = (x : Int) := by omega
    rw [e1]; exact ⟨rfl, toNat_neg_nat x⟩

/-! ## ℤ-exponent graphs -/

structure ZRep where
  e : Nat → Int
  len : Nat
  vanish : ∀ i, len ≤ i → e i = 0

instance zSetoid : Setoid ZRep where
  r a b := ∀ i, a.e i = b.e i
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h1 h2 i => (h1 i).trans (h2 i)⟩

theorem zrel_def {a b : ZRep} (h : a ≈ b) : ∀ i, a.e i = b.e i := h

/-- **Graphs with integer exponents**: the positive rationals, multiplicatively. -/
def ZGraph : Type := Quotient zSetoid

namespace ZGraph

abbrev mk (a : ZRep) : ZGraph := Quotient.mk zSetoid a

def exp (g : ZGraph) (i : Nat) : Int := Quotient.lift (fun a : ZRep => a.e i) (fun _ _ h => zrel_def h i) g

theorem ext {g h : ZGraph} (H : ∀ i, exp g i = exp h i) : g = h := by
  induction g using Quotient.ind; induction h using Quotient.ind
  exact Quotient.sound H

def zmul : ZGraph → ZGraph → ZGraph :=
  Quotient.lift₂ (fun a b => mk ⟨fun i => a.e i + b.e i, a.len + b.len, fun i h => by
      show a.e i + b.e i = 0; rw [a.vanish i (by omega), b.vanish i (by omega)]; rfl⟩)
    (fun _ _ _ _ h1 h2 => Quotient.sound fun i => by show _ + _ = _ + _; rw [zrel_def h1 i, zrel_def h2 i])

def zinv : ZGraph → ZGraph :=
  Quotient.lift (fun a => mk ⟨fun i => -a.e i, a.len, fun i h => by show -a.e i = 0; rw [a.vanish i h]; rfl⟩)
    (fun _ _ h => Quotient.sound fun i => by show -_ = -_; rw [zrel_def h i])

def zone : ZGraph := mk ⟨fun _ => 0, 0, fun _ _ => rfl⟩

theorem exp_zmul (g h : ZGraph) (i : Nat) : exp (zmul g h) i = exp g i + exp h i := by
  induction g using Quotient.ind; induction h using Quotient.ind; rfl

theorem exp_zinv (g : ZGraph) (i : Nat) : exp (zinv g) i = -exp g i := by
  induction g using Quotient.ind; rfl

theorem exp_zone (i : Nat) : exp zone i = 0 := rfl

instance : CommGroup ZGraph where
  mul := zmul
  one := zone
  inv := zinv
  mul_assoc a b c := ext fun i => by
    show exp (zmul (zmul a b) c) i = exp (zmul a (zmul b c)) i; rw [exp_zmul, exp_zmul, exp_zmul, exp_zmul]; omega
  one_mul a := ext fun i => by show exp (zmul zone a) i = exp a i; rw [exp_zmul, exp_zone]; omega
  mul_one a := ext fun i => by show exp (zmul a zone) i = exp a i; rw [exp_zmul, exp_zone]; omega
  inv_mul_cancel a := ext fun i => by show exp (zmul (zinv a) a) i = exp zone i; rw [exp_zmul, exp_zinv, exp_zone]; omega
  mul_comm a b := ext fun i => by show exp (zmul a b) i = exp (zmul b a) i; rw [exp_zmul, exp_zmul]; omega

theorem exp_mul' (g h : ZGraph) (i : Nat) : exp (g * h) i = exp g i + exp h i := exp_zmul g h i
theorem exp_inv' (g : ZGraph) (i : Nat) : exp g⁻¹ i = -exp g i := exp_zinv g i
theorem exp_one' (i : Nat) : exp (1 : ZGraph) i = 0 := rfl

theorem bounded (g : ZGraph) : ∃ n, ∀ i, n ≤ i → exp g i = 0 := by
  induction g using Quotient.ind with
  | _ a => exact ⟨a.len, a.vanish⟩

/-! ## Embedding the ℕ-exponent graphs -/

def embed : FactorGraph →* ZGraph where
  toFun := Quotient.lift (fun a : Rep => mk ⟨fun i => (a.e i : Int), a.len, fun i h => by
      show (a.e i : Int) = 0; rw [a.vanish i h]; rfl⟩)
    (fun _ _ h => Quotient.sound fun i => congrArg (fun n : Nat => (n : Int)) (rel_def h i))
  map_one' := ext fun _ => rfl
  map_mul' g h := by
    induction g using Quotient.ind; induction h using Quotient.ind
    exact ext fun i => by show ((_ + _ : Nat) : Int) = _ + _; push_cast; rfl

theorem exp_embed (g : FactorGraph) (i : Nat) : exp (embed g) i = (FactorGraph.exp g i : Int) := by
  induction g using Quotient.ind; rfl

theorem embed_injective {a b : FactorGraph} (h : embed a = embed b) : a = b :=
  FactorGraph.ext fun i => by
    have := congrArg (fun g => exp g i) h
    simp only [exp_embed] at this
    exact Int.ofNat.inj this

/-! ## Reflection -/

/-- **Reflection around `1`**: negate every exponent. -/
def reflect (g : ZGraph) : ZGraph := g⁻¹

theorem reflect_reflect (g : ZGraph) : reflect (reflect g) = g := ext fun i => by
  show exp (g⁻¹⁻¹) i = exp g i; rw [exp_inv', exp_inv']; omega

theorem reflect_one : reflect 1 = 1 := ext fun i => by show exp (1 : ZGraph)⁻¹ i = exp 1 i; rw [exp_inv']; rfl

theorem reflect_mul (a b : ZGraph) : reflect (a * b) = reflect a * reflect b := ext fun i => by
  show exp (a * b)⁻¹ i = exp (a⁻¹ * b⁻¹) i; rw [exp_inv', exp_mul', exp_mul', exp_inv', exp_inv']; omega

/-- The extension order on `ℤ` exponents. -/
def ZExtends (a b : ZGraph) : Prop := ∀ i, exp a i ≤ exp b i

theorem embed_extends_iff (a b : FactorGraph) : ZExtends (embed a) (embed b) ↔ FactorGraph.Extends a b :=
  ⟨fun h i => by have := h i; rw [exp_embed, exp_embed] at this; exact Int.ofNat_le.mp this,
    fun h i => by rw [exp_embed, exp_embed]; exact Int.ofNat_le.mpr (h i)⟩

/-- **Reflection reverses extension.** -/
theorem reflect_reverses (a b : ZGraph) : ZExtends a b ↔ ZExtends (reflect b) (reflect a) :=
  ⟨fun h i => by show exp b⁻¹ i ≤ exp a⁻¹ i; rw [exp_inv', exp_inv']; have := h i; omega,
    fun h i => by have := h i; change exp b⁻¹ i ≤ exp a⁻¹ i at this; rw [exp_inv', exp_inv'] at this; omega⟩

/-- … so it does not preserve it: `1` extends to `p₀`, but `reflect 1 = 1` does not extend to `1/p₀`. -/
theorem reflect_not_monotone :
    ZExtends 1 (embed (FactorGraph.single 0 1)) ∧ ¬ ZExtends (reflect 1) (reflect (embed (FactorGraph.single 0 1))) := by
  refine ⟨fun i => by rw [exp_embed, FactorGraph.exp_single]; show (0 : Int) ≤ _; split <;> decide, fun h => ?_⟩
  have := h 0
  change exp (1 : ZGraph)⁻¹ 0 ≤ exp (embed (FactorGraph.single 0 1))⁻¹ 0 at this
  rw [exp_inv', exp_inv', exp_embed, FactorGraph.exp_single, if_pos rfl] at this
  exact absurd this (by decide)

/-! ## Numerator and denominator -/

def posPart (g : ZGraph) : FactorGraph :=
  Quotient.lift (fun a : ZRep => FactorGraph.mk ⟨fun i => (a.e i).toNat, a.len, fun i h => by
      show (a.e i).toNat = 0; rw [a.vanish i h]; rfl⟩)
    (fun _ _ h => Quotient.sound fun i => by show Int.toNat _ = Int.toNat _; rw [zrel_def h i]) g

def negPart (g : ZGraph) : FactorGraph := posPart (reflect g)

theorem exp_posPart (g : ZGraph) (i : Nat) : FactorGraph.exp (posPart g) i = (exp g i).toNat := by
  induction g using Quotient.ind; rfl

theorem exp_negPart (g : ZGraph) (i : Nat) : FactorGraph.exp (negPart g) i = (-exp g i).toNat := by
  show FactorGraph.exp (posPart g⁻¹) i = _; rw [exp_posPart, exp_inv']

/-- **`g = g⁺ / g⁻`.** -/
theorem decomp (g : ZGraph) : g = embed (posPart g) * (embed (negPart g))⁻¹ := ext fun i => by
  rw [exp_mul', exp_inv', exp_embed, exp_embed, exp_posPart, exp_negPart]
  have := toNat_sub (exp g i); omega

theorem disjoint_parts (g : ZGraph) (i : Nat) : FactorGraph.exp (posPart g) i = 0 ∨ FactorGraph.exp (negPart g) i = 0 := by
  rw [exp_posPart, exp_negPart]; exact toNat_split _

theorem posPart_reflect (g : ZGraph) : posPart (reflect g) = negPart g := rfl

theorem negPart_reflect (g : ZGraph) : negPart (reflect g) = posPart g := by
  show posPart (reflect (reflect g)) = posPart g; rw [reflect_reflect]

/-! ## Positive rationals -/

/-- **Reduced positive fractions** `n/d`. -/
def PosRat : Type := {p : Nat × Nat // 0 < p.1 ∧ 0 < p.2 ∧ Nat.gcd p.1 p.2 = 1}

/-- A prime index in the support of `a` gives `pᵢ ∣ eval a`. -/
theorem prime_dvd_eval {a : FactorGraph} {i : Nat} (h : 1 ≤ FactorGraph.exp a i) : nthPrime i ∣ FactorGraph.eval a := by
  have hx : FactorGraph.Extends (FactorGraph.single i 1) a := fun j => by
    rw [FactorGraph.exp_single]; split
    · rename_i hj; rw [hj]; exact h
    · exact Nat.zero_le _
  have := (FactorGraph.extends_iff_dvd_eval _ _).mp hx
  rwa [FactorGraph.eval_single_one] at this

/-- `pᵢ ∣ eval a` ⇒ `i` is in the support of `a`. -/
theorem exp_pos_of_dvd {a : FactorGraph} {i : Nat} (h : nthPrime i ∣ FactorGraph.eval a) : 1 ≤ FactorGraph.exp a i := by
  rw [← FactorGraph.eval_single_one] at h
  have := (FactorGraph.extends_iff_dvd_eval _ _).mpr h i
  rwa [FactorGraph.exp_single, if_pos rfl] at this

/-- **Disjoint supports give coprime values.** -/
theorem coprime_of_disjoint {a b : FactorGraph} (h : ∀ i, FactorGraph.exp a i = 0 ∨ FactorGraph.exp b i = 0) :
    Nat.gcd (FactorGraph.eval a) (FactorGraph.eval b) = 1 := by
  have hpos : 0 < Nat.gcd (FactorGraph.eval a) (FactorGraph.eval b) := Nat.gcd_pos_of_pos_left _ (FactorGraph.eval_pos a)
  by_cases h1 : Nat.gcd (FactorGraph.eval a) (FactorGraph.eval b) = 1
  · exact h1
  · exfalso
    have h2 : 2 ≤ Nat.gcd (FactorGraph.eval a) (FactorGraph.eval b) := by omega
    have hq := ldiv_prime h2
    obtain ⟨hd, _, _⟩ := ldiv_spec h2
    obtain ⟨k, hk⟩ := nthPrime_surj hq
    have hdg := Nat.dvd_of_mod_eq_zero hd
    rw [← hk] at hdg
    have ha := exp_pos_of_dvd (Nat.dvd_trans hdg (Nat.gcd_dvd_left _ _))
    have hb := exp_pos_of_dvd (Nat.dvd_trans hdg (Nat.gcd_dvd_right _ _))
    rcases h k with h' | h'
    · rw [h'] at ha; exact absurd ha (by decide)
    · rw [h'] at hb; exact absurd hb (by decide)

/-- **Evaluation to reduced fractions**: `g ↦ eval g⁺ / eval g⁻`. -/
def evalQ (g : ZGraph) : PosRat :=
  ⟨(FactorGraph.eval (posPart g), FactorGraph.eval (negPart g)), FactorGraph.eval_pos _, FactorGraph.eval_pos _,
    coprime_of_disjoint (disjoint_parts g)⟩

/-- **The reciprocal swaps numerator and denominator.** -/
theorem evalQ_reflect (g : ZGraph) : (evalQ (reflect g)).1 = ((evalQ g).1.2, (evalQ g).1.1) := by
  show (FactorGraph.eval (posPart (reflect g)), FactorGraph.eval (negPart (reflect g))) = _
  rw [posPart_reflect, negPart_reflect]; rfl

/-- **Multiplication is fraction multiplication**, cross-multiplied. -/
theorem evalQ_mul (a b : ZGraph) :
    (evalQ (a * b)).1.1 * ((evalQ a).1.2 * (evalQ b).1.2) = ((evalQ a).1.1 * (evalQ b).1.1) * (evalQ (a * b)).1.2 := by
  show FactorGraph.eval (posPart (a * b)) * (FactorGraph.eval (negPart a) * FactorGraph.eval (negPart b)) =
    (FactorGraph.eval (posPart a) * FactorGraph.eval (posPart b)) * FactorGraph.eval (negPart (a * b))
  rw [← FactorGraph.eval_mul, ← FactorGraph.eval_mul, ← FactorGraph.eval_mul, ← FactorGraph.eval_mul]
  congr 1
  refine FactorGraph.ext fun i => ?_
  rw [FactorGraph.exp_mul', FactorGraph.exp_mul', FactorGraph.exp_mul', FactorGraph.exp_mul',
    exp_posPart, exp_posPart, exp_posPart, exp_negPart, exp_negPart, exp_negPart, exp_mul']
  have h1 := toNat_sub (exp a i + exp b i)
  have h2 := toNat_sub (exp a i)
  have h3 := toNat_sub (exp b i)
  generalize (exp a i + exp b i).toNat = A at h1 ⊢
  generalize (-(exp a i + exp b i)).toNat = A' at h1 ⊢
  generalize (exp a i).toNat = B at h2 ⊢
  generalize (-exp a i).toNat = B' at h2 ⊢
  generalize (exp b i).toNat = C at h3 ⊢
  generalize (-exp b i).toNat = C' at h3 ⊢
  omega

/-- From a fraction back to a graph. -/
def ofQ (q : PosRat) : ZGraph := embed (FactorGraph.ofNat q.1.1) * (embed (FactorGraph.ofNat q.1.2))⁻¹

theorem ofNat_eval (g : FactorGraph) : FactorGraph.ofNat (FactorGraph.eval g) = g :=
  FactorGraph.eval_injective (FactorGraph.eval_ofNat _ (FactorGraph.eval_pos g))

/-- **Graphs with integer exponents are the positive rationals.** -/
def evalQEquiv : ZGraph ≃ PosRat where
  toFun := evalQ
  invFun := ofQ
  left_inv g := by
    show embed (FactorGraph.ofNat (FactorGraph.eval (posPart g))) * (embed (FactorGraph.ofNat (FactorGraph.eval (negPart g))))⁻¹ = g
    rw [ofNat_eval, ofNat_eval]; exact (decomp g).symm
  right_inv q := by
    obtain ⟨⟨n, d⟩, hn, hd, hg⟩ := q
    -- `ofNat n` and `ofNat d` have disjoint supports
    have hN := FactorGraph.eval_ofNat n hn
    have hD := FactorGraph.eval_ofNat d hd
    have hdis : ∀ i, FactorGraph.exp (FactorGraph.ofNat n) i = 0 ∨ FactorGraph.exp (FactorGraph.ofNat d) i = 0 := by
      intro i
      by_cases h1 : FactorGraph.exp (FactorGraph.ofNat n) i = 0
      · exact Or.inl h1
      · refine Or.inr ?_
        by_cases h2 : FactorGraph.exp (FactorGraph.ofNat d) i = 0
        · exact h2
        · exfalso
          have a1 := prime_dvd_eval (a := FactorGraph.ofNat n) (i := i) (by omega)
          have a2 := prime_dvd_eval (a := FactorGraph.ofNat d) (i := i) (by omega)
          rw [hN] at a1; rw [hD] at a2
          have := Nat.dvd_gcd a1 a2
          rw [hg] at this
          exact absurd (Nat.le_of_dvd Nat.one_pos this) (Nat.not_le_of_lt (nthPrime_prime i).one_lt)
    have hp : posPart (ofQ ⟨(n, d), hn, hd, hg⟩) = FactorGraph.ofNat n := FactorGraph.ext fun i => by
      show FactorGraph.exp (posPart (embed (FactorGraph.ofNat n) * (embed (FactorGraph.ofNat d))⁻¹)) i = _
      rw [exp_posPart, exp_mul', exp_inv', exp_embed, exp_embed]
      exact (toNat_diff (hdis i)).1
    have hq : negPart (ofQ ⟨(n, d), hn, hd, hg⟩) = FactorGraph.ofNat d := FactorGraph.ext fun i => by
      show FactorGraph.exp (negPart (embed (FactorGraph.ofNat n) * (embed (FactorGraph.ofNat d))⁻¹)) i = _
      rw [exp_negPart, exp_mul', exp_inv', exp_embed, exp_embed]
      exact (toNat_diff (hdis i)).2
    refine Subtype.ext ?_
    show (FactorGraph.eval (posPart _), FactorGraph.eval (negPart _)) = (n, d)
    rw [hp, hq, hN, hD]

end ZGraph

end TDLean.Factor
