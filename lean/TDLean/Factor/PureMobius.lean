/-
  TDLean.Factor.PureMobius -- **the Möbius function and Möbius inversion, with no axioms at all**
  (no `Classical.choice`, no `propext`, no `Quot.sound`; no `Int`).

  * `Sym`: the INF monoid `{I, N, F}` (`+1`, `−1`, `0`): `I` the identity, `F` absorbing,
    `N·N = I`; commutative, associative;
  * `symOf`: an exponent's symbol, `0 ↦ I`, `1 ↦ N`, `≥ 2 ↦ F`; `muSym v` the product over the
    exponents; it respects graph equality and is **multiplicative on disjoint supports**;
  * `muNat n = muSym (ofNat n)`: `μ(1) = I`, `μ(p) = N`, `μ(p^k) = F` (`k ≥ 2`),
    **`μ(mn) = μ(m)μ(n)` for coprime `m, n`**; the first ten values, kernel-checked;
  * signed sums are pairs `(plus, minus)` of naturals (no `Int`);
  * `subs v`: all sub-vectors of `v` (the divisors of `eval v`, as graphs);
  * **Möbius inversion as a box sum**: `Σ_{w ≤ v} μ(w)` is `(1, 0)` when `v ≈ 1` and balanced
    (`plus = minus`) otherwise; for integers, `Σ_{d ∣ n} μ(d) = [n = 1]` over the divisor list
    `divisors n = (subs (ofNat n)).map eval` (`mobius_inversion_one`, `mobius_inversion`).

  Guards: `TDLean/Audit/FactorWave15.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.Factor.PureRat

namespace TDLean.Factor.Pure

open TDLean.Factor.EuclidLoop

/-! ### The INF monoid -/

/-- **INF**: `I = +1`, `N = −1`, `F = 0`. -/
inductive Sym
  | I
  | N
  | F

namespace Sym

def mul : Sym → Sym → Sym
  | I, s => s
  | F, _ => F
  | N, I => N
  | N, N => I
  | N, F => F

theorem mul_comm (a b : Sym) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : Sym) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem one_mul (a : Sym) : mul I a = a := rfl
theorem mul_one (a : Sym) : mul a I = a := by cases a <;> rfl
theorem mul_mul_mul_comm (a b c d : Sym) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc, ← mul_assoc]

end Sym

open Sym (I N F)

/-- An exponent's symbol: `0 ↦ I`, `1 ↦ N`, `≥ 2 ↦ F`. -/
def symOf : Nat → Sym
  | 0 => I
  | 1 => N
  | _ + 2 => F

/-- **`μ` of a graph**: the product of its exponents' symbols. -/
def muSym : Vec → Sym
  | [] => I
  | a :: v => Sym.mul (symOf a) (muSym v)

theorem muSym_nil_eqv : ∀ {w : Vec}, Eqv [] w → muSym w = I
  | [], _ => rfl
  | b :: w, h => by
    have ⟨hb, hw⟩ := eqv_nil_cons h
    show Sym.mul (symOf b) (muSym w) = I
    rw [hb, muSym_nil_eqv hw]
    rfl

/-- **`μ` respects graph equality.** -/
theorem muSym_respects : ∀ {v w : Vec}, Eqv v w → muSym v = muSym w
  | [], _, h => (muSym_nil_eqv h).symm
  | _ :: _, [], h => muSym_nil_eqv (eqv_symm h)
  | a :: v, b :: w, h => by
    show Sym.mul (symOf a) (muSym v) = Sym.mul (symOf b) (muSym w)
    rw [eqv_head h, muSym_respects (eqv_tail h)]

theorem symOf_add {x y : Nat} (h : x = 0 ∨ y = 0) : symOf (x + y) = Sym.mul (symOf x) (symOf y) :=
  match h with
  | .inl e => by rw [e, Nat.zero_add]; rfl
  | .inr e => by rw [e, Nat.add_zero]; exact (Sym.mul_one _).symm

/-- **`μ` is multiplicative on disjoint supports.** -/
theorem muSym_mul_disjoint : ∀ {a b : Vec}, (∀ i, get a i = 0 ∨ get b i = 0) →
    muSym (mul a b) = Sym.mul (muSym a) (muSym b)
  | [], _, _ => rfl
  | _ :: _, [], _ => (Sym.mul_one _).symm
  | x :: a, y :: b, h => by
    show Sym.mul (symOf (x + y)) (muSym (mul a b)) =
      Sym.mul (Sym.mul (symOf x) (muSym a)) (Sym.mul (symOf y) (muSym b))
    rw [@symOf_add x y (h 0), muSym_mul_disjoint (fun i => h (i + 1)), Sym.mul_mul_mul_comm]

theorem muSym_single : ∀ i k, muSym (single i k) = symOf k
  | 0, _ => Sym.mul_one _
  | i + 1, k => muSym_single i k

/-! ### `μ` on integers -/

/-- **`μ(n)`**, through the graph of `n`. -/
def muNat (n : Nat) : Sym := muSym (ofNat n)

theorem ofNat_eval_eqv (v : Vec) : Eqv (ofNat (eval v)) v :=
  eval_injective (eval_ofNat (evalFrom_pos 0 v))

theorem muNat_eval (v : Vec) : muNat (eval v) = muSym v := muSym_respects (ofNat_eval_eqv v)

theorem muNat_one : muNat 1 = I := rfl

/-- **`μ(p^k)` is the symbol of `k`**: `μ(p) = N`, `μ(p^k) = F` for `k ≥ 2`. -/
theorem muNat_prime_pow {p : Nat} (hp : IsPrime p) (k : Nat) : muNat (p ^ k) = symOf k := by
  have e : eval (single (primeIdx p) k) = p ^ k := by
    show evalFrom 0 (single (primeIdx p) k) = p ^ k
    rw [evalFrom_single, Nat.zero_add, primeIdx_spec hp]
  rw [← e, muNat_eval, muSym_single]

theorem muNat_prime {p : Nat} (hp : IsPrime p) : muNat p = N := by
  have := muNat_prime_pow hp 1
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at this
  exact this

/-- **`μ` is multiplicative on coprime integers.** -/
theorem muNat_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : Coprime m n) :
    muNat (m * n) = Sym.mul (muNat m) (muNat n) := by
  have e : Eqv (ofNat (m * n)) (mul (ofNat m) (ofNat n)) :=
    eval_injective (by rw [eval_ofNat (mul_pos' hm hn), eval_mul, eval_ofNat hm, eval_ofNat hn])
  show muSym (ofNat (m * n)) = Sym.mul (muSym (ofNat m)) (muSym (ofNat n))
  rw [muSym_respects e, muSym_mul_disjoint (disjoint_of_coprime hm hn h)]

/-- `μ(1), …, μ(10)`, computed by the kernel. -/
theorem muNat_first_ten : [muNat 1, muNat 2, muNat 3, muNat 4, muNat 5, muNat 6, muNat 7, muNat 8,
    muNat 9, muNat 10] = [I, N, N, F, N, I, N, F, F, I] := rfl

/-! ### Signed sums as pairs -/

/-- The value of a symbol: `(plus, minus)`. -/
def val : Sym → Nat × Nat
  | I => (1, 0)
  | N => (0, 1)
  | F => (0, 0)

def padd (p q : Nat × Nat) : Nat × Nat := (p.1 + q.1, p.2 + q.2)

/-- Multiplying a signed sum by a symbol. -/
def scale : Sym → Nat × Nat → Nat × Nat
  | I, s => s
  | N, s => (s.2, s.1)
  | F, _ => (0, 0)

theorem val_mul (s t : Sym) : val (Sym.mul s t) = scale s (val t) := by cases s <;> cases t <;> rfl

theorem scale_padd (s : Sym) (p q : Nat × Nat) : scale s (padd p q) = padd (scale s p) (scale s q) := by
  cases s <;> rfl

theorem padd_assoc (p q r : Nat × Nat) : padd (padd p q) r = padd p (padd q r) := by
  show (p.1 + q.1 + r.1, p.2 + q.2 + r.2) = (p.1 + (q.1 + r.1), p.2 + (q.2 + r.2))
  rw [Nat.add_assoc, Nat.add_assoc]

theorem zero_padd (p : Nat × Nat) : padd (0, 0) p = p := by
  show (0 + p.1, 0 + p.2) = p
  rw [Nat.zero_add, Nat.zero_add]

theorem padd_zero (p : Nat × Nat) : padd p (0, 0) = p := rfl

/-! ### Sub-vectors, and the box sum -/

def consAll (k : Nat) : List Vec → List Vec
  | [] => []
  | w :: ws => (k :: w) :: consAll k ws

/-- `k :: ws` for `k = a, a+1, …, a+n−1`. -/
def subsK (ws : List Vec) : Nat → Nat → List Vec
  | _, 0 => []
  | a, n + 1 => consAll a ws ++ subsK ws (a + 1) n

/-- **All sub-vectors** of `v` (same length, no entry larger). -/
def subs : Vec → List Vec
  | [] => [[]]
  | e :: v => subsK (subs v) 0 (e + 1)

/-- `Σ μ` over a list of graphs, as `(plus, minus)`. -/
def lsum : List Vec → Nat × Nat
  | [] => (0, 0)
  | w :: L => padd (val (muSym w)) (lsum L)

theorem lsum_append : ∀ L M : List Vec, lsum (L ++ M) = padd (lsum L) (lsum M)
  | [], M => (zero_padd _).symm
  | w :: L, M => by
    show padd (val (muSym w)) (lsum (L ++ M)) = padd (padd (val (muSym w)) (lsum L)) (lsum M)
    rw [lsum_append L M, padd_assoc]

theorem scale_zero (s : Sym) : scale s (0, 0) = (0, 0) := by cases s <;> rfl

theorem lsum_consAll (k : Nat) : ∀ ws : List Vec, lsum (consAll k ws) = scale (symOf k) (lsum ws)
  | [] => (scale_zero _).symm
  | w :: ws => by
    show padd (val (Sym.mul (symOf k) (muSym w))) (lsum (consAll k ws)) =
      scale (symOf k) (padd (val (muSym w)) (lsum ws))
    rw [val_mul, lsum_consAll k ws, scale_padd]

theorem lsum_subsK_F (ws : List Vec) : ∀ (n a : Nat), lsum (subsK ws (a + 2) n) = (0, 0)
  | 0, _ => rfl
  | n + 1, a => by
    show lsum (consAll (a + 2) ws ++ subsK ws (a + 2 + 1) n) = (0, 0)
    rw [lsum_append, lsum_consAll, lsum_subsK_F ws n (a + 1)]
    rfl

theorem lsum_subs_zero (v : Vec) : lsum (subs (0 :: v)) = lsum (subs v) := by
  show lsum (consAll 0 (subs v) ++ []) = lsum (subs v)
  rw [lsum_append, lsum_consAll]
  rfl

theorem lsum_subs_succ (e : Nat) (v : Vec) :
    lsum (subs ((e + 1) :: v)) = padd (lsum (subs v)) (padd ((lsum (subs v)).2, (lsum (subs v)).1) (0, 0)) := by
  show lsum (consAll 0 (subs v) ++ (consAll 1 (subs v) ++ subsK (subs v) 2 e)) = _
  rw [lsum_append, lsum_append, lsum_consAll, lsum_consAll, lsum_subsK_F (subs v) e 0]
  rfl

/-- **The box sum at `1`**: `Σ_{w ≤ v} μ(w) = (1, 0)` when `v ≈ []`. -/
theorem mobius_box_one : ∀ {v : Vec}, Eqv [] v → lsum (subs v) = (1, 0)
  | [], _ => rfl
  | e :: v, h => by
    have ⟨he, hv⟩ := eqv_nil_cons h
    subst he
    rw [lsum_subs_zero, mobius_box_one hv]

/-- **…and balanced elsewhere**: `plus = minus` when `v ≉ []`. -/
theorem mobius_box : ∀ {v : Vec}, ¬ Eqv [] v → (lsum (subs v)).1 = (lsum (subs v)).2
  | [], h => absurd (eqv_refl []) h
  | 0 :: v, h => by
    rw [lsum_subs_zero]
    exact mobius_box fun hv => h (eqv_nil_cons' rfl hv)
  | (e + 1) :: v, _ => by
    rw [lsum_subs_succ]
    show (lsum (subs v)).1 + ((lsum (subs v)).2 + 0) = (lsum (subs v)).2 + ((lsum (subs v)).1 + 0)
    rw [Nat.add_zero, Nat.add_zero, Nat.add_comm]

/-! ### Möbius inversion over the divisors of `n` -/

def evals : List Vec → List Nat
  | [] => []
  | w :: L => eval w :: evals L

/-- **The divisors of `n`**, as the values of the sub-graphs of `n`'s graph. -/
def divisors (n : Nat) : List Nat := evals (subs (ofNat n))

/-- `Σ_{d ∈ L} μ(d)` over a list of integers. -/
def musum : List Nat → Nat × Nat
  | [] => (0, 0)
  | d :: L => padd (val (muNat d)) (musum L)

theorem musum_evals : ∀ L : List Vec, musum (evals L) = lsum L
  | [] => rfl
  | w :: L => by
    show padd (val (muNat (eval w))) (musum (evals L)) = padd (val (muSym w)) (lsum L)
    rw [muNat_eval, musum_evals L]

/-- **`Σ_{d ∣ 1} μ(d) = 1`.** -/
theorem mobius_inversion_one : musum (divisors 1) = (1, 0) := by
  show musum (evals (subs (ofNat 1))) = (1, 0)
  rw [musum_evals]
  rfl

/-- **Möbius inversion**: `Σ_{d ∣ n} μ(d) = 0` for `n ≥ 2` (plus and minus counts agree). -/
theorem mobius_inversion {n : Nat} (hn : 2 ≤ n) : (musum (divisors n)).1 = (musum (divisors n)).2 := by
  show (musum (evals (subs (ofNat n)))).1 = (musum (evals (subs (ofNat n)))).2
  rw [musum_evals]
  refine mobius_box fun h => ?_
  have e : eval (ofNat n) = 1 := (eval_respects (eqv_symm h)).trans rfl
  rw [eval_ofNat (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)] at e
  rw [e] at hn
  exact absurd hn (Nat.not_succ_le_self 1)

/-- The divisors of `12`, from the graph `[2, 1]`. -/
theorem divisors_12 : divisors 12 = [1, 3, 2, 6, 4, 12] := rfl

/-- `Σ_{d ∣ 12} μ(d)`: `μ = +1, −1, −1, +1` at `1, 3, 2, 6` and `0` at `4, 12`, so `(2, 2)`. -/
theorem musum_12 : musum (divisors 12) = (2, 2) := rfl

end TDLean.Factor.Pure
