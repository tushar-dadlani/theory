/-
  TDLean.Factor.PureEval -- **the prime enumeration and evaluation, with no axioms at all.**

  * `decPrime`: primality is decided by the Euclid loop's least-factor search (`p` prime iff
    `lf p = p`);
  * `find`: least witness of a decidable predicate in a range (`find_spec`);
  * `nextPrime n`: the least prime above `n`; the search is bounded by the loop's own
    `primeAbove n ≤ n! + 1`; `nthPrime`: `p₀ = 2`, `pᵢ₊₁ = nextPrime pᵢ`, prime, strictly
    increasing, and **exhaustive**: `primeIdx p` finds `i` with `nthPrime i = p` (`primeIdx_spec`);
  * `eval v = ∏ pᵢ^{vᵢ}` (`Pure.Vec → Nat`): positive, respects graph equality (`eval_respects`),
    **multiplicative** (`eval_mul`), `eval (single i 1) = pᵢ`, and extension gives divisibility
    with the witness's value as cofactor (`eval_extends`);
  * `stageVec`: a stage of the Euclid loop as an exponent vector, with `eval (stageVec S) = ∏ S`,
    and one turn of the loop is `extendBy` by the single new coordinate (`stageVec_step`).

  Guards: `TDLean/Audit/FactorWave12.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.Factor.EuclidLoop
import TDLean.Factor.PureGraph

namespace TDLean.Factor.Pure

open TDLean.Factor.EuclidLoop

/-! ### Small arithmetic, axiom-free -/

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', ← mul_assoc', Nat.mul_comm a b]

theorem mul_mul_mul_comm' (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc', mul_assoc', mul_left_comm' b c d]

theorem pow_add' (p a : Nat) : ∀ b, p ^ (a + b) = p ^ a * p ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, pow_add' p a b, mul_assoc']

theorem pow_pos' {p : Nat} (hp : 0 < p) : ∀ a, 0 < p ^ a
  | 0 => Nat.zero_lt_one
  | a + 1 => by rw [Nat.pow_succ]; exact Nat.mul_le_mul (pow_pos' hp a) hp

theorem mul_pos' {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_le_mul ha hb

/-! ### Deciding primality -/

theorem prime_iff_lf {p : Nat} (h2 : 2 ≤ p) : IsPrime p ↔ lf p = p := by
  constructor
  · intro hp
    match hp.2 (lf p) (lf_spec h2).2.1 with
    | .inl e =>
      have h := (lf_spec h2).1
      rw [e] at h
      exact absurd h (Nat.not_succ_le_self 1)
    | .inr e => exact e
  · intro e
    have h := lf_spec h2
    rw [e] at h
    exact prime_of_least h

/-- **Primality, decided** by the loop's search. -/
def decPrime (p : Nat) : Decidable (IsPrime p) :=
  if h2 : 2 ≤ p then
    match Nat.decEq (lf p) p with
    | isTrue e => isTrue ((prime_iff_lf h2).mpr e)
    | isFalse ne => isFalse fun hp => ne ((prime_iff_lf h2).mp hp)
  else isFalse fun hp => h2 hp.1

/-! ### Bounded search -/

/-- The least `j ∈ [k, k + f]` with `P j` (or `k + f` if none is checked). -/
def find {P : Nat → Prop} (d : ∀ j, Decidable (P j)) : Nat → Nat → Nat
  | k, 0 => k
  | k, f + 1 =>
    match d k with
    | isTrue _ => k
    | isFalse _ => find d (k + 1) f

theorem find_succ {P : Nat → Prop} (d : ∀ j, Decidable (P j)) (k f : Nat) :
    find d k (f + 1) = (match d k with | isTrue _ => k | isFalse _ => find d (k + 1) f) := rfl

theorem find_spec {P : Nat → Prop} (d : ∀ j, Decidable (P j)) :
    ∀ f k q, k ≤ q → q ≤ k + f → P q →
      P (find d k f) ∧ k ≤ find d k f ∧ find d k f ≤ q ∧ ∀ j, k ≤ j → j < find d k f → ¬ P j
  | 0, k, q, h1, h2, hq => by
    have e : q = k := Nat.le_antisymm h2 h1
    subst e
    exact ⟨hq, Nat.le_refl _, Nat.le_refl _,
      fun j h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩
  | f + 1, k, q, h1, h2, hq => by
    rw [find_succ]
    cases d k with
    | isTrue h =>
      exact ⟨h, Nat.le_refl _, h1, fun j h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩
    | isFalse h =>
      have hkq : k + 1 ≤ q := by
        cases Nat.eq_or_lt_of_le h1 with
        | inl e => subst e; exact absurd hq h
        | inr hlt => exact hlt
      have ih := find_spec d f (k + 1) q hkq (by rw [Nat.succ_add]; exact h2) hq
      refine ⟨ih.1, Nat.le_trans (Nat.le_succ k) ih.2.1, ih.2.2.1, fun j hj hjf => ?_⟩
      cases Nat.eq_or_lt_of_le hj with
      | inl e => subst e; exact h
      | inr hlt => exact ih.2.2.2 j hlt hjf

/-! ### The enumeration -/

theorem primeAbove_le (B : Nat) : primeAbove B ≤ fact B + 1 :=
  le_of_dvd' (Nat.zero_lt_succ _) (lf_spec (Nat.succ_le_succ (fact_pos B))).2.1

/-- **The least prime above `n`.** -/
def nextPrime (n : Nat) : Nat := find decPrime (n + 1) (fact n)

theorem nextPrime_spec (n : Nat) :
    IsPrime (nextPrime n) ∧ n < nextPrime n ∧ ∀ j, n < j → j < nextPrime n → ¬ IsPrime j := by
  have hq := primeAbove_spec n
  have h := find_spec decPrime (fact n) (n + 1) (primeAbove n) hq.2
    (by rw [Nat.add_comm (n + 1) (fact n)]
        exact Nat.le_trans (primeAbove_le n)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) _)) hq.1
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **The `i`-th prime**, `p₀ = 2`. -/
def nthPrime : Nat → Nat
  | 0 => 2
  | i + 1 => nextPrime (nthPrime i)

theorem two_prime : IsPrime 2 := (prime_iff_lf (Nat.le_refl 2)).mpr rfl

theorem nthPrime_prime : ∀ i, IsPrime (nthPrime i)
  | 0 => two_prime
  | _ + 1 => (nextPrime_spec _).1

theorem nthPrime_lt_succ (i : Nat) : nthPrime i < nthPrime (i + 1) := (nextPrime_spec _).2.1

theorem nthPrime_mono : ∀ {i j : Nat}, i < j → nthPrime i < nthPrime j
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | i, j + 1, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => rw [e]; exact nthPrime_lt_succ j
    | inr hlt => exact Nat.lt_trans (nthPrime_mono hlt) (nthPrime_lt_succ j)

theorem nthPrime_inj {i j : Nat} (h : nthPrime i = nthPrime j) : i = j := by
  cases Nat.lt_trichotomy i j with
  | inl hlt => exact absurd (h ▸ nthPrime_mono hlt) (Nat.lt_irrefl _)
  | inr h' =>
    cases h' with
    | inl e => exact e
    | inr hgt => exact absurd (h ▸ nthPrime_mono hgt) (Nat.lt_irrefl _)

theorem nthPrime_ge : ∀ i, i + 2 ≤ nthPrime i
  | 0 => Nat.le_refl 2
  | i + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (nthPrime_ge i) (nthPrime_lt_succ i))

/-- The index of `p`: the least `i` with `p ≤ pᵢ`. -/
def primeIdx (p : Nat) : Nat := find (fun i => Nat.decLe p (nthPrime i)) 0 p

theorem idx_aux {p : Nat} (hp : IsPrime p) :
    ∀ r, p ≤ nthPrime r → (∀ j, j < r → ¬ p ≤ nthPrime j) → nthPrime r = p
  | 0, hle, _ => Nat.le_antisymm hp.1 hle
  | i + 1, hle, hmin => by
    have hi : nthPrime i < p := by
      cases Nat.lt_or_ge (nthPrime i) p with
      | inl h => exact h
      | inr h => exact absurd h (hmin i (Nat.lt_succ_self i))
    show nextPrime (nthPrime i) = p
    cases Nat.eq_or_lt_of_le (hle : p ≤ nextPrime (nthPrime i)) with
    | inl e => exact e.symm
    | inr hlt => exact absurd hp ((nextPrime_spec _).2.2 p hi hlt)

/-- **Exhaustion**: every prime is some `pᵢ`, and `primeIdx` finds `i`. -/
theorem primeIdx_spec {p : Nat} (hp : IsPrime p) : nthPrime (primeIdx p) = p := by
  have hb : p ≤ nthPrime p := Nat.le_trans (Nat.le_add_right p 2) (nthPrime_ge p)
  have h := find_spec (fun i => Nat.decLe p (nthPrime i)) p 0 p (Nat.zero_le p)
    (by rw [Nat.zero_add]; exact Nat.le_refl p) hb
  exact idx_aux hp (primeIdx p) h.1 fun j hj => h.2.2.2 j (Nat.zero_le j) hj

theorem nthPrime_pos (i : Nat) : 0 < nthPrime i :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (nthPrime_prime i).1

/-- The first primes, from the search. -/
theorem nthPrime_first : [nthPrime 0, nthPrime 1, nthPrime 2, nthPrime 3, nthPrime 4, nthPrime 5] =
    [2, 3, 5, 7, 11, 13] := by decide

/-! ### Evaluation -/

/-- `∏ⱼ p_{i+j}^{v j}`. -/
def evalFrom : Nat → Vec → Nat
  | _, [] => 1
  | i, a :: v => nthPrime i ^ a * evalFrom (i + 1) v

/-- **The integer of a graph**: `∏ pᵢ^{vᵢ}`. -/
def eval (v : Vec) : Nat := evalFrom 0 v

theorem evalFrom_pos : ∀ i (v : Vec), 0 < evalFrom i v
  | _, [] => Nat.zero_lt_one
  | i, _ :: v => mul_pos' (pow_pos' (nthPrime_pos i) _) (evalFrom_pos (i + 1) v)

theorem evalFrom_mul : ∀ i (v w : Vec), evalFrom i (mul v w) = evalFrom i v * evalFrom i w
  | _, [], _ => (Nat.one_mul _).symm
  | _, _ :: _, [] => (Nat.mul_one _).symm
  | i, a :: v, b :: w => by
    show nthPrime i ^ (a + b) * evalFrom (i + 1) (mul v w) =
      nthPrime i ^ a * evalFrom (i + 1) v * (nthPrime i ^ b * evalFrom (i + 1) w)
    rw [pow_add', evalFrom_mul (i + 1) v w, mul_mul_mul_comm']

/-- **Evaluation is multiplicative.** -/
theorem eval_mul (v w : Vec) : eval (mul v w) = eval v * eval w := evalFrom_mul 0 v w

theorem evalFrom_nil_eqv : ∀ i {w : Vec}, Eqv [] w → evalFrom i w = 1
  | _, [], _ => rfl
  | i, b :: w, h => by
    have ⟨hb, hw⟩ := eqv_nil_cons h
    show nthPrime i ^ b * evalFrom (i + 1) w = 1
    rw [hb, evalFrom_nil_eqv (i + 1) hw, Nat.pow_zero]

theorem evalFrom_respects : ∀ i {v w : Vec}, Eqv v w → evalFrom i v = evalFrom i w
  | i, [], _, h => (evalFrom_nil_eqv i h).symm
  | i, _ :: _, [], h => evalFrom_nil_eqv i (eqv_symm h)
  | i, a :: v, b :: w, h => by
    show nthPrime i ^ a * evalFrom (i + 1) v = nthPrime i ^ b * evalFrom (i + 1) w
    rw [eqv_head h, evalFrom_respects (i + 1) (eqv_tail h)]

/-- **Evaluation respects graph equality.** -/
theorem eval_respects {v w : Vec} (h : Eqv v w) : eval v = eval w := evalFrom_respects 0 h

theorem evalFrom_single : ∀ i j k, evalFrom j (single i k) = nthPrime (j + i) ^ k
  | 0, j, k => Nat.mul_one _
  | i + 1, j, k => by
    show nthPrime j ^ 0 * evalFrom (j + 1) (single i k) = _
    rw [evalFrom_single i (j + 1) k, Nat.pow_zero, Nat.one_mul, Nat.succ_add, Nat.add_succ]

theorem eval_single (i : Nat) : eval (single i 1) = nthPrime i := by
  show evalFrom 0 (single i 1) = nthPrime i
  rw [evalFrom_single, Nat.zero_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- **Extension gives divisibility**, the witness's value being the cofactor. -/
theorem eval_extends (E : CertExt) : eval E.after = eval E.before * eval E.d := by
  rw [eval_respects E.cert, eval_mul]

/-! ### The Euclid loop's stages as vectors -/

/-- A list of primes as an exponent vector. -/
def stageVec : List Nat → Vec
  | [] => []
  | p :: s => mul (single (primeIdx p) 1) (stageVec s)

theorem eval_stageVec : ∀ s : List Nat, AllPrime s → eval (stageVec s) = prod s
  | [], _ => rfl
  | p :: s, ⟨hp, hs⟩ => by
    show eval (mul (single (primeIdx p) 1) (stageVec s)) = p * prod s
    rw [eval_mul, eval_single, primeIdx_spec hp, eval_stageVec s hs]

/-- **One turn of the loop is an extension by one new coordinate.** -/
def stageVecStep (S : Stage) : CertExt :=
  extendBy (stageVec S.primes) (single (primeIdx (stepExt S).p) 1)

theorem stageVec_step (S : Stage) :
    Eqv (stageVecStep S).after (stageVec (S.extend (stepExt S)).primes) :=
  mul_comm _ _

theorem eval_stageVecStep (S : Stage) :
    eval (stageVecStep S).after = prod S.primes * (stepExt S).p := by
  rw [eval_extends]
  show eval (stageVec S.primes) * eval (single (primeIdx (stepExt S).p) 1) = _
  rw [eval_single, primeIdx_spec (stepExt S).prime, eval_stageVec _ S.prime]

/-- The first seven turns of the loop, as vectors. -/
theorem stageVec_seven : norm (stageVec (euclid 7)) =
    [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] := by decide

end TDLean.Factor.Pure
