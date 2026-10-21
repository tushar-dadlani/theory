/-
  TDLean.Factor.Mobius -- **the Möbius function through the INF monoid**.

  `INF = {I, N, F}` (`TDLean.NumberTheory.Sym3`): `I` the identity, `N·N = I`, `F` absorbing. Each
  exponent of a factorisation graph gets its INF symbol (`symOf`: `0 ↦ I`, `1 ↦ N`, `≥ 2 ↦ F`), the
  graph's symbol is their product (`muSym`), and `μ(g) = val (muSym g)` with `val : I ↦ 1, N ↦ −1, F ↦ 0`.

  * `op_*`, `val_op`: INF is a commutative monoid and `val` is multiplicative (by cases, choice-free).
  * `mu_one`, `mu_prime`, `mu_prime_pow`: `μ(1) = 1`, `μ(pᵢ) = −1`, `μ(pᵢ^k) = 0` for `k ≥ 2`.
  * `mu_mul_disjoint`: `μ(ab) = μ(a)μ(b)` for disjoint supports.
  * `mu_eq_zero_iff`: `μ(g) = 0 ↔ ∃ i, 2 ≤ gᵢ`, i.e. iff `g` is not squarefree.
  * `muNat n = μ(ofNat n)` on positive integers; `muNat_mul`: multiplicative for coprime arguments.

  INF classifies exponents at primes that are already given. It does not produce the primes, and it
  sees no sizes; the analytic content of `μ` (e.g. partial sums) depends on the enumeration `i ↦ pᵢ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.Reflection
import TDLean.NumberTheory.Symbols

namespace TDLean.Factor

open TDLean.NumberTheory

namespace INF

open Sym3

/-! ## The INF monoid -/

theorem op_I_left (a : Sym3) : Sym3.op I a = a := by cases a <;> rfl
theorem op_I_right (a : Sym3) : Sym3.op a I = a := by cases a <;> rfl
theorem op_comm (a b : Sym3) : Sym3.op a b = Sym3.op b a := by cases a <;> cases b <;> rfl
theorem op_assoc (a b c : Sym3) : Sym3.op (Sym3.op a b) c = Sym3.op a (Sym3.op b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem op_F_left (a : Sym3) : Sym3.op F a = F := by cases a <;> rfl
theorem op_F_right (a : Sym3) : Sym3.op a F = F := by cases a <;> rfl

/-- `I ↦ 1`, `N ↦ −1`, `F ↦ 0`. -/
def val : Sym3 → Int
  | I => 1
  | N => -1
  | F => 0

theorem val_op (a b : Sym3) : val (Sym3.op a b) = val a * val b := by cases a <;> cases b <;> rfl

theorem val_eq_zero_iff (a : Sym3) : val a = 0 ↔ a = F := by
  cases a
  · exact ⟨fun h => absurd h (by decide), fun h => Sym3.noConfusion h⟩
  · exact ⟨fun h => absurd h (by decide), fun h => Sym3.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The INF symbol of an exponent. -/
def symOf : Nat → Sym3
  | 0 => I
  | 1 => N
  | _ + 2 => F

theorem symOf_add {x y : Nat} (h : x = 0 ∨ y = 0) : symOf (x + y) = Sym3.op (symOf x) (symOf y) := by
  rcases h with h | h
  · subst h; rw [Nat.zero_add]; exact (op_I_left _).symm
  · subst h; rw [Nat.add_zero]; exact (op_I_right _).symm

theorem symOf_eq_F {k : Nat} (h : 2 ≤ k) : symOf k = F := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rfl

theorem symOf_F_iff (k : Nat) : symOf k = F ↔ 2 ≤ k := by
  refine ⟨fun h => ?_, symOf_eq_F⟩
  match k, h with
  | j + 2, _ => exact Nat.le_add_left 2 j

/-- `∏_{i<n} f i` in INF. -/
def prodSym (f : Nat → Sym3) : Nat → Sym3
  | 0 => I
  | n + 1 => Sym3.op (prodSym f n) (f n)

theorem prodSym_stable (f : Nat → Sym3) {n : Nat} (h : ∀ i, n ≤ i → f i = I) : ∀ k, prodSym f (n + k) = prodSym f n
  | 0 => rfl
  | k + 1 => by
    show Sym3.op (prodSym f (n + k)) (f (n + k)) = prodSym f n
    rw [prodSym_stable f h k, h (n + k) (Nat.le_add_right n k), op_I_right]

theorem prodSym_congr {f g : Nat → Sym3} : ∀ n, (∀ i, i < n → f i = g i) → prodSym f n = prodSym g n
  | 0, _ => rfl
  | n + 1, h => by
    show Sym3.op (prodSym f n) (f n) = Sym3.op (prodSym g n) (g n)
    rw [prodSym_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem prodSym_mul (f g : Nat → Sym3) : ∀ n, prodSym (fun i => Sym3.op (f i) (g i)) n = Sym3.op (prodSym f n) (prodSym g n)
  | 0 => rfl
  | n + 1 => by
    show Sym3.op (prodSym (fun i => Sym3.op (f i) (g i)) n) (Sym3.op (f n) (g n)) =
      Sym3.op (Sym3.op (prodSym f n) (f n)) (Sym3.op (prodSym g n) (g n))
    rw [prodSym_mul f g n, op_assoc, op_assoc, ← op_assoc (f n), op_comm (f n) (prodSym g n), op_assoc]

/-- The product is `F` iff some factor is `F`. -/
theorem prodSym_F_iff (f : Nat → Sym3) : ∀ n, prodSym f n = F ↔ ∃ i, i < n ∧ f i = F
  | 0 => ⟨fun h => Sym3.noConfusion h, fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1 => by
    show Sym3.op (prodSym f n) (f n) = F ↔ _
    constructor
    · intro h
      cases hp : prodSym f n with
      | F => obtain ⟨i, hi, hf⟩ := (prodSym_F_iff f n).mp hp; exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩
      | I => rw [hp, op_I_left] at h; exact ⟨n, Nat.lt_succ_self n, h⟩
      | N => cases hf : f n with
        | F => exact ⟨n, Nat.lt_succ_self n, hf⟩
        | I => rw [hp, hf] at h; exact Sym3.noConfusion h
        | N => rw [hp, hf] at h; exact Sym3.noConfusion h
    · rintro ⟨i, hi, hf⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [(prodSym_F_iff f n).mpr ⟨i, hi, hf⟩, op_F_left]
      · rw [← hi, hf, op_F_right]

end INF

open INF

namespace FactorGraph

/-! ## μ on factorisation graphs -/

/-- The symbol `∏_{i<n} symOf(gᵢ)` at any stage bound. -/
theorem muSym_stage {g : FactorGraph} {n m : Nat} (hn : InStage n g) (hm : InStage m g) :
    prodSym (fun i => symOf (exp g i)) n = prodSym (fun i => symOf (exp g i)) m := by
  have h1 : ∀ i, n ≤ i → symOf (exp g i) = Sym3.I := fun i hi => by rw [hn i hi]; rfl
  have h2 : ∀ i, m ≤ i → symOf (exp g i) = Sym3.I := fun i hi => by rw [hm i hi]; rfl
  rw [← prodSym_stable _ h1 m, ← prodSym_stable _ h2 n, Nat.add_comm]

/-- **The INF symbol of a graph.** -/
def muSym (g : FactorGraph) : Sym3 :=
  Quotient.lift (fun a : Rep => prodSym (fun i => symOf (a.e i)) a.len) (fun a b h => by
    have e : mk a = mk b := Quotient.sound h
    show prodSym (fun i => symOf (exp (mk a) i)) a.len = prodSym (fun i => symOf (exp (mk b) i)) b.len
    have hb : InStage b.len (mk a) := e ▸ b.vanish
    rw [muSym_stage (g := mk a) a.vanish hb, e]) g

theorem muSym_eq {g : FactorGraph} {n : Nat} (hn : InStage n g) : muSym g = prodSym (fun i => symOf (exp g i)) n := by
  induction g using Quotient.ind with
  | _ a => exact muSym_stage (g := mk a) a.vanish hn

/-- **The Möbius function**: `μ(g) = val (muSym g)`. -/
def mu (g : FactorGraph) : Int := val (muSym g)

theorem mu_one : mu 1 = 1 := by
  show val (muSym 1) = 1
  rw [muSym_eq (g := 1) (n := 0) (fun _ _ => rfl)]; rfl

theorem single_stage (i k : Nat) : InStage (i + 1) (single i k) := fun j hj => by
  rw [exp_single, if_neg (by omega)]

theorem muSym_single (i k : Nat) : muSym (single i k) = symOf k := by
  rw [muSym_eq (single_stage i k)]
  show Sym3.op (prodSym (fun j => symOf (exp (single i k) j)) i) (symOf (exp (single i k) i)) = symOf k
  rw [prodSym_congr (g := fun _ => Sym3.I) i (fun j hj => by
      show symOf (exp (single i k) j) = Sym3.I; rw [exp_single, if_neg (Nat.ne_of_lt hj)]; rfl)]
  have h1 : prodSym (fun _ => Sym3.I) i = Sym3.I := by
    induction i with
    | zero => rfl
    | succ k ih => show Sym3.op (prodSym (fun _ => Sym3.I) k) Sym3.I = Sym3.I; rw [ih]; rfl
  rw [h1, op_I_left, exp_single, if_pos rfl]

/-- `μ(pᵢ) = −1`. -/
theorem mu_prime (i : Nat) : mu (single i 1) = -1 := by
  show val (muSym (single i 1)) = -1; rw [muSym_single]; rfl

/-- `μ(pᵢ^k) = 0` for `k ≥ 2`. -/
theorem mu_prime_pow (i : Nat) {k : Nat} (hk : 2 ≤ k) : mu (single i k) = 0 := by
  show val (muSym (single i k)) = 0; rw [muSym_single, symOf_eq_F hk]; rfl

/-- **Multiplicativity on disjoint supports.** -/
theorem mu_mul_disjoint {a b : FactorGraph} (h : ∀ i, exp a i = 0 ∨ exp b i = 0) : mu (a * b) = mu a * mu b := by
  obtain ⟨n, hn⟩ := bounded a
  obtain ⟨m, hm⟩ := bounded b
  have hn' : InStage (n + m) a := fun i hi => hn i (by omega)
  have hm' : InStage (n + m) b := fun i hi => hm i (by omega)
  have hab : InStage (n + m) (a * b) := fun i hi => by rw [exp_mul', hn' i hi, hm' i hi]
  show val (muSym (a * b)) = val (muSym a) * val (muSym b)
  rw [muSym_eq hab, muSym_eq hn', muSym_eq hm', ← val_op, ← prodSym_mul]
  congr 1
  exact prodSym_congr _ fun i _ => by rw [exp_mul']; exact symOf_add (h i)

/-- **`μ(g) = 0` iff `g` is not squarefree.** -/
theorem mu_eq_zero_iff (g : FactorGraph) : mu g = 0 ↔ ∃ i, 2 ≤ exp g i := by
  obtain ⟨n, hn⟩ := bounded g
  show val (muSym g) = 0 ↔ _
  rw [val_eq_zero_iff, muSym_eq hn, prodSym_F_iff]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, (symOf_F_iff _).mp hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Nat.lt_of_not_le fun hni => ?_, symOf_eq_F hi⟩
    rw [hn i hni] at hi; exact absurd hi (by decide)

/-! ## μ on positive integers -/

/-- `μ(n) = μ(ofNat n)`. -/
def muNat (n : Nat) : Int := mu (ofNat n)

theorem ofNat_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) : ofNat (m * n) = ofNat m * ofNat n :=
  eval_injective (by rw [eval_ofNat _ (Nat.mul_pos hm hn), eval_mul, eval_ofNat m hm, eval_ofNat n hn])

/-- **`μ(mn) = μ(m)μ(n)` for coprime `m, n`.** -/
theorem muNat_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hg : Nat.gcd m n = 1) : muNat (m * n) = muNat m * muNat n := by
  unfold muNat
  rw [ofNat_mul hm hn]
  refine mu_mul_disjoint fun i => ?_
  by_cases h1 : exp (ofNat m) i = 0
  · exact Or.inl h1
  · refine Or.inr ?_
    by_cases h2 : exp (ofNat n) i = 0
    · exact h2
    · exfalso
      have a1 := ZGraph.prime_dvd_eval (a := ofNat m) (i := i) (by omega)
      have a2 := ZGraph.prime_dvd_eval (a := ofNat n) (i := i) (by omega)
      rw [eval_ofNat m hm] at a1; rw [eval_ofNat n hn] at a2
      have := Nat.dvd_gcd a1 a2
      rw [hg] at this
      exact absurd (Nat.le_of_dvd Nat.one_pos this) (Nat.not_le_of_lt (nthPrime_prime i).one_lt)

theorem eval_single (i k : Nat) : eval (single i k) = nthPrime i ^ k := by
  rw [eval_eq (single_stage i k)]
  show prodTo (fac (single i k)) i * fac (single i k) i = nthPrime i ^ k
  rw [prodTo_congr (g := fun _ => 1) i (fun j hj => by
      show nthPrime j ^ exp (single i k) j = 1; rw [exp_single, if_neg (Nat.ne_of_lt hj)]; rfl)]
  have h1 : prodTo (fun _ => 1) i = 1 := by
    induction i with
    | zero => rfl
    | succ k ih => show prodTo (fun _ => 1) k * 1 = 1; rw [ih]
  show prodTo (fun _ => 1) i * (nthPrime i ^ exp (single i k) i) = nthPrime i ^ k
  rw [h1, exp_single, if_pos rfl, Nat.one_mul]

theorem ofNat_prime_pow (i k : Nat) : ofNat (nthPrime i ^ k) = single i k :=
  eval_injective (by rw [eval_ofNat _ (Nat.pow_pos (nthPrime_prime i).pos), eval_single])

theorem muNat_one : muNat 1 = 1 := by
  unfold muNat; rw [show ofNat 1 = 1 from eval_injective (by rw [eval_ofNat 1 Nat.one_pos, eval_one])]; exact mu_one

/-- **`μ(p) = −1`** for every prime `p`. -/
theorem muNat_prime {p : Nat} (hp : p.Prime) : muNat p = -1 := by
  unfold muNat
  rw [← primeIdx_spec hp, ← Nat.pow_one (nthPrime (primeIdx p)), ofNat_prime_pow]
  exact mu_prime _

/-- **`μ(p^k) = 0`** for every prime `p` and `k ≥ 2`. -/
theorem muNat_prime_pow {p k : Nat} (hp : p.Prime) (hk : 2 ≤ k) : muNat (p ^ k) = 0 := by
  unfold muNat
  rw [← primeIdx_spec hp, ofNat_prime_pow]
  exact mu_prime_pow _ hk

end FactorGraph

end TDLean.Factor
