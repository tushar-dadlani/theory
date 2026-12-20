/-
  TDLean.Factor.EvaluationCore -- **graphs as positive integers, without Mathlib** (core layer).

  The Mathlib-free part of `TDLean.Factor.Evaluation`, under the same names: finite products
  `prodTo`, `eval g = ∏_{i<len} pᵢ^{gᵢ}` (`eval_eq`, `eval_one`, `eval_mul`, `eval_pos`,
  `eval_primorial`, `eval_split`), **A8** `extends_iff_dvd_eval`, **P7** `eval_injective`, the
  index `primeIdx` and the inverse `ofNat` with `eval_ofNat`; also `ZGraph.prime_dvd_eval`,
  `ZGraph.exp_pos_of_dvd` and `ZGraph.ofNat_eval` (stated over `FactorGraph` only; formerly in
  `TDLean.Factor.Reflection`). Primality is `EuclidLoop.IsPrime`; the `Nat.Prime` forms
  (`prime_dvd_of_dvd_pow`, `not_dvd_prodTo`, `exp_le_of_dvd`, `primeIdx_spec`) and `evalEquiv`
  stay in `TDLean.Factor.Evaluation`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.GraphCore
import TDLean.Factor.PrimesCore

namespace TDLean.Factor

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## Finite products -/

/-- `∏_{i<n} f i`. -/
def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodTo f n * f n

theorem prodTo_stable (f : Nat → Nat) {n : Nat} (h : ∀ i, n ≤ i → f i = 1) : ∀ k, prodTo f (n + k) = prodTo f n
  | 0 => rfl
  | k + 1 => by
    show prodTo f (n + k) * f (n + k) = prodTo f n
    rw [prodTo_stable f h k, h (n + k) (Nat.le_add_right n k), Nat.mul_one]

theorem prodTo_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → prodTo f n = prodTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show prodTo f n * f n = prodTo g n * g n
    rw [prodTo_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem prodTo_mul (f g : Nat → Nat) : ∀ n, prodTo (fun i => f i * g i) n = prodTo f n * prodTo g n
  | 0 => rfl
  | n + 1 => by
    show prodTo (fun i => f i * g i) n * (f n * g n) = prodTo f n * f n * (prodTo g n * g n)
    rw [prodTo_mul f g n, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm (f n)]

theorem prodTo_pos {f : Nat → Nat} (h : ∀ i, 0 < f i) : ∀ n, 0 < prodTo f n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (prodTo_pos h n) (h n)

theorem prodTo_dvd {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ∣ g i) → prodTo f n ∣ prodTo g n
  | 0, _ => Nat.dvd_refl 1
  | n + 1, h => Nat.mul_dvd_mul (prodTo_dvd n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

/-- Pulling out factor `i`. -/
theorem prodTo_split (f : Nat → Nat) (i : Nat) : ∀ n, i < n →
    prodTo f n = f i * prodTo (fun j => if j = i then 1 else f j) n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show prodTo f n * f n = f i * (prodTo (fun j => if j = i then 1 else f j) n * (if n = i then 1 else f n))
    by_cases hni : n = i
    · subst hni
      rw [if_pos rfl, Nat.mul_one, Nat.mul_comm, prodTo_congr (g := fun j => if j = n then 1 else f j) n
        (fun j hj => by show f j = (if j = n then 1 else f j); rw [if_neg (Nat.ne_of_lt hj)])]
    · rw [if_neg hni, prodTo_split f i n (by omega), Nat.mul_assoc]

/-- Distinct primes: a prime dividing a prime equals it. -/
theorem isPrime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with e | e
  · have := hp.1; omega
  · exact e

/-- A prime dividing a power divides the base. -/
theorem prime_dvd_of_dvd_pow_core {q p : Nat} (hq : IsPrime q) : ∀ k, q ∣ p ^ k → q ∣ p
  | 0, h => absurd (Nat.le_of_dvd Nat.one_pos h) (Nat.not_le_of_lt (show 1 < q from hq.1))
  | k + 1, h => by
    rcases isPrime_dvd_mul hq (show q ∣ p ^ k * p from h) with h1 | h1
    · exact prime_dvd_of_dvd_pow_core hq k h1
    · exact h1

theorem not_dvd_prodTo_core {q : Nat} (hq : IsPrime q) {f : Nat → Nat} : ∀ n, (∀ j, j < n → ¬ q ∣ f j) → ¬ q ∣ prodTo f n
  | 0, _, h => absurd (Nat.le_of_dvd Nat.one_pos h) (Nat.not_le_of_lt (show 1 < q from hq.1))
  | n + 1, H, h => by
    rcases isPrime_dvd_mul hq (show q ∣ prodTo f n * f n from h) with h1 | h1
    · exact not_dvd_prodTo_core hq n (fun j hj => H j (Nat.lt_succ_of_lt hj)) h1
    · exact H n (Nat.lt_succ_self n) h1

/-- `b < a`, `2 ≤ p` ⇒ `p^b < p^a`. -/
theorem pow_lt_pow_of_lt {p a b : Nat} (hp : 2 ≤ p) (h : b < a) : p ^ b < p ^ a := by
  induction a with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ a ih =>
    have hpos : 0 < p ^ a := Nat.pow_pos (by omega)
    have hstep : p ^ a < p ^ (a + 1) := by
      rw [Nat.pow_succ]
      have : p ^ a * 2 ≤ p ^ a * p := Nat.mul_le_mul_left _ hp
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact Nat.lt_trans (ih h') hstep
    · rw [h']; exact hstep

/-- `p^a ∣ p^b · R`, `p ∤ R` ⇒ `a ≤ b`. -/
theorem exp_le_of_dvd_core {p a b R : Nat} (hp : IsPrime p) (hR : ¬ p ∣ R) (hRpos : 0 < R) (h : p ^ a ∣ p ^ b * R) : a ≤ b := by
  have hg : Nat.Coprime p R := by
    rcases hp.2 _ (Nat.gcd_dvd_left p R) with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ Nat.gcd_dvd_right p R) hR
  have h2 : p ^ a ∣ p ^ b := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left a hg) h
  refine Nat.le_of_not_lt fun hlt => ?_
  have := Nat.le_of_dvd (Nat.pow_pos (show 0 < p by have := hp.1; omega)) h2
  exact absurd this (Nat.not_le_of_lt (pow_lt_pow_of_lt hp.1 hlt))

/-! ## Evaluation -/

namespace FactorGraph

/-- The factor of index `i`. -/
abbrev fac (g : FactorGraph) (i : Nat) : Nat := nthPrime i ^ exp g i

def evalRep (a : Rep) : Nat := prodTo (fun i => nthPrime i ^ a.e i) a.len

theorem prodTo_stage {g : FactorGraph} {n m : Nat} (hn : InStage n g) (hm : InStage m g) :
    prodTo (fac g) n = prodTo (fac g) m := by
  have h1 : ∀ i, n ≤ i → fac g i = 1 := fun i hi => by show nthPrime i ^ exp g i = 1; rw [hn i hi]; rfl
  have h2 : ∀ i, m ≤ i → fac g i = 1 := fun i hi => by show nthPrime i ^ exp g i = 1; rw [hm i hi]; rfl
  rw [← prodTo_stable _ h1 m, ← prodTo_stable _ h2 n, Nat.add_comm]

/-- **Evaluation** `g ↦ ∏ pᵢ^{gᵢ}`. -/
def eval (g : FactorGraph) : Nat :=
  Quotient.lift evalRep (fun a b h => by
    have e : mk a = mk b := Quotient.sound h
    show prodTo (fac (mk a)) a.len = prodTo (fac (mk b)) b.len
    have hb : InStage b.len (mk a) := e ▸ b.vanish
    rw [prodTo_stage (g := mk a) a.vanish hb, e]) g

/-- Any stage bound computes the evaluation. -/
theorem eval_eq {g : FactorGraph} {n : Nat} (hn : InStage n g) : eval g = prodTo (fac g) n := by
  induction g using Quotient.ind with
  | _ a => exact prodTo_stage (g := mk a) a.vanish hn

theorem eval_pos (g : FactorGraph) : 0 < eval g := by
  obtain ⟨n, hn⟩ := bounded g
  rw [eval_eq hn]; exact prodTo_pos (fun i => Nat.pow_pos (show 0 < nthPrime i by have := (nthPrime_isPrime i).1; omega)) n

theorem eval_one : eval 1 = 1 := eval_eq (g := 1) (n := 0) (fun _ _ => rfl)

theorem eval_mul (g h : FactorGraph) : eval (g * h) = eval g * eval h := by
  obtain ⟨n, hn⟩ := bounded g
  obtain ⟨m, hm⟩ := bounded h
  have hn' : InStage (n + m) g := fun i hi => hn i (by omega)
  have hm' : InStage (n + m) h := fun i hi => hm i (by omega)
  have hgh : InStage (n + m) (g * h) := fun i hi => by rw [exp_mul', hn' i hi, hm' i hi]
  rw [eval_eq hgh, eval_eq hn', eval_eq hm', ← prodTo_mul]
  exact prodTo_congr _ fun i _ => by show nthPrime i ^ exp (g * h) i = _; rw [exp_mul', Nat.pow_add]

/-- **P6**: the primorial graph is the product of the first `n` primes. -/
theorem eval_primorial (n : Nat) : eval (primorial n) = prodTo nthPrime n := by
  rw [eval_eq (primorial_stage n).1]
  exact prodTo_congr _ fun i hi => by show nthPrime i ^ exp (primorial n) i = _; rw [(primorial_stage n).2.2 i hi, Nat.pow_one]

/-- **The `pᵢ`-part**: `eval g = pᵢ^{gᵢ} · rest`, `pᵢ ∤ rest`, `rest > 0`. -/
theorem eval_split (g : FactorGraph) (i : Nat) : ∃ R, eval g = nthPrime i ^ exp g i * R ∧ ¬ nthPrime i ∣ R ∧ 0 < R := by
  obtain ⟨n, hn⟩ := bounded g
  have hn' : InStage (n + i + 1) g := fun j hj => hn j (by omega)
  refine ⟨prodTo (fun j => if j = i then 1 else fac g j) (n + i + 1), ?_, ?_, ?_⟩
  · rw [eval_eq hn']; exact prodTo_split (fac g) i _ (by omega)
  · refine not_dvd_prodTo_core (nthPrime_isPrime i) _ fun j _ hd => ?_
    by_cases hji : j = i
    · rw [if_pos hji] at hd; exact absurd (Nat.le_of_dvd Nat.one_pos hd) (Nat.not_le_of_lt (show 1 < nthPrime i from (nthPrime_isPrime i).1))
    · rw [if_neg hji] at hd
      have h1 := prime_dvd_of_dvd_pow_core (nthPrime_isPrime i) _ hd
      have h2 := isPrime_eq_of_dvd (nthPrime_isPrime i) (nthPrime_isPrime j) h1
      exact hji (nthPrime_injective h2).symm
  · exact prodTo_pos (fun j => by split; exact Nat.one_pos; exact Nat.pow_pos (show 0 < nthPrime j by have := (nthPrime_isPrime j).1; omega)) _

/-- **A8: extension is divisibility.** -/
theorem extends_iff_dvd_eval (a b : FactorGraph) : Extends a b ↔ eval a ∣ eval b := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := bounded a
    obtain ⟨m, hm⟩ := bounded b
    have hn' : InStage (n + m) a := fun i hi => hn i (by omega)
    have hm' : InStage (n + m) b := fun i hi => hm i (by omega)
    rw [eval_eq hn', eval_eq hm']
    exact prodTo_dvd _ fun i _ => Nat.pow_dvd_pow _ (h i)
  · intro h i
    obtain ⟨Ra, ea, _, _⟩ := eval_split a i
    obtain ⟨Rb, eb, hRb, hRpos⟩ := eval_split b i
    have h1 : nthPrime i ^ exp a i ∣ eval a := ⟨Ra, ea⟩
    exact exp_le_of_dvd_core (nthPrime_isPrime i) hRb hRpos (eb ▸ Nat.dvd_trans h1 h)

/-- **P7: evaluation is injective** (unique factorisation). -/
theorem eval_injective {a b : FactorGraph} (h : eval a = eval b) : a = b :=
  extends_antisymm ((extends_iff_dvd_eval a b).mpr (h ▸ Nat.dvd_refl _)) ((extends_iff_dvd_eval b a).mpr (h ▸ Nat.dvd_refl _))

/-! ## The inverse -/

/-- The index of a prime `q`: `nthPrime (primeIdx q) = q`. -/
def primeIdx (q : Nat) : Nat := bfind (fun j => Nat.beq (nthPrime j) q) 0 q

theorem primeIdx_spec_core {q : Nat} (hq : IsPrime q) : nthPrime (primeIdx q) = q := by
  obtain ⟨i, hi⟩ := nthPrime_surj_core hq
  have hiq : i ≤ q := by have := nthPrime_ge i; omega
  have h := bfind_spec (fun j => Nat.beq (nthPrime j) q) q 0 i (Nat.zero_le _) (by omega) (by show Nat.beq (nthPrime i) q = true; rw [hi]; exact Nat.beq_refl q)
  exact Nat.eq_of_beq_eq_true h.1

/-- **From a positive integer to its graph**, by least-prime-factor recursion. -/
def ofNat (n : Nat) : FactorGraph :=
  if h : 2 ≤ n then
    have : n / ldiv n < n := Nat.div_lt_self (by omega) (ldiv_spec h).2.1
    ofNat (n / ldiv n) * single (primeIdx (ldiv n)) 1
  else 1

theorem eval_single_one (i : Nat) : eval (single i 1) = nthPrime i := by
  rw [eval_eq (g := single i 1) (n := i + 1) (fun j hj => by rw [exp_single, if_neg (by omega)])]
  show prodTo (fac (single i 1)) i * fac (single i 1) i = nthPrime i
  rw [prodTo_congr (g := fun _ => 1) i (fun j hj => by
      show nthPrime j ^ exp (single i 1) j = 1; rw [exp_single, if_neg (Nat.ne_of_lt hj)]; rfl)]
  have h1 : prodTo (fun _ => 1) i = 1 := by
    induction i with
    | zero => rfl
    | succ k ih => show prodTo (fun _ => 1) k * 1 = 1; rw [ih]
  show prodTo (fun _ => 1) i * (nthPrime i ^ exp (single i 1) i) = nthPrime i
  rw [h1, exp_single, if_pos rfl, Nat.pow_one, Nat.one_mul]

theorem eval_ofNat : ∀ n, 0 < n → eval (ofNat n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    unfold ofNat
    by_cases h : 2 ≤ n
    · rw [dif_pos h, eval_mul, eval_single_one, primeIdx_spec_core (ldiv_isPrime h)]
      obtain ⟨hd, h2, _⟩ := ldiv_spec h
      have hlt : n / ldiv n < n := Nat.div_lt_self (by omega) h2
      have hpos : 0 < n / ldiv n := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      rw [ih _ hlt hpos]
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
    · rw [dif_neg h, eval_one]; omega

end FactorGraph

namespace ZGraph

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


theorem ofNat_eval (g : FactorGraph) : FactorGraph.ofNat (FactorGraph.eval g) = g :=
  FactorGraph.eval_injective (FactorGraph.eval_ofNat _ (FactorGraph.eval_pos g))


end ZGraph

end TDLean.Factor
