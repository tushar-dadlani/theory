/-
  TDLean.Factor.EuclidLoop -- **the Euclid loop, with no axioms at all**: not `Classical.choice`,
  not `propext`, not `Quot.sound`.

  The loop runs between a domain and a codomain:

  * the **operand** is a stage `s`, a list of distinct primes found so far;
  * the **operator** `step s` is the least factor `≥ 2` of `∏ s + 1`;
  * its output is a **certified extension** (`PrimeExt s`): a prime `p`, the witness `p ∣ ∏ s + 1`,
    and the proof that `p` is not in `s`;
  * the output is fed back as the next operand, `p :: s` (`euclid`).

  From the empty stage: `∏ [] + 1 = 2`, then `2 + 1 = 3` -- so `3` comes out of `1` and `2` --
  then `2·3 + 1 = 7`, `2·3·7 + 1 = 43`, `1807 = 13·139`, `23479 = 53·443`, `1244335 = 5·248867`:
  the Euclid–Mullin sequence `2, 3, 7, 43, 13, 53, 5, …`, checked by the kernel (`euclid_seven`).
  It finds a *new* prime each time, not the *next* one (`5` comes seventh).

  The same operator on `B! + 1` gives a prime above any bound `B` (`primeAbove`).

  **How propext is avoided.** In core Lean, `omega`, `simp`, every `%`/`/` lemma, `Nat.mul_assoc`,
  `Nat.dvd_trans` and even `Nat.succ_ne_zero` carry `propext`. So this file proves its own small
  lemmas from the order lemmas that are axiom-free, and decides divisibility by *oracle proposes,
  kernel checks*: the built-in `n / k` only suggests a quotient `q`; the bracket
  `k·q ≤ n < k·(q+1)` and `k·q = n` are checked by comparison, and uniqueness of the quotient
  (`quot_unique`, pure order reasoning) settles `k ∣ n` either way. No fact about `/` is used;
  a slow search covers the (never taken) case where the bracket fails.

  Guards: `TDLean/Audit/FactorWave9.lean` (every headline: "does not depend on any axioms").
-/

namespace TDLean.Factor.EuclidLoop

/-! ### A small arithmetic kit, axiom-free -/

theorem succ_ne_zero' (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

theorem dvd_refl' (n : Nat) : n ∣ n := ⟨1, (Nat.mul_one n).symm⟩

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c :=
  match h1, h2 with
  | ⟨x, hx⟩, ⟨y, hy⟩ => ⟨x * y, by rw [hy, hx, mul_assoc']⟩

theorem dvd_mul_left' (a b : Nat) : a ∣ b * a := ⟨b, Nat.mul_comm b a⟩

theorem one_le_of_ne_zero {c : Nat} (h : c ≠ 0) : 1 ≤ c := Nat.pos_of_ne_zero h

/-- `k ∣ n`, `0 < n` ⇒ `k ≤ n`. -/
theorem le_of_dvd' {k n : Nat} (hn : 0 < n) (h : k ∣ n) : k ≤ n :=
  match h with
  | ⟨c, hc⟩ => by
    have hc0 : c ≠ 0 := fun e => by
      rw [e, Nat.mul_zero] at hc
      rw [hc] at hn
      exact Nat.lt_irrefl 0 hn
    have := Nat.mul_le_mul_left k (one_le_of_ne_zero hc0)
    rw [Nat.mul_one, ← hc] at this
    exact this

/-- **Uniqueness of the quotient**: inside the bracket `k·q ≤ n < k·(q+1)`, `n = k·c` forces `c = q`. -/
theorem quot_unique {k n q c : Nat} (h1 : k * q ≤ n) (h2 : n < k * (q + 1)) (hc : n = k * c) :
    c = q := by
  have hk : 0 < k := by
    cases k with
    | zero => rw [Nat.zero_mul] at h2; exact absurd h2 (Nat.not_lt_zero n)
    | succ k => exact Nat.zero_lt_succ k
  apply Nat.le_antisymm
  · -- `c ≤ q`: otherwise `k·(q+1) ≤ k·c = n`.
    cases Nat.lt_or_ge q c with
    | inl hlt =>
      have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
      rw [← hc] at this
      exact absurd (Nat.lt_of_lt_of_le h2 this) (Nat.lt_irrefl n)
    | inr hge => exact hge
  · -- `q ≤ c`: otherwise `n = k·c < k·c + k = k·(c+1) ≤ k·q ≤ n`.
    cases Nat.lt_or_ge c q with
    | inl hlt =>
      have h3 := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ, ← hc] at h3
      have h4 : n < n + k := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.add_le_add_left hk n)
      exact absurd (Nat.lt_of_lt_of_le h4 (Nat.le_trans h3 h1)) (Nat.lt_irrefl n)
    | inr hge => exact hge

/-- **Euclid's core**: a divisor `≥ 2` of `P` does not divide `P + 1`. -/
theorem not_dvd_succ {p P : Nat} (hp : 2 ≤ p) (h1 : p ∣ P) (h2 : p ∣ P + 1) : False :=
  match h1, h2 with
  | ⟨a, ha⟩, ⟨b, hb⟩ => by
    cases Nat.lt_or_ge a b with
    | inl hlt =>
      -- `P + 1 = p·b ≥ p·(a+1) = P + p ≥ P + 2`.
      have h3 := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ, ← ha, ← hb] at h3
      have h4 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hp P) h3)
      exact Nat.not_succ_le_self P h4
    | inr hge =>
      -- `P + 1 = p·b ≤ p·a = P`.
      have h3 := Nat.mul_le_mul_left p hge
      rw [← ha, ← hb] at h3
      exact Nat.not_succ_le_self P h3

/-! ### Deciding divisibility: oracle proposes, kernel checks -/

/-- The slow fallback: is there `c < m` with `k·c = n`? -/
def srch (k n : Nat) : (m : Nat) → Decidable (∃ c, c < m ∧ k * c = n)
  | 0 => isFalse fun ⟨_, hc, _⟩ => Nat.not_lt_zero _ hc
  | m + 1 =>
    match srch k n m with
    | isTrue h => isTrue (match h with | ⟨c, hc, he⟩ => ⟨c, Nat.lt_succ_of_le (Nat.le_of_lt hc), he⟩)
    | isFalse h =>
      if he : k * m = n then isTrue ⟨m, Nat.lt_succ_self m, he⟩
      else isFalse fun ⟨c, hc, hce⟩ =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with
        | .inl e => he (e ▸ hce)
        | .inr hlt => h ⟨c, hlt, hce⟩

/-- A witness of `k ∣ n` can be taken `≤ n`. -/
theorem small_witness {k n c : Nat} (hc : n = k * c) : ∃ c', c' < n + 1 ∧ k * c' = n := by
  cases k with
  | zero => exact ⟨0, Nat.zero_lt_succ n, by rw [hc, Nat.zero_mul, Nat.zero_mul]⟩
  | succ k =>
    refine ⟨c, Nat.lt_succ_of_le ?_, hc.symm⟩
    have := Nat.mul_le_mul_right c (Nat.succ_le_succ (Nat.zero_le k))
    rw [Nat.one_mul, ← hc] at this
    exact this

def slowDvd (k n : Nat) : Decidable (k ∣ n) :=
  match srch k n (n + 1) with
  | isTrue h => isTrue (match h with | ⟨c, _, he⟩ => ⟨c, he.symm⟩)
  | isFalse h => isFalse fun ⟨_, hc⟩ => h (small_witness hc)

/-- **Divisibility, decided**: the quotient `n / k` is only a suggestion, checked by comparison. -/
def decDvd (k n : Nat) : Decidable (k ∣ n) :=
  if hb : k * (n / k) ≤ n ∧ n < k * (n / k + 1) then
    if he : k * (n / k) = n then isTrue ⟨n / k, he.symm⟩
    else isFalse fun ⟨c, hc⟩ => he (by rw [← quot_unique hb.1 hb.2 hc]; exact hc.symm)
  else slowDvd k n

/-! ### The operator: least factor `≥ 2`, by search -/

/-- Search `k, k+1, …` (fuel `f`) for a divisor of `n`; `n` itself when the fuel runs out. -/
def lfAux (n : Nat) : Nat → Nat → Nat
  | _, 0 => n
  | k, f + 1 =>
    match decDvd k n with
    | isTrue _ => k
    | isFalse _ => lfAux n (k + 1) f

/-- **The least factor `≥ 2`** of `n`. -/
def lf (n : Nat) : Nat := lfAux n 2 n

/-- What the search returns: a divisor `≥ 2` with no divisor `≥ 2` below it. -/
def LeastFactor (n r : Nat) : Prop := 2 ≤ r ∧ r ∣ n ∧ ∀ j, 2 ≤ j → j < r → ¬ j ∣ n

theorem lfAux_spec {n : Nat} (hn : 2 ≤ n) :
    ∀ f k, 2 ≤ k → n ≤ k + f → (∀ j, 2 ≤ j → j < k → ¬ j ∣ n) → LeastFactor n (lfAux n k f)
  | 0, k, _, hnk, hmin => ⟨hn, dvd_refl' n, fun j hj hjn => hmin j hj (Nat.lt_of_lt_of_le hjn hnk)⟩
  | f + 1, k, hk, hnk, hmin => by
    show LeastFactor n (match decDvd k n with | isTrue _ => k | isFalse _ => lfAux n (k + 1) f)
    cases decDvd k n with
    | isTrue h => exact ⟨hk, h, hmin⟩
    | isFalse h =>
      refine lfAux_spec hn f (k + 1) (Nat.le_succ_of_le hk) ?_ ?_
      · rw [Nat.succ_add]; exact hnk
      · intro j hj hjk
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with
        | inl e => rw [e]; exact h
        | inr hlt => exact hmin j hj hlt

theorem lf_spec {n : Nat} (hn : 2 ≤ n) : LeastFactor n (lf n) :=
  lfAux_spec hn n 2 (Nat.le_refl 2) (Nat.le_add_left n 2) fun _ hj hj2 =>
    absurd (Nat.lt_of_lt_of_le hj2 hj) (Nat.lt_irrefl _)

/-! ### Primes -/

/-- **Prime**: `≥ 2`, and every divisor is `1` or itself. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- A least factor is prime. -/
theorem prime_of_least {n r : Nat} (h : LeastFactor n r) : IsPrime r := by
  obtain ⟨hr, hrn, hmin⟩ := h
  have hr0 : 0 < r := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hr
  refine ⟨hr, fun d hd => ?_⟩
  cases d with
  | zero =>
    match hd with
    | ⟨c, hc⟩ => rw [Nat.zero_mul] at hc; rw [hc] at hr0; exact absurd hr0 (Nat.lt_irrefl 0)
  | succ d =>
    cases d with
    | zero => exact .inl rfl
    | succ d =>
      have h2 : 2 ≤ d + 2 := Nat.le_add_left 2 d
      refine .inr (Nat.le_antisymm (le_of_dvd' hr0 hd) ?_)
      cases Nat.lt_or_ge (d + 2) r with
      | inl hlt => exact absurd (dvd_trans' hd hrn) (hmin (d + 2) h2 hlt)
      | inr hge => exact hge

theorem lf_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (lf n) := prime_of_least (lf_spec hn)

/-! ### Stages, and the certified extension -/

/-- The product of a stage. -/
def prod : List Nat → Nat
  | [] => 1
  | p :: s => p * prod s

/-- `p` is not in `s`, as a conjunction of `≠` (no `List.Mem`). -/
def Fresh (p : Nat) : List Nat → Prop
  | [] => True
  | q :: s => p ≠ q ∧ Fresh p s

def AllPrime : List Nat → Prop
  | [] => True
  | p :: s => IsPrime p ∧ AllPrime s

def Distinct : List Nat → Prop
  | [] => True
  | p :: s => Fresh p s ∧ Distinct s

/-- A **stage**: distinct primes. -/
structure Stage where
  primes : List Nat
  prime : AllPrime primes
  distinct : Distinct primes

theorem prod_pos : ∀ s : List Nat, AllPrime s → 0 < prod s
  | [], _ => Nat.zero_lt_one
  | p :: s, ⟨hp, hs⟩ => by
    have := Nat.mul_le_mul (Nat.le_trans (Nat.le_succ 1) hp.1) (prod_pos s hs)
    exact this

theorem dvd_prod_of_mem {p : Nat} : ∀ s : List Nat, ¬ Fresh p s → p ∣ prod s
  | [], h => absurd trivial h
  | q :: s, h => by
    show p ∣ q * prod s
    cases Nat.decEq p q with
    | isTrue e => rw [e]; exact ⟨prod s, rfl⟩
    | isFalse ne =>
      exact dvd_trans' (dvd_prod_of_mem s fun hf => h ⟨ne, hf⟩) (dvd_mul_left' (prod s) q)

/-- `Fresh p s` is decidable (it is a finite conjunction of `≠` on `Nat`). -/
def decFresh (p : Nat) : (s : List Nat) → Decidable (Fresh p s)
  | [] => isTrue trivial
  | q :: s =>
    match Nat.decEq p q, decFresh p s with
    | isFalse h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isTrue e, _ => isFalse fun h => h.1 e
    | _, isFalse h => isFalse fun h' => h h'.2

/-- **Fresh by Euclid**: a divisor `≥ 2` of `∏ s + 1` is not in `s`. -/
theorem fresh_of_dvd {p : Nat} {s : List Nat} (hp : 2 ≤ p) (h : p ∣ prod s + 1) : Fresh p s :=
  match decFresh p s with
  | isTrue hf => hf
  | isFalse hf => absurd h fun h' => not_dvd_succ hp (dvd_prod_of_mem s hf) h'

/-- **A certified extension of a stage**: a prime, its Euclid witness, and its freshness. -/
structure PrimeExt (s : List Nat) where
  p : Nat
  prime : IsPrime p
  witness : p ∣ prod s + 1
  fresh : Fresh p s

theorem two_le_succ_prod {s : List Nat} (hs : AllPrime s) : 2 ≤ prod s + 1 :=
  Nat.succ_le_succ (prod_pos s hs)

/-- **The operator**: the least factor of `∏ s + 1`. -/
def step (s : List Nat) : Nat := lf (prod s + 1)

/-- **The operator's output, certified.** -/
def stepExt (S : Stage) : PrimeExt S.primes :=
  have h2 := two_le_succ_prod S.prime
  ⟨step S.primes, lf_prime h2, (lf_spec h2).2.1, fresh_of_dvd (lf_spec h2).1 (lf_spec h2).2.1⟩

/-- **Feeding the codomain back into the domain**: the extended stage. -/
def Stage.extend (S : Stage) (E : PrimeExt S.primes) : Stage :=
  ⟨E.p :: S.primes, ⟨E.prime, S.prime⟩, ⟨E.fresh, S.distinct⟩⟩

/-- The extended product is the old one times the new prime: the stage's product *extends*,
with the new prime as the witness `d` of `∏ after = ∏ before · d`. -/
theorem prod_extend (S : Stage) (E : PrimeExt S.primes) :
    prod (S.extend E).primes = prod S.primes * E.p := Nat.mul_comm _ _

def Stage.empty : Stage := ⟨[], trivial, trivial⟩

/-- **The loop**: `n` turns of operand → operator → operand. -/
def loop : Nat → Stage
  | 0 => Stage.empty
  | n + 1 => (loop n).extend (stepExt (loop n))

/-- The primes of the loop, as a plain list (what the kernel evaluates). -/
def euclid : Nat → List Nat
  | 0 => []
  | n + 1 => step (euclid n) :: euclid n

theorem loop_primes : ∀ n, (loop n).primes = euclid n
  | 0 => rfl
  | n + 1 => by
    show step (loop n).primes :: (loop n).primes = step (euclid n) :: euclid n
    rw [loop_primes n]

theorem length_euclid : ∀ n, (euclid n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (length_euclid n)

/-- **As many distinct primes as asked for**, built by the loop. -/
theorem euclid_primes (n : Nat) : (euclid n).length = n ∧ AllPrime (euclid n) ∧ Distinct (euclid n) :=
  ⟨length_euclid n, loop_primes n ▸ (loop n).prime, loop_primes n ▸ (loop n).distinct⟩

/-- `3` from `1` and `2`: the second turn of the loop. -/
theorem three_from_two : euclid 2 = [3, 2] := by decide

/-- **The first seven turns**: the Euclid–Mullin sequence `2, 3, 7, 43, 13, 53, 5`, kernel-checked. -/
theorem euclid_seven : euclid 7 = [5, 53, 13, 43, 7, 3, 2] := by decide

/-! ### A prime above any bound -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem dvd_fact : ∀ B j, 1 ≤ j → j ≤ B → j ∣ fact B
  | 0, _, hj, hjB => absurd (Nat.lt_of_lt_of_le hj hjB) (Nat.lt_irrefl 0)
  | B + 1, j, hj, hjB => by
    show j ∣ (B + 1) * fact B
    cases Nat.eq_or_lt_of_le hjB with
    | inl e => rw [e]; exact ⟨fact B, rfl⟩
    | inr hlt => exact dvd_trans' (dvd_fact B j hj (Nat.le_of_lt_succ hlt)) (dvd_mul_left' (fact B) (B + 1))

theorem fact_pos : ∀ B, 0 < fact B
  | 0 => Nat.zero_lt_one
  | B + 1 => Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le B)) (fact_pos B)

/-- **A prime above `B`**, as data: the operator applied to `B! + 1`. -/
def primeAbove (B : Nat) : Nat := lf (fact B + 1)

theorem primeAbove_spec (B : Nat) : IsPrime (primeAbove B) ∧ B < primeAbove B := by
  have h2 : 2 ≤ fact B + 1 := Nat.succ_le_succ (fact_pos B)
  obtain ⟨hp, hdvd, _⟩ := lf_spec h2
  refine ⟨lf_prime h2, ?_⟩
  cases Nat.lt_or_ge B (primeAbove B) with
  | inl h => exact h
  | inr h =>
    exact absurd hdvd fun hd =>
      not_dvd_succ hp (dvd_fact B _ (Nat.le_trans (Nat.le_succ 1) hp) h) hd

theorem primeAbove_10 : primeAbove 10 = 11 := by decide

end TDLean.Factor.EuclidLoop
