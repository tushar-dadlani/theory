/-!
# Euclid's lemma and unique factorisation, from division with remainder

Imports nothing: no mathlib, only Lean core's `Nat`, `List` and `List.Perm`. The prime notion
is the bare one, `IsPrimeNat p := 2 ≤ p ∧ ∀ d ∣ p, d = 1 ∨ d = p` (no proper divisor), and the
only arithmetic used is division with remainder (`Nat.mod_add_div`, `Nat.mod_lt`) — the
operation the core certifies for collections in `DivisionCore`.

* `euclid`: if `p` is prime and `p ∣ a · b` then `p ∣ a` or `p ∣ b`. Descent on `a`: if
  `a ≥ p`, pass to `a − p`; if `2 ≤ a < p`, divide `p` by `a`: the remainder `r` is not `0`
  (else `a` would be a proper divisor of `p`) and `p ∣ r · b` with `r < a`.
* `prime_dvd_prod`, `unique_factorisation`: a prime dividing a product divides a factor, and two
  lists of primes with the same product are permutations of each other.

`TDLean.Core.Euclid` lifts this to collections and re-proves `FactorGrid.unique` from it.
Tier: `omega` and `simp` bring `propext` (and core lemmas `Quot.sound`); no `Classical.choice`
is needed for the arithmetic (see the guards in `TDLean/Audit/CoreWave4.lean`).
-/

namespace TDLean.Core.EuclidCore

/-- No proper divisor: the bare definition of a prime. -/
def IsPrimeNat (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- The product of a list. -/
def prodNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodNat xs

/-- **Euclid's lemma**, from division with remainder. -/
theorem euclid {p : Nat} (hp : IsPrimeNat p) (b : Nat) :
    ∀ a, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    have hp2 := hp.1
    by_cases hpa : p ≤ a
    · -- `a ≥ p`: pass to `a − p`.
      have h' : p ∣ (a - p) * b := by
        rw [Nat.sub_mul]; exact Nat.dvd_sub h (Nat.dvd_mul_right p b)
      rcases ih (a - p) (by omega) h' with h1 | h1
      · left
        have ha : a = (a - p) + p := by omega
        rw [ha]; exact Nat.dvd_add h1 (Nat.dvd_refl p)
      · exact Or.inr h1
    · -- `a < p`.
      match a, ih, h, hpa with
      | 0, _, _, _ => exact Or.inl (Nat.dvd_zero p)
      | 1, _, h, _ => exact Or.inr (by rwa [Nat.one_mul] at h)
      | c + 2, ih, h, hpa =>
        have hc : 0 < c + 2 := by omega
        have hr : p % (c + 2) < c + 2 := Nat.mod_lt _ hc
        have hr0 : p % (c + 2) ≠ 0 := fun h0 => by
          rcases hp.2 (c + 2) (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
        -- `r · b + (c+2) · (p / (c+2)) · b = p · b`, and `p` divides the second summand.
        have hsum : p % (c + 2) * b + (c + 2) * (p / (c + 2)) * b = p * b := by
          rw [← Nat.add_mul, Nat.mod_add_div]
        have hdiv : p ∣ (c + 2) * (p / (c + 2)) * b := by
          rw [Nat.mul_right_comm]; exact Nat.dvd_mul_right_of_dvd h _
        have key : p ∣ p % (c + 2) * b := by
          rw [Nat.eq_sub_of_add_eq hsum]; exact Nat.dvd_sub (Nat.dvd_mul_right p b) hdiv
        rcases ih (p % (c + 2)) hr key with h1 | h1
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) h1; omega
        · exact Or.inr h1

/-- A prime dividing a product divides one of the factors. -/
theorem prime_dvd_prod {p : Nat} (hp : IsPrimeNat p) :
    ∀ l : List Nat, p ∣ prodNat l → ∃ q ∈ l, p ∣ q
  | [], h => by
    simp only [prodNat] at h
    have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  | x :: xs, h => by
    rcases euclid hp (prodNat xs) x h with h1 | h1
    · exact ⟨x, List.mem_cons_self .., h1⟩
    · obtain ⟨q, hq, hpq⟩ := prime_dvd_prod hp xs h1
      exact ⟨q, List.mem_cons_of_mem _ hq, hpq⟩

/-- A prime dividing a prime is that prime. -/
theorem eq_of_prime_dvd_prime {p q : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q) (h : p ∣ q) :
    p = q := by
  rcases hq.2 p h with h1 | h1
  · have := hp.1; omega
  · exact h1

theorem prodNat_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : prodNat l₁ = prodNat l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prodNat, ih]
  | swap x y l => simp only [prodNat, ← Nat.mul_assoc, Nat.mul_comm x y]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem two_le_prodNat {l : List Nat} (hl : ∀ p ∈ l, IsPrimeNat p) (hne : l ≠ []) :
    2 ≤ prodNat l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hx := (hl x (List.mem_cons_self ..)).1
    rcases xs with _ | ⟨y, ys⟩
    · simp only [prodNat, Nat.mul_one]; exact hx
    · have := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (List.cons_ne_nil _ _)
      simp only [prodNat] at this ⊢
      exact Nat.le_trans hx (Nat.le_mul_of_pos_right x (by omega))

/-- `l ~ a :: l.erase a` for `a ∈ l`, proved here because Lean core's `List.perm_cons_erase` uses
  `Classical.choice`; this one decides membership with `Nat.decEq`. -/
theorem perm_cons_erase {a : Nat} : ∀ {l : List Nat}, a ∈ l → l.Perm (a :: l.erase a)
  | x :: xs, h =>
    if hx : x = a then by
      subst hx; rw [List.erase_cons_head]
    else by
      have h' : a ∈ xs := (List.mem_cons.1 h).resolve_left (fun e => hx e.symm)
      rw [List.erase_cons_tail (by simpa using hx)]
      exact ((perm_cons_erase h').cons x).trans (List.Perm.swap a x _)

/-- **Unique factorisation**: two lists of primes with the same product are permutations. -/
theorem unique_factorisation : ∀ (l₁ l₂ : List Nat), (∀ p ∈ l₁, IsPrimeNat p) →
    (∀ p ∈ l₂, IsPrimeNat p) → prodNat l₁ = prodNat l₂ → l₁.Perm l₂
  | [], [], _, _, _ => List.Perm.refl _
  | [], q :: qs, _, h₂, h => by
    have h2 := two_le_prodNat h₂ (List.cons_ne_nil q qs)
    rw [← h] at h2
    exact absurd h2 (by decide)
  | p :: t, l₂, h₁, h₂, h => by
    have hp := h₁ p (List.mem_cons_self ..)
    have hdvd : p ∣ prodNat l₂ := ⟨prodNat t, by rw [← h]; rfl⟩
    obtain ⟨q, hq, hpq⟩ := prime_dvd_prod hp l₂ hdvd
    have hpq' : p = q := eq_of_prime_dvd_prime hp (h₂ q hq) hpq
    subst hpq'
    have hperm : l₂.Perm (p :: l₂.erase p) := perm_cons_erase hq
    have hprod : p * prodNat t = p * prodNat (l₂.erase p) := by
      have := prodNat_perm hperm; simp only [prodNat] at this h; omega
    have ht := unique_factorisation t (l₂.erase p) (fun r hr => h₁ r (List.mem_cons_of_mem _ hr))
      (fun r hr => h₂ r (List.mem_of_mem_erase hr))
      (Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hprod)
    exact (ht.cons p).trans hperm.symm

end TDLean.Core.EuclidCore
