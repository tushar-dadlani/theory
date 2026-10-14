/-
  TDLean.Spectral.Totient

  ORACLE: spectral-theory/Totient.v

  WHAT IS ACTUALLY PROVED. With `phi n = #{k ∈ [1, n] : gcd(k, n) = 1}` and
  `divisors n = [d ∈ [1, n] : d ∣ n]` (both as Coq lists, transcribed as Lean lists over
  `List.range' 1 n`): `∑_{d ∣ n} phi d = n` (`totient_divisor_sum`), via the fibres of
  `k ↦ n / gcd(k, n)` over `[1, n]`, each of size `phi e` (`count_key_eq_phi`). The remaining
  results are generic list lemmas (filter/length/NoDup).

  MATHLIB IDENTIFICATIONS.
  * `phi_eq_totient : phi n = Nat.totient n` (all `n`, including `0`).
  * `divisors_toFinset : (divisors n).toFinset = Nat.divisors n`, `divisors_nodup`, so
    `dsum_eq_sum_divisors` turns every `(divisors n).map f |>.sum` into `∑ d ∈ n.divisors, f d`.
  * `totient_divisor_sum` is then mathlib's `Nat.sum_totient`; the Coq fibre count
    `count_key_eq_phi` is mathlib's `Nat.totient_div_of_dvd` moved from `[0, n)` to `[1, n]`
    by periodicity (`Nat.filter_Ico_card_eq_of_periodic`).

  FINDINGS. All statements correct. `totient_divisor_sum`'s hypothesis `1 ≤ n` is
  unnecessary (`n = 0`: both sides `0`); proved without it as `totient_divisor_sum'`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (the Coq file is axiom-free; the ℕ/List
  statements here go through mathlib's Finset API, which uses choice -- LEDGER.md §2).
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Periodic
import Mathlib.NumberTheory.Divisors

namespace TDLean.Spectral.Totient

open Finset

/-- ORACLE: spectral-theory/Totient.v : phi. -/
def phi (n : ℕ) : ℕ := ((List.range' 1 n).filter fun k => Nat.gcd k n == 1).length

/-- ORACLE: spectral-theory/Totient.v : divisors. -/
def divisors (n : ℕ) : List ℕ := (List.range' 1 n).filter fun d => n % d == 0

/-- ORACLE: spectral-theory/Totient.v : divisors_nodup. -/
theorem divisors_nodup (n : ℕ) : (divisors n).Nodup := (List.nodup_range' ..).filter _

/-! ### Generic list helpers -/

/-- ORACLE: spectral-theory/Totient.v : NoDup_map_inj. -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on fun x hx y hy h => hinj x y hx hy h

/-- ORACLE: spectral-theory/Totient.v : filter_false. -/
theorem filter_false (L : List ℕ) : L.filter (fun _ => false) = [] := List.filter_false L

/-- ORACLE: spectral-theory/Totient.v : filter_all. -/
theorem filter_all (P : ℕ → Bool) (L : List ℕ) (h : ∀ x ∈ L, P x = true) : L.filter P = L :=
  List.filter_eq_self.mpr h

/-- ORACLE: spectral-theory/Totient.v : filter_or_length. -/
theorem filter_or_length (g h : ℕ → Bool) (l : List ℕ) (hd : ∀ x, (g x && h x) = false) :
    (l.filter fun x => g x || h x).length = (l.filter g).length + (l.filter h).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := hd a
    cases hg : g a <;> cases hh : h a <;> simp_all <;> omega

/-- ORACLE: spectral-theory/Totient.v : disjoint_filter_sum. (`fold_right Nat.add 0` is
  `List.sum`.) -/
theorem disjoint_filter_sum (f : ℕ → ℕ) (ks L : List ℕ) (hnd : ks.Nodup) :
    (ks.map fun d => (L.filter fun k => f k == d).length).sum
      = (L.filter fun k => ks.any fun d => f k == d).length := by
  induction ks with
  | nil => simp
  | cons d ks ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    rw [ih hnd.2, filter_or_length]
    intro k
    by_cases hk : f k = d
    · subst hk
      simp only [beq_self_eq_true, Bool.true_and, List.any_eq_false, beq_iff_eq]
      exact fun d' hd' h => hnd.1 (h ▸ hd')
    · simp [hk]

/-! ### Finset bridges -/

theorem range'_toFinset (n : ℕ) : (List.range' 1 n).toFinset = Ico 1 (n + 1) := by
  ext k; simp [List.mem_range'_1]; omega

theorem length_filter_range' (p : ℕ → Bool) (n : ℕ) :
    ((List.range' 1 n).filter p).length = ((Ico 1 (n + 1)).filter fun k => p k).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range' ..).filter _), List.toFinset_filter,
    range'_toFinset]

/-- IDENTIFICATION: `phi = Nat.totient`. -/
theorem phi_eq_totient (n : ℕ) : phi n = Nat.totient n := by
  rw [phi, length_filter_range', ← Nat.filter_coprime_Ico_eq_totient n 1, add_comm 1 n]
  congr 1; ext k; simp [Nat.coprime_comm, Nat.Coprime]

/-- IDENTIFICATION: the Coq divisor list enumerates `Nat.divisors`. -/
theorem divisors_toFinset (n : ℕ) : (divisors n).toFinset = Nat.divisors n := by
  ext d
  simp only [divisors, List.mem_toFinset, List.mem_filter, List.mem_range', beq_iff_eq,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    exact ⟨Nat.dvd_of_mod_eq_zero h, by omega⟩
  · rintro ⟨h, hn⟩
    have := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn)
    exact ⟨⟨d - 1, by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h; omega, by omega⟩,
      Nat.mod_eq_zero_of_dvd h⟩

theorem mem_divisors {n d : ℕ} : d ∈ divisors n ↔ d ∣ n ∧ n ≠ 0 := by
  rw [← List.mem_toFinset, divisors_toFinset, Nat.mem_divisors]

theorem dsum_eq_sum_divisors {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((divisors n).map f).sum = ∑ d ∈ Nat.divisors n, f d := by
  rw [← divisors_toFinset, List.sum_toFinset _ (divisors_nodup n)]

/-! ### The key `n / gcd(k, n)` -/

/-- ORACLE: spectral-theory/Totient.v : key_in_divisors. -/
theorem key_in_divisors (n k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) : n / Nat.gcd k n ∈ divisors n := by
  rw [mem_divisors]
  exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), by omega⟩

/-- ORACLE: spectral-theory/Totient.v : count_key_eq_phi. -/
theorem count_key_eq_phi (n e : ℕ) (he : e ∈ divisors n) :
    ((List.range' 1 n).filter fun k => n / Nat.gcd k n == e).length = phi e := by
  obtain ⟨hen, hn⟩ := mem_divisors.mp he
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos hen hn0
  rw [length_filter_range', phi_eq_totient]
  -- periodicity moves `[1, n]` to `[0, n)`
  have hper : Function.Periodic (fun k => (n / Nat.gcd k n == e) = true) n := by
    intro k; simp [Nat.gcd_comm _ n]
  have h1 := Nat.filter_Ico_card_eq_of_periodic 1 n _ hper
  have h0 := Nat.filter_Ico_card_eq_of_periodic 0 n _ hper
  rw [add_comm 1 n] at h1
  rw [h1, ← h0, zero_add, ← range_eq_Ico]
  -- `n / gcd(k,n) = e ↔ gcd(n,k) = n / e`
  have hc : n / e ∣ n := Nat.div_dvd_of_dvd hen
  rw [show e = n / (n / e) from (Nat.div_div_self hen hn).symm, Nat.totient_div_of_dvd hc,
    ← show e = n / (n / e) from (Nat.div_div_self hen hn).symm]
  congr 1; ext k
  simp only [beq_iff_eq, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  have hg : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_right k hn0
  rw [Nat.gcd_comm n k, Nat.div_eq_iff_eq_mul_left hg (Nat.gcd_dvd_right k n), eq_comm,
    eq_comm (a := k.gcd n), Nat.div_eq_iff_eq_mul_left he0 hen, mul_comm, eq_comm]

/-! ### The divisor-sum identity -/

/-- ORACLE: spectral-theory/Totient.v : totient_divisor_sum. -/
theorem totient_divisor_sum (n : ℕ) (_hn : 1 ≤ n) : ((divisors n).map phi).sum = n := by
  rw [dsum_eq_sum_divisors]
  simp_rw [phi_eq_totient]
  exact Nat.sum_totient n

/-- The same, without the unnecessary `1 ≤ n`. -/
theorem totient_divisor_sum' (n : ℕ) : ((divisors n).map phi).sum = n := by
  rw [dsum_eq_sum_divisors]; simp_rw [phi_eq_totient]; exact Nat.sum_totient n

/-- The Coq proof route, kept honest: the fibres of the key partition `[1, n]`. -/
theorem totient_divisor_sum_by_fibres (n : ℕ) : ((divisors n).map phi).sum = n := by
  rw [← List.map_congr_left (fun e he => count_key_eq_phi n e he),
    disjoint_filter_sum (fun k => n / Nat.gcd k n) _ _ (divisors_nodup n), filter_all]
  · exact List.length_range'
  · intro k hk
    rw [List.mem_range'] at hk
    simp only [List.any_eq_true, beq_iff_eq]
    exact ⟨_, key_in_divisors n k (by omega), rfl⟩

end TDLean.Spectral.Totient
