/-
  TDLean.Spectral.ReciprocityCount

  ORACLE: spectral-theory/ReciprocityCount.v

  WHAT IS PROVED. The lattice-point count behind quadratic reciprocity: for distinct odd primes
  `p, q`,
    `Σ_{k=1}^{(p−1)/2} ⌊kq/p⌋ + Σ_{j=1}^{(q−1)/2} ⌊jp/q⌋ = ((p−1)/2)·((q−1)/2)`
  (`reciprocity_count`), by splitting the box `[1,(p−1)/2] × [1,(q−1)/2]` into the points below
  (`p·j < q·k`, `below_count`) and above (`q·k < p·j`, `above_count`) the line `qx = py`, with
  no point on it (`p_ndvd`, `above_is_negb`), each row count a floor (`count_row`). Plus the
  list helpers of §1. All 18 Rocq results are ported.

  WHICH PART OF RECIPROCITY. Only this counting identity — the second half of Eisenstein's
  proof. The file proves neither Eisenstein's lemma (`(q/p) = (−1)^{Σ ⌊kq/p⌋}`) nor reciprocity.
  Lean closes the loop beyond Rocq: with mathlib's `ZMod.eisenstein_lemma`, the Rocq count
  gives quadratic reciprocity for the Rocq `legendre` (`reciprocity_via_count`), which is
  Eisenstein's proof (and wave 6's `legendre_quadratic_reciprocity` by another route).

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime`; `seq s n` is `List.range' s n`;
  `list_prod l1 l2` is `l1 ×ˢ l2` (`List.product`, same order); `filter` with a boolean test is
  `List.filter` with `decide`; `fold_right Nat.add 0 (map f l)` is `(l.map f).sum`;
  `Permutation` is `List.Perm`; `hlf` is wave 6's `LegendreSymbol.hlf`.

  MATHLIB IDENTIFICATIONS.
  * `fsum p q = Σ_{a ∈ Ico 1 (p/2+1)} a·q/p` for odd `p` (`fsum_eq_sum_Ico`), and
    `reciprocity_count` is `ZMod.sum_mul_div_add_sum_mul_div_eq_mul`
    (`reciprocity_count_mathlib` re-derives it from there).
  * Helpers: `NoDup_list_prod` is `List.Nodup.product`, `length_list_prod` is
    `List.length_product`, `filter_ext_in` is `List.filter_congr`, `filter_map_comm` is
    `List.filter_map`, `Permutation_filter` is `List.Perm.filter`.

  FINDINGS. All true as stated; nothing vacuous. mathlib's form of the count needs much less:
  `p` prime and `p ∤ q` only (with `p/2`, `q/2` in place of `hlf`), so neither the primality
  nor the oddness of `q` is needed there. `count_transpose` holds without its `NoDup`
  hypotheses (`count_transpose'`). `NoDup_map_inj` repeats `ZmodPStar.NoDup_map_inj`.
  Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.LegendreSymbol
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

namespace TDLean.Spectral.ReciprocityCount

open TDLean.Spectral.LegendreSymbol

/-! ## §1 generic list helpers -/

/-- ORACLE: spectral-theory/ReciprocityCount.v : NoDup_map_inj. -/
theorem NoDup_map_inj {X Y : Type*} (f : X → Y) (l : List X)
    (hinj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup :=
  ZmodPStar.NoDup_map_inj f l hinj hnd

/-- ORACLE: spectral-theory/ReciprocityCount.v : NoDup_list_prod. -/
theorem NoDup_list_prod {X Y : Type*} (l1 : List X) (l2 : List Y) (h1 : l1.Nodup)
    (h2 : l2.Nodup) : (l1 ×ˢ l2).Nodup :=
  h1.product h2

/-- ORACLE: spectral-theory/ReciprocityCount.v : length_list_prod. -/
theorem length_list_prod {X Y : Type*} (l1 : List X) (l2 : List Y) :
    (l1 ×ˢ l2).length = l1.length * l2.length :=
  List.length_product l1 l2

/-- ORACLE: spectral-theory/ReciprocityCount.v : filter_ext_in. -/
theorem filter_ext_in {A : Type*} (f g : A → Bool) (l : List A) (h : ∀ x ∈ l, f x = g x) :
    l.filter f = l.filter g :=
  List.filter_congr h

/-- ORACLE: spectral-theory/ReciprocityCount.v : filter_map_comm. -/
theorem filter_map_comm {A B : Type*} (f : A → B) (g : B → Bool) (l : List A) :
    (l.map f).filter g = (l.filter fun x => g (f x)).map f := by
  rw [List.filter_map]; rfl

/-- ORACLE: spectral-theory/ReciprocityCount.v : Permutation_filter. -/
theorem Permutation_filter {A : Type*} (g : A → Bool) (l l' : List A) (h : l.Perm l') :
    (l.filter g).Perm (l'.filter g) :=
  h.filter g

/-- ORACLE: spectral-theory/ReciprocityCount.v : count_list_prod.
The count of a 2-variable predicate over a product is the sum of the row counts. -/
theorem count_list_prod {A B : Type*} (g : A × B → Bool) (l1 : List A) (l2 : List B) :
    ((l1 ×ˢ l2).filter g).length = (l1.map fun k => (l2.filter fun j => g (k, j)).length).sum := by
  induction l1 with
  | nil => rfl
  | cons k l1 ih =>
    rw [List.product_cons, List.filter_append, List.length_append, ih, List.map_cons,
      List.sum_cons, filter_map_comm, List.length_map]

/-- `count_transpose` holds without the `NoDup` hypotheses. -/
theorem count_transpose' {A B : Type*} (g : A × B → Bool) (l1 : List A) (l2 : List B) :
    ((l1 ×ˢ l2).filter g).length = ((l2 ×ˢ l1).filter fun jk => g (jk.2, jk.1)).length := by
  rw [count_list_prod, count_list_prod]
  induction l1 with
  | nil => simp
  | cons k l1 ih =>
    have key : ∀ l : List B, (l.map fun j => (((k :: l1).filter fun k' => g (k', j))).length).sum
        = (l.filter fun j => g (k, j)).length
          + (l.map fun j => (l1.filter fun k' => g (k', j)).length).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons j l ihl =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihl]
        simp only [List.filter_cons]
        by_cases hg : g (k, j) <;> simp [hg] <;> omega
    rw [key, ← ih, List.map_cons, List.sum_cons]

/-- ORACLE: spectral-theory/ReciprocityCount.v : count_transpose.
The transpose bijection preserves the count. -/
theorem count_transpose {A B : Type*} (g : A × B → Bool) (l1 : List A) (l2 : List B)
    (_h1 : l1.Nodup) (_h2 : l2.Nodup) :
    ((l1 ×ˢ l2).filter g).length = ((l2 ×ˢ l1).filter fun jk => g (jk.2, jk.1)).length :=
  count_transpose' g l1 l2

/-- ORACLE: spectral-theory/ReciprocityCount.v : count_le. -/
theorem count_le (m n : ℕ) :
    ((List.range' 1 n).filter fun j => decide (j ≤ m)).length = min m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.filter_append, List.length_append, ih]
    by_cases h : 1 + 1 * n ≤ m
    · rw [List.filter_singleton, decide_eq_true h]; simp; omega
    · rw [List.filter_singleton, decide_eq_false h]; simp; omega

/-! ## §2 the row count is a floor -/

/-- ORACLE: spectral-theory/ReciprocityCount.v : hlf_lt. -/
theorem hlf_lt (p : ℕ) : hlf p ≤ p - 1 := by unfold hlf; omega

/-- ORACLE: spectral-theory/ReciprocityCount.v : p_ndvd.
For distinct primes `p, q` and `1 ≤ k ≤ (p−1)/2`, `p ∤ q·k`. -/
theorem p_ndvd (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 1 ≤ k ∧ k ≤ hlf p) : ¬ p ∣ q * k := by
  intro hd
  have := hlf_lt p
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  · exact ZmodPStar.unit_not_div p k hk.1 (by omega) h

/-- ORACLE: spectral-theory/ReciprocityCount.v : pred_row_eq.
`p·j < q·k ↔ j ≤ ⌊q·k/p⌋` when `p ∤ q·k`. -/
theorem pred_row_eq (p q k j : ℕ) (hp : 2 ≤ p) (hnd : ¬ p ∣ q * k) :
    decide (p * j < q * k) = decide (j ≤ q * k / p) := by
  rw [decide_eq_decide, Nat.le_div_iff_mul_le (by omega)]
  constructor
  · intro h; rw [mul_comm]; omega
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · rw [mul_comm]; exact h
    · exact absurd ⟨j, by rw [← h, mul_comm]⟩ hnd

/-- ORACLE: spectral-theory/ReciprocityCount.v : D_bound.
`⌊q·k/p⌋ ≤ (q−1)/2` for odd `p, q` and `k ≤ (p−1)/2`. -/
theorem D_bound (p q k : ℕ) (hpo : p % 2 = 1) (hqo : q % 2 = 1) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hk : 1 ≤ k ∧ k ≤ hlf p) : q * k / p ≤ hlf q := by
  have hHp := two_hlf p hpo hp
  have hHq := two_hlf q hqo hq
  set r := q * k / p with hr
  have h1 : r * p ≤ q * k := Nat.div_mul_le_self _ _
  have h2 : 2 * k ≤ p - 1 := by omega
  have h3 : 2 * (r * p) < q * p := by
    calc 2 * (r * p) ≤ 2 * (q * k) := by omega
      _ = q * (2 * k) := by ring
      _ ≤ q * (p - 1) := Nat.mul_le_mul_left _ h2
      _ < q * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h4 : 2 * r < q := by
    have : 2 * r * p < q * p := by rw [mul_assoc]; exact h3
    exact Nat.lt_of_mul_lt_mul_right this
  omega

/-- ORACLE: spectral-theory/ReciprocityCount.v : count_row.
The row count `#{j ≤ (q−1)/2 : p·j < q·k} = ⌊k·q/p⌋`. -/
theorem count_row (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpo : p % 2 = 1)
    (hqo : q % 2 = 1) (hk : 1 ≤ k ∧ k ≤ hlf p) :
    ((List.range' 1 (hlf q)).filter fun j => decide (p * j < q * k)).length = k * q / p := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rw [filter_ext_in _ (fun j => decide (j ≤ q * k / p)) _
    (fun j _ => pred_row_eq p q k j hp2 (p_ndvd p q k hp hq hpq hk)), count_le,
    Nat.min_eq_left (D_bound p q k hpo hqo hp2 hq2 hk), mul_comm]

/-! ## §3 the lattice-point count -/

/-- ORACLE: spectral-theory/ReciprocityCount.v : fsum.
`fsum p q = Σ_{k=1}^{(p−1)/2} ⌊k·q/p⌋`. -/
def fsum (p q : ℕ) : ℕ := ((List.range' 1 (hlf p)).map fun k => k * q / p).sum

section Recip

variable (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpo : p % 2 = 1)
  (hqo : q % 2 = 1)

/-- The box `[1,(p−1)/2] × [1,(q−1)/2]`. -/
abbrev box : List (ℕ × ℕ) := List.range' 1 (hlf p) ×ˢ List.range' 1 (hlf q)

/-- The points below the line `qx = py`. -/
abbrev below : ℕ × ℕ → Bool := fun kj => decide (p * kj.2 < q * kj.1)

include hp hq hpq hpo hqo

/-- ORACLE: spectral-theory/ReciprocityCount.v : below_count. -/
theorem below_count : ((box p q).filter (below p q)).length = fsum p q := by
  unfold fsum
  rw [count_list_prod]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range'_1] at hk
  exact count_row p q k hp hq hpq hpo hqo ⟨hk.1, by omega⟩

/-- ORACLE: spectral-theory/ReciprocityCount.v : above_count. -/
theorem above_count :
    ((box p q).filter fun kj => decide (q * kj.1 < p * kj.2)).length = fsum q p := by
  rw [count_transpose' _ (List.range' 1 (hlf p)) (List.range' 1 (hlf q))]
  unfold fsum
  rw [count_list_prod]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range'_1] at hj
  exact count_row q p j hq hp (Ne.symm hpq) hqo hpo ⟨hj.1, by omega⟩

omit hpo hqo in
/-- ORACLE: spectral-theory/ReciprocityCount.v : above_is_negb.
No lattice point of the box lies on the line: above = not below. -/
theorem above_is_negb (kj : ℕ × ℕ) (hin : kj ∈ box p q) :
    decide (q * kj.1 < p * kj.2) = !(below p q kj) := by
  obtain ⟨k, j⟩ := kj
  simp only [box, List.mem_product, List.mem_range'_1] at hin
  have hnd := p_ndvd p q k hp hq hpq ⟨hin.1.1, by omega⟩
  have hne : p * j ≠ q * k := fun E => hnd ⟨j, E.symm⟩
  simp only [below, decide_not.symm, decide_eq_decide]
  omega

/-- ORACLE: spectral-theory/ReciprocityCount.v : reciprocity_count.
`Σ_{k ≤ (p−1)/2} ⌊kq/p⌋ + Σ_{j ≤ (q−1)/2} ⌊jp/q⌋ = ((p−1)/2)·((q−1)/2)`. -/
theorem reciprocity_count : fsum p q + fsum q p = hlf p * hlf q := by
  rw [← below_count p q hp hq hpq hpo hqo, ← above_count p q hp hq hpq hpo hqo,
    filter_ext_in _ (fun kj => !(below p q kj)) _ (above_is_negb p q hp hq hpq),
    ← List.length_eq_length_filter_add, length_list_prod, List.length_range',
    List.length_range']

end Recip

/-! ## mathlib -/

/-- `fsum p q = Σ_{a ∈ Ico 1 (p/2+1)} a·q/p` for odd `p` (mathlib's indexing). -/
theorem fsum_eq_sum_Ico (p q : ℕ) (hpo : p % 2 = 1) :
    fsum p q = ∑ a ∈ Finset.Ico 1 (p / 2).succ, a * q / p := by
  rw [fsum, hlf_eq_div_two p hpo]
  generalize p / 2 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih,
      Finset.sum_Ico_succ_top (show 1 ≤ n + 1 by omega)]
    simp [add_comm 1 n]

/-- `reciprocity_count` re-derived from mathlib's `ZMod.sum_mul_div_add_sum_mul_div_eq_mul`. -/
theorem reciprocity_count_mathlib (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) : fsum p q + fsum q p = hlf p * hlf q := by
  haveI := Fact.mk hp
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  rw [fsum_eq_sum_Ico p q hpo, fsum_eq_sum_Ico q p hqo, hlf_eq_div_two p hpo,
    hlf_eq_div_two q hqo]
  exact ZMod.sum_mul_div_add_sum_mul_div_eq_mul p q hq0

/-- Eisenstein's lemma for the Rocq `legendre` in the `fsum` form:
`legendre p q = (−1)^{fsum p q}` for distinct odd primes (mathlib's `ZMod.eisenstein_lemma`). -/
theorem legendre_eq_neg_one_pow_fsum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) : legendre p q = (-1) ^ fsum p q := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  rw [legendre_eq_legendreSym p hp2, ZMod.eisenstein_lemma hp2 hqo hq0, fsum_eq_sum_Ico p q hpo]

/-- **Quadratic reciprocity from the Rocq count** (beyond Rocq; Eisenstein's proof):
`legendre p q · legendre q p = (−1)^{((p−1)/2)((q−1)/2)}`, from `reciprocity_count` and
Eisenstein's lemma. -/
theorem reciprocity_via_count (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) :
    legendre p q * legendre q p = (-1) ^ (hlf p * hlf q) := by
  rw [legendre_eq_neg_one_pow_fsum p q hp hq hpq hpo hqo,
    legendre_eq_neg_one_pow_fsum q p hq hp (Ne.symm hpq) hqo hpo, ← pow_add,
    reciprocity_count p q hp hq hpq hpo hqo]

end TDLean.Spectral.ReciprocityCount
