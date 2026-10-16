/-
  TDLean.NumberTheory.PrimeSelection

  ORACLE: number-theory/PrimeSelection.v

  WHAT IS PROVED. With `first_primes = [2, 3, 5, …, 47]` and
  `modulus_first_k k = ∏ (first k entries)` (the primorial of the k-th prime, for k ≤ 15):

  * `mod_k_0` … `mod_k_8` : the primorials 1, 2, 6, 30, 210, 2310, 30030, 510510, 9699690;
  * `prime_product_monotone` : `modulus_first_k k ≤ modulus_first_k (k + 1)`;
  * `k_min y` is a hard-coded 9-band lookup with values in `{0, …, 8}`;
    `k_min_capacity` : `y ≤ 9699690 → modulus_first_k (k_min y) ≥ y`;
    `k_min_monotone` : `k_min` is monotone;
  * `prime_is_informative D p` holds iff some residue `xr < p` has exactly one distinct
    `y % p` among the data points with `x % p = xr`;
    `empty_data_no_information`, `single_point_makes_prime_informative`;
  * `select_primes D k = take (min k (k_min |Y|)) first_primes` and
    `selector_capacity_sufficient`.

  MATHLIB IDENTIFICATIONS.
  * The (unused in Coq) trial-division test `is_prime` is `Nat.Prime`
    (`is_prime_eq_true_iff`).
  * `first_primes` is exactly the increasing list of all primes `< 48`
    (`first_primes_eq_filter`, `mem_first_primes_iff`).
  * `list_product = List.prod`, `take_n = List.take` (`list_product_eq`, `take_n_eq`);
    Coq `nodup Nat.eq_dec` is transcribed as `List.dedup` (both keep the last occurrence;
    only lengths are ever used).

  FINDINGS.
  1. `k_min_tight` is vacuous as stated: its second conjunct is proved through the right
     disjunct `modulus_first_k 0 < y`, i.e. `1 < y`, which is the hypothesis `y ≥ 2`. The
     honest minimality statement is proved here: `k_min_tight_honest`
     (`y ≥ 2 → modulus_first_k (k_min y - 1) < y`, no upper bound needed) and
     `k_min_minimal` (`k < k_min y → modulus_first_k k < y`, for every `y`).
  2. Header (2) says adding a prime "strictly increases" the modulus; Coq proves only `≤`.
     True statement: strict for `k < 15` (`prime_product_strict`), equality for `k ≥ 15`
     (`prime_product_saturates`, `take` exhausts the 15-element list).
  3. `k_min` is capped at 8 although 15 primes are available: for `y > 9699690` capacity
     fails (`k_min_capacity_fails`), so the bound `y ≤ 9699690` in `k_min_capacity` and
     `selector_capacity_sufficient` is essential.
  4. Header (3) FIRST_K_PRIMES_FASTEST has no Coq theorem. It is true; proved here for
     `k ≤ 15` as `first_k_primes_fastest` (any `k` distinct primes have product
     `≥ modulus_first_k k`).
  5. Header (4)/(5) (entropy, `H(Y mod p | X mod p)`, the iterative keep/drop rule) are
     not formalised in Coq: no entropy is defined, and `select_primes` ignores
     informativeness entirely — it depends on `D` only through the number of distinct
     outputs (`select_primes_depends_only_on_count`).
  6. `single_point_makes_prime_informative` has superfluous hypotheses: any single point
     makes any `p ≥ 1` "informative" (`single_point_informative_honest`); "prime" is not
     needed, and `p = 1` is informative for every nonempty data set
     (`informative_one`).
  7. `selector_deterministic` is `x = x` (`rfl`); it carries no content.
  8. `PRIME_SELECTION_FROM_DATA` is a conjunction of the above.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases

namespace TDLean.NumberTheory.PrimeSelection

/-! ## Part 1 — primes and their product -/

/-- ORACLE: PrimeSelection.v : is_prime_aux (trial division by `d, d-1, …, 2`). -/
def is_prime_aux (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => if n % (d + 2) == 0 then false else is_prime_aux n (d + 1)

/-- ORACLE: PrimeSelection.v : is_prime (defined, never used in the Coq file). -/
def is_prime (n : ℕ) : Bool :=
  if n < 2 then false else is_prime_aux n (n - 1)

theorem is_prime_aux_iff (n d : ℕ) :
    is_prime_aux n d = true ↔ ∀ m, 2 ≤ m → m ≤ d → n % m ≠ 0 := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    match d with
    | 0 => simp only [is_prime_aux, true_iff]; intro m h1 h2; omega
    | 1 => simp only [is_prime_aux, true_iff]; intro m h1 h2; omega
    | d + 2 =>
      have ih' := ih (d + 1) (by omega)
      simp only [is_prime_aux, beq_iff_eq]
      split_ifs with h
      · simp only [false_iff]
        intro H; exact H (d + 2) (by omega) le_rfl h
      · rw [ih']
        constructor
        · intro H m h2 hm
          rcases Nat.lt_or_ge m (d + 2) with hlt | hge
          · exact H m h2 (by omega)
          · rwa [show m = d + 2 by omega]
        · intro H m h2 hm; exact H m h2 (by omega)

/-- The Coq trial-division test is mathlib's `Nat.Prime`. -/
theorem is_prime_eq_true_iff (n : ℕ) : is_prime n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_lt']
  unfold is_prime
  cases Nat.decLt n 2 with
  | isTrue h =>
    rw [if_pos h]
    exact ⟨fun h' => absurd h' Bool.false_ne_true, fun ⟨h2, _⟩ => absurd h (Nat.not_lt.2 h2)⟩
  | isFalse h =>
    rw [if_neg h, is_prime_aux_iff]
    exact ⟨fun H => ⟨by omega, fun m h2 hm hdvd => H m h2 (by omega) (Nat.mod_eq_zero_of_dvd hdvd)⟩,
      fun ⟨_, H⟩ m h2 hm hmod => H m h2 (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

/-- ORACLE: PrimeSelection.v : first_primes. -/
def first_primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- `first_primes` is the increasing list of all primes below 48. -/
theorem first_primes_eq_filter : first_primes = (List.range 48).filter is_prime := by
  decide

theorem mem_first_primes_iff (p : ℕ) : p ∈ first_primes ↔ p < 48 ∧ Nat.Prime p := by
  rw [first_primes_eq_filter, List.mem_filter, List.mem_range, is_prime_eq_true_iff]

/-- ORACLE: PrimeSelection.v : list_product. -/
def list_product : List ℕ → ℕ
  | [] => 1
  | p :: rest => p * list_product rest

theorem list_product_eq (ps : List ℕ) : list_product ps = ps.prod := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [list_product, ih]

/-- ORACLE: PrimeSelection.v : take_n. -/
def take_n {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: take_n n xs

theorem take_n_eq {α : Type*} (n : ℕ) (xs : List α) : take_n n xs = xs.take n := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [take_n, ih]

/-- ORACLE: PrimeSelection.v : modulus_first_k. -/
def modulus_first_k (k : ℕ) : ℕ := list_product (take_n k first_primes)

/-- ORACLE: number-theory/PrimeSelection.v : mod_k_0. -/
theorem mod_k_0 : modulus_first_k 0 = 1 := rfl
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_1. -/
theorem mod_k_1 : modulus_first_k 1 = 2 := rfl
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_2. -/
theorem mod_k_2 : modulus_first_k 2 = 6 := rfl
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_3. -/
theorem mod_k_3 : modulus_first_k 3 = 30 := rfl
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_4. -/
theorem mod_k_4 : modulus_first_k 4 = 210 := rfl
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_5. -/
theorem mod_k_5 : modulus_first_k 5 = 2310 := rfl
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_6. -/
theorem mod_k_6 : modulus_first_k 6 = 30030 := by decide
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_7. -/
theorem mod_k_7 : modulus_first_k 7 = 510510 := by decide
/-- ORACLE: number-theory/PrimeSelection.v : mod_k_8. -/
theorem mod_k_8 : modulus_first_k 8 = 9699690 := by decide

/-! ## Part 2 — monotonicity -/

/-- ORACLE: number-theory/PrimeSelection.v : list_product_pos. -/
theorem list_product_pos (ps : List ℕ) (h : ∀ p ∈ ps, p ≥ 1) : list_product ps ≥ 1 := by
  induction ps with
  | nil => simp [list_product]
  | cons p rest ih =>
    have hp := h p (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    simp only [list_product]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

/-- ORACLE: number-theory/PrimeSelection.v : take_n_product_monotone. -/
theorem take_n_product_monotone (k : ℕ) (xs : List ℕ) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    list_product (take_n k xs) ≤ list_product (take_n (k + 1) xs) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact le_rfl
    | cons x xs =>
      have := hpos x (by simp)
      simp only [take_n, list_product]; omega
  | succ k ih =>
    cases xs with
    | nil => exact le_rfl
    | cons x xs =>
      simp only [take_n, list_product]
      exact Nat.mul_le_mul_left _ (ih xs (fun y hy => hpos y (by simp [hy])))

/-- ORACLE: number-theory/PrimeSelection.v : prime_product_monotone.
  Only `≤`; the header's "strictly increases" is `prime_product_strict` (k < 15) and
  fails for `k ≥ 15` (`prime_product_saturates`). -/
theorem prime_product_monotone (k : ℕ) : modulus_first_k k ≤ modulus_first_k (k + 1) :=
  take_n_product_monotone k first_primes (by decide)

/-- Strict growth while primes remain in the list. -/
theorem prime_product_strict : ∀ k < 15, modulus_first_k k < modulus_first_k (k + 1) := by
  decide

/-- No growth once the 15-element list is exhausted. -/
theorem prime_product_saturates (k : ℕ) (hk : 15 ≤ k) :
    modulus_first_k k = modulus_first_k (k + 1) := by
  unfold modulus_first_k
  rw [take_n_eq, take_n_eq, List.take_of_length_le (by simp [first_primes]; omega),
    List.take_of_length_le (by simp [first_primes]; omega)]

theorem modulus_first_k_mono : Monotone modulus_first_k :=
  monotone_nat_of_le_succ prime_product_monotone

/-! ## Part 3 — capacity rule -/

/-- ORACLE: PrimeSelection.v : k_min. -/
def k_min (y : ℕ) : ℕ :=
  if y ≤ 1 then 0
  else if y ≤ 2 then 1
  else if y ≤ 6 then 2
  else if y ≤ 30 then 3
  else if y ≤ 210 then 4
  else if y ≤ 2310 then 5
  else if y ≤ 30030 then 6
  else if y ≤ 510510 then 7
  else 8

/-- ORACLE: number-theory/PrimeSelection.v : k_min_capacity. -/
theorem k_min_capacity (y : ℕ) (hy : y ≤ 9699690) : modulus_first_k (k_min y) ≥ y := by
  unfold k_min
  split_ifs <;>
    simp only [mod_k_0, mod_k_1, mod_k_2, mod_k_3, mod_k_4, mod_k_5, mod_k_6, mod_k_7,
      mod_k_8] <;> omega

/-- The cap at 8 primes: capacity fails just above `9699690`. -/
theorem k_min_capacity_fails : modulus_first_k (k_min 9699691) < 9699691 := by
  rw [show k_min 9699691 = 8 by decide, mod_k_8]; norm_num


/-! ## Part 4 — minimality -/

/-- ORACLE: number-theory/PrimeSelection.v : k_min_tight.
  Vacuous second conjunct: it is discharged by `modulus_first_k 0 = 1 < y`. The honest
  statements are `k_min_tight_honest` and `k_min_minimal`. -/
theorem k_min_tight (y : ℕ) (hlo : y ≥ 2) (_hhi : y ≤ 9699690) :
    k_min y ≥ 1 ∧
      (k_min y ≥ 1 → modulus_first_k (k_min y - 1) < y ∨ modulus_first_k 0 < y) := by
  refine ⟨?_, fun _ => Or.inr (by rw [mod_k_0]; omega)⟩
  unfold k_min; split_ifs <;> omega

/-- Honest minimality: one prime fewer than `k_min y` is insufficient (any `y ≥ 2`). -/
theorem k_min_tight_honest (y : ℕ) (hlo : y ≥ 2) : modulus_first_k (k_min y - 1) < y := by
  unfold k_min
  split_ifs <;>
    simp only [Nat.reduceSub, mod_k_0, mod_k_1, mod_k_2, mod_k_3, mod_k_4, mod_k_5, mod_k_6,
      mod_k_7] <;> omega

/-- `k_min y` is a lower bound for every sufficient prefix length. -/
theorem k_min_minimal (y k : ℕ) (hk : k < k_min y) : modulus_first_k k < y := by
  have hy : y ≥ 2 := by
    cases Nat.decLe 2 y with
    | isTrue h => exact h
    | isFalse h =>
      exfalso
      have : k_min y = 0 := by unfold k_min; rw [if_pos (by omega)]
      omega
  -- monotonicity from the successor step, by induction on `≤` (mathlib's
  -- `monotone_nat_of_le_succ` uses `Classical.choice`)
  have mono : ∀ {a b : ℕ}, a ≤ b → modulus_first_k a ≤ modulus_first_k b := fun hab => by
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (prime_product_monotone _)
  exact Nat.lt_of_le_of_lt (mono (by omega)) (k_min_tight_honest y hy)

theorem k_min_le_eight (y : ℕ) : k_min y ≤ 8 := by
  unfold k_min; split_ifs <;> omega

theorem k_min_of_gt (y : ℕ) (hy : y > 510510) : k_min y = 8 := by
  unfold k_min; split_ifs <;> omega

/-- ORACLE: number-theory/PrimeSelection.v : k_min_monotone. -/
theorem k_min_monotone (y1 y2 : ℕ) (h : y1 ≤ y2) : k_min y1 ≤ k_min y2 := by
  cases Nat.decLe (k_min y1) (k_min y2) with
  | isTrue h' => exact h'
  | isFalse h' =>
    exfalso
    have hlt := Nat.lt_of_not_le h'
    have h1 := k_min_minimal y1 _ hlt
    cases Nat.decLe y2 9699690 with
    | isTrue hy2 => have := k_min_capacity y2 hy2; omega
    | isFalse hy2 =>
      have := k_min_le_eight y1
      rw [k_min_of_gt y2 (by omega)] at hlt; omega

/-! ## Header claim (3): the first k primes give the smallest product -/

private theorem first_primes_step :
    ∀ k < 15, modulus_first_k (k + 1) = modulus_first_k k * first_primes.getD k 0 := by
  decide

private theorem small_primes_in_take :
    ∀ k < 15, ∀ q < first_primes.getD k 0, is_prime q = true →
      q ∈ first_primes.take k := by
  decide

/-- Header claim (3) FIRST_K_PRIMES_FASTEST of PrimeSelection.v (no Coq theorem):
  any `k ≤ 15` distinct primes have product at least `modulus_first_k k`. -/
theorem first_k_primes_fastest (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hk : s.card ≤ 15) :
    modulus_first_k s.card ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | h0 => simp [mod_k_0]
  | step a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha] at hk ⊢
    rw [Finset.prod_insert ha, first_primes_step _ (by omega), mul_comm a]
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    refine Nat.mul_le_mul (ih hs' (by omega)) ?_
    by_contra hcon
    push_neg at hcon
    have hsub : insert a s ⊆ (first_primes.take s.card).toFinset := by
      intro q hq
      have hqa : q ≤ a := by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact le_rfl
        · exact (hlt q hq).le
      rw [List.mem_toFinset]
      exact small_primes_in_take _ (by omega) q (by omega)
        ((is_prime_eq_true_iff q).2 (hs q hq))
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha] at this
    have h2 := List.toFinset_card_le (first_primes.take s.card)
    rw [List.length_take] at h2
    omega

/-! ## Part 5 — informativeness -/

/-- ORACLE: PrimeSelection.v : DataSet. -/
abbrev DataSet := List (ℕ × ℕ)

/-- ORACLE: PrimeSelection.v : distinct_y_residues. -/
def distinct_y_residues (D : DataSet) (p : ℕ) : List ℕ :=
  (D.map (fun xy => xy.2 % p)).dedup

/-- ORACLE: PrimeSelection.v : y_residues_given. -/
def y_residues_given (D : DataSet) (p xr : ℕ) : List ℕ :=
  ((D.filter (fun xy => xy.1 % p == xr)).map (fun xy => xy.2 % p)).dedup

/-- ORACLE: PrimeSelection.v : prime_is_informative. -/
def prime_is_informative (D : DataSet) (p : ℕ) : Bool :=
  (List.range p).any (fun xr => (y_residues_given D p xr).length == 1)

/-- ORACLE: PrimeSelection.v : empty_data. -/
def empty_data : DataSet := []

/-- ORACLE: number-theory/PrimeSelection.v : empty_data_no_information.
  (The hypothesis `p ≥ 1` is not needed.) -/
theorem empty_data_no_information (p : ℕ) (_hp : p ≥ 1) :
    prime_is_informative empty_data p = false := by
  simp [prime_is_informative, empty_data, y_residues_given]

/-- Honest form: a single data point makes every `p ≥ 1` "informative". -/
theorem single_point_informative_honest (p x y : ℕ) (hp : p ≥ 1) :
    prime_is_informative [(x, y)] p = true := by
  unfold prime_is_informative
  refine List.any_eq_true.2 ⟨x % p, List.mem_range.2 (Nat.mod_lt _ hp), ?_⟩
  -- `decide_eq_true rfl`, not `beq_self_eq_true` (whose `LawfulBEq ℕ` route uses choice)
  have hx : ((x, y).1 % p == x % p) = true := decide_eq_true rfl
  unfold y_residues_given
  rw [List.filter_cons_of_pos (p := fun xy : ℕ × ℕ => xy.1 % p == x % p) hx, List.filter_nil,
    List.map_cons, List.map_nil]
  rfl

/-- ORACLE: number-theory/PrimeSelection.v : single_point_makes_prime_informative.
  The hypotheses `p ≥ 2`, `y < p` are superfluous (`single_point_informative_honest`). -/
theorem single_point_makes_prime_informative (p x y : ℕ) (hp : p ≥ 2) (_hy : y < p) :
    prime_is_informative [(x, y)] p = true :=
  single_point_informative_honest p x y (by omega)

/-- The modulus `1` is "informative" for every nonempty data set. -/
theorem informative_one (D : DataSet) (hD : D ≠ []) : prime_is_informative D 1 = true := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hD
  simp only [prime_is_informative, List.range_one, List.any_cons, List.any_nil,
    Bool.or_false, beq_iff_eq, y_residues_given, Nat.mod_one]
  have key : ∀ n : ℕ, (0 :: List.replicate n (0 : ℕ)).dedup = [0] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.dedup_cons_of_mem (by simp), ih]
  simp [key]

/-! ## Part 6 — the selector -/

/-- ORACLE: PrimeSelection.v : distinct_y_count. -/
def distinct_y_count (D : DataSet) : ℕ := (D.map Prod.snd).dedup.length

/-- ORACLE: PrimeSelection.v : select_primes. -/
def select_primes (D : DataSet) (max_k : ℕ) : List ℕ :=
  take_n (min max_k (k_min (distinct_y_count D))) first_primes

/-- The selector ignores everything about `D` except the number of distinct outputs; in
  particular it never consults `prime_is_informative`. -/
theorem select_primes_depends_only_on_count (D D' : DataSet) (k : ℕ)
    (h : distinct_y_count D = distinct_y_count D') : select_primes D k = select_primes D' k := by
  simp [select_primes, h]

/-- ORACLE: number-theory/PrimeSelection.v : selector_capacity_sufficient. -/
theorem selector_capacity_sufficient (D : DataSet) (max_k : ℕ)
    (hy : distinct_y_count D ≤ 9699690) (hmax : max_k ≥ k_min (distinct_y_count D)) :
    list_product (select_primes D max_k) ≥ distinct_y_count D := by
  unfold select_primes
  rw [Nat.min_eq_right hmax]
  exact k_min_capacity _ hy

/-- ORACLE: number-theory/PrimeSelection.v : selector_deterministic.
  Vacuous: an instance of `x = x`. -/
theorem selector_deterministic (D : DataSet) (max_k : ℕ) :
    select_primes D max_k = select_primes D max_k := rfl

/-! ## Part 7 — capstone -/

/-- ORACLE: number-theory/PrimeSelection.v : PRIME_SELECTION_FROM_DATA.
  A conjunction of the results above; part (e) is vacuous (`rfl`). -/
theorem PRIME_SELECTION_FROM_DATA :
    (∀ y, y ≤ 9699690 → modulus_first_k (k_min y) ≥ y) ∧
    (∀ y1 y2, y1 ≤ y2 → k_min y1 ≤ k_min y2) ∧
    (∀ p x y, p ≥ 2 → y < p → prime_is_informative [(x, y)] p = true) ∧
    (∀ D max_k, distinct_y_count D ≤ 9699690 → max_k ≥ k_min (distinct_y_count D) →
      list_product (select_primes D max_k) ≥ distinct_y_count D) ∧
    (∀ D max_k, select_primes D max_k = select_primes D max_k) :=
  ⟨k_min_capacity, k_min_monotone, single_point_makes_prime_informative,
    selector_capacity_sufficient, selector_deterministic⟩

end TDLean.NumberTheory.PrimeSelection
