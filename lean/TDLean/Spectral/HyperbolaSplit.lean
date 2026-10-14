/-
  TDLean.Spectral.HyperbolaSplit

  ORACLE: spectral-theory/HyperbolaSplit.v

  WHAT IS PROVED. `RS F X = ∑_{n=1}^{X} F n` (recursive, as in Rocq; `RS_eq_sum` identifies it
  with `∑ n ∈ Finset.Icc 1 X, F n`). All eighteen Rocq results are transcribed: the algebra of
  `RS` (`RS_ext` … `RS_split`), five `ℕ`-division facts, the reindexings `RS_indic_div`
  (`[d ∣ n]`, `n = d e`) and `RS_indic_le`, `RS_indic_le'` (`d e ≤ X`), and the two headline
  identities, for arbitrary `a b : ℕ → ℝ`:
  * `hyper_iter : ∑_{n≤X} ∑_{d≤X, d∣n} a_d b_{n/d} = ∑_{d≤X} a_d ∑_{e≤X/d} b_e`;
  * `hyper_split` (at `X = N²`):
    `∑_{d≤X} a_d B(X/d) = ∑_{d≤N} a_d B(X/d) + ∑_{e≤N} b_e A(X/e) − A(N) B(N)`.

  PROOF ROUTE (independent of Rocq). `hyper_split` follows from the pointwise indicator
  identity on `d, e ≥ 1` (`indic_split`):
  `[de ≤ N²] = [d ≤ N][de ≤ N²] + [e ≤ N][de ≤ N²] − [d ≤ N][e ≤ N]`,
  summed over the square `[1, N²]²`; Rocq instead splits the `d`-range and swaps sums.

  MATHLIB IDENTIFICATION. The inner sum of `hyper_iter` is the Dirichlet convolution:
  for `f g : ArithmeticFunction ℝ`, `hyper_iter_dirichlet` states
  `∑_{n ∈ [1,X]} (f * g) n = ∑_{d ∈ [1,X]} f d · ∑_{e ∈ [1, X/d]} g e`
  (via `inner_eq_divisors` and mathlib's `ArithmeticFunction.mul_apply`). The `ℕ`-division
  facts are `Nat.div_le_self`, `Nat.le_div_iff_mul_le`, `Nat.succ_div`.

  FINDINGS. All eighteen results are true as stated; none is vacuous. The Rocq `d ∣ n` test is
  `n mod d =? 0`, which for `d = 0` would read `n = 0`; it is harmless because `d` ranges over
  `[1, X]`. `hyper_split` is stated only at perfect squares `X = N²` (as its comment says),
  so it is narrower than the general hyperbola method — no floor of `√X` appears.
  `div_succ_cases`, `mod_unique_loc`, `div_le_self` do not need their `1 ≤ d` hypothesis
  (in Lean's `ℕ`, `n / 0 = 0`, `n % 0 = n`); it is kept for fidelity.
  Axioms: the standard three.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.Spectral.HyperbolaSplit

open Finset

/-! ## Part A -- `RS` and its algebra -/

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS. `∑_{n=1}^{X} F n`. -/
def RS (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | X + 1 => RS F X + F (X + 1)

/-- `RS` is the `Finset` sum over `[1, X]`. -/
theorem RS_eq_sum (F : ℕ → ℝ) (X : ℕ) : RS F X = ∑ n ∈ Icc 1 X, F n := by
  induction X with
  | zero => simp [RS]
  | succ X ih => rw [RS, ih, Finset.sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_ext. -/
theorem RS_ext (F G : ℕ → ℝ) (X : ℕ) (h : ∀ n, 1 ≤ n ∧ n ≤ X → F n = G n) :
    RS F X = RS G X := by
  rw [RS_eq_sum, RS_eq_sum]
  exact sum_congr rfl fun n hn => h n (mem_Icc.1 hn)

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_zero. -/
theorem RS_zero (X : ℕ) : RS (fun _ => 0) X = 0 := by simp [RS_eq_sum]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_plus. -/
theorem RS_plus (F G : ℕ → ℝ) (X : ℕ) :
    RS (fun n => F n + G n) X = RS F X + RS G X := by
  simp [RS_eq_sum, sum_add_distrib]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_minus. -/
theorem RS_minus (F G : ℕ → ℝ) (X : ℕ) :
    RS (fun n => F n - G n) X = RS F X - RS G X := by
  simp [RS_eq_sum, sum_sub_distrib]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_scal. -/
theorem RS_scal (c : ℝ) (F : ℕ → ℝ) (X : ℕ) : RS (fun n => c * F n) X = c * RS F X := by
  simp [RS_eq_sum, mul_sum]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_stab. -/
theorem RS_stab (F : ℕ → ℝ) (X Y : ℕ) (hXY : X ≤ Y) (h : ∀ n, X < n → F n = 0) :
    RS F Y = RS F X := by
  rw [RS_eq_sum, RS_eq_sum]
  refine (sum_subset (Icc_subset_Icc le_rfl hXY) fun n hn hnX => h n ?_).symm
  simp only [mem_Icc] at hn hnX; omega

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_swap. Fubini on a rectangle. -/
theorem RS_swap (G : ℕ → ℕ → ℝ) (X Y : ℕ) :
    RS (fun d => RS (fun e => G d e) Y) X = RS (fun e => RS (fun d => G d e) X) Y := by
  simp only [RS_eq_sum]; exact sum_comm

/-- Restricting `[1, X]` to `d ≤ N`. -/
theorem sum_ite_le (F : ℕ → ℝ) (N X : ℕ) (h : N ≤ X) :
    ∑ d ∈ Icc 1 X, (if d ≤ N then F d else 0) = ∑ d ∈ Icc 1 N, F d := by
  rw [← sum_filter]; congr 1; ext d; simp only [mem_filter, mem_Icc]; omega

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_split. -/
theorem RS_split (F : ℕ → ℝ) (N X : ℕ) (h : N ≤ X) :
    RS F X = RS F N + RS (fun d => if N < d then F d else 0) X := by
  simp only [RS_eq_sum]
  rw [← sum_ite_le F N X h, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ N
  · simp [hd, not_lt.2 hd]
  · simp [hd, lt_of_not_ge hd]

/-! ## Part B -- the `ℕ`-division facts -/

/-- ORACLE: spectral-theory/HyperbolaSplit.v : div_unique_loc. -/
theorem div_unique_loc (a d q r : ℕ) (hd : 1 ≤ d) (hr : r < d) (ha : a = d * q + r) :
    a / d = q := by
  subst ha; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : mod_unique_loc. -/
theorem mod_unique_loc (a d q r : ℕ) (_hd : 1 ≤ d) (hr : r < d) (ha : a = d * q + r) :
    a % d = r := by
  subst ha; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : div_succ_cases. -/
theorem div_succ_cases (d X : ℕ) (_hd : 1 ≤ d) :
    ((X + 1) % d = 0 ∧ (X + 1) / d = X / d + 1) ∨
    ((X + 1) % d ≠ 0 ∧ (X + 1) / d = X / d) := by
  rw [Nat.succ_div]
  by_cases h : d ∣ X + 1
  · exact Or.inl ⟨Nat.mod_eq_zero_of_dvd h, by simp [h]⟩
  · exact Or.inr ⟨fun h' => h (Nat.dvd_of_mod_eq_zero h'), by simp [h]⟩

/-- ORACLE: spectral-theory/HyperbolaSplit.v : le_div_iff. -/
theorem le_div_iff (d e X : ℕ) (hd : 1 ≤ d) : e ≤ X / d ↔ d * e ≤ X := by
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : div_le_self. -/
theorem div_le_self (d X : ℕ) (_hd : 1 ≤ d) : X / d ≤ X := Nat.div_le_self X d

/-! ## Part C -- the two reindexings -/

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_indic_div. -/
theorem RS_indic_div (h : ℕ → ℝ) (d X : ℕ) (hd : 1 ≤ d) :
    RS (fun n => if n % d = 0 then h n else 0) X = RS (fun e => h (d * e)) (X / d) := by
  simp only [RS_eq_sum]
  rw [← sum_filter]
  have hinj : Set.InjOn (fun e => d * e) (Icc 1 (X / d) : Set ℕ) :=
    fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab
  rw [← sum_image (g := fun e => d * e) (f := h) hinj]
  congr 1; ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
    refine ⟨e, ⟨?_, (le_div_iff d e X hd).2 h2⟩, rfl⟩
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; omega
    · exact he
  · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, (le_div_iff d e X hd).1 h2⟩, Nat.mul_mod_right d e⟩
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_indic_le. -/
theorem RS_indic_le (b : ℕ → ℝ) (d X : ℕ) (hd : 1 ≤ d) :
    RS (fun e => if d * e ≤ X then b e else 0) X = RS b (X / d) := by
  simp only [RS_eq_sum]
  rw [← sum_filter]
  congr 1; ext e
  simp only [mem_filter, mem_Icc, le_div_iff d e X hd]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_left e (by omega)) h3⟩, h3⟩

/-- ORACLE: spectral-theory/HyperbolaSplit.v : RS_indic_le'. -/
theorem RS_indic_le' (a : ℕ → ℝ) (e X : ℕ) (he : 1 ≤ e) :
    RS (fun d => if d * e ≤ X then a d else 0) X = RS a (X / e) := by
  rw [← RS_indic_le a e X he]
  simp only [mul_comm]

/-! ## Part D -- the divisor sum as an iterated sum -/

/-- ORACLE: spectral-theory/HyperbolaSplit.v : hyper_iter.
`∑_{n≤X} ∑_{d≤X, d∣n} a_d b_{n/d} = ∑_{d≤X} a_d ∑_{e≤X/d} b_e`. -/
theorem hyper_iter (a b : ℕ → ℝ) (X : ℕ) :
    RS (fun n => RS (fun d => if n % d = 0 then a d * b (n / d) else 0) X) X
      = RS (fun d => a d * RS b (X / d)) X := by
  rw [RS_swap]
  refine RS_ext _ _ X fun d hd => ?_
  rw [RS_indic_div (fun n => a d * b (n / d)) d X hd.1, ← RS_scal]
  refine RS_ext _ _ _ fun e _ => ?_
  simp only [Nat.mul_div_cancel_left e (show 0 < d by omega)]

/-- For `1 ≤ n ≤ X`, the inner sum of `hyper_iter` is the divisor sum. -/
theorem inner_eq_divisors (a b : ℕ → ℝ) (n X : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) :
    RS (fun d => if n % d = 0 then a d * b (n / d) else 0) X
      = ∑ d ∈ n.divisors, a d * b (n / d) := by
  rw [RS_eq_sum, ← sum_filter]
  congr 1; ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨h1, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), (Nat.le_of_dvd (by omega) h1).trans hnX⟩,
      Nat.mod_eq_zero_of_dvd h1⟩

open ArithmeticFunction in
/-- `hyper_iter` for Dirichlet convolution of arithmetic functions:
`∑_{n ∈ [1,X]} (f * g) n = ∑_{d ∈ [1,X]} f d · ∑_{e ∈ [1, X/d]} g e`. -/
theorem hyper_iter_dirichlet (f g : ArithmeticFunction ℝ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (f * g) n = ∑ d ∈ Icc 1 X, f d * ∑ e ∈ Icc 1 (X / d), g e := by
  have h := hyper_iter f g X
  simp only [RS_eq_sum] at h
  rw [← h]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Icc] at hn
  rw [← RS_eq_sum, inner_eq_divisors _ _ n X hn.1 hn.2, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => f x * g y)]

/-! ## Part E -- the hyperbola split at `X = N * N` -/

/-- The pointwise indicator identity behind the hyperbola method. -/
theorem indic_split (N d e : ℕ) (u : ℝ) :
    (if d * e ≤ N * N then u else 0)
      = (if d ≤ N then (if d * e ≤ N * N then u else 0) else 0)
        + (if e ≤ N then (if d * e ≤ N * N then u else 0) else 0)
        - (if d ≤ N then (if e ≤ N then u else 0) else 0) := by
  by_cases hd : d ≤ N <;> by_cases he : e ≤ N
  · have : d * e ≤ N * N := Nat.mul_le_mul hd he
    simp [hd, he, this]
  · simp [hd, he]
  · simp [hd, he]
  · have : ¬ d * e ≤ N * N := by
      push_neg at hd he; exact not_le.2 (Nat.mul_lt_mul'' hd he)
    simp [hd, he, this]

/-- ORACLE: spectral-theory/HyperbolaSplit.v : hyper_split. Dirichlet's hyperbola split at a
perfect square `X = N * N`. -/
theorem hyper_split (a b : ℕ → ℝ) (N : ℕ) :
    RS (fun d => a d * RS b (N * N / d)) (N * N)
      = RS (fun d => a d * RS b (N * N / d)) N
        + RS (fun e => b e * RS a (N * N / e)) N
        - RS a N * RS b N := by
  set X := N * N with hX
  have hNX : N ≤ X := Nat.le_mul_self N
  -- the full region, as a double sum over the square `[1, X]²`
  have hfull : RS (fun d => a d * RS b (X / d)) X
      = ∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X, (if d * e ≤ X then a d * b e else 0) := by
    rw [RS_eq_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [← RS_indic_le b d X (mem_Icc.1 hd).1, ← RS_scal, RS_eq_sum]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have hA : ∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X,
      (if d ≤ N then (if d * e ≤ X then a d * b e else 0) else 0)
      = RS (fun d => a d * RS b (X / d)) N := by
    rw [RS_eq_sum, ← sum_ite_le _ N X hNX]
    refine sum_congr rfl fun d hd => ?_
    by_cases h : d ≤ N
    · simp only [h, if_true]
      rw [← RS_indic_le b d X (mem_Icc.1 hd).1, RS_eq_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    · simp [h]
  have hB : ∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X,
      (if e ≤ N then (if d * e ≤ X then a d * b e else 0) else 0)
      = RS (fun e => b e * RS a (X / e)) N := by
    rw [sum_comm, RS_eq_sum, ← sum_ite_le _ N X hNX]
    refine sum_congr rfl fun e he => ?_
    by_cases h : e ≤ N
    · simp only [h, if_true]
      rw [← RS_indic_le' a e X (mem_Icc.1 he).1, RS_eq_sum, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp [mul_comm]
    · simp [h]
  have hC : ∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X,
      (if d ≤ N then (if e ≤ N then a d * b e else 0) else 0) = RS a N * RS b N := by
    rw [RS_eq_sum, RS_eq_sum, sum_mul_sum, ← sum_ite_le _ N X hNX]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d ≤ N
    · simp only [h, if_true]; exact sum_ite_le _ N X hNX
    · simp [h]
  rw [hfull, ← hA, ← hB, ← hC, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => indic_split N d e _

end TDLean.Spectral.HyperbolaSplit
