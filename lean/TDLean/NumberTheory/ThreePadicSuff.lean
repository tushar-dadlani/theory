/-
  TDLean.NumberTheory.ThreePadicSuff

  ORACLE: number-theory/three_padic_suff.v

  What the Rocq file proves. Over the shared alphabet `Sym3 = {I, N, F}` (here
  `TDLean.NumberTheory.Sym3`; `adelic_op` is verbatim `Sym3.op`, i.e. multiplication in
  `SignType` with I = +1, N = −1, F = 0 via `Sym3.mulEquiv`), and the classifier
  `field_full n` = F if `3 ∣ n`, else I if `2 ∣ n`, else N:
  * `field_full : ℕ → Sym3` is surjective (the three "necessity" theorems and the three
    "without_*" theorems are all equivalent to this; `field_full_surjective`);
  * `field_full` has period 6, with table `F N I F I N` on `0..5`;
  * three entries of the `SignType` multiplication table: `N·N = I`, `I·I = I`, and
    `F` absorbing.
  No p-adic ring, no `ℚ_p`, no `ℝ`, no adele ring and no product formula is formalised.

  mathlib identification.
  * `adelic_op` = `SignType` multiplication (`adelic_op_eq`, from `Sym3.mulEquiv`); the
    "product formula" `N ∘ N = I` is `(-1) * (-1) = 1` in `SignType`
    (`product_formula_N_signType`).
  * `field_full` factors through `ZMod 3 × ZMod 2` (`field_full_eq_classify`), hence is
    `Function.Periodic field_full 6`; 6 is its least period (`field_full_not_periodic`).
  * "Balanced thirds" honestly: each symbol has exactly 2 preimages in `Finset.range 6`
    (`balanced_thirds_card`).

  Findings.
  * `field_covers_all` holds for every function into `Sym3` (it is exhaustion of the
    inductive type), so it is not a "sufficiency" result.
  * The labels in the file are inconsistent with the definitions: the header assigns
    `Q_2 ↦ F_s` ("2-adic absorbs: even structure dominates") but `field_full n = F` iff
    `3 ∣ n`, and even `n` not divisible by 3 go to `I` (Q_∞). The companion file
    `adelic_padic.v` assigns `prime_axis 2 = I`, `prime_axis 3 = F`, the opposite of this
    file's `Q_2 ↦ F`, `Q_3 ↦ N` labelling.
  * `diagonal_derives_from_axes` and `product_formula_N` are the same statement;
    `diagonal_is_fixed_point` and `product_formula_I` are the same statement.
  * "Three p-adic rings are necessary and sufficient to determine an adelic composition of
    ℝ" is interpretation; the master theorem is the conjunction listed above.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.ThreePadicSuff

open TDLean.NumberTheory (Sym3)
open TDLean.NumberTheory.Sym3

/-! ## Part 1: the symbols -/

/-- ORACLE: number-theory/three_padic_suff.v : adelic_op (= `TDLean.NumberTheory.Sym3.op`,
  same table as adelic_padic.v : field_op). -/
abbrev adelic_op := Sym3.op

/-- `adelic_op` is multiplication in `SignType` (I = 1, N = −1, F = 0). -/
theorem adelic_op_eq (a b : Sym3) :
    adelic_op a b = Sym3.mulEquiv.symm (Sym3.mulEquiv a * Sym3.mulEquiv b) :=
  Sym3.op_eq a b

/-- ORACLE: number-theory/three_padic_suff.v : field_full, verbatim. -/
def field_full (n : ℕ) : Sym3 :=
  if n % 3 = 0 then F else if n % 2 = 0 then I else N

/-! ## Part 2: "necessity" -/

/-- ORACLE: number-theory/three_padic_suff.v : three_symbols_distinct. -/
theorem three_symbols_distinct : I ≠ N ∧ N ≠ F ∧ I ≠ F := by decide

/-- ORACLE: number-theory/three_padic_suff.v : field_covers_all.
  True of every function into `Sym3` (exhaustion of the inductive type). -/
theorem field_covers_all (n : ℕ) :
    field_full n = I ∨ field_full n = N ∨ field_full n = F := by
  cases field_full n <;> simp

/-- ORACLE: number-theory/three_padic_suff.v : F_s_necessary. -/
theorem F_s_necessary : ∃ n, field_full n = F := ⟨0, rfl⟩

/-- ORACLE: number-theory/three_padic_suff.v : N_s_necessary. -/
theorem N_s_necessary : ∃ n, field_full n = N := ⟨1, rfl⟩

/-- ORACLE: number-theory/three_padic_suff.v : I_s_necessary. -/
theorem I_s_necessary : ∃ n, field_full n = I := ⟨2, rfl⟩

/-- The three "necessity" theorems together: `field_full` is surjective. -/
theorem field_full_surjective : Function.Surjective field_full
  | I => I_s_necessary
  | N => N_s_necessary
  | F => F_s_necessary

/-- ORACLE: number-theory/three_padic_suff.v : without_F_s_incomplete. -/
theorem without_F_s_incomplete : ¬ ∀ n, field_full n = I ∨ field_full n = N := fun h => by
  rcases h 0 with h | h <;> exact absurd h (by decide)

/-- ORACLE: number-theory/three_padic_suff.v : without_N_s_incomplete. -/
theorem without_N_s_incomplete : ¬ ∀ n, field_full n = I ∨ field_full n = F := fun h => by
  rcases h 1 with h | h <;> exact absurd h (by decide)

/-- ORACLE: number-theory/three_padic_suff.v : without_I_s_incomplete. -/
theorem without_I_s_incomplete : ¬ ∀ n, field_full n = N ∨ field_full n = F := fun h => by
  rcases h 2 with h | h <;> exact absurd h (by decide)

/-! ## Part 3: period 6 -/

/-- The classifier on `ZMod 3 × ZMod 2`. -/
def classify (a : ZMod 3) (b : ZMod 2) : Sym3 :=
  if a = 0 then F else if b = 0 then I else N

/-- `field_full` factors through `ZMod 3 × ZMod 2` (≃+* `ZMod 6`, `ZMod.chineseRemainder`). -/
theorem field_full_eq_classify (n : ℕ) : field_full n = classify (n : ZMod 3) (n : ZMod 2) := by
  simp only [field_full, classify, ZModChoiceFree.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- `field_full` is 6-periodic. -/
theorem field_full_periodic : Function.Periodic field_full 6 := fun n => by
  rw [field_full_eq_classify, field_full_eq_classify]
  have h3 : (6 : ZMod 3) = 0 := by decide
  have h2 : (6 : ZMod 2) = 0 := by decide
  push_cast
  rw [h3, h2, add_zero, add_zero]

/-- ORACLE: number-theory/three_padic_suff.v : field_period_6. -/
theorem field_period_6 (n : ℕ) : field_full n = field_full (n + 6) :=
  (field_full_periodic n).symm

/-- 6 is the least period: no `d ∈ {1, …, 5}` is a period. -/
theorem field_full_not_periodic (d : ℕ) (hd0 : 0 < d) (hd : d < 6) :
    ¬ Function.Periodic field_full d := fun h => by
  have h0 := h 0
  have h1 := h 1
  match d, hd0, hd, h0, h1 with
  | 1, _, _, h0, h1 => revert h0 h1; decide
  | 2, _, _, h0, h1 => revert h0 h1; decide
  | 3, _, _, h0, h1 => revert h0 h1; decide
  | 4, _, _, h0, h1 => revert h0 h1; decide
  | 5, _, _, h0, h1 => revert h0 h1; decide

/-- ORACLE: number-theory/three_padic_suff.v : six_cycle_complete. -/
theorem six_cycle_complete :
    field_full 0 = F ∧ field_full 1 = N ∧ field_full 2 = I ∧
      field_full 3 = F ∧ field_full 4 = I ∧ field_full 5 = N := by decide

/-- ORACLE: number-theory/three_padic_suff.v : balanced_thirds.
  As stated: six table entries. The counting claim ("each symbol covers exactly 2 of every
  6") is `balanced_thirds_card`. -/
theorem balanced_thirds :
    (field_full 0 = F ∧ field_full 3 = F) ∧ (field_full 2 = I ∧ field_full 4 = I) ∧
      (field_full 1 = N ∧ field_full 5 = N) := by decide

/-- Each symbol has exactly two preimages in `{0, …, 5}`. -/
theorem balanced_thirds_card (s : Sym3) :
    ((Finset.range 6).filter (fun n => field_full n = s)).card = 2 := by
  revert s; decide

/-! ## Part 4: the multiplication table -/

/-- ORACLE: number-theory/three_padic_suff.v : diagonal_derives_from_axes. -/
theorem diagonal_derives_from_axes : adelic_op N N = I := rfl

/-- ORACLE: number-theory/three_padic_suff.v : diagonal_is_fixed_point. -/
theorem diagonal_is_fixed_point : adelic_op I I = I := rfl

/-- ORACLE: number-theory/three_padic_suff.v : two_adic_dominates. `F` (= `0` in
  `SignType`) is absorbing. -/
theorem two_adic_dominates (s : Sym3) : adelic_op F s = F ∧ adelic_op s F = F := by
  cases s <;> decide

/-! ## Part 5: the "product formula" -/

/-- ORACLE: number-theory/three_padic_suff.v : product_formula_N.
  Same statement as `diagonal_derives_from_axes`. -/
theorem product_formula_N : adelic_op N N = I := rfl

/-- ORACLE: number-theory/three_padic_suff.v : product_formula_I.
  Same statement as `diagonal_is_fixed_point`. -/
theorem product_formula_I : adelic_op I I = I := rfl

/-- What the "product formula" is: `(-1) * (-1) = 1` in `SignType`. -/
theorem product_formula_N_signType :
    Sym3.mulEquiv (adelic_op N N) = Sym3.mulEquiv N * Sym3.mulEquiv N := by decide

/-! ## Master theorem -/

/-- ORACLE: number-theory/three_padic_suff.v : THREE_PADIC_NECESSARY_AND_SUFFICIENT.
  Conjunction of: surjectivity of `field_full` (stated six ways), `Sym3` exhaustion,
  6-periodicity, the table on `0..5`, and three `SignType` multiplication-table entries. -/
theorem THREE_PADIC_NECESSARY_AND_SUFFICIENT :
    (∃ n, field_full n = F) ∧ (∃ n, field_full n = N) ∧ (∃ n, field_full n = I) ∧
    (¬ ∀ n, field_full n = I ∨ field_full n = N) ∧
    (¬ ∀ n, field_full n = I ∨ field_full n = F) ∧
    (¬ ∀ n, field_full n = N ∨ field_full n = F) ∧
    (∀ n, field_full n = I ∨ field_full n = N ∨ field_full n = F) ∧
    (∀ n, field_full n = field_full (n + 6)) ∧
    (field_full 0 = F ∧ field_full 1 = N ∧ field_full 2 = I ∧
      field_full 3 = F ∧ field_full 4 = I ∧ field_full 5 = N) ∧
    adelic_op N N = I ∧ adelic_op I I = I ∧ (∀ s, adelic_op F s = F) :=
  ⟨F_s_necessary, N_s_necessary, I_s_necessary, without_F_s_incomplete,
    without_N_s_incomplete, without_I_s_incomplete, field_covers_all, field_period_6,
    six_cycle_complete, rfl, rfl, fun s => (two_adic_dominates s).1⟩

end TDLean.NumberTheory.ThreePadicSuff
