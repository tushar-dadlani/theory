/-
  TDLean.PureReal.SignVarQ -- **SV2: sign changes of finite lists of rationals, with no axioms at all.**

  The sign of a rational is decided (`Q.sgn`), so a finite list of rationals has a computed number of sign
  changes `V (signs l)`. The laws of `SignVar` (SV1) apply through one arithmetic fact.

  * `Q.sgn_btw`: **the one arithmetic fact**. If `c = p·a + q·b` with `p, q ≥ 0`, the sign of `c` is between
    the signs of `a` and `b` (`SV.Btw`).
  * **Discrete Rolle** (`Q.rolle`, `Q.rolle_delta`): a list changes sign at most once more than its list of
    consecutive differences. Iterated (`Q.rolle_iter`): `V x ≤ V (Δᵏ x) + k`. Hence, if the `k`-th
    differences never change sign, the list changes sign at most `k` times (`Q.var_le_of_delta`); this is
    the finite form of "a polynomial of degree `k` has at most `k` real zeros".
  * **Variation diminishing** (`Q.vd_avgs`): the moving averages `p·xᵢ + q·xᵢ₊₁` with `p, q ≥ 0` have no
    more sign changes than `x`.
  * **Refinement** (`Q.V_sublist_signs`): a sample has at least as many sign changes as any subsample.

  Scope: statements about finite lists of rationals. Nothing here concerns `ζ`, and nothing here says where
  a function changes sign between two sample points.
-/
import TDLean.PureReal.SignVar
import TDLean.PureReal.Order

namespace TDLean.PureReal

namespace Q

open SV

/-- **The sign of a rational**, decided. -/
def sgn (a : Q) : Sg :=
  match decLt 0 a with
  | isTrue _ => .pos
  | isFalse _ =>
    match decLt a 0 with
    | isTrue _ => .neg
    | isFalse _ => .zero

theorem sgn_nn {a : Q} (h : Le 0 a) : (sgn a).NN := by
  unfold sgn
  cases decLt 0 a with
  | isTrue _ => exact True.intro
  | isFalse _ =>
    cases decLt a 0 with
    | isTrue h' => exact absurd h' (not_lt_of_le h)
    | isFalse _ => exact True.intro

theorem nn_of_sgn {a : Q} : (sgn a).NN → Le 0 a := by
  unfold sgn
  cases decLt 0 a with
  | isTrue h => intro _; exact le_of_lt h
  | isFalse _ =>
    cases decLt a 0 with
    | isTrue _ => intro h; exact h.elim
    | isFalse h => intro _; exact le_of_not_lt h

theorem sgn_np {a : Q} (h : Le a 0) : (sgn a).NP := by
  unfold sgn
  cases decLt 0 a with
  | isTrue h' => exact absurd h' (not_lt_of_le h)
  | isFalse _ =>
    cases decLt a 0 with
    | isTrue _ => exact True.intro
    | isFalse _ => exact True.intro

theorem np_of_sgn {a : Q} : (sgn a).NP → Le a 0 := by
  unfold sgn
  cases decLt 0 a with
  | isTrue _ => intro h; exact h.elim
  | isFalse h =>
    cases decLt a 0 with
    | isTrue _ => intro _; exact le_of_not_lt h
    | isFalse _ => intro _; exact le_of_not_lt h

theorem neg_nonneg_of_le {a : Q} (h : Le a 0) : Le 0 (-a) :=
  le_of_eqv_of_le (add_neg_self a) (le_of_le_of_eqv (add_le_add h (le_refl (-a))) (zero_add (-a)))

/-- **The one arithmetic fact**: a combination with nonnegative weights has a sign between the signs of
its two terms. -/
theorem sgn_btw {a b c p q : Q} (hp : Le 0 p) (hq : Le 0 q) (h : Eqv c (p * a + q * b)) :
    Btw (sgn a) (sgn b) (sgn c) :=
  ⟨fun ha hb => sgn_nn (le_of_le_of_eqv
      (add_nonneg (mul_nonneg hp (nn_of_sgn ha)) (mul_nonneg hq (nn_of_sgn hb))) (eqv_symm' h)),
   fun ha hb => sgn_np (le_of_le_of_eqv
      (le_add_of_nonneg_right (a := c) (add_nonneg (mul_nonneg hp (neg_nonneg_of_le (np_of_sgn ha)))
        (mul_nonneg hq (neg_nonneg_of_le (np_of_sgn hb)))))
      (eqv_trans' (add_respects h (eqv_refl' _)) (by pring)))⟩

/-- The signs of a list of rationals. -/
def signs : List Q → List Sg
  | [] => []
  | a :: l => sgn a :: signs l

/-- The differences `l₀ − a, l₁ − l₀, …` of the list `a :: l`. -/
def diffs : Q → List Q → List Q
  | _, [] => []
  | a, b :: l => (b - a) :: diffs b l

/-- The list of consecutive differences. -/
def delta : List Q → List Q
  | [] => []
  | a :: l => diffs a l

/-- The `k`-th differences. -/
def deltaK : Nat → List Q → List Q
  | 0, l => l
  | k + 1, l => deltaK k (delta l)

/-- The moving averages `p·a + q·l₀, p·l₀ + q·l₁, …` of the list `a :: l`. -/
def avgs (p q : Q) : Q → List Q → List Q
  | _, [] => []
  | a, b :: l => (p * a + q * b) :: avgs p q b l

theorem one_nonneg : Le 0 (1 : Q) := ofNat_nonneg 1

theorem run_diffs (l : List Q) : ∀ a, Run (sgn a) (signs (diffs a l)) (signs l) := by
  induction l with
  | nil => intro a; exact Run.nil _
  | cons b l ih =>
    intro a
    exact Run.cons (sgn_btw one_nonneg one_nonneg (show Eqv b (1 * a + 1 * (b - a)) by pring)) (ih b)

theorem avg_avgs {p q : Q} (hp : Le 0 p) (hq : Le 0 q) (l : List Q) :
    ∀ a, Avg (sgn a) (signs l) (signs (avgs p q a l)) := by
  induction l with
  | nil => intro a; exact Avg.nil _
  | cons b l ih => intro a; exact Avg.cons (sgn_btw hp hq (eqv_refl' _)) (ih b)

/-- **Discrete Rolle for rationals**: `a :: l` changes sign at most once more than its differences. -/
theorem rolle (a : Q) (l : List Q) : V (signs (a :: l)) ≤ V (signs (diffs a l)) + 1 :=
  run_V (run_diffs l a)

theorem rolle_delta (l : List Q) : V (signs l) ≤ V (signs (delta l)) + 1 := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l => exact rolle a l

/-- **Iterated Rolle**: `V x ≤ V (Δᵏ x) + k`. -/
theorem rolle_iter (k : Nat) : ∀ l : List Q, V (signs l) ≤ V (signs (deltaK k l)) + k := by
  induction k with
  | zero => intro l; exact Nat.le_refl _
  | succ k ih => intro l; exact Nat.le_trans (rolle_delta l) (Nat.succ_le_succ (ih (delta l)))

/-- **If the `k`-th differences never change sign, the list changes sign at most `k` times.** -/
theorem var_le_of_delta {k : Nat} {l : List Q} (h : V (signs (deltaK k l)) = 0) : V (signs l) ≤ k := by
  have := rolle_iter k l
  rw [h] at this
  exact Nat.le_trans this (Nat.le_of_eq (Nat.zero_add k))

/-- **Variation diminishing for rationals**: moving averages with weights `p, q ≥ 0` have no more sign
changes than the list. -/
theorem vd_avgs {p q : Q} (hp : Le 0 p) (hq : Le 0 q) (a : Q) (l : List Q) :
    V (signs (avgs p q a l)) ≤ V (signs (a :: l)) :=
  avg_V (avg_avgs hp hq l a)

theorem signs_sublist {l₁ l₂ : List Q} (h : l₁.Sublist l₂) : (signs l₁).Sublist (signs l₂) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => exact .cons _ ih
  | cons₂ a _ ih => exact .cons₂ _ ih

/-- **A finer sample sees at least as many sign changes.** -/
theorem V_sublist_signs {l₁ l₂ : List Q} (h : l₁.Sublist l₂) : V (signs l₁) ≤ V (signs l₂) :=
  V_sublist (signs_sublist h)

end Q

end TDLean.PureReal

