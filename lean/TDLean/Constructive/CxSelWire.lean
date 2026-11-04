/-
  TDLean.Constructive.CxSelWire -- **H4 (Selberg): helpers for the wiring** (W708).

  Nonnegativity of finite sums (`sumR_nn`, `BkE_nn`), a term of a natural sum is at most the sum (`le_natSum`), and
  a mesh `(b − a)/(N+1)` with `|b − a| ≤ B`, `N + 1 ≥ (B+1)(W+1)` is at most `1/(W+1)` (`step_small`), for choosing the
  decision and quadrature meshes of `selberg_cond` beyond the internal moduli.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelRat

namespace TDLean.Constructive

open Q

namespace Cx

theorem sumR_nn {g : Nat → R} (h : ∀ i, R.Le (R.ofQ 0) (g i)) : ∀ n, R.Le (R.ofQ 0) (R.sumR g n)
  | 0 => h 0
  | n + 1 => R.add_nn (sumR_nn h n) (h (n + 1))

theorem BkE_nn (A C0 : Nat) (η : Q) (N N1 S0 Rb : Nat) : R.Le (R.ofQ 0) (BkE A C0 η N N1 S0 Rb) :=
  R.add_nn (sumR_nn (fun _ => sumR_nn (fun _ => R.mul_nonneg (R.abs_nonneg _) (R.exp_nonneg _)) _) _)
    (R.mul_nonneg (sumR_nn (fun _ => sumR_nn (fun _ => R.mul_nonneg (R.abs_nonneg _)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))) _) _)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))))

/-- A term of a finite sum of naturals is at most the sum. -/
theorem le_natSum (f : Nat → Nat) : ∀ {n k : Nat}, k ≤ n → f k ≤ (List.range (n + 1)).foldr (fun i s => f i + s) 0
  | 0, k, h => by
    have : k = 0 := by omega
    subst this; simp
  | n + 1, k, h => by
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · have ih := le_natSum f (n := n) (k := k) (by omega)
      have mono : ∀ (l : List Nat) (a b : Nat), a ≤ b → l.foldr (fun i s => f i + s) a ≤ l.foldr (fun i s => f i + s) b := by
        intro l; induction l with
        | nil => intro a b h; simpa using h
        | cons x l ih' => intro a b h; simp only [List.foldr_cons]; exact Nat.add_le_add_left (ih' a b h) _
      exact Nat.le_trans ih (mono _ 0 _ (Nat.zero_le _))
    · have : k = n + 1 := by omega
      subst this
      have low : ∀ (l : List Nat) (a : Nat), a ≤ l.foldr (fun i s => f i + s) a := by
        intro l; induction l with
        | nil => intro a; simp
        | cons x l ih' => intro a; simp only [List.foldr_cons]; exact Nat.le_trans (ih' a) (Nat.le_add_left _ _)
      exact Nat.le_trans (Nat.le_add_right _ 0) (low _ _)

/-- A mesh `(b − a)/(N+1)` with `|b − a| ≤ B` and `N + 1 ≥ (B+1)(W+1)` is `≤ 1/(W+1)`. -/
theorem step_small {a b : Q} {B W Nm : Nat} (hab : Q.Le (Q.abs (b - a)) (mq B)) (hN : (B + 1) * (W + 1) ≤ Nm + 1) :
    Q.Le (Q.abs (R.step a b Nm)) (invSucc W) := by
  unfold R.step
  have h1 : Q.Eqv (Q.abs ((b - a) * invSucc Nm)) (Q.abs (b - a) * invSucc Nm) :=
    Q.eqv_trans (Q.abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (Q.abs_of_nonneg (invSucc_nonneg _)))
  refine Q.le_trans (Q.le_of_eqv h1) (Q.le_trans (Q.mul_le_mul (Q.abs_nonneg _) hab (invSucc_nonneg _) (Q.le_refl _)) ?_)
  have hN' : B * (W + 1) ≤ Nm + 1 := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ B)) hN
  have hZ : ((B * (W + 1) : Nat) : Int) ≤ ((Nm + 1 : Nat) : Int) := Int.ofNat_le.mpr hN'
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  push_cast at hZ ⊢
  simp only [Int.mul_one, Int.one_mul] at hZ ⊢
  exact hZ

end Cx

end TDLean.Constructive
