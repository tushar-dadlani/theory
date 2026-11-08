/-
  TDLean.Constructive.CxRHUData -- **L1, part 1: a rate of apartness as data.**

  * `Cx.findNat`: unbounded search for a `true` value of a Boolean predicate, terminating because a `true` value is known
    to exist (`∃ n, p n = true`, a mere proposition). Recursion on the accessibility proof, so no choice is used.
  * `Cx.apartData`: from `∃ k, 1/(k+1) ≤ y` (a proposition) a rate `k` **as data**, `{k // 1/(k+1) ≤ y}`, by searching
    the decidable rational test `2/(n+1) ≤ yₙ`. Any proposition "this real is apart from 0 at some rate" thus carries its
    rate, because the test is decidable and the proposition guarantees termination.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUniform
import TDLean.Constructive.PiFacts

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Unbounded search -/

/-- One step upward through `n` with `p n = false`. -/
def upRel (p : Nat → Bool) (a b : Nat) : Prop := a = b + 1 ∧ p b = false

theorem upAcc (p : Nat → Bool) : ∀ d k, p (k + d) = true → Acc (upRel p) k
  | 0, k, h => Acc.intro k (fun _ (hy : upRel p _ k) => by
      have h2 : p k = false := hy.2
      have h3 : p k = true := h
      rw [h2] at h3; exact Bool.noConfusion h3)
  | d + 1, k, h => Acc.intro k (fun y (hy : upRel p y k) => by
      rw [hy.1]
      exact upAcc p d (k + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 d]; exact h))

/-- Search upward from `n`, by recursion on accessibility. -/
def findFrom (p : Nat → Bool) (n : Nat) (a : Acc (upRel p) n) : {m : Nat // p m = true} :=
  Acc.rec (motive := fun _ _ => {m : Nat // p m = true})
    (fun x _ ih =>
      match hx : p x with
      | true => ⟨x, hx⟩
      | false => ih (x + 1) ⟨rfl, hx⟩) a

/-- **Unbounded search**: a `true` value of `p`, as data, from the proposition that one exists. -/
def findNat (p : Nat → Bool) (h : ∃ n, p n = true) : {m : Nat // p m = true} :=
  findFrom p 0 (by
    obtain ⟨n, hn⟩ := h
    exact upAcc p n 0 (by rw [Nat.zero_add]; exact hn))

/-! ## A rate of apartness as data -/

/-- The decidable test `2/(n+1) ≤ yₙ`. -/
def apTest (y : R) (n : Nat) : Bool := decide (Q.Le (invSucc n + invSucc n) (y.seq n))

theorem apTest_sound {y : R} {n : Nat} (h : apTest y n = true) : R.Le (R.ofQ (invSucc n)) y := by
  have hq : Q.Le (invSucc n + invSucc n) (y.seq n) := of_decide_eq_true h
  refine R.le_trans (R.ofQ_le ?_) (seq_lo' y n)
  have e : Q.Eqv (invSucc n + invSucc n + -invSucc n) (invSucc n) := by qeq
  exact Q.le_of_eqv_of_le e (Q.add_le_add hq (Q.le_refl _))

theorem three_inv (k : Nat) : Q.Eqv (invSucc k) (invSucc (3 * k + 2) + invSucc (3 * k + 2) + invSucc (3 * k + 2)) := by
  unfold invSucc; qeq

theorem apTest_complete {y : R} {k : Nat} (h : R.Le (R.ofQ (invSucc k)) y) : apTest y (3 * k + 2) = true := by
  have h1 : Q.Le (invSucc k) (y.seq (3 * k + 2) + invSucc (3 * k + 2)) :=
    R.ofQ_le_reflect (R.le_trans h (seq_hi' y _))
  have h2 := Q.le_of_eqv_of_le (three_inv k) h1
  have h3 := Q.add_le_add h2 (Q.le_refl (-invSucc (3 * k + 2)))
  have e1 : Q.Eqv (invSucc (3 * k + 2) + invSucc (3 * k + 2) + invSucc (3 * k + 2) + -invSucc (3 * k + 2))
      (invSucc (3 * k + 2) + invSucc (3 * k + 2)) := by qeq
  have e2 : Q.Eqv (y.seq (3 * k + 2) + invSucc (3 * k + 2) + -invSucc (3 * k + 2)) (y.seq (3 * k + 2)) := by qeq
  have h4 : Q.Le (invSucc (3 * k + 2) + invSucc (3 * k + 2)) (y.seq (3 * k + 2)) :=
    Q.le_trans (Q.le_of_eqv_of_le e1 (Q.le_refl _)) (Q.le_trans h3 (Q.le_of_eqv_of_le (Q.eqv_symm e2) (Q.le_refl _)))
  exact decide_eq_true h4

/-- **A rate of apartness as data**: from the proposition `∃ k, 1/(k+1) ≤ y`, a rate `k` with `1/(k+1) ≤ y`. -/
def apartData (y : R) (h : ∃ k, R.Le (R.ofQ (invSucc k)) y) : {k : Nat // R.Le (R.ofQ (invSucc k)) y} :=
  let r := findNat (apTest y) (by obtain ⟨k, hk⟩ := h; exact ⟨_, apTest_complete hk⟩)
  ⟨r.1, apTest_sound r.2⟩

end Cx

end TDLean.Constructive
