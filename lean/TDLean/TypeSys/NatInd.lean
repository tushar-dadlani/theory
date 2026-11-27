/-
  TDLean.TypeSys.NatInd -- **induction for every number**, with a primitive `nat` and its recursor (`λP2` + `nat`).

  With Frege–Dedekind numbers (`Frege.lean`) the induction principle needs a proof of `Ind n` beside `n`, and
  `Π n : Nat. Ind n` is not provable. With a primitive `nat` and the dependent recursor `nrec` the hypothesis goes:

  * **`ind_check`**: `⊢ λP a f n. nrec P a f n : Π P : nat → *. P 0 → (Π m. P m → P (S m)) → Π n : nat. P n`;
  * **`indAll_check`**: `Π n : nat. Ind n`, Frege's predicate now holds of every number;
  * `add` by recursion (`add_check`), computing correctly for all inputs (**`add_conv`**);
  * **`addZero_check`**: `Π n : nat. add n 0 = n` (Leibniz), proved by internal induction, with no hypothesis on `n`.

  Every check is run by the kernel (`decide +kernel`) on the checker of `NatTy.lean`, proved sound.
-/
import TDLean.TypeSys.NatTy

namespace TDLean.TypeSys.PN

open Tm

/-! ## Named terms -/

/-- Terms with named binders. -/
inductive NP where
  | srt (s : Nat)
  | v (x : Nat)
  | pi (x : Nat) (A B : NP)
  | lam (x : Nat) (A b : NP)
  | app (f a : NP)
  | nat
  | zero
  | succ (n : NP)
  | nrec (P a f n : NP)

namespace NP

def idx : List Nat → Nat → Nat
  | [], _ => 1000000
  | y :: ys, x => if x = y then 0 else idx ys x + 1

def db (ctx : List Nat) : NP → Tm
  | srt s => .srt s
  | v x => .var (idx ctx x)
  | pi x A B => .pi (db ctx A) (db (x :: ctx) B)
  | lam x A b => .lam (db ctx A) (db (x :: ctx) b)
  | app f a => .app (db ctx f) (db ctx a)
  | nat => .nat
  | zero => .zero
  | succ n => .succ (db ctx n)
  | nrec P a f n => .nrec (db ctx P) (db ctx a) (db ctx f) (db ctx n)

end NP

namespace Ni
open NP

abbrev n := 1
abbrev P := 2
abbrev z := 3
abbrev s := 4
abbrev m := 5
abbrev Q := 7
abbrev q := 8
abbrev k := 9
abbrev e := 10
abbrev d := 11
abbrev x := 12
abbrev y := 13
abbrev r := 14

def star : NP := .srt 0
def arr (A B : NP) : NP := .pi d A B
def ap2 (a b c : NP) : NP := .app (.app a b) c
def N : NP := .nat
/-- `nat → *`. -/
def Pty : NP := arr N star
/-- `Π m : nat. P m → P (S m)`. -/
def stepTy : NP := .pi m N (arr (.app (.v P) (.v m)) (.app (.v P) (.succ (.v m))))
/-- `Π P : nat → *. P 0 → (Π m. P m → P (S m)) → Π n : nat. P n`. -/
def indT : NP := .pi P Pty (arr (.app (.v P) .zero) (arr stepTy (.pi n N (.app (.v P) (.v n)))))
def ind : NP := .lam P Pty (.lam z (.app (.v P) .zero) (.lam s stepTy (.lam n N (.nrec (.v P) (.v z) (.v s) (.v n)))))
/-- Frege's predicate: `Ind n = Π P : nat → *. P 0 → (Π m. P m → P (S m)) → P n`. -/
def Ind (t : NP) : NP := .pi P Pty (arr (.app (.v P) .zero) (arr stepTy (.app (.v P) t)))
def indAllT : NP := .pi n N (Ind (.v n))
def indAll : NP := .lam n N (.lam P Pty (.lam z (.app (.v P) .zero) (.lam s stepTy (.nrec (.v P) (.v z) (.v s) (.v n)))))
/-- `add x y`, by recursion on `x`: `add 0 y = y`, `add (S x) y = S (add x y)`. -/
def add : NP := .lam x N (.lam y N (.nrec (.lam k N N) (.v y) (.lam m N (.lam r N (.succ (.v r)))) (.v x)))
def addT : NP := arr N (arr N N)
/-- Leibniz equality on `nat`. -/
def Eq (a b : NP) : NP := .pi Q Pty (arr (.app (.v Q) a) (.app (.v Q) b))
def addZeroT : NP := .pi n N (Eq (ap2 add (.v n) .zero) (.v n))
def P' : NP := .lam k N (Eq (ap2 add (.v k) .zero) (.v k))
def base : NP := .lam Q Pty (.lam q (.app (.v Q) .zero) (.v q))
def stepP : NP := .lam m N (.lam e (Eq (ap2 add (.v m) .zero) (.v m)) (.lam Q Pty (.lam q
  (.app (.v Q) (ap2 add (.succ (.v m)) .zero)) (ap2 (.v e) (.lam k N (.app (.v Q) (.succ (.v k)))) (.v q)))))
def addZero : NP := .lam n N (.nrec P' base stepP (.v n))

end Ni

open Ni

/-! ## The checks -/

/-- **Induction is a closed term**: `Π P : nat → *. P 0 → (Π m. P m → P (S m)) → Π n : nat. P n`. -/
theorem ind_check : checks lamPN 100 60 (ind.db []) (indT.db []) = true := by decide +kernel

/-- **Every number is inductive**: `Π n : nat. Ind n`, which `Frege.lean` cannot prove for Church numerals. -/
theorem indAll_check : checks lamPN 100 60 (indAll.db []) (indAllT.db []) = true := by decide +kernel

theorem add_check : checks lamPN 100 60 (add.db []) (addT.db []) = true := by decide +kernel

/-- **`Π n : nat. add n 0 = n`**, by internal induction, for every `n`. -/
theorem addZero_check : checks lamPN 200 60 (addZero.db []) (addZeroT.db []) = true := by decide +kernel

theorem ind_der : Der lamPN [] (ind.db []) (indT.db []) := checks_sound ind_check
theorem indAll_der : Der lamPN [] (indAll.db []) (indAllT.db []) := checks_sound indAll_check
theorem add_der : Der lamPN [] (add.db []) (addT.db []) := checks_sound add_check
theorem addZero_der : Der lamPN [] (addZero.db []) (addZeroT.db []) := checks_sound addZero_check

/-! ## `add` computes -/

theorem conv_succ {a b : Tm} (h : Conv a b) : Conv (succ a) (succ b) := by
  induction h with
  | refl => exact Conv.refl _
  | step h => exact Conv.step (Step.succ h)
  | symm _ ih => exact Conv.symm ih
  | trans _ _ ih1 ih2 => exact Conv.trans ih1 ih2

/-- `succⁿ t`. -/
def iterS : Nat → Tm → Tm
  | 0, t => t
  | m + 1, t => succ (iterS m t)

/-- The recursion behind `add`. -/
theorem addRec_conv (y : Tm) : ∀ m : Nat,
    Conv (Tm.nrec (.lam .nat .nat) y (.lam .nat (.lam .nat (.succ (.var 0)))) (num m)) (iterS m y)
  | 0 => Conv.step (Step.iz _ _ _)
  | m + 1 => by
    refine Conv.trans (Conv.step (Step.is _ _ _ _)) ?_
    refine Conv.trans (Conv.step (Step.appL _ (Step.beta _ _ _))) ?_
    refine Conv.trans (Conv.step (Step.beta _ _ _)) ?_
    show Conv (succ (lift 0 0 _)) (succ (iterS m y))
    rw [lift_zero]
    exact conv_succ (addRec_conv y m)

theorem iterS_num : ∀ (m n : Nat), iterS m (num n) = num (m + n)
  | 0, n => by simp only [iterS, Nat.zero_add]
  | m + 1, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [iterS, iterS_num m n]; rfl

theorem lift_num (d c : Nat) : ∀ n : Nat, lift d c (num n) = num n
  | 0 => rfl
  | n + 1 => by simp only [num, lift, lift_num d c n]

theorem inst_num (j : Nat) (t : Tm) : ∀ n : Nat, inst j t (num n) = num n
  | 0 => rfl
  | n + 1 => by simp only [num, inst, inst_num j t n]

theorem add_db : add.db [] = .lam .nat (.lam .nat
    (.nrec (.lam .nat .nat) (.var 0) (.lam .nat (.lam .nat (.succ (.var 0)))) (.var 1))) := rfl

/-- **`add` is addition**: `add m̄ n̄` converts to the numeral `m + n`. -/
theorem add_conv (m n : Nat) : Conv (.app (.app (add.db []) (num m)) (num n)) (num (m + n)) := by
  rw [add_db]
  refine Conv.trans (Conv.step (Step.appL _ (Step.beta _ _ _))) ?_
  refine Conv.trans (Conv.step (Step.beta _ _ _)) ?_
  have e : inst 0 (num n) (inst 1 (num m) (.nrec (.lam .nat .nat) (.var 0) (.lam .nat (.lam .nat (.succ (.var 0))))
      (.var 1))) = Tm.nrec (.lam .nat .nat) (num n) (.lam .nat (.lam .nat (.succ (.var 0)))) (num m) := by
    simp [inst, lift_num, inst_num]
  rw [e, ← iterS_num]
  exact addRec_conv _ m

end TDLean.TypeSys.PN
