/-
  TDLean.TypeSys.LargeInd -- **`0 ≠ 1` inside the system**: with large elimination, `λP2` with `nat` proves the
  Peano axioms about `zero` and `succ`, and does not prove `0 = 1`.

  * `IsZ k = ncase ⊤ (λ_. ⊥) k`, a type that depends on a number: `⊤` at `zero`, `⊥` at every successor;
  * **`zns_check`**: `⊢ Π n : nat. zero = succ n → ⊥` (Leibniz equality, instantiated at `IsZ`);
  * **`succInj_check`**: `⊢ Π m n : nat. succ m = succ n → m = n` (instantiated at `Q ∘ pred`, `pred` by the small
    recursor);
  * **`zero_ne_one`**: no closed term has type `zero = succ zero` (from `zns` and consistency, `lamPL_consistent`).
  Without large elimination (`lamPN`) neither `zns` nor `0 ≠ 1` is provable inside the system; `0 = 1` is still not
  provable there (`PN.zero_ne_one`, through the embedding `emb`).

  The checks run in the kernel on the checker of `LargeTy.lean`, proved sound.
-/
import TDLean.TypeSys.LargeModel

namespace TDLean.TypeSys.PL

open Tm

/-- Terms with named binders. -/
inductive NL where
  | srt (s : Nat)
  | v (x : Nat)
  | pi (x : Nat) (A B : NL)
  | lam (x : Nat) (A b : NL)
  | app (f a : NL)
  | nat
  | zero
  | succ (n : NL)
  | nrec (P a f n : NL)
  | ncase (A B n : NL)

namespace NL

def idx : List Nat → Nat → Nat
  | [], _ => 1000000
  | y :: ys, x => if x = y then 0 else idx ys x + 1

def db (ctx : List Nat) : NL → Tm
  | srt s => .srt s
  | v x => .var (idx ctx x)
  | pi x A B => .pi (db ctx A) (db (x :: ctx) B)
  | lam x A b => .lam (db ctx A) (db (x :: ctx) b)
  | app f a => .app (db ctx f) (db ctx a)
  | nat => .nat
  | zero => .zero
  | succ n => .succ (db ctx n)
  | nrec P a f n => .nrec (db ctx P) (db ctx a) (db ctx f) (db ctx n)
  | ncase A B n => .ncase (db ctx A) (db ctx B) (db ctx n)

end NL

namespace Lg
open NL

abbrev n := 1
abbrev m := 2
abbrev X := 3
abbrev x := 4
abbrev Q := 5
abbrev e := 6
abbrev k := 7
abbrev r := 8
abbrev d := 9

def star : NL := .srt 0
def arr (A B : NL) : NL := .pi d A B
def N : NL := .nat
def Pty : NL := arr N star
/-- `⊤ = Π X : *. X → X`. -/
def Top : NL := .pi X star (arr (.v X) (.v X))
def idT : NL := .lam X star (.lam x (.v X) (.v x))
/-- `⊥ = Π X : *. X`. -/
def Bot : NL := .pi X star (.v X)
/-- Leibniz equality on `nat`. -/
def Eq (a b : NL) : NL := .pi Q Pty (arr (.app (.v Q) a) (.app (.v Q) b))
/-- `IsZ t`: `⊤` at `zero`, `⊥` at a successor. -/
def IsZ (t : NL) : NL := .ncase Top (.lam k N Bot) t
def znsT : NL := .pi n N (arr (Eq .zero (.succ (.v n))) Bot)
def zns : NL := .lam n N (.lam e (Eq .zero (.succ (.v n))) (.app (.app (.v e) (.lam k N (IsZ (.v k)))) idT))
/-- The predecessor, by the small recursor. -/
def pred : NL := .lam k N (.nrec (.lam k N N) .zero (.lam m N (.lam r N (.v m))) (.v k))
def succInjT : NL := .pi m N (.pi n N (arr (Eq (.succ (.v m)) (.succ (.v n))) (Eq (.v m) (.v n))))
def succInj : NL := .lam m N (.lam n N (.lam e (Eq (.succ (.v m)) (.succ (.v n))) (.lam Q Pty
  (.app (.v e) (.lam k N (.app (.v Q) (.app pred (.v k))))))))

end Lg

open Lg

/-- **`zero ≠ succ n`**, inside the system, by large elimination. -/
theorem zns_check : checks lamPL 100 60 (zns.db []) (znsT.db []) = true := by decide +kernel

/-- **`succ` is injective**, inside the system. -/
theorem succInj_check : checks lamPL 100 60 (succInj.db []) (succInjT.db []) = true := by decide +kernel

theorem zns_der : Der lamPL [] (zns.db []) (znsT.db []) := checks_sound zns_check
theorem succInj_der : Der lamPL [] (succInj.db []) (succInjT.db []) := checks_sound succInj_check

/-- **`λP2` with large elimination does not prove `0 = 1`.** -/
theorem zero_ne_one (p : Tm) : ¬ Der lamPL [] p ((Eq .zero (.succ .zero)).db []) := by
  intro d
  have h1 := Der.app zns_der Der.zero
  have e1 : inst 0 Tm.zero ((arr (Eq .zero (.succ (.v n))) Bot).db [n]) =
      pi ((Eq .zero (.succ .zero)).db []) (Bot.db []) := rfl
  rw [e1] at h1
  have h2 := Der.app h1 d
  rw [show inst 0 p (Bot.db []) = botT from rfl] at h2
  exact lamPL_consistent _ h2

end TDLean.TypeSys.PL
