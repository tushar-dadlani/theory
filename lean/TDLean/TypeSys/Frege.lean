/-
  TDLean.TypeSys.Frege -- **induction made internal**: Frege–Dedekind numbers in `λP2`.

  * `lamP2`: System F with dependent types of kind `Nat → *` (rules `(*, *)`, `(□, *)`, `(*, □)`; axiom `* : □`);
    it contains `lam2` (`lam2_le`, `der_mono`), so every numeral and the arithmetic of `Numerals.lean` carry over;
  * `IndF n = Π P : Nat → *. P 0 → (Π m : Nat. P m → P (S m)) → P n`: `n` is inductive when every property
    closed under `0` and `S` holds of it (Frege's definition of the natural numbers);
  * **`indPrin_check`**: the induction principle
    `Π P : Nat → *. P 0 → (Π m. P m → P (S m)) → Π n : Nat. Ind n → P n` is a closed term of `λP2`, checked by the
    kernel-run checker; **`ind0_check`**, **`indS_check`**: `0` is inductive and `S` preserves it;
    **`num_ind`**: every numeral is inductive, a derivation for each `n`;
  * **`addZero_check`**: `Π n : Nat. Ind n → add n 0 = n` (Leibniz equality), proved inside `λP2` by internal
    induction; **`addZero_not_conv`**: `add x 0` and `x` are not β-convertible for a variable `x`, so the theorem
    is not a computation.
  What it does not give: `Π n : Nat. Ind n` is not provable (Church numerals in CoC, Geuvers 2001, cited from
  memory), so the proof of `Ind n` travels with `n`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Sn

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## λP2 -/

/-- `λP2`: axiom `* : □`; rules `(*, *)`, `(□, *)`, `(*, □)`. -/
def lamP2 : Spec :=
  ⟨fun s => if s = 0 then some 1 else none,
   fun a b => if b = 0 ∧ a ≤ 1 then some 0 else if a = 0 ∧ b = 1 then some 1 else none⟩

/-- A derivation survives the addition of axioms and rules. -/
theorem der_mono {sp sp' : Spec} (hax : ∀ s s', sp.ax s = some s' → sp'.ax s = some s')
    (hrl : ∀ a b c, sp.rl a b = some c → sp'.rl a b = some c) {Γ : List Tm} {t T : Tm} (d : Der sp Γ t T) :
    Der sp' Γ t T := by
  induction d with
  | ax h => exact .ax (hax _ _ h)
  | start _ ih => exact .start ih
  | weak _ _ ih1 ih2 => exact .weak ih1 ih2
  | prod _ _ hr ih1 ih2 => exact .prod ih1 ih2 (hrl _ _ _ hr)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | abs _ _ ih1 ih2 => exact .abs ih1 ih2
  | conv _ hc _ ih1 ih2 => exact .conv ih1 hc ih2

theorem lam2_le {Γ : List Tm} {t T : Tm} (d : Der lam2 Γ t T) : Der lamP2 Γ t T :=
  der_mono (sp := lam2) (sp' := lamP2) (fun _ _ h => h) (fun a b c h => by
    have h' : (if b = 0 ∧ a ≤ 1 then some 0 else none) = some c := h
    show (if b = 0 ∧ a ≤ 1 then some 0 else if a = 0 ∧ b = 1 then some 1 else none) = some c
    by_cases hc : b = 0 ∧ a ≤ 1
    · rw [if_pos hc] at h' ⊢; exact h'
    · rw [if_neg hc] at h'; exact nomatch h') d

/-! ## Named terms -/

/-- Terms with named binders and closed de Bruijn terms inside. -/
inductive NF where
  | srt (s : Nat)
  | v (x : Nat)
  | pi (x : Nat) (A B : NF)
  | lam (x : Nat) (A b : NF)
  | app (f a : NF)
  | cl (t : Tm)

namespace NF

def idx : List Nat → Nat → Nat
  | [], _ => 1000000
  | y :: ys, x => if x = y then 0 else idx ys x + 1

def db (ctx : List Nat) : NF → Tm
  | srt s => .srt s
  | v x => .var (idx ctx x)
  | pi x A B => .pi (db ctx A) (db (x :: ctx) B)
  | lam x A b => .lam (db ctx A) (db (x :: ctx) b)
  | app f a => .app (db ctx f) (db ctx a)
  | cl t => t

end NF

namespace Fr
open NF

abbrev n := 1
abbrev P := 2
abbrev z := 3
abbrev s := 4
abbrev m := 5
abbrev h := 6
abbrev Q := 7
abbrev q := 8
abbrev k := 9
abbrev e := 10
abbrev d := 11

def star : NF := .srt 0
def arr (A B : NF) : NF := .pi d A B
def ap2 (a b c : NF) : NF := .app (.app a b) c
def ap3 (a b c x : NF) : NF := .app (.app (.app a b) c) x
def N : NF := .cl NatT
def S : NF := .cl succT
def Z : NF := .cl (num 0)
def Ad : NF := .cl addT
/-- `Nat → *`. -/
def Pty : NF := arr N star
/-- `Π m : Nat. P m → P (S m)`. -/
def stepTy : NF := .pi m N (arr (.app (.v P) (.v m)) (.app (.v P) (.app S (.v m))))
/-- `λ n : Nat. Π P : Nat → *. P 0 → (Π m. P m → P (S m)) → P n`. -/
def IndF : NF := .lam n N (.pi P Pty (arr (.app (.v P) Z) (arr stepTy (.app (.v P) (.v n)))))
def Ind (x : NF) : NF := .app IndF x
/-- `Π P. P 0 → (Π m. P m → P (S m)) → Π n : Nat. Ind n → P n`. -/
def indPrinT : NF := .pi P Pty (arr (.app (.v P) Z) (arr stepTy (.pi n N (arr (Ind (.v n)) (.app (.v P) (.v n))))))
def indPrin : NF := .lam P Pty (.lam z (.app (.v P) Z) (.lam s stepTy (.lam n N (.lam h (Ind (.v n))
  (ap3 (.v h) (.v P) (.v z) (.v s))))))
def ind0 : NF := .lam P Pty (.lam z (.app (.v P) Z) (.lam s stepTy (.v z)))
def indST : NF := .pi n N (arr (Ind (.v n)) (Ind (.app S (.v n))))
def indS : NF := .lam n N (.lam h (Ind (.v n)) (.lam P Pty (.lam z (.app (.v P) Z) (.lam s stepTy
  (ap2 (.v s) (.v n) (ap3 (.v h) (.v P) (.v z) (.v s)))))))
/-- Leibniz equality on `Nat`. -/
def Eq (a b : NF) : NF := .pi Q Pty (arr (.app (.v Q) a) (.app (.v Q) b))
def addZeroT : NF := .pi n N (arr (Ind (.v n)) (Eq (ap2 Ad (.v n) Z) (.v n)))
def P' : NF := .lam k N (Eq (ap2 Ad (.v k) Z) (.v k))
def base : NF := .lam Q Pty (.lam q (.app (.v Q) (ap2 Ad Z Z)) (.v q))
def stepP : NF := .lam m N (.lam e (Eq (ap2 Ad (.v m) Z) (.v m)) (.lam Q Pty (.lam q
  (.app (.v Q) (ap2 Ad (.app S (.v m)) Z)) (ap2 (.v e) (.lam k N (.app (.v Q) (.app S (.v k)))) (.v q)))))
def addZero : NF := .lam n N (.lam h (Ind (.v n)) (ap3 (.v h) P' base stepP))

end Fr

open Fr

theorem indPrin_check : checks lamP2 100 60 (indPrin.db []) (indPrinT.db []) = true := by decide +kernel
theorem ind0_check : checks lamP2 100 60 (ind0.db []) ((Ind Z).db []) = true := by decide +kernel
theorem indS_check : checks lamP2 100 60 (indS.db []) (indST.db []) = true := by decide +kernel
theorem addZero_check : checks lamP2 200 60 (addZero.db []) (addZeroT.db []) = true := by decide +kernel

/-! ## Every numeral is inductive -/

def IndT : Tm := IndF.db []
def indSTm : Tm := indS.db []

theorem cl_IndT : scp 0 IndT := by simp [scp, IndT, IndF, NF.db, NF.idx, Pty, stepTy, Fr.arr, Fr.star, N, Z, S,
  NatT, num, iter, succT] <;> decide

theorem indS_der : Der lamP2 [] indSTm (pi NatT (pi (app IndT (var 0)) (app IndT (app succT (var 1))))) :=
  checks_sound indS_check

theorem IndT_der : Der lamP2 [] IndT (pi NatT (srt 0)) :=
  checks_sound (by decide +kernel : checks lamP2 100 60 IndT (pi NatT (srt 0)) = true)

/-- The inductiveness proof of `n̄`: `indS` applied `n` times to `ind0`. -/
def indNum : Nat → Tm
  | 0 => ind0.db []
  | k + 1 => app (app indSTm (num k)) (indNum k)

theorem IndT_num_der (k : Nat) : Der lamP2 [] (app IndT (num k)) (srt 0) :=
  Der.app IndT_der (lam2_le (num_typed k))

/-- **Every numeral is inductive.** -/
theorem num_ind : ∀ k, Der lamP2 [] (indNum k) (app IndT (num k))
  | 0 => checks_sound ind0_check
  | k + 1 => by
    have hc := num_closed k
    have d1 := Der.app indS_der (lam2_le (num_typed k))
    have e1 : inst 0 (num k) (pi (app IndT (var 0)) (app IndT (app succT (var 1)))) =
        pi (app IndT (num k)) (app IndT (app succT (num k))) := by
      simp [inst, closed_inst cl_IndT, closed_inst cl_succ, lift_zero, closed_lift hc]
    rw [e1] at d1
    have d2 := Der.app d1 (num_ind k)
    have e2 : inst 0 (indNum k) (app IndT (app succT (num k))) = app IndT (app succT (num k)) :=
      closed_inst (by simp [scp, cl_mono cl_IndT, cl_mono cl_succ, cl_mono hc]) 0 _
    rw [e2] at d2
    exact Der.conv d2 (conv_appR IndT (succ_conv k)) (IndT_num_der (k + 1))

/-! ## The theorem is not a computation -/

def isLamB : Tm → Bool
  | lam _ _ => true
  | _ => false

/-- `add x 0` and `x` are different normal forms for a variable `x`: `add n 0 = n` needs induction. -/
theorem addZero_not_conv : ¬ Conv (app (app addT (var 0)) (num 0)) (var 0) := by
  intro h
  have c := nf_conv 60 (app (app addT (var 0)) (num 0))
  have e := conv_nf (c.symm.trans h) (by decide +kernel) rfl
  exact absurd (congrArg isLamB e) (by decide +kernel)

end TDLean.TypeSys
