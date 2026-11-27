/-
  TDLean.TypeSys.Hurkens -- **`Type : Type` is inconsistent**: Hurkens' paradox, checked by the kernel.

  * `NT`: terms with named binders and their de Bruijn form `NT.db`, so the paradox can be written readably;
  * `Hk.paradox`: Hurkens' term (A. J. C. Hurkens, "A simplification of Girard's paradox", TLCA 1995), with the
    universe `U = Π X : *. (℘℘X → X) → ℘℘X`, `τ`, `σ`, `Δ`, `Ω` inlined as closed combinators;
  * **`lamStar_bot`**: `⊢ paradox : ⊥` in `lamStar` (the checker `checks`, run by `decide +kernel`, and
    `checks_sound`); **`lamStar_all`**: every closed type of `lamStar` is inhabited;
  * **`one_axiom`**: `lamStar` and `lam2` have the same rules and differ only in the axiom of `*`
    (`* : *` against `* : □`); in `lamStar` there is a closed term of `⊥`, in `lam2` there is none
    (`lam2_consistent`).
-/
import TDLean.TypeSys.SystemF

namespace TDLean.TypeSys
open Tm

/-- Terms with named binders (names are numbers), compiled to de Bruijn form by `NT.db`. -/
inductive NT where
  | srt (s : Nat)
  | v (x : Nat)
  | pi (x : Nat) (A B : NT)
  | lam (x : Nat) (A b : NT)
  | app (f a : NT)

namespace NT

def idx : List Nat → Nat → Nat
  | [], _ => 1000000
  | y :: ys, x => if x = y then 0 else idx ys x + 1

def db (ctx : List Nat) : NT → Tm
  | srt s => .srt s
  | v x => .var (idx ctx x)
  | pi x A B => .pi (db ctx A) (db (x :: ctx) B)
  | lam x A b => .lam (db ctx A) (db (x :: ctx) b)
  | app f a => .app (db ctx f) (db ctx a)

end NT

open NT

namespace Hk
-- names
abbrev X := 1
abbrev f := 2
abbrev p := 3
abbrev t := 4
abbrev s := 5
abbrev x := 6
abbrev y := 7
abbrev P := 8
abbrev h0 := 9
abbrev h1 := 10
abbrev h2 := 11
abbrev h3 := 12
abbrev S := 13
abbrev d := 14

def star : NT := .srt 0
def arr (A B : NT) : NT := .pi d A B
def ap (a b : NT) : NT := .app a b
def ap2 (a b c : NT) : NT := .app (.app a b) c
/-- `⊥ = Π P : *. P`. -/
def bot : NT := .pi P star (.v P)
def neg (A : NT) : NT := arr A bot
/-- `℘ = λ S : *. S → *`. -/
def pw : NT := .lam S star (arr (.v S) star)
def pp (A : NT) : NT := ap pw (ap pw A)
/-- `U = Π X : *. (℘℘X → X) → ℘℘X`. -/
def U : NT := .pi X star (arr (arr (pp (.v X)) (.v X)) (pp (.v X)))
/-- `τ t = λ X f p. t (λ x. p (f (x X f)))`. -/
def tau : NT := .lam t (pp U) (.lam X star (.lam f (arr (pp (.v X)) (.v X)) (.lam p (ap pw (.v X))
  (ap (.v t) (.lam x U (ap (.v p) (ap (.v f) (ap2 (.v x) (.v X) (.v f)))))))))
/-- `σ s = s U (λ t. τ t)`. -/
def sigma : NT := .lam s U (ap2 (.v s) U (.lam t (pp U) (ap tau (.v t))))
def tsg (a : NT) : NT := ap tau (ap sigma a)
/-- `Δ = λ y. ¬ (Π p. σ y p → p (τ (σ y)))`. -/
def Delta : NT := .lam y U (neg (.pi p (ap pw U) (arr (ap2 sigma (.v y) (.v p)) (ap (.v p) (tsg (.v y))))))
/-- `Ω = τ (λ p. Π x. σ x p → p x)`. -/
def Omega : NT := ap tau (.lam p (ap pw U) (.pi x U (arr (ap2 sigma (.v x) (.v p)) (ap (.v p) (.v x)))))
def lemTy : NT := .pi p (ap pw U) (arr (.pi x U (arr (ap2 sigma (.v x) (.v p)) (ap (.v p) (.v x)))) (ap (.v p) Omega))
def lem : NT := .lam p (ap pw U) (.lam h1 (.pi x U (arr (ap2 sigma (.v x) (.v p)) (ap (.v p) (.v x))))
  (ap2 (.v h1) Omega (.lam x U (ap (.v h1) (tsg (.v x))))))
def body : NT := ap (ap2 (.v h0) Delta
    (.lam x U (.lam h2 (ap2 sigma (.v x) Delta)
      (.lam h3 (.pi p (ap pw U) (arr (ap2 sigma (.v x) (.v p)) (ap (.v p) (tsg (.v x)))))
        (ap (ap2 (.v h3) Delta (.v h2)) (.lam p (ap pw U) (ap (.v h3) (.lam y U (ap (.v p) (tsg (.v y)))))))))))
  (.lam p (ap pw U) (ap (.v h0) (.lam y U (ap (.v p) (tsg (.v y))))))
def paradox : NT := ap (.lam h0 lemTy body) lem
end Hk

def hkT : Tm := NT.db [] Hk.paradox

theorem botT_db : NT.db [] Hk.bot = botT := rfl

/-- The checker accepts `⊢ paradox : ⊥` in `λ*` (kernel evaluation, about 20 s). -/
theorem hk_check : checks lamStar 200 40 hkT botT = true := by decide +kernel

/-- **Hurkens' paradox**: a closed term of `⊥ = Π P : *. P` in `λ*`. -/
theorem lamStar_bot : Der lamStar [] hkT botT := checks_sound hk_check

/-- **Every closed type of `λ*` is inhabited.** -/
theorem lamStar_all {T : Tm} (h : Der lamStar [] T (srt 0)) : Der lamStar [] (app hkT T) T := by
  have d := Der.app lamStar_bot h
  have e : inst 0 T (var 0) = T := by simp only [inst, Nat.lt_irrefl, ↓reduceIte, lift_zero]
  rw [e] at d
  exact d

/-- **One axiom apart**: `λ*` and `λ2` share their rules and every axiom but that of `*`; `λ*` proves `⊥`,
`λ2` does not. -/
theorem one_axiom : lamStar.rl = lam2.rl ∧ (∀ s, s ≠ 0 → lamStar.ax s = lam2.ax s) ∧
    lamStar.ax 0 = some 0 ∧ lam2.ax 0 = some 1 ∧
    (∃ t, Der lamStar [] t botT) ∧ (∀ t, ¬ Der lam2 [] t botT) := by
  refine ⟨rfl, fun s hs => ?_, rfl, rfl, ⟨hkT, lamStar_bot⟩, lam2_consistent⟩
  simp only [lamStar, lam2, hs, if_false]

end TDLean.TypeSys
