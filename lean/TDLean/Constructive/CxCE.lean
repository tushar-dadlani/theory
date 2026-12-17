/-
  TDLean.Constructive.CxCE -- **ring identities of complex numbers by rational evaluation** (W587).

  `RE.eqv` decides a ring identity of the reals by evaluating both sides on rational readings of the
  variables. Complex identities have so far been proved one component at a time, by hand-expanding
  `(a·b).re = a.re b.re − a.im b.im` and `(a·b).im = a.re b.im + a.im b.re`: feasible for a product of
  two, unreadable for a product of three. `CE` is the syntax of complex ring expressions -- variables,
  rational constants, `i`, `+`, `−`, `·`, `conj` -- with a denotation `toCx` in `Cx` and a translation
  `ri` into a pair of `RE` expressions over the interleaved real variables `x₀.re, x₀.im, x₁.re, …`
  (`var i ↦ (RE.var (2i), RE.var (2i+1))`). `toCx_re`/`toCx_im`: the components of the denotation are
  the denotations of the components (an `Eq`, by induction on the expression). **`CE.eqv`**: two
  complex expressions agree on every list of complex numbers once their real and imaginary translations
  agree on every rational reading -- in use, `CE.eqv [a, b, c] (e1 := …) (e2 := …) (fun v => by cering)
  (fun v => by cering)`, where `cering` unfolds `CE.ri`, the evaluation and the rational constants, and runs `ring`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRectInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- Complex ring expressions. -/
inductive CE : Type
  | var : Nat → CE
  | const : Q → CE
  | ci : CE
  | add : CE → CE → CE
  | neg : CE → CE
  | mul : CE → CE → CE
  | conj : CE → CE

namespace CE

/-- The complex denotation. -/
def toCx (xs : Nat → Cx) : CE → Cx
  | var i => xs i
  | const q => Cx.ofR (R.ofQ q)
  | ci => Cx.cI
  | add a b => a.toCx xs + b.toCx xs
  | neg a => -(a.toCx xs)
  | mul a b => a.toCx xs * b.toCx xs
  | conj a => Cx.conj (a.toCx xs)

/-- The real and imaginary parts, as real expressions over the interleaved variables. -/
def ri : CE → RE × RE
  | var i => (.var (2 * i), .var (2 * i + 1))
  | const q => (.const q, .const 0)
  | ci => (.const 0, .const 1)
  | add a b => (.add a.ri.1 b.ri.1, .add a.ri.2 b.ri.2)
  | neg a => (.neg a.ri.1, .neg a.ri.2)
  | mul a b => (.add (.mul a.ri.1 b.ri.1) (.neg (.mul a.ri.2 b.ri.2)), .add (.mul a.ri.1 b.ri.2) (.mul a.ri.2 b.ri.1))
  | conj a => (a.ri.1, .neg a.ri.2)

/-- The interleaved real list `x₀.re, x₀.im, x₁.re, …`. -/
def il : List Cx → List R
  | [] => []
  | z :: zs => z.re :: z.im :: il zs

/-- The complex environment of a list. -/
def cenv (l : List Cx) : Nat → Cx := fun i => l.getD i ⟨R.ofQ 0, R.ofQ 0⟩

theorem il_re (l : List Cx) : ∀ i : Nat, RE.env (il l) (2 * i) = (cenv l i).re := by
  induction l with
  | nil => intro i; cases i <;> rfl
  | cons z zs ih => intro i; cases i with
    | zero => rfl
    | succ i => exact ih i

theorem il_im (l : List Cx) : ∀ i : Nat, RE.env (il l) (2 * i + 1) = (cenv l i).im := by
  induction l with
  | nil => intro i; cases i <;> rfl
  | cons z zs ih => intro i; cases i with
    | zero => rfl
    | succ i => exact ih i

/-- The components of the denotation are the denotations of the components. -/
theorem toCx_ri (l : List Cx) : ∀ e : CE,
    (e.toCx (cenv l)).re = e.ri.1.toR (RE.env (il l)) ∧ (e.toCx (cenv l)).im = e.ri.2.toR (RE.env (il l)) := by
  intro e
  induction e with
  | var i => exact ⟨(il_re l i).symm, (il_im l i).symm⟩
  | const q => exact ⟨rfl, rfl⟩
  | ci => exact ⟨rfl, rfl⟩
  | add a b iha ihb =>
    refine ⟨?_, ?_⟩
    · show (a.toCx (cenv l)).re + (b.toCx (cenv l)).re = _
      rw [iha.1, ihb.1]; rfl
    · show (a.toCx (cenv l)).im + (b.toCx (cenv l)).im = _
      rw [iha.2, ihb.2]; rfl
  | neg a iha =>
    refine ⟨?_, ?_⟩
    · show -(a.toCx (cenv l)).re = _
      rw [iha.1]; rfl
    · show -(a.toCx (cenv l)).im = _
      rw [iha.2]; rfl
  | mul a b iha ihb =>
    refine ⟨?_, ?_⟩
    · show (a.toCx (cenv l)).re * (b.toCx (cenv l)).re + -((a.toCx (cenv l)).im * (b.toCx (cenv l)).im) = _
      rw [iha.1, ihb.1, iha.2, ihb.2]; rfl
    · show (a.toCx (cenv l)).re * (b.toCx (cenv l)).im + (a.toCx (cenv l)).im * (b.toCx (cenv l)).re = _
      rw [iha.1, ihb.1, iha.2, ihb.2]; rfl
  | conj a iha =>
    refine ⟨?_, ?_⟩
    · show (a.toCx (cenv l)).re = _
      rw [iha.1]; rfl
    · show -(a.toCx (cenv l)).im = _
      rw [iha.2]; rfl

/-- **A complex ring identity holds once its two real translations hold on every rational reading.** -/
theorem eqv (l : List Cx) {e1 e2 : CE} (h1 : ∀ v : Nat → Q, Q.Eqv (e1.ri.1.ev v) (e2.ri.1.ev v))
    (h2 : ∀ v : Nat → Q, Q.Eqv (e1.ri.2.ev v) (e2.ri.2.ev v)) :
    Cx.Eqv (e1.toCx (cenv l)) (e2.toCx (cenv l)) := by
  have a := toCx_ri l e1
  have b := toCx_ri l e2
  exact ⟨by rw [a.1, b.1]; exact RE.eqv (il l) h1, by rw [a.2, b.2]; exact RE.eqv (il l) h2⟩

end CE

/-- A complex ring identity, component by component: unfold the translation and the rational
constants (`mq`, `invSucc`, the numerals `0`, `1`, `2`), then `ring`. -/
macro "cering" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

end TDLean.Constructive
