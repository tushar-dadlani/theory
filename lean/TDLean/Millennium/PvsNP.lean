import Mathlib.Computability.TuringMachine.Computable

/-!
# P versus NP

The Clay statement (S. Cook, *The P versus NP problem*): is every language whose membership can be
*verified* in polynomial time also *decidable* in polynomial time?

The machine model is mathlib's: `Turing.TM2ComputableInPolyTime`, a finite multi-stack Turing
machine (finite alphabets, finitely many states and stacks) together with a polynomial `time`
such that on every input `a` the machine halts within `time.eval |ea a|` steps with the encoded
output. Multi-stack machines simulate multi-tape machines and conversely with polynomial
overhead, so the classes below are the standard P and NP.

* A language is a predicate on binary strings, `List Bool → Prop`.
* `InP L`: some polynomial-time machine outputs `true` exactly on `L`.
* `InNP L`: there are a polynomial `p` and a polynomial-time verifier `V` on the pair `(x, w)`,
  encoded as `x ++ [separator] ++ w` over the 3-letter alphabet `Option Bool`, such that
  `x ∈ L ↔ ∃ w, |w| ≤ p(|x|) ∧ V (x, w) = true`.
* `PvsNP.P_ne_NP`: some language is in NP and not in P. This is the expected answer; the problem
  asks to prove it or its negation `P_eq_NP`.

Sanity checks (`const_polyTime`, `empty_inP`, `univ_inP`, `empty_inNP`, `univ_inNP`): constant
functions are polynomial-time computable, so the classes are not empty. They say nothing about
the problem.
-/

namespace TDLean.Millennium.PvsNP

open Turing

/-- A language over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- Inputs are binary strings, written on the tape as themselves. -/
def encStr : List Bool → List Bool := id

/-- A pair `(x, w)` on the tape: `x`, a separator, then `w`, over the alphabet `Option Bool`. -/
def encPair (xw : List Bool × List Bool) : List (Option Bool) :=
  xw.1.map some ++ [none] ++ xw.2.map some

/-- **P**: decidable by a polynomial-time Turing machine. -/
def InP (L : Language) : Prop :=
  ∃ f : List Bool → Bool, (∀ x, L x ↔ f x = true) ∧
    Nonempty (TM2ComputableInPolyTime encStr Computability.encodeBool f)

/-- **NP**: verifiable in polynomial time with a certificate of polynomial length. -/
def InNP (L : Language) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime encPair Computability.encodeBool V) ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true

/-- **P = NP**: every NP language is in P. -/
def P_eq_NP : Prop := ∀ L : Language, InNP L → InP L

/-- **P ≠ NP** (the Millennium problem asks to prove this or `P_eq_NP`). -/
def P_ne_NP : Prop := ∃ L : Language, InNP L ∧ ¬ InP L

theorem P_ne_NP_iff : P_ne_NP ↔ ¬ P_eq_NP := by
  constructor
  · rintro ⟨L, hN, hP⟩ h; exact hP (h L hN)
  · intro h
    by_contra h'
    exact h fun L hN => by
      by_contra hP
      exact h' ⟨L, hN, hP⟩

/-! ## Sanity: constant functions are polynomial-time

mathlib's halting configuration `haltList` has every stack other than the output stack empty and
the internal state back at its initial value. So even a constant function must first pop its
whole input: the machine below runs in `|x| + 1` steps. -/

/-- Stack alphabets: the input stack (`false`) holds `αΓ`, the output stack (`true`) holds `Bool`. -/
abbrev constΓ (αΓ : Type) (k : Bool) : Type := cond k Bool αΓ

/-- Pop the input until it is empty (the state records whether a symbol was popped), then push
`b` on the output stack and halt with the state reset. -/
def constTM (αΓ : Type) [Fintype αΓ] (b : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := constΓ αΓ
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype αΓ)
  m _ := TM2.Stmt.pop false (fun _ o => o.isSome)
    (TM2.Stmt.branch id (TM2.Stmt.load (fun _ => false) (TM2.Stmt.goto fun _ => ()))
      (TM2.Stmt.push true (fun _ => b) TM2.Stmt.halt))

/-- The running configuration with `l` left on the input stack. -/
def constCfg (αΓ : Type) [Fintype αΓ] (b : Bool) (l : List αΓ) : (constTM αΓ b).Cfg where
  l := some ()
  var := false
  stk k := match k with
    | false => l
    | true => []

theorem constTM_init (αΓ : Type) [Fintype αΓ] (b : Bool) (l : List αΓ) :
    initList (constTM αΓ b) l = constCfg αΓ b l := by
  unfold initList constCfg
  congr 1
  funext k
  cases k <;> rfl

theorem constTM_halt (αΓ : Type) [Fintype αΓ] (b : Bool) :
    haltList (constTM αΓ b) [b] =
      { l := none, var := false, stk := fun k => match k with
          | false => ([] : List αΓ)
          | true => [b] } := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem constTM_step_nil (αΓ : Type) [Fintype αΓ] (b : Bool) :
    (constTM αΓ b).step (constCfg αΓ b []) =
      some { l := none, var := false, stk := fun k => match k with
          | false => ([] : List αΓ)
          | true => [b] } := by
  simp only [FinTM2.step, constCfg, TM2.step, Option.map_some, Option.bind_some]
  show some (TM2.stepAux _ _ _) = _
  simp only [constTM, TM2.stepAux, id, List.head?_nil, List.head?_cons, Option.isSome_none,
    Option.isSome_some, cond_false, cond_true, List.tail_nil, List.tail_cons]
  congr 1
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem constTM_step_cons (αΓ : Type) [Fintype αΓ] (b : Bool) (a : αΓ) (l : List αΓ) :
    (constTM αΓ b).step (constCfg αΓ b (a :: l)) = some (constCfg αΓ b l) := by
  simp only [FinTM2.step, constCfg, TM2.step, Option.map_some, Option.bind_some]
  show some (TM2.stepAux _ _ _) = _
  simp only [constTM, TM2.stepAux, id, List.head?_nil, List.head?_cons, Option.isSome_none,
    Option.isSome_some, cond_false, cond_true, List.tail_nil, List.tail_cons]
  congr 1
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k
  cases k <;> rfl

theorem constTM_run (αΓ : Type) [Fintype αΓ] (b : Bool) (l : List αΓ) :
    (flip bind (constTM αΓ b).step)^[l.length + 1] (some (constCfg αΓ b l)) =
      some (haltList (constTM αΓ b) [b]) := by
  rw [constTM_halt]
  induction l with
  | nil => exact constTM_step_nil αΓ b
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (constTM αΓ b).step (some (constCfg αΓ b (a :: l))) =
        some (constCfg αΓ b l) := constTM_step_cons αΓ b a l
    rw [this, ih]

/-- **Constant functions are polynomial-time computable**, for any input encoding. -/
noncomputable def const_polyTime {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (b : Bool) :
    TM2ComputableInPolyTime ea Computability.encodeBool (fun _ => b) where
  tm := constTM αΓ b
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := (ea a).length + 1
      evals_in_steps := by
        have h := constTM_run αΓ b (ea a)
        rw [← constTM_init] at h
        change (flip bind (constTM αΓ b).step)^[(ea a).length + 1]
          (some (initList (constTM αΓ b) (List.map id (ea a)))) = some (haltList (constTM αΓ b) [b])
        rw [List.map_id]
        exact h
      steps_le_m := by simp }

theorem empty_inP : InP (fun _ => False) :=
  ⟨fun _ => false, fun _ => by simp, ⟨const_polyTime encStr false⟩⟩

theorem univ_inP : InP (fun _ => True) :=
  ⟨fun _ => true, fun _ => by simp, ⟨const_polyTime encStr true⟩⟩

theorem empty_inNP : InNP (fun _ => False) :=
  ⟨0, fun _ => false, ⟨const_polyTime encPair false⟩, fun _ => by simp⟩

theorem univ_inNP : InNP (fun _ => True) :=
  ⟨0, fun _ => true, ⟨const_polyTime encPair true⟩, fun _ => by simp⟩

end TDLean.Millennium.PvsNP
