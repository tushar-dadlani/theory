/-
  TDLean.PureReal.SignVar -- **SV1: the number of sign changes of a finite list, with no axioms at all.**

  The sign of a real number is not decidable, so "the number of sign changes of a function" is not a function
  in this tower. The sign of a rational is decidable, and a finite list of rationals has a number of sign
  changes that is computed, not estimated. This module makes that number the primitive object and proves its
  first laws. Nothing here uses a limit, a modulus or a derivative.

  * `Sg` (negative, zero, positive); `SV.V l`: the number of sign changes of a list of signs, zeros skipped;
    `SV.cnt b l`: the same count started after a sign `b`.
  * Bounds and symmetries: `V (s :: l) ≤ length l` (`V_cons_le_length`); flipping every sign does not change
    `V` (`V_opp`); a list has at least as many changes as any sublist, so **refining a sample never loses a
    sign change** (`V_sublist`); cutting a list in two loses at most one change and gains none
    (`V_append_ge`, `V_append_le`).
  * **One relation carries the calculus**: `Btw s t u`, "a number `p·a + q·b` with `p, q ≥ 0` can have sign
    `u` when `a`, `b` have signs `s`, `t`" (stated on signs alone).
  * **Variation diminishing** (`avg_V`): if each `yᵢ` lies between `xᵢ` and `xᵢ₊₁` in this sense, then
    `V y ≤ V x`. Moving averages with nonnegative weights never create a sign change.
  * **Discrete Rolle** (`run_V`, `run_V0`): if each value `yᵢ₊₁` lies between `yᵢ` and an increment `dᵢ`,
    then `V (y₀ :: y) ≤ V d + 1`, and `V y ≤ V d` when the start `y₀` is zero. A sequence changes sign at
    most once more than its increments do.
  * This module imports nothing: its statements are about lists of three-valued signs. The rationals enter
    in `SignVarQ` through one fact (`Q.sgn_btw`).

  Scope: these are statements about finite lists. Nothing here concerns `ζ`, and nothing here says where a
  function changes sign between two sample points.
-/
namespace TDLean.PureReal

/-- **A sign.** -/
inductive Sg where
  | neg : Sg
  | zero : Sg
  | pos : Sg

namespace Sg

/-- Not negative. -/
def NN : Sg → Prop
  | neg => False
  | zero => True
  | pos => True

/-- Not positive. -/
def NP : Sg → Prop
  | neg => True
  | zero => True
  | pos => False

/-- The opposite sign. -/
def opp : Sg → Sg
  | neg => pos
  | zero => zero
  | pos => neg

end Sg

namespace SV

/-! ### Counting sign changes -/

/-- The cost of meeting sign `s` when the last nonzero sign was `b` (`true` = positive). -/
def cost : Bool → Sg → Nat
  | true, .neg => 1
  | true, .zero => 0
  | true, .pos => 0
  | false, .neg => 0
  | false, .zero => 0
  | false, .pos => 1

/-- The last nonzero sign after meeting `s`. -/
def next : Bool → Sg → Bool
  | true, .neg => false
  | true, .zero => true
  | true, .pos => true
  | false, .neg => false
  | false, .zero => false
  | false, .pos => true

/-- The number of sign changes of `l`, counted after a nonzero sign `b`. -/
def cnt : Bool → List Sg → Nat
  | _, [] => 0
  | b, s :: l => cnt (next b s) l + cost b s

/-- The last nonzero sign after reading `l`. -/
def st : Bool → List Sg → Bool
  | b, [] => b
  | b, s :: l => st (next b s) l

/-- **The number of sign changes** of a list of signs; zeros are skipped. -/
def V : List Sg → Nat
  | [] => 0
  | .neg :: l => cnt false l
  | .zero :: l => V l
  | .pos :: l => cnt true l

theorem cost_le_one (b : Bool) (s : Sg) : cost b s ≤ 1 := by
  cases b <;> cases s <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1

/-- Starting from the other sign costs at most one more change. -/
theorem flip (l : List Sg) : ∀ b, cnt b l ≤ cnt (!b) l + 1 := by
  induction l with
  | nil => intro b; exact Nat.zero_le _
  | cons s l ih =>
    intro b
    cases b <;> cases s <;> first
      | exact Nat.le_refl _
      | exact ih false
      | exact ih true
      | exact Nat.le_succ_of_le (Nat.le_succ _)

theorem V_le_cnt (l : List Sg) : ∀ b, V l ≤ cnt b l := by
  induction l with
  | nil => intro b; exact Nat.zero_le _
  | cons s l ih =>
    intro b
    cases b <;> cases s <;> first
      | exact Nat.le_refl _
      | exact ih false
      | exact ih true
      | exact Nat.le_succ _

theorem cnt_le_V (l : List Sg) : ∀ b, cnt b l ≤ V l + 1 := by
  induction l with
  | nil => intro b; exact Nat.zero_le _
  | cons s l ih =>
    intro b
    cases b <;> cases s <;> first
      | exact Nat.le_refl _
      | exact ih false
      | exact ih true
      | exact Nat.le_succ _

theorem cnt_le_length (l : List Sg) : ∀ b, cnt b l ≤ l.length := by
  induction l with
  | nil => intro b; exact Nat.zero_le _
  | cons s l ih => intro b; exact Nat.add_le_add (ih (next b s)) (cost_le_one b s)

/-- A list of `n + 1` signs has at most `n` sign changes. -/
theorem V_cons_le_length (s : Sg) (l : List Sg) : V (s :: l) ≤ l.length := by
  cases s with
  | neg => exact cnt_le_length l false
  | zero => exact Nat.le_trans (V_le_cnt l true) (cnt_le_length l true)
  | pos => exact cnt_le_length l true

/-! ### Symmetry -/

/-- All signs flipped. -/
def opps : List Sg → List Sg
  | [] => []
  | s :: l => s.opp :: opps l

theorem cnt_opp (l : List Sg) : ∀ b, cnt (!b) (opps l) = cnt b l := by
  induction l with
  | nil => intro b; rfl
  | cons s l ih =>
    intro b
    cases b <;> cases s <;> first
      | exact ih false
      | exact ih true
      | exact congrArg Nat.succ (ih false)
      | exact congrArg Nat.succ (ih true)

/-- **Flipping every sign does not change the number of sign changes.** -/
theorem V_opp (l : List Sg) : V (opps l) = V l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | neg => exact cnt_opp l false
    | zero => exact ih
    | pos => exact cnt_opp l true

/-! ### Sublists and concatenation -/

theorem cnt_cons_ge (s : Sg) (l : List Sg) (b : Bool) : cnt b l ≤ cnt b (s :: l) := by
  cases b <;> cases s <;> first
    | exact Nat.le_refl _
    | exact flip l false
    | exact flip l true

theorem V_cons_ge (s : Sg) (l : List Sg) : V l ≤ V (s :: l) := by
  cases s with
  | neg => exact V_le_cnt l false
  | zero => exact Nat.le_refl _
  | pos => exact V_le_cnt l true

theorem cnt_sublist {l₁ l₂ : List Sg} (h : l₁.Sublist l₂) : ∀ b, cnt b l₁ ≤ cnt b l₂ := by
  induction h with
  | slnil => intro b; exact Nat.le_refl _
  | cons a _ ih => intro b; exact Nat.le_trans (ih b) (cnt_cons_ge a _ b)
  | cons₂ a _ ih => intro b; exact Nat.add_le_add (ih (next b a)) (Nat.le_refl _)

/-- **A list has at least as many sign changes as any of its sublists**: refining a sample never loses a
sign change. -/
theorem V_sublist {l₁ l₂ : List Sg} (h : l₁.Sublist l₂) : V l₁ ≤ V l₂ := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (V_cons_ge a _)
  | cons₂ a h ih =>
    cases a with
    | neg => exact cnt_sublist h false
    | zero => exact ih
    | pos => exact cnt_sublist h true

theorem cnt_append (l₁ l₂ : List Sg) : ∀ b, cnt b (l₁ ++ l₂) = cnt b l₁ + cnt (st b l₁) l₂ := by
  induction l₁ with
  | nil => intro b; exact (Nat.zero_add _).symm
  | cons s l ih =>
    intro b
    show cnt (next b s) (l ++ l₂) + cost b s = cnt (next b s) l + cost b s + cnt (st (next b s) l) l₂
    rw [ih (next b s)]
    exact Nat.add_right_comm _ _ _

/-- The changes inside two pieces are changes of the whole. -/
theorem V_append_ge (l₁ l₂ : List Sg) : V l₁ + V l₂ ≤ V (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact Nat.le_of_eq (Nat.zero_add _)
  | cons s l ih =>
    cases s with
    | neg =>
      show cnt false l + V l₂ ≤ cnt false (l ++ l₂)
      rw [cnt_append]
      exact Nat.add_le_add_left (V_le_cnt l₂ _) _
    | zero => exact ih
    | pos =>
      show cnt true l + V l₂ ≤ cnt true (l ++ l₂)
      rw [cnt_append]
      exact Nat.add_le_add_left (V_le_cnt l₂ _) _

/-- Joining two pieces creates at most one change. -/
theorem V_append_le (l₁ l₂ : List Sg) : V (l₁ ++ l₂) ≤ V l₁ + V l₂ + 1 := by
  induction l₁ with
  | nil => exact Nat.le_succ_of_le (Nat.le_of_eq (Nat.zero_add _).symm)
  | cons s l ih =>
    cases s with
    | neg =>
      show cnt false (l ++ l₂) ≤ cnt false l + V l₂ + 1
      rw [cnt_append]
      exact Nat.add_le_add_left (cnt_le_V l₂ _) _
    | zero => exact ih
    | pos =>
      show cnt true (l ++ l₂) ≤ cnt true l + V l₂ + 1
      rw [cnt_append]
      exact Nat.add_le_add_left (cnt_le_V l₂ _) _

/-! ### Betweenness -/

/-- **`u` is a sign between `s` and `t`**: the sign of `p·a + q·b` with `p, q ≥ 0` satisfies this when `a`,
`b` have signs `s`, `t`. If neither is negative, `u` is not negative; if neither is positive, `u` is not
positive. -/
def Btw (s t u : Sg) : Prop := (s.NN → t.NN → u.NN) ∧ (s.NP → t.NP → u.NP)

/-- **Moving averages**: `Avg a x y` says `y` has one entry for each adjacent pair of `a :: x`, a sign
between the two. -/
inductive Avg : Sg → List Sg → List Sg → Prop
  | nil (a : Sg) : Avg a [] []
  | cons {a b u : Sg} {x y : List Sg} : Btw a b u → Avg b x y → Avg a (b :: x) (u :: y)

/-- **Running values**: `Run a d y` says the values `y` start after a value of sign `a`, and each value is
between the previous value and the next increment (an entry of `d`). -/
inductive Run : Sg → List Sg → List Sg → Prop
  | nil (a : Sg) : Run a [] []
  | cons {a e b : Sg} {d y : List Sg} : Btw a e b → Run b d y → Run a (e :: d) (b :: y)

theorem avg_cnt {a : Sg} {x y : List Sg} (h : Avg a x y) :
    (a.NN → cnt true y ≤ cnt true x) ∧ (a.NP → cnt false y ≤ cnt false x) := by
  induction h with
  | nil a => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | @cons a b u x y hb _ ih =>
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · cases b <;> cases u <;> first
        | exact (hb.1 ha True.intro).elim
        | exact ih.1 True.intro
        | exact Nat.succ_le_succ (ih.2 True.intro)
        | exact Nat.le_trans (flip y true) (Nat.succ_le_succ (ih.2 True.intro))
    · cases b <;> cases u <;> first
        | exact (hb.2 ha True.intro).elim
        | exact ih.2 True.intro
        | exact Nat.succ_le_succ (ih.1 True.intro)
        | exact Nat.le_trans (flip y false) (Nat.succ_le_succ (ih.1 True.intro))

theorem avg_V0 {a : Sg} {x y : List Sg} (h : Avg a x y) : a.NN → a.NP → V y ≤ V x := by
  induction h with
  | nil a => intro _ _; exact Nat.le_refl _
  | @cons a b u x y hb hxy ih =>
    intro hn hp
    cases b <;> cases u <;> first
      | exact (hb.1 hn True.intro).elim
      | exact (hb.2 hp True.intro).elim
      | exact ih True.intro True.intro
      | exact (avg_cnt hxy).1 True.intro
      | exact (avg_cnt hxy).2 True.intro
      | exact Nat.le_trans (V_le_cnt y true) ((avg_cnt hxy).1 True.intro)
      | exact Nat.le_trans (V_le_cnt y false) ((avg_cnt hxy).2 True.intro)

/-- **Variation diminishing**: moving averages have no more sign changes than the list they average. -/
theorem avg_V {a : Sg} {x y : List Sg} (h : Avg a x y) : V y ≤ V (a :: x) := by
  cases a with
  | neg => exact Nat.le_trans (V_le_cnt y false) ((avg_cnt h).2 True.intro)
  | zero =>
    show V y ≤ V x
    exact avg_V0 h True.intro True.intro
  | pos => exact Nat.le_trans (V_le_cnt y true) ((avg_cnt h).1 True.intro)

theorem run_cnt {a : Sg} {d y : List Sg} (h : Run a d y) :
    (a.NN → cnt true y ≤ cnt true d) ∧ (a.NP → cnt false y ≤ cnt false d) := by
  induction h with
  | nil a => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | @cons a e b d y hb _ ih =>
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · cases e <;> cases b <;> first
        | exact (hb.1 ha True.intro).elim
        | exact ih.1 True.intro
        | exact Nat.succ_le_succ (ih.2 True.intro)
        | exact Nat.le_trans (ih.1 True.intro) (flip d true)
    · cases e <;> cases b <;> first
        | exact (hb.2 ha True.intro).elim
        | exact ih.2 True.intro
        | exact Nat.succ_le_succ (ih.1 True.intro)
        | exact Nat.le_trans (ih.2 True.intro) (flip d false)

/-- **Discrete Rolle from a zero start**: running values started at zero have no more sign changes than
their increments. -/
theorem run_V0 {a : Sg} {d y : List Sg} (h : Run a d y) : a.NN → a.NP → V y ≤ V d := by
  induction h with
  | nil a => intro _ _; exact Nat.le_refl _
  | @cons a e b d y hb hdy ih =>
    intro hn hp
    cases e <;> cases b <;> first
      | exact (hb.1 hn True.intro).elim
      | exact (hb.2 hp True.intro).elim
      | exact ih True.intro True.intro
      | exact (run_cnt hdy).1 True.intro
      | exact (run_cnt hdy).2 True.intro
      | exact Nat.le_trans (V_le_cnt y true) ((run_cnt hdy).1 True.intro)
      | exact Nat.le_trans (V_le_cnt y false) ((run_cnt hdy).2 True.intro)

/-- **Discrete Rolle**: a sequence changes sign at most once more than its increments do. -/
theorem run_V {a : Sg} {d y : List Sg} (h : Run a d y) : V (a :: y) ≤ V d + 1 := by
  cases a with
  | neg => exact Nat.le_trans ((run_cnt h).2 True.intro) (cnt_le_V d false)
  | zero =>
    show V y ≤ V d + 1
    exact Nat.le_succ_of_le (run_V0 h True.intro True.intro)
  | pos => exact Nat.le_trans ((run_cnt h).1 True.intro) (cnt_le_V d true)

end SV

end TDLean.PureReal
