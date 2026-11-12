/-
  TDLean.PureReal.SignClosed -- **SV3: the parity law and running values that return to zero, with no axioms.**

  Two laws of the number of sign changes `SV.V` (SV1) that need strict information about signs.

  * **Parity law** (`st_tog`): reading a list after a sign `b`, the last nonzero sign is `b` toggled once
    for each sign change: `st b l = tog (cnt b l) b`. So the number of sign changes of a list is even exactly
    when its first and last nonzero signs agree.
  * `SBtw s t u`: **strict betweenness**, "a number `x + q·a` with `q > 0` can have sign `u` when `a`, `x`
    have signs `s`, `t`". Besides `Btw`: a positive term and a nonnegative term give a positive sum, and the
    same for negative.
  * `Cl a d y`: **closed running values**. The values `y` start after a value of sign `a`, each value is
    strictly between the previous value and the next increment (an entry of `d`), and the value after the
    last entry of `d` is zero. So `d` has one entry more than `y`.
  * **Rolle for a closed run** (`cl_V`): started at zero, with some nonzero value, `V y + 1 ≤ V d`. Running
    values that leave zero and return to zero have at least one sign change fewer than their increments.
  * **Parity of a closed run** (`cl_par`) and the two together (`cl_descartes`):
    `V d = V y + 1 + 2k` for some `k`.

  This is the sign-level content of Descartes' rule of signs; the rational instance is `Descartes` (SV4).

  Scope: statements about finite lists of three-valued signs. Nothing here concerns `ζ`.
-/
import TDLean.PureReal.SignVar

namespace TDLean.PureReal

namespace Sg

/-- Positive. -/
def IsPos : Sg → Prop
  | neg => False
  | zero => False
  | pos => True

/-- Negative. -/
def IsNeg : Sg → Prop
  | neg => True
  | zero => False
  | pos => False

end Sg

namespace SV

/-! ### The parity law -/

/-- A Boolean toggled `n` times. -/
def tog : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => !(tog n b)

theorem tog_not (n : Nat) (b : Bool) : tog n (!b) = !(tog n b) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg not ih

theorem tog_add (n : Nat) : ∀ (j : Nat) (b : Bool), tog (n + j) b = tog j (tog n b) := by
  intro j
  induction j with
  | zero => intro b; rfl
  | succ j ih => intro b; exact congrArg not (ih b)

theorem not_eq_imp : ∀ x b : Bool, (!x) = b → x = !b := by
  intro x b
  cases x <;> cases b <;> intro h <;> first
    | rfl
    | exact Bool.noConfusion h

theorem tog_split (j : Nat) :
    ∀ b : Bool, (tog j b = b → ∃ k, j = k + k) ∧ (tog j b = (!b) → ∃ k, j = Nat.succ (k + k)) := by
  induction j with
  | zero =>
    intro b
    refine ⟨fun _ => ⟨0, rfl⟩, fun h => ?_⟩
    cases b <;> exact Bool.noConfusion h
  | succ j ih =>
    intro b
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases (ih b).2 (not_eq_imp _ _ h) with
      | intro k hk => exact ⟨k + 1, Eq.trans (congrArg Nat.succ hk) (congrArg Nat.succ (Nat.succ_add k k).symm)⟩
    · have h' : tog j b = b := by
        have := not_eq_imp _ _ h
        cases b <;> exact this
      cases (ih b).1 h' with
      | intro k hk => exact ⟨k, congrArg Nat.succ hk⟩

/-- A Boolean toggled `j` times and unchanged: `j` is even. -/
theorem tog_even (j : Nat) (b : Bool) (h : tog j b = b) : ∃ k, j = k + k := (tog_split j b).1 h

/-- **The parity law**: the last nonzero sign is the first one toggled once for each sign change. -/
theorem st_tog (l : List Sg) : ∀ b, st b l = tog (cnt b l) b := by
  induction l with
  | nil => intro b; rfl
  | cons s l ih =>
    intro b
    show st (next b s) l = tog (cnt (next b s) l + cost b s) b
    cases b <;> cases s <;> first
      | exact ih _
      | exact Eq.trans (ih _) (tog_not _ true)
      | exact Eq.trans (ih _) (tog_not _ false)

/-- If two counts have opposite parity seen from one sign, they have opposite parity seen from any. -/
theorem tog_flip {n m : Nat} {b : Bool} (h : tog n b = !(tog m b)) : ∀ c, tog n c = !(tog m c) := by
  intro c
  cases b <;> cases c <;> first
    | exact h
    | exact Eq.trans (tog_not n false) (Eq.trans (congrArg not h) (congrArg not (tog_not m false)).symm)
    | exact Eq.trans (tog_not n true) (Eq.trans (congrArg not h) (congrArg not (tog_not m true)).symm)

/-- Lists read after the same sign and ending in opposite signs have counts of opposite parity. -/
theorem par_of_st {l₁ l₂ : List Sg} {b : Bool} (h : st b l₁ = !(st b l₂)) :
    ∀ c, tog (cnt b l₁) c = !(tog (cnt b l₂) c) :=
  tog_flip (Eq.trans (st_tog l₁ b).symm (Eq.trans h (congrArg not (st_tog l₂ b))))

theorem le_dest {n m : Nat} (h : n ≤ m) : ∃ j, m = n + j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro j hj => exact ⟨j + 1, congrArg Nat.succ hj⟩

/-! ### Strict betweenness and closed runs -/

/-- **Strict betweenness**: the possible signs `u` of `x + q·a`, `q > 0`, when `a`, `x` have signs `s`, `t`. -/
def SBtw (s t u : Sg) : Prop :=
  Btw s t u ∧ (s.IsPos → t.NN → u.IsPos) ∧ (s.NN → t.IsPos → u.IsPos) ∧
    (s.IsNeg → t.NP → u.IsNeg) ∧ (s.NP → t.IsNeg → u.IsNeg)

/-- Some entry is not zero. -/
def Nz : List Sg → Prop
  | [] => False
  | .neg :: _ => True
  | .zero :: l => Nz l
  | .pos :: _ => True

theorem nz_of_V : ∀ l : List Sg, 0 < V l → Nz l := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (Nat.lt_irrefl 0)
  | cons s l ih =>
    cases s with
    | neg => intro _; exact True.intro
    | zero => exact ih
    | pos => intro _; exact True.intro

/-- **Closed running values**: `Cl a d y` says the values `y` start after a value of sign `a`, each value is
strictly between the previous value and the next increment, and the value after the last increment is zero. -/
inductive Cl : Sg → List Sg → List Sg → Prop
  | last {a e : Sg} : SBtw a e .zero → Cl a [e] []
  | cons {a e b : Sg} {d y : List Sg} : SBtw a e b → Cl b d y → Cl a (e :: d) (b :: y)

theorem cl_cnt {a : Sg} {d y : List Sg} (h : Cl a d y) :
    (a.IsPos → cnt true y + 1 ≤ cnt true d) ∧ (a.IsNeg → cnt false y + 1 ≤ cnt false d) ∧
      (a.NN → a.NP → ∀ b, cnt b y ≤ V d) := by
  induction h with
  | @last a e hb =>
    refine ⟨fun ha => ?_, fun ha => ?_, fun _ _ _ => Nat.zero_le _⟩
    · cases e <;> first
        | exact (hb.2.1 ha True.intro).elim
        | exact Nat.le_refl _
    · cases e <;> first
        | exact (hb.2.2.2.1 ha True.intro).elim
        | exact Nat.le_refl _
  | @cons a e b d y hb _ ih =>
    refine ⟨fun ha => ?_, fun ha => ?_, fun hn hp b' => ?_⟩
    · cases e <;> cases b <;> first
        | exact (hb.2.1 ha True.intro).elim
        | exact ih.1 True.intro
        | exact Nat.succ_le_succ (ih.2.1 True.intro)
        | exact Nat.succ_le_succ (Nat.le_trans (ih.2.2 True.intro True.intro true) (V_le_cnt d false))
        | exact Nat.le_trans (ih.1 True.intro) (flip d true)
    · cases e <;> cases b <;> first
        | exact (hb.2.2.2.1 ha True.intro).elim
        | exact ih.2.1 True.intro
        | exact Nat.succ_le_succ (ih.1 True.intro)
        | exact Nat.succ_le_succ (Nat.le_trans (ih.2.2 True.intro True.intro false) (V_le_cnt d true))
        | exact Nat.le_trans (ih.2.1 True.intro) (flip d false)
    · cases b' <;> cases e <;> cases b <;> first
        | exact (hb.1.1 hn True.intro).elim
        | exact (hb.1.2 hp True.intro).elim
        | exact (hb.2.2.1 hn True.intro).elim
        | exact (hb.2.2.2.2 hp True.intro).elim
        | exact ih.2.2 True.intro True.intro true
        | exact ih.2.2 True.intro True.intro false
        | exact ih.1 True.intro
        | exact ih.2.1 True.intro
        | exact Nat.le_trans (Nat.le_succ _) (ih.1 True.intro)
        | exact Nat.le_trans (Nat.le_succ _) (ih.2.1 True.intro)

/-- **Rolle for a closed run**: running values that start at zero, take a nonzero value and return to zero
have at least one sign change fewer than their increments. -/
theorem cl_V {a : Sg} {d y : List Sg} (h : Cl a d y) : a.NN → a.NP → Nz y → V y + 1 ≤ V d := by
  induction h with
  | @last a e hb => intro _ _ hz; exact hz.elim
  | @cons a e b d y hb hdy ih =>
    intro hn hp
    cases e <;> cases b <;> first
      | exact (hb.1.1 hn True.intro).elim
      | exact (hb.1.2 hp True.intro).elim
      | exact (hb.2.2.1 hn True.intro).elim
      | exact (hb.2.2.2.2 hp True.intro).elim
      | exact ih True.intro True.intro
      | exact fun _ => (cl_cnt hdy).1 True.intro
      | exact fun _ => (cl_cnt hdy).2.1 True.intro

theorem cl_st {a : Sg} {d y : List Sg} (h : Cl a d y) :
    (a.IsPos → ∀ b, st b d = !(st true y)) ∧ (a.IsNeg → ∀ b, st b d = !(st false y)) ∧
      (a.NN → a.NP → ∀ b, st b d = !(st (!b) y)) := by
  induction h with
  | @last a e hb =>
    refine ⟨fun ha b => ?_, fun ha b => ?_, fun hn hp b => ?_⟩
    · cases b <;> cases e <;> first
        | exact (hb.2.1 ha True.intro).elim
        | rfl
    · cases b <;> cases e <;> first
        | exact (hb.2.2.2.1 ha True.intro).elim
        | rfl
    · cases b <;> cases e <;> first
        | exact (hb.2.2.1 hn True.intro).elim
        | exact (hb.2.2.2.2 hp True.intro).elim
        | rfl
  | @cons a e b d y hb _ ih =>
    refine ⟨fun ha b0 => ?_, fun ha b0 => ?_, fun hn hp b0 => ?_⟩
    · cases b0 <;> cases e <;> cases b <;> first
        | exact (hb.2.1 ha True.intro).elim
        | exact ih.1 True.intro true
        | exact ih.1 True.intro false
        | exact ih.2.1 True.intro false
        | exact ih.2.2 True.intro True.intro false
    · cases b0 <;> cases e <;> cases b <;> first
        | exact (hb.2.2.2.1 ha True.intro).elim
        | exact ih.2.1 True.intro true
        | exact ih.2.1 True.intro false
        | exact ih.1 True.intro true
        | exact ih.2.2 True.intro True.intro true
    · cases b0 <;> cases e <;> cases b <;> first
        | exact (hb.1.1 hn True.intro).elim
        | exact (hb.1.2 hp True.intro).elim
        | exact (hb.2.2.1 hn True.intro).elim
        | exact (hb.2.2.2.2 hp True.intro).elim
        | exact ih.2.2 True.intro True.intro true
        | exact ih.2.2 True.intro True.intro false
        | exact ih.1 True.intro true
        | exact ih.2.1 True.intro false

/-- **Parity of a closed run**: started at zero with a nonzero value, the values and the increments have
numbers of sign changes of opposite parity. -/
theorem cl_par {a : Sg} {d y : List Sg} (h : Cl a d y) :
    a.NN → a.NP → Nz y → ∀ c, tog (V d) c = !(tog (V y) c) := by
  induction h with
  | @last a e hb => intro _ _ hz; exact hz.elim
  | @cons a e b d y hb hdy ih =>
    intro hn hp
    cases e <;> cases b <;> first
      | exact (hb.1.1 hn True.intro).elim
      | exact (hb.1.2 hp True.intro).elim
      | exact (hb.2.2.1 hn True.intro).elim
      | exact (hb.2.2.2.2 hp True.intro).elim
      | exact ih True.intro True.intro
      | exact fun _ => par_of_st ((cl_st hdy).1 True.intro true)
      | exact fun _ => par_of_st ((cl_st hdy).2.1 True.intro false)

/-- **The sign-level rule of signs**: for running values that start at zero, take a nonzero value and return
to zero, the increments have an odd number of sign changes more: `V d = V y + 1 + 2k`. -/
theorem cl_descartes {d y : List Sg} (h : Cl .zero d y) (hz : Nz y) : ∃ k, V d = V y + 1 + (k + k) := by
  cases le_dest (cl_V h True.intro True.intro hz) with
  | intro j hj =>
    have hp : tog (V d) true = !(tog (V y) true) := cl_par h True.intro True.intro hz true
    have h1 : tog (V y + 1 + j) true = tog j (!(tog (V y) true)) := tog_add (V y + 1) j true
    have h2 : tog j (!(tog (V y) true)) = !(tog (V y) true) :=
      Eq.trans h1.symm (Eq.trans (congrArg (fun n => tog n true) hj).symm hp)
    cases tog_even j _ h2 with
    | intro k hk => exact ⟨k, Eq.trans hj (congrArg (fun j => V y + 1 + j) hk)⟩

end SV

end TDLean.PureReal

