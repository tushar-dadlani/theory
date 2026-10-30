/-
  TDLean.Constructive.CxZeroBrackets -- **a list of sign brackets gives that many distinct zeros of `ζ` on the line** (W595).

  A bracket `(a, b)` is a pair of rational heights at which `Ξ` has opposite (weak) signs -- each such pair comes from two
  sign certificates (`CxZetaCert`'s `xi_nonpos_of_boxes` or the Riemann–Siegel `rs_xi_sign`). `Cx.zeros_of_brackets`: every
  bracket of a list contains a zero of `ζ(½ + iγ)` (`zero_between`), and when the brackets are **disjoint** (`b_i < a_{i+1}`,
  `Cx.BrkDisjoint`) the zeros of consecutive brackets are distinct (`Cx.brackets_distinct`). This is the lower-bound half of
  Turing's method: `k` disjoint sign brackets below `g` give `N(g) ≥ k` once the argument principle counts them.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyFin

namespace TDLean.Constructive

open Q

namespace Cx

/-- A bracket `(a, b)` with `a < b`, and its sign condition: `Ξ(a) ≤ 0 ≤ Ξ(b)` or `Ξ(a) ≥ 0 ≥ Ξ(b)`. -/
abbrev ZBrk := Q × Q

def BrkSign (p : ZBrk) : Prop :=
  (R.Le (RXi (R.ofQ p.1)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (RXi (R.ofQ p.2))) ∨
    (R.Le (R.ofQ 0) (RXi (R.ofQ p.1)) ∧ R.Le (RXi (R.ofQ p.2)) (R.ofQ 0))

/-- The brackets are ordered and disjoint: `a_i < b_i < a_{i+1}`, within `[−Tb, Tb]`. -/
def BrkDisjoint (l : List ZBrk) (Tb : Nat) : Prop :=
  (∀ i, i < l.length → Q.Lt (l.getD i (0, 0)).1 (l.getD i (0, 0)).2 ∧ Q.Le (-(mq Tb)) (l.getD i (0, 0)).1 ∧
    Q.Le (l.getD i (0, 0)).2 (mq Tb)) ∧
  (∀ i, i + 1 < l.length → Q.Lt (l.getD i (0, 0)).2 (l.getD (i + 1) (0, 0)).1)

/-- **Every bracket contains a zero of `ζ` on the line.** -/
theorem zeros_of_brackets {l : List ZBrk} {Tb : Nat} (hd : BrkDisjoint l Tb) (hs : ∀ i, i < l.length → BrkSign (l.getD i (0, 0))) :
    ∀ i, i < l.length → ∃ γ : R, R.Le (R.ofQ (l.getD i (0, 0)).1) γ ∧ R.Le γ (R.ofQ (l.getD i (0, 0)).2) ∧
      Eqv (zLine γ) (ofR (R.ofQ 0)) := fun i hi =>
  zero_between (hd.1 i hi).1 (hd.1 i hi).2.1 (hd.1 i hi).2.2 (hs i hi)

/-- **Zeros of consecutive disjoint brackets are distinct.** -/
theorem brackets_distinct {l : List ZBrk} {Tb : Nat} (hd : BrkDisjoint l Tb) {i : Nat} (hi : i + 1 < l.length)
    {γ γ' : R} (h1 : R.Le γ (R.ofQ (l.getD i (0, 0)).2)) (h2 : R.Le (R.ofQ (l.getD (i + 1) (0, 0)).1) γ')
    (he : R.Eqv γ γ') : False := by
  have hlt := hd.2 i hi
  have hle : Q.Le (l.getD (i + 1) (0, 0)).1 (l.getD i (0, 0)).2 :=
    R.ofQ_le_reflect (R.le_trans h2 (R.le_of_eqv_of_le (R.eqv_symm he) h1))
  unfold Q.Lt at hlt; unfold Q.Le at hle
  omega

/-- The number of brackets. -/
abbrev brkCount (l : List ZBrk) : Nat := l.length

/-- **The bracket `[999.5, 1000.5]` of W592–W593 as a one-element list** (the zeros `γ ≈ 1000.0`). -/
example : BrkDisjoint [(⟨1999, 2, by decide⟩, ⟨2001, 2, by decide⟩)] 1001 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have : i = 0 := by simp at hi; omega
    subst this
    exact ⟨by decide, by decide, by decide⟩
  · simp at hi

end Cx

end TDLean.Constructive
