/-
  TDLean.Constructive.CxXiDerivLow -- **Explicit lower bounds on `|ξ′|` at the certified zeros, as data.**

  Groundwork for A2 (the δ → 0 form of Conjecture A, which needs lower bounds on `ξ′` at zeros). The simplicity
  theorems already carry such bounds: at `ρ₁₅` the bound is a printed rational, `‖ξ′(ρ₁₅)‖ ≥ 1/96000`
  (`Cx.rho15_simple`, in `w = s/2`, `‖·‖ = |Re| + |Im|`); for the zeros below 51.5 and below 200 the bound comes from a
  winding count and sits inside a Prop-level `∃ q > 0` (`Cx.simple_51`, `Cx.simple_200`). Here that `∃` is turned
  into data by the search of W740 (`Cx.apartData`): **`Cx.simpleData`** returns an index `k` with
  `‖ξ′(ρ)‖ ≥ 1/(k+1)`. Unlike L1, the search here halts unconditionally, because `simple_51` / `simple_200` are
  theorems: the bounds are computable numbers, no RH needed (`Cx.simple51D`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUData
import TDLean.Constructive.CxRH51
import TDLean.Constructive.CxRH15

namespace TDLean.Constructive

open Q

namespace Cx

/-- A positive rational dominates some `1/(k+1)`: `k = den q`. -/
theorem exists_invSucc_le {q : Q} (h : Q.Lt 0 q) : ∃ k, Q.Le (invSucc k) q := by
  refine ⟨q.den, ?_⟩
  unfold Q.Lt at h; unfold Q.Le invSucc
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h
  have hn : (1 : Int) ≤ q.num := by omega
  show (1 : Int) * (q.den : Int) ≤ q.num * ((q.den + 1 : Nat) : Int)
  push_cast
  calc (1 : Int) * (q.den : Int) ≤ 1 * ((q.den : Int) + 1) := by omega
    _ ≤ q.num * ((q.den : Int) + 1) := Int.mul_le_mul_of_nonneg_right hn (by omega)

/-- **A Prop-level positive lower bound, as data**: from `∃ q > 0, q ≤ y`, an index `k` with `1/(k+1) ≤ y`, found
by search (`Cx.apartData`). -/
def simpleData {y : R} (h : ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) y) : {k : Nat // R.Le (R.ofQ (invSucc k)) y} :=
  apartData y (by
    obtain ⟨q, hq, hy⟩ := h
    obtain ⟨k, hk⟩ := exists_invSucc_le hq
    exact ⟨k, R.le_trans (R.ofQ_le hk) hy⟩)

/-- **`‖ξ′‖` at the first zero, printed**: `‖ξ′(ρ₁₅)‖ ≥ 1/96000` (the bound of `Cx.rho15_simple`). -/
theorem xid_rho15_lb : R.Le (R.ofQ (invSucc 95999)) (norm (Xid rho15)) := rho15_simple

/-- **`‖ξ′‖` at each of the 20 zeros below 51.5, as data** (in `w = s/2`): for `j < 20`, an index `k` with
`‖ξ′(ρ_j)‖ ≥ 1/(k+1)`. Computable unconditionally: the search halts because `Cx.simple_51` holds. -/
def simple51D (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33)
    (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (j : Nat) (hj : j < 20) :
    {k : Nat // R.Le (R.ofQ (invSucc k)) (norm (Xid (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z))} :=
  simpleData (simple_51 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j hj)

end Cx

end TDLean.Constructive
