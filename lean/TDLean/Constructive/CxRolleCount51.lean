/-
Copyright (c) 2026 Tushar Dadlani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TDLean.Constructive.CxRolleCount
import TDLean.Constructive.CxRolle51

/-!
# Zeros of `ξ′` below height 51.5: nineteen on the line, and what a count would add

The certified sample of `Ξ` below height `51.5` (`Cx.sample51`, `V = 20`) and its Rolle sample (`V′ = 19`),
read through the bridge of `CxRolleCount`.

  * **`Cx.xid_zeros51`: nineteen exact zeros of `ξ′` on the critical line** in the rectangle of `Cx.hd51`,
    pairwise apart. This is unconditional.
  * `Cx.xid_count51`: any count data `D` for `ξ′` in that rectangle has `19 ≤ D.N`.
  * `Cx.xid_deficit51`: `D′ + 19 = N′`; `Cx.xid_deficit51_le`: `D′ ≤ 1 + (N′ − 20)`.

Scope, stated plainly. No count data for `ξ′` is constructed: the number `N′` of zeros of `ξ′` in the rectangle
is not computed here, so nothing is proved about zeros of `ξ′` off the line. The nineteen zeros are a finite
list. Speiser's theorem is not proved. This is not progress on the Riemann hypothesis.

Axioms `[propext, Quot.sound]` at most; no `Classical.choice`.
-/

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V)

namespace Cx

/-- **Nineteen zeros of `ξ′` on the critical line below height `51.5`**: reals `γ₀, …, γ₁₈` with `Ξ′(γᵢ) = 0`
and `ξ′(¼ + iγᵢ/2) = 0`, inside the rectangle of `hd51` and pairwise apart. -/
theorem xid_zeros51 :
    ∃ (γ : Nat → R) (G : Nat), (∀ i, i < 19 → R.Eqv (RXd (γ i)) (R.ofQ 0) ∧
        Eqv (Xid (wLine (γ i))) (ofR (R.ofQ 0)) ∧ hd51.r.In (wLine (γ i))) ∧
      ∀ i j, i < 19 → j < 19 → i ≠ j →
        R.Le (R.ofQ (invSucc G)) (norm (wLine (γ i) + -wLine (γ j))) :=
  rolle51_V ▸ sample51.dzeros hd51.hx1 hd51.hx2

/-- Any zero count of `ξ′` in the rectangle of `hd51` is at least nineteen. -/
theorem xid_count51 (D : CData xidEnt hd51.r) : 19 ≤ D.N :=
  rolle51_V ▸ sample51.rolle_count D

/-- The deficit of the Rolle sample: `D′ + 19 = N′`. -/
theorem xid_deficit51 (D : CData xidEnt hd51.r) : sample51.ddeficit D + 19 = D.N := by
  have h := sample51.ddeficit_add D
  rw [rolle51_V] at h
  omega

/-- `D′ ≤ 1 + (N′ − 20)`: the deficit of `ξ` at this height is zero. -/
theorem xid_deficit51_le (D : CData xidEnt hd51.r) : sample51.ddeficit D ≤ 1 + (D.N - 20) := by
  have h := sample51.ddeficit_le hd51 D
  rw [sample51_deficit] at h
  have e : hd51.N = 20 := rfl
  rw [e] at h
  omega

end Cx

end TDLean.Constructive
