/-
  TDLean.Millennium.BSD41ZeroCx12 -- **`L(y² = x³ − 1681x, 1) = 0` in the choice-free tower.**

  The cusp limits `R(t − 4ai/41) → κ(4a/41) Φ̂` (`cusp41Z41`, from the cocycle of the two rules: the CM shift
  `aW32_mod4Z41`/`RZ41_shiftInt` and the Fricke rule `frickeW32Z41` on the right half-plane) discharge the
  hypothesis of `IvC41_one_zero_of_cusp`:

  * **`IvC41_one_zero41`**: `I(1) = ∫_0^∞ eᵘ Ψ(u) du = 0`;
  * **`Lam41_one_zero41`**: `Λ(1) = I(1) + I(2 − 1) = 0`, and `LamTwo 40 c41 … 1 = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx9d
import TDLean.Millennium.BSD41ZeroCx11

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- **The forty cusp limits for `32a2`.** -/
theorem cuspW32Z41 : CuspZ41 := fun a0 h1 h2 e =>
  cusp41Z41 aN_W32_bd aW32_mod4Z41 frickeW32Z41 a0 ⟨h1, h2⟩ e

/-- **`I(1) = 0`** for `y² = x³ − 1681x`. -/
theorem IvC41_one_zero41 : Eqv (IvC41 c41 c41_bd oneB) (ofR (R.ofQ 0)) :=
  IvC41_one_zero_of_cusp cuspW32Z41

/-- **`Λ(1) = 0`** for `y² = x³ − 1681x`. -/
theorem Lam41_one_zero41 : Eqv (Lam41 c41 c41_bd oneB) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects IvC41_one_zero41 (eqv_trans (IvC41_respects c41 c41_bd two_one_B) IvC41_one_zero41))
    (zero_add' _)

/-- **`Λ(1) = 0`** in the `LamTwo` form. -/
theorem LamTwo_one_zero41 : Eqv (LamTwo 40 c41 c41_bd oneB) (ofR (R.ofQ 0)) :=
  eqv_trans (eqv_symm (Lam41_LamTwo c41 c41_bd oneB)) Lam41_one_zero41

end TDLean.Millennium.BSD.MCx
