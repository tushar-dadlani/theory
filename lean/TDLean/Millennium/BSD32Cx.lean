import TDLean.Millennium.BSDLOneCx2
import TDLean.Millennium.BSDRank

/-!
# BSD for `y² = x³ − x` (Cremona 32a2), choice-free

The rank-0 Birch and Swinnerton-Dyer statement for `E : y² = x³ − x`, every ingredient in the choice-free
tier `[propext, Quot.sound]`:

* **algebraic rank 0**: every rational point is one of the four 2-torsion points — in integer projective
  coordinates, `Y²Z = X³ − XZ²` with `Z ≠ 0` forces `Y = 0`, `X ∈ {0, Z, −Z}` (`CF.curve_points`, Fermat's
  descent), so `E(ℚ) = {O, (0, 0), (1, 0), (−1, 0)}` is finite;
* **the L-function**: `Λ(w) = I(w) + I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√32/2π)^w Γ(w) L(E, w)` on a right half-plane (`L_W32_continuation`);
* **analytic rank 0**: `‖Λ(1)‖ ≥ 1/4` (`LamE_one_norm`), so `L(E, s)` does not vanish at `s = 1`
  (`Γ(1) = 1` and `(√32/2π)^1` are units).

**`BSD_W32_cf`** states the three together: the order of vanishing of `L(E, s)` at `s = 1` and the rank of
`E(ℚ)` are both `0`. The classical counterpart, with mathlib's `Module.rank` and `analyticOrderAt`, is
`BSD32.BSD_E32`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- **BSD (rank 0) for `y² = x³ − x`, choice-free.** -/
theorem BSD_W32_cf :
    (∀ X Y Z : Int, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - X * Z ^ 2 → Y = 0 ∧ (X = 0 ∨ X = Z ∨ X = -Z)) ∧
    ((∀ S : Nat, HoloOn (Ball S) (fun w _ => LamE w)) ∧ (∀ w : Cx, Eqv (LamE (two + -w)) (LamE w)) ∧
      ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
        Eqv (LamE w) ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * CF.Lsharp CF.W32 0 0 (zsharp_of hσ))) ∧
    R.Le (R.ofQ (invSucc 3)) (norm (LamE oneB)) :=
  ⟨fun _ _ _ hZ h => CF.curve_points hZ h, L_W32_continuation, LamE_one_norm⟩

end TDLean.Millennium.BSD.MCx
