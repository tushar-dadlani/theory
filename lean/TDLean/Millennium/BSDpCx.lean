import TDLean.Millennium.BSDpThetaGlue
import TDLean.Millennium.BSDpThetaQ3
import TDLean.Constructive.CxBSDpFt

/-!
# The congruent-number family `E_p : y² = x³ − p²x`: the entire continuation and functional equation of
`L(E_p, s)` for **every** odd prime `p`, unconditionally, choice-free

For an odd prime `p` (`IsPrime p`, `3 ≤ p`), with `cP p n = χ_p(n)·aₙ(32a2)` (`BSDpThetaQ3`):
* `cP p (m+1) = aₙ(E_p)` at `n = m + 1` (`cP_eq_aN`: the coefficients of `CF.Wp p`, by reciprocity `legP_recip`);
* `Cx.LatP_transform` (`CxBSDpFt`: the Gauss-sum transform of `χ_p(v² + w²)` mod `p`, the CRT split mod `4p`)
  is the hypothesis `LatPoissonP p (sgnP p)` of `L_Wp_continuation` (`BSDpThetaGlue`);
* so **`L_Wp_cf`**: `Λ_p(w) = I(w) + ε_p I(2 − w)` (`LamP`) is holomorphic on every disk,
  **`Λ_p(2 − w) = ε_p Λ_p(w)`** with the root number **`ε_p = sgnP p · χ_p(2)`** (`rootNP`: `sgnP p = ±1` as
  `p ≡ ±1 mod 4`, so `ε_p = χ_p(−1)χ_p(2) = χ_p(−2)`), and `Λ_p(w) = (√(32p²)/2π)^w Γ(w) Σ aₙ(E_p) n^{−w}` on a
  right half-plane.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **The root number of `E_p`**. -/
abbrev rootNP (p : Nat) : Int := sgnP p * chiP p 2

/-- **`L(y² = x³ − p²x, s)`: entire continuation and functional equation, uniformly in the odd prime `p`.** -/
theorem L_Wp_cf {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    (∀ m, cP p (m + 1) = CF.aN (CF.Wp p) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamP p (rootNP p) (cP p) (cP_bd (by omega)) w)) ∧
    (∀ w : Cx, Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) (two + -w))
      (ofZ (rootNP p) * LamP p (rootNP p) (cP p) (cP_bd (by omega)) w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) w)
        ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (cP p) (cP_bd (by omega)) hσ) :=
  ⟨cP_eq_aN hp h3, L_Wp_continuation hp h3 (sgnP_sq p) (LatP_transform p hp h3)
    (cP_eq_L (by omega)) (cP_bd (by omega))⟩

end TDLean.Millennium.BSD.MCx
