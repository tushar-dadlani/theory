import TDLean.Millennium.BSD800ThetaQ4
import TDLean.Millennium.BSD800Mellin3

/-!
# BSD-800: the entire continuation of `L(y² = x³ − 25x, s)` with root number `−1`, choice-free

`E₈₀₀ : y² = x³ − 25x` (Cremona 800) is the χ₅-twist of 32a2; its coefficients are `c800 n = χ₅(n) aₙ(32a2)`.

* `PhiN800_feq`: the Mellin side's theta function `Ψ(u) = Σ c800(m) e^{−2πm eᵘ/√800}` satisfies
  `Ψ(−u) = −e^{2u} Ψ(u)` — from `Cx.Phi800_feq` (the theta transformation, `CxBSD800Ft`) and the
  `q`-series identification `Phi800_eq_PhiN` (`BSD800ThetaQ4`);
* **`L_W800_continuation`**: `Λ(w) = I(w) − I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = −Λ(w)`, and
  `Λ(w) = (√800/2π)^w Γ(w) Σ χ₅(n) aₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

theorem PhiN800_feq : ThetaFE8 c800 c800_bd := fun u =>
  eqv_trans (eqv_symm (Phi800_eq_PhiN (-u))) (eqv_trans (Phi800_feq u)
    (neg_respects (mul_respects (eqv_symm (exp_ofR _)) (Phi800_eq_PhiN u))))

/-- **The entire continuation and functional equation (sign `−1`) of `L(y² = x³ − 25x, s)`, choice-free.** -/
theorem L_W800_continuation :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam800 c800 c800_bd w)) ∧
    (∀ w : Cx, Eqv (Lam800 c800 c800_bd (two + -w)) (-(Lam800 c800 c800_bd w))) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (Lam800 c800 c800_bd w)
        ((exp (-(w * ofR (lB + -R.lnat 4))) * Gam 1 S w (zstripB hσ) hS) * LB c800 c800_bd hσ) :=
  Lam800_continuation c800 c800_bd PhiN800_feq

end TDLean.Millennium.BSD.MCx
