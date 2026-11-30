import TDLean.Millennium.BSD800LOneCx4

/-!
# BSD rank 1 for `y² = x³ − 25x` (Cremona 800): the analytic side, choice-free

For `E : y² = x³ − 25x` (`CF.W800`), every ingredient in the choice-free tier `[propext, Quot.sound]`:

* **a point of infinite order** is `P = (−4, 6)` (`(−4)³ − 25·(−4) = 36`; that it generates `E(ℚ)/E[2]` is the
  classical `BSD800RankBridge.E800_rank`);
* **the L-function**: `Λ(w) = I₈(w) − I₈(2 − w)` is holomorphic on every disk, `Λ(2 − w) = −Λ(w)` (root number
  `−1`), and `Λ(w) = (√800/2π)^w Γ(w) L(W800, w)` on a right half-plane (`L_W800_cont'`);
* **analytic rank 1**: `Λ(1) = 0` (`Lam800_one`), and on the disk `‖w‖ ≤ 2` the function `Λ` has the derivative
  `Λ'(w) = I₈'(w) + I₈'(2 − w)` (`Lam800_hasDeriv`) with `Re Λ'(1) ≥ 1` (`Lam800'_one_ge`), so `L(E, s)` has a
  simple zero at `s = 1`.

**`BSD_W800_cf`** states these together.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

theorem oneB_ball2 : Ball 2 oneB := R.le_trans (norm_ofQ_le 1) (mq_cast_le (by decide))

/-- **BSD (rank 1) for `y² = x³ − 25x`, analytic side, choice-free.** -/
theorem BSD_W800_cf :
    ((6 : Int) ^ 2 = (-4) ^ 3 - 25 * (-4)) ∧
    ((∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam800 c800 c800_bd w)) ∧
      (∀ w : Cx, Eqv (Lam800 c800 c800_bd (two + -w)) (-(Lam800 c800 c800_bd w))) ∧
      ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
        Eqv (Lam800 c800 c800_bd w)
          ((exp (-(w * ofR (lB + -R.lnat 4))) * Gam 1 S w (zstripB hσ) hS) *
            CF.Lsharp CF.W800 0 0 (zsharp_of hσ))) ∧
    Eqv (Lam800 c800 c800_bd oneB) (ofR (R.ofQ 0)) ∧
    (∃ ω : Nat → Nat, HasDerivOnD (Ball 2) (fun w _ => Lam800 c800 c800_bd w)
      (fun w _ => Lam800' c800 c800_bd w) ω) ∧
    Ball 2 oneB ∧ R.Le (R.ofQ (invSucc 0)) (Lam800' c800 c800_bd oneB).re :=
  ⟨by decide, L_W800_cont', Lam800_one c800 c800_bd, Lam800_hasDeriv c800 c800_bd 2, oneB_ball2,
    Lam800'_one_ge⟩

end TDLean.Millennium.BSD.MCx
