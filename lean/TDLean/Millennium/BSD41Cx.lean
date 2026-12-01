import TDLean.Millennium.BSD41ContCx

/-!
# BSD rank 2 for `y² = x³ − 1681x` (conductor 53792): the analytic side, choice-free

For `E₄₁ : y² = x³ − 1681x` (`CF.W41`, the `χ₄₁`-twist of `32a2`, root number `+1`), in the choice-free tier
`[propext, Quot.sound]`:

* **two points**: `P₁ = (−9, 120)` and `P₂ = (841, 24360)` lie on the curve;
* **the L-function**: `Λ(w) = I(w) + I(2 − w)` (`Lam41 c41`) is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√53792/2π)^w Γ(w) L(W41, w)` on a right half-plane (`L_W41_cont'`);
* on the disk `‖w‖ ≤ 2`, `Λ` has the derivative `Λ' = LamTwo' 40 c41` (`Lam41_hasDeriv`) and `Λ'` has the
  derivative `Λ'' = LamTwo'' 40 c41` (`LamTwo'_hasDeriv`);
* **`Λ'(1) = 0`** (`LamTwo'_one`) and **`Re Λ''(1) ≥ 100`** (`Lam41''_one_ge`: the certificate `LamTwo''_one_ge41`
  with `c41 1 = 1`, the sign table `hneg41` and `c41_bd : CBd c41 6`).

**`BSD_W41_cf`** states these together. `Λ(1) = 0` (the genuinely hard input of analytic rank 2) is not part of it.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

theorem c41_one : c41 1 = 1 := by decide +kernel

/-- **`Re Λ''(1) ≥ 100`** for `y² = x³ − 1681x`. -/
theorem Lam41''_one_ge : R.Le (R.ofQ (mq 100)) (LamTwo'' 40 c41 c41_bd oneB).re :=
  LamTwo''_one_ge41 c41 c41_bd c41_one hneg41 c41_bd

theorem Lam41''_one_pos : R.Le (R.ofQ (invSucc 0)) (LamTwo'' 40 c41 c41_bd oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) Lam41''_one_ge

/-- **BSD (rank 2) for `y² = x³ − 1681x`: the points and the analytic side at `s = 1`, choice-free.** -/
theorem BSD_W41_cf :
    ((120 : Int) ^ 2 = (-9) ^ 3 - 1681 * (-9)) ∧ ((24360 : Int) ^ 2 = 841 ^ 3 - 1681 * 841) ∧
    ((∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam41 c41 c41_bd w)) ∧
      (∀ w : Cx, Eqv (Lam41 c41 c41_bd (two + -w)) (Lam41 c41 c41_bd w)) ∧
      ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
        Eqv (Lam41 c41 c41_bd w)
          ((exp (-(w * ofR (lB + -R.lnat 40))) * Gam 1 S w (zstripB hσ) hS) *
            CF.Lsharp CF.W41 0 0 (zsharp_of hσ))) ∧
    (∀ w : Cx, Eqv (Lam41 c41 c41_bd w) (LamTwo 40 c41 c41_bd w)) ∧
    (∃ ω : Nat → Nat, HasDerivOnD (Ball 2) (fun w _ => Lam41 c41 c41_bd w)
      (fun w _ => LamTwo' 40 c41 c41_bd w) ω) ∧
    (∃ ω : Nat → Nat, HasDerivOnD (Ball 2) (fun w _ => LamTwo' 40 c41 c41_bd w)
      (fun w _ => LamTwo'' 40 c41 c41_bd w) ω) ∧
    Ball 2 oneB ∧ Eqv (LamTwo' 40 c41 c41_bd oneB) (ofR (R.ofQ 0)) ∧
    R.Le (R.ofQ (invSucc 0)) (LamTwo'' 40 c41 c41_bd oneB).re :=
  ⟨by decide, by decide, L_W41_cont', Lam41_LamTwo c41 c41_bd, Lam41_hasDeriv c41 c41_bd 2,
    LamTwo'_hasDeriv 40 c41 c41_bd 2, oneB_ball2', LamTwo'_one 40 c41 c41_bd, Lam41''_one_pos⟩

end TDLean.Millennium.BSD.MCx
