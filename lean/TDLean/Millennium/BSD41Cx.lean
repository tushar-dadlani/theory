import TDLean.Millennium.BSD41ContCx
import TDLean.Millennium.BSD41DescentCF6
import TDLean.Millennium.BSD41ZeroCx12

/-!
# BSD rank 2 for `y² = x³ − 1681x` (conductor 53792): the analytic side, choice-free

For `E₄₁ : y² = x³ − 1681x` (`CF.W41`, the `χ₄₁`-twist of `32a2`, root number `+1`), in the choice-free tier
`[propext, Quot.sound]`:

* **two points**: `P₁ = (−9, 120)` and `P₂ = (841, 24360)` lie on the curve;
* **the algebraic descent** (`CF41.algebraic41`): every reduced integer triple `(a, b, d)` on the curve has a
  finite descent certificate `CF41.Desc41` (2-torsion translates, `+ S_c` and halvings down to the eight small
  points); `P₁`, `P₂` are reduced with `y ≠ 0`; the reduced 2-torsion triples are `T₁, T₂, T₃`; if `x(Q) = x(2R)`
  then `Q.a` and `Q.a − 41 Q.d²` are squares; and none of the fifteen classes `ε₁P₁ + ε₂P₂ + Tₖ` (`CF41.cls41`)
  is `x`-equal to a double (the integer content of `rank = 2`);
* **the L-function**: `Λ(w) = I(w) + I(2 − w)` (`Lam41 c41`) is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√53792/2π)^w Γ(w) L(W41, w)` on a right half-plane (`L_W41_cont'`);
* on the disk `‖w‖ ≤ 2`, `Λ` has the derivative `Λ' = LamTwo' 40 c41` (`Lam41_hasDeriv`) and `Λ'` has the
  derivative `Λ'' = LamTwo'' 40 c41` (`LamTwo'_hasDeriv`);
* **`Λ'(1) = 0`** (`LamTwo'_one`) and **`Re Λ''(1) ≥ 100`** (`Lam41''_one_ge`: the certificate `LamTwo''_one_ge41`
  with `c41 1 = 1`, the sign table `hneg41` and `c41_bd : CBd c41 6`).

**`BSD_W41_cf`** states these together (the algebraic descent as its third conjunct), with **`Λ(1) = 0`** (`Lam41_one_zero41`, `Millennium/BSD41ZeroCx*`: the
Eichler integral of `32a2`, its Fricke rule on the half-plane by the constructive identity theorem, the cusp values
`κ(4a/41)Φ̂`, Birch's sum `S₄₁ = 0` and `τ(χ₄₁)² = 41`).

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
    ((∀ t : CF800.Tr800, CF41.Red41 t → CF41.Desc41 t) ∧
      ((CF41.Red41 CF41.P1t41 ∧ CF41.P1t41.b ≠ 0) ∧ (CF41.Red41 CF41.P2t41 ∧ CF41.P2t41.b ≠ 0)) ∧
      (∀ t : CF800.Tr800, CF41.Red41 t → t.b = 0 →
        t = CF41.tPt41 1 ∨ t = CF41.tPt41 2 ∨ t = CF41.tPt41 3) ∧
      (∀ Q R : CF800.Tr800, CF41.OnC41 R → R.b ≠ 0 → CF800.XE800 Q (CF41.dbl41 R) →
        (∃ r : Int, Q.a = r ^ 2) ∧ ∃ s : Int, Q.a - 41 * Q.d ^ 2 = s ^ 2) ∧
      (∀ j k : Nat, j < 4 → k < 4 → ∀ R : CF800.Tr800, CF41.OnC41 R → R.b ≠ 0 →
        ¬ CF800.XE800 (CF41.cls41 j k) (CF41.dbl41 R))) ∧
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
    R.Le (R.ofQ (invSucc 0)) (LamTwo'' 40 c41 c41_bd oneB).re ∧
    Eqv (Lam41 c41 c41_bd oneB) (ofR (R.ofQ 0)) :=
  ⟨by decide, by decide, CF41.algebraic41, L_W41_cont', Lam41_LamTwo c41 c41_bd, Lam41_hasDeriv c41 c41_bd 2,
    LamTwo'_hasDeriv 40 c41 c41_bd 2, oneB_ball2', LamTwo'_one 40 c41 c41_bd, Lam41''_one_pos, Lam41_one_zero41⟩

end TDLean.Millennium.BSD.MCx
