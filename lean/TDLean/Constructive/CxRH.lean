/-
  TDLean.Constructive.CxRH -- **the Riemann hypothesis and Robin's inequality, stated**.

  * `Cx.zeta1 s = (s−1)ζ(s) = 1 + (s−1)η(s)` on `Re s > 0`, with no pole (`Cx.zeta1_eq`).
  * **`Cx.RiemannHypothesis`** in the constructive (apartness) form: if `Re s` is apart from
    `1/2` (with a rate) then `(s−1)ζ(s)` is apart from `0`. Classically this is RH; constructively
    it is the form that carries information.
  * **`Cx.Robin`**: `σ(n) < e^γ n log log n` for `n ≥ 5041`, with `σ(n) = Σ_{d ∣ n} d`
    (`Cx.sigma`). Robin (1984): this is equivalent to RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPNTPi

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`(s−1) ζ(s) = 1 + (s−1) η(s)`**, defined on `Re s > 0` including `s = 1`. -/
def zeta1 (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS

theorem z1_alg (w I E : Cx) (h : Eqv (w * I) (ofR (R.ofQ 1))) :
    Eqv (w * (I + E)) (ofR (R.ofQ 1) + w * E) :=
  eqv_trans (dst_alg _ _ _) (add_respects h (eqv_refl _))

/-- **`zeta1 = (s−1) ζ(s)`** away from `s = 1`. -/
theorem zeta1_eq {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) :
    Eqv ((s + -ofR (R.ofQ 1)) * zetaC j S s hs hS a) (zeta1 j S s hs hS) :=
  z1_alg _ _ _ (mul_inv _ a)

/-- **The Riemann hypothesis** (constructive form): on `Re s > 0`, if `Re s` is apart from
  `1/2` then `(s−1) ζ(s)` is apart from `0`. -/
def RiemannHypothesis : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
      ∃ k, R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S s hs hS))

/-! ## Robin's inequality -/

/-- `Σ_{d ≤ D, d ∣ n} d`. -/
def sigmaUpTo (n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => sigmaUpTo n d + if n % (d + 1) = 0 then d + 1 else 0

/-- **`σ(n)`, the sum of the divisors of `n`.** -/
def sigma (n : Nat) : Nat := sigmaUpTo n n

example : sigma 6 = 12 := by decide
example : sigma 12 = 28 := by decide

/-- **Robin's inequality**: `σ(n) < e^γ n log log n` for every `n ≥ 5041` (strict, with a
  rational margin). -/
def Robin : Prop :=
  ∀ n, 5041 ≤ n → ∃ m, R.Le (R.ofQ (mq (sigma n)) + R.ofQ (invSucc m))
    (R.exp eulerGamma.re * R.ofQ (mq n) * R.logC 0 (R.lnat (n - 1)))

end Cx

end TDLean.Constructive
