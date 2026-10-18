/-
  TDLean.Constructive.CxPrimorial -- **the primorial and Nicolas's criterion**.

  * `Cx.primorial N = ∏_{p ≤ N} p`, with **`log N# = θ(N)`** (`Cx.theta_primorial`); so the
    Chebyshev bound reads `log N# ≤ 4N` (`Cx.primorial_log_le`) and the prime number theorem
    (`Cx.pnt_theta`) reads `log N# ~ N`.
  * `Cx.eprod N = ∏_{p ≤ N} p/(p−1) = N#/φ(N#)`, an exact rational number.
  * **`Cx.Nicolas`**: `N#/φ(N#) > e^γ log log N# = e^γ log θ(N)` for every `N ≥ 2`.
    Nicolas (1983): this is equivalent to RH. (`log` is clamped below at `0`; that only touches
    `N = 2`, where the inequality is trivial.)

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLog

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The primorial** `N# = ∏_{p ≤ N} p`. -/
def primorial (N : Nat) : Nat := prodP 0 N

example : primorial 10 = 210 := by decide

/-- **`log N# = θ(N)`.** -/
theorem theta_primorial (N : Nat) : R.Eqv (R.theta N) (R.lg (primorial N)) := by
  have h := R.theta_shift 0 N
  rw [Nat.zero_add] at h
  exact R.eqv_trans h (RE.eqv [R.lg (prodP 0 N)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
    fun v => by qr2)

/-- **The primorial is at most exponential**: `log N# ≤ 4N`. -/
theorem primorial_log_le (N : Nat) : R.Le (R.lg (primorial N)) (R.ofQ (mq (4 * N))) :=
  R.le_of_eqv_of_le (R.eqv_symm (theta_primorial N)) (R.chebyshev N)

/-- **`N#/φ(N#) = ∏_{p ≤ N} p/(p−1)`**, exactly. -/
def eprod : Nat → Q
  | 0 => 1
  | N + 1 => eprod N * cond (isPrimeB (N + 1)) (mq (N + 1) * invSucc (N - 1)) 1

example : Q.Eqv (eprod 6) (mq 15 * invSucc 3) := by decide

/-- **Nicolas's criterion**: `N#/φ(N#) > e^γ log θ(N)` for every `N ≥ 2` (strict, with a
  rational margin). -/
def Nicolas : Prop :=
  ∀ N, 2 ≤ N → ∃ m, R.Le (R.exp eulerGamma.re * R.logC 0 (R.theta N) + R.ofQ (invSucc m))
    (R.ofQ (eprod N))

end Cx

end TDLean.Constructive
