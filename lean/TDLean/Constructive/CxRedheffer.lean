/-
  TDLean.Constructive.CxRedheffer -- **W761: the Riemann hypothesis as a growth bound on one determinant**.

  `TDLean.Factor.Pure.redheffer_det` (no axioms): the determinant of the `N × N` Redheffer matrix
  (`R(i, j) = 1` when `j = 1` or `i ∣ j`, else `0`) is the Mertens function `M(N)`.  Here that identity is
  carried to the integers and to the statements of this tower.

  * `Cx.redh N`: the determinant as an integer; **`Cx.redh_eq`**: `redh (n+1) = M(n+1)`.
  * **`Cx.redheffer_sqrt`**: the unconditional bound `|det R_X| ≤ X (48 K_E W + 1)/2^r` of `Cx.mertens_sqrt`
    (prime number theorem strength, `O(X e^{−c√log X})`).
  * `Cx.RedhefferHalf`: `det R_N = O(N^{1/2+ε})` for every `ε > 0`.  **Open.**
  * **`Cx.rh_iff_redheffer`**: `RiemannHypothesis ⇔ RedhefferHalf`.
  * `Cx.redheffer_exponent_ge_half`: no bound `O(N^{σ₀})` with `σ₀ < 1/2`.

  What this is and is not: a reformulation.  The equivalence is classical (Redheffer 1977, with Littlewood's
  `RH ⇔ M(x) = O(x^{1/2+ε})`); nothing here bounds the determinant beyond what was already proved for `M`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUniform
import TDLean.Constructive.CxUMu
import TDLean.Factor.PureBridgeCore
import TDLean.Factor.PureRedheffer

namespace TDLean.Constructive

open Q

namespace Cx

/-- The determinant of the `N × N` Redheffer matrix, as an integer. -/
def redh (N : Nat) : Int :=
  TDLean.Factor.PureBridge.toInt (TDLean.Factor.Pure.detN N TDLean.Factor.Pure.Rmat)

/-- **Redheffer's identity over the integers**: `det R_{n+1} = M(n+1)`. -/
theorem redh_eq (n : Nat) : redh (n + 1) = TDLean.Factor.mertens (n + 1) := by
  have h := TDLean.Factor.Pure.redheffer_det (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  rw [TDLean.Factor.PureBridge.mertens_eq]
  unfold redh TDLean.Factor.PureBridge.toInt
  omega

/-- **The unconditional bound for the determinant**: `|det R_X| ≤ X (48 K_E W + 1)/2^r`, `X = B + H + 1`
(the bound `Cx.mertens_sqrt` for `M`). -/
theorem redheffer_sqrt {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKdU uP0 * (m + 1) ^ 2) ≤ B + 1) :
    R.Le (R.abs (R.ofQ (ofInt (redh (B + (h + 1) + 1)))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKEU uP0 * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 3) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) := by
  rw [redh_eq]
  exact mertens_sqrt hm hr hHX hXH hB

/-- **A bound on the Redheffer determinant**: `|det R_{n+1}| ≤ C (n+1)^{σ₀}`. -/
def RedhefferBound (σ0 : R) (C : Nat) : Prop :=
  ∀ n, R.Le (norm (cxInt (redh (n + 1)))) (R.ofQ (mq C) * R.rpowNeg (-σ0) n)

theorem redhefferBound_iff (σ0 : R) (C : Nat) : RedhefferBound σ0 C ↔ MertensBound σ0 C :=
  ⟨fun h n => by have h' := h n; rw [redh_eq] at h'; exact h',
   fun h n => by rw [redh_eq]; exact h n⟩

/-- **`det R_N = O(N^{1/2+ε})` for every `ε > 0`.**  **Open**; equivalent to the Riemann hypothesis
(`Cx.rh_iff_redheffer`). -/
def RedhefferHalf : Prop := ∀ m : Nat, ∃ C : Nat, RedhefferBound (R.ofQ (invSucc 1 + invSucc m)) C

theorem redhefferHalf_iff : RedhefferHalf ↔ MertensHalf :=
  ⟨fun h m => (h m).imp fun C hC => (redhefferBound_iff _ C).mp hC,
   fun h m => (h m).imp fun C hC => (redhefferBound_iff _ C).mpr hC⟩

/-- **RH ⇔ the Redheffer determinant is `O(N^{1/2+ε})`.**  A reformulation, not a bound. -/
theorem rh_iff_redheffer : RiemannHypothesis ↔ RedhefferHalf :=
  rh_iff_mertensHalf.trans redhefferHalf_iff.symm

/-- **The exponent `1/2` cannot be lowered**: no bound `det R_N = O(N^{σ₀})` with `σ₀ + 1/(L+1) ≤ 1/2`. -/
theorem redheffer_exponent_ge_half {σ0 : R} {C L : Nat} (hM : RedhefferBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    (hσ : R.Le (σ0 + R.ofQ (invSucc L)) (R.ofQ (invSucc 1))) : False :=
  mertens_exponent_ge_half ((redhefferBound_iff σ0 C).mp hM) h0 hσ

end Cx

end TDLean.Constructive
