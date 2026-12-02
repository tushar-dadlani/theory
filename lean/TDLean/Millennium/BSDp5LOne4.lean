/-
  TDLean.Millennium.BSDp5LOne4 -- **BSD rank 1 for `E₁₃ : y² = x³ − 169x`: `Re Λ₁₃′(1) ≥ 16`**
  (choice-free `L'(E₁₃, 1) ≠ 0`, part 4).

  For the curve's own coefficients `cP 13 n = χ₁₃(n) aₙ(y² = x³ − x) = aₙ(E₁₃)` (`BSDpThetaQ3`):
  * `cP 13 n = χ₁₃(n) · thetaCoeff n` (`cP13_eq`), and `thetaCoeff n = 0` unless `n ≡ 1 (mod 4)`
    (`thetaCoeff_mod4_13`); the eighteen `n ≡ 1 (mod 4)`, `5 ≤ n ≤ 73`, one `decide +kernel` each, so
    **`hneg13`**: `cP 13 n ≥ −tN13 n` for `2 ≤ n ≤ 73`, and `cP13_one : cP 13 1 = 1`;
  * `rootNP 13 = −1` (`13 ≡ 5 mod 8`);
  * **`LamPD13_one_ge`**: `Re Λ₁₃′(1) ≥ 16` for `Λ₁₃ = LamP 13 (rootNP 13) (cP 13)` (`LamPD_one_ge13`), and
    **`LamPD13_cert`**: the certificate `Re Λ₁₃′(1) ≥ 1/(0+1)` that `BridgeBSDp5Final.BSD_E13_of_deriv` takes.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5LOne3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-! ## The coefficients of `E₁₃` -/

theorem cP13_eq {n : Nat} (hn : 0 < n) : cP 13 n = chiP 13 (n % 13) * CF.thetaCoeff n := by
  unfold cP
  rw [CF.aN_W32_eq _ hn]

theorem thetaCoeff_mod4_13 {n : Nat} (hn : n % 4 ≠ 1) : CF.thetaCoeff n = 0 := by
  unfold CF.thetaCoeff
  rw [tcS_zero' _ (fun i => tcS_zero' _ (fun j => tcTerm_zero hn _ _) _) _]

theorem cP13_one : cP 13 1 = 1 := by
  rw [cP13_eq (by decide)]; decide +kernel

/-- The claim `cP 13 n ≥ −tN13 n` in computable form. -/
abbrev cv13 (n : Nat) : Prop := -((tN13 n : Nat) : Int) ≤ chiP 13 (n % 13) * CF.thetaCoeff n

set_option maxRecDepth 100000 in
theorem cv13_5 : cv13 5 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_9 : cv13 9 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_13 : cv13 13 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_17 : cv13 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_21 : cv13 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_25 : cv13 25 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_29 : cv13 29 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_33 : cv13 33 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_37 : cv13 37 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_41 : cv13 41 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_45 : cv13 45 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_49 : cv13 49 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_53 : cv13 53 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_57 : cv13 57 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_61 : cv13 61 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_65 : cv13 65 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_69 : cv13 69 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cv13_73 : cv13 73 := by decide +kernel

theorem cv13_k : ∀ k, 1 ≤ k → k ≤ 18 → cv13 (4 * k + 1)
  | 0, h, _ => absurd h (by decide)
  | 1, _, _ => cv13_5
  | 2, _, _ => cv13_9
  | 3, _, _ => cv13_13
  | 4, _, _ => cv13_17
  | 5, _, _ => cv13_21
  | 6, _, _ => cv13_25
  | 7, _, _ => cv13_29
  | 8, _, _ => cv13_33
  | 9, _, _ => cv13_37
  | 10, _, _ => cv13_41
  | 11, _, _ => cv13_45
  | 12, _, _ => cv13_49
  | 13, _, _ => cv13_53
  | 14, _, _ => cv13_57
  | 15, _, _ => cv13_61
  | 16, _, _ => cv13_65
  | 17, _, _ => cv13_69
  | 18, _, _ => cv13_73
  | k + 19, _, h => absurd h (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 18 < 19) (Nat.le_add_left 19 k)))

/-- **`cP 13 n ≥ −tN13 n`** for `2 ≤ n ≤ 73`. -/
theorem hneg13 : ∀ n, 2 ≤ n → n ≤ 73 → -((tN13 n : Nat) : Int) ≤ cP 13 n := by
  intro n h2 h73
  rw [cP13_eq (by omega)]
  by_cases h4 : n % 4 = 1
  · have e : n = 4 * (n / 4) + 1 := by omega
    have k1 : 1 ≤ n / 4 := by omega
    have k18 : n / 4 ≤ 18 := by omega
    generalize n / 4 = k at e k1 k18
    subst e
    exact cv13_k k k1 k18
  · rw [thetaCoeff_mod4_13 h4, Int.mul_zero]
    exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

theorem rootNP13 : rootNP 13 = -1 := by decide +kernel

/-- **`Re Λ₁₃′(1) ≥ 16`** for `y² = x³ − 169x`. -/
theorem LamPD13_one_ge : R.Le (R.ofQ (mq 16)) (LamPD 13 (rootNP 13) (cP 13) (cP_bd (by decide)) oneB).re := by
  rw [rootNP13]
  exact LamPD_one_ge13 (cP 13) (cP_bd (by decide)) cP13_one hneg13 (cP_bd (by decide))

/-- **The certificate `Re Λ₁₃′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD13_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 13 (rootNP 13) (cP 13) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD13_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hneg13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hneg13

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD13_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD13_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD13_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD13_cert
