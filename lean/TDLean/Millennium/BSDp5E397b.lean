/-
  TDLean.Millennium.BSDp5E397b -- **BSD rank 1 for `E₃₉₇ : y² = x³ − 157609x`: `Re Λ₃₉₇′(1) ≥ 100`**
  (choice-free `L'(E₃₉₇, 1) ≠ 0`).

  The near-exact generic certificate `BSDp5Gen4.LamPD_one_ge4` at `p = 397` (`q = 396`), head `n ≤ 2576`:
  * `r = 357/358 ≥ e^{−1.1106/397}` (`hG397`), `e₀ = 0.9972 ≤ e^{−λ₀}` (`he0397`), `ε = 1/100000`;
  * the tables `U397`, `L397` (`m ≤ 2575`, denominators `10¹²`) with `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`BSDp5Gen4.Tabs`, in `BSDp5E397b0`, 52 `decide +kernel` blocks of local checks);
  * every term with `aₙ ≠ 0` (`tb397`, `BSDp5E397a`) bounded through `ιₘ T(±ε)`, the tail as in `BSDp5Gen1`:
    `Cc4 ≈ 84.14 ≥ 50` (`Cc397_ge`, 6 checkpoints through `BSDp5Gen5`), so **`LamPD397_one_ge`**: `Re Λ₃₉₇′(1) ≥ 100`;
  * **`LamPD397_cert`**: the certificate `Re Λ₃₉₇′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen5
import TDLean.Millennium.BSDp5E397b0
import TDLean.Millennium.BSDp5E397a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- Checkpoints `Xᵢ ≤ Lw4 … Nᵢ` (`Nᵢ = 429, 858, 1288, 1717, 2146, 2575`; numerators over `10¹²`), for
  `BSDp5Gen5.Lw4_ge_step`. -/
def X0_397 : Q := ⟨484726469974909, 1000000000000, by decide⟩
def X1_397 : Q := ⟨502196548547297, 1000000000000, by decide⟩
def X2_397 : Q := ⟨502102778713296, 1000000000000, by decide⟩
def X3_397 : Q := ⟨502273598248242, 1000000000000, by decide⟩
def X4_397 : Q := ⟨502359031842426, 1000000000000, by decide⟩
def X5_397 : Q := ⟨502354893418116, 1000000000000, by decide⟩

set_option maxRecDepth 100000 in
theorem lw0_397 : Q.Le X0_397 (Lw4 396 U397 L397 tb397 429) := by unfold X0_397; decide +kernel

set_option maxRecDepth 100000 in
theorem lwF1_397 : Q.Le X1_397 (LwF 396 U397 L397 tb397 X0_397 429 429) := by
  unfold X1_397 X0_397; decide +kernel

theorem lw1_397 : Q.Le X1_397 (Lw4 396 U397 L397 tb397 858) :=
  Lw4_ge_step 396 (N := 429) (k := 429) lw0_397 lwF1_397

set_option maxRecDepth 100000 in
theorem lwF2_397 : Q.Le X2_397 (LwF 396 U397 L397 tb397 X1_397 858 430) := by
  unfold X2_397 X1_397; decide +kernel

theorem lw2_397 : Q.Le X2_397 (Lw4 396 U397 L397 tb397 1288) :=
  Lw4_ge_step 396 (N := 858) (k := 430) lw1_397 lwF2_397

set_option maxRecDepth 100000 in
theorem lwF3_397 : Q.Le X3_397 (LwF 396 U397 L397 tb397 X2_397 1288 429) := by
  unfold X3_397 X2_397; decide +kernel

theorem lw3_397 : Q.Le X3_397 (Lw4 396 U397 L397 tb397 1717) :=
  Lw4_ge_step 396 (N := 1288) (k := 429) lw2_397 lwF3_397

set_option maxRecDepth 100000 in
theorem lwF4_397 : Q.Le X4_397 (LwF 396 U397 L397 tb397 X3_397 1717 429) := by
  unfold X4_397 X3_397; decide +kernel

theorem lw4_397 : Q.Le X4_397 (Lw4 396 U397 L397 tb397 2146) :=
  Lw4_ge_step 396 (N := 1717) (k := 429) lw3_397 lwF4_397

set_option maxRecDepth 100000 in
theorem lwF5_397 : Q.Le X5_397 (LwF 396 U397 L397 tb397 X4_397 2146 429) := by
  unfold X5_397 X4_397; decide +kernel

theorem lw5_397 : Q.Le X5_397 (Lw4 396 U397 L397 tb397 2575) :=
  Lw4_ge_step 396 (N := 2146) (k := 429) lw4_397 lwF5_397

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ 50` (`Cc4 ≈ 84.14`, checked in 6 pieces). -/
theorem Cc397_ge : Q.Le (mq 50) (Cc4 396 357 0 U397 L397 tb397 2575) :=
  Cc4_of_Lw 396 lw5_397 (by unfold X5_397; decide +kernel)

theorem cP397_one : cP 397 1 = 1 := by rw [cP_eqG 397 (by decide)]; decide +kernel

theorem rootNP397 : rootNP 397 = -1 := by decide +kernel

/-- **`Re Λ₃₉₇′(1) ≥ 100`** for `y² = x³ − 157609x`. -/
theorem LamPD397_one_ge :
    R.Le (R.ofQ (mq 50 + mq 50)) (LamPD 397 (rootNP 397) (cP 397) (cP_bd (by decide)) oneB).re := by
  rw [rootNP397]
  exact LamPD_one_ge4 396 (cP 397) (cP_bd (by decide)) hG397 he0397 (by unfold e0397; decide) tabs397 tb397
    cP397_one 2575 (Nat.le_refl _) (fun n h2 hn => hlow397 n h2 (by omega)) (cP_bd (by decide)) (by decide)
    Cc397_ge

/-- **The certificate `Re Λ₃₉₇′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD397_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 397 (rootNP 397) (cP 397) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD397_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc397_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc397_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD397_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD397_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD397_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD397_cert
