/-
  TDLean.Millennium.BSDp5E421b -- **BSD rank 1 for `E₄₂₁ : y² = x³ − 177241x`: `Re Λ₄₂₁′(1) ≥ 100`**
  (choice-free `L'(E₄₂₁, 1) ≠ 0`).

  The near-exact generic certificate `BSDp5Gen4.LamPD_one_ge4` at `p = 421` (`q = 420`), head `n ≤ 2576`:
  * `r = 379/380 ≥ e^{−1.1106/421}` (`hG421`), `e₀ = 0.99736 ≤ e^{−λ₀}` (`he0421`), `ε = 1/100000`;
  * the tables `U421`, `L421` (`m ≤ 2575`, denominators `10¹²`) with `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`BSDp5Gen4.Tabs`, in `BSDp5E421b0`, 52 `decide +kernel` blocks of local checks);
  * every term with `aₙ ≠ 0` (`tb421`, `BSDp5E421a`) bounded through `ιₘ T(±ε)`, the tail as in `BSDp5Gen1`:
    `Cc4 ≈ 64.49 ≥ 50` (`Cc421_ge`, 6 checkpoints through `BSDp5Gen5`), so **`LamPD421_one_ge`**: `Re Λ₄₂₁′(1) ≥ 100`;
  * **`LamPD421_cert`**: the certificate `Re Λ₄₂₁′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen5
import TDLean.Millennium.BSDp5E421b0
import TDLean.Millennium.BSDp5E421a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- Checkpoints `Xᵢ ≤ Lw4 … Nᵢ` (`Nᵢ = 429, 858, 1288, 1717, 2146, 2575`; numerators over `10¹²`), for
  `BSDp5Gen5.Lw4_ge_step`. -/
def X0_421 : Q := ⟨778872041801919, 1000000000000, by decide⟩
def X1_421 : Q := ⟨784925112235512, 1000000000000, by decide⟩
def X2_421 : Q := ⟨779433542129145, 1000000000000, by decide⟩
def X3_421 : Q := ⟨779535019871006, 1000000000000, by decide⟩
def X4_421 : Q := ⟨779444336853944, 1000000000000, by decide⟩
def X5_421 : Q := ⟨779431124771252, 1000000000000, by decide⟩

set_option maxRecDepth 100000 in
theorem lw0_421 : Q.Le X0_421 (Lw4 420 U421 L421 tb421 429) := by unfold X0_421; decide +kernel

set_option maxRecDepth 100000 in
theorem lwF1_421 : Q.Le X1_421 (LwF 420 U421 L421 tb421 X0_421 429 429) := by
  unfold X1_421 X0_421; decide +kernel

theorem lw1_421 : Q.Le X1_421 (Lw4 420 U421 L421 tb421 858) :=
  Lw4_ge_step 420 (N := 429) (k := 429) lw0_421 lwF1_421

set_option maxRecDepth 100000 in
theorem lwF2_421 : Q.Le X2_421 (LwF 420 U421 L421 tb421 X1_421 858 430) := by
  unfold X2_421 X1_421; decide +kernel

theorem lw2_421 : Q.Le X2_421 (Lw4 420 U421 L421 tb421 1288) :=
  Lw4_ge_step 420 (N := 858) (k := 430) lw1_421 lwF2_421

set_option maxRecDepth 100000 in
theorem lwF3_421 : Q.Le X3_421 (LwF 420 U421 L421 tb421 X2_421 1288 429) := by
  unfold X3_421 X2_421; decide +kernel

theorem lw3_421 : Q.Le X3_421 (Lw4 420 U421 L421 tb421 1717) :=
  Lw4_ge_step 420 (N := 1288) (k := 429) lw2_421 lwF3_421

set_option maxRecDepth 100000 in
theorem lwF4_421 : Q.Le X4_421 (LwF 420 U421 L421 tb421 X3_421 1717 429) := by
  unfold X4_421 X3_421; decide +kernel

theorem lw4_421 : Q.Le X4_421 (Lw4 420 U421 L421 tb421 2146) :=
  Lw4_ge_step 420 (N := 1717) (k := 429) lw3_421 lwF4_421

set_option maxRecDepth 100000 in
theorem lwF5_421 : Q.Le X5_421 (LwF 420 U421 L421 tb421 X4_421 2146 429) := by
  unfold X5_421 X4_421; decide +kernel

theorem lw5_421 : Q.Le X5_421 (Lw4 420 U421 L421 tb421 2575) :=
  Lw4_ge_step 420 (N := 2146) (k := 429) lw4_421 lwF5_421

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ 50` (`Cc4 ≈ 64.49`, checked in 6 pieces). -/
theorem Cc421_ge : Q.Le (mq 50) (Cc4 420 379 0 U421 L421 tb421 2575) :=
  Cc4_of_Lw 420 lw5_421 (by unfold X5_421; decide +kernel)

theorem cP421_one : cP 421 1 = 1 := by rw [cP_eqG 421 (by decide)]; decide +kernel

theorem rootNP421 : rootNP 421 = -1 := by decide +kernel

/-- **`Re Λ₄₂₁′(1) ≥ 100`** for `y² = x³ − 177241x`. -/
theorem LamPD421_one_ge :
    R.Le (R.ofQ (mq 50 + mq 50)) (LamPD 421 (rootNP 421) (cP 421) (cP_bd (by decide)) oneB).re := by
  rw [rootNP421]
  exact LamPD_one_ge4 420 (cP 421) (cP_bd (by decide)) hG421 he0421 (by unfold e0421; decide) tabs421 tb421
    cP421_one 2575 (Nat.le_refl _) (fun n h2 hn => hlow421 n h2 (by omega)) (cP_bd (by decide)) (by decide)
    Cc421_ge

/-- **The certificate `Re Λ₄₂₁′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD421_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 421 (rootNP 421) (cP 421) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD421_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc421_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc421_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD421_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD421_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD421_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD421_cert
