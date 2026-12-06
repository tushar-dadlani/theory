/-
  TDLean.Millennium.BSDp5E461b -- **BSD rank 1 for `E₄₆₁ : y² = x³ − 212521x`: `Re Λ₄₆₁′(1) ≥ 100`**
  (choice-free `L'(E₄₆₁, 1) ≠ 0`).

  The near-exact generic certificate `BSDp5Gen4.LamPD_one_ge4` at `p = 461` (`q = 460`), head `n ≤ 2676`:
  * `r = 415/416 ≥ e^{−1.1106/461}` (`hG461`), `e₀ = 0.99759 ≤ e^{−λ₀}` (`he0461`), `ε = 1/100000`;
  * the tables `U461`, `L461` (`m ≤ 2675`, denominators `10¹²`) with `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`BSDp5Gen4.Tabs`, in `BSDp5E461b0`, `BSDp5E461b1`, 54 `decide +kernel` blocks of local checks);
  * every term with `aₙ ≠ 0` (`tb461`, `BSDp5E461a`) bounded through `ιₘ T(±ε)`, the tail as in `BSDp5Gen1`:
    `Cc4 ≈ 67.74 ≥ 50` (`Cc461_ge`, 6 checkpoints through `BSDp5Gen5`), so **`LamPD461_one_ge`**: `Re Λ₄₆₁′(1) ≥ 100`;
  * **`LamPD461_cert`**: the certificate `Re Λ₄₆₁′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen5
import TDLean.Millennium.BSDp5E461b1
import TDLean.Millennium.BSDp5E461a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- Checkpoints `Xᵢ ≤ Lw4 … Nᵢ` (`Nᵢ = 446, 892, 1338, 1783, 2229, 2675`; numerators over `10¹²`), for
  `BSDp5Gen5.Lw4_ge_step`. -/
def X0_461 : Q := ⟨1283011150827901, 1000000000000, by decide⟩
def X1_461 : Q := ⟨1283154925810613, 1000000000000, by decide⟩
def X2_461 : Q := ⟨1281656216873747, 1000000000000, by decide⟩
def X3_461 : Q := ⟨1281296871032349, 1000000000000, by decide⟩
def X4_461 : Q := ⟨1281187062680708, 1000000000000, by decide⟩
def X5_461 : Q := ⟨1281104963816698, 1000000000000, by decide⟩

set_option maxRecDepth 100000 in
theorem lw0_461 : Q.Le X0_461 (Lw4 460 U461 L461 tb461 446) := by unfold X0_461; decide +kernel

set_option maxRecDepth 100000 in
theorem lwF1_461 : Q.Le X1_461 (LwF 460 U461 L461 tb461 X0_461 446 446) := by
  unfold X1_461 X0_461; decide +kernel

theorem lw1_461 : Q.Le X1_461 (Lw4 460 U461 L461 tb461 892) :=
  Lw4_ge_step 460 (N := 446) (k := 446) lw0_461 lwF1_461

set_option maxRecDepth 100000 in
theorem lwF2_461 : Q.Le X2_461 (LwF 460 U461 L461 tb461 X1_461 892 446) := by
  unfold X2_461 X1_461; decide +kernel

theorem lw2_461 : Q.Le X2_461 (Lw4 460 U461 L461 tb461 1338) :=
  Lw4_ge_step 460 (N := 892) (k := 446) lw1_461 lwF2_461

set_option maxRecDepth 100000 in
theorem lwF3_461 : Q.Le X3_461 (LwF 460 U461 L461 tb461 X2_461 1338 445) := by
  unfold X3_461 X2_461; decide +kernel

theorem lw3_461 : Q.Le X3_461 (Lw4 460 U461 L461 tb461 1783) :=
  Lw4_ge_step 460 (N := 1338) (k := 445) lw2_461 lwF3_461

set_option maxRecDepth 100000 in
theorem lwF4_461 : Q.Le X4_461 (LwF 460 U461 L461 tb461 X3_461 1783 446) := by
  unfold X4_461 X3_461; decide +kernel

theorem lw4_461 : Q.Le X4_461 (Lw4 460 U461 L461 tb461 2229) :=
  Lw4_ge_step 460 (N := 1783) (k := 446) lw3_461 lwF4_461

set_option maxRecDepth 100000 in
theorem lwF5_461 : Q.Le X5_461 (LwF 460 U461 L461 tb461 X4_461 2229 446) := by
  unfold X5_461 X4_461; decide +kernel

theorem lw5_461 : Q.Le X5_461 (Lw4 460 U461 L461 tb461 2675) :=
  Lw4_ge_step 460 (N := 2229) (k := 446) lw4_461 lwF5_461

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ 50` (`Cc4 ≈ 67.74`, checked in 6 pieces). -/
theorem Cc461_ge : Q.Le (mq 50) (Cc4 460 415 0 U461 L461 tb461 2675) :=
  Cc4_of_Lw 460 lw5_461 (by unfold X5_461; decide +kernel)

theorem cP461_one : cP 461 1 = 1 := by rw [cP_eqG 461 (by decide)]; decide +kernel

theorem rootNP461 : rootNP 461 = -1 := by decide +kernel

/-- **`Re Λ₄₆₁′(1) ≥ 100`** for `y² = x³ − 212521x`. -/
theorem LamPD461_one_ge :
    R.Le (R.ofQ (mq 50 + mq 50)) (LamPD 461 (rootNP 461) (cP 461) (cP_bd (by decide)) oneB).re := by
  rw [rootNP461]
  exact LamPD_one_ge4 460 (cP 461) (cP_bd (by decide)) hG461 he0461 (by unfold e0461; decide) tabs461 tb461
    cP461_one 2675 (Nat.le_refl _) (fun n h2 hn => hlow461 n h2 (by omega)) (cP_bd (by decide)) (by decide)
    Cc461_ge

/-- **The certificate `Re Λ₄₆₁′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD461_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 461 (rootNP 461) (cP 461) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD461_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc461_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc461_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD461_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD461_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD461_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD461_cert
