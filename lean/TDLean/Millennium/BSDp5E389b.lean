/-
  TDLean.Millennium.BSDp5E389b -- **BSD rank 1 for `E₃₈₉ : y² = x³ − 151321x`: `Re Λ₃₈₉′(1) ≥ 100`**
  (choice-free `L'(E₃₈₉, 1) ≠ 0`).

  The near-exact generic certificate `BSDp5Gen4.LamPD_one_ge4` at `p = 389` (`q = 388`), head `n ≤ 2126`:
  * `r = 350/351 ≥ e^{−1.1106/389}` (`hG389`), `e₀ = 0.99714 ≤ e^{−λ₀}` (`he0389`), `ε = 1/100000`;
  * the tables `U389`, `L389` (`m ≤ 2125`, denominators `10¹²`) with `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`BSDp5Gen4.Tabs`, in `BSDp5E389b0`, 44 `decide +kernel` blocks of local checks);
  * every term with `aₙ ≠ 0` (`tb389`, `BSDp5E389a`) bounded through `ιₘ T(±ε)`, the tail as in `BSDp5Gen1`:
    `Cc4 ≈ 103.69 ≥ 50` (`Cc389_ge`, 4 checkpoints through `BSDp5Gen5`), so **`LamPD389_one_ge`**: `Re Λ₃₈₉′(1) ≥ 100`;
  * **`LamPD389_cert`**: the certificate `Re Λ₃₈₉′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen5
import TDLean.Millennium.BSDp5E389b0
import TDLean.Millennium.BSDp5E389a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- Checkpoints `Xᵢ ≤ Lw4 … Nᵢ` (`Nᵢ = 531, 1062, 1594, 2125`; numerators over `10¹²`), for
  `BSDp5Gen5.Lw4_ge_step`. -/
def X0_389 : Q := ⟨1341772910239468, 1000000000000, by decide⟩
def X1_389 : Q := ⟨1359517834845359, 1000000000000, by decide⟩
def X2_389 : Q := ⟨1359823714166854, 1000000000000, by decide⟩
def X3_389 : Q := ⟨1359831403104431, 1000000000000, by decide⟩

set_option maxRecDepth 100000 in
theorem lw0_389 : Q.Le X0_389 (Lw4 388 U389 L389 tb389 531) := by unfold X0_389; decide +kernel

set_option maxRecDepth 100000 in
theorem lwF1_389 : Q.Le X1_389 (LwF 388 U389 L389 tb389 X0_389 531 531) := by
  unfold X1_389 X0_389; decide +kernel

theorem lw1_389 : Q.Le X1_389 (Lw4 388 U389 L389 tb389 1062) :=
  Lw4_ge_step 388 (N := 531) (k := 531) lw0_389 lwF1_389

set_option maxRecDepth 100000 in
theorem lwF2_389 : Q.Le X2_389 (LwF 388 U389 L389 tb389 X1_389 1062 532) := by
  unfold X2_389 X1_389; decide +kernel

theorem lw2_389 : Q.Le X2_389 (Lw4 388 U389 L389 tb389 1594) :=
  Lw4_ge_step 388 (N := 1062) (k := 532) lw1_389 lwF2_389

set_option maxRecDepth 100000 in
theorem lwF3_389 : Q.Le X3_389 (LwF 388 U389 L389 tb389 X2_389 1594 531) := by
  unfold X3_389 X2_389; decide +kernel

theorem lw3_389 : Q.Le X3_389 (Lw4 388 U389 L389 tb389 2125) :=
  Lw4_ge_step 388 (N := 1594) (k := 531) lw2_389 lwF3_389

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ 50` (`Cc4 ≈ 103.69`, checked in 4 pieces). -/
theorem Cc389_ge : Q.Le (mq 50) (Cc4 388 350 0 U389 L389 tb389 2125) :=
  Cc4_of_Lw 388 lw3_389 (by unfold X3_389; decide +kernel)

theorem cP389_one : cP 389 1 = 1 := by rw [cP_eqG 389 (by decide)]; decide +kernel

theorem rootNP389 : rootNP 389 = -1 := by decide +kernel

/-- **`Re Λ₃₈₉′(1) ≥ 100`** for `y² = x³ − 151321x`. -/
theorem LamPD389_one_ge :
    R.Le (R.ofQ (mq 50 + mq 50)) (LamPD 389 (rootNP 389) (cP 389) (cP_bd (by decide)) oneB).re := by
  rw [rootNP389]
  exact LamPD_one_ge4 388 (cP 389) (cP_bd (by decide)) hG389 he0389 (by unfold e0389; decide) tabs389 tb389
    cP389_one 2125 (Nat.le_refl _) (fun n h2 hn => hlow389 n h2 (by omega)) (cP_bd (by decide)) (by decide)
    Cc389_ge

/-- **The certificate `Re Λ₃₈₉′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD389_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 389 (rootNP 389) (cP 389) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD389_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc389_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc389_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD389_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD389_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD389_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD389_cert
