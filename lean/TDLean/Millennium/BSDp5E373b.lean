/-
  TDLean.Millennium.BSDp5E373b -- **BSD rank 1 for `E₃₇₃ : y² = x³ − 139129x`: `Re Λ₃₇₃′(1) ≥ 100`**
  (choice-free `L'(E₃₇₃, 1) ≠ 0`).

  The near-exact generic certificate `BSDp5Gen4.LamPD_one_ge4` at `p = 373` (`q = 372`), head `n ≤ 1901`:
  * `r = 336/337 ≥ e^{−1.1106/373}` (`hG373`), `e₀ = 0.99702 ≤ e^{−λ₀}` (`he0373`), `ε = 1/100000`;
  * the tables `U373`, `L373` (`m ≤ 1900`, denominators `10¹²`) with `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`BSDp5Gen4.Tabs`, in `BSDp5E373b0`, 38 `decide +kernel` blocks of local checks);
  * every term with `aₙ ≠ 0` (`tb373`, `BSDp5E373a`) bounded through `ιₘ T(±ε)`, the tail as in `BSDp5Gen1`:
    `Cc4 ≈ 132.85 ≥ 50` (`Cc373_ge`, one `decide +kernel`), so **`LamPD373_one_ge`**: `Re Λ₃₇₃′(1) ≥ 100`;
  * **`LamPD373_cert`**: the certificate `Re Λ₃₇₃′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E373b0
import TDLean.Millennium.BSDp5E373a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ 50`. -/
theorem Cc373_ge : Q.Le (mq 50) (Cc4 372 336 0 U373 L373 tb373 1900) := by decide +kernel

theorem cP373_one : cP 373 1 = 1 := by rw [cP_eqG 373 (by decide)]; decide +kernel

theorem rootNP373 : rootNP 373 = -1 := by decide +kernel

/-- **`Re Λ₃₇₃′(1) ≥ 100`** for `y² = x³ − 139129x`. -/
theorem LamPD373_one_ge :
    R.Le (R.ofQ (mq 50 + mq 50)) (LamPD 373 (rootNP 373) (cP 373) (cP_bd (by decide)) oneB).re := by
  rw [rootNP373]
  exact LamPD_one_ge4 372 (cP 373) (cP_bd (by decide)) hG373 he0373 (by unfold e0373; decide) tabs373 tb373
    cP373_one 1900 (Nat.le_refl _) (fun n h2 hn => hlow373 n h2 (by omega)) (cP_bd (by decide)) (by decide)
    Cc373_ge

/-- **The certificate `Re Λ₃₇₃′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD373_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 373 (rootNP 373) (cP 373) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD373_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc373_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc373_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD373_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD373_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD373_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD373_cert
