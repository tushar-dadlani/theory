/-
  TDLean.Millennium.BSDp5E37b -- **BSD rank 1 for `E₃₇ : y² = x³ − 1369x`: `Re Λ₃₇′(1) ≥ 20`**
  (choice-free `L'(E₃₇, 1) ≠ 0`).

  The generic certificate `BSDp5Gen1.LamPD_one_geg` at `p = 37` (`q = 36`), head `n ≤ 201`:
  * `r = 3282/3382 ≥ e^{−1.1106/37}` (`hG37`, `Kt = 33.82`);
  * first term with `A = 1.76`, `e^{3.52} ≤ 33.9`, `e^{−λ₀} ≥ 0.97041`: `F0 ≈ 56.60`;
  * the head (nineteen negative `aₙ`, `hneg37`) and the tail give `Ccg ≈ 11.02 ≥ 10` (`Cc37_ge`, one
    `decide +kernel`), so `Re I'(1) ≥ 10` and **`LamPD37_one_ge`**: `Re Λ₃₇′(1) ≥ 20`;
  * **`LamPD37_cert`**: the certificate `Re Λ₃₇′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen1
import TDLean.Millennium.BSDp5E37a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

def eps37 : Q := ⟨97041, 100000, by decide⟩
def A37 : Q := ⟨176, 100, by decide⟩
def E237 : Q := ⟨339, 10, by decide⟩

set_option maxRecDepth 100000 in
/-- `e^{−1.1106/37} ≤ 3282/3382`. -/
theorem hG37 : R.Le (Gkg 36 1) (R.ofQ (rr 3282 99)) :=
  Gkg_1_le 36 _ (K := 24) (by decide) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `0.97041 ≤ e^{−λ₀}`. -/
theorem heps37 : R.Le (R.ofQ eps37) (R.exp (-R.exp (LbP (36 + 1) 0))) :=
  eps0g 36 (qbU * invSucc 36) eps37 (K := 24) (by decide) (Q.le_refl _) (by unfold eps37; decide +kernel)
    (by unfold eps37; decide)

set_option maxRecDepth 100000 in
/-- `e^{2·1.76} ≤ 33.9`. -/
theorem hE237 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A37)) (R.ofQ E237) :=
  e2Ag A37 E237 (K := 30) (by decide) (by unfold A37 E237; decide +kernel)

/-- The first-term bound. -/
def F037 : Q := F0g 36 (rr 3282 99) A37 eps37 E237

set_option maxRecDepth 100000 in
/-- **The rational check** `Ccg ≥ 10`. -/
theorem Cc37_ge : Q.Le (mq 10) (Ccg 36 3282 99 tN37 F037 200) := by
  unfold F037 A37 eps37 E237; decide +kernel

theorem cP37_one : cP 37 1 = 1 := by rw [cP_eqG 37 (by decide)]; decide +kernel

theorem rootNP37 : rootNP 37 = -1 := by decide +kernel

/-- **`Re Λ₃₇′(1) ≥ 20`** for `y² = x³ − 1369x`. -/
theorem LamPD37_one_ge :
    R.Le (R.ofQ (mq 10 + mq 10)) (LamPD 37 (rootNP 37) (cP 37) (cP_bd (by decide)) oneB).re := by
  rw [rootNP37]
  exact LamPD_one_geg 36 (cP 37) (cP_bd (by decide)) hG37 tN37
    (term0g 36 (cP 37) (cP_bd (by decide)) cP37_one hG37 (rr_nonneg _ _) (by unfold A37; decide) heps37
      (by unfold eps37; decide) hE237 (by unfold E237; decide))
    200 (fun n h2 hn => hneg37 n h2 (by omega)) (cP_bd (by decide)) (by decide) Cc37_ge

/-- **The certificate `Re Λ₃₇′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD37_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 37 (rootNP 37) (cP 37) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD37_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc37_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc37_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD37_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD37_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD37_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD37_cert
