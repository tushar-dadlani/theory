/-
  TDLean.Millennium.BSDp5E101b -- **BSD rank 1 for `E₁₀₁ : y² = x³ − 10201x`: `Re Λ₁₀₁′(1) ≥ 10`**
  (choice-free `L'(E₁₀₁, 1) ≠ 0`).

  The sharper generic certificate `BSDp5Gen3.LamPD_one_ge3` at `p = 101` (`q = 100`), head `n ≤ 801`:
  * `r = 91/92 ≥ e^{−1.1106/101}` (`hG101`, `Kt = 92`);
  * first term with `A = 2.25`, `e^{4.5} ≤ 90.1`, `e^{−λ₀} ≥ 0.989`: `F0 ≈ 202.73`;
  * the head (the rows of `tb101`: 69 terms with `aₙ < 0` bounded above with the shift `jₙ`, 4 terms with
    `aₙ > 0` bounded below; `hlow101`) and the tail give `Cc3 ≈ 9.71 ≥ 5` (`Cc101_ge`, one `decide +kernel`), so
    `Re I'(1) ≥ 5` and **`LamPD101_one_ge`**: `Re Λ₁₀₁′(1) ≥ 10`;
  * **`LamPD101_cert`**: the certificate `Re Λ₁₀₁′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E101a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

def eps101 : Q := ⟨989, 1000, by decide⟩
def A101 : Q := ⟨9, 4, by decide⟩
def E2101 : Q := ⟨901, 10, by decide⟩

set_option maxRecDepth 100000 in
/-- `e^{−1.1106/101} ≤ 91/92`. -/
theorem hG101 : R.Le (Gkg 100 1) (R.ofQ (rr 91 0)) :=
  Gkg_1_le 100 _ (K := 24) (by decide) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `0.989 ≤ e^{−λ₀}`. -/
theorem heps101 : R.Le (R.ofQ eps101) (R.exp (-R.exp (LbP (100 + 1) 0))) :=
  eps0g 100 (qbU * invSucc 100) eps101 (K := 24) (by decide) (Q.le_refl _) (by unfold eps101; decide +kernel)
    (by unfold eps101; decide)

set_option maxRecDepth 100000 in
/-- `e^{2·2.25} ≤ 90.1`. -/
theorem hE2101 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A101)) (R.ofQ E2101) :=
  e2Ag A101 E2101 (K := 30) (by decide) (by unfold A101 E2101; decide +kernel)

/-- The first-term bound. -/
def F0101 : Q := F0g 100 (rr 91 0) A101 eps101 E2101

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc3 ≥ 5`. -/
theorem Cc101_ge : Q.Le (mq 5) (Cc3 100 91 0 tb101 F0101 800) := by
  unfold F0101 A101 eps101 E2101; decide +kernel

theorem cP101_one : cP 101 1 = 1 := by rw [cP_eqG 101 (by decide)]; decide +kernel

theorem rootNP101 : rootNP 101 = -1 := by decide +kernel

/-- **`Re Λ₁₀₁′(1) ≥ 10`** for `y² = x³ − 10201x`. -/
theorem LamPD101_one_ge :
    R.Le (R.ofQ (mq 5 + mq 5)) (LamPD 101 (rootNP 101) (cP 101) (cP_bd (by decide)) oneB).re := by
  rw [rootNP101]
  exact LamPD_one_ge3 100 (cP 101) (cP_bd (by decide)) hG101 tb101
    (term0g 100 (cP 101) (cP_bd (by decide)) cP101_one hG101 (rr_nonneg _ _) (by unfold A101; decide) heps101
      (by unfold eps101; decide) hE2101 (by unfold E2101; decide))
    800 (fun n h2 hn => hlow101 n h2 (by omega)) (cP_bd (by decide)) (by decide) Cc101_ge

/-- **The certificate `Re Λ₁₀₁′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD101_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 101 (rootNP 101) (cP 101) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD101_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc101_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc101_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD101_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD101_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD101_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD101_cert
