/-
  TDLean.Millennium.BSDp5E53b -- **BSD rank 1 for `E₅₃ : y² = x³ − 2809x`: `Re Λ₅₃′(1) ≥ 40`**
  (choice-free `L'(E₅₃, 1) ≠ 0`).

  The generic certificate `BSDp5Gen1.LamPD_one_geg` at `p = 53` (`q = 52`), head `n ≤ 319`:
  * `r = 48/49 ≥ e^{−1.1106/53}` (`hG53`, `Kt = 49`);
  * first term with `A = 2`, `e^{4} ≤ 54.6`, `e^{−λ₀} ≥ 0.9792`: `F0 ≈ 90.06`;
  * the head (26 negative `aₙ`, `hneg53`) and the tail give `Ccg ≈ 25.05 ≥ 20` (`Cc53_ge`, one
    `decide +kernel`), so `Re I'(1) ≥ 20` and **`LamPD53_one_ge`**: `Re Λ₅₃′(1) ≥ 40`;
  * **`LamPD53_cert`**: the certificate `Re Λ₅₃′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen1
import TDLean.Millennium.BSDp5E53a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

def eps53 : Q := ⟨9792, 10000, by decide⟩
def A53 : Q := ⟨2, 1, by decide⟩
def E253 : Q := ⟨546, 10, by decide⟩

set_option maxRecDepth 100000 in
/-- `e^{−1.1106/53} ≤ 48/49`. -/
theorem hG53 : R.Le (Gkg 52 1) (R.ofQ (rr 48 0)) :=
  Gkg_1_le 52 _ (K := 24) (by decide) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `0.9792 ≤ e^{−λ₀}`. -/
theorem heps53 : R.Le (R.ofQ eps53) (R.exp (-R.exp (LbP (52 + 1) 0))) :=
  eps0g 52 (qbU * invSucc 52) eps53 (K := 24) (by decide) (Q.le_refl _) (by unfold eps53; decide +kernel)
    (by unfold eps53; decide)

set_option maxRecDepth 100000 in
/-- `e^{2·2} ≤ 54.6`. -/
theorem hE253 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A53)) (R.ofQ E253) :=
  e2Ag A53 E253 (K := 30) (by decide) (by unfold A53 E253; decide +kernel)

/-- The first-term bound. -/
def F053 : Q := F0g 52 (rr 48 0) A53 eps53 E253

set_option maxRecDepth 100000 in
/-- **The rational check** `Ccg ≥ 20`. -/
theorem Cc53_ge : Q.Le (mq 20) (Ccg 52 48 0 tN53 F053 318) := by
  unfold F053 A53 eps53 E253; decide +kernel

theorem cP53_one : cP 53 1 = 1 := by rw [cP_eqG 53 (by decide)]; decide +kernel

theorem rootNP53 : rootNP 53 = -1 := by decide +kernel

/-- **`Re Λ₅₃′(1) ≥ 40`** for `y² = x³ − 2809x`. -/
theorem LamPD53_one_ge :
    R.Le (R.ofQ (mq 20 + mq 20)) (LamPD 53 (rootNP 53) (cP 53) (cP_bd (by decide)) oneB).re := by
  rw [rootNP53]
  exact LamPD_one_geg 52 (cP 53) (cP_bd (by decide)) hG53 tN53
    (term0g 52 (cP 53) (cP_bd (by decide)) cP53_one hG53 (rr_nonneg _ _) (by unfold A53; decide) heps53
      (by unfold eps53; decide) hE253 (by unfold E253; decide))
    318 (fun n h2 hn => hneg53 n h2 (by omega)) (cP_bd (by decide)) (by decide) Cc53_ge

/-- **The certificate `Re Λ₅₃′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD53_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 53 (rootNP 53) (cP 53) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD53_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc53_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc53_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD53_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD53_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD53_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD53_cert
