/-
  TDLean.Millennium.BSDp5E61b -- **BSD rank 1 for `E₆₁ : y² = x³ − 3721x`: `Re Λ₆₁′(1) ≥ 20`**
  (choice-free `L'(E₆₁, 1) ≠ 0`).

  The sharper generic certificate `BSDp5Gen3.LamPD_one_ge3` at `p = 61` (`q = 60`), head `n ≤ 441`:
  * `r = 55/56 ≥ e^{−1.1106/61}` (`hG61`, `Kt = 56`);
  * first term with `A = 2`, `e^{4} ≤ 54.6`, `e^{−λ₀} ≥ 0.9819`: `F0 ≈ 107.99`;
  * the head (the rows of `tb61`: 38 terms with `aₙ < 0` bounded above with the shift `jₙ`, 2 terms with
    `aₙ > 0` bounded below; `hlow61`) and the tail give `Cc3 ≈ 13.07 ≥ 10` (`Cc61_ge`, one `decide +kernel`), so
    `Re I'(1) ≥ 10` and **`LamPD61_one_ge`**: `Re Λ₆₁′(1) ≥ 20`;
  * **`LamPD61_cert`**: the certificate `Re Λ₆₁′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E61a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

def eps61 : Q := ⟨9819, 10000, by decide⟩
def A61 : Q := ⟨2, 1, by decide⟩
def E261 : Q := ⟨273, 5, by decide⟩

set_option maxRecDepth 100000 in
/-- `e^{−1.1106/61} ≤ 55/56`. -/
theorem hG61 : R.Le (Gkg 60 1) (R.ofQ (rr 55 0)) :=
  Gkg_1_le 60 _ (K := 24) (by decide) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `0.9819 ≤ e^{−λ₀}`. -/
theorem heps61 : R.Le (R.ofQ eps61) (R.exp (-R.exp (LbP (60 + 1) 0))) :=
  eps0g 60 (qbU * invSucc 60) eps61 (K := 24) (by decide) (Q.le_refl _) (by unfold eps61; decide +kernel)
    (by unfold eps61; decide)

set_option maxRecDepth 100000 in
/-- `e^{2·2} ≤ 54.6`. -/
theorem hE261 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A61)) (R.ofQ E261) :=
  e2Ag A61 E261 (K := 30) (by decide) (by unfold A61 E261; decide +kernel)

/-- The first-term bound. -/
def F061 : Q := F0g 60 (rr 55 0) A61 eps61 E261

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc3 ≥ 10`. -/
theorem Cc61_ge : Q.Le (mq 10) (Cc3 60 55 0 tb61 F061 440) := by
  unfold F061 A61 eps61 E261; decide +kernel

theorem cP61_one : cP 61 1 = 1 := by rw [cP_eqG 61 (by decide)]; decide +kernel

theorem rootNP61 : rootNP 61 = -1 := by decide +kernel

/-- **`Re Λ₆₁′(1) ≥ 20`** for `y² = x³ − 3721x`. -/
theorem LamPD61_one_ge :
    R.Le (R.ofQ (mq 10 + mq 10)) (LamPD 61 (rootNP 61) (cP 61) (cP_bd (by decide)) oneB).re := by
  rw [rootNP61]
  exact LamPD_one_ge3 60 (cP 61) (cP_bd (by decide)) hG61 tb61
    (term0g 60 (cP 61) (cP_bd (by decide)) cP61_one hG61 (rr_nonneg _ _) (by unfold A61; decide) heps61
      (by unfold eps61; decide) hE261 (by unfold E261; decide))
    440 (fun n h2 hn => hlow61 n h2 (by omega)) (cP_bd (by decide)) (by decide) Cc61_ge

/-- **The certificate `Re Λ₆₁′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD61_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 61 (rootNP 61) (cP 61) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD61_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc61_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc61_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD61_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD61_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD61_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD61_cert
