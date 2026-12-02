/-
  TDLean.Millennium.BSDp5E29b -- **BSD rank 1 for `E₂₉ : y² = x³ − 841x`: `Re Λ₂₉′(1) ≥ 14`**
  (choice-free `L'(E₂₉, 1) ≠ 0`).

  The generic certificate `BSDp5Gen1.LamPD_one_geg` at `p = 29` (`q = 28`), head `n ≤ 201`:
  * `r = 2562/2662 ≥ e^{−1.1106/29}` (`hG29`, `Kt = 26.62`);
  * first term with `A = 1.63`, `e^{3.26} ≤ 26.05`, `e^{−λ₀} ≥ 0.96242`: `F0 ≈ 40.99`;
  * the head (sixteen negative `aₙ`, `hneg29`) and the tail give `Ccg ≈ 7.79 ≥ 7` (`Cc29_ge`, one
    `decide +kernel`), so `Re I'(1) ≥ 7` and **`LamPD29_one_ge`**: `Re Λ₂₉′(1) ≥ 14`;
  * **`LamPD29_cert`**: the certificate `Re Λ₂₉′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen1
import TDLean.Millennium.BSDp5E29a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

def eps29 : Q := ⟨96242, 100000, by decide⟩
def A29 : Q := ⟨163, 100, by decide⟩
def E229 : Q := ⟨2605, 100, by decide⟩

set_option maxRecDepth 100000 in
/-- `e^{−1.1106/29} ≤ 2562/2662`. -/
theorem hG29 : R.Le (Gkg 28 1) (R.ofQ (rr 2562 99)) :=
  Gkg_1_le 28 _ (K := 24) (by decide) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `0.96242 ≤ e^{−λ₀}`. -/
theorem heps29 : R.Le (R.ofQ eps29) (R.exp (-R.exp (LbP (28 + 1) 0))) :=
  eps0g 28 (qbU * invSucc 28) eps29 (K := 24) (by decide) (Q.le_refl _) (by unfold eps29; decide +kernel)
    (by unfold eps29; decide)

set_option maxRecDepth 100000 in
/-- `e^{2·1.63} ≤ 26.05`. -/
theorem hE229 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A29)) (R.ofQ E229) :=
  e2Ag A29 E229 (K := 30) (by decide) (by unfold A29 E229; decide +kernel)

/-- The first-term bound. -/
def F029 : Q := F0g 28 (rr 2562 99) A29 eps29 E229

set_option maxRecDepth 100000 in
/-- **The rational check** `Ccg ≥ 7`. -/
theorem Cc29_ge : Q.Le (mq 7) (Ccg 28 2562 99 tN29 F029 200) := by
  unfold F029 A29 eps29 E229; decide +kernel

theorem cP29_one : cP 29 1 = 1 := by rw [cP_eqG 29 (by decide)]; decide +kernel

theorem rootNP29 : rootNP 29 = -1 := by decide +kernel

/-- **`Re Λ₂₉′(1) ≥ 14`** for `y² = x³ − 841x`. -/
theorem LamPD29_one_ge :
    R.Le (R.ofQ (mq 7 + mq 7)) (LamPD 29 (rootNP 29) (cP 29) (cP_bd (by decide)) oneB).re := by
  rw [rootNP29]
  exact LamPD_one_geg 28 (cP 29) (cP_bd (by decide)) hG29 tN29
    (term0g 28 (cP 29) (cP_bd (by decide)) cP29_one hG29 (rr_nonneg _ _) (by unfold A29; decide) heps29
      (by unfold eps29; decide) hE229 (by unfold E229; decide))
    200 (fun n h2 hn => hneg29 n h2 (by omega)) (cP_bd (by decide)) (by decide) Cc29_ge

/-- **The certificate `Re Λ₂₉′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD29_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 29 (rootNP 29) (cP 29) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD29_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc29_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc29_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD29_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD29_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD29_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD29_cert
