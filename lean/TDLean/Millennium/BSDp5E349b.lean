/-
  TDLean.Millennium.BSDp5E349b -- **BSD rank 1 for `E₃₄₉ : y² = x³ − 121801x`: `Re Λ₃₄₉′(1) ≥ 100`**
  (choice-free `L'(E₃₄₉, 1) ≠ 0`).

  The near-exact generic certificate `BSDp5Gen4.LamPD_one_ge4` at `p = 349` (`q = 348`), head `n ≤ 2301`:
  * `r = 314/315 ≥ e^{−1.1106/349}` (`hG349`), `e₀ = 0.99682 ≤ e^{−λ₀}` (`he0349`), `ε = 1/100000`;
  * the tables `U349`, `L349` (`m ≤ 2300`, denominators `10¹²`) with `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`BSDp5Gen4.Tabs`, in `BSDp5E349b0`, 46 `decide +kernel` blocks of local checks);
  * every term with `aₙ ≠ 0` (`tb349`, `BSDp5E349a`) bounded through `ιₘ T(±ε)`, the tail as in `BSDp5Gen1`:
    `Cc4 ≈ 70.44 ≥ 50` (`Cc349_ge`, one `decide +kernel`), so **`LamPD349_one_ge`**: `Re Λ₃₄₉′(1) ≥ 100`;
  * **`LamPD349_cert`**: the certificate `Re Λ₃₄₉′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E349b0
import TDLean.Millennium.BSDp5E349a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ 50`. -/
theorem Cc349_ge : Q.Le (mq 50) (Cc4 348 314 0 U349 L349 tb349 2300) := by decide +kernel

theorem cP349_one : cP 349 1 = 1 := by rw [cP_eqG 349 (by decide)]; decide +kernel

theorem rootNP349 : rootNP 349 = -1 := by decide +kernel

/-- **`Re Λ₃₄₉′(1) ≥ 100`** for `y² = x³ − 121801x`. -/
theorem LamPD349_one_ge :
    R.Le (R.ofQ (mq 50 + mq 50)) (LamPD 349 (rootNP 349) (cP 349) (cP_bd (by decide)) oneB).re := by
  rw [rootNP349]
  exact LamPD_one_ge4 348 (cP 349) (cP_bd (by decide)) hG349 he0349 (by unfold e0349; decide) tabs349 tb349
    cP349_one 2300 (Nat.le_refl _) (fun n h2 hn => hlow349 n h2 (by omega)) (cP_bd (by decide)) (by decide)
    Cc349_ge

/-- **The certificate `Re Λ₃₄₉′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD349_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD 349 (rootNP 349) (cP 349) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD349_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc349_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc349_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD349_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD349_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD349_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD349_cert
