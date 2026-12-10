/-
  TDLean.Millennium.BSDCubeDerF727b -- kernel checks `tUDF727_0` … `lwFDF727_7` of `BSDCubeDerF727` (generated; see `BSDCubeDerF727`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF727a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF727_0 : ∀ i, i < 400 → PU gDF727 (rr 99712437 287562) 1000000 UDF727 (0 + i) :=
  chkU_ok gDF727 (rr 99712437 287562) 1000000 UDF727 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF727_1 : ∀ i, i < 400 → PU gDF727 (rr 99712437 287562) 1000000 UDF727 (400 + i) :=
  chkU_ok gDF727 (rr 99712437 287562) 1000000 UDF727 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF727_2 : ∀ i, i < 400 → PU gDF727 (rr 99712437 287562) 1000000 UDF727 (800 + i) :=
  chkU_ok gDF727 (rr 99712437 287562) 1000000 UDF727 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF727_3 : ∀ i, i < 400 → PU gDF727 (rr 99712437 287562) 1000000 UDF727 (1200 + i) :=
  chkU_ok gDF727 (rr 99712437 287562) 1000000 UDF727 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF727_4 : ∀ i, i < 362 → PU gDF727 (rr 99712437 287562) 1000000 UDF727 (1600 + i) :=
  chkU_ok gDF727 (rr 99712437 287562) 1000000 UDF727 362 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF727_0 : ∀ i, i < 400 → PL gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 (0 + i) :=
  chkL_ok gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF727_1 : ∀ i, i < 400 → PL gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 (400 + i) :=
  chkL_ok gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF727_2 : ∀ i, i < 400 → PL gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 (800 + i) :=
  chkL_ok gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF727_3 : ∀ i, i < 400 → PL gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 (1200 + i) :=
  chkL_ok gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF727_4 : ∀ i, i < 362 → PL gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 (1600 + i) :=
  chkL_ok gDF727 (rr 99712437 287562) e0DF727 1000000 LDF727 362 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF727_0 : ∀ m, m < 1963 → TbOKF (4 * (-3567571 : ℤ) + 1) trDF727 stDF727 pdDF727 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF727_0 : Q.Le XDF727_0 (LwE gDF727 UDF727 LDF727 ADF727 250) := by unfold XDF727_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF727_1 : Q.Le XDF727_1 (LwS gDF727 (UDF727.drop 251) (LDF727.drop 251) (ADF727.drop 251) 251 250 XDF727_0) := by
  unfold XDF727_1 XDF727_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF727_2 : Q.Le XDF727_2 (LwS gDF727 (UDF727.drop 501) (LDF727.drop 501) (ADF727.drop 501) 501 250 XDF727_1) := by
  unfold XDF727_2 XDF727_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF727_3 : Q.Le XDF727_3 (LwS gDF727 (UDF727.drop 751) (LDF727.drop 751) (ADF727.drop 751) 751 250 XDF727_2) := by
  unfold XDF727_3 XDF727_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF727_4 : Q.Le XDF727_4 (LwS gDF727 (UDF727.drop 1001) (LDF727.drop 1001) (ADF727.drop 1001) 1001 250 XDF727_3) := by
  unfold XDF727_4 XDF727_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF727_5 : Q.Le XDF727_5 (LwS gDF727 (UDF727.drop 1251) (LDF727.drop 1251) (ADF727.drop 1251) 1251 250 XDF727_4) := by
  unfold XDF727_5 XDF727_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF727_6 : Q.Le XDF727_6 (LwS gDF727 (UDF727.drop 1501) (LDF727.drop 1501) (ADF727.drop 1501) 1501 250 XDF727_5) := by
  unfold XDF727_6 XDF727_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF727_7 : Q.Le XDF727_7 (LwS gDF727 (UDF727.drop 1751) (LDF727.drop 1751) (ADF727.drop 1751) 1751 212 XDF727_6) := by
  unfold XDF727_7 XDF727_6; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
