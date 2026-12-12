/-
  TDLean.Millennium.BSDCubeDerF1123b -- kernel checks `tUDF1123_0` … `lwFDF1123_12` of `BSDCubeDerF1123` (generated; see `BSDCubeDerF1123`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1123a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1123_0 : ∀ i, i < 400 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (0 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1123_1 : ∀ i, i < 400 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (400 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1123_2 : ∀ i, i < 400 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (800 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1123_3 : ∀ i, i < 400 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (1200 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1123_4 : ∀ i, i < 400 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (1600 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1123_5 : ∀ i, i < 400 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (2000 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1123_6 : ∀ i, i < 400 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (2400 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1123_7 : ∀ i, i < 232 → PU gDF1123 (rr 99813706 186293) 1000000 UDF1123 (2800 + i) :=
  chkU_ok gDF1123 (rr 99813706 186293) 1000000 UDF1123 232 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_0 : ∀ i, i < 400 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (0 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_1 : ∀ i, i < 400 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (400 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_2 : ∀ i, i < 400 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (800 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_3 : ∀ i, i < 400 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (1200 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_4 : ∀ i, i < 400 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (1600 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_5 : ∀ i, i < 400 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (2000 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_6 : ∀ i, i < 400 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (2400 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1123_7 : ∀ i, i < 232 → PL gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 (2800 + i) :=
  chkL_ok gDF1123 (rr 99813706 186293) e0DF1123 1000000 LDF1123 232 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1123_0 : ∀ m, m < 2000 → TbOKF (4 * (-8512621 : ℤ) + 1) trDF1123 stDF1123 pdDF1123 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1123_1 : ∀ i, i < 1033 → TbOKF (4 * (-8512621 : ℤ) + 1) trDF1123 stDF1123 pdDF1123 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1123_0 : Q.Le XDF1123_0 (LwE gDF1123 UDF1123 LDF1123 ADF1123 250) := by unfold XDF1123_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_1 : Q.Le XDF1123_1 (LwS gDF1123 (UDF1123.drop 251) (LDF1123.drop 251) (ADF1123.drop 251) 251 250 XDF1123_0) := by
  unfold XDF1123_1 XDF1123_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_2 : Q.Le XDF1123_2 (LwS gDF1123 (UDF1123.drop 501) (LDF1123.drop 501) (ADF1123.drop 501) 501 250 XDF1123_1) := by
  unfold XDF1123_2 XDF1123_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_3 : Q.Le XDF1123_3 (LwS gDF1123 (UDF1123.drop 751) (LDF1123.drop 751) (ADF1123.drop 751) 751 250 XDF1123_2) := by
  unfold XDF1123_3 XDF1123_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_4 : Q.Le XDF1123_4 (LwS gDF1123 (UDF1123.drop 1001) (LDF1123.drop 1001) (ADF1123.drop 1001) 1001 250 XDF1123_3) := by
  unfold XDF1123_4 XDF1123_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_5 : Q.Le XDF1123_5 (LwS gDF1123 (UDF1123.drop 1251) (LDF1123.drop 1251) (ADF1123.drop 1251) 1251 250 XDF1123_4) := by
  unfold XDF1123_5 XDF1123_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_6 : Q.Le XDF1123_6 (LwS gDF1123 (UDF1123.drop 1501) (LDF1123.drop 1501) (ADF1123.drop 1501) 1501 250 XDF1123_5) := by
  unfold XDF1123_6 XDF1123_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_7 : Q.Le XDF1123_7 (LwS gDF1123 (UDF1123.drop 1751) (LDF1123.drop 1751) (ADF1123.drop 1751) 1751 250 XDF1123_6) := by
  unfold XDF1123_7 XDF1123_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_8 : Q.Le XDF1123_8 (LwS gDF1123 (UDF1123.drop 2001) (LDF1123.drop 2001) (ADF1123.drop 2001) 2001 250 XDF1123_7) := by
  unfold XDF1123_8 XDF1123_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_9 : Q.Le XDF1123_9 (LwS gDF1123 (UDF1123.drop 2251) (LDF1123.drop 2251) (ADF1123.drop 2251) 2251 250 XDF1123_8) := by
  unfold XDF1123_9 XDF1123_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_10 : Q.Le XDF1123_10 (LwS gDF1123 (UDF1123.drop 2501) (LDF1123.drop 2501) (ADF1123.drop 2501) 2501 250 XDF1123_9) := by
  unfold XDF1123_10 XDF1123_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_11 : Q.Le XDF1123_11 (LwS gDF1123 (UDF1123.drop 2751) (LDF1123.drop 2751) (ADF1123.drop 2751) 2751 250 XDF1123_10) := by
  unfold XDF1123_11 XDF1123_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1123_12 : Q.Le XDF1123_12 (LwS gDF1123 (UDF1123.drop 3001) (LDF1123.drop 3001) (ADF1123.drop 3001) 3001 32 XDF1123_11) := by
  unfold XDF1123_12 XDF1123_11; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
