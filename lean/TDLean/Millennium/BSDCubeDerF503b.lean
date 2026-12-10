/-
  TDLean.Millennium.BSDCubeDerF503b -- kernel checks `tUDF503_0` … `lwFDF503_11` of `BSDCubeDerF503` (generated; see `BSDCubeDerF503`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF503a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF503_0 : ∀ i, i < 400 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (0 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF503_1 : ∀ i, i < 400 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (400 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF503_2 : ∀ i, i < 400 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (800 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF503_3 : ∀ i, i < 400 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (1200 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF503_4 : ∀ i, i < 400 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (1600 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF503_5 : ∀ i, i < 400 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (2000 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF503_6 : ∀ i, i < 400 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (2400 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF503_7 : ∀ i, i < 75 → PU gDF503 (rr 99759956 240043) 1000000 UDF503 (2800 + i) :=
  chkU_ok gDF503 (rr 99759956 240043) 1000000 UDF503 75 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_0 : ∀ i, i < 400 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (0 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_1 : ∀ i, i < 400 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (400 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_2 : ∀ i, i < 400 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (800 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_3 : ∀ i, i < 400 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (1200 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_4 : ∀ i, i < 400 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (1600 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_5 : ∀ i, i < 400 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (2000 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_6 : ∀ i, i < 400 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (2400 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF503_7 : ∀ i, i < 75 → PL gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 (2800 + i) :=
  chkL_ok gDF503 (rr 99759956 240043) e0DF503 1000000 LDF503 75 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF503_0 : ∀ m, m < 2000 → TbOKF (4 * (-1707811 : ℤ) + 1) trDF503 stDF503 pdDF503 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF503_1 : ∀ i, i < 876 → TbOKF (4 * (-1707811 : ℤ) + 1) trDF503 stDF503 pdDF503 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF503_0 : Q.Le XDF503_0 (LwE gDF503 UDF503 LDF503 ADF503 250) := by unfold XDF503_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_1 : Q.Le XDF503_1 (LwS gDF503 (UDF503.drop 251) (LDF503.drop 251) (ADF503.drop 251) 251 250 XDF503_0) := by
  unfold XDF503_1 XDF503_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_2 : Q.Le XDF503_2 (LwS gDF503 (UDF503.drop 501) (LDF503.drop 501) (ADF503.drop 501) 501 250 XDF503_1) := by
  unfold XDF503_2 XDF503_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_3 : Q.Le XDF503_3 (LwS gDF503 (UDF503.drop 751) (LDF503.drop 751) (ADF503.drop 751) 751 250 XDF503_2) := by
  unfold XDF503_3 XDF503_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_4 : Q.Le XDF503_4 (LwS gDF503 (UDF503.drop 1001) (LDF503.drop 1001) (ADF503.drop 1001) 1001 250 XDF503_3) := by
  unfold XDF503_4 XDF503_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_5 : Q.Le XDF503_5 (LwS gDF503 (UDF503.drop 1251) (LDF503.drop 1251) (ADF503.drop 1251) 1251 250 XDF503_4) := by
  unfold XDF503_5 XDF503_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_6 : Q.Le XDF503_6 (LwS gDF503 (UDF503.drop 1501) (LDF503.drop 1501) (ADF503.drop 1501) 1501 250 XDF503_5) := by
  unfold XDF503_6 XDF503_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_7 : Q.Le XDF503_7 (LwS gDF503 (UDF503.drop 1751) (LDF503.drop 1751) (ADF503.drop 1751) 1751 250 XDF503_6) := by
  unfold XDF503_7 XDF503_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_8 : Q.Le XDF503_8 (LwS gDF503 (UDF503.drop 2001) (LDF503.drop 2001) (ADF503.drop 2001) 2001 250 XDF503_7) := by
  unfold XDF503_8 XDF503_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_9 : Q.Le XDF503_9 (LwS gDF503 (UDF503.drop 2251) (LDF503.drop 2251) (ADF503.drop 2251) 2251 250 XDF503_8) := by
  unfold XDF503_9 XDF503_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_10 : Q.Le XDF503_10 (LwS gDF503 (UDF503.drop 2501) (LDF503.drop 2501) (ADF503.drop 2501) 2501 250 XDF503_9) := by
  unfold XDF503_10 XDF503_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF503_11 : Q.Le XDF503_11 (LwS gDF503 (UDF503.drop 2751) (LDF503.drop 2751) (ADF503.drop 2751) 2751 125 XDF503_10) := by
  unfold XDF503_11 XDF503_10; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
