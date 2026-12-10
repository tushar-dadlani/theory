/-
  TDLean.Millennium.BSDCubeDerF521b -- kernel checks `tUDF521_0` … `lwFDF521_9` of `BSDCubeDerF521` (generated; see `BSDCubeDerF521`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF521a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF521_0 : ∀ i, i < 400 → PU gDF521 (rr 99768266 231733) 1000000 UDF521 (0 + i) :=
  chkU_ok gDF521 (rr 99768266 231733) 1000000 UDF521 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF521_1 : ∀ i, i < 400 → PU gDF521 (rr 99768266 231733) 1000000 UDF521 (400 + i) :=
  chkU_ok gDF521 (rr 99768266 231733) 1000000 UDF521 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF521_2 : ∀ i, i < 400 → PU gDF521 (rr 99768266 231733) 1000000 UDF521 (800 + i) :=
  chkU_ok gDF521 (rr 99768266 231733) 1000000 UDF521 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF521_3 : ∀ i, i < 400 → PU gDF521 (rr 99768266 231733) 1000000 UDF521 (1200 + i) :=
  chkU_ok gDF521 (rr 99768266 231733) 1000000 UDF521 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF521_4 : ∀ i, i < 400 → PU gDF521 (rr 99768266 231733) 1000000 UDF521 (1600 + i) :=
  chkU_ok gDF521 (rr 99768266 231733) 1000000 UDF521 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF521_5 : ∀ i, i < 400 → PU gDF521 (rr 99768266 231733) 1000000 UDF521 (2000 + i) :=
  chkU_ok gDF521 (rr 99768266 231733) 1000000 UDF521 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF521_6 : ∀ i, i < 36 → PU gDF521 (rr 99768266 231733) 1000000 UDF521 (2400 + i) :=
  chkU_ok gDF521 (rr 99768266 231733) 1000000 UDF521 36 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF521_0 : ∀ i, i < 400 → PL gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 (0 + i) :=
  chkL_ok gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF521_1 : ∀ i, i < 400 → PL gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 (400 + i) :=
  chkL_ok gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF521_2 : ∀ i, i < 400 → PL gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 (800 + i) :=
  chkL_ok gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF521_3 : ∀ i, i < 400 → PL gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 (1200 + i) :=
  chkL_ok gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF521_4 : ∀ i, i < 400 → PL gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 (1600 + i) :=
  chkL_ok gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF521_5 : ∀ i, i < 400 → PL gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 (2000 + i) :=
  chkL_ok gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF521_6 : ∀ i, i < 36 → PL gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 (2400 + i) :=
  chkL_ok gDF521 (rr 99768266 231733) e0DF521 1000000 LDF521 36 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF521_0 : ∀ m, m < 2000 → TbOKF (4 * (-1832227 : ℤ) + 1) trDF521 stDF521 pdDF521 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF521_1 : ∀ i, i < 437 → TbOKF (4 * (-1832227 : ℤ) + 1) trDF521 stDF521 pdDF521 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF521_0 : Q.Le XDF521_0 (LwE gDF521 UDF521 LDF521 ADF521 250) := by unfold XDF521_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_1 : Q.Le XDF521_1 (LwS gDF521 (UDF521.drop 251) (LDF521.drop 251) (ADF521.drop 251) 251 250 XDF521_0) := by
  unfold XDF521_1 XDF521_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_2 : Q.Le XDF521_2 (LwS gDF521 (UDF521.drop 501) (LDF521.drop 501) (ADF521.drop 501) 501 250 XDF521_1) := by
  unfold XDF521_2 XDF521_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_3 : Q.Le XDF521_3 (LwS gDF521 (UDF521.drop 751) (LDF521.drop 751) (ADF521.drop 751) 751 250 XDF521_2) := by
  unfold XDF521_3 XDF521_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_4 : Q.Le XDF521_4 (LwS gDF521 (UDF521.drop 1001) (LDF521.drop 1001) (ADF521.drop 1001) 1001 250 XDF521_3) := by
  unfold XDF521_4 XDF521_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_5 : Q.Le XDF521_5 (LwS gDF521 (UDF521.drop 1251) (LDF521.drop 1251) (ADF521.drop 1251) 1251 250 XDF521_4) := by
  unfold XDF521_5 XDF521_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_6 : Q.Le XDF521_6 (LwS gDF521 (UDF521.drop 1501) (LDF521.drop 1501) (ADF521.drop 1501) 1501 250 XDF521_5) := by
  unfold XDF521_6 XDF521_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_7 : Q.Le XDF521_7 (LwS gDF521 (UDF521.drop 1751) (LDF521.drop 1751) (ADF521.drop 1751) 1751 250 XDF521_6) := by
  unfold XDF521_7 XDF521_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_8 : Q.Le XDF521_8 (LwS gDF521 (UDF521.drop 2001) (LDF521.drop 2001) (ADF521.drop 2001) 2001 250 XDF521_7) := by
  unfold XDF521_8 XDF521_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF521_9 : Q.Le XDF521_9 (LwS gDF521 (UDF521.drop 2251) (LDF521.drop 2251) (ADF521.drop 2251) 2251 186 XDF521_8) := by
  unfold XDF521_9 XDF521_8; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
