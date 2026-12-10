/-
  TDLean.Millennium.BSDCubeDerF1087b -- kernel checks `tUDF1087_0` … `lwFDF1087_13` of `BSDCubeDerF1087` (generated; see `BSDCubeDerF1087`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1087a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1087_0 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (0 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_1 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (400 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_2 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (800 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_3 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (1200 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_4 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (1600 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_5 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (2000 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_6 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (2400 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_7 : ∀ i, i < 400 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (2800 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1087_8 : ∀ i, i < 60 → PU gDF1087 (rr 99807609 192390) 1000000 UDF1087 (3200 + i) :=
  chkU_ok gDF1087 (rr 99807609 192390) 1000000 UDF1087 60 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_0 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (0 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_1 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (400 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_2 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (800 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_3 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (1200 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_4 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (1600 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_5 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (2000 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_6 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (2400 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_7 : ∀ i, i < 400 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (2800 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1087_8 : ∀ i, i < 60 → PL gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 (3200 + i) :=
  chkL_ok gDF1087 (rr 99807609 192390) e0DF1087 1000000 LDF1087 60 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1087_0 : ∀ m, m < 2000 → TbOKF (4 * (-7975591 : ℤ) + 1) trDF1087 stDF1087 pdDF1087 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1087_1 : ∀ i, i < 1261 → TbOKF (4 * (-7975591 : ℤ) + 1) trDF1087 stDF1087 pdDF1087 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1087_0 : Q.Le XDF1087_0 (LwE gDF1087 UDF1087 LDF1087 ADF1087 250) := by unfold XDF1087_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_1 : Q.Le XDF1087_1 (LwS gDF1087 (UDF1087.drop 251) (LDF1087.drop 251) (ADF1087.drop 251) 251 250 XDF1087_0) := by
  unfold XDF1087_1 XDF1087_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_2 : Q.Le XDF1087_2 (LwS gDF1087 (UDF1087.drop 501) (LDF1087.drop 501) (ADF1087.drop 501) 501 250 XDF1087_1) := by
  unfold XDF1087_2 XDF1087_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_3 : Q.Le XDF1087_3 (LwS gDF1087 (UDF1087.drop 751) (LDF1087.drop 751) (ADF1087.drop 751) 751 250 XDF1087_2) := by
  unfold XDF1087_3 XDF1087_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_4 : Q.Le XDF1087_4 (LwS gDF1087 (UDF1087.drop 1001) (LDF1087.drop 1001) (ADF1087.drop 1001) 1001 250 XDF1087_3) := by
  unfold XDF1087_4 XDF1087_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_5 : Q.Le XDF1087_5 (LwS gDF1087 (UDF1087.drop 1251) (LDF1087.drop 1251) (ADF1087.drop 1251) 1251 250 XDF1087_4) := by
  unfold XDF1087_5 XDF1087_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_6 : Q.Le XDF1087_6 (LwS gDF1087 (UDF1087.drop 1501) (LDF1087.drop 1501) (ADF1087.drop 1501) 1501 250 XDF1087_5) := by
  unfold XDF1087_6 XDF1087_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_7 : Q.Le XDF1087_7 (LwS gDF1087 (UDF1087.drop 1751) (LDF1087.drop 1751) (ADF1087.drop 1751) 1751 250 XDF1087_6) := by
  unfold XDF1087_7 XDF1087_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_8 : Q.Le XDF1087_8 (LwS gDF1087 (UDF1087.drop 2001) (LDF1087.drop 2001) (ADF1087.drop 2001) 2001 250 XDF1087_7) := by
  unfold XDF1087_8 XDF1087_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_9 : Q.Le XDF1087_9 (LwS gDF1087 (UDF1087.drop 2251) (LDF1087.drop 2251) (ADF1087.drop 2251) 2251 250 XDF1087_8) := by
  unfold XDF1087_9 XDF1087_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_10 : Q.Le XDF1087_10 (LwS gDF1087 (UDF1087.drop 2501) (LDF1087.drop 2501) (ADF1087.drop 2501) 2501 250 XDF1087_9) := by
  unfold XDF1087_10 XDF1087_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_11 : Q.Le XDF1087_11 (LwS gDF1087 (UDF1087.drop 2751) (LDF1087.drop 2751) (ADF1087.drop 2751) 2751 250 XDF1087_10) := by
  unfold XDF1087_11 XDF1087_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_12 : Q.Le XDF1087_12 (LwS gDF1087 (UDF1087.drop 3001) (LDF1087.drop 3001) (ADF1087.drop 3001) 3001 250 XDF1087_11) := by
  unfold XDF1087_12 XDF1087_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1087_13 : Q.Le XDF1087_13 (LwS gDF1087 (UDF1087.drop 3251) (LDF1087.drop 3251) (ADF1087.drop 3251) 3251 10 XDF1087_12) := by
  unfold XDF1087_13 XDF1087_12; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
