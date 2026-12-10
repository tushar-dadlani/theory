/-
  TDLean.Millennium.BSDCubeDerF853b -- kernel checks `tUDF853_0` … `lwFDF853_9` of `BSDCubeDerF853` (generated; see `BSDCubeDerF853`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF853a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF853_0 : ∀ i, i < 400 → PU gDF853 (rr 99754860 245139) 1000000 UDF853 (0 + i) :=
  chkU_ok gDF853 (rr 99754860 245139) 1000000 UDF853 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF853_1 : ∀ i, i < 400 → PU gDF853 (rr 99754860 245139) 1000000 UDF853 (400 + i) :=
  chkU_ok gDF853 (rr 99754860 245139) 1000000 UDF853 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF853_2 : ∀ i, i < 400 → PU gDF853 (rr 99754860 245139) 1000000 UDF853 (800 + i) :=
  chkU_ok gDF853 (rr 99754860 245139) 1000000 UDF853 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF853_3 : ∀ i, i < 400 → PU gDF853 (rr 99754860 245139) 1000000 UDF853 (1200 + i) :=
  chkU_ok gDF853 (rr 99754860 245139) 1000000 UDF853 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF853_4 : ∀ i, i < 400 → PU gDF853 (rr 99754860 245139) 1000000 UDF853 (1600 + i) :=
  chkU_ok gDF853 (rr 99754860 245139) 1000000 UDF853 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF853_5 : ∀ i, i < 303 → PU gDF853 (rr 99754860 245139) 1000000 UDF853 (2000 + i) :=
  chkU_ok gDF853 (rr 99754860 245139) 1000000 UDF853 303 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF853_0 : ∀ i, i < 400 → PL gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 (0 + i) :=
  chkL_ok gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF853_1 : ∀ i, i < 400 → PL gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 (400 + i) :=
  chkL_ok gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF853_2 : ∀ i, i < 400 → PL gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 (800 + i) :=
  chkL_ok gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF853_3 : ∀ i, i < 400 → PL gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 (1200 + i) :=
  chkL_ok gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF853_4 : ∀ i, i < 400 → PL gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 (1600 + i) :=
  chkL_ok gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF853_5 : ∀ i, i < 303 → PL gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 (2000 + i) :=
  chkL_ok gDF853 (rr 99754860 245139) e0DF853 1000000 LDF853 303 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF853_0 : ∀ m, m < 2000 → TbOKF (4 * (-4911361 : ℤ) + 1) trDF853 stDF853 pdDF853 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF853_1 : ∀ i, i < 304 → TbOKF (4 * (-4911361 : ℤ) + 1) trDF853 stDF853 pdDF853 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF853_0 : Q.Le XDF853_0 (LwE gDF853 UDF853 LDF853 ADF853 250) := by unfold XDF853_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_1 : Q.Le XDF853_1 (LwS gDF853 (UDF853.drop 251) (LDF853.drop 251) (ADF853.drop 251) 251 250 XDF853_0) := by
  unfold XDF853_1 XDF853_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_2 : Q.Le XDF853_2 (LwS gDF853 (UDF853.drop 501) (LDF853.drop 501) (ADF853.drop 501) 501 250 XDF853_1) := by
  unfold XDF853_2 XDF853_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_3 : Q.Le XDF853_3 (LwS gDF853 (UDF853.drop 751) (LDF853.drop 751) (ADF853.drop 751) 751 250 XDF853_2) := by
  unfold XDF853_3 XDF853_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_4 : Q.Le XDF853_4 (LwS gDF853 (UDF853.drop 1001) (LDF853.drop 1001) (ADF853.drop 1001) 1001 250 XDF853_3) := by
  unfold XDF853_4 XDF853_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_5 : Q.Le XDF853_5 (LwS gDF853 (UDF853.drop 1251) (LDF853.drop 1251) (ADF853.drop 1251) 1251 250 XDF853_4) := by
  unfold XDF853_5 XDF853_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_6 : Q.Le XDF853_6 (LwS gDF853 (UDF853.drop 1501) (LDF853.drop 1501) (ADF853.drop 1501) 1501 250 XDF853_5) := by
  unfold XDF853_6 XDF853_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_7 : Q.Le XDF853_7 (LwS gDF853 (UDF853.drop 1751) (LDF853.drop 1751) (ADF853.drop 1751) 1751 250 XDF853_6) := by
  unfold XDF853_7 XDF853_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_8 : Q.Le XDF853_8 (LwS gDF853 (UDF853.drop 2001) (LDF853.drop 2001) (ADF853.drop 2001) 2001 250 XDF853_7) := by
  unfold XDF853_8 XDF853_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF853_9 : Q.Le XDF853_9 (LwS gDF853 (UDF853.drop 2251) (LDF853.drop 2251) (ADF853.drop 2251) 2251 53 XDF853_8) := by
  unfold XDF853_9 XDF853_8; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
