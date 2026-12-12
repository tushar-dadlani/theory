/-
  TDLean.Millennium.BSDCubeDerF661b -- kernel checks `tUDF661_0` … `lwFDF661_12` of `BSDCubeDerF661` (generated; see `BSDCubeDerF661`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF661a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF661_0 : ∀ i, i < 400 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (0 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF661_1 : ∀ i, i < 400 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (400 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF661_2 : ∀ i, i < 400 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (800 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF661_3 : ∀ i, i < 400 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (1200 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF661_4 : ∀ i, i < 400 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (1600 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF661_5 : ∀ i, i < 400 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (2000 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF661_6 : ∀ i, i < 400 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (2400 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF661_7 : ∀ i, i < 291 → PU gDF661 (rr 99817364 182635) 1000000 UDF661 (2800 + i) :=
  chkU_ok gDF661 (rr 99817364 182635) 1000000 UDF661 291 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_0 : ∀ i, i < 400 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (0 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_1 : ∀ i, i < 400 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (400 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_2 : ∀ i, i < 400 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (800 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_3 : ∀ i, i < 400 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (1200 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_4 : ∀ i, i < 400 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (1600 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_5 : ∀ i, i < 400 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (2000 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_6 : ∀ i, i < 400 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (2400 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF661_7 : ∀ i, i < 291 → PL gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 (2800 + i) :=
  chkL_ok gDF661 (rr 99817364 182635) e0DF661 1000000 LDF661 291 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF661_0 : ∀ m, m < 2000 → TbOKF (4 * (-2949217 : ℤ) + 1) trDF661 stDF661 pdDF661 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF661_1 : ∀ i, i < 1092 → TbOKF (4 * (-2949217 : ℤ) + 1) trDF661 stDF661 pdDF661 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF661_0 : Q.Le XDF661_0 (LwE gDF661 UDF661 LDF661 ADF661 250) := by unfold XDF661_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_1 : Q.Le XDF661_1 (LwS gDF661 (UDF661.drop 251) (LDF661.drop 251) (ADF661.drop 251) 251 250 XDF661_0) := by
  unfold XDF661_1 XDF661_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_2 : Q.Le XDF661_2 (LwS gDF661 (UDF661.drop 501) (LDF661.drop 501) (ADF661.drop 501) 501 250 XDF661_1) := by
  unfold XDF661_2 XDF661_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_3 : Q.Le XDF661_3 (LwS gDF661 (UDF661.drop 751) (LDF661.drop 751) (ADF661.drop 751) 751 250 XDF661_2) := by
  unfold XDF661_3 XDF661_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_4 : Q.Le XDF661_4 (LwS gDF661 (UDF661.drop 1001) (LDF661.drop 1001) (ADF661.drop 1001) 1001 250 XDF661_3) := by
  unfold XDF661_4 XDF661_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_5 : Q.Le XDF661_5 (LwS gDF661 (UDF661.drop 1251) (LDF661.drop 1251) (ADF661.drop 1251) 1251 250 XDF661_4) := by
  unfold XDF661_5 XDF661_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_6 : Q.Le XDF661_6 (LwS gDF661 (UDF661.drop 1501) (LDF661.drop 1501) (ADF661.drop 1501) 1501 250 XDF661_5) := by
  unfold XDF661_6 XDF661_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_7 : Q.Le XDF661_7 (LwS gDF661 (UDF661.drop 1751) (LDF661.drop 1751) (ADF661.drop 1751) 1751 250 XDF661_6) := by
  unfold XDF661_7 XDF661_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_8 : Q.Le XDF661_8 (LwS gDF661 (UDF661.drop 2001) (LDF661.drop 2001) (ADF661.drop 2001) 2001 250 XDF661_7) := by
  unfold XDF661_8 XDF661_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_9 : Q.Le XDF661_9 (LwS gDF661 (UDF661.drop 2251) (LDF661.drop 2251) (ADF661.drop 2251) 2251 250 XDF661_8) := by
  unfold XDF661_9 XDF661_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_10 : Q.Le XDF661_10 (LwS gDF661 (UDF661.drop 2501) (LDF661.drop 2501) (ADF661.drop 2501) 2501 250 XDF661_9) := by
  unfold XDF661_10 XDF661_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_11 : Q.Le XDF661_11 (LwS gDF661 (UDF661.drop 2751) (LDF661.drop 2751) (ADF661.drop 2751) 2751 250 XDF661_10) := by
  unfold XDF661_11 XDF661_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF661_12 : Q.Le XDF661_12 (LwS gDF661 (UDF661.drop 3001) (LDF661.drop 3001) (ADF661.drop 3001) 3001 91 XDF661_11) := by
  unfold XDF661_12 XDF661_11; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
