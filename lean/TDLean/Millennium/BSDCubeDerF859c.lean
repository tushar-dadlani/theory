/-
  TDLean.Millennium.BSDCubeDerF859c -- kernel checks `lwFDF859_5` … `lwFDF859_17` of `BSDCubeDerF859` (generated; see `BSDCubeDerF859`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF859a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF859_5 : Q.Le XDF859_5 (LwS gDF859 (UDF859.drop 1251) (LDF859.drop 1251) (ADF859.drop 1251) 1251 250 XDF859_4) := by
  unfold XDF859_5 XDF859_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_6 : Q.Le XDF859_6 (LwS gDF859 (UDF859.drop 1501) (LDF859.drop 1501) (ADF859.drop 1501) 1501 250 XDF859_5) := by
  unfold XDF859_6 XDF859_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_7 : Q.Le XDF859_7 (LwS gDF859 (UDF859.drop 1751) (LDF859.drop 1751) (ADF859.drop 1751) 1751 250 XDF859_6) := by
  unfold XDF859_7 XDF859_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_8 : Q.Le XDF859_8 (LwS gDF859 (UDF859.drop 2001) (LDF859.drop 2001) (ADF859.drop 2001) 2001 250 XDF859_7) := by
  unfold XDF859_8 XDF859_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_9 : Q.Le XDF859_9 (LwS gDF859 (UDF859.drop 2251) (LDF859.drop 2251) (ADF859.drop 2251) 2251 250 XDF859_8) := by
  unfold XDF859_9 XDF859_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_10 : Q.Le XDF859_10 (LwS gDF859 (UDF859.drop 2501) (LDF859.drop 2501) (ADF859.drop 2501) 2501 250 XDF859_9) := by
  unfold XDF859_10 XDF859_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_11 : Q.Le XDF859_11 (LwS gDF859 (UDF859.drop 2751) (LDF859.drop 2751) (ADF859.drop 2751) 2751 250 XDF859_10) := by
  unfold XDF859_11 XDF859_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_12 : Q.Le XDF859_12 (LwS gDF859 (UDF859.drop 3001) (LDF859.drop 3001) (ADF859.drop 3001) 3001 250 XDF859_11) := by
  unfold XDF859_12 XDF859_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_13 : Q.Le XDF859_13 (LwS gDF859 (UDF859.drop 3251) (LDF859.drop 3251) (ADF859.drop 3251) 3251 250 XDF859_12) := by
  unfold XDF859_13 XDF859_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_14 : Q.Le XDF859_14 (LwS gDF859 (UDF859.drop 3501) (LDF859.drop 3501) (ADF859.drop 3501) 3501 250 XDF859_13) := by
  unfold XDF859_14 XDF859_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_15 : Q.Le XDF859_15 (LwS gDF859 (UDF859.drop 3751) (LDF859.drop 3751) (ADF859.drop 3751) 3751 250 XDF859_14) := by
  unfold XDF859_15 XDF859_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_16 : Q.Le XDF859_16 (LwS gDF859 (UDF859.drop 4001) (LDF859.drop 4001) (ADF859.drop 4001) 4001 250 XDF859_15) := by
  unfold XDF859_16 XDF859_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF859_17 : Q.Le XDF859_17 (LwS gDF859 (UDF859.drop 4251) (LDF859.drop 4251) (ADF859.drop 4251) 4251 213 XDF859_16) := by
  unfold XDF859_17 XDF859_16; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
