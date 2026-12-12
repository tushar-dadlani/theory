/-
  TDLean.Millennium.BSDCubeDerF1259c -- kernel checks `lwFDF1259_9` … `lwFDF1259_28` of `BSDCubeDerF1259` (generated; see `BSDCubeDerF1259`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1259a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1259_9 : Q.Le XDF1259_9 (LwS gDF1259 (UDF1259.drop 2251) (LDF1259.drop 2251) (ADF1259.drop 2251) 2251 250 XDF1259_8) := by
  unfold XDF1259_9 XDF1259_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_10 : Q.Le XDF1259_10 (LwS gDF1259 (UDF1259.drop 2501) (LDF1259.drop 2501) (ADF1259.drop 2501) 2501 250 XDF1259_9) := by
  unfold XDF1259_10 XDF1259_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_11 : Q.Le XDF1259_11 (LwS gDF1259 (UDF1259.drop 2751) (LDF1259.drop 2751) (ADF1259.drop 2751) 2751 250 XDF1259_10) := by
  unfold XDF1259_11 XDF1259_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_12 : Q.Le XDF1259_12 (LwS gDF1259 (UDF1259.drop 3001) (LDF1259.drop 3001) (ADF1259.drop 3001) 3001 250 XDF1259_11) := by
  unfold XDF1259_12 XDF1259_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_13 : Q.Le XDF1259_13 (LwS gDF1259 (UDF1259.drop 3251) (LDF1259.drop 3251) (ADF1259.drop 3251) 3251 250 XDF1259_12) := by
  unfold XDF1259_13 XDF1259_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_14 : Q.Le XDF1259_14 (LwS gDF1259 (UDF1259.drop 3501) (LDF1259.drop 3501) (ADF1259.drop 3501) 3501 250 XDF1259_13) := by
  unfold XDF1259_14 XDF1259_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_15 : Q.Le XDF1259_15 (LwS gDF1259 (UDF1259.drop 3751) (LDF1259.drop 3751) (ADF1259.drop 3751) 3751 250 XDF1259_14) := by
  unfold XDF1259_15 XDF1259_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_16 : Q.Le XDF1259_16 (LwS gDF1259 (UDF1259.drop 4001) (LDF1259.drop 4001) (ADF1259.drop 4001) 4001 250 XDF1259_15) := by
  unfold XDF1259_16 XDF1259_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_17 : Q.Le XDF1259_17 (LwS gDF1259 (UDF1259.drop 4251) (LDF1259.drop 4251) (ADF1259.drop 4251) 4251 250 XDF1259_16) := by
  unfold XDF1259_17 XDF1259_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_18 : Q.Le XDF1259_18 (LwS gDF1259 (UDF1259.drop 4501) (LDF1259.drop 4501) (ADF1259.drop 4501) 4501 250 XDF1259_17) := by
  unfold XDF1259_18 XDF1259_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_19 : Q.Le XDF1259_19 (LwS gDF1259 (UDF1259.drop 4751) (LDF1259.drop 4751) (ADF1259.drop 4751) 4751 250 XDF1259_18) := by
  unfold XDF1259_19 XDF1259_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_20 : Q.Le XDF1259_20 (LwS gDF1259 (UDF1259.drop 5001) (LDF1259.drop 5001) (ADF1259.drop 5001) 5001 250 XDF1259_19) := by
  unfold XDF1259_20 XDF1259_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_21 : Q.Le XDF1259_21 (LwS gDF1259 (UDF1259.drop 5251) (LDF1259.drop 5251) (ADF1259.drop 5251) 5251 250 XDF1259_20) := by
  unfold XDF1259_21 XDF1259_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_22 : Q.Le XDF1259_22 (LwS gDF1259 (UDF1259.drop 5501) (LDF1259.drop 5501) (ADF1259.drop 5501) 5501 250 XDF1259_21) := by
  unfold XDF1259_22 XDF1259_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_23 : Q.Le XDF1259_23 (LwS gDF1259 (UDF1259.drop 5751) (LDF1259.drop 5751) (ADF1259.drop 5751) 5751 250 XDF1259_22) := by
  unfold XDF1259_23 XDF1259_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_24 : Q.Le XDF1259_24 (LwS gDF1259 (UDF1259.drop 6001) (LDF1259.drop 6001) (ADF1259.drop 6001) 6001 250 XDF1259_23) := by
  unfold XDF1259_24 XDF1259_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_25 : Q.Le XDF1259_25 (LwS gDF1259 (UDF1259.drop 6251) (LDF1259.drop 6251) (ADF1259.drop 6251) 6251 250 XDF1259_24) := by
  unfold XDF1259_25 XDF1259_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_26 : Q.Le XDF1259_26 (LwS gDF1259 (UDF1259.drop 6501) (LDF1259.drop 6501) (ADF1259.drop 6501) 6501 250 XDF1259_25) := by
  unfold XDF1259_26 XDF1259_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_27 : Q.Le XDF1259_27 (LwS gDF1259 (UDF1259.drop 6751) (LDF1259.drop 6751) (ADF1259.drop 6751) 6751 250 XDF1259_26) := by
  unfold XDF1259_27 XDF1259_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_28 : Q.Le XDF1259_28 (LwS gDF1259 (UDF1259.drop 7001) (LDF1259.drop 7001) (ADF1259.drop 7001) 7001 196 XDF1259_27) := by
  unfold XDF1259_28 XDF1259_27; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
