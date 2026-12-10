/-
  TDLean.Millennium.BSDCubeDerF907b -- kernel checks `tUDF907_0` … `lwFDF907_9` of `BSDCubeDerF907` (generated; see `BSDCubeDerF907`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF907a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF907_0 : ∀ i, i < 400 → PU gDF907 (rr 99769485 230514) 1000000 UDF907 (0 + i) :=
  chkU_ok gDF907 (rr 99769485 230514) 1000000 UDF907 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF907_1 : ∀ i, i < 400 → PU gDF907 (rr 99769485 230514) 1000000 UDF907 (400 + i) :=
  chkU_ok gDF907 (rr 99769485 230514) 1000000 UDF907 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF907_2 : ∀ i, i < 400 → PU gDF907 (rr 99769485 230514) 1000000 UDF907 (800 + i) :=
  chkU_ok gDF907 (rr 99769485 230514) 1000000 UDF907 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF907_3 : ∀ i, i < 400 → PU gDF907 (rr 99769485 230514) 1000000 UDF907 (1200 + i) :=
  chkU_ok gDF907 (rr 99769485 230514) 1000000 UDF907 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF907_4 : ∀ i, i < 400 → PU gDF907 (rr 99769485 230514) 1000000 UDF907 (1600 + i) :=
  chkU_ok gDF907 (rr 99769485 230514) 1000000 UDF907 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF907_5 : ∀ i, i < 400 → PU gDF907 (rr 99769485 230514) 1000000 UDF907 (2000 + i) :=
  chkU_ok gDF907 (rr 99769485 230514) 1000000 UDF907 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF907_6 : ∀ i, i < 48 → PU gDF907 (rr 99769485 230514) 1000000 UDF907 (2400 + i) :=
  chkU_ok gDF907 (rr 99769485 230514) 1000000 UDF907 48 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF907_0 : ∀ i, i < 400 → PL gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 (0 + i) :=
  chkL_ok gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF907_1 : ∀ i, i < 400 → PL gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 (400 + i) :=
  chkL_ok gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF907_2 : ∀ i, i < 400 → PL gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 (800 + i) :=
  chkL_ok gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF907_3 : ∀ i, i < 400 → PL gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 (1200 + i) :=
  chkL_ok gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF907_4 : ∀ i, i < 400 → PL gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 (1600 + i) :=
  chkL_ok gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF907_5 : ∀ i, i < 400 → PL gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 (2000 + i) :=
  chkL_ok gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF907_6 : ∀ i, i < 48 → PL gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 (2400 + i) :=
  chkL_ok gDF907 (rr 99769485 230514) e0DF907 1000000 LDF907 48 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF907_0 : ∀ m, m < 2000 → TbOKF (4 * (-5552881 : ℤ) + 1) trDF907 stDF907 pdDF907 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF907_1 : ∀ i, i < 449 → TbOKF (4 * (-5552881 : ℤ) + 1) trDF907 stDF907 pdDF907 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF907_0 : Q.Le XDF907_0 (LwE gDF907 UDF907 LDF907 ADF907 250) := by unfold XDF907_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_1 : Q.Le XDF907_1 (LwS gDF907 (UDF907.drop 251) (LDF907.drop 251) (ADF907.drop 251) 251 250 XDF907_0) := by
  unfold XDF907_1 XDF907_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_2 : Q.Le XDF907_2 (LwS gDF907 (UDF907.drop 501) (LDF907.drop 501) (ADF907.drop 501) 501 250 XDF907_1) := by
  unfold XDF907_2 XDF907_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_3 : Q.Le XDF907_3 (LwS gDF907 (UDF907.drop 751) (LDF907.drop 751) (ADF907.drop 751) 751 250 XDF907_2) := by
  unfold XDF907_3 XDF907_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_4 : Q.Le XDF907_4 (LwS gDF907 (UDF907.drop 1001) (LDF907.drop 1001) (ADF907.drop 1001) 1001 250 XDF907_3) := by
  unfold XDF907_4 XDF907_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_5 : Q.Le XDF907_5 (LwS gDF907 (UDF907.drop 1251) (LDF907.drop 1251) (ADF907.drop 1251) 1251 250 XDF907_4) := by
  unfold XDF907_5 XDF907_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_6 : Q.Le XDF907_6 (LwS gDF907 (UDF907.drop 1501) (LDF907.drop 1501) (ADF907.drop 1501) 1501 250 XDF907_5) := by
  unfold XDF907_6 XDF907_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_7 : Q.Le XDF907_7 (LwS gDF907 (UDF907.drop 1751) (LDF907.drop 1751) (ADF907.drop 1751) 1751 250 XDF907_6) := by
  unfold XDF907_7 XDF907_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_8 : Q.Le XDF907_8 (LwS gDF907 (UDF907.drop 2001) (LDF907.drop 2001) (ADF907.drop 2001) 2001 250 XDF907_7) := by
  unfold XDF907_8 XDF907_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF907_9 : Q.Le XDF907_9 (LwS gDF907 (UDF907.drop 2251) (LDF907.drop 2251) (ADF907.drop 2251) 2251 198 XDF907_8) := by
  unfold XDF907_9 XDF907_8; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
