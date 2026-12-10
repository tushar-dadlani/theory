/-
  TDLean.Millennium.BSDCubeDerF673b -- kernel checks `tUDF673_0` … `lwFDF673_7` of `BSDCubeDerF673` (generated; see `BSDCubeDerF673`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF673a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF673_0 : ∀ i, i < 400 → PU gDF673 (rr 99689406 310593) 1000000 UDF673 (0 + i) :=
  chkU_ok gDF673 (rr 99689406 310593) 1000000 UDF673 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF673_1 : ∀ i, i < 400 → PU gDF673 (rr 99689406 310593) 1000000 UDF673 (400 + i) :=
  chkU_ok gDF673 (rr 99689406 310593) 1000000 UDF673 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF673_2 : ∀ i, i < 400 → PU gDF673 (rr 99689406 310593) 1000000 UDF673 (800 + i) :=
  chkU_ok gDF673 (rr 99689406 310593) 1000000 UDF673 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF673_3 : ∀ i, i < 400 → PU gDF673 (rr 99689406 310593) 1000000 UDF673 (1200 + i) :=
  chkU_ok gDF673 (rr 99689406 310593) 1000000 UDF673 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF673_4 : ∀ i, i < 217 → PU gDF673 (rr 99689406 310593) 1000000 UDF673 (1600 + i) :=
  chkU_ok gDF673 (rr 99689406 310593) 1000000 UDF673 217 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF673_0 : ∀ i, i < 400 → PL gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 (0 + i) :=
  chkL_ok gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF673_1 : ∀ i, i < 400 → PL gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 (400 + i) :=
  chkL_ok gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF673_2 : ∀ i, i < 400 → PL gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 (800 + i) :=
  chkL_ok gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF673_3 : ∀ i, i < 400 → PL gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 (1200 + i) :=
  chkL_ok gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF673_4 : ∀ i, i < 217 → PL gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 (1600 + i) :=
  chkL_ok gDF673 (rr 99689406 310593) e0DF673 1000000 LDF673 217 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF673_0 : ∀ m, m < 1818 → TbOKF (4 * (-3057271 : ℤ) + 1) trDF673 stDF673 pdDF673 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF673_0 : Q.Le XDF673_0 (LwE gDF673 UDF673 LDF673 ADF673 250) := by unfold XDF673_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF673_1 : Q.Le XDF673_1 (LwS gDF673 (UDF673.drop 251) (LDF673.drop 251) (ADF673.drop 251) 251 250 XDF673_0) := by
  unfold XDF673_1 XDF673_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF673_2 : Q.Le XDF673_2 (LwS gDF673 (UDF673.drop 501) (LDF673.drop 501) (ADF673.drop 501) 501 250 XDF673_1) := by
  unfold XDF673_2 XDF673_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF673_3 : Q.Le XDF673_3 (LwS gDF673 (UDF673.drop 751) (LDF673.drop 751) (ADF673.drop 751) 751 250 XDF673_2) := by
  unfold XDF673_3 XDF673_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF673_4 : Q.Le XDF673_4 (LwS gDF673 (UDF673.drop 1001) (LDF673.drop 1001) (ADF673.drop 1001) 1001 250 XDF673_3) := by
  unfold XDF673_4 XDF673_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF673_5 : Q.Le XDF673_5 (LwS gDF673 (UDF673.drop 1251) (LDF673.drop 1251) (ADF673.drop 1251) 1251 250 XDF673_4) := by
  unfold XDF673_5 XDF673_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF673_6 : Q.Le XDF673_6 (LwS gDF673 (UDF673.drop 1501) (LDF673.drop 1501) (ADF673.drop 1501) 1501 250 XDF673_5) := by
  unfold XDF673_6 XDF673_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF673_7 : Q.Le XDF673_7 (LwS gDF673 (UDF673.drop 1751) (LDF673.drop 1751) (ADF673.drop 1751) 1751 67 XDF673_6) := by
  unfold XDF673_7 XDF673_6; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
