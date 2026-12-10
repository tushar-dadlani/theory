/-
  TDLean.Millennium.BSDCubeDerF619b -- kernel checks `tUDF619_0` … `lwFDF619_5` of `BSDCubeDerF619` (generated; see `BSDCubeDerF619`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF619a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF619_0 : ∀ i, i < 400 → PU gDF619 (rr 99662284 337715) 1000000 UDF619 (0 + i) :=
  chkU_ok gDF619 (rr 99662284 337715) 1000000 UDF619 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF619_1 : ∀ i, i < 400 → PU gDF619 (rr 99662284 337715) 1000000 UDF619 (400 + i) :=
  chkU_ok gDF619 (rr 99662284 337715) 1000000 UDF619 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF619_2 : ∀ i, i < 400 → PU gDF619 (rr 99662284 337715) 1000000 UDF619 (800 + i) :=
  chkU_ok gDF619 (rr 99662284 337715) 1000000 UDF619 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF619_3 : ∀ i, i < 285 → PU gDF619 (rr 99662284 337715) 1000000 UDF619 (1200 + i) :=
  chkU_ok gDF619 (rr 99662284 337715) 1000000 UDF619 285 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF619_0 : ∀ i, i < 400 → PL gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 (0 + i) :=
  chkL_ok gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF619_1 : ∀ i, i < 400 → PL gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 (400 + i) :=
  chkL_ok gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF619_2 : ∀ i, i < 400 → PL gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 (800 + i) :=
  chkL_ok gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF619_3 : ∀ i, i < 285 → PL gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 (1200 + i) :=
  chkL_ok gDF619 (rr 99662284 337715) e0DF619 1000000 LDF619 285 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF619_0 : ∀ m, m < 1486 → TbOKF (4 * (-2586337 : ℤ) + 1) trDF619 stDF619 pdDF619 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF619_0 : Q.Le XDF619_0 (LwE gDF619 UDF619 LDF619 ADF619 250) := by unfold XDF619_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF619_1 : Q.Le XDF619_1 (LwS gDF619 (UDF619.drop 251) (LDF619.drop 251) (ADF619.drop 251) 251 250 XDF619_0) := by
  unfold XDF619_1 XDF619_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF619_2 : Q.Le XDF619_2 (LwS gDF619 (UDF619.drop 501) (LDF619.drop 501) (ADF619.drop 501) 501 250 XDF619_1) := by
  unfold XDF619_2 XDF619_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF619_3 : Q.Le XDF619_3 (LwS gDF619 (UDF619.drop 751) (LDF619.drop 751) (ADF619.drop 751) 751 250 XDF619_2) := by
  unfold XDF619_3 XDF619_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF619_4 : Q.Le XDF619_4 (LwS gDF619 (UDF619.drop 1001) (LDF619.drop 1001) (ADF619.drop 1001) 1001 250 XDF619_3) := by
  unfold XDF619_4 XDF619_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF619_5 : Q.Le XDF619_5 (LwS gDF619 (UDF619.drop 1251) (LDF619.drop 1251) (ADF619.drop 1251) 1251 235 XDF619_4) := by
  unfold XDF619_5 XDF619_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
