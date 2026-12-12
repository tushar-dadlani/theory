/-
  TDLean.Millennium.BSDCubeDerF1321b -- kernel checks `tUDF1321_0` … `lwFDF1321_4` of `BSDCubeDerF1321` (generated; see `BSDCubeDerF1321`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1321a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1321_0 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (0 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_1 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (400 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_2 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (800 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_3 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (1200 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_4 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (1600 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_5 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (2000 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_6 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (2400 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_7 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (2800 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_8 : ∀ i, i < 400 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (3200 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1321_9 : ∀ i, i < 362 → PU gDF1321 (rr 99841644 158355) 1000000 UDF1321 (3600 + i) :=
  chkU_ok gDF1321 (rr 99841644 158355) 1000000 UDF1321 362 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_0 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (0 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_1 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (400 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_2 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (800 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_3 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (1200 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_4 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (1600 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_5 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (2000 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_6 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (2400 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_7 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (2800 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_8 : ∀ i, i < 400 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (3200 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1321_9 : ∀ i, i < 362 → PL gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 (3600 + i) :=
  chkL_ok gDF1321 (rr 99841644 158355) e0DF1321 1000000 LDF1321 362 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1321_0 : ∀ m, m < 2000 → TbOKF (4 * (-11779027 : ℤ) + 1) trDF1321 stDF1321 pdDF1321 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1321_1 : ∀ i, i < 1963 → TbOKF (4 * (-11779027 : ℤ) + 1) trDF1321 stDF1321 pdDF1321 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1321_0 : Q.Le XDF1321_0 (LwE gDF1321 UDF1321 LDF1321 ADF1321 250) := by unfold XDF1321_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_1 : Q.Le XDF1321_1 (LwS gDF1321 (UDF1321.drop 251) (LDF1321.drop 251) (ADF1321.drop 251) 251 250 XDF1321_0) := by
  unfold XDF1321_1 XDF1321_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_2 : Q.Le XDF1321_2 (LwS gDF1321 (UDF1321.drop 501) (LDF1321.drop 501) (ADF1321.drop 501) 501 250 XDF1321_1) := by
  unfold XDF1321_2 XDF1321_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_3 : Q.Le XDF1321_3 (LwS gDF1321 (UDF1321.drop 751) (LDF1321.drop 751) (ADF1321.drop 751) 751 250 XDF1321_2) := by
  unfold XDF1321_3 XDF1321_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_4 : Q.Le XDF1321_4 (LwS gDF1321 (UDF1321.drop 1001) (LDF1321.drop 1001) (ADF1321.drop 1001) 1001 250 XDF1321_3) := by
  unfold XDF1321_4 XDF1321_3; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
