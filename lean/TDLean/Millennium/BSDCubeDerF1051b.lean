/-
  TDLean.Millennium.BSDCubeDerF1051b -- kernel checks `tUDF1051_0` … `lwFDF1051_4` of `BSDCubeDerF1051` (generated; see `BSDCubeDerF1051`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1051a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1051_0 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (0 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_1 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (400 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_2 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (800 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_3 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (1200 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_4 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (1600 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_5 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (2000 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_6 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (2400 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_7 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (2800 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_8 : ∀ i, i < 400 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (3200 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1051_9 : ∀ i, i < 183 → PU gDF1051 (rr 99800958 199041) 1000000 UDF1051 (3600 + i) :=
  chkU_ok gDF1051 (rr 99800958 199041) 1000000 UDF1051 183 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_0 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (0 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_1 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (400 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_2 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (800 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_3 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (1200 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_4 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (1600 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_5 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (2000 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_6 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (2400 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_7 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (2800 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_8 : ∀ i, i < 400 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (3200 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1051_9 : ∀ i, i < 183 → PL gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 (3600 + i) :=
  chkL_ok gDF1051 (rr 99800958 199041) e0DF1051 1000000 LDF1051 183 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1051_0 : ∀ m, m < 2000 → TbOKF (4 * (-7456057 : ℤ) + 1) trDF1051 stDF1051 pdDF1051 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1051_1 : ∀ i, i < 1784 → TbOKF (4 * (-7456057 : ℤ) + 1) trDF1051 stDF1051 pdDF1051 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1051_0 : Q.Le XDF1051_0 (LwE gDF1051 UDF1051 LDF1051 ADF1051 250) := by unfold XDF1051_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_1 : Q.Le XDF1051_1 (LwS gDF1051 (UDF1051.drop 251) (LDF1051.drop 251) (ADF1051.drop 251) 251 250 XDF1051_0) := by
  unfold XDF1051_1 XDF1051_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_2 : Q.Le XDF1051_2 (LwS gDF1051 (UDF1051.drop 501) (LDF1051.drop 501) (ADF1051.drop 501) 501 250 XDF1051_1) := by
  unfold XDF1051_2 XDF1051_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_3 : Q.Le XDF1051_3 (LwS gDF1051 (UDF1051.drop 751) (LDF1051.drop 751) (ADF1051.drop 751) 751 250 XDF1051_2) := by
  unfold XDF1051_3 XDF1051_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_4 : Q.Le XDF1051_4 (LwS gDF1051 (UDF1051.drop 1001) (LDF1051.drop 1001) (ADF1051.drop 1001) 1001 250 XDF1051_3) := by
  unfold XDF1051_4 XDF1051_3; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
