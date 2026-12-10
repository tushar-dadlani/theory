/-
  TDLean.Millennium.BSDCubeDerF547b -- kernel checks `tUDF547_0` … `lwFDF547_5` of `BSDCubeDerF547` (generated; see `BSDCubeDerF547`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF547a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF547_0 : ∀ i, i < 400 → PU gDF547 (rr 99617910 382089) 1000000 UDF547 (0 + i) :=
  chkU_ok gDF547 (rr 99617910 382089) 1000000 UDF547 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF547_1 : ∀ i, i < 400 → PU gDF547 (rr 99617910 382089) 1000000 UDF547 (400 + i) :=
  chkU_ok gDF547 (rr 99617910 382089) 1000000 UDF547 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF547_2 : ∀ i, i < 400 → PU gDF547 (rr 99617910 382089) 1000000 UDF547 (800 + i) :=
  chkU_ok gDF547 (rr 99617910 382089) 1000000 UDF547 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF547_3 : ∀ i, i < 276 → PU gDF547 (rr 99617910 382089) 1000000 UDF547 (1200 + i) :=
  chkU_ok gDF547 (rr 99617910 382089) 1000000 UDF547 276 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF547_0 : ∀ i, i < 400 → PL gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 (0 + i) :=
  chkL_ok gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF547_1 : ∀ i, i < 400 → PL gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 (400 + i) :=
  chkL_ok gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF547_2 : ∀ i, i < 400 → PL gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 (800 + i) :=
  chkL_ok gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF547_3 : ∀ i, i < 276 → PL gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 (1200 + i) :=
  chkL_ok gDF547 (rr 99617910 382089) e0DF547 1000000 LDF547 276 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF547_0 : ∀ m, m < 1477 → TbOKF (4 * (-2019661 : ℤ) + 1) trDF547 stDF547 pdDF547 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF547_0 : Q.Le XDF547_0 (LwE gDF547 UDF547 LDF547 ADF547 250) := by unfold XDF547_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF547_1 : Q.Le XDF547_1 (LwS gDF547 (UDF547.drop 251) (LDF547.drop 251) (ADF547.drop 251) 251 250 XDF547_0) := by
  unfold XDF547_1 XDF547_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF547_2 : Q.Le XDF547_2 (LwS gDF547 (UDF547.drop 501) (LDF547.drop 501) (ADF547.drop 501) 501 250 XDF547_1) := by
  unfold XDF547_2 XDF547_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF547_3 : Q.Le XDF547_3 (LwS gDF547 (UDF547.drop 751) (LDF547.drop 751) (ADF547.drop 751) 751 250 XDF547_2) := by
  unfold XDF547_3 XDF547_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF547_4 : Q.Le XDF547_4 (LwS gDF547 (UDF547.drop 1001) (LDF547.drop 1001) (ADF547.drop 1001) 1001 250 XDF547_3) := by
  unfold XDF547_4 XDF547_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF547_5 : Q.Le XDF547_5 (LwS gDF547 (UDF547.drop 1251) (LDF547.drop 1251) (ADF547.drop 1251) 1251 226 XDF547_4) := by
  unfold XDF547_5 XDF547_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
