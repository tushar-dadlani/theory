/-
  TDLean.Spectral.FirstZeroChk16S0

  ORACLE: spectral-theory/FirstZeroChk16.v (block 0 of `chk16`; no Rocq counterpart)

  Steps `0 … 31` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_0` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_0 : eqI (stepI 16 (13 / 6144) (A16 0) 0) (A16 1) = true := by
  decide +kernel
theorem st16_1 : eqI (stepI 16 (13 / 6144) (A16 1) 1) (A16 2) = true := by
  decide +kernel
theorem st16_2 : eqI (stepI 16 (13 / 6144) (A16 2) 2) (A16 3) = true := by
  decide +kernel
theorem st16_3 : eqI (stepI 16 (13 / 6144) (A16 3) 3) (A16 4) = true := by
  decide +kernel
theorem st16_4 : eqI (stepI 16 (13 / 6144) (A16 4) 4) (A16 5) = true := by
  decide +kernel
theorem st16_5 : eqI (stepI 16 (13 / 6144) (A16 5) 5) (A16 6) = true := by
  decide +kernel
theorem st16_6 : eqI (stepI 16 (13 / 6144) (A16 6) 6) (A16 7) = true := by
  decide +kernel
theorem st16_7 : eqI (stepI 16 (13 / 6144) (A16 7) 7) (A16 8) = true := by
  decide +kernel
theorem st16_8 : eqI (stepI 16 (13 / 6144) (A16 8) 8) (A16 9) = true := by
  decide +kernel
theorem st16_9 : eqI (stepI 16 (13 / 6144) (A16 9) 9) (A16 10) = true := by
  decide +kernel
theorem st16_10 : eqI (stepI 16 (13 / 6144) (A16 10) 10) (A16 11) = true := by
  decide +kernel
theorem st16_11 : eqI (stepI 16 (13 / 6144) (A16 11) 11) (A16 12) = true := by
  decide +kernel
theorem st16_12 : eqI (stepI 16 (13 / 6144) (A16 12) 12) (A16 13) = true := by
  decide +kernel
theorem st16_13 : eqI (stepI 16 (13 / 6144) (A16 13) 13) (A16 14) = true := by
  decide +kernel
theorem st16_14 : eqI (stepI 16 (13 / 6144) (A16 14) 14) (A16 15) = true := by
  decide +kernel
theorem st16_15 : eqI (stepI 16 (13 / 6144) (A16 15) 15) (A16 16) = true := by
  decide +kernel
theorem st16_16 : eqI (stepI 16 (13 / 6144) (A16 16) 16) (A16 17) = true := by
  decide +kernel
theorem st16_17 : eqI (stepI 16 (13 / 6144) (A16 17) 17) (A16 18) = true := by
  decide +kernel
theorem st16_18 : eqI (stepI 16 (13 / 6144) (A16 18) 18) (A16 19) = true := by
  decide +kernel
theorem st16_19 : eqI (stepI 16 (13 / 6144) (A16 19) 19) (A16 20) = true := by
  decide +kernel
theorem st16_20 : eqI (stepI 16 (13 / 6144) (A16 20) 20) (A16 21) = true := by
  decide +kernel
theorem st16_21 : eqI (stepI 16 (13 / 6144) (A16 21) 21) (A16 22) = true := by
  decide +kernel
theorem st16_22 : eqI (stepI 16 (13 / 6144) (A16 22) 22) (A16 23) = true := by
  decide +kernel
theorem st16_23 : eqI (stepI 16 (13 / 6144) (A16 23) 23) (A16 24) = true := by
  decide +kernel
theorem st16_24 : eqI (stepI 16 (13 / 6144) (A16 24) 24) (A16 25) = true := by
  decide +kernel
theorem st16_25 : eqI (stepI 16 (13 / 6144) (A16 25) 25) (A16 26) = true := by
  decide +kernel
theorem st16_26 : eqI (stepI 16 (13 / 6144) (A16 26) 26) (A16 27) = true := by
  decide +kernel
theorem st16_27 : eqI (stepI 16 (13 / 6144) (A16 27) 27) (A16 28) = true := by
  decide +kernel
theorem st16_28 : eqI (stepI 16 (13 / 6144) (A16 28) 28) (A16 29) = true := by
  decide +kernel
theorem st16_29 : eqI (stepI 16 (13 / 6144) (A16 29) 29) (A16 30) = true := by
  decide +kernel
theorem st16_30 : eqI (stepI 16 (13 / 6144) (A16 30) 30) (A16 31) = true := by
  decide +kernel
theorem st16_31 : eqI (stepI 16 (13 / 6144) (A16 31) 31) (A16 32) = true := by
  decide +kernel

/-- Steps `0 … 31`. -/
theorem steps16_0 : stepsOk 16 (13 / 6144) A16 0 32 = true := by
  refine stepsOk_cons _ _ _ 0 31 st16_0 ?_
  refine stepsOk_cons _ _ _ 1 30 st16_1 ?_
  refine stepsOk_cons _ _ _ 2 29 st16_2 ?_
  refine stepsOk_cons _ _ _ 3 28 st16_3 ?_
  refine stepsOk_cons _ _ _ 4 27 st16_4 ?_
  refine stepsOk_cons _ _ _ 5 26 st16_5 ?_
  refine stepsOk_cons _ _ _ 6 25 st16_6 ?_
  refine stepsOk_cons _ _ _ 7 24 st16_7 ?_
  refine stepsOk_cons _ _ _ 8 23 st16_8 ?_
  refine stepsOk_cons _ _ _ 9 22 st16_9 ?_
  refine stepsOk_cons _ _ _ 10 21 st16_10 ?_
  refine stepsOk_cons _ _ _ 11 20 st16_11 ?_
  refine stepsOk_cons _ _ _ 12 19 st16_12 ?_
  refine stepsOk_cons _ _ _ 13 18 st16_13 ?_
  refine stepsOk_cons _ _ _ 14 17 st16_14 ?_
  refine stepsOk_cons _ _ _ 15 16 st16_15 ?_
  refine stepsOk_cons _ _ _ 16 15 st16_16 ?_
  refine stepsOk_cons _ _ _ 17 14 st16_17 ?_
  refine stepsOk_cons _ _ _ 18 13 st16_18 ?_
  refine stepsOk_cons _ _ _ 19 12 st16_19 ?_
  refine stepsOk_cons _ _ _ 20 11 st16_20 ?_
  refine stepsOk_cons _ _ _ 21 10 st16_21 ?_
  refine stepsOk_cons _ _ _ 22 9 st16_22 ?_
  refine stepsOk_cons _ _ _ 23 8 st16_23 ?_
  refine stepsOk_cons _ _ _ 24 7 st16_24 ?_
  refine stepsOk_cons _ _ _ 25 6 st16_25 ?_
  refine stepsOk_cons _ _ _ 26 5 st16_26 ?_
  refine stepsOk_cons _ _ _ 27 4 st16_27 ?_
  refine stepsOk_cons _ _ _ 28 3 st16_28 ?_
  refine stepsOk_cons _ _ _ 29 2 st16_29 ?_
  refine stepsOk_cons _ _ _ 30 1 st16_30 ?_
  exact stepsOk_cons _ _ _ 31 0 st16_31 rfl

end TDLean.Spectral.FirstZeroChk16
