/-
  TDLean.Spectral.FirstZeroChk16S1

  ORACLE: spectral-theory/FirstZeroChk16.v (block 1 of `chk16`; no Rocq counterpart)

  Steps `32 … 63` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_1` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_32 : eqI (stepI 16 (13 / 6144) (A16 32) 32) (A16 33) = true := by
  decide +kernel
theorem st16_33 : eqI (stepI 16 (13 / 6144) (A16 33) 33) (A16 34) = true := by
  decide +kernel
theorem st16_34 : eqI (stepI 16 (13 / 6144) (A16 34) 34) (A16 35) = true := by
  decide +kernel
theorem st16_35 : eqI (stepI 16 (13 / 6144) (A16 35) 35) (A16 36) = true := by
  decide +kernel
theorem st16_36 : eqI (stepI 16 (13 / 6144) (A16 36) 36) (A16 37) = true := by
  decide +kernel
theorem st16_37 : eqI (stepI 16 (13 / 6144) (A16 37) 37) (A16 38) = true := by
  decide +kernel
theorem st16_38 : eqI (stepI 16 (13 / 6144) (A16 38) 38) (A16 39) = true := by
  decide +kernel
theorem st16_39 : eqI (stepI 16 (13 / 6144) (A16 39) 39) (A16 40) = true := by
  decide +kernel
theorem st16_40 : eqI (stepI 16 (13 / 6144) (A16 40) 40) (A16 41) = true := by
  decide +kernel
theorem st16_41 : eqI (stepI 16 (13 / 6144) (A16 41) 41) (A16 42) = true := by
  decide +kernel
theorem st16_42 : eqI (stepI 16 (13 / 6144) (A16 42) 42) (A16 43) = true := by
  decide +kernel
theorem st16_43 : eqI (stepI 16 (13 / 6144) (A16 43) 43) (A16 44) = true := by
  decide +kernel
theorem st16_44 : eqI (stepI 16 (13 / 6144) (A16 44) 44) (A16 45) = true := by
  decide +kernel
theorem st16_45 : eqI (stepI 16 (13 / 6144) (A16 45) 45) (A16 46) = true := by
  decide +kernel
theorem st16_46 : eqI (stepI 16 (13 / 6144) (A16 46) 46) (A16 47) = true := by
  decide +kernel
theorem st16_47 : eqI (stepI 16 (13 / 6144) (A16 47) 47) (A16 48) = true := by
  decide +kernel
theorem st16_48 : eqI (stepI 16 (13 / 6144) (A16 48) 48) (A16 49) = true := by
  decide +kernel
theorem st16_49 : eqI (stepI 16 (13 / 6144) (A16 49) 49) (A16 50) = true := by
  decide +kernel
theorem st16_50 : eqI (stepI 16 (13 / 6144) (A16 50) 50) (A16 51) = true := by
  decide +kernel
theorem st16_51 : eqI (stepI 16 (13 / 6144) (A16 51) 51) (A16 52) = true := by
  decide +kernel
theorem st16_52 : eqI (stepI 16 (13 / 6144) (A16 52) 52) (A16 53) = true := by
  decide +kernel
theorem st16_53 : eqI (stepI 16 (13 / 6144) (A16 53) 53) (A16 54) = true := by
  decide +kernel
theorem st16_54 : eqI (stepI 16 (13 / 6144) (A16 54) 54) (A16 55) = true := by
  decide +kernel
theorem st16_55 : eqI (stepI 16 (13 / 6144) (A16 55) 55) (A16 56) = true := by
  decide +kernel
theorem st16_56 : eqI (stepI 16 (13 / 6144) (A16 56) 56) (A16 57) = true := by
  decide +kernel
theorem st16_57 : eqI (stepI 16 (13 / 6144) (A16 57) 57) (A16 58) = true := by
  decide +kernel
theorem st16_58 : eqI (stepI 16 (13 / 6144) (A16 58) 58) (A16 59) = true := by
  decide +kernel
theorem st16_59 : eqI (stepI 16 (13 / 6144) (A16 59) 59) (A16 60) = true := by
  decide +kernel
theorem st16_60 : eqI (stepI 16 (13 / 6144) (A16 60) 60) (A16 61) = true := by
  decide +kernel
theorem st16_61 : eqI (stepI 16 (13 / 6144) (A16 61) 61) (A16 62) = true := by
  decide +kernel
theorem st16_62 : eqI (stepI 16 (13 / 6144) (A16 62) 62) (A16 63) = true := by
  decide +kernel
theorem st16_63 : eqI (stepI 16 (13 / 6144) (A16 63) 63) (A16 64) = true := by
  decide +kernel

/-- Steps `32 … 63`. -/
theorem steps16_1 : stepsOk 16 (13 / 6144) A16 32 32 = true := by
  refine stepsOk_cons _ _ _ 32 31 st16_32 ?_
  refine stepsOk_cons _ _ _ 33 30 st16_33 ?_
  refine stepsOk_cons _ _ _ 34 29 st16_34 ?_
  refine stepsOk_cons _ _ _ 35 28 st16_35 ?_
  refine stepsOk_cons _ _ _ 36 27 st16_36 ?_
  refine stepsOk_cons _ _ _ 37 26 st16_37 ?_
  refine stepsOk_cons _ _ _ 38 25 st16_38 ?_
  refine stepsOk_cons _ _ _ 39 24 st16_39 ?_
  refine stepsOk_cons _ _ _ 40 23 st16_40 ?_
  refine stepsOk_cons _ _ _ 41 22 st16_41 ?_
  refine stepsOk_cons _ _ _ 42 21 st16_42 ?_
  refine stepsOk_cons _ _ _ 43 20 st16_43 ?_
  refine stepsOk_cons _ _ _ 44 19 st16_44 ?_
  refine stepsOk_cons _ _ _ 45 18 st16_45 ?_
  refine stepsOk_cons _ _ _ 46 17 st16_46 ?_
  refine stepsOk_cons _ _ _ 47 16 st16_47 ?_
  refine stepsOk_cons _ _ _ 48 15 st16_48 ?_
  refine stepsOk_cons _ _ _ 49 14 st16_49 ?_
  refine stepsOk_cons _ _ _ 50 13 st16_50 ?_
  refine stepsOk_cons _ _ _ 51 12 st16_51 ?_
  refine stepsOk_cons _ _ _ 52 11 st16_52 ?_
  refine stepsOk_cons _ _ _ 53 10 st16_53 ?_
  refine stepsOk_cons _ _ _ 54 9 st16_54 ?_
  refine stepsOk_cons _ _ _ 55 8 st16_55 ?_
  refine stepsOk_cons _ _ _ 56 7 st16_56 ?_
  refine stepsOk_cons _ _ _ 57 6 st16_57 ?_
  refine stepsOk_cons _ _ _ 58 5 st16_58 ?_
  refine stepsOk_cons _ _ _ 59 4 st16_59 ?_
  refine stepsOk_cons _ _ _ 60 3 st16_60 ?_
  refine stepsOk_cons _ _ _ 61 2 st16_61 ?_
  refine stepsOk_cons _ _ _ 62 1 st16_62 ?_
  exact stepsOk_cons _ _ _ 63 0 st16_63 rfl

end TDLean.Spectral.FirstZeroChk16
