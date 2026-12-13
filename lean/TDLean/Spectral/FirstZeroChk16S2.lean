/-
  TDLean.Spectral.FirstZeroChk16S2

  ORACLE: spectral-theory/FirstZeroChk16.v (block 2 of `chk16`; no Rocq counterpart)

  Steps `64 … 95` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_2` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_64 : eqI (stepI 16 (13 / 6144) (A16 64) 64) (A16 65) = true := by
  decide +kernel
theorem st16_65 : eqI (stepI 16 (13 / 6144) (A16 65) 65) (A16 66) = true := by
  decide +kernel
theorem st16_66 : eqI (stepI 16 (13 / 6144) (A16 66) 66) (A16 67) = true := by
  decide +kernel
theorem st16_67 : eqI (stepI 16 (13 / 6144) (A16 67) 67) (A16 68) = true := by
  decide +kernel
theorem st16_68 : eqI (stepI 16 (13 / 6144) (A16 68) 68) (A16 69) = true := by
  decide +kernel
theorem st16_69 : eqI (stepI 16 (13 / 6144) (A16 69) 69) (A16 70) = true := by
  decide +kernel
theorem st16_70 : eqI (stepI 16 (13 / 6144) (A16 70) 70) (A16 71) = true := by
  decide +kernel
theorem st16_71 : eqI (stepI 16 (13 / 6144) (A16 71) 71) (A16 72) = true := by
  decide +kernel
theorem st16_72 : eqI (stepI 16 (13 / 6144) (A16 72) 72) (A16 73) = true := by
  decide +kernel
theorem st16_73 : eqI (stepI 16 (13 / 6144) (A16 73) 73) (A16 74) = true := by
  decide +kernel
theorem st16_74 : eqI (stepI 16 (13 / 6144) (A16 74) 74) (A16 75) = true := by
  decide +kernel
theorem st16_75 : eqI (stepI 16 (13 / 6144) (A16 75) 75) (A16 76) = true := by
  decide +kernel
theorem st16_76 : eqI (stepI 16 (13 / 6144) (A16 76) 76) (A16 77) = true := by
  decide +kernel
theorem st16_77 : eqI (stepI 16 (13 / 6144) (A16 77) 77) (A16 78) = true := by
  decide +kernel
theorem st16_78 : eqI (stepI 16 (13 / 6144) (A16 78) 78) (A16 79) = true := by
  decide +kernel
theorem st16_79 : eqI (stepI 16 (13 / 6144) (A16 79) 79) (A16 80) = true := by
  decide +kernel
theorem st16_80 : eqI (stepI 16 (13 / 6144) (A16 80) 80) (A16 81) = true := by
  decide +kernel
theorem st16_81 : eqI (stepI 16 (13 / 6144) (A16 81) 81) (A16 82) = true := by
  decide +kernel
theorem st16_82 : eqI (stepI 16 (13 / 6144) (A16 82) 82) (A16 83) = true := by
  decide +kernel
theorem st16_83 : eqI (stepI 16 (13 / 6144) (A16 83) 83) (A16 84) = true := by
  decide +kernel
theorem st16_84 : eqI (stepI 16 (13 / 6144) (A16 84) 84) (A16 85) = true := by
  decide +kernel
theorem st16_85 : eqI (stepI 16 (13 / 6144) (A16 85) 85) (A16 86) = true := by
  decide +kernel
theorem st16_86 : eqI (stepI 16 (13 / 6144) (A16 86) 86) (A16 87) = true := by
  decide +kernel
theorem st16_87 : eqI (stepI 16 (13 / 6144) (A16 87) 87) (A16 88) = true := by
  decide +kernel
theorem st16_88 : eqI (stepI 16 (13 / 6144) (A16 88) 88) (A16 89) = true := by
  decide +kernel
theorem st16_89 : eqI (stepI 16 (13 / 6144) (A16 89) 89) (A16 90) = true := by
  decide +kernel
theorem st16_90 : eqI (stepI 16 (13 / 6144) (A16 90) 90) (A16 91) = true := by
  decide +kernel
theorem st16_91 : eqI (stepI 16 (13 / 6144) (A16 91) 91) (A16 92) = true := by
  decide +kernel
theorem st16_92 : eqI (stepI 16 (13 / 6144) (A16 92) 92) (A16 93) = true := by
  decide +kernel
theorem st16_93 : eqI (stepI 16 (13 / 6144) (A16 93) 93) (A16 94) = true := by
  decide +kernel
theorem st16_94 : eqI (stepI 16 (13 / 6144) (A16 94) 94) (A16 95) = true := by
  decide +kernel
theorem st16_95 : eqI (stepI 16 (13 / 6144) (A16 95) 95) (A16 96) = true := by
  decide +kernel

/-- Steps `64 … 95`. -/
theorem steps16_2 : stepsOk 16 (13 / 6144) A16 64 32 = true := by
  refine stepsOk_cons _ _ _ 64 31 st16_64 ?_
  refine stepsOk_cons _ _ _ 65 30 st16_65 ?_
  refine stepsOk_cons _ _ _ 66 29 st16_66 ?_
  refine stepsOk_cons _ _ _ 67 28 st16_67 ?_
  refine stepsOk_cons _ _ _ 68 27 st16_68 ?_
  refine stepsOk_cons _ _ _ 69 26 st16_69 ?_
  refine stepsOk_cons _ _ _ 70 25 st16_70 ?_
  refine stepsOk_cons _ _ _ 71 24 st16_71 ?_
  refine stepsOk_cons _ _ _ 72 23 st16_72 ?_
  refine stepsOk_cons _ _ _ 73 22 st16_73 ?_
  refine stepsOk_cons _ _ _ 74 21 st16_74 ?_
  refine stepsOk_cons _ _ _ 75 20 st16_75 ?_
  refine stepsOk_cons _ _ _ 76 19 st16_76 ?_
  refine stepsOk_cons _ _ _ 77 18 st16_77 ?_
  refine stepsOk_cons _ _ _ 78 17 st16_78 ?_
  refine stepsOk_cons _ _ _ 79 16 st16_79 ?_
  refine stepsOk_cons _ _ _ 80 15 st16_80 ?_
  refine stepsOk_cons _ _ _ 81 14 st16_81 ?_
  refine stepsOk_cons _ _ _ 82 13 st16_82 ?_
  refine stepsOk_cons _ _ _ 83 12 st16_83 ?_
  refine stepsOk_cons _ _ _ 84 11 st16_84 ?_
  refine stepsOk_cons _ _ _ 85 10 st16_85 ?_
  refine stepsOk_cons _ _ _ 86 9 st16_86 ?_
  refine stepsOk_cons _ _ _ 87 8 st16_87 ?_
  refine stepsOk_cons _ _ _ 88 7 st16_88 ?_
  refine stepsOk_cons _ _ _ 89 6 st16_89 ?_
  refine stepsOk_cons _ _ _ 90 5 st16_90 ?_
  refine stepsOk_cons _ _ _ 91 4 st16_91 ?_
  refine stepsOk_cons _ _ _ 92 3 st16_92 ?_
  refine stepsOk_cons _ _ _ 93 2 st16_93 ?_
  refine stepsOk_cons _ _ _ 94 1 st16_94 ?_
  exact stepsOk_cons _ _ _ 95 0 st16_95 rfl

end TDLean.Spectral.FirstZeroChk16
