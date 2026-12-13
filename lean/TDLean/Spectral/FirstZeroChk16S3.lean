/-
  TDLean.Spectral.FirstZeroChk16S3

  ORACLE: spectral-theory/FirstZeroChk16.v (block 3 of `chk16`; no Rocq counterpart)

  Steps `96 … 127` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_3` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_96 : eqI (stepI 16 (13 / 6144) (A16 96) 96) (A16 97) = true := by
  decide +kernel
theorem st16_97 : eqI (stepI 16 (13 / 6144) (A16 97) 97) (A16 98) = true := by
  decide +kernel
theorem st16_98 : eqI (stepI 16 (13 / 6144) (A16 98) 98) (A16 99) = true := by
  decide +kernel
theorem st16_99 : eqI (stepI 16 (13 / 6144) (A16 99) 99) (A16 100) = true := by
  decide +kernel
theorem st16_100 : eqI (stepI 16 (13 / 6144) (A16 100) 100) (A16 101) = true := by
  decide +kernel
theorem st16_101 : eqI (stepI 16 (13 / 6144) (A16 101) 101) (A16 102) = true := by
  decide +kernel
theorem st16_102 : eqI (stepI 16 (13 / 6144) (A16 102) 102) (A16 103) = true := by
  decide +kernel
theorem st16_103 : eqI (stepI 16 (13 / 6144) (A16 103) 103) (A16 104) = true := by
  decide +kernel
theorem st16_104 : eqI (stepI 16 (13 / 6144) (A16 104) 104) (A16 105) = true := by
  decide +kernel
theorem st16_105 : eqI (stepI 16 (13 / 6144) (A16 105) 105) (A16 106) = true := by
  decide +kernel
theorem st16_106 : eqI (stepI 16 (13 / 6144) (A16 106) 106) (A16 107) = true := by
  decide +kernel
theorem st16_107 : eqI (stepI 16 (13 / 6144) (A16 107) 107) (A16 108) = true := by
  decide +kernel
theorem st16_108 : eqI (stepI 16 (13 / 6144) (A16 108) 108) (A16 109) = true := by
  decide +kernel
theorem st16_109 : eqI (stepI 16 (13 / 6144) (A16 109) 109) (A16 110) = true := by
  decide +kernel
theorem st16_110 : eqI (stepI 16 (13 / 6144) (A16 110) 110) (A16 111) = true := by
  decide +kernel
theorem st16_111 : eqI (stepI 16 (13 / 6144) (A16 111) 111) (A16 112) = true := by
  decide +kernel
theorem st16_112 : eqI (stepI 16 (13 / 6144) (A16 112) 112) (A16 113) = true := by
  decide +kernel
theorem st16_113 : eqI (stepI 16 (13 / 6144) (A16 113) 113) (A16 114) = true := by
  decide +kernel
theorem st16_114 : eqI (stepI 16 (13 / 6144) (A16 114) 114) (A16 115) = true := by
  decide +kernel
theorem st16_115 : eqI (stepI 16 (13 / 6144) (A16 115) 115) (A16 116) = true := by
  decide +kernel
theorem st16_116 : eqI (stepI 16 (13 / 6144) (A16 116) 116) (A16 117) = true := by
  decide +kernel
theorem st16_117 : eqI (stepI 16 (13 / 6144) (A16 117) 117) (A16 118) = true := by
  decide +kernel
theorem st16_118 : eqI (stepI 16 (13 / 6144) (A16 118) 118) (A16 119) = true := by
  decide +kernel
theorem st16_119 : eqI (stepI 16 (13 / 6144) (A16 119) 119) (A16 120) = true := by
  decide +kernel
theorem st16_120 : eqI (stepI 16 (13 / 6144) (A16 120) 120) (A16 121) = true := by
  decide +kernel
theorem st16_121 : eqI (stepI 16 (13 / 6144) (A16 121) 121) (A16 122) = true := by
  decide +kernel
theorem st16_122 : eqI (stepI 16 (13 / 6144) (A16 122) 122) (A16 123) = true := by
  decide +kernel
theorem st16_123 : eqI (stepI 16 (13 / 6144) (A16 123) 123) (A16 124) = true := by
  decide +kernel
theorem st16_124 : eqI (stepI 16 (13 / 6144) (A16 124) 124) (A16 125) = true := by
  decide +kernel
theorem st16_125 : eqI (stepI 16 (13 / 6144) (A16 125) 125) (A16 126) = true := by
  decide +kernel
theorem st16_126 : eqI (stepI 16 (13 / 6144) (A16 126) 126) (A16 127) = true := by
  decide +kernel
theorem st16_127 : eqI (stepI 16 (13 / 6144) (A16 127) 127) (A16 128) = true := by
  decide +kernel

/-- Steps `96 … 127`. -/
theorem steps16_3 : stepsOk 16 (13 / 6144) A16 96 32 = true := by
  refine stepsOk_cons _ _ _ 96 31 st16_96 ?_
  refine stepsOk_cons _ _ _ 97 30 st16_97 ?_
  refine stepsOk_cons _ _ _ 98 29 st16_98 ?_
  refine stepsOk_cons _ _ _ 99 28 st16_99 ?_
  refine stepsOk_cons _ _ _ 100 27 st16_100 ?_
  refine stepsOk_cons _ _ _ 101 26 st16_101 ?_
  refine stepsOk_cons _ _ _ 102 25 st16_102 ?_
  refine stepsOk_cons _ _ _ 103 24 st16_103 ?_
  refine stepsOk_cons _ _ _ 104 23 st16_104 ?_
  refine stepsOk_cons _ _ _ 105 22 st16_105 ?_
  refine stepsOk_cons _ _ _ 106 21 st16_106 ?_
  refine stepsOk_cons _ _ _ 107 20 st16_107 ?_
  refine stepsOk_cons _ _ _ 108 19 st16_108 ?_
  refine stepsOk_cons _ _ _ 109 18 st16_109 ?_
  refine stepsOk_cons _ _ _ 110 17 st16_110 ?_
  refine stepsOk_cons _ _ _ 111 16 st16_111 ?_
  refine stepsOk_cons _ _ _ 112 15 st16_112 ?_
  refine stepsOk_cons _ _ _ 113 14 st16_113 ?_
  refine stepsOk_cons _ _ _ 114 13 st16_114 ?_
  refine stepsOk_cons _ _ _ 115 12 st16_115 ?_
  refine stepsOk_cons _ _ _ 116 11 st16_116 ?_
  refine stepsOk_cons _ _ _ 117 10 st16_117 ?_
  refine stepsOk_cons _ _ _ 118 9 st16_118 ?_
  refine stepsOk_cons _ _ _ 119 8 st16_119 ?_
  refine stepsOk_cons _ _ _ 120 7 st16_120 ?_
  refine stepsOk_cons _ _ _ 121 6 st16_121 ?_
  refine stepsOk_cons _ _ _ 122 5 st16_122 ?_
  refine stepsOk_cons _ _ _ 123 4 st16_123 ?_
  refine stepsOk_cons _ _ _ 124 3 st16_124 ?_
  refine stepsOk_cons _ _ _ 125 2 st16_125 ?_
  refine stepsOk_cons _ _ _ 126 1 st16_126 ?_
  exact stepsOk_cons _ _ _ 127 0 st16_127 rfl

end TDLean.Spectral.FirstZeroChk16
