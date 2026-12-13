/-
  TDLean.Spectral.FirstZeroChk16S4

  ORACLE: spectral-theory/FirstZeroChk16.v (block 4 of `chk16`; no Rocq counterpart)

  Steps `128 … 159` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_4` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_128 : eqI (stepI 16 (13 / 6144) (A16 128) 128) (A16 129) = true := by
  decide +kernel
theorem st16_129 : eqI (stepI 16 (13 / 6144) (A16 129) 129) (A16 130) = true := by
  decide +kernel
theorem st16_130 : eqI (stepI 16 (13 / 6144) (A16 130) 130) (A16 131) = true := by
  decide +kernel
theorem st16_131 : eqI (stepI 16 (13 / 6144) (A16 131) 131) (A16 132) = true := by
  decide +kernel
theorem st16_132 : eqI (stepI 16 (13 / 6144) (A16 132) 132) (A16 133) = true := by
  decide +kernel
theorem st16_133 : eqI (stepI 16 (13 / 6144) (A16 133) 133) (A16 134) = true := by
  decide +kernel
theorem st16_134 : eqI (stepI 16 (13 / 6144) (A16 134) 134) (A16 135) = true := by
  decide +kernel
theorem st16_135 : eqI (stepI 16 (13 / 6144) (A16 135) 135) (A16 136) = true := by
  decide +kernel
theorem st16_136 : eqI (stepI 16 (13 / 6144) (A16 136) 136) (A16 137) = true := by
  decide +kernel
theorem st16_137 : eqI (stepI 16 (13 / 6144) (A16 137) 137) (A16 138) = true := by
  decide +kernel
theorem st16_138 : eqI (stepI 16 (13 / 6144) (A16 138) 138) (A16 139) = true := by
  decide +kernel
theorem st16_139 : eqI (stepI 16 (13 / 6144) (A16 139) 139) (A16 140) = true := by
  decide +kernel
theorem st16_140 : eqI (stepI 16 (13 / 6144) (A16 140) 140) (A16 141) = true := by
  decide +kernel
theorem st16_141 : eqI (stepI 16 (13 / 6144) (A16 141) 141) (A16 142) = true := by
  decide +kernel
theorem st16_142 : eqI (stepI 16 (13 / 6144) (A16 142) 142) (A16 143) = true := by
  decide +kernel
theorem st16_143 : eqI (stepI 16 (13 / 6144) (A16 143) 143) (A16 144) = true := by
  decide +kernel
theorem st16_144 : eqI (stepI 16 (13 / 6144) (A16 144) 144) (A16 145) = true := by
  decide +kernel
theorem st16_145 : eqI (stepI 16 (13 / 6144) (A16 145) 145) (A16 146) = true := by
  decide +kernel
theorem st16_146 : eqI (stepI 16 (13 / 6144) (A16 146) 146) (A16 147) = true := by
  decide +kernel
theorem st16_147 : eqI (stepI 16 (13 / 6144) (A16 147) 147) (A16 148) = true := by
  decide +kernel
theorem st16_148 : eqI (stepI 16 (13 / 6144) (A16 148) 148) (A16 149) = true := by
  decide +kernel
theorem st16_149 : eqI (stepI 16 (13 / 6144) (A16 149) 149) (A16 150) = true := by
  decide +kernel
theorem st16_150 : eqI (stepI 16 (13 / 6144) (A16 150) 150) (A16 151) = true := by
  decide +kernel
theorem st16_151 : eqI (stepI 16 (13 / 6144) (A16 151) 151) (A16 152) = true := by
  decide +kernel
theorem st16_152 : eqI (stepI 16 (13 / 6144) (A16 152) 152) (A16 153) = true := by
  decide +kernel
theorem st16_153 : eqI (stepI 16 (13 / 6144) (A16 153) 153) (A16 154) = true := by
  decide +kernel
theorem st16_154 : eqI (stepI 16 (13 / 6144) (A16 154) 154) (A16 155) = true := by
  decide +kernel
theorem st16_155 : eqI (stepI 16 (13 / 6144) (A16 155) 155) (A16 156) = true := by
  decide +kernel
theorem st16_156 : eqI (stepI 16 (13 / 6144) (A16 156) 156) (A16 157) = true := by
  decide +kernel
theorem st16_157 : eqI (stepI 16 (13 / 6144) (A16 157) 157) (A16 158) = true := by
  decide +kernel
theorem st16_158 : eqI (stepI 16 (13 / 6144) (A16 158) 158) (A16 159) = true := by
  decide +kernel
theorem st16_159 : eqI (stepI 16 (13 / 6144) (A16 159) 159) (A16 160) = true := by
  decide +kernel

/-- Steps `128 … 159`. -/
theorem steps16_4 : stepsOk 16 (13 / 6144) A16 128 32 = true := by
  refine stepsOk_cons _ _ _ 128 31 st16_128 ?_
  refine stepsOk_cons _ _ _ 129 30 st16_129 ?_
  refine stepsOk_cons _ _ _ 130 29 st16_130 ?_
  refine stepsOk_cons _ _ _ 131 28 st16_131 ?_
  refine stepsOk_cons _ _ _ 132 27 st16_132 ?_
  refine stepsOk_cons _ _ _ 133 26 st16_133 ?_
  refine stepsOk_cons _ _ _ 134 25 st16_134 ?_
  refine stepsOk_cons _ _ _ 135 24 st16_135 ?_
  refine stepsOk_cons _ _ _ 136 23 st16_136 ?_
  refine stepsOk_cons _ _ _ 137 22 st16_137 ?_
  refine stepsOk_cons _ _ _ 138 21 st16_138 ?_
  refine stepsOk_cons _ _ _ 139 20 st16_139 ?_
  refine stepsOk_cons _ _ _ 140 19 st16_140 ?_
  refine stepsOk_cons _ _ _ 141 18 st16_141 ?_
  refine stepsOk_cons _ _ _ 142 17 st16_142 ?_
  refine stepsOk_cons _ _ _ 143 16 st16_143 ?_
  refine stepsOk_cons _ _ _ 144 15 st16_144 ?_
  refine stepsOk_cons _ _ _ 145 14 st16_145 ?_
  refine stepsOk_cons _ _ _ 146 13 st16_146 ?_
  refine stepsOk_cons _ _ _ 147 12 st16_147 ?_
  refine stepsOk_cons _ _ _ 148 11 st16_148 ?_
  refine stepsOk_cons _ _ _ 149 10 st16_149 ?_
  refine stepsOk_cons _ _ _ 150 9 st16_150 ?_
  refine stepsOk_cons _ _ _ 151 8 st16_151 ?_
  refine stepsOk_cons _ _ _ 152 7 st16_152 ?_
  refine stepsOk_cons _ _ _ 153 6 st16_153 ?_
  refine stepsOk_cons _ _ _ 154 5 st16_154 ?_
  refine stepsOk_cons _ _ _ 155 4 st16_155 ?_
  refine stepsOk_cons _ _ _ 156 3 st16_156 ?_
  refine stepsOk_cons _ _ _ 157 2 st16_157 ?_
  refine stepsOk_cons _ _ _ 158 1 st16_158 ?_
  exact stepsOk_cons _ _ _ 159 0 st16_159 rfl

end TDLean.Spectral.FirstZeroChk16
