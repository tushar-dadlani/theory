/-
  TDLean.Spectral.FirstZeroChk16S5

  ORACLE: spectral-theory/FirstZeroChk16.v (block 5 of `chk16`; no Rocq counterpart)

  Steps `160 … 191` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_5` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_160 : eqI (stepI 16 (13 / 6144) (A16 160) 160) (A16 161) = true := by
  decide +kernel
theorem st16_161 : eqI (stepI 16 (13 / 6144) (A16 161) 161) (A16 162) = true := by
  decide +kernel
theorem st16_162 : eqI (stepI 16 (13 / 6144) (A16 162) 162) (A16 163) = true := by
  decide +kernel
theorem st16_163 : eqI (stepI 16 (13 / 6144) (A16 163) 163) (A16 164) = true := by
  decide +kernel
theorem st16_164 : eqI (stepI 16 (13 / 6144) (A16 164) 164) (A16 165) = true := by
  decide +kernel
theorem st16_165 : eqI (stepI 16 (13 / 6144) (A16 165) 165) (A16 166) = true := by
  decide +kernel
theorem st16_166 : eqI (stepI 16 (13 / 6144) (A16 166) 166) (A16 167) = true := by
  decide +kernel
theorem st16_167 : eqI (stepI 16 (13 / 6144) (A16 167) 167) (A16 168) = true := by
  decide +kernel
theorem st16_168 : eqI (stepI 16 (13 / 6144) (A16 168) 168) (A16 169) = true := by
  decide +kernel
theorem st16_169 : eqI (stepI 16 (13 / 6144) (A16 169) 169) (A16 170) = true := by
  decide +kernel
theorem st16_170 : eqI (stepI 16 (13 / 6144) (A16 170) 170) (A16 171) = true := by
  decide +kernel
theorem st16_171 : eqI (stepI 16 (13 / 6144) (A16 171) 171) (A16 172) = true := by
  decide +kernel
theorem st16_172 : eqI (stepI 16 (13 / 6144) (A16 172) 172) (A16 173) = true := by
  decide +kernel
theorem st16_173 : eqI (stepI 16 (13 / 6144) (A16 173) 173) (A16 174) = true := by
  decide +kernel
theorem st16_174 : eqI (stepI 16 (13 / 6144) (A16 174) 174) (A16 175) = true := by
  decide +kernel
theorem st16_175 : eqI (stepI 16 (13 / 6144) (A16 175) 175) (A16 176) = true := by
  decide +kernel
theorem st16_176 : eqI (stepI 16 (13 / 6144) (A16 176) 176) (A16 177) = true := by
  decide +kernel
theorem st16_177 : eqI (stepI 16 (13 / 6144) (A16 177) 177) (A16 178) = true := by
  decide +kernel
theorem st16_178 : eqI (stepI 16 (13 / 6144) (A16 178) 178) (A16 179) = true := by
  decide +kernel
theorem st16_179 : eqI (stepI 16 (13 / 6144) (A16 179) 179) (A16 180) = true := by
  decide +kernel
theorem st16_180 : eqI (stepI 16 (13 / 6144) (A16 180) 180) (A16 181) = true := by
  decide +kernel
theorem st16_181 : eqI (stepI 16 (13 / 6144) (A16 181) 181) (A16 182) = true := by
  decide +kernel
theorem st16_182 : eqI (stepI 16 (13 / 6144) (A16 182) 182) (A16 183) = true := by
  decide +kernel
theorem st16_183 : eqI (stepI 16 (13 / 6144) (A16 183) 183) (A16 184) = true := by
  decide +kernel
theorem st16_184 : eqI (stepI 16 (13 / 6144) (A16 184) 184) (A16 185) = true := by
  decide +kernel
theorem st16_185 : eqI (stepI 16 (13 / 6144) (A16 185) 185) (A16 186) = true := by
  decide +kernel
theorem st16_186 : eqI (stepI 16 (13 / 6144) (A16 186) 186) (A16 187) = true := by
  decide +kernel
theorem st16_187 : eqI (stepI 16 (13 / 6144) (A16 187) 187) (A16 188) = true := by
  decide +kernel
theorem st16_188 : eqI (stepI 16 (13 / 6144) (A16 188) 188) (A16 189) = true := by
  decide +kernel
theorem st16_189 : eqI (stepI 16 (13 / 6144) (A16 189) 189) (A16 190) = true := by
  decide +kernel
theorem st16_190 : eqI (stepI 16 (13 / 6144) (A16 190) 190) (A16 191) = true := by
  decide +kernel
theorem st16_191 : eqI (stepI 16 (13 / 6144) (A16 191) 191) (A16 192) = true := by
  decide +kernel

/-- Steps `160 … 191`. -/
theorem steps16_5 : stepsOk 16 (13 / 6144) A16 160 32 = true := by
  refine stepsOk_cons _ _ _ 160 31 st16_160 ?_
  refine stepsOk_cons _ _ _ 161 30 st16_161 ?_
  refine stepsOk_cons _ _ _ 162 29 st16_162 ?_
  refine stepsOk_cons _ _ _ 163 28 st16_163 ?_
  refine stepsOk_cons _ _ _ 164 27 st16_164 ?_
  refine stepsOk_cons _ _ _ 165 26 st16_165 ?_
  refine stepsOk_cons _ _ _ 166 25 st16_166 ?_
  refine stepsOk_cons _ _ _ 167 24 st16_167 ?_
  refine stepsOk_cons _ _ _ 168 23 st16_168 ?_
  refine stepsOk_cons _ _ _ 169 22 st16_169 ?_
  refine stepsOk_cons _ _ _ 170 21 st16_170 ?_
  refine stepsOk_cons _ _ _ 171 20 st16_171 ?_
  refine stepsOk_cons _ _ _ 172 19 st16_172 ?_
  refine stepsOk_cons _ _ _ 173 18 st16_173 ?_
  refine stepsOk_cons _ _ _ 174 17 st16_174 ?_
  refine stepsOk_cons _ _ _ 175 16 st16_175 ?_
  refine stepsOk_cons _ _ _ 176 15 st16_176 ?_
  refine stepsOk_cons _ _ _ 177 14 st16_177 ?_
  refine stepsOk_cons _ _ _ 178 13 st16_178 ?_
  refine stepsOk_cons _ _ _ 179 12 st16_179 ?_
  refine stepsOk_cons _ _ _ 180 11 st16_180 ?_
  refine stepsOk_cons _ _ _ 181 10 st16_181 ?_
  refine stepsOk_cons _ _ _ 182 9 st16_182 ?_
  refine stepsOk_cons _ _ _ 183 8 st16_183 ?_
  refine stepsOk_cons _ _ _ 184 7 st16_184 ?_
  refine stepsOk_cons _ _ _ 185 6 st16_185 ?_
  refine stepsOk_cons _ _ _ 186 5 st16_186 ?_
  refine stepsOk_cons _ _ _ 187 4 st16_187 ?_
  refine stepsOk_cons _ _ _ 188 3 st16_188 ?_
  refine stepsOk_cons _ _ _ 189 2 st16_189 ?_
  refine stepsOk_cons _ _ _ 190 1 st16_190 ?_
  exact stepsOk_cons _ _ _ 191 0 st16_191 rfl

end TDLean.Spectral.FirstZeroChk16
