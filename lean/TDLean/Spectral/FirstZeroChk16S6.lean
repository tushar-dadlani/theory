/-
  TDLean.Spectral.FirstZeroChk16S6

  ORACLE: spectral-theory/FirstZeroChk16.v (block 6 of `chk16`; no Rocq counterpart)

  Steps `192 … 223` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_6` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_192 : eqI (stepI 16 (13 / 6144) (A16 192) 192) (A16 193) = true := by
  decide +kernel
theorem st16_193 : eqI (stepI 16 (13 / 6144) (A16 193) 193) (A16 194) = true := by
  decide +kernel
theorem st16_194 : eqI (stepI 16 (13 / 6144) (A16 194) 194) (A16 195) = true := by
  decide +kernel
theorem st16_195 : eqI (stepI 16 (13 / 6144) (A16 195) 195) (A16 196) = true := by
  decide +kernel
theorem st16_196 : eqI (stepI 16 (13 / 6144) (A16 196) 196) (A16 197) = true := by
  decide +kernel
theorem st16_197 : eqI (stepI 16 (13 / 6144) (A16 197) 197) (A16 198) = true := by
  decide +kernel
theorem st16_198 : eqI (stepI 16 (13 / 6144) (A16 198) 198) (A16 199) = true := by
  decide +kernel
theorem st16_199 : eqI (stepI 16 (13 / 6144) (A16 199) 199) (A16 200) = true := by
  decide +kernel
theorem st16_200 : eqI (stepI 16 (13 / 6144) (A16 200) 200) (A16 201) = true := by
  decide +kernel
theorem st16_201 : eqI (stepI 16 (13 / 6144) (A16 201) 201) (A16 202) = true := by
  decide +kernel
theorem st16_202 : eqI (stepI 16 (13 / 6144) (A16 202) 202) (A16 203) = true := by
  decide +kernel
theorem st16_203 : eqI (stepI 16 (13 / 6144) (A16 203) 203) (A16 204) = true := by
  decide +kernel
theorem st16_204 : eqI (stepI 16 (13 / 6144) (A16 204) 204) (A16 205) = true := by
  decide +kernel
theorem st16_205 : eqI (stepI 16 (13 / 6144) (A16 205) 205) (A16 206) = true := by
  decide +kernel
theorem st16_206 : eqI (stepI 16 (13 / 6144) (A16 206) 206) (A16 207) = true := by
  decide +kernel
theorem st16_207 : eqI (stepI 16 (13 / 6144) (A16 207) 207) (A16 208) = true := by
  decide +kernel
theorem st16_208 : eqI (stepI 16 (13 / 6144) (A16 208) 208) (A16 209) = true := by
  decide +kernel
theorem st16_209 : eqI (stepI 16 (13 / 6144) (A16 209) 209) (A16 210) = true := by
  decide +kernel
theorem st16_210 : eqI (stepI 16 (13 / 6144) (A16 210) 210) (A16 211) = true := by
  decide +kernel
theorem st16_211 : eqI (stepI 16 (13 / 6144) (A16 211) 211) (A16 212) = true := by
  decide +kernel
theorem st16_212 : eqI (stepI 16 (13 / 6144) (A16 212) 212) (A16 213) = true := by
  decide +kernel
theorem st16_213 : eqI (stepI 16 (13 / 6144) (A16 213) 213) (A16 214) = true := by
  decide +kernel
theorem st16_214 : eqI (stepI 16 (13 / 6144) (A16 214) 214) (A16 215) = true := by
  decide +kernel
theorem st16_215 : eqI (stepI 16 (13 / 6144) (A16 215) 215) (A16 216) = true := by
  decide +kernel
theorem st16_216 : eqI (stepI 16 (13 / 6144) (A16 216) 216) (A16 217) = true := by
  decide +kernel
theorem st16_217 : eqI (stepI 16 (13 / 6144) (A16 217) 217) (A16 218) = true := by
  decide +kernel
theorem st16_218 : eqI (stepI 16 (13 / 6144) (A16 218) 218) (A16 219) = true := by
  decide +kernel
theorem st16_219 : eqI (stepI 16 (13 / 6144) (A16 219) 219) (A16 220) = true := by
  decide +kernel
theorem st16_220 : eqI (stepI 16 (13 / 6144) (A16 220) 220) (A16 221) = true := by
  decide +kernel
theorem st16_221 : eqI (stepI 16 (13 / 6144) (A16 221) 221) (A16 222) = true := by
  decide +kernel
theorem st16_222 : eqI (stepI 16 (13 / 6144) (A16 222) 222) (A16 223) = true := by
  decide +kernel
theorem st16_223 : eqI (stepI 16 (13 / 6144) (A16 223) 223) (A16 224) = true := by
  decide +kernel

/-- Steps `192 … 223`. -/
theorem steps16_6 : stepsOk 16 (13 / 6144) A16 192 32 = true := by
  refine stepsOk_cons _ _ _ 192 31 st16_192 ?_
  refine stepsOk_cons _ _ _ 193 30 st16_193 ?_
  refine stepsOk_cons _ _ _ 194 29 st16_194 ?_
  refine stepsOk_cons _ _ _ 195 28 st16_195 ?_
  refine stepsOk_cons _ _ _ 196 27 st16_196 ?_
  refine stepsOk_cons _ _ _ 197 26 st16_197 ?_
  refine stepsOk_cons _ _ _ 198 25 st16_198 ?_
  refine stepsOk_cons _ _ _ 199 24 st16_199 ?_
  refine stepsOk_cons _ _ _ 200 23 st16_200 ?_
  refine stepsOk_cons _ _ _ 201 22 st16_201 ?_
  refine stepsOk_cons _ _ _ 202 21 st16_202 ?_
  refine stepsOk_cons _ _ _ 203 20 st16_203 ?_
  refine stepsOk_cons _ _ _ 204 19 st16_204 ?_
  refine stepsOk_cons _ _ _ 205 18 st16_205 ?_
  refine stepsOk_cons _ _ _ 206 17 st16_206 ?_
  refine stepsOk_cons _ _ _ 207 16 st16_207 ?_
  refine stepsOk_cons _ _ _ 208 15 st16_208 ?_
  refine stepsOk_cons _ _ _ 209 14 st16_209 ?_
  refine stepsOk_cons _ _ _ 210 13 st16_210 ?_
  refine stepsOk_cons _ _ _ 211 12 st16_211 ?_
  refine stepsOk_cons _ _ _ 212 11 st16_212 ?_
  refine stepsOk_cons _ _ _ 213 10 st16_213 ?_
  refine stepsOk_cons _ _ _ 214 9 st16_214 ?_
  refine stepsOk_cons _ _ _ 215 8 st16_215 ?_
  refine stepsOk_cons _ _ _ 216 7 st16_216 ?_
  refine stepsOk_cons _ _ _ 217 6 st16_217 ?_
  refine stepsOk_cons _ _ _ 218 5 st16_218 ?_
  refine stepsOk_cons _ _ _ 219 4 st16_219 ?_
  refine stepsOk_cons _ _ _ 220 3 st16_220 ?_
  refine stepsOk_cons _ _ _ 221 2 st16_221 ?_
  refine stepsOk_cons _ _ _ 222 1 st16_222 ?_
  exact stepsOk_cons _ _ _ 223 0 st16_223 rfl

end TDLean.Spectral.FirstZeroChk16
