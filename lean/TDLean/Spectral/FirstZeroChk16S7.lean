/-
  TDLean.Spectral.FirstZeroChk16S7

  ORACLE: spectral-theory/FirstZeroChk16.v (block 7 of `chk16`; no Rocq counterpart)

  Steps `224 … 255` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_7` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_224 : eqI (stepI 16 (13 / 6144) (A16 224) 224) (A16 225) = true := by
  decide +kernel
theorem st16_225 : eqI (stepI 16 (13 / 6144) (A16 225) 225) (A16 226) = true := by
  decide +kernel
theorem st16_226 : eqI (stepI 16 (13 / 6144) (A16 226) 226) (A16 227) = true := by
  decide +kernel
theorem st16_227 : eqI (stepI 16 (13 / 6144) (A16 227) 227) (A16 228) = true := by
  decide +kernel
theorem st16_228 : eqI (stepI 16 (13 / 6144) (A16 228) 228) (A16 229) = true := by
  decide +kernel
theorem st16_229 : eqI (stepI 16 (13 / 6144) (A16 229) 229) (A16 230) = true := by
  decide +kernel
theorem st16_230 : eqI (stepI 16 (13 / 6144) (A16 230) 230) (A16 231) = true := by
  decide +kernel
theorem st16_231 : eqI (stepI 16 (13 / 6144) (A16 231) 231) (A16 232) = true := by
  decide +kernel
theorem st16_232 : eqI (stepI 16 (13 / 6144) (A16 232) 232) (A16 233) = true := by
  decide +kernel
theorem st16_233 : eqI (stepI 16 (13 / 6144) (A16 233) 233) (A16 234) = true := by
  decide +kernel
theorem st16_234 : eqI (stepI 16 (13 / 6144) (A16 234) 234) (A16 235) = true := by
  decide +kernel
theorem st16_235 : eqI (stepI 16 (13 / 6144) (A16 235) 235) (A16 236) = true := by
  decide +kernel
theorem st16_236 : eqI (stepI 16 (13 / 6144) (A16 236) 236) (A16 237) = true := by
  decide +kernel
theorem st16_237 : eqI (stepI 16 (13 / 6144) (A16 237) 237) (A16 238) = true := by
  decide +kernel
theorem st16_238 : eqI (stepI 16 (13 / 6144) (A16 238) 238) (A16 239) = true := by
  decide +kernel
theorem st16_239 : eqI (stepI 16 (13 / 6144) (A16 239) 239) (A16 240) = true := by
  decide +kernel
theorem st16_240 : eqI (stepI 16 (13 / 6144) (A16 240) 240) (A16 241) = true := by
  decide +kernel
theorem st16_241 : eqI (stepI 16 (13 / 6144) (A16 241) 241) (A16 242) = true := by
  decide +kernel
theorem st16_242 : eqI (stepI 16 (13 / 6144) (A16 242) 242) (A16 243) = true := by
  decide +kernel
theorem st16_243 : eqI (stepI 16 (13 / 6144) (A16 243) 243) (A16 244) = true := by
  decide +kernel
theorem st16_244 : eqI (stepI 16 (13 / 6144) (A16 244) 244) (A16 245) = true := by
  decide +kernel
theorem st16_245 : eqI (stepI 16 (13 / 6144) (A16 245) 245) (A16 246) = true := by
  decide +kernel
theorem st16_246 : eqI (stepI 16 (13 / 6144) (A16 246) 246) (A16 247) = true := by
  decide +kernel
theorem st16_247 : eqI (stepI 16 (13 / 6144) (A16 247) 247) (A16 248) = true := by
  decide +kernel
theorem st16_248 : eqI (stepI 16 (13 / 6144) (A16 248) 248) (A16 249) = true := by
  decide +kernel
theorem st16_249 : eqI (stepI 16 (13 / 6144) (A16 249) 249) (A16 250) = true := by
  decide +kernel
theorem st16_250 : eqI (stepI 16 (13 / 6144) (A16 250) 250) (A16 251) = true := by
  decide +kernel
theorem st16_251 : eqI (stepI 16 (13 / 6144) (A16 251) 251) (A16 252) = true := by
  decide +kernel
theorem st16_252 : eqI (stepI 16 (13 / 6144) (A16 252) 252) (A16 253) = true := by
  decide +kernel
theorem st16_253 : eqI (stepI 16 (13 / 6144) (A16 253) 253) (A16 254) = true := by
  decide +kernel
theorem st16_254 : eqI (stepI 16 (13 / 6144) (A16 254) 254) (A16 255) = true := by
  decide +kernel
theorem st16_255 : eqI (stepI 16 (13 / 6144) (A16 255) 255) (A16 256) = true := by
  decide +kernel

/-- Steps `224 … 255`. -/
theorem steps16_7 : stepsOk 16 (13 / 6144) A16 224 32 = true := by
  refine stepsOk_cons _ _ _ 224 31 st16_224 ?_
  refine stepsOk_cons _ _ _ 225 30 st16_225 ?_
  refine stepsOk_cons _ _ _ 226 29 st16_226 ?_
  refine stepsOk_cons _ _ _ 227 28 st16_227 ?_
  refine stepsOk_cons _ _ _ 228 27 st16_228 ?_
  refine stepsOk_cons _ _ _ 229 26 st16_229 ?_
  refine stepsOk_cons _ _ _ 230 25 st16_230 ?_
  refine stepsOk_cons _ _ _ 231 24 st16_231 ?_
  refine stepsOk_cons _ _ _ 232 23 st16_232 ?_
  refine stepsOk_cons _ _ _ 233 22 st16_233 ?_
  refine stepsOk_cons _ _ _ 234 21 st16_234 ?_
  refine stepsOk_cons _ _ _ 235 20 st16_235 ?_
  refine stepsOk_cons _ _ _ 236 19 st16_236 ?_
  refine stepsOk_cons _ _ _ 237 18 st16_237 ?_
  refine stepsOk_cons _ _ _ 238 17 st16_238 ?_
  refine stepsOk_cons _ _ _ 239 16 st16_239 ?_
  refine stepsOk_cons _ _ _ 240 15 st16_240 ?_
  refine stepsOk_cons _ _ _ 241 14 st16_241 ?_
  refine stepsOk_cons _ _ _ 242 13 st16_242 ?_
  refine stepsOk_cons _ _ _ 243 12 st16_243 ?_
  refine stepsOk_cons _ _ _ 244 11 st16_244 ?_
  refine stepsOk_cons _ _ _ 245 10 st16_245 ?_
  refine stepsOk_cons _ _ _ 246 9 st16_246 ?_
  refine stepsOk_cons _ _ _ 247 8 st16_247 ?_
  refine stepsOk_cons _ _ _ 248 7 st16_248 ?_
  refine stepsOk_cons _ _ _ 249 6 st16_249 ?_
  refine stepsOk_cons _ _ _ 250 5 st16_250 ?_
  refine stepsOk_cons _ _ _ 251 4 st16_251 ?_
  refine stepsOk_cons _ _ _ 252 3 st16_252 ?_
  refine stepsOk_cons _ _ _ 253 2 st16_253 ?_
  refine stepsOk_cons _ _ _ 254 1 st16_254 ?_
  exact stepsOk_cons _ _ _ 255 0 st16_255 rfl

end TDLean.Spectral.FirstZeroChk16
