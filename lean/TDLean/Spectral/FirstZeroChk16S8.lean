/-
  TDLean.Spectral.FirstZeroChk16S8

  ORACLE: spectral-theory/FirstZeroChk16.v (block 8 of `chk16`; no Rocq counterpart)

  Steps `256 … 287` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_8` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_256 : eqI (stepI 16 (13 / 6144) (A16 256) 256) (A16 257) = true := by
  decide +kernel
theorem st16_257 : eqI (stepI 16 (13 / 6144) (A16 257) 257) (A16 258) = true := by
  decide +kernel
theorem st16_258 : eqI (stepI 16 (13 / 6144) (A16 258) 258) (A16 259) = true := by
  decide +kernel
theorem st16_259 : eqI (stepI 16 (13 / 6144) (A16 259) 259) (A16 260) = true := by
  decide +kernel
theorem st16_260 : eqI (stepI 16 (13 / 6144) (A16 260) 260) (A16 261) = true := by
  decide +kernel
theorem st16_261 : eqI (stepI 16 (13 / 6144) (A16 261) 261) (A16 262) = true := by
  decide +kernel
theorem st16_262 : eqI (stepI 16 (13 / 6144) (A16 262) 262) (A16 263) = true := by
  decide +kernel
theorem st16_263 : eqI (stepI 16 (13 / 6144) (A16 263) 263) (A16 264) = true := by
  decide +kernel
theorem st16_264 : eqI (stepI 16 (13 / 6144) (A16 264) 264) (A16 265) = true := by
  decide +kernel
theorem st16_265 : eqI (stepI 16 (13 / 6144) (A16 265) 265) (A16 266) = true := by
  decide +kernel
theorem st16_266 : eqI (stepI 16 (13 / 6144) (A16 266) 266) (A16 267) = true := by
  decide +kernel
theorem st16_267 : eqI (stepI 16 (13 / 6144) (A16 267) 267) (A16 268) = true := by
  decide +kernel
theorem st16_268 : eqI (stepI 16 (13 / 6144) (A16 268) 268) (A16 269) = true := by
  decide +kernel
theorem st16_269 : eqI (stepI 16 (13 / 6144) (A16 269) 269) (A16 270) = true := by
  decide +kernel
theorem st16_270 : eqI (stepI 16 (13 / 6144) (A16 270) 270) (A16 271) = true := by
  decide +kernel
theorem st16_271 : eqI (stepI 16 (13 / 6144) (A16 271) 271) (A16 272) = true := by
  decide +kernel
theorem st16_272 : eqI (stepI 16 (13 / 6144) (A16 272) 272) (A16 273) = true := by
  decide +kernel
theorem st16_273 : eqI (stepI 16 (13 / 6144) (A16 273) 273) (A16 274) = true := by
  decide +kernel
theorem st16_274 : eqI (stepI 16 (13 / 6144) (A16 274) 274) (A16 275) = true := by
  decide +kernel
theorem st16_275 : eqI (stepI 16 (13 / 6144) (A16 275) 275) (A16 276) = true := by
  decide +kernel
theorem st16_276 : eqI (stepI 16 (13 / 6144) (A16 276) 276) (A16 277) = true := by
  decide +kernel
theorem st16_277 : eqI (stepI 16 (13 / 6144) (A16 277) 277) (A16 278) = true := by
  decide +kernel
theorem st16_278 : eqI (stepI 16 (13 / 6144) (A16 278) 278) (A16 279) = true := by
  decide +kernel
theorem st16_279 : eqI (stepI 16 (13 / 6144) (A16 279) 279) (A16 280) = true := by
  decide +kernel
theorem st16_280 : eqI (stepI 16 (13 / 6144) (A16 280) 280) (A16 281) = true := by
  decide +kernel
theorem st16_281 : eqI (stepI 16 (13 / 6144) (A16 281) 281) (A16 282) = true := by
  decide +kernel
theorem st16_282 : eqI (stepI 16 (13 / 6144) (A16 282) 282) (A16 283) = true := by
  decide +kernel
theorem st16_283 : eqI (stepI 16 (13 / 6144) (A16 283) 283) (A16 284) = true := by
  decide +kernel
theorem st16_284 : eqI (stepI 16 (13 / 6144) (A16 284) 284) (A16 285) = true := by
  decide +kernel
theorem st16_285 : eqI (stepI 16 (13 / 6144) (A16 285) 285) (A16 286) = true := by
  decide +kernel
theorem st16_286 : eqI (stepI 16 (13 / 6144) (A16 286) 286) (A16 287) = true := by
  decide +kernel
theorem st16_287 : eqI (stepI 16 (13 / 6144) (A16 287) 287) (A16 288) = true := by
  decide +kernel

/-- Steps `256 … 287`. -/
theorem steps16_8 : stepsOk 16 (13 / 6144) A16 256 32 = true := by
  refine stepsOk_cons _ _ _ 256 31 st16_256 ?_
  refine stepsOk_cons _ _ _ 257 30 st16_257 ?_
  refine stepsOk_cons _ _ _ 258 29 st16_258 ?_
  refine stepsOk_cons _ _ _ 259 28 st16_259 ?_
  refine stepsOk_cons _ _ _ 260 27 st16_260 ?_
  refine stepsOk_cons _ _ _ 261 26 st16_261 ?_
  refine stepsOk_cons _ _ _ 262 25 st16_262 ?_
  refine stepsOk_cons _ _ _ 263 24 st16_263 ?_
  refine stepsOk_cons _ _ _ 264 23 st16_264 ?_
  refine stepsOk_cons _ _ _ 265 22 st16_265 ?_
  refine stepsOk_cons _ _ _ 266 21 st16_266 ?_
  refine stepsOk_cons _ _ _ 267 20 st16_267 ?_
  refine stepsOk_cons _ _ _ 268 19 st16_268 ?_
  refine stepsOk_cons _ _ _ 269 18 st16_269 ?_
  refine stepsOk_cons _ _ _ 270 17 st16_270 ?_
  refine stepsOk_cons _ _ _ 271 16 st16_271 ?_
  refine stepsOk_cons _ _ _ 272 15 st16_272 ?_
  refine stepsOk_cons _ _ _ 273 14 st16_273 ?_
  refine stepsOk_cons _ _ _ 274 13 st16_274 ?_
  refine stepsOk_cons _ _ _ 275 12 st16_275 ?_
  refine stepsOk_cons _ _ _ 276 11 st16_276 ?_
  refine stepsOk_cons _ _ _ 277 10 st16_277 ?_
  refine stepsOk_cons _ _ _ 278 9 st16_278 ?_
  refine stepsOk_cons _ _ _ 279 8 st16_279 ?_
  refine stepsOk_cons _ _ _ 280 7 st16_280 ?_
  refine stepsOk_cons _ _ _ 281 6 st16_281 ?_
  refine stepsOk_cons _ _ _ 282 5 st16_282 ?_
  refine stepsOk_cons _ _ _ 283 4 st16_283 ?_
  refine stepsOk_cons _ _ _ 284 3 st16_284 ?_
  refine stepsOk_cons _ _ _ 285 2 st16_285 ?_
  refine stepsOk_cons _ _ _ 286 1 st16_286 ?_
  exact stepsOk_cons _ _ _ 287 0 st16_287 rfl

end TDLean.Spectral.FirstZeroChk16
