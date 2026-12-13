/-
  TDLean.Spectral.FirstZeroChk16S9

  ORACLE: spectral-theory/FirstZeroChk16.v (block 9 of `chk16`; no Rocq counterpart)

  Steps `288 … 319` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_9` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_288 : eqI (stepI 16 (13 / 6144) (A16 288) 288) (A16 289) = true := by
  decide +kernel
theorem st16_289 : eqI (stepI 16 (13 / 6144) (A16 289) 289) (A16 290) = true := by
  decide +kernel
theorem st16_290 : eqI (stepI 16 (13 / 6144) (A16 290) 290) (A16 291) = true := by
  decide +kernel
theorem st16_291 : eqI (stepI 16 (13 / 6144) (A16 291) 291) (A16 292) = true := by
  decide +kernel
theorem st16_292 : eqI (stepI 16 (13 / 6144) (A16 292) 292) (A16 293) = true := by
  decide +kernel
theorem st16_293 : eqI (stepI 16 (13 / 6144) (A16 293) 293) (A16 294) = true := by
  decide +kernel
theorem st16_294 : eqI (stepI 16 (13 / 6144) (A16 294) 294) (A16 295) = true := by
  decide +kernel
theorem st16_295 : eqI (stepI 16 (13 / 6144) (A16 295) 295) (A16 296) = true := by
  decide +kernel
theorem st16_296 : eqI (stepI 16 (13 / 6144) (A16 296) 296) (A16 297) = true := by
  decide +kernel
theorem st16_297 : eqI (stepI 16 (13 / 6144) (A16 297) 297) (A16 298) = true := by
  decide +kernel
theorem st16_298 : eqI (stepI 16 (13 / 6144) (A16 298) 298) (A16 299) = true := by
  decide +kernel
theorem st16_299 : eqI (stepI 16 (13 / 6144) (A16 299) 299) (A16 300) = true := by
  decide +kernel
theorem st16_300 : eqI (stepI 16 (13 / 6144) (A16 300) 300) (A16 301) = true := by
  decide +kernel
theorem st16_301 : eqI (stepI 16 (13 / 6144) (A16 301) 301) (A16 302) = true := by
  decide +kernel
theorem st16_302 : eqI (stepI 16 (13 / 6144) (A16 302) 302) (A16 303) = true := by
  decide +kernel
theorem st16_303 : eqI (stepI 16 (13 / 6144) (A16 303) 303) (A16 304) = true := by
  decide +kernel
theorem st16_304 : eqI (stepI 16 (13 / 6144) (A16 304) 304) (A16 305) = true := by
  decide +kernel
theorem st16_305 : eqI (stepI 16 (13 / 6144) (A16 305) 305) (A16 306) = true := by
  decide +kernel
theorem st16_306 : eqI (stepI 16 (13 / 6144) (A16 306) 306) (A16 307) = true := by
  decide +kernel
theorem st16_307 : eqI (stepI 16 (13 / 6144) (A16 307) 307) (A16 308) = true := by
  decide +kernel
theorem st16_308 : eqI (stepI 16 (13 / 6144) (A16 308) 308) (A16 309) = true := by
  decide +kernel
theorem st16_309 : eqI (stepI 16 (13 / 6144) (A16 309) 309) (A16 310) = true := by
  decide +kernel
theorem st16_310 : eqI (stepI 16 (13 / 6144) (A16 310) 310) (A16 311) = true := by
  decide +kernel
theorem st16_311 : eqI (stepI 16 (13 / 6144) (A16 311) 311) (A16 312) = true := by
  decide +kernel
theorem st16_312 : eqI (stepI 16 (13 / 6144) (A16 312) 312) (A16 313) = true := by
  decide +kernel
theorem st16_313 : eqI (stepI 16 (13 / 6144) (A16 313) 313) (A16 314) = true := by
  decide +kernel
theorem st16_314 : eqI (stepI 16 (13 / 6144) (A16 314) 314) (A16 315) = true := by
  decide +kernel
theorem st16_315 : eqI (stepI 16 (13 / 6144) (A16 315) 315) (A16 316) = true := by
  decide +kernel
theorem st16_316 : eqI (stepI 16 (13 / 6144) (A16 316) 316) (A16 317) = true := by
  decide +kernel
theorem st16_317 : eqI (stepI 16 (13 / 6144) (A16 317) 317) (A16 318) = true := by
  decide +kernel
theorem st16_318 : eqI (stepI 16 (13 / 6144) (A16 318) 318) (A16 319) = true := by
  decide +kernel
theorem st16_319 : eqI (stepI 16 (13 / 6144) (A16 319) 319) (A16 320) = true := by
  decide +kernel

/-- Steps `288 … 319`. -/
theorem steps16_9 : stepsOk 16 (13 / 6144) A16 288 32 = true := by
  refine stepsOk_cons _ _ _ 288 31 st16_288 ?_
  refine stepsOk_cons _ _ _ 289 30 st16_289 ?_
  refine stepsOk_cons _ _ _ 290 29 st16_290 ?_
  refine stepsOk_cons _ _ _ 291 28 st16_291 ?_
  refine stepsOk_cons _ _ _ 292 27 st16_292 ?_
  refine stepsOk_cons _ _ _ 293 26 st16_293 ?_
  refine stepsOk_cons _ _ _ 294 25 st16_294 ?_
  refine stepsOk_cons _ _ _ 295 24 st16_295 ?_
  refine stepsOk_cons _ _ _ 296 23 st16_296 ?_
  refine stepsOk_cons _ _ _ 297 22 st16_297 ?_
  refine stepsOk_cons _ _ _ 298 21 st16_298 ?_
  refine stepsOk_cons _ _ _ 299 20 st16_299 ?_
  refine stepsOk_cons _ _ _ 300 19 st16_300 ?_
  refine stepsOk_cons _ _ _ 301 18 st16_301 ?_
  refine stepsOk_cons _ _ _ 302 17 st16_302 ?_
  refine stepsOk_cons _ _ _ 303 16 st16_303 ?_
  refine stepsOk_cons _ _ _ 304 15 st16_304 ?_
  refine stepsOk_cons _ _ _ 305 14 st16_305 ?_
  refine stepsOk_cons _ _ _ 306 13 st16_306 ?_
  refine stepsOk_cons _ _ _ 307 12 st16_307 ?_
  refine stepsOk_cons _ _ _ 308 11 st16_308 ?_
  refine stepsOk_cons _ _ _ 309 10 st16_309 ?_
  refine stepsOk_cons _ _ _ 310 9 st16_310 ?_
  refine stepsOk_cons _ _ _ 311 8 st16_311 ?_
  refine stepsOk_cons _ _ _ 312 7 st16_312 ?_
  refine stepsOk_cons _ _ _ 313 6 st16_313 ?_
  refine stepsOk_cons _ _ _ 314 5 st16_314 ?_
  refine stepsOk_cons _ _ _ 315 4 st16_315 ?_
  refine stepsOk_cons _ _ _ 316 3 st16_316 ?_
  refine stepsOk_cons _ _ _ 317 2 st16_317 ?_
  refine stepsOk_cons _ _ _ 318 1 st16_318 ?_
  exact stepsOk_cons _ _ _ 319 0 st16_319 rfl

end TDLean.Spectral.FirstZeroChk16
