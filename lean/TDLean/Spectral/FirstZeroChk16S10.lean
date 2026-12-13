/-
  TDLean.Spectral.FirstZeroChk16S10

  ORACLE: spectral-theory/FirstZeroChk16.v (block 10 of `chk16`; no Rocq counterpart)

  Steps `320 … 351` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_10` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_320 : eqI (stepI 16 (13 / 6144) (A16 320) 320) (A16 321) = true := by
  decide +kernel
theorem st16_321 : eqI (stepI 16 (13 / 6144) (A16 321) 321) (A16 322) = true := by
  decide +kernel
theorem st16_322 : eqI (stepI 16 (13 / 6144) (A16 322) 322) (A16 323) = true := by
  decide +kernel
theorem st16_323 : eqI (stepI 16 (13 / 6144) (A16 323) 323) (A16 324) = true := by
  decide +kernel
theorem st16_324 : eqI (stepI 16 (13 / 6144) (A16 324) 324) (A16 325) = true := by
  decide +kernel
theorem st16_325 : eqI (stepI 16 (13 / 6144) (A16 325) 325) (A16 326) = true := by
  decide +kernel
theorem st16_326 : eqI (stepI 16 (13 / 6144) (A16 326) 326) (A16 327) = true := by
  decide +kernel
theorem st16_327 : eqI (stepI 16 (13 / 6144) (A16 327) 327) (A16 328) = true := by
  decide +kernel
theorem st16_328 : eqI (stepI 16 (13 / 6144) (A16 328) 328) (A16 329) = true := by
  decide +kernel
theorem st16_329 : eqI (stepI 16 (13 / 6144) (A16 329) 329) (A16 330) = true := by
  decide +kernel
theorem st16_330 : eqI (stepI 16 (13 / 6144) (A16 330) 330) (A16 331) = true := by
  decide +kernel
theorem st16_331 : eqI (stepI 16 (13 / 6144) (A16 331) 331) (A16 332) = true := by
  decide +kernel
theorem st16_332 : eqI (stepI 16 (13 / 6144) (A16 332) 332) (A16 333) = true := by
  decide +kernel
theorem st16_333 : eqI (stepI 16 (13 / 6144) (A16 333) 333) (A16 334) = true := by
  decide +kernel
theorem st16_334 : eqI (stepI 16 (13 / 6144) (A16 334) 334) (A16 335) = true := by
  decide +kernel
theorem st16_335 : eqI (stepI 16 (13 / 6144) (A16 335) 335) (A16 336) = true := by
  decide +kernel
theorem st16_336 : eqI (stepI 16 (13 / 6144) (A16 336) 336) (A16 337) = true := by
  decide +kernel
theorem st16_337 : eqI (stepI 16 (13 / 6144) (A16 337) 337) (A16 338) = true := by
  decide +kernel
theorem st16_338 : eqI (stepI 16 (13 / 6144) (A16 338) 338) (A16 339) = true := by
  decide +kernel
theorem st16_339 : eqI (stepI 16 (13 / 6144) (A16 339) 339) (A16 340) = true := by
  decide +kernel
theorem st16_340 : eqI (stepI 16 (13 / 6144) (A16 340) 340) (A16 341) = true := by
  decide +kernel
theorem st16_341 : eqI (stepI 16 (13 / 6144) (A16 341) 341) (A16 342) = true := by
  decide +kernel
theorem st16_342 : eqI (stepI 16 (13 / 6144) (A16 342) 342) (A16 343) = true := by
  decide +kernel
theorem st16_343 : eqI (stepI 16 (13 / 6144) (A16 343) 343) (A16 344) = true := by
  decide +kernel
theorem st16_344 : eqI (stepI 16 (13 / 6144) (A16 344) 344) (A16 345) = true := by
  decide +kernel
theorem st16_345 : eqI (stepI 16 (13 / 6144) (A16 345) 345) (A16 346) = true := by
  decide +kernel
theorem st16_346 : eqI (stepI 16 (13 / 6144) (A16 346) 346) (A16 347) = true := by
  decide +kernel
theorem st16_347 : eqI (stepI 16 (13 / 6144) (A16 347) 347) (A16 348) = true := by
  decide +kernel
theorem st16_348 : eqI (stepI 16 (13 / 6144) (A16 348) 348) (A16 349) = true := by
  decide +kernel
theorem st16_349 : eqI (stepI 16 (13 / 6144) (A16 349) 349) (A16 350) = true := by
  decide +kernel
theorem st16_350 : eqI (stepI 16 (13 / 6144) (A16 350) 350) (A16 351) = true := by
  decide +kernel
theorem st16_351 : eqI (stepI 16 (13 / 6144) (A16 351) 351) (A16 352) = true := by
  decide +kernel

/-- Steps `320 … 351`. -/
theorem steps16_10 : stepsOk 16 (13 / 6144) A16 320 32 = true := by
  refine stepsOk_cons _ _ _ 320 31 st16_320 ?_
  refine stepsOk_cons _ _ _ 321 30 st16_321 ?_
  refine stepsOk_cons _ _ _ 322 29 st16_322 ?_
  refine stepsOk_cons _ _ _ 323 28 st16_323 ?_
  refine stepsOk_cons _ _ _ 324 27 st16_324 ?_
  refine stepsOk_cons _ _ _ 325 26 st16_325 ?_
  refine stepsOk_cons _ _ _ 326 25 st16_326 ?_
  refine stepsOk_cons _ _ _ 327 24 st16_327 ?_
  refine stepsOk_cons _ _ _ 328 23 st16_328 ?_
  refine stepsOk_cons _ _ _ 329 22 st16_329 ?_
  refine stepsOk_cons _ _ _ 330 21 st16_330 ?_
  refine stepsOk_cons _ _ _ 331 20 st16_331 ?_
  refine stepsOk_cons _ _ _ 332 19 st16_332 ?_
  refine stepsOk_cons _ _ _ 333 18 st16_333 ?_
  refine stepsOk_cons _ _ _ 334 17 st16_334 ?_
  refine stepsOk_cons _ _ _ 335 16 st16_335 ?_
  refine stepsOk_cons _ _ _ 336 15 st16_336 ?_
  refine stepsOk_cons _ _ _ 337 14 st16_337 ?_
  refine stepsOk_cons _ _ _ 338 13 st16_338 ?_
  refine stepsOk_cons _ _ _ 339 12 st16_339 ?_
  refine stepsOk_cons _ _ _ 340 11 st16_340 ?_
  refine stepsOk_cons _ _ _ 341 10 st16_341 ?_
  refine stepsOk_cons _ _ _ 342 9 st16_342 ?_
  refine stepsOk_cons _ _ _ 343 8 st16_343 ?_
  refine stepsOk_cons _ _ _ 344 7 st16_344 ?_
  refine stepsOk_cons _ _ _ 345 6 st16_345 ?_
  refine stepsOk_cons _ _ _ 346 5 st16_346 ?_
  refine stepsOk_cons _ _ _ 347 4 st16_347 ?_
  refine stepsOk_cons _ _ _ 348 3 st16_348 ?_
  refine stepsOk_cons _ _ _ 349 2 st16_349 ?_
  refine stepsOk_cons _ _ _ 350 1 st16_350 ?_
  exact stepsOk_cons _ _ _ 351 0 st16_351 rfl

end TDLean.Spectral.FirstZeroChk16
