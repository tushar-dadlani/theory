/-
  TDLean.Spectral.FirstZeroChk16S11

  ORACLE: spectral-theory/FirstZeroChk16.v (block 11 of `chk16`; no Rocq counterpart)

  Steps `352 … 383` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_11` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_352 : eqI (stepI 16 (13 / 6144) (A16 352) 352) (A16 353) = true := by
  decide +kernel
theorem st16_353 : eqI (stepI 16 (13 / 6144) (A16 353) 353) (A16 354) = true := by
  decide +kernel
theorem st16_354 : eqI (stepI 16 (13 / 6144) (A16 354) 354) (A16 355) = true := by
  decide +kernel
theorem st16_355 : eqI (stepI 16 (13 / 6144) (A16 355) 355) (A16 356) = true := by
  decide +kernel
theorem st16_356 : eqI (stepI 16 (13 / 6144) (A16 356) 356) (A16 357) = true := by
  decide +kernel
theorem st16_357 : eqI (stepI 16 (13 / 6144) (A16 357) 357) (A16 358) = true := by
  decide +kernel
theorem st16_358 : eqI (stepI 16 (13 / 6144) (A16 358) 358) (A16 359) = true := by
  decide +kernel
theorem st16_359 : eqI (stepI 16 (13 / 6144) (A16 359) 359) (A16 360) = true := by
  decide +kernel
theorem st16_360 : eqI (stepI 16 (13 / 6144) (A16 360) 360) (A16 361) = true := by
  decide +kernel
theorem st16_361 : eqI (stepI 16 (13 / 6144) (A16 361) 361) (A16 362) = true := by
  decide +kernel
theorem st16_362 : eqI (stepI 16 (13 / 6144) (A16 362) 362) (A16 363) = true := by
  decide +kernel
theorem st16_363 : eqI (stepI 16 (13 / 6144) (A16 363) 363) (A16 364) = true := by
  decide +kernel
theorem st16_364 : eqI (stepI 16 (13 / 6144) (A16 364) 364) (A16 365) = true := by
  decide +kernel
theorem st16_365 : eqI (stepI 16 (13 / 6144) (A16 365) 365) (A16 366) = true := by
  decide +kernel
theorem st16_366 : eqI (stepI 16 (13 / 6144) (A16 366) 366) (A16 367) = true := by
  decide +kernel
theorem st16_367 : eqI (stepI 16 (13 / 6144) (A16 367) 367) (A16 368) = true := by
  decide +kernel
theorem st16_368 : eqI (stepI 16 (13 / 6144) (A16 368) 368) (A16 369) = true := by
  decide +kernel
theorem st16_369 : eqI (stepI 16 (13 / 6144) (A16 369) 369) (A16 370) = true := by
  decide +kernel
theorem st16_370 : eqI (stepI 16 (13 / 6144) (A16 370) 370) (A16 371) = true := by
  decide +kernel
theorem st16_371 : eqI (stepI 16 (13 / 6144) (A16 371) 371) (A16 372) = true := by
  decide +kernel
theorem st16_372 : eqI (stepI 16 (13 / 6144) (A16 372) 372) (A16 373) = true := by
  decide +kernel
theorem st16_373 : eqI (stepI 16 (13 / 6144) (A16 373) 373) (A16 374) = true := by
  decide +kernel
theorem st16_374 : eqI (stepI 16 (13 / 6144) (A16 374) 374) (A16 375) = true := by
  decide +kernel
theorem st16_375 : eqI (stepI 16 (13 / 6144) (A16 375) 375) (A16 376) = true := by
  decide +kernel
theorem st16_376 : eqI (stepI 16 (13 / 6144) (A16 376) 376) (A16 377) = true := by
  decide +kernel
theorem st16_377 : eqI (stepI 16 (13 / 6144) (A16 377) 377) (A16 378) = true := by
  decide +kernel
theorem st16_378 : eqI (stepI 16 (13 / 6144) (A16 378) 378) (A16 379) = true := by
  decide +kernel
theorem st16_379 : eqI (stepI 16 (13 / 6144) (A16 379) 379) (A16 380) = true := by
  decide +kernel
theorem st16_380 : eqI (stepI 16 (13 / 6144) (A16 380) 380) (A16 381) = true := by
  decide +kernel
theorem st16_381 : eqI (stepI 16 (13 / 6144) (A16 381) 381) (A16 382) = true := by
  decide +kernel
theorem st16_382 : eqI (stepI 16 (13 / 6144) (A16 382) 382) (A16 383) = true := by
  decide +kernel
theorem st16_383 : eqI (stepI 16 (13 / 6144) (A16 383) 383) (A16 384) = true := by
  decide +kernel

/-- Steps `352 … 383`. -/
theorem steps16_11 : stepsOk 16 (13 / 6144) A16 352 32 = true := by
  refine stepsOk_cons _ _ _ 352 31 st16_352 ?_
  refine stepsOk_cons _ _ _ 353 30 st16_353 ?_
  refine stepsOk_cons _ _ _ 354 29 st16_354 ?_
  refine stepsOk_cons _ _ _ 355 28 st16_355 ?_
  refine stepsOk_cons _ _ _ 356 27 st16_356 ?_
  refine stepsOk_cons _ _ _ 357 26 st16_357 ?_
  refine stepsOk_cons _ _ _ 358 25 st16_358 ?_
  refine stepsOk_cons _ _ _ 359 24 st16_359 ?_
  refine stepsOk_cons _ _ _ 360 23 st16_360 ?_
  refine stepsOk_cons _ _ _ 361 22 st16_361 ?_
  refine stepsOk_cons _ _ _ 362 21 st16_362 ?_
  refine stepsOk_cons _ _ _ 363 20 st16_363 ?_
  refine stepsOk_cons _ _ _ 364 19 st16_364 ?_
  refine stepsOk_cons _ _ _ 365 18 st16_365 ?_
  refine stepsOk_cons _ _ _ 366 17 st16_366 ?_
  refine stepsOk_cons _ _ _ 367 16 st16_367 ?_
  refine stepsOk_cons _ _ _ 368 15 st16_368 ?_
  refine stepsOk_cons _ _ _ 369 14 st16_369 ?_
  refine stepsOk_cons _ _ _ 370 13 st16_370 ?_
  refine stepsOk_cons _ _ _ 371 12 st16_371 ?_
  refine stepsOk_cons _ _ _ 372 11 st16_372 ?_
  refine stepsOk_cons _ _ _ 373 10 st16_373 ?_
  refine stepsOk_cons _ _ _ 374 9 st16_374 ?_
  refine stepsOk_cons _ _ _ 375 8 st16_375 ?_
  refine stepsOk_cons _ _ _ 376 7 st16_376 ?_
  refine stepsOk_cons _ _ _ 377 6 st16_377 ?_
  refine stepsOk_cons _ _ _ 378 5 st16_378 ?_
  refine stepsOk_cons _ _ _ 379 4 st16_379 ?_
  refine stepsOk_cons _ _ _ 380 3 st16_380 ?_
  refine stepsOk_cons _ _ _ 381 2 st16_381 ?_
  refine stepsOk_cons _ _ _ 382 1 st16_382 ?_
  exact stepsOk_cons _ _ _ 383 0 st16_383 rfl

end TDLean.Spectral.FirstZeroChk16
