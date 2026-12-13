/-
  TDLean.Spectral.FirstZeroChk16S12

  ORACLE: spectral-theory/FirstZeroChk16.v (block 12 of `chk16`; no Rocq counterpart)

  Steps `384 … 415` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_12` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_384 : eqI (stepI 16 (13 / 6144) (A16 384) 384) (A16 385) = true := by
  decide +kernel
theorem st16_385 : eqI (stepI 16 (13 / 6144) (A16 385) 385) (A16 386) = true := by
  decide +kernel
theorem st16_386 : eqI (stepI 16 (13 / 6144) (A16 386) 386) (A16 387) = true := by
  decide +kernel
theorem st16_387 : eqI (stepI 16 (13 / 6144) (A16 387) 387) (A16 388) = true := by
  decide +kernel
theorem st16_388 : eqI (stepI 16 (13 / 6144) (A16 388) 388) (A16 389) = true := by
  decide +kernel
theorem st16_389 : eqI (stepI 16 (13 / 6144) (A16 389) 389) (A16 390) = true := by
  decide +kernel
theorem st16_390 : eqI (stepI 16 (13 / 6144) (A16 390) 390) (A16 391) = true := by
  decide +kernel
theorem st16_391 : eqI (stepI 16 (13 / 6144) (A16 391) 391) (A16 392) = true := by
  decide +kernel
theorem st16_392 : eqI (stepI 16 (13 / 6144) (A16 392) 392) (A16 393) = true := by
  decide +kernel
theorem st16_393 : eqI (stepI 16 (13 / 6144) (A16 393) 393) (A16 394) = true := by
  decide +kernel
theorem st16_394 : eqI (stepI 16 (13 / 6144) (A16 394) 394) (A16 395) = true := by
  decide +kernel
theorem st16_395 : eqI (stepI 16 (13 / 6144) (A16 395) 395) (A16 396) = true := by
  decide +kernel
theorem st16_396 : eqI (stepI 16 (13 / 6144) (A16 396) 396) (A16 397) = true := by
  decide +kernel
theorem st16_397 : eqI (stepI 16 (13 / 6144) (A16 397) 397) (A16 398) = true := by
  decide +kernel
theorem st16_398 : eqI (stepI 16 (13 / 6144) (A16 398) 398) (A16 399) = true := by
  decide +kernel
theorem st16_399 : eqI (stepI 16 (13 / 6144) (A16 399) 399) (A16 400) = true := by
  decide +kernel
theorem st16_400 : eqI (stepI 16 (13 / 6144) (A16 400) 400) (A16 401) = true := by
  decide +kernel
theorem st16_401 : eqI (stepI 16 (13 / 6144) (A16 401) 401) (A16 402) = true := by
  decide +kernel
theorem st16_402 : eqI (stepI 16 (13 / 6144) (A16 402) 402) (A16 403) = true := by
  decide +kernel
theorem st16_403 : eqI (stepI 16 (13 / 6144) (A16 403) 403) (A16 404) = true := by
  decide +kernel
theorem st16_404 : eqI (stepI 16 (13 / 6144) (A16 404) 404) (A16 405) = true := by
  decide +kernel
theorem st16_405 : eqI (stepI 16 (13 / 6144) (A16 405) 405) (A16 406) = true := by
  decide +kernel
theorem st16_406 : eqI (stepI 16 (13 / 6144) (A16 406) 406) (A16 407) = true := by
  decide +kernel
theorem st16_407 : eqI (stepI 16 (13 / 6144) (A16 407) 407) (A16 408) = true := by
  decide +kernel
theorem st16_408 : eqI (stepI 16 (13 / 6144) (A16 408) 408) (A16 409) = true := by
  decide +kernel
theorem st16_409 : eqI (stepI 16 (13 / 6144) (A16 409) 409) (A16 410) = true := by
  decide +kernel
theorem st16_410 : eqI (stepI 16 (13 / 6144) (A16 410) 410) (A16 411) = true := by
  decide +kernel
theorem st16_411 : eqI (stepI 16 (13 / 6144) (A16 411) 411) (A16 412) = true := by
  decide +kernel
theorem st16_412 : eqI (stepI 16 (13 / 6144) (A16 412) 412) (A16 413) = true := by
  decide +kernel
theorem st16_413 : eqI (stepI 16 (13 / 6144) (A16 413) 413) (A16 414) = true := by
  decide +kernel
theorem st16_414 : eqI (stepI 16 (13 / 6144) (A16 414) 414) (A16 415) = true := by
  decide +kernel
theorem st16_415 : eqI (stepI 16 (13 / 6144) (A16 415) 415) (A16 416) = true := by
  decide +kernel

/-- Steps `384 … 415`. -/
theorem steps16_12 : stepsOk 16 (13 / 6144) A16 384 32 = true := by
  refine stepsOk_cons _ _ _ 384 31 st16_384 ?_
  refine stepsOk_cons _ _ _ 385 30 st16_385 ?_
  refine stepsOk_cons _ _ _ 386 29 st16_386 ?_
  refine stepsOk_cons _ _ _ 387 28 st16_387 ?_
  refine stepsOk_cons _ _ _ 388 27 st16_388 ?_
  refine stepsOk_cons _ _ _ 389 26 st16_389 ?_
  refine stepsOk_cons _ _ _ 390 25 st16_390 ?_
  refine stepsOk_cons _ _ _ 391 24 st16_391 ?_
  refine stepsOk_cons _ _ _ 392 23 st16_392 ?_
  refine stepsOk_cons _ _ _ 393 22 st16_393 ?_
  refine stepsOk_cons _ _ _ 394 21 st16_394 ?_
  refine stepsOk_cons _ _ _ 395 20 st16_395 ?_
  refine stepsOk_cons _ _ _ 396 19 st16_396 ?_
  refine stepsOk_cons _ _ _ 397 18 st16_397 ?_
  refine stepsOk_cons _ _ _ 398 17 st16_398 ?_
  refine stepsOk_cons _ _ _ 399 16 st16_399 ?_
  refine stepsOk_cons _ _ _ 400 15 st16_400 ?_
  refine stepsOk_cons _ _ _ 401 14 st16_401 ?_
  refine stepsOk_cons _ _ _ 402 13 st16_402 ?_
  refine stepsOk_cons _ _ _ 403 12 st16_403 ?_
  refine stepsOk_cons _ _ _ 404 11 st16_404 ?_
  refine stepsOk_cons _ _ _ 405 10 st16_405 ?_
  refine stepsOk_cons _ _ _ 406 9 st16_406 ?_
  refine stepsOk_cons _ _ _ 407 8 st16_407 ?_
  refine stepsOk_cons _ _ _ 408 7 st16_408 ?_
  refine stepsOk_cons _ _ _ 409 6 st16_409 ?_
  refine stepsOk_cons _ _ _ 410 5 st16_410 ?_
  refine stepsOk_cons _ _ _ 411 4 st16_411 ?_
  refine stepsOk_cons _ _ _ 412 3 st16_412 ?_
  refine stepsOk_cons _ _ _ 413 2 st16_413 ?_
  refine stepsOk_cons _ _ _ 414 1 st16_414 ?_
  exact stepsOk_cons _ _ _ 415 0 st16_415 rfl

end TDLean.Spectral.FirstZeroChk16
