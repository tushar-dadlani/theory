/-
  TDLean.Spectral.FirstZeroChk16S13

  ORACLE: spectral-theory/FirstZeroChk16.v (block 13 of `chk16`; no Rocq counterpart)

  Steps `416 … 447` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_13` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_416 : eqI (stepI 16 (13 / 6144) (A16 416) 416) (A16 417) = true := by
  decide +kernel
theorem st16_417 : eqI (stepI 16 (13 / 6144) (A16 417) 417) (A16 418) = true := by
  decide +kernel
theorem st16_418 : eqI (stepI 16 (13 / 6144) (A16 418) 418) (A16 419) = true := by
  decide +kernel
theorem st16_419 : eqI (stepI 16 (13 / 6144) (A16 419) 419) (A16 420) = true := by
  decide +kernel
theorem st16_420 : eqI (stepI 16 (13 / 6144) (A16 420) 420) (A16 421) = true := by
  decide +kernel
theorem st16_421 : eqI (stepI 16 (13 / 6144) (A16 421) 421) (A16 422) = true := by
  decide +kernel
theorem st16_422 : eqI (stepI 16 (13 / 6144) (A16 422) 422) (A16 423) = true := by
  decide +kernel
theorem st16_423 : eqI (stepI 16 (13 / 6144) (A16 423) 423) (A16 424) = true := by
  decide +kernel
theorem st16_424 : eqI (stepI 16 (13 / 6144) (A16 424) 424) (A16 425) = true := by
  decide +kernel
theorem st16_425 : eqI (stepI 16 (13 / 6144) (A16 425) 425) (A16 426) = true := by
  decide +kernel
theorem st16_426 : eqI (stepI 16 (13 / 6144) (A16 426) 426) (A16 427) = true := by
  decide +kernel
theorem st16_427 : eqI (stepI 16 (13 / 6144) (A16 427) 427) (A16 428) = true := by
  decide +kernel
theorem st16_428 : eqI (stepI 16 (13 / 6144) (A16 428) 428) (A16 429) = true := by
  decide +kernel
theorem st16_429 : eqI (stepI 16 (13 / 6144) (A16 429) 429) (A16 430) = true := by
  decide +kernel
theorem st16_430 : eqI (stepI 16 (13 / 6144) (A16 430) 430) (A16 431) = true := by
  decide +kernel
theorem st16_431 : eqI (stepI 16 (13 / 6144) (A16 431) 431) (A16 432) = true := by
  decide +kernel
theorem st16_432 : eqI (stepI 16 (13 / 6144) (A16 432) 432) (A16 433) = true := by
  decide +kernel
theorem st16_433 : eqI (stepI 16 (13 / 6144) (A16 433) 433) (A16 434) = true := by
  decide +kernel
theorem st16_434 : eqI (stepI 16 (13 / 6144) (A16 434) 434) (A16 435) = true := by
  decide +kernel
theorem st16_435 : eqI (stepI 16 (13 / 6144) (A16 435) 435) (A16 436) = true := by
  decide +kernel
theorem st16_436 : eqI (stepI 16 (13 / 6144) (A16 436) 436) (A16 437) = true := by
  decide +kernel
theorem st16_437 : eqI (stepI 16 (13 / 6144) (A16 437) 437) (A16 438) = true := by
  decide +kernel
theorem st16_438 : eqI (stepI 16 (13 / 6144) (A16 438) 438) (A16 439) = true := by
  decide +kernel
theorem st16_439 : eqI (stepI 16 (13 / 6144) (A16 439) 439) (A16 440) = true := by
  decide +kernel
theorem st16_440 : eqI (stepI 16 (13 / 6144) (A16 440) 440) (A16 441) = true := by
  decide +kernel
theorem st16_441 : eqI (stepI 16 (13 / 6144) (A16 441) 441) (A16 442) = true := by
  decide +kernel
theorem st16_442 : eqI (stepI 16 (13 / 6144) (A16 442) 442) (A16 443) = true := by
  decide +kernel
theorem st16_443 : eqI (stepI 16 (13 / 6144) (A16 443) 443) (A16 444) = true := by
  decide +kernel
theorem st16_444 : eqI (stepI 16 (13 / 6144) (A16 444) 444) (A16 445) = true := by
  decide +kernel
theorem st16_445 : eqI (stepI 16 (13 / 6144) (A16 445) 445) (A16 446) = true := by
  decide +kernel
theorem st16_446 : eqI (stepI 16 (13 / 6144) (A16 446) 446) (A16 447) = true := by
  decide +kernel
theorem st16_447 : eqI (stepI 16 (13 / 6144) (A16 447) 447) (A16 448) = true := by
  decide +kernel

/-- Steps `416 … 447`. -/
theorem steps16_13 : stepsOk 16 (13 / 6144) A16 416 32 = true := by
  refine stepsOk_cons _ _ _ 416 31 st16_416 ?_
  refine stepsOk_cons _ _ _ 417 30 st16_417 ?_
  refine stepsOk_cons _ _ _ 418 29 st16_418 ?_
  refine stepsOk_cons _ _ _ 419 28 st16_419 ?_
  refine stepsOk_cons _ _ _ 420 27 st16_420 ?_
  refine stepsOk_cons _ _ _ 421 26 st16_421 ?_
  refine stepsOk_cons _ _ _ 422 25 st16_422 ?_
  refine stepsOk_cons _ _ _ 423 24 st16_423 ?_
  refine stepsOk_cons _ _ _ 424 23 st16_424 ?_
  refine stepsOk_cons _ _ _ 425 22 st16_425 ?_
  refine stepsOk_cons _ _ _ 426 21 st16_426 ?_
  refine stepsOk_cons _ _ _ 427 20 st16_427 ?_
  refine stepsOk_cons _ _ _ 428 19 st16_428 ?_
  refine stepsOk_cons _ _ _ 429 18 st16_429 ?_
  refine stepsOk_cons _ _ _ 430 17 st16_430 ?_
  refine stepsOk_cons _ _ _ 431 16 st16_431 ?_
  refine stepsOk_cons _ _ _ 432 15 st16_432 ?_
  refine stepsOk_cons _ _ _ 433 14 st16_433 ?_
  refine stepsOk_cons _ _ _ 434 13 st16_434 ?_
  refine stepsOk_cons _ _ _ 435 12 st16_435 ?_
  refine stepsOk_cons _ _ _ 436 11 st16_436 ?_
  refine stepsOk_cons _ _ _ 437 10 st16_437 ?_
  refine stepsOk_cons _ _ _ 438 9 st16_438 ?_
  refine stepsOk_cons _ _ _ 439 8 st16_439 ?_
  refine stepsOk_cons _ _ _ 440 7 st16_440 ?_
  refine stepsOk_cons _ _ _ 441 6 st16_441 ?_
  refine stepsOk_cons _ _ _ 442 5 st16_442 ?_
  refine stepsOk_cons _ _ _ 443 4 st16_443 ?_
  refine stepsOk_cons _ _ _ 444 3 st16_444 ?_
  refine stepsOk_cons _ _ _ 445 2 st16_445 ?_
  refine stepsOk_cons _ _ _ 446 1 st16_446 ?_
  exact stepsOk_cons _ _ _ 447 0 st16_447 rfl

end TDLean.Spectral.FirstZeroChk16
