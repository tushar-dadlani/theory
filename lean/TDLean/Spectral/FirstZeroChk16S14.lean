/-
  TDLean.Spectral.FirstZeroChk16S14

  ORACLE: spectral-theory/FirstZeroChk16.v (block 14 of `chk16`; no Rocq counterpart)

  Steps `448 … 479` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_14` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_448 : eqI (stepI 16 (13 / 6144) (A16 448) 448) (A16 449) = true := by
  decide +kernel
theorem st16_449 : eqI (stepI 16 (13 / 6144) (A16 449) 449) (A16 450) = true := by
  decide +kernel
theorem st16_450 : eqI (stepI 16 (13 / 6144) (A16 450) 450) (A16 451) = true := by
  decide +kernel
theorem st16_451 : eqI (stepI 16 (13 / 6144) (A16 451) 451) (A16 452) = true := by
  decide +kernel
theorem st16_452 : eqI (stepI 16 (13 / 6144) (A16 452) 452) (A16 453) = true := by
  decide +kernel
theorem st16_453 : eqI (stepI 16 (13 / 6144) (A16 453) 453) (A16 454) = true := by
  decide +kernel
theorem st16_454 : eqI (stepI 16 (13 / 6144) (A16 454) 454) (A16 455) = true := by
  decide +kernel
theorem st16_455 : eqI (stepI 16 (13 / 6144) (A16 455) 455) (A16 456) = true := by
  decide +kernel
theorem st16_456 : eqI (stepI 16 (13 / 6144) (A16 456) 456) (A16 457) = true := by
  decide +kernel
theorem st16_457 : eqI (stepI 16 (13 / 6144) (A16 457) 457) (A16 458) = true := by
  decide +kernel
theorem st16_458 : eqI (stepI 16 (13 / 6144) (A16 458) 458) (A16 459) = true := by
  decide +kernel
theorem st16_459 : eqI (stepI 16 (13 / 6144) (A16 459) 459) (A16 460) = true := by
  decide +kernel
theorem st16_460 : eqI (stepI 16 (13 / 6144) (A16 460) 460) (A16 461) = true := by
  decide +kernel
theorem st16_461 : eqI (stepI 16 (13 / 6144) (A16 461) 461) (A16 462) = true := by
  decide +kernel
theorem st16_462 : eqI (stepI 16 (13 / 6144) (A16 462) 462) (A16 463) = true := by
  decide +kernel
theorem st16_463 : eqI (stepI 16 (13 / 6144) (A16 463) 463) (A16 464) = true := by
  decide +kernel
theorem st16_464 : eqI (stepI 16 (13 / 6144) (A16 464) 464) (A16 465) = true := by
  decide +kernel
theorem st16_465 : eqI (stepI 16 (13 / 6144) (A16 465) 465) (A16 466) = true := by
  decide +kernel
theorem st16_466 : eqI (stepI 16 (13 / 6144) (A16 466) 466) (A16 467) = true := by
  decide +kernel
theorem st16_467 : eqI (stepI 16 (13 / 6144) (A16 467) 467) (A16 468) = true := by
  decide +kernel
theorem st16_468 : eqI (stepI 16 (13 / 6144) (A16 468) 468) (A16 469) = true := by
  decide +kernel
theorem st16_469 : eqI (stepI 16 (13 / 6144) (A16 469) 469) (A16 470) = true := by
  decide +kernel
theorem st16_470 : eqI (stepI 16 (13 / 6144) (A16 470) 470) (A16 471) = true := by
  decide +kernel
theorem st16_471 : eqI (stepI 16 (13 / 6144) (A16 471) 471) (A16 472) = true := by
  decide +kernel
theorem st16_472 : eqI (stepI 16 (13 / 6144) (A16 472) 472) (A16 473) = true := by
  decide +kernel
theorem st16_473 : eqI (stepI 16 (13 / 6144) (A16 473) 473) (A16 474) = true := by
  decide +kernel
theorem st16_474 : eqI (stepI 16 (13 / 6144) (A16 474) 474) (A16 475) = true := by
  decide +kernel
theorem st16_475 : eqI (stepI 16 (13 / 6144) (A16 475) 475) (A16 476) = true := by
  decide +kernel
theorem st16_476 : eqI (stepI 16 (13 / 6144) (A16 476) 476) (A16 477) = true := by
  decide +kernel
theorem st16_477 : eqI (stepI 16 (13 / 6144) (A16 477) 477) (A16 478) = true := by
  decide +kernel
theorem st16_478 : eqI (stepI 16 (13 / 6144) (A16 478) 478) (A16 479) = true := by
  decide +kernel
theorem st16_479 : eqI (stepI 16 (13 / 6144) (A16 479) 479) (A16 480) = true := by
  decide +kernel

/-- Steps `448 … 479`. -/
theorem steps16_14 : stepsOk 16 (13 / 6144) A16 448 32 = true := by
  refine stepsOk_cons _ _ _ 448 31 st16_448 ?_
  refine stepsOk_cons _ _ _ 449 30 st16_449 ?_
  refine stepsOk_cons _ _ _ 450 29 st16_450 ?_
  refine stepsOk_cons _ _ _ 451 28 st16_451 ?_
  refine stepsOk_cons _ _ _ 452 27 st16_452 ?_
  refine stepsOk_cons _ _ _ 453 26 st16_453 ?_
  refine stepsOk_cons _ _ _ 454 25 st16_454 ?_
  refine stepsOk_cons _ _ _ 455 24 st16_455 ?_
  refine stepsOk_cons _ _ _ 456 23 st16_456 ?_
  refine stepsOk_cons _ _ _ 457 22 st16_457 ?_
  refine stepsOk_cons _ _ _ 458 21 st16_458 ?_
  refine stepsOk_cons _ _ _ 459 20 st16_459 ?_
  refine stepsOk_cons _ _ _ 460 19 st16_460 ?_
  refine stepsOk_cons _ _ _ 461 18 st16_461 ?_
  refine stepsOk_cons _ _ _ 462 17 st16_462 ?_
  refine stepsOk_cons _ _ _ 463 16 st16_463 ?_
  refine stepsOk_cons _ _ _ 464 15 st16_464 ?_
  refine stepsOk_cons _ _ _ 465 14 st16_465 ?_
  refine stepsOk_cons _ _ _ 466 13 st16_466 ?_
  refine stepsOk_cons _ _ _ 467 12 st16_467 ?_
  refine stepsOk_cons _ _ _ 468 11 st16_468 ?_
  refine stepsOk_cons _ _ _ 469 10 st16_469 ?_
  refine stepsOk_cons _ _ _ 470 9 st16_470 ?_
  refine stepsOk_cons _ _ _ 471 8 st16_471 ?_
  refine stepsOk_cons _ _ _ 472 7 st16_472 ?_
  refine stepsOk_cons _ _ _ 473 6 st16_473 ?_
  refine stepsOk_cons _ _ _ 474 5 st16_474 ?_
  refine stepsOk_cons _ _ _ 475 4 st16_475 ?_
  refine stepsOk_cons _ _ _ 476 3 st16_476 ?_
  refine stepsOk_cons _ _ _ 477 2 st16_477 ?_
  refine stepsOk_cons _ _ _ 478 1 st16_478 ?_
  exact stepsOk_cons _ _ _ 479 0 st16_479 rfl

end TDLean.Spectral.FirstZeroChk16
