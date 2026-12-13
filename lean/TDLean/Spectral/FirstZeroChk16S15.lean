/-
  TDLean.Spectral.FirstZeroChk16S15

  ORACLE: spectral-theory/FirstZeroChk16.v (block 15 of `chk16`; no Rocq counterpart)

  Steps `480 … 511` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_15` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_480 : eqI (stepI 16 (13 / 6144) (A16 480) 480) (A16 481) = true := by
  decide +kernel
theorem st16_481 : eqI (stepI 16 (13 / 6144) (A16 481) 481) (A16 482) = true := by
  decide +kernel
theorem st16_482 : eqI (stepI 16 (13 / 6144) (A16 482) 482) (A16 483) = true := by
  decide +kernel
theorem st16_483 : eqI (stepI 16 (13 / 6144) (A16 483) 483) (A16 484) = true := by
  decide +kernel
theorem st16_484 : eqI (stepI 16 (13 / 6144) (A16 484) 484) (A16 485) = true := by
  decide +kernel
theorem st16_485 : eqI (stepI 16 (13 / 6144) (A16 485) 485) (A16 486) = true := by
  decide +kernel
theorem st16_486 : eqI (stepI 16 (13 / 6144) (A16 486) 486) (A16 487) = true := by
  decide +kernel
theorem st16_487 : eqI (stepI 16 (13 / 6144) (A16 487) 487) (A16 488) = true := by
  decide +kernel
theorem st16_488 : eqI (stepI 16 (13 / 6144) (A16 488) 488) (A16 489) = true := by
  decide +kernel
theorem st16_489 : eqI (stepI 16 (13 / 6144) (A16 489) 489) (A16 490) = true := by
  decide +kernel
theorem st16_490 : eqI (stepI 16 (13 / 6144) (A16 490) 490) (A16 491) = true := by
  decide +kernel
theorem st16_491 : eqI (stepI 16 (13 / 6144) (A16 491) 491) (A16 492) = true := by
  decide +kernel
theorem st16_492 : eqI (stepI 16 (13 / 6144) (A16 492) 492) (A16 493) = true := by
  decide +kernel
theorem st16_493 : eqI (stepI 16 (13 / 6144) (A16 493) 493) (A16 494) = true := by
  decide +kernel
theorem st16_494 : eqI (stepI 16 (13 / 6144) (A16 494) 494) (A16 495) = true := by
  decide +kernel
theorem st16_495 : eqI (stepI 16 (13 / 6144) (A16 495) 495) (A16 496) = true := by
  decide +kernel
theorem st16_496 : eqI (stepI 16 (13 / 6144) (A16 496) 496) (A16 497) = true := by
  decide +kernel
theorem st16_497 : eqI (stepI 16 (13 / 6144) (A16 497) 497) (A16 498) = true := by
  decide +kernel
theorem st16_498 : eqI (stepI 16 (13 / 6144) (A16 498) 498) (A16 499) = true := by
  decide +kernel
theorem st16_499 : eqI (stepI 16 (13 / 6144) (A16 499) 499) (A16 500) = true := by
  decide +kernel
theorem st16_500 : eqI (stepI 16 (13 / 6144) (A16 500) 500) (A16 501) = true := by
  decide +kernel
theorem st16_501 : eqI (stepI 16 (13 / 6144) (A16 501) 501) (A16 502) = true := by
  decide +kernel
theorem st16_502 : eqI (stepI 16 (13 / 6144) (A16 502) 502) (A16 503) = true := by
  decide +kernel
theorem st16_503 : eqI (stepI 16 (13 / 6144) (A16 503) 503) (A16 504) = true := by
  decide +kernel
theorem st16_504 : eqI (stepI 16 (13 / 6144) (A16 504) 504) (A16 505) = true := by
  decide +kernel
theorem st16_505 : eqI (stepI 16 (13 / 6144) (A16 505) 505) (A16 506) = true := by
  decide +kernel
theorem st16_506 : eqI (stepI 16 (13 / 6144) (A16 506) 506) (A16 507) = true := by
  decide +kernel
theorem st16_507 : eqI (stepI 16 (13 / 6144) (A16 507) 507) (A16 508) = true := by
  decide +kernel
theorem st16_508 : eqI (stepI 16 (13 / 6144) (A16 508) 508) (A16 509) = true := by
  decide +kernel
theorem st16_509 : eqI (stepI 16 (13 / 6144) (A16 509) 509) (A16 510) = true := by
  decide +kernel
theorem st16_510 : eqI (stepI 16 (13 / 6144) (A16 510) 510) (A16 511) = true := by
  decide +kernel
theorem st16_511 : eqI (stepI 16 (13 / 6144) (A16 511) 511) (A16 512) = true := by
  decide +kernel

/-- Steps `480 … 511`. -/
theorem steps16_15 : stepsOk 16 (13 / 6144) A16 480 32 = true := by
  refine stepsOk_cons _ _ _ 480 31 st16_480 ?_
  refine stepsOk_cons _ _ _ 481 30 st16_481 ?_
  refine stepsOk_cons _ _ _ 482 29 st16_482 ?_
  refine stepsOk_cons _ _ _ 483 28 st16_483 ?_
  refine stepsOk_cons _ _ _ 484 27 st16_484 ?_
  refine stepsOk_cons _ _ _ 485 26 st16_485 ?_
  refine stepsOk_cons _ _ _ 486 25 st16_486 ?_
  refine stepsOk_cons _ _ _ 487 24 st16_487 ?_
  refine stepsOk_cons _ _ _ 488 23 st16_488 ?_
  refine stepsOk_cons _ _ _ 489 22 st16_489 ?_
  refine stepsOk_cons _ _ _ 490 21 st16_490 ?_
  refine stepsOk_cons _ _ _ 491 20 st16_491 ?_
  refine stepsOk_cons _ _ _ 492 19 st16_492 ?_
  refine stepsOk_cons _ _ _ 493 18 st16_493 ?_
  refine stepsOk_cons _ _ _ 494 17 st16_494 ?_
  refine stepsOk_cons _ _ _ 495 16 st16_495 ?_
  refine stepsOk_cons _ _ _ 496 15 st16_496 ?_
  refine stepsOk_cons _ _ _ 497 14 st16_497 ?_
  refine stepsOk_cons _ _ _ 498 13 st16_498 ?_
  refine stepsOk_cons _ _ _ 499 12 st16_499 ?_
  refine stepsOk_cons _ _ _ 500 11 st16_500 ?_
  refine stepsOk_cons _ _ _ 501 10 st16_501 ?_
  refine stepsOk_cons _ _ _ 502 9 st16_502 ?_
  refine stepsOk_cons _ _ _ 503 8 st16_503 ?_
  refine stepsOk_cons _ _ _ 504 7 st16_504 ?_
  refine stepsOk_cons _ _ _ 505 6 st16_505 ?_
  refine stepsOk_cons _ _ _ 506 5 st16_506 ?_
  refine stepsOk_cons _ _ _ 507 4 st16_507 ?_
  refine stepsOk_cons _ _ _ 508 3 st16_508 ?_
  refine stepsOk_cons _ _ _ 509 2 st16_509 ?_
  refine stepsOk_cons _ _ _ 510 1 st16_510 ?_
  exact stepsOk_cons _ _ _ 511 0 st16_511 rfl

end TDLean.Spectral.FirstZeroChk16
