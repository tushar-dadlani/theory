/-
  TDLean.Spectral.FirstZeroChk16S16

  ORACLE: spectral-theory/FirstZeroChk16.v (block 16 of `chk16`; no Rocq counterpart)

  Steps `512 … 543` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_16` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_512 : eqI (stepI 16 (13 / 6144) (A16 512) 512) (A16 513) = true := by
  decide +kernel
theorem st16_513 : eqI (stepI 16 (13 / 6144) (A16 513) 513) (A16 514) = true := by
  decide +kernel
theorem st16_514 : eqI (stepI 16 (13 / 6144) (A16 514) 514) (A16 515) = true := by
  decide +kernel
theorem st16_515 : eqI (stepI 16 (13 / 6144) (A16 515) 515) (A16 516) = true := by
  decide +kernel
theorem st16_516 : eqI (stepI 16 (13 / 6144) (A16 516) 516) (A16 517) = true := by
  decide +kernel
theorem st16_517 : eqI (stepI 16 (13 / 6144) (A16 517) 517) (A16 518) = true := by
  decide +kernel
theorem st16_518 : eqI (stepI 16 (13 / 6144) (A16 518) 518) (A16 519) = true := by
  decide +kernel
theorem st16_519 : eqI (stepI 16 (13 / 6144) (A16 519) 519) (A16 520) = true := by
  decide +kernel
theorem st16_520 : eqI (stepI 16 (13 / 6144) (A16 520) 520) (A16 521) = true := by
  decide +kernel
theorem st16_521 : eqI (stepI 16 (13 / 6144) (A16 521) 521) (A16 522) = true := by
  decide +kernel
theorem st16_522 : eqI (stepI 16 (13 / 6144) (A16 522) 522) (A16 523) = true := by
  decide +kernel
theorem st16_523 : eqI (stepI 16 (13 / 6144) (A16 523) 523) (A16 524) = true := by
  decide +kernel
theorem st16_524 : eqI (stepI 16 (13 / 6144) (A16 524) 524) (A16 525) = true := by
  decide +kernel
theorem st16_525 : eqI (stepI 16 (13 / 6144) (A16 525) 525) (A16 526) = true := by
  decide +kernel
theorem st16_526 : eqI (stepI 16 (13 / 6144) (A16 526) 526) (A16 527) = true := by
  decide +kernel
theorem st16_527 : eqI (stepI 16 (13 / 6144) (A16 527) 527) (A16 528) = true := by
  decide +kernel
theorem st16_528 : eqI (stepI 16 (13 / 6144) (A16 528) 528) (A16 529) = true := by
  decide +kernel
theorem st16_529 : eqI (stepI 16 (13 / 6144) (A16 529) 529) (A16 530) = true := by
  decide +kernel
theorem st16_530 : eqI (stepI 16 (13 / 6144) (A16 530) 530) (A16 531) = true := by
  decide +kernel
theorem st16_531 : eqI (stepI 16 (13 / 6144) (A16 531) 531) (A16 532) = true := by
  decide +kernel
theorem st16_532 : eqI (stepI 16 (13 / 6144) (A16 532) 532) (A16 533) = true := by
  decide +kernel
theorem st16_533 : eqI (stepI 16 (13 / 6144) (A16 533) 533) (A16 534) = true := by
  decide +kernel
theorem st16_534 : eqI (stepI 16 (13 / 6144) (A16 534) 534) (A16 535) = true := by
  decide +kernel
theorem st16_535 : eqI (stepI 16 (13 / 6144) (A16 535) 535) (A16 536) = true := by
  decide +kernel
theorem st16_536 : eqI (stepI 16 (13 / 6144) (A16 536) 536) (A16 537) = true := by
  decide +kernel
theorem st16_537 : eqI (stepI 16 (13 / 6144) (A16 537) 537) (A16 538) = true := by
  decide +kernel
theorem st16_538 : eqI (stepI 16 (13 / 6144) (A16 538) 538) (A16 539) = true := by
  decide +kernel
theorem st16_539 : eqI (stepI 16 (13 / 6144) (A16 539) 539) (A16 540) = true := by
  decide +kernel
theorem st16_540 : eqI (stepI 16 (13 / 6144) (A16 540) 540) (A16 541) = true := by
  decide +kernel
theorem st16_541 : eqI (stepI 16 (13 / 6144) (A16 541) 541) (A16 542) = true := by
  decide +kernel
theorem st16_542 : eqI (stepI 16 (13 / 6144) (A16 542) 542) (A16 543) = true := by
  decide +kernel
theorem st16_543 : eqI (stepI 16 (13 / 6144) (A16 543) 543) (A16 544) = true := by
  decide +kernel

/-- Steps `512 … 543`. -/
theorem steps16_16 : stepsOk 16 (13 / 6144) A16 512 32 = true := by
  refine stepsOk_cons _ _ _ 512 31 st16_512 ?_
  refine stepsOk_cons _ _ _ 513 30 st16_513 ?_
  refine stepsOk_cons _ _ _ 514 29 st16_514 ?_
  refine stepsOk_cons _ _ _ 515 28 st16_515 ?_
  refine stepsOk_cons _ _ _ 516 27 st16_516 ?_
  refine stepsOk_cons _ _ _ 517 26 st16_517 ?_
  refine stepsOk_cons _ _ _ 518 25 st16_518 ?_
  refine stepsOk_cons _ _ _ 519 24 st16_519 ?_
  refine stepsOk_cons _ _ _ 520 23 st16_520 ?_
  refine stepsOk_cons _ _ _ 521 22 st16_521 ?_
  refine stepsOk_cons _ _ _ 522 21 st16_522 ?_
  refine stepsOk_cons _ _ _ 523 20 st16_523 ?_
  refine stepsOk_cons _ _ _ 524 19 st16_524 ?_
  refine stepsOk_cons _ _ _ 525 18 st16_525 ?_
  refine stepsOk_cons _ _ _ 526 17 st16_526 ?_
  refine stepsOk_cons _ _ _ 527 16 st16_527 ?_
  refine stepsOk_cons _ _ _ 528 15 st16_528 ?_
  refine stepsOk_cons _ _ _ 529 14 st16_529 ?_
  refine stepsOk_cons _ _ _ 530 13 st16_530 ?_
  refine stepsOk_cons _ _ _ 531 12 st16_531 ?_
  refine stepsOk_cons _ _ _ 532 11 st16_532 ?_
  refine stepsOk_cons _ _ _ 533 10 st16_533 ?_
  refine stepsOk_cons _ _ _ 534 9 st16_534 ?_
  refine stepsOk_cons _ _ _ 535 8 st16_535 ?_
  refine stepsOk_cons _ _ _ 536 7 st16_536 ?_
  refine stepsOk_cons _ _ _ 537 6 st16_537 ?_
  refine stepsOk_cons _ _ _ 538 5 st16_538 ?_
  refine stepsOk_cons _ _ _ 539 4 st16_539 ?_
  refine stepsOk_cons _ _ _ 540 3 st16_540 ?_
  refine stepsOk_cons _ _ _ 541 2 st16_541 ?_
  refine stepsOk_cons _ _ _ 542 1 st16_542 ?_
  exact stepsOk_cons _ _ _ 543 0 st16_543 rfl

end TDLean.Spectral.FirstZeroChk16
