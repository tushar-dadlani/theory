/-
  TDLean.Spectral.FirstZeroChk16S17

  ORACLE: spectral-theory/FirstZeroChk16.v (block 17 of `chk16`; no Rocq counterpart)

  Steps `544 … 575` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_17` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_544 : eqI (stepI 16 (13 / 6144) (A16 544) 544) (A16 545) = true := by
  decide +kernel
theorem st16_545 : eqI (stepI 16 (13 / 6144) (A16 545) 545) (A16 546) = true := by
  decide +kernel
theorem st16_546 : eqI (stepI 16 (13 / 6144) (A16 546) 546) (A16 547) = true := by
  decide +kernel
theorem st16_547 : eqI (stepI 16 (13 / 6144) (A16 547) 547) (A16 548) = true := by
  decide +kernel
theorem st16_548 : eqI (stepI 16 (13 / 6144) (A16 548) 548) (A16 549) = true := by
  decide +kernel
theorem st16_549 : eqI (stepI 16 (13 / 6144) (A16 549) 549) (A16 550) = true := by
  decide +kernel
theorem st16_550 : eqI (stepI 16 (13 / 6144) (A16 550) 550) (A16 551) = true := by
  decide +kernel
theorem st16_551 : eqI (stepI 16 (13 / 6144) (A16 551) 551) (A16 552) = true := by
  decide +kernel
theorem st16_552 : eqI (stepI 16 (13 / 6144) (A16 552) 552) (A16 553) = true := by
  decide +kernel
theorem st16_553 : eqI (stepI 16 (13 / 6144) (A16 553) 553) (A16 554) = true := by
  decide +kernel
theorem st16_554 : eqI (stepI 16 (13 / 6144) (A16 554) 554) (A16 555) = true := by
  decide +kernel
theorem st16_555 : eqI (stepI 16 (13 / 6144) (A16 555) 555) (A16 556) = true := by
  decide +kernel
theorem st16_556 : eqI (stepI 16 (13 / 6144) (A16 556) 556) (A16 557) = true := by
  decide +kernel
theorem st16_557 : eqI (stepI 16 (13 / 6144) (A16 557) 557) (A16 558) = true := by
  decide +kernel
theorem st16_558 : eqI (stepI 16 (13 / 6144) (A16 558) 558) (A16 559) = true := by
  decide +kernel
theorem st16_559 : eqI (stepI 16 (13 / 6144) (A16 559) 559) (A16 560) = true := by
  decide +kernel
theorem st16_560 : eqI (stepI 16 (13 / 6144) (A16 560) 560) (A16 561) = true := by
  decide +kernel
theorem st16_561 : eqI (stepI 16 (13 / 6144) (A16 561) 561) (A16 562) = true := by
  decide +kernel
theorem st16_562 : eqI (stepI 16 (13 / 6144) (A16 562) 562) (A16 563) = true := by
  decide +kernel
theorem st16_563 : eqI (stepI 16 (13 / 6144) (A16 563) 563) (A16 564) = true := by
  decide +kernel
theorem st16_564 : eqI (stepI 16 (13 / 6144) (A16 564) 564) (A16 565) = true := by
  decide +kernel
theorem st16_565 : eqI (stepI 16 (13 / 6144) (A16 565) 565) (A16 566) = true := by
  decide +kernel
theorem st16_566 : eqI (stepI 16 (13 / 6144) (A16 566) 566) (A16 567) = true := by
  decide +kernel
theorem st16_567 : eqI (stepI 16 (13 / 6144) (A16 567) 567) (A16 568) = true := by
  decide +kernel
theorem st16_568 : eqI (stepI 16 (13 / 6144) (A16 568) 568) (A16 569) = true := by
  decide +kernel
theorem st16_569 : eqI (stepI 16 (13 / 6144) (A16 569) 569) (A16 570) = true := by
  decide +kernel
theorem st16_570 : eqI (stepI 16 (13 / 6144) (A16 570) 570) (A16 571) = true := by
  decide +kernel
theorem st16_571 : eqI (stepI 16 (13 / 6144) (A16 571) 571) (A16 572) = true := by
  decide +kernel
theorem st16_572 : eqI (stepI 16 (13 / 6144) (A16 572) 572) (A16 573) = true := by
  decide +kernel
theorem st16_573 : eqI (stepI 16 (13 / 6144) (A16 573) 573) (A16 574) = true := by
  decide +kernel
theorem st16_574 : eqI (stepI 16 (13 / 6144) (A16 574) 574) (A16 575) = true := by
  decide +kernel
theorem st16_575 : eqI (stepI 16 (13 / 6144) (A16 575) 575) (A16 576) = true := by
  decide +kernel

/-- Steps `544 … 575`. -/
theorem steps16_17 : stepsOk 16 (13 / 6144) A16 544 32 = true := by
  refine stepsOk_cons _ _ _ 544 31 st16_544 ?_
  refine stepsOk_cons _ _ _ 545 30 st16_545 ?_
  refine stepsOk_cons _ _ _ 546 29 st16_546 ?_
  refine stepsOk_cons _ _ _ 547 28 st16_547 ?_
  refine stepsOk_cons _ _ _ 548 27 st16_548 ?_
  refine stepsOk_cons _ _ _ 549 26 st16_549 ?_
  refine stepsOk_cons _ _ _ 550 25 st16_550 ?_
  refine stepsOk_cons _ _ _ 551 24 st16_551 ?_
  refine stepsOk_cons _ _ _ 552 23 st16_552 ?_
  refine stepsOk_cons _ _ _ 553 22 st16_553 ?_
  refine stepsOk_cons _ _ _ 554 21 st16_554 ?_
  refine stepsOk_cons _ _ _ 555 20 st16_555 ?_
  refine stepsOk_cons _ _ _ 556 19 st16_556 ?_
  refine stepsOk_cons _ _ _ 557 18 st16_557 ?_
  refine stepsOk_cons _ _ _ 558 17 st16_558 ?_
  refine stepsOk_cons _ _ _ 559 16 st16_559 ?_
  refine stepsOk_cons _ _ _ 560 15 st16_560 ?_
  refine stepsOk_cons _ _ _ 561 14 st16_561 ?_
  refine stepsOk_cons _ _ _ 562 13 st16_562 ?_
  refine stepsOk_cons _ _ _ 563 12 st16_563 ?_
  refine stepsOk_cons _ _ _ 564 11 st16_564 ?_
  refine stepsOk_cons _ _ _ 565 10 st16_565 ?_
  refine stepsOk_cons _ _ _ 566 9 st16_566 ?_
  refine stepsOk_cons _ _ _ 567 8 st16_567 ?_
  refine stepsOk_cons _ _ _ 568 7 st16_568 ?_
  refine stepsOk_cons _ _ _ 569 6 st16_569 ?_
  refine stepsOk_cons _ _ _ 570 5 st16_570 ?_
  refine stepsOk_cons _ _ _ 571 4 st16_571 ?_
  refine stepsOk_cons _ _ _ 572 3 st16_572 ?_
  refine stepsOk_cons _ _ _ 573 2 st16_573 ?_
  refine stepsOk_cons _ _ _ 574 1 st16_574 ?_
  exact stepsOk_cons _ _ _ 575 0 st16_575 rfl

end TDLean.Spectral.FirstZeroChk16
