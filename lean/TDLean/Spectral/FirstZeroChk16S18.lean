/-
  TDLean.Spectral.FirstZeroChk16S18

  ORACLE: spectral-theory/FirstZeroChk16.v (block 18 of `chk16`; no Rocq counterpart)

  Steps `576 … 607` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_18` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_576 : eqI (stepI 16 (13 / 6144) (A16 576) 576) (A16 577) = true := by
  decide +kernel
theorem st16_577 : eqI (stepI 16 (13 / 6144) (A16 577) 577) (A16 578) = true := by
  decide +kernel
theorem st16_578 : eqI (stepI 16 (13 / 6144) (A16 578) 578) (A16 579) = true := by
  decide +kernel
theorem st16_579 : eqI (stepI 16 (13 / 6144) (A16 579) 579) (A16 580) = true := by
  decide +kernel
theorem st16_580 : eqI (stepI 16 (13 / 6144) (A16 580) 580) (A16 581) = true := by
  decide +kernel
theorem st16_581 : eqI (stepI 16 (13 / 6144) (A16 581) 581) (A16 582) = true := by
  decide +kernel
theorem st16_582 : eqI (stepI 16 (13 / 6144) (A16 582) 582) (A16 583) = true := by
  decide +kernel
theorem st16_583 : eqI (stepI 16 (13 / 6144) (A16 583) 583) (A16 584) = true := by
  decide +kernel
theorem st16_584 : eqI (stepI 16 (13 / 6144) (A16 584) 584) (A16 585) = true := by
  decide +kernel
theorem st16_585 : eqI (stepI 16 (13 / 6144) (A16 585) 585) (A16 586) = true := by
  decide +kernel
theorem st16_586 : eqI (stepI 16 (13 / 6144) (A16 586) 586) (A16 587) = true := by
  decide +kernel
theorem st16_587 : eqI (stepI 16 (13 / 6144) (A16 587) 587) (A16 588) = true := by
  decide +kernel
theorem st16_588 : eqI (stepI 16 (13 / 6144) (A16 588) 588) (A16 589) = true := by
  decide +kernel
theorem st16_589 : eqI (stepI 16 (13 / 6144) (A16 589) 589) (A16 590) = true := by
  decide +kernel
theorem st16_590 : eqI (stepI 16 (13 / 6144) (A16 590) 590) (A16 591) = true := by
  decide +kernel
theorem st16_591 : eqI (stepI 16 (13 / 6144) (A16 591) 591) (A16 592) = true := by
  decide +kernel
theorem st16_592 : eqI (stepI 16 (13 / 6144) (A16 592) 592) (A16 593) = true := by
  decide +kernel
theorem st16_593 : eqI (stepI 16 (13 / 6144) (A16 593) 593) (A16 594) = true := by
  decide +kernel
theorem st16_594 : eqI (stepI 16 (13 / 6144) (A16 594) 594) (A16 595) = true := by
  decide +kernel
theorem st16_595 : eqI (stepI 16 (13 / 6144) (A16 595) 595) (A16 596) = true := by
  decide +kernel
theorem st16_596 : eqI (stepI 16 (13 / 6144) (A16 596) 596) (A16 597) = true := by
  decide +kernel
theorem st16_597 : eqI (stepI 16 (13 / 6144) (A16 597) 597) (A16 598) = true := by
  decide +kernel
theorem st16_598 : eqI (stepI 16 (13 / 6144) (A16 598) 598) (A16 599) = true := by
  decide +kernel
theorem st16_599 : eqI (stepI 16 (13 / 6144) (A16 599) 599) (A16 600) = true := by
  decide +kernel
theorem st16_600 : eqI (stepI 16 (13 / 6144) (A16 600) 600) (A16 601) = true := by
  decide +kernel
theorem st16_601 : eqI (stepI 16 (13 / 6144) (A16 601) 601) (A16 602) = true := by
  decide +kernel
theorem st16_602 : eqI (stepI 16 (13 / 6144) (A16 602) 602) (A16 603) = true := by
  decide +kernel
theorem st16_603 : eqI (stepI 16 (13 / 6144) (A16 603) 603) (A16 604) = true := by
  decide +kernel
theorem st16_604 : eqI (stepI 16 (13 / 6144) (A16 604) 604) (A16 605) = true := by
  decide +kernel
theorem st16_605 : eqI (stepI 16 (13 / 6144) (A16 605) 605) (A16 606) = true := by
  decide +kernel
theorem st16_606 : eqI (stepI 16 (13 / 6144) (A16 606) 606) (A16 607) = true := by
  decide +kernel
theorem st16_607 : eqI (stepI 16 (13 / 6144) (A16 607) 607) (A16 608) = true := by
  decide +kernel

/-- Steps `576 … 607`. -/
theorem steps16_18 : stepsOk 16 (13 / 6144) A16 576 32 = true := by
  refine stepsOk_cons _ _ _ 576 31 st16_576 ?_
  refine stepsOk_cons _ _ _ 577 30 st16_577 ?_
  refine stepsOk_cons _ _ _ 578 29 st16_578 ?_
  refine stepsOk_cons _ _ _ 579 28 st16_579 ?_
  refine stepsOk_cons _ _ _ 580 27 st16_580 ?_
  refine stepsOk_cons _ _ _ 581 26 st16_581 ?_
  refine stepsOk_cons _ _ _ 582 25 st16_582 ?_
  refine stepsOk_cons _ _ _ 583 24 st16_583 ?_
  refine stepsOk_cons _ _ _ 584 23 st16_584 ?_
  refine stepsOk_cons _ _ _ 585 22 st16_585 ?_
  refine stepsOk_cons _ _ _ 586 21 st16_586 ?_
  refine stepsOk_cons _ _ _ 587 20 st16_587 ?_
  refine stepsOk_cons _ _ _ 588 19 st16_588 ?_
  refine stepsOk_cons _ _ _ 589 18 st16_589 ?_
  refine stepsOk_cons _ _ _ 590 17 st16_590 ?_
  refine stepsOk_cons _ _ _ 591 16 st16_591 ?_
  refine stepsOk_cons _ _ _ 592 15 st16_592 ?_
  refine stepsOk_cons _ _ _ 593 14 st16_593 ?_
  refine stepsOk_cons _ _ _ 594 13 st16_594 ?_
  refine stepsOk_cons _ _ _ 595 12 st16_595 ?_
  refine stepsOk_cons _ _ _ 596 11 st16_596 ?_
  refine stepsOk_cons _ _ _ 597 10 st16_597 ?_
  refine stepsOk_cons _ _ _ 598 9 st16_598 ?_
  refine stepsOk_cons _ _ _ 599 8 st16_599 ?_
  refine stepsOk_cons _ _ _ 600 7 st16_600 ?_
  refine stepsOk_cons _ _ _ 601 6 st16_601 ?_
  refine stepsOk_cons _ _ _ 602 5 st16_602 ?_
  refine stepsOk_cons _ _ _ 603 4 st16_603 ?_
  refine stepsOk_cons _ _ _ 604 3 st16_604 ?_
  refine stepsOk_cons _ _ _ 605 2 st16_605 ?_
  refine stepsOk_cons _ _ _ 606 1 st16_606 ?_
  exact stepsOk_cons _ _ _ 607 0 st16_607 rfl

end TDLean.Spectral.FirstZeroChk16
