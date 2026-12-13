/-
  TDLean.Spectral.FirstZeroChk16S20

  ORACLE: spectral-theory/FirstZeroChk16.v (block 20 of `chk16`; no Rocq counterpart)

  Steps `640 … 671` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_20` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_640 : eqI (stepI 16 (13 / 6144) (A16 640) 640) (A16 641) = true := by
  decide +kernel
theorem st16_641 : eqI (stepI 16 (13 / 6144) (A16 641) 641) (A16 642) = true := by
  decide +kernel
theorem st16_642 : eqI (stepI 16 (13 / 6144) (A16 642) 642) (A16 643) = true := by
  decide +kernel
theorem st16_643 : eqI (stepI 16 (13 / 6144) (A16 643) 643) (A16 644) = true := by
  decide +kernel
theorem st16_644 : eqI (stepI 16 (13 / 6144) (A16 644) 644) (A16 645) = true := by
  decide +kernel
theorem st16_645 : eqI (stepI 16 (13 / 6144) (A16 645) 645) (A16 646) = true := by
  decide +kernel
theorem st16_646 : eqI (stepI 16 (13 / 6144) (A16 646) 646) (A16 647) = true := by
  decide +kernel
theorem st16_647 : eqI (stepI 16 (13 / 6144) (A16 647) 647) (A16 648) = true := by
  decide +kernel
theorem st16_648 : eqI (stepI 16 (13 / 6144) (A16 648) 648) (A16 649) = true := by
  decide +kernel
theorem st16_649 : eqI (stepI 16 (13 / 6144) (A16 649) 649) (A16 650) = true := by
  decide +kernel
theorem st16_650 : eqI (stepI 16 (13 / 6144) (A16 650) 650) (A16 651) = true := by
  decide +kernel
theorem st16_651 : eqI (stepI 16 (13 / 6144) (A16 651) 651) (A16 652) = true := by
  decide +kernel
theorem st16_652 : eqI (stepI 16 (13 / 6144) (A16 652) 652) (A16 653) = true := by
  decide +kernel
theorem st16_653 : eqI (stepI 16 (13 / 6144) (A16 653) 653) (A16 654) = true := by
  decide +kernel
theorem st16_654 : eqI (stepI 16 (13 / 6144) (A16 654) 654) (A16 655) = true := by
  decide +kernel
theorem st16_655 : eqI (stepI 16 (13 / 6144) (A16 655) 655) (A16 656) = true := by
  decide +kernel
theorem st16_656 : eqI (stepI 16 (13 / 6144) (A16 656) 656) (A16 657) = true := by
  decide +kernel
theorem st16_657 : eqI (stepI 16 (13 / 6144) (A16 657) 657) (A16 658) = true := by
  decide +kernel
theorem st16_658 : eqI (stepI 16 (13 / 6144) (A16 658) 658) (A16 659) = true := by
  decide +kernel
theorem st16_659 : eqI (stepI 16 (13 / 6144) (A16 659) 659) (A16 660) = true := by
  decide +kernel
theorem st16_660 : eqI (stepI 16 (13 / 6144) (A16 660) 660) (A16 661) = true := by
  decide +kernel
theorem st16_661 : eqI (stepI 16 (13 / 6144) (A16 661) 661) (A16 662) = true := by
  decide +kernel
theorem st16_662 : eqI (stepI 16 (13 / 6144) (A16 662) 662) (A16 663) = true := by
  decide +kernel
theorem st16_663 : eqI (stepI 16 (13 / 6144) (A16 663) 663) (A16 664) = true := by
  decide +kernel
theorem st16_664 : eqI (stepI 16 (13 / 6144) (A16 664) 664) (A16 665) = true := by
  decide +kernel
theorem st16_665 : eqI (stepI 16 (13 / 6144) (A16 665) 665) (A16 666) = true := by
  decide +kernel
theorem st16_666 : eqI (stepI 16 (13 / 6144) (A16 666) 666) (A16 667) = true := by
  decide +kernel
theorem st16_667 : eqI (stepI 16 (13 / 6144) (A16 667) 667) (A16 668) = true := by
  decide +kernel
theorem st16_668 : eqI (stepI 16 (13 / 6144) (A16 668) 668) (A16 669) = true := by
  decide +kernel
theorem st16_669 : eqI (stepI 16 (13 / 6144) (A16 669) 669) (A16 670) = true := by
  decide +kernel
theorem st16_670 : eqI (stepI 16 (13 / 6144) (A16 670) 670) (A16 671) = true := by
  decide +kernel
theorem st16_671 : eqI (stepI 16 (13 / 6144) (A16 671) 671) (A16 672) = true := by
  decide +kernel

/-- Steps `640 … 671`. -/
theorem steps16_20 : stepsOk 16 (13 / 6144) A16 640 32 = true := by
  refine stepsOk_cons _ _ _ 640 31 st16_640 ?_
  refine stepsOk_cons _ _ _ 641 30 st16_641 ?_
  refine stepsOk_cons _ _ _ 642 29 st16_642 ?_
  refine stepsOk_cons _ _ _ 643 28 st16_643 ?_
  refine stepsOk_cons _ _ _ 644 27 st16_644 ?_
  refine stepsOk_cons _ _ _ 645 26 st16_645 ?_
  refine stepsOk_cons _ _ _ 646 25 st16_646 ?_
  refine stepsOk_cons _ _ _ 647 24 st16_647 ?_
  refine stepsOk_cons _ _ _ 648 23 st16_648 ?_
  refine stepsOk_cons _ _ _ 649 22 st16_649 ?_
  refine stepsOk_cons _ _ _ 650 21 st16_650 ?_
  refine stepsOk_cons _ _ _ 651 20 st16_651 ?_
  refine stepsOk_cons _ _ _ 652 19 st16_652 ?_
  refine stepsOk_cons _ _ _ 653 18 st16_653 ?_
  refine stepsOk_cons _ _ _ 654 17 st16_654 ?_
  refine stepsOk_cons _ _ _ 655 16 st16_655 ?_
  refine stepsOk_cons _ _ _ 656 15 st16_656 ?_
  refine stepsOk_cons _ _ _ 657 14 st16_657 ?_
  refine stepsOk_cons _ _ _ 658 13 st16_658 ?_
  refine stepsOk_cons _ _ _ 659 12 st16_659 ?_
  refine stepsOk_cons _ _ _ 660 11 st16_660 ?_
  refine stepsOk_cons _ _ _ 661 10 st16_661 ?_
  refine stepsOk_cons _ _ _ 662 9 st16_662 ?_
  refine stepsOk_cons _ _ _ 663 8 st16_663 ?_
  refine stepsOk_cons _ _ _ 664 7 st16_664 ?_
  refine stepsOk_cons _ _ _ 665 6 st16_665 ?_
  refine stepsOk_cons _ _ _ 666 5 st16_666 ?_
  refine stepsOk_cons _ _ _ 667 4 st16_667 ?_
  refine stepsOk_cons _ _ _ 668 3 st16_668 ?_
  refine stepsOk_cons _ _ _ 669 2 st16_669 ?_
  refine stepsOk_cons _ _ _ 670 1 st16_670 ?_
  exact stepsOk_cons _ _ _ 671 0 st16_671 rfl

end TDLean.Spectral.FirstZeroChk16
