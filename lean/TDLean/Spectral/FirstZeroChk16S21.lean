/-
  TDLean.Spectral.FirstZeroChk16S21

  ORACLE: spectral-theory/FirstZeroChk16.v (block 21 of `chk16`; no Rocq counterpart)

  Steps `672 … 703` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_21` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_672 : eqI (stepI 16 (13 / 6144) (A16 672) 672) (A16 673) = true := by
  decide +kernel
theorem st16_673 : eqI (stepI 16 (13 / 6144) (A16 673) 673) (A16 674) = true := by
  decide +kernel
theorem st16_674 : eqI (stepI 16 (13 / 6144) (A16 674) 674) (A16 675) = true := by
  decide +kernel
theorem st16_675 : eqI (stepI 16 (13 / 6144) (A16 675) 675) (A16 676) = true := by
  decide +kernel
theorem st16_676 : eqI (stepI 16 (13 / 6144) (A16 676) 676) (A16 677) = true := by
  decide +kernel
theorem st16_677 : eqI (stepI 16 (13 / 6144) (A16 677) 677) (A16 678) = true := by
  decide +kernel
theorem st16_678 : eqI (stepI 16 (13 / 6144) (A16 678) 678) (A16 679) = true := by
  decide +kernel
theorem st16_679 : eqI (stepI 16 (13 / 6144) (A16 679) 679) (A16 680) = true := by
  decide +kernel
theorem st16_680 : eqI (stepI 16 (13 / 6144) (A16 680) 680) (A16 681) = true := by
  decide +kernel
theorem st16_681 : eqI (stepI 16 (13 / 6144) (A16 681) 681) (A16 682) = true := by
  decide +kernel
theorem st16_682 : eqI (stepI 16 (13 / 6144) (A16 682) 682) (A16 683) = true := by
  decide +kernel
theorem st16_683 : eqI (stepI 16 (13 / 6144) (A16 683) 683) (A16 684) = true := by
  decide +kernel
theorem st16_684 : eqI (stepI 16 (13 / 6144) (A16 684) 684) (A16 685) = true := by
  decide +kernel
theorem st16_685 : eqI (stepI 16 (13 / 6144) (A16 685) 685) (A16 686) = true := by
  decide +kernel
theorem st16_686 : eqI (stepI 16 (13 / 6144) (A16 686) 686) (A16 687) = true := by
  decide +kernel
theorem st16_687 : eqI (stepI 16 (13 / 6144) (A16 687) 687) (A16 688) = true := by
  decide +kernel
theorem st16_688 : eqI (stepI 16 (13 / 6144) (A16 688) 688) (A16 689) = true := by
  decide +kernel
theorem st16_689 : eqI (stepI 16 (13 / 6144) (A16 689) 689) (A16 690) = true := by
  decide +kernel
theorem st16_690 : eqI (stepI 16 (13 / 6144) (A16 690) 690) (A16 691) = true := by
  decide +kernel
theorem st16_691 : eqI (stepI 16 (13 / 6144) (A16 691) 691) (A16 692) = true := by
  decide +kernel
theorem st16_692 : eqI (stepI 16 (13 / 6144) (A16 692) 692) (A16 693) = true := by
  decide +kernel
theorem st16_693 : eqI (stepI 16 (13 / 6144) (A16 693) 693) (A16 694) = true := by
  decide +kernel
theorem st16_694 : eqI (stepI 16 (13 / 6144) (A16 694) 694) (A16 695) = true := by
  decide +kernel
theorem st16_695 : eqI (stepI 16 (13 / 6144) (A16 695) 695) (A16 696) = true := by
  decide +kernel
theorem st16_696 : eqI (stepI 16 (13 / 6144) (A16 696) 696) (A16 697) = true := by
  decide +kernel
theorem st16_697 : eqI (stepI 16 (13 / 6144) (A16 697) 697) (A16 698) = true := by
  decide +kernel
theorem st16_698 : eqI (stepI 16 (13 / 6144) (A16 698) 698) (A16 699) = true := by
  decide +kernel
theorem st16_699 : eqI (stepI 16 (13 / 6144) (A16 699) 699) (A16 700) = true := by
  decide +kernel
theorem st16_700 : eqI (stepI 16 (13 / 6144) (A16 700) 700) (A16 701) = true := by
  decide +kernel
theorem st16_701 : eqI (stepI 16 (13 / 6144) (A16 701) 701) (A16 702) = true := by
  decide +kernel
theorem st16_702 : eqI (stepI 16 (13 / 6144) (A16 702) 702) (A16 703) = true := by
  decide +kernel
theorem st16_703 : eqI (stepI 16 (13 / 6144) (A16 703) 703) (A16 704) = true := by
  decide +kernel

/-- Steps `672 … 703`. -/
theorem steps16_21 : stepsOk 16 (13 / 6144) A16 672 32 = true := by
  refine stepsOk_cons _ _ _ 672 31 st16_672 ?_
  refine stepsOk_cons _ _ _ 673 30 st16_673 ?_
  refine stepsOk_cons _ _ _ 674 29 st16_674 ?_
  refine stepsOk_cons _ _ _ 675 28 st16_675 ?_
  refine stepsOk_cons _ _ _ 676 27 st16_676 ?_
  refine stepsOk_cons _ _ _ 677 26 st16_677 ?_
  refine stepsOk_cons _ _ _ 678 25 st16_678 ?_
  refine stepsOk_cons _ _ _ 679 24 st16_679 ?_
  refine stepsOk_cons _ _ _ 680 23 st16_680 ?_
  refine stepsOk_cons _ _ _ 681 22 st16_681 ?_
  refine stepsOk_cons _ _ _ 682 21 st16_682 ?_
  refine stepsOk_cons _ _ _ 683 20 st16_683 ?_
  refine stepsOk_cons _ _ _ 684 19 st16_684 ?_
  refine stepsOk_cons _ _ _ 685 18 st16_685 ?_
  refine stepsOk_cons _ _ _ 686 17 st16_686 ?_
  refine stepsOk_cons _ _ _ 687 16 st16_687 ?_
  refine stepsOk_cons _ _ _ 688 15 st16_688 ?_
  refine stepsOk_cons _ _ _ 689 14 st16_689 ?_
  refine stepsOk_cons _ _ _ 690 13 st16_690 ?_
  refine stepsOk_cons _ _ _ 691 12 st16_691 ?_
  refine stepsOk_cons _ _ _ 692 11 st16_692 ?_
  refine stepsOk_cons _ _ _ 693 10 st16_693 ?_
  refine stepsOk_cons _ _ _ 694 9 st16_694 ?_
  refine stepsOk_cons _ _ _ 695 8 st16_695 ?_
  refine stepsOk_cons _ _ _ 696 7 st16_696 ?_
  refine stepsOk_cons _ _ _ 697 6 st16_697 ?_
  refine stepsOk_cons _ _ _ 698 5 st16_698 ?_
  refine stepsOk_cons _ _ _ 699 4 st16_699 ?_
  refine stepsOk_cons _ _ _ 700 3 st16_700 ?_
  refine stepsOk_cons _ _ _ 701 2 st16_701 ?_
  refine stepsOk_cons _ _ _ 702 1 st16_702 ?_
  exact stepsOk_cons _ _ _ 703 0 st16_703 rfl

end TDLean.Spectral.FirstZeroChk16
