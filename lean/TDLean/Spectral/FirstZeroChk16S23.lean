/-
  TDLean.Spectral.FirstZeroChk16S23

  ORACLE: spectral-theory/FirstZeroChk16.v (block 23 of `chk16`; no Rocq counterpart)

  Steps `736 … 767` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_23` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_736 : eqI (stepI 16 (13 / 6144) (A16 736) 736) (A16 737) = true := by
  decide +kernel
theorem st16_737 : eqI (stepI 16 (13 / 6144) (A16 737) 737) (A16 738) = true := by
  decide +kernel
theorem st16_738 : eqI (stepI 16 (13 / 6144) (A16 738) 738) (A16 739) = true := by
  decide +kernel
theorem st16_739 : eqI (stepI 16 (13 / 6144) (A16 739) 739) (A16 740) = true := by
  decide +kernel
theorem st16_740 : eqI (stepI 16 (13 / 6144) (A16 740) 740) (A16 741) = true := by
  decide +kernel
theorem st16_741 : eqI (stepI 16 (13 / 6144) (A16 741) 741) (A16 742) = true := by
  decide +kernel
theorem st16_742 : eqI (stepI 16 (13 / 6144) (A16 742) 742) (A16 743) = true := by
  decide +kernel
theorem st16_743 : eqI (stepI 16 (13 / 6144) (A16 743) 743) (A16 744) = true := by
  decide +kernel
theorem st16_744 : eqI (stepI 16 (13 / 6144) (A16 744) 744) (A16 745) = true := by
  decide +kernel
theorem st16_745 : eqI (stepI 16 (13 / 6144) (A16 745) 745) (A16 746) = true := by
  decide +kernel
theorem st16_746 : eqI (stepI 16 (13 / 6144) (A16 746) 746) (A16 747) = true := by
  decide +kernel
theorem st16_747 : eqI (stepI 16 (13 / 6144) (A16 747) 747) (A16 748) = true := by
  decide +kernel
theorem st16_748 : eqI (stepI 16 (13 / 6144) (A16 748) 748) (A16 749) = true := by
  decide +kernel
theorem st16_749 : eqI (stepI 16 (13 / 6144) (A16 749) 749) (A16 750) = true := by
  decide +kernel
theorem st16_750 : eqI (stepI 16 (13 / 6144) (A16 750) 750) (A16 751) = true := by
  decide +kernel
theorem st16_751 : eqI (stepI 16 (13 / 6144) (A16 751) 751) (A16 752) = true := by
  decide +kernel
theorem st16_752 : eqI (stepI 16 (13 / 6144) (A16 752) 752) (A16 753) = true := by
  decide +kernel
theorem st16_753 : eqI (stepI 16 (13 / 6144) (A16 753) 753) (A16 754) = true := by
  decide +kernel
theorem st16_754 : eqI (stepI 16 (13 / 6144) (A16 754) 754) (A16 755) = true := by
  decide +kernel
theorem st16_755 : eqI (stepI 16 (13 / 6144) (A16 755) 755) (A16 756) = true := by
  decide +kernel
theorem st16_756 : eqI (stepI 16 (13 / 6144) (A16 756) 756) (A16 757) = true := by
  decide +kernel
theorem st16_757 : eqI (stepI 16 (13 / 6144) (A16 757) 757) (A16 758) = true := by
  decide +kernel
theorem st16_758 : eqI (stepI 16 (13 / 6144) (A16 758) 758) (A16 759) = true := by
  decide +kernel
theorem st16_759 : eqI (stepI 16 (13 / 6144) (A16 759) 759) (A16 760) = true := by
  decide +kernel
theorem st16_760 : eqI (stepI 16 (13 / 6144) (A16 760) 760) (A16 761) = true := by
  decide +kernel
theorem st16_761 : eqI (stepI 16 (13 / 6144) (A16 761) 761) (A16 762) = true := by
  decide +kernel
theorem st16_762 : eqI (stepI 16 (13 / 6144) (A16 762) 762) (A16 763) = true := by
  decide +kernel
theorem st16_763 : eqI (stepI 16 (13 / 6144) (A16 763) 763) (A16 764) = true := by
  decide +kernel
theorem st16_764 : eqI (stepI 16 (13 / 6144) (A16 764) 764) (A16 765) = true := by
  decide +kernel
theorem st16_765 : eqI (stepI 16 (13 / 6144) (A16 765) 765) (A16 766) = true := by
  decide +kernel
theorem st16_766 : eqI (stepI 16 (13 / 6144) (A16 766) 766) (A16 767) = true := by
  decide +kernel
theorem st16_767 : eqI (stepI 16 (13 / 6144) (A16 767) 767) (A16 768) = true := by
  decide +kernel

/-- Steps `736 … 767`. -/
theorem steps16_23 : stepsOk 16 (13 / 6144) A16 736 32 = true := by
  refine stepsOk_cons _ _ _ 736 31 st16_736 ?_
  refine stepsOk_cons _ _ _ 737 30 st16_737 ?_
  refine stepsOk_cons _ _ _ 738 29 st16_738 ?_
  refine stepsOk_cons _ _ _ 739 28 st16_739 ?_
  refine stepsOk_cons _ _ _ 740 27 st16_740 ?_
  refine stepsOk_cons _ _ _ 741 26 st16_741 ?_
  refine stepsOk_cons _ _ _ 742 25 st16_742 ?_
  refine stepsOk_cons _ _ _ 743 24 st16_743 ?_
  refine stepsOk_cons _ _ _ 744 23 st16_744 ?_
  refine stepsOk_cons _ _ _ 745 22 st16_745 ?_
  refine stepsOk_cons _ _ _ 746 21 st16_746 ?_
  refine stepsOk_cons _ _ _ 747 20 st16_747 ?_
  refine stepsOk_cons _ _ _ 748 19 st16_748 ?_
  refine stepsOk_cons _ _ _ 749 18 st16_749 ?_
  refine stepsOk_cons _ _ _ 750 17 st16_750 ?_
  refine stepsOk_cons _ _ _ 751 16 st16_751 ?_
  refine stepsOk_cons _ _ _ 752 15 st16_752 ?_
  refine stepsOk_cons _ _ _ 753 14 st16_753 ?_
  refine stepsOk_cons _ _ _ 754 13 st16_754 ?_
  refine stepsOk_cons _ _ _ 755 12 st16_755 ?_
  refine stepsOk_cons _ _ _ 756 11 st16_756 ?_
  refine stepsOk_cons _ _ _ 757 10 st16_757 ?_
  refine stepsOk_cons _ _ _ 758 9 st16_758 ?_
  refine stepsOk_cons _ _ _ 759 8 st16_759 ?_
  refine stepsOk_cons _ _ _ 760 7 st16_760 ?_
  refine stepsOk_cons _ _ _ 761 6 st16_761 ?_
  refine stepsOk_cons _ _ _ 762 5 st16_762 ?_
  refine stepsOk_cons _ _ _ 763 4 st16_763 ?_
  refine stepsOk_cons _ _ _ 764 3 st16_764 ?_
  refine stepsOk_cons _ _ _ 765 2 st16_765 ?_
  refine stepsOk_cons _ _ _ 766 1 st16_766 ?_
  exact stepsOk_cons _ _ _ 767 0 st16_767 rfl

end TDLean.Spectral.FirstZeroChk16
