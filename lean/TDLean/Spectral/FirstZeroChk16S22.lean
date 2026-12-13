/-
  TDLean.Spectral.FirstZeroChk16S22

  ORACLE: spectral-theory/FirstZeroChk16.v (block 22 of `chk16`; no Rocq counterpart)

  Steps `704 … 735` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_22` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_704 : eqI (stepI 16 (13 / 6144) (A16 704) 704) (A16 705) = true := by
  decide +kernel
theorem st16_705 : eqI (stepI 16 (13 / 6144) (A16 705) 705) (A16 706) = true := by
  decide +kernel
theorem st16_706 : eqI (stepI 16 (13 / 6144) (A16 706) 706) (A16 707) = true := by
  decide +kernel
theorem st16_707 : eqI (stepI 16 (13 / 6144) (A16 707) 707) (A16 708) = true := by
  decide +kernel
theorem st16_708 : eqI (stepI 16 (13 / 6144) (A16 708) 708) (A16 709) = true := by
  decide +kernel
theorem st16_709 : eqI (stepI 16 (13 / 6144) (A16 709) 709) (A16 710) = true := by
  decide +kernel
theorem st16_710 : eqI (stepI 16 (13 / 6144) (A16 710) 710) (A16 711) = true := by
  decide +kernel
theorem st16_711 : eqI (stepI 16 (13 / 6144) (A16 711) 711) (A16 712) = true := by
  decide +kernel
theorem st16_712 : eqI (stepI 16 (13 / 6144) (A16 712) 712) (A16 713) = true := by
  decide +kernel
theorem st16_713 : eqI (stepI 16 (13 / 6144) (A16 713) 713) (A16 714) = true := by
  decide +kernel
theorem st16_714 : eqI (stepI 16 (13 / 6144) (A16 714) 714) (A16 715) = true := by
  decide +kernel
theorem st16_715 : eqI (stepI 16 (13 / 6144) (A16 715) 715) (A16 716) = true := by
  decide +kernel
theorem st16_716 : eqI (stepI 16 (13 / 6144) (A16 716) 716) (A16 717) = true := by
  decide +kernel
theorem st16_717 : eqI (stepI 16 (13 / 6144) (A16 717) 717) (A16 718) = true := by
  decide +kernel
theorem st16_718 : eqI (stepI 16 (13 / 6144) (A16 718) 718) (A16 719) = true := by
  decide +kernel
theorem st16_719 : eqI (stepI 16 (13 / 6144) (A16 719) 719) (A16 720) = true := by
  decide +kernel
theorem st16_720 : eqI (stepI 16 (13 / 6144) (A16 720) 720) (A16 721) = true := by
  decide +kernel
theorem st16_721 : eqI (stepI 16 (13 / 6144) (A16 721) 721) (A16 722) = true := by
  decide +kernel
theorem st16_722 : eqI (stepI 16 (13 / 6144) (A16 722) 722) (A16 723) = true := by
  decide +kernel
theorem st16_723 : eqI (stepI 16 (13 / 6144) (A16 723) 723) (A16 724) = true := by
  decide +kernel
theorem st16_724 : eqI (stepI 16 (13 / 6144) (A16 724) 724) (A16 725) = true := by
  decide +kernel
theorem st16_725 : eqI (stepI 16 (13 / 6144) (A16 725) 725) (A16 726) = true := by
  decide +kernel
theorem st16_726 : eqI (stepI 16 (13 / 6144) (A16 726) 726) (A16 727) = true := by
  decide +kernel
theorem st16_727 : eqI (stepI 16 (13 / 6144) (A16 727) 727) (A16 728) = true := by
  decide +kernel
theorem st16_728 : eqI (stepI 16 (13 / 6144) (A16 728) 728) (A16 729) = true := by
  decide +kernel
theorem st16_729 : eqI (stepI 16 (13 / 6144) (A16 729) 729) (A16 730) = true := by
  decide +kernel
theorem st16_730 : eqI (stepI 16 (13 / 6144) (A16 730) 730) (A16 731) = true := by
  decide +kernel
theorem st16_731 : eqI (stepI 16 (13 / 6144) (A16 731) 731) (A16 732) = true := by
  decide +kernel
theorem st16_732 : eqI (stepI 16 (13 / 6144) (A16 732) 732) (A16 733) = true := by
  decide +kernel
theorem st16_733 : eqI (stepI 16 (13 / 6144) (A16 733) 733) (A16 734) = true := by
  decide +kernel
theorem st16_734 : eqI (stepI 16 (13 / 6144) (A16 734) 734) (A16 735) = true := by
  decide +kernel
theorem st16_735 : eqI (stepI 16 (13 / 6144) (A16 735) 735) (A16 736) = true := by
  decide +kernel

/-- Steps `704 … 735`. -/
theorem steps16_22 : stepsOk 16 (13 / 6144) A16 704 32 = true := by
  refine stepsOk_cons _ _ _ 704 31 st16_704 ?_
  refine stepsOk_cons _ _ _ 705 30 st16_705 ?_
  refine stepsOk_cons _ _ _ 706 29 st16_706 ?_
  refine stepsOk_cons _ _ _ 707 28 st16_707 ?_
  refine stepsOk_cons _ _ _ 708 27 st16_708 ?_
  refine stepsOk_cons _ _ _ 709 26 st16_709 ?_
  refine stepsOk_cons _ _ _ 710 25 st16_710 ?_
  refine stepsOk_cons _ _ _ 711 24 st16_711 ?_
  refine stepsOk_cons _ _ _ 712 23 st16_712 ?_
  refine stepsOk_cons _ _ _ 713 22 st16_713 ?_
  refine stepsOk_cons _ _ _ 714 21 st16_714 ?_
  refine stepsOk_cons _ _ _ 715 20 st16_715 ?_
  refine stepsOk_cons _ _ _ 716 19 st16_716 ?_
  refine stepsOk_cons _ _ _ 717 18 st16_717 ?_
  refine stepsOk_cons _ _ _ 718 17 st16_718 ?_
  refine stepsOk_cons _ _ _ 719 16 st16_719 ?_
  refine stepsOk_cons _ _ _ 720 15 st16_720 ?_
  refine stepsOk_cons _ _ _ 721 14 st16_721 ?_
  refine stepsOk_cons _ _ _ 722 13 st16_722 ?_
  refine stepsOk_cons _ _ _ 723 12 st16_723 ?_
  refine stepsOk_cons _ _ _ 724 11 st16_724 ?_
  refine stepsOk_cons _ _ _ 725 10 st16_725 ?_
  refine stepsOk_cons _ _ _ 726 9 st16_726 ?_
  refine stepsOk_cons _ _ _ 727 8 st16_727 ?_
  refine stepsOk_cons _ _ _ 728 7 st16_728 ?_
  refine stepsOk_cons _ _ _ 729 6 st16_729 ?_
  refine stepsOk_cons _ _ _ 730 5 st16_730 ?_
  refine stepsOk_cons _ _ _ 731 4 st16_731 ?_
  refine stepsOk_cons _ _ _ 732 3 st16_732 ?_
  refine stepsOk_cons _ _ _ 733 2 st16_733 ?_
  refine stepsOk_cons _ _ _ 734 1 st16_734 ?_
  exact stepsOk_cons _ _ _ 735 0 st16_735 rfl

end TDLean.Spectral.FirstZeroChk16
