/-
  TDLean.Spectral.FirstZeroChk16S19

  ORACLE: spectral-theory/FirstZeroChk16.v (block 19 of `chk16`; no Rocq counterpart)

  Steps `608 … 639` of the 768-panel midpoint sum `Imsum … 16 (13/6144) 768`: each
  `st16_k : stepI (A16 k) k = some (A16 (k+1))` is one kernel evaluation of `Igint` at the
  midpoint `(k + ½)·13/6144` (`decide +kernel`, no `native_decide`), and `steps16_19` chains
  them. Assembled in `FirstZeroChk16Full`.
-/
import TDLean.Spectral.FirstZeroChk16Tbl

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons)

theorem st16_608 : eqI (stepI 16 (13 / 6144) (A16 608) 608) (A16 609) = true := by
  decide +kernel
theorem st16_609 : eqI (stepI 16 (13 / 6144) (A16 609) 609) (A16 610) = true := by
  decide +kernel
theorem st16_610 : eqI (stepI 16 (13 / 6144) (A16 610) 610) (A16 611) = true := by
  decide +kernel
theorem st16_611 : eqI (stepI 16 (13 / 6144) (A16 611) 611) (A16 612) = true := by
  decide +kernel
theorem st16_612 : eqI (stepI 16 (13 / 6144) (A16 612) 612) (A16 613) = true := by
  decide +kernel
theorem st16_613 : eqI (stepI 16 (13 / 6144) (A16 613) 613) (A16 614) = true := by
  decide +kernel
theorem st16_614 : eqI (stepI 16 (13 / 6144) (A16 614) 614) (A16 615) = true := by
  decide +kernel
theorem st16_615 : eqI (stepI 16 (13 / 6144) (A16 615) 615) (A16 616) = true := by
  decide +kernel
theorem st16_616 : eqI (stepI 16 (13 / 6144) (A16 616) 616) (A16 617) = true := by
  decide +kernel
theorem st16_617 : eqI (stepI 16 (13 / 6144) (A16 617) 617) (A16 618) = true := by
  decide +kernel
theorem st16_618 : eqI (stepI 16 (13 / 6144) (A16 618) 618) (A16 619) = true := by
  decide +kernel
theorem st16_619 : eqI (stepI 16 (13 / 6144) (A16 619) 619) (A16 620) = true := by
  decide +kernel
theorem st16_620 : eqI (stepI 16 (13 / 6144) (A16 620) 620) (A16 621) = true := by
  decide +kernel
theorem st16_621 : eqI (stepI 16 (13 / 6144) (A16 621) 621) (A16 622) = true := by
  decide +kernel
theorem st16_622 : eqI (stepI 16 (13 / 6144) (A16 622) 622) (A16 623) = true := by
  decide +kernel
theorem st16_623 : eqI (stepI 16 (13 / 6144) (A16 623) 623) (A16 624) = true := by
  decide +kernel
theorem st16_624 : eqI (stepI 16 (13 / 6144) (A16 624) 624) (A16 625) = true := by
  decide +kernel
theorem st16_625 : eqI (stepI 16 (13 / 6144) (A16 625) 625) (A16 626) = true := by
  decide +kernel
theorem st16_626 : eqI (stepI 16 (13 / 6144) (A16 626) 626) (A16 627) = true := by
  decide +kernel
theorem st16_627 : eqI (stepI 16 (13 / 6144) (A16 627) 627) (A16 628) = true := by
  decide +kernel
theorem st16_628 : eqI (stepI 16 (13 / 6144) (A16 628) 628) (A16 629) = true := by
  decide +kernel
theorem st16_629 : eqI (stepI 16 (13 / 6144) (A16 629) 629) (A16 630) = true := by
  decide +kernel
theorem st16_630 : eqI (stepI 16 (13 / 6144) (A16 630) 630) (A16 631) = true := by
  decide +kernel
theorem st16_631 : eqI (stepI 16 (13 / 6144) (A16 631) 631) (A16 632) = true := by
  decide +kernel
theorem st16_632 : eqI (stepI 16 (13 / 6144) (A16 632) 632) (A16 633) = true := by
  decide +kernel
theorem st16_633 : eqI (stepI 16 (13 / 6144) (A16 633) 633) (A16 634) = true := by
  decide +kernel
theorem st16_634 : eqI (stepI 16 (13 / 6144) (A16 634) 634) (A16 635) = true := by
  decide +kernel
theorem st16_635 : eqI (stepI 16 (13 / 6144) (A16 635) 635) (A16 636) = true := by
  decide +kernel
theorem st16_636 : eqI (stepI 16 (13 / 6144) (A16 636) 636) (A16 637) = true := by
  decide +kernel
theorem st16_637 : eqI (stepI 16 (13 / 6144) (A16 637) 637) (A16 638) = true := by
  decide +kernel
theorem st16_638 : eqI (stepI 16 (13 / 6144) (A16 638) 638) (A16 639) = true := by
  decide +kernel
theorem st16_639 : eqI (stepI 16 (13 / 6144) (A16 639) 639) (A16 640) = true := by
  decide +kernel

/-- Steps `608 … 639`. -/
theorem steps16_19 : stepsOk 16 (13 / 6144) A16 608 32 = true := by
  refine stepsOk_cons _ _ _ 608 31 st16_608 ?_
  refine stepsOk_cons _ _ _ 609 30 st16_609 ?_
  refine stepsOk_cons _ _ _ 610 29 st16_610 ?_
  refine stepsOk_cons _ _ _ 611 28 st16_611 ?_
  refine stepsOk_cons _ _ _ 612 27 st16_612 ?_
  refine stepsOk_cons _ _ _ 613 26 st16_613 ?_
  refine stepsOk_cons _ _ _ 614 25 st16_614 ?_
  refine stepsOk_cons _ _ _ 615 24 st16_615 ?_
  refine stepsOk_cons _ _ _ 616 23 st16_616 ?_
  refine stepsOk_cons _ _ _ 617 22 st16_617 ?_
  refine stepsOk_cons _ _ _ 618 21 st16_618 ?_
  refine stepsOk_cons _ _ _ 619 20 st16_619 ?_
  refine stepsOk_cons _ _ _ 620 19 st16_620 ?_
  refine stepsOk_cons _ _ _ 621 18 st16_621 ?_
  refine stepsOk_cons _ _ _ 622 17 st16_622 ?_
  refine stepsOk_cons _ _ _ 623 16 st16_623 ?_
  refine stepsOk_cons _ _ _ 624 15 st16_624 ?_
  refine stepsOk_cons _ _ _ 625 14 st16_625 ?_
  refine stepsOk_cons _ _ _ 626 13 st16_626 ?_
  refine stepsOk_cons _ _ _ 627 12 st16_627 ?_
  refine stepsOk_cons _ _ _ 628 11 st16_628 ?_
  refine stepsOk_cons _ _ _ 629 10 st16_629 ?_
  refine stepsOk_cons _ _ _ 630 9 st16_630 ?_
  refine stepsOk_cons _ _ _ 631 8 st16_631 ?_
  refine stepsOk_cons _ _ _ 632 7 st16_632 ?_
  refine stepsOk_cons _ _ _ 633 6 st16_633 ?_
  refine stepsOk_cons _ _ _ 634 5 st16_634 ?_
  refine stepsOk_cons _ _ _ 635 4 st16_635 ?_
  refine stepsOk_cons _ _ _ 636 3 st16_636 ?_
  refine stepsOk_cons _ _ _ 637 2 st16_637 ?_
  refine stepsOk_cons _ _ _ 638 1 st16_638 ?_
  exact stepsOk_cons _ _ _ 639 0 st16_639 rfl

end TDLean.Spectral.FirstZeroChk16
