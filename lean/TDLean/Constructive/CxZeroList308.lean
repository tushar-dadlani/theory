/-
  TDLean.Constructive.CxZeroList308 -- **the zeros of `ζ` on the critical line with `235 < t < 344`, from
  Riemann–Siegel certificates** (W739).

  The sign of `Ξ` at the 132 heights of `CxRSH…` (`Cx.rs_xi_sign`, W592 at `√t` cost: about a minute of kernel time
  each near `t = 300`) and a sign change on each of the 66 intervals (`Cx.zero_between`): forty-four zeros with
  `235 < γ < 308` (`zeros_new_308`) and twenty-two with `308 < γ < 344` (`zeros_win_344`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyFin
import TDLean.Constructive.CxRSH23625
import TDLean.Constructive.CxRSH23675
import TDLean.Constructive.CxRSH2375
import TDLean.Constructive.CxRSH238
import TDLean.Constructive.CxRSH2395
import TDLean.Constructive.CxRSH23975
import TDLean.Constructive.CxRSH241
import TDLean.Constructive.CxRSH24125
import TDLean.Constructive.CxRSH24275
import TDLean.Constructive.CxRSH243
import TDLean.Constructive.CxRSH244
import TDLean.Constructive.CxRSH24425
import TDLean.Constructive.CxRSH247
import TDLean.Constructive.CxRSH24725
import TDLean.Constructive.CxRSH248
import TDLean.Constructive.CxRSH24825
import TDLean.Constructive.CxRSH2495
import TDLean.Constructive.CxRSH24975
import TDLean.Constructive.CxRSH25075
import TDLean.Constructive.CxRSH25125
import TDLean.Constructive.CxRSH253
import TDLean.Constructive.CxRSH25325
import TDLean.Constructive.CxRSH25525
import TDLean.Constructive.CxRSH2555
import TDLean.Constructive.CxRSH25625
import TDLean.Constructive.CxRSH2565
import TDLean.Constructive.CxRSH2585
import TDLean.Constructive.CxRSH25875
import TDLean.Constructive.CxRSH25975
import TDLean.Constructive.CxRSH260
import TDLean.Constructive.CxRSH26075
import TDLean.Constructive.CxRSH261
import TDLean.Constructive.CxRSH2635
import TDLean.Constructive.CxRSH26375
import TDLean.Constructive.CxRSH2655
import TDLean.Constructive.CxRSH26575
import TDLean.Constructive.CxRSH2665
import TDLean.Constructive.CxRSH26675
import TDLean.Constructive.CxRSH26775
import TDLean.Constructive.CxRSH268
import TDLean.Constructive.CxRSH26975
import TDLean.Constructive.CxRSH270
import TDLean.Constructive.CxRSH27125
import TDLean.Constructive.CxRSH27175
import TDLean.Constructive.CxRSH27325
import TDLean.Constructive.CxRSH2735
import TDLean.Constructive.CxRSH2755
import TDLean.Constructive.CxRSH27575
import TDLean.Constructive.CxRSH27625
import TDLean.Constructive.CxRSH27675
import TDLean.Constructive.CxRSH278
import TDLean.Constructive.CxRSH2785
import TDLean.Constructive.CxRSH279
import TDLean.Constructive.CxRSH2795
import TDLean.Constructive.CxRSH28225
import TDLean.Constructive.CxRSH28275
import TDLean.Constructive.CxRSH283
import TDLean.Constructive.CxRSH2835
import TDLean.Constructive.CxRSH28475
import TDLean.Constructive.CxRSH285
import TDLean.Constructive.CxRSH2865
import TDLean.Constructive.CxRSH28675
import TDLean.Constructive.CxRSH28775
import TDLean.Constructive.CxRSH288
import TDLean.Constructive.CxRSH2895
import TDLean.Constructive.CxRSH28975
import TDLean.Constructive.CxRSH29175
import TDLean.Constructive.CxRSH292
import TDLean.Constructive.CxRSH2935
import TDLean.Constructive.CxRSH29375
import TDLean.Constructive.CxRSH29475
import TDLean.Constructive.CxRSH29525
import TDLean.Constructive.CxRSH2955
import TDLean.Constructive.CxRSH29575
import TDLean.Constructive.CxRSH29775
import TDLean.Constructive.CxRSH29825
import TDLean.Constructive.CxRSH29975
import TDLean.Constructive.CxRSH300
import TDLean.Constructive.CxRSH3015
import TDLean.Constructive.CxRSH30175
import TDLean.Constructive.CxRSH3025
import TDLean.Constructive.CxRSH30275
import TDLean.Constructive.CxRSH30475
import TDLean.Constructive.CxRSH305
import TDLean.Constructive.CxRSH3055
import TDLean.Constructive.CxRSH306
import TDLean.Constructive.CxRSH307
import TDLean.Constructive.CxRSH30725
import TDLean.Constructive.CxRSH310
import TDLean.Constructive.CxRSH31025
import TDLean.Constructive.CxRSH311
import TDLean.Constructive.CxRSH31125
import TDLean.Constructive.CxRSH31225
import TDLean.Constructive.CxRSH3125
import TDLean.Constructive.CxRSH31375
import TDLean.Constructive.CxRSH31425
import TDLean.Constructive.CxRSH31525
import TDLean.Constructive.CxRSH31575
import TDLean.Constructive.CxRSH3175
import TDLean.Constructive.CxRSH318
import TDLean.Constructive.CxRSH31875
import TDLean.Constructive.CxRSH319
import TDLean.Constructive.CxRSH321
import TDLean.Constructive.CxRSH32125
import TDLean.Constructive.CxRSH322
import TDLean.Constructive.CxRSH32225
import TDLean.Constructive.CxRSH32325
import TDLean.Constructive.CxRSH32375
import TDLean.Constructive.CxRSH32475
import TDLean.Constructive.CxRSH325
import TDLean.Constructive.CxRSH32725
import TDLean.Constructive.CxRSH3275
import TDLean.Constructive.CxRSH32875
import TDLean.Constructive.CxRSH32925
import TDLean.Constructive.CxRSH32975
import TDLean.Constructive.CxRSH33025
import TDLean.Constructive.CxRSH33125
import TDLean.Constructive.CxRSH33175
import TDLean.Constructive.CxRSH3335
import TDLean.Constructive.CxRSH33375
import TDLean.Constructive.CxRSH334
import TDLean.Constructive.CxRSH3345
import TDLean.Constructive.CxRSH33675
import TDLean.Constructive.CxRSH337
import TDLean.Constructive.CxRSH33825
import TDLean.Constructive.CxRSH3385
import TDLean.Constructive.CxRSH33975
import TDLean.Constructive.CxRSH340
import TDLean.Constructive.CxRSH34075
import TDLean.Constructive.CxRSH34125
import TDLean.Constructive.CxRSH342
import TDLean.Constructive.CxRSH34225

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [945/4, 947/4]`.** -/
theorem zeta_zero_H23625_23675 : ∃ γ : R, R.Le (R.ofQ tCxRSH23625) γ ∧ R.Le γ (R.ofQ tCxRSH23675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH23625, rsSignCxRSH23675⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [475/2, 238]`.** -/
theorem zeta_zero_H2375_238 : ∃ γ : R, R.Le (R.ofQ tCxRSH2375) γ ∧ R.Le γ (R.ofQ tCxRSH238) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH2375, rsSignCxRSH238⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [479/2, 959/4]`.** -/
theorem zeta_zero_H2395_23975 : ∃ γ : R, R.Le (R.ofQ tCxRSH2395) γ ∧ R.Le γ (R.ofQ tCxRSH23975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2395, rsSignCxRSH23975⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [241, 965/4]`.** -/
theorem zeta_zero_H241_24125 : ∃ γ : R, R.Le (R.ofQ tCxRSH241) γ ∧ R.Le γ (R.ofQ tCxRSH24125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH241, rsSignCxRSH24125⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [971/4, 243]`.** -/
theorem zeta_zero_H24275_243 : ∃ γ : R, R.Le (R.ofQ tCxRSH24275) γ ∧ R.Le γ (R.ofQ tCxRSH243) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH24275, rsSignCxRSH243⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [244, 977/4]`.** -/
theorem zeta_zero_H244_24425 : ∃ γ : R, R.Le (R.ofQ tCxRSH244) γ ∧ R.Le γ (R.ofQ tCxRSH24425) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH244, rsSignCxRSH24425⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [247, 989/4]`.** -/
theorem zeta_zero_H247_24725 : ∃ γ : R, R.Le (R.ofQ tCxRSH247) γ ∧ R.Le γ (R.ofQ tCxRSH24725) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH247, rsSignCxRSH24725⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [248, 993/4]`.** -/
theorem zeta_zero_H248_24825 : ∃ γ : R, R.Le (R.ofQ tCxRSH248) γ ∧ R.Le γ (R.ofQ tCxRSH24825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH248, rsSignCxRSH24825⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [499/2, 999/4]`.** -/
theorem zeta_zero_H2495_24975 : ∃ γ : R, R.Le (R.ofQ tCxRSH2495) γ ∧ R.Le γ (R.ofQ tCxRSH24975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2495, rsSignCxRSH24975⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1003/4, 1005/4]`.** -/
theorem zeta_zero_H25075_25125 : ∃ γ : R, R.Le (R.ofQ tCxRSH25075) γ ∧ R.Le γ (R.ofQ tCxRSH25125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH25075, rsSignCxRSH25125⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [253, 1013/4]`.** -/
theorem zeta_zero_H253_25325 : ∃ γ : R, R.Le (R.ofQ tCxRSH253) γ ∧ R.Le γ (R.ofQ tCxRSH25325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH253, rsSignCxRSH25325⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1021/4, 511/2]`.** -/
theorem zeta_zero_H25525_2555 : ∃ γ : R, R.Le (R.ofQ tCxRSH25525) γ ∧ R.Le γ (R.ofQ tCxRSH2555) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH25525, rsSignCxRSH2555⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1025/4, 513/2]`.** -/
theorem zeta_zero_H25625_2565 : ∃ γ : R, R.Le (R.ofQ tCxRSH25625) γ ∧ R.Le γ (R.ofQ tCxRSH2565) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH25625, rsSignCxRSH2565⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [517/2, 1035/4]`.** -/
theorem zeta_zero_H2585_25875 : ∃ γ : R, R.Le (R.ofQ tCxRSH2585) γ ∧ R.Le γ (R.ofQ tCxRSH25875) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH2585, rsSignCxRSH25875⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1039/4, 260]`.** -/
theorem zeta_zero_H25975_260 : ∃ γ : R, R.Le (R.ofQ tCxRSH25975) γ ∧ R.Le γ (R.ofQ tCxRSH260) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH25975, rsSignCxRSH260⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1043/4, 261]`.** -/
theorem zeta_zero_H26075_261 : ∃ γ : R, R.Le (R.ofQ tCxRSH26075) γ ∧ R.Le γ (R.ofQ tCxRSH261) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH26075, rsSignCxRSH261⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [527/2, 1055/4]`.** -/
theorem zeta_zero_H2635_26375 : ∃ γ : R, R.Le (R.ofQ tCxRSH2635) γ ∧ R.Le γ (R.ofQ tCxRSH26375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2635, rsSignCxRSH26375⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [531/2, 1063/4]`.** -/
theorem zeta_zero_H2655_26575 : ∃ γ : R, R.Le (R.ofQ tCxRSH2655) γ ∧ R.Le γ (R.ofQ tCxRSH26575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH2655, rsSignCxRSH26575⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [533/2, 1067/4]`.** -/
theorem zeta_zero_H2665_26675 : ∃ γ : R, R.Le (R.ofQ tCxRSH2665) γ ∧ R.Le γ (R.ofQ tCxRSH26675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2665, rsSignCxRSH26675⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1071/4, 268]`.** -/
theorem zeta_zero_H26775_268 : ∃ γ : R, R.Le (R.ofQ tCxRSH26775) γ ∧ R.Le γ (R.ofQ tCxRSH268) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH26775, rsSignCxRSH268⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1079/4, 270]`.** -/
theorem zeta_zero_H26975_270 : ∃ γ : R, R.Le (R.ofQ tCxRSH26975) γ ∧ R.Le γ (R.ofQ tCxRSH270) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH26975, rsSignCxRSH270⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1085/4, 1087/4]`.** -/
theorem zeta_zero_H27125_27175 : ∃ γ : R, R.Le (R.ofQ tCxRSH27125) γ ∧ R.Le γ (R.ofQ tCxRSH27175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH27125, rsSignCxRSH27175⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1093/4, 547/2]`.** -/
theorem zeta_zero_H27325_2735 : ∃ γ : R, R.Le (R.ofQ tCxRSH27325) γ ∧ R.Le γ (R.ofQ tCxRSH2735) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH27325, rsSignCxRSH2735⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [551/2, 1103/4]`.** -/
theorem zeta_zero_H2755_27575 : ∃ γ : R, R.Le (R.ofQ tCxRSH2755) γ ∧ R.Le γ (R.ofQ tCxRSH27575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH2755, rsSignCxRSH27575⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1105/4, 1107/4]`.** -/
theorem zeta_zero_H27625_27675 : ∃ γ : R, R.Le (R.ofQ tCxRSH27625) γ ∧ R.Le γ (R.ofQ tCxRSH27675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH27625, rsSignCxRSH27675⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [278, 557/2]`.** -/
theorem zeta_zero_H278_2785 : ∃ γ : R, R.Le (R.ofQ tCxRSH278) γ ∧ R.Le γ (R.ofQ tCxRSH2785) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH278, rsSignCxRSH2785⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [279, 559/2]`.** -/
theorem zeta_zero_H279_2795 : ∃ γ : R, R.Le (R.ofQ tCxRSH279) γ ∧ R.Le γ (R.ofQ tCxRSH2795) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH279, rsSignCxRSH2795⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1129/4, 1131/4]`.** -/
theorem zeta_zero_H28225_28275 : ∃ γ : R, R.Le (R.ofQ tCxRSH28225) γ ∧ R.Le γ (R.ofQ tCxRSH28275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH28225, rsSignCxRSH28275⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [283, 567/2]`.** -/
theorem zeta_zero_H283_2835 : ∃ γ : R, R.Le (R.ofQ tCxRSH283) γ ∧ R.Le γ (R.ofQ tCxRSH2835) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH283, rsSignCxRSH2835⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1139/4, 285]`.** -/
theorem zeta_zero_H28475_285 : ∃ γ : R, R.Le (R.ofQ tCxRSH28475) γ ∧ R.Le γ (R.ofQ tCxRSH285) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH28475, rsSignCxRSH285⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [573/2, 1147/4]`.** -/
theorem zeta_zero_H2865_28675 : ∃ γ : R, R.Le (R.ofQ tCxRSH2865) γ ∧ R.Le γ (R.ofQ tCxRSH28675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2865, rsSignCxRSH28675⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1151/4, 288]`.** -/
theorem zeta_zero_H28775_288 : ∃ γ : R, R.Le (R.ofQ tCxRSH28775) γ ∧ R.Le γ (R.ofQ tCxRSH288) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH28775, rsSignCxRSH288⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [579/2, 1159/4]`.** -/
theorem zeta_zero_H2895_28975 : ∃ γ : R, R.Le (R.ofQ tCxRSH2895) γ ∧ R.Le γ (R.ofQ tCxRSH28975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2895, rsSignCxRSH28975⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1167/4, 292]`.** -/
theorem zeta_zero_H29175_292 : ∃ γ : R, R.Le (R.ofQ tCxRSH29175) γ ∧ R.Le γ (R.ofQ tCxRSH292) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH29175, rsSignCxRSH292⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [587/2, 1175/4]`.** -/
theorem zeta_zero_H2935_29375 : ∃ γ : R, R.Le (R.ofQ tCxRSH2935) γ ∧ R.Le γ (R.ofQ tCxRSH29375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2935, rsSignCxRSH29375⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1179/4, 1181/4]`.** -/
theorem zeta_zero_H29475_29525 : ∃ γ : R, R.Le (R.ofQ tCxRSH29475) γ ∧ R.Le γ (R.ofQ tCxRSH29525) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH29475, rsSignCxRSH29525⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [591/2, 1183/4]`.** -/
theorem zeta_zero_H2955_29575 : ∃ γ : R, R.Le (R.ofQ tCxRSH2955) γ ∧ R.Le γ (R.ofQ tCxRSH29575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH2955, rsSignCxRSH29575⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1191/4, 1193/4]`.** -/
theorem zeta_zero_H29775_29825 : ∃ γ : R, R.Le (R.ofQ tCxRSH29775) γ ∧ R.Le γ (R.ofQ tCxRSH29825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH29775, rsSignCxRSH29825⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1199/4, 300]`.** -/
theorem zeta_zero_H29975_300 : ∃ γ : R, R.Le (R.ofQ tCxRSH29975) γ ∧ R.Le γ (R.ofQ tCxRSH300) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH29975, rsSignCxRSH300⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [603/2, 1207/4]`.** -/
theorem zeta_zero_H3015_30175 : ∃ γ : R, R.Le (R.ofQ tCxRSH3015) γ ∧ R.Le γ (R.ofQ tCxRSH30175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH3015, rsSignCxRSH30175⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [605/2, 1211/4]`.** -/
theorem zeta_zero_H3025_30275 : ∃ γ : R, R.Le (R.ofQ tCxRSH3025) γ ∧ R.Le γ (R.ofQ tCxRSH30275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH3025, rsSignCxRSH30275⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1219/4, 305]`.** -/
theorem zeta_zero_H30475_305 : ∃ γ : R, R.Le (R.ofQ tCxRSH30475) γ ∧ R.Le γ (R.ofQ tCxRSH305) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH30475, rsSignCxRSH305⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [611/2, 306]`.** -/
theorem zeta_zero_H3055_306 : ∃ γ : R, R.Le (R.ofQ tCxRSH3055) γ ∧ R.Le γ (R.ofQ tCxRSH306) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH3055, rsSignCxRSH306⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [307, 1229/4]`.** -/
theorem zeta_zero_H307_30725 : ∃ γ : R, R.Le (R.ofQ tCxRSH307) γ ∧ R.Le γ (R.ofQ tCxRSH30725) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH307, rsSignCxRSH30725⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [310, 1241/4]`.** -/
theorem zeta_zero_H310_31025 : ∃ γ : R, R.Le (R.ofQ tCxRSH310) γ ∧ R.Le γ (R.ofQ tCxRSH31025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH310, rsSignCxRSH31025⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [311, 1245/4]`.** -/
theorem zeta_zero_H311_31125 : ∃ γ : R, R.Le (R.ofQ tCxRSH311) γ ∧ R.Le γ (R.ofQ tCxRSH31125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH311, rsSignCxRSH31125⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1249/4, 625/2]`.** -/
theorem zeta_zero_H31225_3125 : ∃ γ : R, R.Le (R.ofQ tCxRSH31225) γ ∧ R.Le γ (R.ofQ tCxRSH3125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH31225, rsSignCxRSH3125⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1255/4, 1257/4]`.** -/
theorem zeta_zero_H31375_31425 : ∃ γ : R, R.Le (R.ofQ tCxRSH31375) γ ∧ R.Le γ (R.ofQ tCxRSH31425) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH31375, rsSignCxRSH31425⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1261/4, 1263/4]`.** -/
theorem zeta_zero_H31525_31575 : ∃ γ : R, R.Le (R.ofQ tCxRSH31525) γ ∧ R.Le γ (R.ofQ tCxRSH31575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH31525, rsSignCxRSH31575⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [635/2, 318]`.** -/
theorem zeta_zero_H3175_318 : ∃ γ : R, R.Le (R.ofQ tCxRSH3175) γ ∧ R.Le γ (R.ofQ tCxRSH318) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH3175, rsSignCxRSH318⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1275/4, 319]`.** -/
theorem zeta_zero_H31875_319 : ∃ γ : R, R.Le (R.ofQ tCxRSH31875) γ ∧ R.Le γ (R.ofQ tCxRSH319) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH31875, rsSignCxRSH319⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [321, 1285/4]`.** -/
theorem zeta_zero_H321_32125 : ∃ γ : R, R.Le (R.ofQ tCxRSH321) γ ∧ R.Le γ (R.ofQ tCxRSH32125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH321, rsSignCxRSH32125⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [322, 1289/4]`.** -/
theorem zeta_zero_H322_32225 : ∃ γ : R, R.Le (R.ofQ tCxRSH322) γ ∧ R.Le γ (R.ofQ tCxRSH32225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH322, rsSignCxRSH32225⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1293/4, 1295/4]`.** -/
theorem zeta_zero_H32325_32375 : ∃ γ : R, R.Le (R.ofQ tCxRSH32325) γ ∧ R.Le γ (R.ofQ tCxRSH32375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH32325, rsSignCxRSH32375⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1299/4, 325]`.** -/
theorem zeta_zero_H32475_325 : ∃ γ : R, R.Le (R.ofQ tCxRSH32475) γ ∧ R.Le γ (R.ofQ tCxRSH325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH32475, rsSignCxRSH325⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1309/4, 655/2]`.** -/
theorem zeta_zero_H32725_3275 : ∃ γ : R, R.Le (R.ofQ tCxRSH32725) γ ∧ R.Le γ (R.ofQ tCxRSH3275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH32725, rsSignCxRSH3275⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1315/4, 1317/4]`.** -/
theorem zeta_zero_H32875_32925 : ∃ γ : R, R.Le (R.ofQ tCxRSH32875) γ ∧ R.Le γ (R.ofQ tCxRSH32925) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH32875, rsSignCxRSH32925⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1319/4, 1321/4]`.** -/
theorem zeta_zero_H32975_33025 : ∃ γ : R, R.Le (R.ofQ tCxRSH32975) γ ∧ R.Le γ (R.ofQ tCxRSH33025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH32975, rsSignCxRSH33025⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1325/4, 1327/4]`.** -/
theorem zeta_zero_H33125_33175 : ∃ γ : R, R.Le (R.ofQ tCxRSH33125) γ ∧ R.Le γ (R.ofQ tCxRSH33175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH33125, rsSignCxRSH33175⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [667/2, 1335/4]`.** -/
theorem zeta_zero_H3335_33375 : ∃ γ : R, R.Le (R.ofQ tCxRSH3335) γ ∧ R.Le γ (R.ofQ tCxRSH33375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH3335, rsSignCxRSH33375⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [334, 669/2]`.** -/
theorem zeta_zero_H334_3345 : ∃ γ : R, R.Le (R.ofQ tCxRSH334) γ ∧ R.Le γ (R.ofQ tCxRSH3345) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH334, rsSignCxRSH3345⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1347/4, 337]`.** -/
theorem zeta_zero_H33675_337 : ∃ γ : R, R.Le (R.ofQ tCxRSH33675) γ ∧ R.Le γ (R.ofQ tCxRSH337) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH33675, rsSignCxRSH337⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1353/4, 677/2]`.** -/
theorem zeta_zero_H33825_3385 : ∃ γ : R, R.Le (R.ofQ tCxRSH33825) γ ∧ R.Le γ (R.ofQ tCxRSH3385) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH33825, rsSignCxRSH3385⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1359/4, 340]`.** -/
theorem zeta_zero_H33975_340 : ∃ γ : R, R.Le (R.ofQ tCxRSH33975) γ ∧ R.Le γ (R.ofQ tCxRSH340) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH33975, rsSignCxRSH340⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [1363/4, 1365/4]`.** -/
theorem zeta_zero_H34075_34125 : ∃ γ : R, R.Le (R.ofQ tCxRSH34075) γ ∧ R.Le γ (R.ofQ tCxRSH34125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inl ⟨rsSignCxRSH34075, rsSignCxRSH34125⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [342, 1369/4]`.** -/
theorem zeta_zero_H342_34225 : ∃ γ : R, R.Le (R.ofQ tCxRSH342) γ ∧ R.Le γ (R.ofQ tCxRSH34225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 344) (by decide) (by decide) (Or.inr ⟨rsSignCxRSH342, rsSignCxRSH34225⟩)

/-- **The forty-four zeros with `235 < γ < 308`.** -/
theorem zeros_new_308 :
    (∃ γ : R, R.Le (R.ofQ tCxRSH23625) γ ∧ R.Le γ (R.ofQ tCxRSH23675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2375) γ ∧ R.Le γ (R.ofQ tCxRSH238) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2395) γ ∧ R.Le γ (R.ofQ tCxRSH23975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH241) γ ∧ R.Le γ (R.ofQ tCxRSH24125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH24275) γ ∧ R.Le γ (R.ofQ tCxRSH243) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH244) γ ∧ R.Le γ (R.ofQ tCxRSH24425) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH247) γ ∧ R.Le γ (R.ofQ tCxRSH24725) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH248) γ ∧ R.Le γ (R.ofQ tCxRSH24825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2495) γ ∧ R.Le γ (R.ofQ tCxRSH24975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH25075) γ ∧ R.Le γ (R.ofQ tCxRSH25125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH253) γ ∧ R.Le γ (R.ofQ tCxRSH25325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH25525) γ ∧ R.Le γ (R.ofQ tCxRSH2555) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH25625) γ ∧ R.Le γ (R.ofQ tCxRSH2565) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2585) γ ∧ R.Le γ (R.ofQ tCxRSH25875) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH25975) γ ∧ R.Le γ (R.ofQ tCxRSH260) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH26075) γ ∧ R.Le γ (R.ofQ tCxRSH261) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2635) γ ∧ R.Le γ (R.ofQ tCxRSH26375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2655) γ ∧ R.Le γ (R.ofQ tCxRSH26575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2665) γ ∧ R.Le γ (R.ofQ tCxRSH26675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH26775) γ ∧ R.Le γ (R.ofQ tCxRSH268) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH26975) γ ∧ R.Le γ (R.ofQ tCxRSH270) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH27125) γ ∧ R.Le γ (R.ofQ tCxRSH27175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH27325) γ ∧ R.Le γ (R.ofQ tCxRSH2735) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2755) γ ∧ R.Le γ (R.ofQ tCxRSH27575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH27625) γ ∧ R.Le γ (R.ofQ tCxRSH27675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH278) γ ∧ R.Le γ (R.ofQ tCxRSH2785) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH279) γ ∧ R.Le γ (R.ofQ tCxRSH2795) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH28225) γ ∧ R.Le γ (R.ofQ tCxRSH28275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH283) γ ∧ R.Le γ (R.ofQ tCxRSH2835) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH28475) γ ∧ R.Le γ (R.ofQ tCxRSH285) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2865) γ ∧ R.Le γ (R.ofQ tCxRSH28675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH28775) γ ∧ R.Le γ (R.ofQ tCxRSH288) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2895) γ ∧ R.Le γ (R.ofQ tCxRSH28975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH29175) γ ∧ R.Le γ (R.ofQ tCxRSH292) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2935) γ ∧ R.Le γ (R.ofQ tCxRSH29375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH29475) γ ∧ R.Le γ (R.ofQ tCxRSH29525) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH2955) γ ∧ R.Le γ (R.ofQ tCxRSH29575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH29775) γ ∧ R.Le γ (R.ofQ tCxRSH29825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH29975) γ ∧ R.Le γ (R.ofQ tCxRSH300) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH3015) γ ∧ R.Le γ (R.ofQ tCxRSH30175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH3025) γ ∧ R.Le γ (R.ofQ tCxRSH30275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH30475) γ ∧ R.Le γ (R.ofQ tCxRSH305) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH3055) γ ∧ R.Le γ (R.ofQ tCxRSH306) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH307) γ ∧ R.Le γ (R.ofQ tCxRSH30725) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) :=
  ⟨zeta_zero_H23625_23675, zeta_zero_H2375_238, zeta_zero_H2395_23975, zeta_zero_H241_24125, zeta_zero_H24275_243, zeta_zero_H244_24425, zeta_zero_H247_24725, zeta_zero_H248_24825, zeta_zero_H2495_24975, zeta_zero_H25075_25125, zeta_zero_H253_25325, zeta_zero_H25525_2555, zeta_zero_H25625_2565, zeta_zero_H2585_25875, zeta_zero_H25975_260, zeta_zero_H26075_261, zeta_zero_H2635_26375, zeta_zero_H2655_26575, zeta_zero_H2665_26675, zeta_zero_H26775_268, zeta_zero_H26975_270, zeta_zero_H27125_27175, zeta_zero_H27325_2735, zeta_zero_H2755_27575, zeta_zero_H27625_27675, zeta_zero_H278_2785, zeta_zero_H279_2795, zeta_zero_H28225_28275, zeta_zero_H283_2835, zeta_zero_H28475_285, zeta_zero_H2865_28675, zeta_zero_H28775_288, zeta_zero_H2895_28975, zeta_zero_H29175_292, zeta_zero_H2935_29375, zeta_zero_H29475_29525, zeta_zero_H2955_29575, zeta_zero_H29775_29825, zeta_zero_H29975_300, zeta_zero_H3015_30175, zeta_zero_H3025_30275, zeta_zero_H30475_305, zeta_zero_H3055_306, zeta_zero_H307_30725⟩

/-- **The twenty-two zeros with `308 < γ < 344`** (Turing's window). -/
theorem zeros_win_344 :
    (∃ γ : R, R.Le (R.ofQ tCxRSH310) γ ∧ R.Le γ (R.ofQ tCxRSH31025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH311) γ ∧ R.Le γ (R.ofQ tCxRSH31125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH31225) γ ∧ R.Le γ (R.ofQ tCxRSH3125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH31375) γ ∧ R.Le γ (R.ofQ tCxRSH31425) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH31525) γ ∧ R.Le γ (R.ofQ tCxRSH31575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH3175) γ ∧ R.Le γ (R.ofQ tCxRSH318) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH31875) γ ∧ R.Le γ (R.ofQ tCxRSH319) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH321) γ ∧ R.Le γ (R.ofQ tCxRSH32125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH322) γ ∧ R.Le γ (R.ofQ tCxRSH32225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH32325) γ ∧ R.Le γ (R.ofQ tCxRSH32375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH32475) γ ∧ R.Le γ (R.ofQ tCxRSH325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH32725) γ ∧ R.Le γ (R.ofQ tCxRSH3275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH32875) γ ∧ R.Le γ (R.ofQ tCxRSH32925) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH32975) γ ∧ R.Le γ (R.ofQ tCxRSH33025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH33125) γ ∧ R.Le γ (R.ofQ tCxRSH33175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH3335) γ ∧ R.Le γ (R.ofQ tCxRSH33375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH334) γ ∧ R.Le γ (R.ofQ tCxRSH3345) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH33675) γ ∧ R.Le γ (R.ofQ tCxRSH337) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH33825) γ ∧ R.Le γ (R.ofQ tCxRSH3385) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH33975) γ ∧ R.Le γ (R.ofQ tCxRSH340) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH34075) γ ∧ R.Le γ (R.ofQ tCxRSH34125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ tCxRSH342) γ ∧ R.Le γ (R.ofQ tCxRSH34225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) :=
  ⟨zeta_zero_H310_31025, zeta_zero_H311_31125, zeta_zero_H31225_3125, zeta_zero_H31375_31425, zeta_zero_H31525_31575, zeta_zero_H3175_318, zeta_zero_H31875_319, zeta_zero_H321_32125, zeta_zero_H322_32225, zeta_zero_H32325_32375, zeta_zero_H32475_325, zeta_zero_H32725_3275, zeta_zero_H32875_32925, zeta_zero_H32975_33025, zeta_zero_H33125_33175, zeta_zero_H3335_33375, zeta_zero_H334_3345, zeta_zero_H33675_337, zeta_zero_H33825_3385, zeta_zero_H33975_340, zeta_zero_H34075_34125, zeta_zero_H342_34225⟩


end Cx

end TDLean.Constructive
