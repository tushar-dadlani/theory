/-
  TDLean.Spectral.FirstZeroChk10

  ORACLE: spectral-theory/FirstZeroChk10.v

  WHAT THE ROCQ FILE PROVES. One computation (`chk10`): the precision-46 interval midpoint
  sum `Imsum 46 25 32 14 32 12 30 5 4 46 10 (13/512) 64` (64 panels of `gint 10` on
  `[0, 13/8]`) returns an interval whose upper end is `≤ 461/100000`. By `Imsum_sound` this
  says `msum (gint 10) 0 (13/512) 64 ≤ 0.00461`. It is a boolean fact, not a sign of `Ξ`:
  the Rocq file proves no sign (that is `FirstZeroT10.v`). Ported with the same statement.

  METHOD. Rocq runs `vm_compute`. Lean's kernel evaluates the accumulated fold `Imsum` at
  quadratic cost in `n`, so `chk10` is proved through a checked table `acc10` of the 65
  partial sums: each step `stepI (A k) k = some (A (k+1))` is one `decide +kernel`
  (`FirstZeroBridge.Imsum_of_steps`), then `Imsum … 64 = some (A 64)` and the final
  comparison is decided. The table is an input checked by the kernel, never trusted.

  BEYOND ROCQ. `xir_10_pos : 0 < xir 10`, kernel-checked: `chk10`, `Mfin_10`
  (`Mfin 10 (13/8) ≤ 7/2`) and the truncation bound `≤ 6·10⁻⁸` give
  `Re TC(½ + 10i) ≤ 0.00461 + 1.6·10⁻⁴ < 1/200.5` (`FirstZeroBridge.xir_pos_of_chk`), hence
  `Ξ(10) > 0` and `ξ(½ + 10i) ≠ 0`. Combined with `XirSignChange.xir_15_neg` (IVT) this
  gives a zero of `Ξ` in `(10, 15)`, weaker than the existing `(14, 15)`.

  FINDINGS. True as stated. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FirstZeroBridge

namespace TDLean.Spectral.FirstZeroChk10

open Real Set
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.XirSignChange (Imsum)
open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk stepsOk_cons Imsum_of_steps)
open TDLean.Spectral.CoherenceSingularity (xir)

/-- The partial sums `Imsum … 10 (13/512) k`, `k ≤ 64`, as `((num, den), (num, den))`. -/
def acc10 : List ((ℤ × ℕ) × (ℤ × ℕ)) :=
[
  ((0, 1), (0, 1)),
  ((18565991605, 17592186044416), (74264256219, 70368744177664)),
  ((142019816623, 70368744177664), (142020362483, 70368744177664)),
  ((202682515699, 70368744177664), (202683285247, 70368744177664)),
  ((127957570921, 35184372088832), (255916103659, 70368744177664)),
  ((75402002601, 17592186044416), (301609145677, 70368744177664)),
  ((169926819255, 35184372088832), (339854917449, 70368744177664)),
  ((185459376443, 35184372088832), (185460073781, 35184372088832)),
  ((197607262359, 35184372088832), (395216016639, 70368744177664)),
  ((413266073183, 70368744177664), (206633819155, 35184372088832)),
  ((425682388869, 70368744177664), (212842002851, 35184372088832)),
  ((433127466783, 70368744177664), (216564558231, 35184372088832)),
  ((54536690133, 8796093022208), (218147594393, 35184372088832)),
  ((435876849437, 70368744177664), (435878524039, 70368744177664)),
  ((432556845743, 70368744177664), (108139634219, 17592186044416)),
  ((213489237147, 35184372088832), (213490095321, 35184372088832)),
  ((52467288943, 8796093022208), (209870029495, 35184372088832)),
  ((205687095581, 35184372088832), (12855499169, 2199023255552)),
  ((6286848641, 1099511627776), (402360131975, 70368744177664)),
  ((98273396617, 17592186044416), (393095445581, 70368744177664)),
  ((191956430383, 35184372088832), (383914761347, 70368744177664)),
  ((187540331701, 35184372088832), (375082603779, 70368744177664)),
  ((366796986185, 70368744177664), (183399482919, 35184372088832)),
  ((179601354343, 35184372088832), (359204724397, 70368744177664)),
  ((176193070973, 35184372088832), (88097047931, 17592186044416)),
  ((86597580361, 17592186044416), (346392401293, 70368744177664)),
  ((341220591019, 70368744177664), (341222698263, 70368744177664)),
  ((336852189153, 70368744177664), (84213579953, 17592186044416)),
  ((166618745391, 35184372088832), (10413738783, 2199023255552)),
  ((330312710345, 70368744177664), (82578719359, 17592186044416)),
  ((5125060587, 1099511627776), (328006058707, 70368744177664)),
  ((326231983897, 70368744177664), (163117088005, 35184372088832)),
  ((324917239485, 70368744177664), (81229860063, 17592186044416)),
  ((323982442443, 70368744177664), (161992324765, 35184372088832)),
  ((323355490753, 70368744177664), (80839425591, 17592186044416)),
  ((322971108239, 70368744177664), (322973322921, 70368744177664)),
  ((40346484155, 8796093022208), (322774089595, 70368744177664)),
  ((322708658169, 70368744177664), (322710875131, 70368744177664)),
  ((322740589485, 70368744177664), (80685701699, 17592186044416)),
  ((322834642193, 70368744177664), (161418430247, 35184372088832)),
  ((80741243365, 17592186044416), (322967193201, 70368744177664)),
  ((323112089669, 70368744177664), (161557155595, 35184372088832)),
  ((40407741243, 8796093022208), (80816038371, 17592186044416)),
  ((40425616703, 8796093022208), (323407159333, 70368744177664)),
  ((323535143271, 70368744177664), (161768685617, 35184372088832)),
  ((323649380581, 70368744177664), (323651610865, 70368744177664)),
  ((161873259769, 35184372088832), (80937188035, 17592186044416)),
  ((161913434357, 35184372088832), (323829103585, 70368744177664)),
  ((323891666019, 70368744177664), (323893903129, 70368744177664)),
  ((161971340795, 35184372088832), (323944920873, 70368744177664)),
  ((161990959623, 35184372088832), (323984160623, 70368744177664)),
  ((324011403735, 70368744177664), (324013647121, 70368744177664)),
  ((162016519887, 35184372088832), (40504410633, 8796093022208)),
  ((162024264155, 35184372088832), (324050775387, 70368744177664)),
  ((324059326381, 70368744177664), (324061575111, 70368744177664)),
  ((162033319179, 35184372088832), (162034444297, 35184372088832)),
  ((324071428239, 70368744177664), (162036839909, 35184372088832)),
  ((40509305577, 8796093022208), (324076697359, 70368744177664)),
  ((324076251915, 70368744177664), (324078505629, 70368744177664)),
  ((324077263239, 70368744177664), (324079517717, 70368744177664)),
  ((162038885871, 35184372088832), (162040013383, 35184372088832)),
  ((40509747333, 8796093022208), (40510029251, 8796093022208)),
  ((162039008557, 35184372088832), (324080272545, 70368744177664)),
  ((324077971233, 70368744177664), (324080226815, 70368744177664)),
  ((324077891483, 70368744177664), (81020036863, 17592186044416))]

/-- Table entry `k` as an interval. -/
def A (k : ℕ) : Itv :=
  let p := acc10.getD k ((0, 1), (0, 1))
  ⟨(p.1.1 : ℚ) / p.1.2, (p.2.1 : ℚ) / p.2.2⟩

/-! Each step is one kernel evaluation of `Igint` (`decide +kernel`). -/

theorem st_0 : eqI (stepI 10 (13 / 512) (A 0) 0) (A 1) = true := by
  decide +kernel
theorem st_1 : eqI (stepI 10 (13 / 512) (A 1) 1) (A 2) = true := by
  decide +kernel
theorem st_2 : eqI (stepI 10 (13 / 512) (A 2) 2) (A 3) = true := by
  decide +kernel
theorem st_3 : eqI (stepI 10 (13 / 512) (A 3) 3) (A 4) = true := by
  decide +kernel
theorem st_4 : eqI (stepI 10 (13 / 512) (A 4) 4) (A 5) = true := by
  decide +kernel
theorem st_5 : eqI (stepI 10 (13 / 512) (A 5) 5) (A 6) = true := by
  decide +kernel
theorem st_6 : eqI (stepI 10 (13 / 512) (A 6) 6) (A 7) = true := by
  decide +kernel
theorem st_7 : eqI (stepI 10 (13 / 512) (A 7) 7) (A 8) = true := by
  decide +kernel
theorem st_8 : eqI (stepI 10 (13 / 512) (A 8) 8) (A 9) = true := by
  decide +kernel
theorem st_9 : eqI (stepI 10 (13 / 512) (A 9) 9) (A 10) = true := by
  decide +kernel
theorem st_10 : eqI (stepI 10 (13 / 512) (A 10) 10) (A 11) = true := by
  decide +kernel
theorem st_11 : eqI (stepI 10 (13 / 512) (A 11) 11) (A 12) = true := by
  decide +kernel
theorem st_12 : eqI (stepI 10 (13 / 512) (A 12) 12) (A 13) = true := by
  decide +kernel
theorem st_13 : eqI (stepI 10 (13 / 512) (A 13) 13) (A 14) = true := by
  decide +kernel
theorem st_14 : eqI (stepI 10 (13 / 512) (A 14) 14) (A 15) = true := by
  decide +kernel
theorem st_15 : eqI (stepI 10 (13 / 512) (A 15) 15) (A 16) = true := by
  decide +kernel
theorem st_16 : eqI (stepI 10 (13 / 512) (A 16) 16) (A 17) = true := by
  decide +kernel
theorem st_17 : eqI (stepI 10 (13 / 512) (A 17) 17) (A 18) = true := by
  decide +kernel
theorem st_18 : eqI (stepI 10 (13 / 512) (A 18) 18) (A 19) = true := by
  decide +kernel
theorem st_19 : eqI (stepI 10 (13 / 512) (A 19) 19) (A 20) = true := by
  decide +kernel
theorem st_20 : eqI (stepI 10 (13 / 512) (A 20) 20) (A 21) = true := by
  decide +kernel
theorem st_21 : eqI (stepI 10 (13 / 512) (A 21) 21) (A 22) = true := by
  decide +kernel
theorem st_22 : eqI (stepI 10 (13 / 512) (A 22) 22) (A 23) = true := by
  decide +kernel
theorem st_23 : eqI (stepI 10 (13 / 512) (A 23) 23) (A 24) = true := by
  decide +kernel
theorem st_24 : eqI (stepI 10 (13 / 512) (A 24) 24) (A 25) = true := by
  decide +kernel
theorem st_25 : eqI (stepI 10 (13 / 512) (A 25) 25) (A 26) = true := by
  decide +kernel
theorem st_26 : eqI (stepI 10 (13 / 512) (A 26) 26) (A 27) = true := by
  decide +kernel
theorem st_27 : eqI (stepI 10 (13 / 512) (A 27) 27) (A 28) = true := by
  decide +kernel
theorem st_28 : eqI (stepI 10 (13 / 512) (A 28) 28) (A 29) = true := by
  decide +kernel
theorem st_29 : eqI (stepI 10 (13 / 512) (A 29) 29) (A 30) = true := by
  decide +kernel
theorem st_30 : eqI (stepI 10 (13 / 512) (A 30) 30) (A 31) = true := by
  decide +kernel
theorem st_31 : eqI (stepI 10 (13 / 512) (A 31) 31) (A 32) = true := by
  decide +kernel
theorem st_32 : eqI (stepI 10 (13 / 512) (A 32) 32) (A 33) = true := by
  decide +kernel
theorem st_33 : eqI (stepI 10 (13 / 512) (A 33) 33) (A 34) = true := by
  decide +kernel
theorem st_34 : eqI (stepI 10 (13 / 512) (A 34) 34) (A 35) = true := by
  decide +kernel
theorem st_35 : eqI (stepI 10 (13 / 512) (A 35) 35) (A 36) = true := by
  decide +kernel
theorem st_36 : eqI (stepI 10 (13 / 512) (A 36) 36) (A 37) = true := by
  decide +kernel
theorem st_37 : eqI (stepI 10 (13 / 512) (A 37) 37) (A 38) = true := by
  decide +kernel
theorem st_38 : eqI (stepI 10 (13 / 512) (A 38) 38) (A 39) = true := by
  decide +kernel
theorem st_39 : eqI (stepI 10 (13 / 512) (A 39) 39) (A 40) = true := by
  decide +kernel
theorem st_40 : eqI (stepI 10 (13 / 512) (A 40) 40) (A 41) = true := by
  decide +kernel
theorem st_41 : eqI (stepI 10 (13 / 512) (A 41) 41) (A 42) = true := by
  decide +kernel
theorem st_42 : eqI (stepI 10 (13 / 512) (A 42) 42) (A 43) = true := by
  decide +kernel
theorem st_43 : eqI (stepI 10 (13 / 512) (A 43) 43) (A 44) = true := by
  decide +kernel
theorem st_44 : eqI (stepI 10 (13 / 512) (A 44) 44) (A 45) = true := by
  decide +kernel
theorem st_45 : eqI (stepI 10 (13 / 512) (A 45) 45) (A 46) = true := by
  decide +kernel
theorem st_46 : eqI (stepI 10 (13 / 512) (A 46) 46) (A 47) = true := by
  decide +kernel
theorem st_47 : eqI (stepI 10 (13 / 512) (A 47) 47) (A 48) = true := by
  decide +kernel
theorem st_48 : eqI (stepI 10 (13 / 512) (A 48) 48) (A 49) = true := by
  decide +kernel
theorem st_49 : eqI (stepI 10 (13 / 512) (A 49) 49) (A 50) = true := by
  decide +kernel
theorem st_50 : eqI (stepI 10 (13 / 512) (A 50) 50) (A 51) = true := by
  decide +kernel
theorem st_51 : eqI (stepI 10 (13 / 512) (A 51) 51) (A 52) = true := by
  decide +kernel
theorem st_52 : eqI (stepI 10 (13 / 512) (A 52) 52) (A 53) = true := by
  decide +kernel
theorem st_53 : eqI (stepI 10 (13 / 512) (A 53) 53) (A 54) = true := by
  decide +kernel
theorem st_54 : eqI (stepI 10 (13 / 512) (A 54) 54) (A 55) = true := by
  decide +kernel
theorem st_55 : eqI (stepI 10 (13 / 512) (A 55) 55) (A 56) = true := by
  decide +kernel
theorem st_56 : eqI (stepI 10 (13 / 512) (A 56) 56) (A 57) = true := by
  decide +kernel
theorem st_57 : eqI (stepI 10 (13 / 512) (A 57) 57) (A 58) = true := by
  decide +kernel
theorem st_58 : eqI (stepI 10 (13 / 512) (A 58) 58) (A 59) = true := by
  decide +kernel
theorem st_59 : eqI (stepI 10 (13 / 512) (A 59) 59) (A 60) = true := by
  decide +kernel
theorem st_60 : eqI (stepI 10 (13 / 512) (A 60) 60) (A 61) = true := by
  decide +kernel
theorem st_61 : eqI (stepI 10 (13 / 512) (A 61) 61) (A 62) = true := by
  decide +kernel
theorem st_62 : eqI (stepI 10 (13 / 512) (A 62) 62) (A 63) = true := by
  decide +kernel
theorem st_63 : eqI (stepI 10 (13 / 512) (A 63) 63) (A 64) = true := by
  decide +kernel

/-- All 64 steps. -/
theorem steps10 : stepsOk 10 (13 / 512) A 0 64 = true := by
  refine stepsOk_cons _ _ _ 0 63 st_0 ?_
  refine stepsOk_cons _ _ _ 1 62 st_1 ?_
  refine stepsOk_cons _ _ _ 2 61 st_2 ?_
  refine stepsOk_cons _ _ _ 3 60 st_3 ?_
  refine stepsOk_cons _ _ _ 4 59 st_4 ?_
  refine stepsOk_cons _ _ _ 5 58 st_5 ?_
  refine stepsOk_cons _ _ _ 6 57 st_6 ?_
  refine stepsOk_cons _ _ _ 7 56 st_7 ?_
  refine stepsOk_cons _ _ _ 8 55 st_8 ?_
  refine stepsOk_cons _ _ _ 9 54 st_9 ?_
  refine stepsOk_cons _ _ _ 10 53 st_10 ?_
  refine stepsOk_cons _ _ _ 11 52 st_11 ?_
  refine stepsOk_cons _ _ _ 12 51 st_12 ?_
  refine stepsOk_cons _ _ _ 13 50 st_13 ?_
  refine stepsOk_cons _ _ _ 14 49 st_14 ?_
  refine stepsOk_cons _ _ _ 15 48 st_15 ?_
  refine stepsOk_cons _ _ _ 16 47 st_16 ?_
  refine stepsOk_cons _ _ _ 17 46 st_17 ?_
  refine stepsOk_cons _ _ _ 18 45 st_18 ?_
  refine stepsOk_cons _ _ _ 19 44 st_19 ?_
  refine stepsOk_cons _ _ _ 20 43 st_20 ?_
  refine stepsOk_cons _ _ _ 21 42 st_21 ?_
  refine stepsOk_cons _ _ _ 22 41 st_22 ?_
  refine stepsOk_cons _ _ _ 23 40 st_23 ?_
  refine stepsOk_cons _ _ _ 24 39 st_24 ?_
  refine stepsOk_cons _ _ _ 25 38 st_25 ?_
  refine stepsOk_cons _ _ _ 26 37 st_26 ?_
  refine stepsOk_cons _ _ _ 27 36 st_27 ?_
  refine stepsOk_cons _ _ _ 28 35 st_28 ?_
  refine stepsOk_cons _ _ _ 29 34 st_29 ?_
  refine stepsOk_cons _ _ _ 30 33 st_30 ?_
  refine stepsOk_cons _ _ _ 31 32 st_31 ?_
  refine stepsOk_cons _ _ _ 32 31 st_32 ?_
  refine stepsOk_cons _ _ _ 33 30 st_33 ?_
  refine stepsOk_cons _ _ _ 34 29 st_34 ?_
  refine stepsOk_cons _ _ _ 35 28 st_35 ?_
  refine stepsOk_cons _ _ _ 36 27 st_36 ?_
  refine stepsOk_cons _ _ _ 37 26 st_37 ?_
  refine stepsOk_cons _ _ _ 38 25 st_38 ?_
  refine stepsOk_cons _ _ _ 39 24 st_39 ?_
  refine stepsOk_cons _ _ _ 40 23 st_40 ?_
  refine stepsOk_cons _ _ _ 41 22 st_41 ?_
  refine stepsOk_cons _ _ _ 42 21 st_42 ?_
  refine stepsOk_cons _ _ _ 43 20 st_43 ?_
  refine stepsOk_cons _ _ _ 44 19 st_44 ?_
  refine stepsOk_cons _ _ _ 45 18 st_45 ?_
  refine stepsOk_cons _ _ _ 46 17 st_46 ?_
  refine stepsOk_cons _ _ _ 47 16 st_47 ?_
  refine stepsOk_cons _ _ _ 48 15 st_48 ?_
  refine stepsOk_cons _ _ _ 49 14 st_49 ?_
  refine stepsOk_cons _ _ _ 50 13 st_50 ?_
  refine stepsOk_cons _ _ _ 51 12 st_51 ?_
  refine stepsOk_cons _ _ _ 52 11 st_52 ?_
  refine stepsOk_cons _ _ _ 53 10 st_53 ?_
  refine stepsOk_cons _ _ _ 54 9 st_54 ?_
  refine stepsOk_cons _ _ _ 55 8 st_55 ?_
  refine stepsOk_cons _ _ _ 56 7 st_56 ?_
  refine stepsOk_cons _ _ _ 57 6 st_57 ?_
  refine stepsOk_cons _ _ _ 58 5 st_58 ?_
  refine stepsOk_cons _ _ _ 59 4 st_59 ?_
  refine stepsOk_cons _ _ _ 60 3 st_60 ?_
  refine stepsOk_cons _ _ _ 61 2 st_61 ?_
  refine stepsOk_cons _ _ _ 62 1 st_62 ?_
  exact stepsOk_cons _ _ _ 63 0 st_63 rfl

theorem A0 : Imsum 46 25 32 14 32 12 30 5 4 46 10 (13 / 512) 0 = some (A 0) :=
  FirstZeroBridge.eqI_sound _ _ (by decide +kernel)

/-- `Imsum … 10 (13/512) 64 = some (A 64)`, kernel-checked step by step. -/
theorem Imsum10 : Imsum 46 25 32 14 32 12 30 5 4 46 10 (13 / 512) 64 = some (A 64) :=
  Imsum_of_steps 10 (13 / 512) A 64 A0 steps10

/-- ORACLE: spectral-theory/FirstZeroChk10.v : chk10.
The interval midpoint sum of `gint 10` (64 panels, `h = 13/512`) has upper end `≤ 0.00461`.
-/
theorem chk10 :
    (match Imsum 46 25 32 14 32 12 30 5 4 46 10 (13 / 512) 64 with
      | some i => decide (i.ihi ≤ 461 / 100000)
      | none => false) = true := by
  rw [Imsum10]
  decide +kernel

/-- The real form: `msum (gint 10) 0 (13/512) 64 ≤ 0.00461`. -/
theorem msum10_le :
    CompositeQuad.msum (IntegrandLip.gint 10) 0 (13 / 512) 64 ≤ 461 / 100000 := by
  have h := FirstZeroBridge.extract_ub _ _ _ chk10 fun i hi =>
    XirSignChange.Imsum_sound _ _ _ _ _ _ _ _ _ _ _ _ _ i (by norm_num) hi
  push_cast at h
  exact h

/-- **`Ξ(10) > 0`**, kernel-checked (beyond Rocq; the Rocq file proves no sign). -/
theorem xir_10_pos : 0 < xir 10 := by
  have h := FirstZeroBridge.xir_pos_of_chk 10 (13 / 512) (461 / 100000) 64 (by norm_num) (7 / 2)
    (by push_cast; norm_num) (by exact_mod_cast XirConstants.Mfin_10) chk10
    (by push_cast; norm_num)
  exact_mod_cast h

/-- `ξ(½ + 10i) ≠ 0` (`ξ = TDLean.FE.xi`). -/
theorem xi_ne_zero_10 : TDLean.FE.xi (1 / 2 + (10 : ℝ) * Complex.I) ≠ 0 := fun h =>
  xir_10_pos.ne' ((ZeroCounting.xir_zero_iff_xi 10).2 h)

/-- A zero of `Ξ` in `(10, 15)` (IVT with `XirSignChange.xir_15_neg`). -/
theorem xir_zero_10_15 : ∃ t ∈ Ioo (10 : ℝ) 15, xir t = 0 := by
  obtain ⟨t, ht, hz⟩ := ZeroCounting.sign_change_zero_down 10 15 (by norm_num) xir_10_pos
    XirSignChange.xir_15_neg
  exact ⟨t, ht, (BerryKeatingDilation.spec_Bxi_xir t).1 hz⟩

end TDLean.Spectral.FirstZeroChk10
