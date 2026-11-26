/-
  TDLean.Constructive.CxLamCert -- **W1399: four zeros of `L(s, χ₅)` on the critical line, certified** (generated
  by `scripts/gen_lamcert.py`).

  With `Λ(w) = I(w) + I(1/2 − w)` (`s = 2w`, `χ₅` the even character mod 5) and `Λ(¼ + it/2) = 2 Re I(¼ + it/2)`
  (`Cx.rlam_two`), the truncation of W1398 and the third-order midpoint rule on 500 pieces of `[0, 5]` give
  `Λ(¼ + it/2, χ₅)` at `t = 0, 8, 21/2, 13, 33/2` within `2(Σ e_j + 500·10⁻¹⁶ + 16U27 + 40U28) ≈ 3.8·10⁻⁷`
  (`Σ e_j = 18474970778119·10⁻²⁰`, `Cx.lam5V0` … `Cx.lam5V4`):

      Λ ≈ 0.9437514, −0.0059791, 0.00044305, −0.00018084, 0.0000026444,

  so the signs are `+, −, +, −, +`. Every sign change is an exact zero on the line (`Cx.lam_sgn_zero`, W1397):
  **`Cx.lam5_zeros`**: `Λ(¼ + iγ/2, χ₅) = 0` for some `γ` in each of `[0, 8]`, `[8, 21/2]`, `[21/2, 13]`,
  `[13, 33/2]` (the zeros of `L(s, χ₅)` near heights `6.65, 9.83, 11.96, 16.06`). The four are distinct, since the
  certified values at the shared endpoints are not zero.

  This says nothing about zeros off the line; that needs the winding count of the rectangle (`Cx.CxCountFull`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamE_0
import TDLean.Constructive.CxLamE_1
import TDLean.Constructive.CxLamE_2
import TDLean.Constructive.CxLamE_3
import TDLean.Constructive.CxLamE_4
import TDLean.Constructive.CxLamV0_0
import TDLean.Constructive.CxLamV0_1
import TDLean.Constructive.CxLamV0_2
import TDLean.Constructive.CxLamV0_3
import TDLean.Constructive.CxLamV0_4
import TDLean.Constructive.CxLamV1_0
import TDLean.Constructive.CxLamV1_1
import TDLean.Constructive.CxLamV1_2
import TDLean.Constructive.CxLamV1_3
import TDLean.Constructive.CxLamV1_4
import TDLean.Constructive.CxLamV2_0
import TDLean.Constructive.CxLamV2_1
import TDLean.Constructive.CxLamV2_2
import TDLean.Constructive.CxLamV2_3
import TDLean.Constructive.CxLamV2_4
import TDLean.Constructive.CxLamV3_0
import TDLean.Constructive.CxLamV3_1
import TDLean.Constructive.CxLamV3_2
import TDLean.Constructive.CxLamV3_3
import TDLean.Constructive.CxLamV3_4
import TDLean.Constructive.CxLamV4_0
import TDLean.Constructive.CxLamV4_1
import TDLean.Constructive.CxLamV4_2
import TDLean.Constructive.CxLamV4_3
import TDLean.Constructive.CxLamV4_4

namespace TDLean.Constructive

open Q

namespace Cx

/-- **All 500 piece errors.** -/
def datLE : List (Nat × Int) := blkLE_0 ++ blkLE_1 ++ blkLE_2 ++ blkLE_3 ++ blkLE_4

set_option maxRecDepth 100000 in
theorem datLE_len : datLE.length = 500 := by decide

set_option maxRecDepth 100000 in
theorem datLE_sum : sumE datLE = 18474970778119 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem datLE_ok : runE5 datLE 0 = true :=
  runE5_append blkLE_0 _ 0 blkLE_0_ok (by
    have e : 0 + blkLE_0.length = 100 := by decide
    rw [e]; exact runE5_append blkLE_1 _ 100 blkLE_1_ok (by
    have e : 100 + blkLE_1.length = 200 := by decide
    rw [e]; exact runE5_append blkLE_2 _ 200 blkLE_2_ok (by
    have e : 200 + blkLE_2.length = 300 := by decide
    rw [e]; exact runE5_append blkLE_3 _ 300 blkLE_3_ok (by
    have e : 300 + blkLE_3.length = 400 := by decide
    rw [e]; exact blkLE_4_ok))))

/-- **The 500 midpoint terms at `t = 0`.** -/
def datLV0 : List PV := blkLV0_0 ++ blkLV0_1 ++ blkLV0_2 ++ blkLV0_3 ++ blkLV0_4

set_option maxRecDepth 100000 in
theorem datLV0_len : datLV0.length = 500 := by decide

set_option maxRecDepth 100000 in
theorem datLV0_sum : sumV1 datLV0 = 47187571899334517896 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem datLV0_ok : runV lb0 datLV0 0 = true :=
  runV_append lb0 blkLV0_0 _ 0 blkLV0_0_ok (by
    have e : 0 + blkLV0_0.length = 100 := by decide
    rw [e]; exact runV_append lb0 blkLV0_1 _ 100 blkLV0_1_ok (by
    have e : 100 + blkLV0_1.length = 200 := by decide
    rw [e]; exact runV_append lb0 blkLV0_2 _ 200 blkLV0_2_ok (by
    have e : 200 + blkLV0_2.length = 300 := by decide
    rw [e]; exact runV_append lb0 blkLV0_3 _ 300 blkLV0_3_ok (by
    have e : 300 + blkLV0_3.length = 400 := by decide
    rw [e]; exact blkLV0_4_ok))))

/-- **`Λ(¼ + it/2, χ₅)` at `t = 0`**, within `2E`. -/
theorem lam5V0 :
    R.Le (R.ofQ (qS (47187571899334517896) + qS (47187571899334517896) + -((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV)))))
        (RLam 4 chi5v chi5_bd (R.ofQ (lb0 + lb0))) ∧
      R.Le (RLam 4 chi5v chi5_bd (R.ofQ (lb0 + lb0)))
        (R.ofQ (qS (47187571899334517896) + qS (47187571899334517896) + ((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV))))) := by
  have h := rlam_val (b := lb0) (by decide) datLE datLE_ok datLE_len datLV0 datLV0_ok datLV0_len
  rw [datLE_sum, datLV0_sum] at h
  exact h

/-- **The 500 midpoint terms at `t = 8`.** -/
def datLV1 : List PV := blkLV1_0 ++ blkLV1_1 ++ blkLV1_2 ++ blkLV1_3 ++ blkLV1_4

set_option maxRecDepth 100000 in
theorem datLV1_len : datLV1.length = 500 := by decide

set_option maxRecDepth 100000 in
theorem datLV1_sum : sumV1 datLV1 = -298953239456374255 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem datLV1_ok : runV lb1 datLV1 0 = true :=
  runV_append lb1 blkLV1_0 _ 0 blkLV1_0_ok (by
    have e : 0 + blkLV1_0.length = 100 := by decide
    rw [e]; exact runV_append lb1 blkLV1_1 _ 100 blkLV1_1_ok (by
    have e : 100 + blkLV1_1.length = 200 := by decide
    rw [e]; exact runV_append lb1 blkLV1_2 _ 200 blkLV1_2_ok (by
    have e : 200 + blkLV1_2.length = 300 := by decide
    rw [e]; exact runV_append lb1 blkLV1_3 _ 300 blkLV1_3_ok (by
    have e : 300 + blkLV1_3.length = 400 := by decide
    rw [e]; exact blkLV1_4_ok))))

/-- **`Λ(¼ + it/2, χ₅)` at `t = 8`**, within `2E`. -/
theorem lam5V1 :
    R.Le (R.ofQ (qS (-298953239456374255) + qS (-298953239456374255) + -((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV)))))
        (RLam 4 chi5v chi5_bd (R.ofQ (lb1 + lb1))) ∧
      R.Le (RLam 4 chi5v chi5_bd (R.ofQ (lb1 + lb1)))
        (R.ofQ (qS (-298953239456374255) + qS (-298953239456374255) + ((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV))))) := by
  have h := rlam_val (b := lb1) (by decide) datLE datLE_ok datLE_len datLV1 datLV1_ok datLV1_len
  rw [datLE_sum, datLV1_sum] at h
  exact h

/-- **The 500 midpoint terms at `t = 21/2`.** -/
def datLV2 : List PV := blkLV2_0 ++ blkLV2_1 ++ blkLV2_2 ++ blkLV2_3 ++ blkLV2_4

set_option maxRecDepth 100000 in
theorem datLV2_len : datLV2.length = 500 := by decide

set_option maxRecDepth 100000 in
theorem datLV2_sum : sumV1 datLV2 = 22152567504913008 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem datLV2_ok : runV lb2 datLV2 0 = true :=
  runV_append lb2 blkLV2_0 _ 0 blkLV2_0_ok (by
    have e : 0 + blkLV2_0.length = 100 := by decide
    rw [e]; exact runV_append lb2 blkLV2_1 _ 100 blkLV2_1_ok (by
    have e : 100 + blkLV2_1.length = 200 := by decide
    rw [e]; exact runV_append lb2 blkLV2_2 _ 200 blkLV2_2_ok (by
    have e : 200 + blkLV2_2.length = 300 := by decide
    rw [e]; exact runV_append lb2 blkLV2_3 _ 300 blkLV2_3_ok (by
    have e : 300 + blkLV2_3.length = 400 := by decide
    rw [e]; exact blkLV2_4_ok))))

/-- **`Λ(¼ + it/2, χ₅)` at `t = 21/2`**, within `2E`. -/
theorem lam5V2 :
    R.Le (R.ofQ (qS (22152567504913008) + qS (22152567504913008) + -((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV)))))
        (RLam 4 chi5v chi5_bd (R.ofQ (lb2 + lb2))) ∧
      R.Le (RLam 4 chi5v chi5_bd (R.ofQ (lb2 + lb2)))
        (R.ofQ (qS (22152567504913008) + qS (22152567504913008) + ((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV))))) := by
  have h := rlam_val (b := lb2) (by decide) datLE datLE_ok datLE_len datLV2 datLV2_ok datLV2_len
  rw [datLE_sum, datLV2_sum] at h
  exact h

/-- **The 500 midpoint terms at `t = 13`.** -/
def datLV3 : List PV := blkLV3_0 ++ blkLV3_1 ++ blkLV3_2 ++ blkLV3_3 ++ blkLV3_4

set_option maxRecDepth 100000 in
theorem datLV3_len : datLV3.length = 500 := by decide

set_option maxRecDepth 100000 in
theorem datLV3_sum : sumV1 datLV3 = -9041960349308706 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem datLV3_ok : runV lb3 datLV3 0 = true :=
  runV_append lb3 blkLV3_0 _ 0 blkLV3_0_ok (by
    have e : 0 + blkLV3_0.length = 100 := by decide
    rw [e]; exact runV_append lb3 blkLV3_1 _ 100 blkLV3_1_ok (by
    have e : 100 + blkLV3_1.length = 200 := by decide
    rw [e]; exact runV_append lb3 blkLV3_2 _ 200 blkLV3_2_ok (by
    have e : 200 + blkLV3_2.length = 300 := by decide
    rw [e]; exact runV_append lb3 blkLV3_3 _ 300 blkLV3_3_ok (by
    have e : 300 + blkLV3_3.length = 400 := by decide
    rw [e]; exact blkLV3_4_ok))))

/-- **`Λ(¼ + it/2, χ₅)` at `t = 13`**, within `2E`. -/
theorem lam5V3 :
    R.Le (R.ofQ (qS (-9041960349308706) + qS (-9041960349308706) + -((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV)))))
        (RLam 4 chi5v chi5_bd (R.ofQ (lb3 + lb3))) ∧
      R.Le (RLam 4 chi5v chi5_bd (R.ofQ (lb3 + lb3)))
        (R.ofQ (qS (-9041960349308706) + qS (-9041960349308706) + ((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV))))) := by
  have h := rlam_val (b := lb3) (by decide) datLE datLE_ok datLE_len datLV3 datLV3_ok datLV3_len
  rw [datLE_sum, datLV3_sum] at h
  exact h

/-- **The 500 midpoint terms at `t = 33/2`.** -/
def datLV4 : List PV := blkLV4_0 ++ blkLV4_1 ++ blkLV4_2 ++ blkLV4_3 ++ blkLV4_4

set_option maxRecDepth 100000 in
theorem datLV4_len : datLV4.length = 500 := by decide

set_option maxRecDepth 100000 in
theorem datLV4_sum : sumV1 datLV4 = 132220091619691 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem datLV4_ok : runV lb4 datLV4 0 = true :=
  runV_append lb4 blkLV4_0 _ 0 blkLV4_0_ok (by
    have e : 0 + blkLV4_0.length = 100 := by decide
    rw [e]; exact runV_append lb4 blkLV4_1 _ 100 blkLV4_1_ok (by
    have e : 100 + blkLV4_1.length = 200 := by decide
    rw [e]; exact runV_append lb4 blkLV4_2 _ 200 blkLV4_2_ok (by
    have e : 200 + blkLV4_2.length = 300 := by decide
    rw [e]; exact runV_append lb4 blkLV4_3 _ 300 blkLV4_3_ok (by
    have e : 300 + blkLV4_3.length = 400 := by decide
    rw [e]; exact blkLV4_4_ok))))

/-- **`Λ(¼ + it/2, χ₅)` at `t = 33/2`**, within `2E`. -/
theorem lam5V4 :
    R.Le (R.ofQ (qS (132220091619691) + qS (132220091619691) + -((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV)))))
        (RLam 4 chi5v chi5_bd (R.ofQ (lb4 + lb4))) ∧
      R.Le (RLam 4 chi5v chi5_bd (R.ofQ (lb4 + lb4)))
        (R.ofQ (qS (132220091619691) + qS (132220091619691) + ((EtrL + (qS 18474970778119 + mq 500 * sV)) + (EtrL + (qS 18474970778119 + mq 500 * sV))))) := by
  have h := rlam_val (b := lb4) (by decide) datLE datLE_ok datLE_len datLV4 datLV4_ok datLV4_len
  rw [datLE_sum, datLV4_sum] at h
  exact h

theorem lam5S0 : R.Le (R.ofQ 0) (RLam 4 chi5v chi5_bd (R.ofQ (lb0 + lb0))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) lam5V0.1

theorem lam5S1 : R.Le (RLam 4 chi5v chi5_bd (R.ofQ (lb1 + lb1))) (R.ofQ 0) :=
  R.le_trans lam5V1.2 (R.ofQ_le (by decide +kernel))

theorem lam5S2 : R.Le (R.ofQ 0) (RLam 4 chi5v chi5_bd (R.ofQ (lb2 + lb2))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) lam5V2.1

theorem lam5S3 : R.Le (RLam 4 chi5v chi5_bd (R.ofQ (lb3 + lb3))) (R.ofQ 0) :=
  R.le_trans lam5V3.2 (R.ofQ_le (by decide +kernel))

theorem lam5S4 : R.Le (R.ofQ 0) (RLam 4 chi5v chi5_bd (R.ofQ (lb4 + lb4))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) lam5V4.1

/-- A point where `Λ(¼ + it/2, χ₅)` is certified non-zero: `Λ(1/4) ≥ 1/2`. -/
def lam5St : LStart (RLam 4 chi5v chi5_bd) where
  p := lb0 + lb0
  K := 1
  hK := R.le_trans (R.le_trans (R.ofQ_le (by decide +kernel)) lam5V0.1) (R.le_abs_self' _)

/-- **A zero of `Λ(s, χ₅)` on the critical line between consecutive sample points.** -/
abbrev LZ5 (a b : Q) : Prop :=
  ∃ γ : R, R.Le (R.ofQ a) γ ∧ R.Le γ (R.ofQ b) ∧ Eqv (LamE 4 chi5v chi5_bd (wLine γ)) (ofR (R.ofQ 0))

theorem lam5Z0 : LZ5 (lb0 + lb0) (lb1 + lb1) :=
  have z := lam_sgn_zero 4 chi5v chi5_bd eps_one_chi5' lam5St true (lb0 + lb0) (lb1 + lb1)
    (by decide) ⟨lam5S0, lam5S1⟩
  ⟨_, z.2.2.1, z.2.2.2, z.2.1⟩

theorem lam5Z1 : LZ5 (lb1 + lb1) (lb2 + lb2) :=
  have z := lam_sgn_zero 4 chi5v chi5_bd eps_one_chi5' lam5St false (lb1 + lb1) (lb2 + lb2)
    (by decide) ⟨lam5S1, lam5S2⟩
  ⟨_, z.2.2.1, z.2.2.2, z.2.1⟩

theorem lam5Z2 : LZ5 (lb2 + lb2) (lb3 + lb3) :=
  have z := lam_sgn_zero 4 chi5v chi5_bd eps_one_chi5' lam5St true (lb2 + lb2) (lb3 + lb3)
    (by decide) ⟨lam5S2, lam5S3⟩
  ⟨_, z.2.2.1, z.2.2.2, z.2.1⟩

theorem lam5Z3 : LZ5 (lb3 + lb3) (lb4 + lb4) :=
  have z := lam_sgn_zero 4 chi5v chi5_bd eps_one_chi5' lam5St false (lb3 + lb3) (lb4 + lb4)
    (by decide) ⟨lam5S3, lam5S4⟩
  ⟨_, z.2.2.1, z.2.2.2, z.2.1⟩

/-- **Four zeros of `L(s, χ₅)` on the critical line**: `Λ(¼ + iγ/2, χ₅) = 0` with `γ` in `[0, 8]`, `[8, 21/2]`,
`[21/2, 13]` and `[13, 33/2]`. -/
theorem lam5_zeros : LZ5 (lb0 + lb0) (lb1 + lb1) ∧ LZ5 (lb1 + lb1) (lb2 + lb2) ∧ LZ5 (lb2 + lb2) (lb3 + lb3) ∧
    LZ5 (lb3 + lb3) (lb4 + lb4) :=
  ⟨lam5Z0, lam5Z1, lam5Z2, lam5Z3⟩

end Cx

end TDLean.Constructive
