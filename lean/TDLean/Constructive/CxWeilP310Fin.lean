/-
  TDLean.Constructive.CxWeilP310Fin -- **W978: Weil positivity for every piecewise-linear test function supported in
  `[−3/10, 3/10]`** (move 11, rung `a = 3/10`, generation 3 with the slope checker).

  **`Cx.weil_pos_P310`**: for every `f ∈ PWL (3/10)` with sorted knots, `1/1000·∫_ℝ |f̂|² ≤ 2·Re W(f ∗ f̃)`;
  **`Cx.weil_nonneg_P310`**: `Re W(f ∗ f̃) ≥ 0`; **`Cx.wcutX_310`**: `WCutX (3/10)`, i.e. `a*_cert ≥ 3/10` in the cut
  with three certificate generations (`Cx.WCutX`, W966). The certificate `Cx.p310C` (`Cx.PsCert`: 4 exponential atoms,
  29 oscillatory pairs) has 227 blocks, 1694 chunks, 1694 intervals; **`Cx.p310_chk`**: `psCertChk (3/10) p310C = true`, glued
  (`Cx.ps_chunks_cons`, `Cx.ps_chkB_mk`, `Cx.ps_chkC_cons`) from the kernel-checked block and chunk theorems in
  CxWeilP310B1–CxWeilP310B10. Unconditional; a proved instance of the positivity RH predicts. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilP310B1
import TDLean.Constructive.CxWeilP310B2
import TDLean.Constructive.CxWeilP310B3
import TDLean.Constructive.CxWeilP310B4
import TDLean.Constructive.CxWeilP310B5
import TDLean.Constructive.CxWeilP310B6
import TDLean.Constructive.CxWeilP310B7
import TDLean.Constructive.CxWeilP310B8
import TDLean.Constructive.CxWeilP310B9
import TDLean.Constructive.CxWeilP310B10
import TDLean.Constructive.CxWeilCutX

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

theorem p310u0_8 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨1, 16, by decide⟩ : Q) p310s0_8 = true := rfl
theorem p310u0_7 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨7, 128, by decide⟩ : Q) p310s0_7 = true := ps_chunks_cons p310c0_7 p310u0_8
theorem p310u0_6 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨3, 64, by decide⟩ : Q) p310s0_6 = true := ps_chunks_cons p310c0_6 p310u0_7
theorem p310u0_5 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨5, 128, by decide⟩ : Q) p310s0_5 = true := ps_chunks_cons p310c0_5 p310u0_6
theorem p310u0_4 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨1, 32, by decide⟩ : Q) p310s0_4 = true := ps_chunks_cons p310c0_4 p310u0_5
theorem p310u0_3 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨3, 128, by decide⟩ : Q) p310s0_3 = true := ps_chunks_cons p310c0_3 p310u0_4
theorem p310u0_2 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨1, 64, by decide⟩ : Q) p310s0_2 = true := ps_chunks_cons p310c0_2 p310u0_3
theorem p310u0_1 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (⟨1, 128, by decide⟩ : Q) p310s0_1 = true := ps_chunks_cons p310c0_1 p310u0_2
theorem p310u0_0 : psChunks p310D p310G p310Y p310k0 (0 : Q) 1048575 (0 : Q) p310s0_0 = true := ps_chunks_cons p310c0_0 p310u0_1
theorem p310v0 : psChkB p310D p310G p310Y 1048575 (0 : Q) p310k0 = true := ps_chkB_mk p310o0 p310u0_0

theorem p310u1_16 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨3, 16, by decide⟩ : Q) p310s1_16 = true := rfl
theorem p310u1_15 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨23, 128, by decide⟩ : Q) p310s1_15 = true := ps_chunks_cons p310c1_15 p310u1_16
theorem p310u1_14 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨11, 64, by decide⟩ : Q) p310s1_14 = true := ps_chunks_cons p310c1_14 p310u1_15
theorem p310u1_13 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨21, 128, by decide⟩ : Q) p310s1_13 = true := ps_chunks_cons p310c1_13 p310u1_14
theorem p310u1_12 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨5, 32, by decide⟩ : Q) p310s1_12 = true := ps_chunks_cons p310c1_12 p310u1_13
theorem p310u1_11 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨19, 128, by decide⟩ : Q) p310s1_11 = true := ps_chunks_cons p310c1_11 p310u1_12
theorem p310u1_10 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨9, 64, by decide⟩ : Q) p310s1_10 = true := ps_chunks_cons p310c1_10 p310u1_11
theorem p310u1_9 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨17, 128, by decide⟩ : Q) p310s1_9 = true := ps_chunks_cons p310c1_9 p310u1_10
theorem p310u1_8 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨1, 8, by decide⟩ : Q) p310s1_8 = true := ps_chunks_cons p310c1_8 p310u1_9
theorem p310u1_7 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨15, 128, by decide⟩ : Q) p310s1_7 = true := ps_chunks_cons p310c1_7 p310u1_8
theorem p310u1_6 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨7, 64, by decide⟩ : Q) p310s1_6 = true := ps_chunks_cons p310c1_6 p310u1_7
theorem p310u1_5 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨13, 128, by decide⟩ : Q) p310s1_5 = true := ps_chunks_cons p310c1_5 p310u1_6
theorem p310u1_4 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨3, 32, by decide⟩ : Q) p310s1_4 = true := ps_chunks_cons p310c1_4 p310u1_5
theorem p310u1_3 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨11, 128, by decide⟩ : Q) p310s1_3 = true := ps_chunks_cons p310c1_3 p310u1_4
theorem p310u1_2 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨5, 64, by decide⟩ : Q) p310s1_2 = true := ps_chunks_cons p310c1_2 p310u1_3
theorem p310u1_1 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨9, 128, by decide⟩ : Q) p310s1_1 = true := ps_chunks_cons p310c1_1 p310u1_2
theorem p310u1_0 : psChunks p310D p310G p310Y p310k1 (⟨1, 16, by decide⟩ : Q) 1048575 (⟨1, 16, by decide⟩ : Q) p310s1_0 = true := ps_chunks_cons p310c1_0 p310u1_1
theorem p310v1 : psChkB p310D p310G p310Y 1048575 (⟨1, 16, by decide⟩ : Q) p310k1 = true := ps_chkB_mk p310o1 p310u1_0

theorem p310u2_30 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨27, 64, by decide⟩ : Q) p310s2_30 = true := rfl
theorem p310u2_29 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨53, 128, by decide⟩ : Q) p310s2_29 = true := ps_chunks_cons p310c2_29 p310u2_30
theorem p310u2_28 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨13, 32, by decide⟩ : Q) p310s2_28 = true := ps_chunks_cons p310c2_28 p310u2_29
theorem p310u2_27 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨51, 128, by decide⟩ : Q) p310s2_27 = true := ps_chunks_cons p310c2_27 p310u2_28
theorem p310u2_26 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨25, 64, by decide⟩ : Q) p310s2_26 = true := ps_chunks_cons p310c2_26 p310u2_27
theorem p310u2_25 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨49, 128, by decide⟩ : Q) p310s2_25 = true := ps_chunks_cons p310c2_25 p310u2_26
theorem p310u2_24 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨3, 8, by decide⟩ : Q) p310s2_24 = true := ps_chunks_cons p310c2_24 p310u2_25
theorem p310u2_23 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨47, 128, by decide⟩ : Q) p310s2_23 = true := ps_chunks_cons p310c2_23 p310u2_24
theorem p310u2_22 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨23, 64, by decide⟩ : Q) p310s2_22 = true := ps_chunks_cons p310c2_22 p310u2_23
theorem p310u2_21 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨45, 128, by decide⟩ : Q) p310s2_21 = true := ps_chunks_cons p310c2_21 p310u2_22
theorem p310u2_20 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨11, 32, by decide⟩ : Q) p310s2_20 = true := ps_chunks_cons p310c2_20 p310u2_21
theorem p310u2_19 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨43, 128, by decide⟩ : Q) p310s2_19 = true := ps_chunks_cons p310c2_19 p310u2_20
theorem p310u2_18 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨21, 64, by decide⟩ : Q) p310s2_18 = true := ps_chunks_cons p310c2_18 p310u2_19
theorem p310u2_17 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨41, 128, by decide⟩ : Q) p310s2_17 = true := ps_chunks_cons p310c2_17 p310u2_18
theorem p310u2_16 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨5, 16, by decide⟩ : Q) p310s2_16 = true := ps_chunks_cons p310c2_16 p310u2_17
theorem p310u2_15 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨39, 128, by decide⟩ : Q) p310s2_15 = true := ps_chunks_cons p310c2_15 p310u2_16
theorem p310u2_14 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨19, 64, by decide⟩ : Q) p310s2_14 = true := ps_chunks_cons p310c2_14 p310u2_15
theorem p310u2_13 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨37, 128, by decide⟩ : Q) p310s2_13 = true := ps_chunks_cons p310c2_13 p310u2_14
theorem p310u2_12 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨9, 32, by decide⟩ : Q) p310s2_12 = true := ps_chunks_cons p310c2_12 p310u2_13
theorem p310u2_11 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨35, 128, by decide⟩ : Q) p310s2_11 = true := ps_chunks_cons p310c2_11 p310u2_12
theorem p310u2_10 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨17, 64, by decide⟩ : Q) p310s2_10 = true := ps_chunks_cons p310c2_10 p310u2_11
theorem p310u2_9 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨33, 128, by decide⟩ : Q) p310s2_9 = true := ps_chunks_cons p310c2_9 p310u2_10
theorem p310u2_8 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨1, 4, by decide⟩ : Q) p310s2_8 = true := ps_chunks_cons p310c2_8 p310u2_9
theorem p310u2_7 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨31, 128, by decide⟩ : Q) p310s2_7 = true := ps_chunks_cons p310c2_7 p310u2_8
theorem p310u2_6 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨15, 64, by decide⟩ : Q) p310s2_6 = true := ps_chunks_cons p310c2_6 p310u2_7
theorem p310u2_5 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨29, 128, by decide⟩ : Q) p310s2_5 = true := ps_chunks_cons p310c2_5 p310u2_6
theorem p310u2_4 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨7, 32, by decide⟩ : Q) p310s2_4 = true := ps_chunks_cons p310c2_4 p310u2_5
theorem p310u2_3 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨27, 128, by decide⟩ : Q) p310s2_3 = true := ps_chunks_cons p310c2_3 p310u2_4
theorem p310u2_2 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨13, 64, by decide⟩ : Q) p310s2_2 = true := ps_chunks_cons p310c2_2 p310u2_3
theorem p310u2_1 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨25, 128, by decide⟩ : Q) p310s2_1 = true := ps_chunks_cons p310c2_1 p310u2_2
theorem p310u2_0 : psChunks p310D p310G p310Y p310k2 (⟨3, 16, by decide⟩ : Q) 1048575 (⟨3, 16, by decide⟩ : Q) p310s2_0 = true := ps_chunks_cons p310c2_0 p310u2_1
theorem p310v2 : psChkB p310D p310G p310Y 1048575 (⟨3, 16, by decide⟩ : Q) p310k2 = true := ps_chkB_mk p310o2 p310u2_0

theorem p310u3_30 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨21, 32, by decide⟩ : Q) p310s3_30 = true := rfl
theorem p310u3_29 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨83, 128, by decide⟩ : Q) p310s3_29 = true := ps_chunks_cons p310c3_29 p310u3_30
theorem p310u3_28 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨41, 64, by decide⟩ : Q) p310s3_28 = true := ps_chunks_cons p310c3_28 p310u3_29
theorem p310u3_27 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨81, 128, by decide⟩ : Q) p310s3_27 = true := ps_chunks_cons p310c3_27 p310u3_28
theorem p310u3_26 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨5, 8, by decide⟩ : Q) p310s3_26 = true := ps_chunks_cons p310c3_26 p310u3_27
theorem p310u3_25 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨79, 128, by decide⟩ : Q) p310s3_25 = true := ps_chunks_cons p310c3_25 p310u3_26
theorem p310u3_24 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨39, 64, by decide⟩ : Q) p310s3_24 = true := ps_chunks_cons p310c3_24 p310u3_25
theorem p310u3_23 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨77, 128, by decide⟩ : Q) p310s3_23 = true := ps_chunks_cons p310c3_23 p310u3_24
theorem p310u3_22 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨19, 32, by decide⟩ : Q) p310s3_22 = true := ps_chunks_cons p310c3_22 p310u3_23
theorem p310u3_21 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨75, 128, by decide⟩ : Q) p310s3_21 = true := ps_chunks_cons p310c3_21 p310u3_22
theorem p310u3_20 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨37, 64, by decide⟩ : Q) p310s3_20 = true := ps_chunks_cons p310c3_20 p310u3_21
theorem p310u3_19 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨73, 128, by decide⟩ : Q) p310s3_19 = true := ps_chunks_cons p310c3_19 p310u3_20
theorem p310u3_18 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨9, 16, by decide⟩ : Q) p310s3_18 = true := ps_chunks_cons p310c3_18 p310u3_19
theorem p310u3_17 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨71, 128, by decide⟩ : Q) p310s3_17 = true := ps_chunks_cons p310c3_17 p310u3_18
theorem p310u3_16 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨35, 64, by decide⟩ : Q) p310s3_16 = true := ps_chunks_cons p310c3_16 p310u3_17
theorem p310u3_15 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨69, 128, by decide⟩ : Q) p310s3_15 = true := ps_chunks_cons p310c3_15 p310u3_16
theorem p310u3_14 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨17, 32, by decide⟩ : Q) p310s3_14 = true := ps_chunks_cons p310c3_14 p310u3_15
theorem p310u3_13 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨67, 128, by decide⟩ : Q) p310s3_13 = true := ps_chunks_cons p310c3_13 p310u3_14
theorem p310u3_12 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨33, 64, by decide⟩ : Q) p310s3_12 = true := ps_chunks_cons p310c3_12 p310u3_13
theorem p310u3_11 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨65, 128, by decide⟩ : Q) p310s3_11 = true := ps_chunks_cons p310c3_11 p310u3_12
theorem p310u3_10 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨1, 2, by decide⟩ : Q) p310s3_10 = true := ps_chunks_cons p310c3_10 p310u3_11
theorem p310u3_9 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨63, 128, by decide⟩ : Q) p310s3_9 = true := ps_chunks_cons p310c3_9 p310u3_10
theorem p310u3_8 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨31, 64, by decide⟩ : Q) p310s3_8 = true := ps_chunks_cons p310c3_8 p310u3_9
theorem p310u3_7 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨61, 128, by decide⟩ : Q) p310s3_7 = true := ps_chunks_cons p310c3_7 p310u3_8
theorem p310u3_6 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨15, 32, by decide⟩ : Q) p310s3_6 = true := ps_chunks_cons p310c3_6 p310u3_7
theorem p310u3_5 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨59, 128, by decide⟩ : Q) p310s3_5 = true := ps_chunks_cons p310c3_5 p310u3_6
theorem p310u3_4 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨29, 64, by decide⟩ : Q) p310s3_4 = true := ps_chunks_cons p310c3_4 p310u3_5
theorem p310u3_3 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨57, 128, by decide⟩ : Q) p310s3_3 = true := ps_chunks_cons p310c3_3 p310u3_4
theorem p310u3_2 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨7, 16, by decide⟩ : Q) p310s3_2 = true := ps_chunks_cons p310c3_2 p310u3_3
theorem p310u3_1 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨55, 128, by decide⟩ : Q) p310s3_1 = true := ps_chunks_cons p310c3_1 p310u3_2
theorem p310u3_0 : psChunks p310D p310G p310Y p310k3 (⟨27, 64, by decide⟩ : Q) 1048575 (⟨27, 64, by decide⟩ : Q) p310s3_0 = true := ps_chunks_cons p310c3_0 p310u3_1
theorem p310v3 : psChkB p310D p310G p310Y 1048575 (⟨27, 64, by decide⟩ : Q) p310k3 = true := ps_chkB_mk p310o3 p310u3_0

theorem p310u4_30 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨57, 64, by decide⟩ : Q) p310s4_30 = true := rfl
theorem p310u4_29 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨113, 128, by decide⟩ : Q) p310s4_29 = true := ps_chunks_cons p310c4_29 p310u4_30
theorem p310u4_28 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨7, 8, by decide⟩ : Q) p310s4_28 = true := ps_chunks_cons p310c4_28 p310u4_29
theorem p310u4_27 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨111, 128, by decide⟩ : Q) p310s4_27 = true := ps_chunks_cons p310c4_27 p310u4_28
theorem p310u4_26 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨55, 64, by decide⟩ : Q) p310s4_26 = true := ps_chunks_cons p310c4_26 p310u4_27
theorem p310u4_25 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨109, 128, by decide⟩ : Q) p310s4_25 = true := ps_chunks_cons p310c4_25 p310u4_26
theorem p310u4_24 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨27, 32, by decide⟩ : Q) p310s4_24 = true := ps_chunks_cons p310c4_24 p310u4_25
theorem p310u4_23 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨107, 128, by decide⟩ : Q) p310s4_23 = true := ps_chunks_cons p310c4_23 p310u4_24
theorem p310u4_22 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨53, 64, by decide⟩ : Q) p310s4_22 = true := ps_chunks_cons p310c4_22 p310u4_23
theorem p310u4_21 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨105, 128, by decide⟩ : Q) p310s4_21 = true := ps_chunks_cons p310c4_21 p310u4_22
theorem p310u4_20 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨13, 16, by decide⟩ : Q) p310s4_20 = true := ps_chunks_cons p310c4_20 p310u4_21
theorem p310u4_19 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨103, 128, by decide⟩ : Q) p310s4_19 = true := ps_chunks_cons p310c4_19 p310u4_20
theorem p310u4_18 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨51, 64, by decide⟩ : Q) p310s4_18 = true := ps_chunks_cons p310c4_18 p310u4_19
theorem p310u4_17 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨101, 128, by decide⟩ : Q) p310s4_17 = true := ps_chunks_cons p310c4_17 p310u4_18
theorem p310u4_16 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨25, 32, by decide⟩ : Q) p310s4_16 = true := ps_chunks_cons p310c4_16 p310u4_17
theorem p310u4_15 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨99, 128, by decide⟩ : Q) p310s4_15 = true := ps_chunks_cons p310c4_15 p310u4_16
theorem p310u4_14 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨49, 64, by decide⟩ : Q) p310s4_14 = true := ps_chunks_cons p310c4_14 p310u4_15
theorem p310u4_13 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨97, 128, by decide⟩ : Q) p310s4_13 = true := ps_chunks_cons p310c4_13 p310u4_14
theorem p310u4_12 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨3, 4, by decide⟩ : Q) p310s4_12 = true := ps_chunks_cons p310c4_12 p310u4_13
theorem p310u4_11 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨95, 128, by decide⟩ : Q) p310s4_11 = true := ps_chunks_cons p310c4_11 p310u4_12
theorem p310u4_10 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨47, 64, by decide⟩ : Q) p310s4_10 = true := ps_chunks_cons p310c4_10 p310u4_11
theorem p310u4_9 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨93, 128, by decide⟩ : Q) p310s4_9 = true := ps_chunks_cons p310c4_9 p310u4_10
theorem p310u4_8 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨23, 32, by decide⟩ : Q) p310s4_8 = true := ps_chunks_cons p310c4_8 p310u4_9
theorem p310u4_7 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨91, 128, by decide⟩ : Q) p310s4_7 = true := ps_chunks_cons p310c4_7 p310u4_8
theorem p310u4_6 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨45, 64, by decide⟩ : Q) p310s4_6 = true := ps_chunks_cons p310c4_6 p310u4_7
theorem p310u4_5 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨89, 128, by decide⟩ : Q) p310s4_5 = true := ps_chunks_cons p310c4_5 p310u4_6
theorem p310u4_4 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨11, 16, by decide⟩ : Q) p310s4_4 = true := ps_chunks_cons p310c4_4 p310u4_5
theorem p310u4_3 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨87, 128, by decide⟩ : Q) p310s4_3 = true := ps_chunks_cons p310c4_3 p310u4_4
theorem p310u4_2 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨43, 64, by decide⟩ : Q) p310s4_2 = true := ps_chunks_cons p310c4_2 p310u4_3
theorem p310u4_1 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨85, 128, by decide⟩ : Q) p310s4_1 = true := ps_chunks_cons p310c4_1 p310u4_2
theorem p310u4_0 : psChunks p310D p310G p310Y p310k4 (⟨21, 32, by decide⟩ : Q) 1048575 (⟨21, 32, by decide⟩ : Q) p310s4_0 = true := ps_chunks_cons p310c4_0 p310u4_1
theorem p310v4 : psChkB p310D p310G p310Y 1048575 (⟨21, 32, by decide⟩ : Q) p310k4 = true := ps_chkB_mk p310o4 p310u4_0

theorem p310u5_30 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨5, 4, by decide⟩ : Q) p310s5_30 = true := rfl
theorem p310u5_29 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨79, 64, by decide⟩ : Q) p310s5_29 = true := ps_chunks_cons p310c5_29 p310u5_30
theorem p310u5_28 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨39, 32, by decide⟩ : Q) p310s5_28 = true := ps_chunks_cons p310c5_28 p310u5_29
theorem p310u5_27 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨77, 64, by decide⟩ : Q) p310s5_27 = true := ps_chunks_cons p310c5_27 p310u5_28
theorem p310u5_26 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨19, 16, by decide⟩ : Q) p310s5_26 = true := ps_chunks_cons p310c5_26 p310u5_27
theorem p310u5_25 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨75, 64, by decide⟩ : Q) p310s5_25 = true := ps_chunks_cons p310c5_25 p310u5_26
theorem p310u5_24 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨37, 32, by decide⟩ : Q) p310s5_24 = true := ps_chunks_cons p310c5_24 p310u5_25
theorem p310u5_23 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨73, 64, by decide⟩ : Q) p310s5_23 = true := ps_chunks_cons p310c5_23 p310u5_24
theorem p310u5_22 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨9, 8, by decide⟩ : Q) p310s5_22 = true := ps_chunks_cons p310c5_22 p310u5_23
theorem p310u5_21 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨71, 64, by decide⟩ : Q) p310s5_21 = true := ps_chunks_cons p310c5_21 p310u5_22
theorem p310u5_20 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨35, 32, by decide⟩ : Q) p310s5_20 = true := ps_chunks_cons p310c5_20 p310u5_21
theorem p310u5_19 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨69, 64, by decide⟩ : Q) p310s5_19 = true := ps_chunks_cons p310c5_19 p310u5_20
theorem p310u5_18 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨17, 16, by decide⟩ : Q) p310s5_18 = true := ps_chunks_cons p310c5_18 p310u5_19
theorem p310u5_17 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨67, 64, by decide⟩ : Q) p310s5_17 = true := ps_chunks_cons p310c5_17 p310u5_18
theorem p310u5_16 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨33, 32, by decide⟩ : Q) p310s5_16 = true := ps_chunks_cons p310c5_16 p310u5_17
theorem p310u5_15 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨65, 64, by decide⟩ : Q) p310s5_15 = true := ps_chunks_cons p310c5_15 p310u5_16
theorem p310u5_14 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨1, 1, by decide⟩ : Q) p310s5_14 = true := ps_chunks_cons p310c5_14 p310u5_15
theorem p310u5_13 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨127, 128, by decide⟩ : Q) p310s5_13 = true := ps_chunks_cons p310c5_13 p310u5_14
theorem p310u5_12 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨63, 64, by decide⟩ : Q) p310s5_12 = true := ps_chunks_cons p310c5_12 p310u5_13
theorem p310u5_11 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨125, 128, by decide⟩ : Q) p310s5_11 = true := ps_chunks_cons p310c5_11 p310u5_12
theorem p310u5_10 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨31, 32, by decide⟩ : Q) p310s5_10 = true := ps_chunks_cons p310c5_10 p310u5_11
theorem p310u5_9 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨123, 128, by decide⟩ : Q) p310s5_9 = true := ps_chunks_cons p310c5_9 p310u5_10
theorem p310u5_8 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨61, 64, by decide⟩ : Q) p310s5_8 = true := ps_chunks_cons p310c5_8 p310u5_9
theorem p310u5_7 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨121, 128, by decide⟩ : Q) p310s5_7 = true := ps_chunks_cons p310c5_7 p310u5_8
theorem p310u5_6 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨15, 16, by decide⟩ : Q) p310s5_6 = true := ps_chunks_cons p310c5_6 p310u5_7
theorem p310u5_5 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨119, 128, by decide⟩ : Q) p310s5_5 = true := ps_chunks_cons p310c5_5 p310u5_6
theorem p310u5_4 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨59, 64, by decide⟩ : Q) p310s5_4 = true := ps_chunks_cons p310c5_4 p310u5_5
theorem p310u5_3 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨117, 128, by decide⟩ : Q) p310s5_3 = true := ps_chunks_cons p310c5_3 p310u5_4
theorem p310u5_2 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨29, 32, by decide⟩ : Q) p310s5_2 = true := ps_chunks_cons p310c5_2 p310u5_3
theorem p310u5_1 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨115, 128, by decide⟩ : Q) p310s5_1 = true := ps_chunks_cons p310c5_1 p310u5_2
theorem p310u5_0 : psChunks p310D p310G p310Y p310k5 (⟨57, 64, by decide⟩ : Q) 1048575 (⟨57, 64, by decide⟩ : Q) p310s5_0 = true := ps_chunks_cons p310c5_0 p310u5_1
theorem p310v5 : psChkB p310D p310G p310Y 1048575 (⟨57, 64, by decide⟩ : Q) p310k5 = true := ps_chkB_mk p310o5 p310u5_0

theorem p310u6_30 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨55, 32, by decide⟩ : Q) p310s6_30 = true := rfl
theorem p310u6_29 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨109, 64, by decide⟩ : Q) p310s6_29 = true := ps_chunks_cons p310c6_29 p310u6_30
theorem p310u6_28 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨27, 16, by decide⟩ : Q) p310s6_28 = true := ps_chunks_cons p310c6_28 p310u6_29
theorem p310u6_27 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨107, 64, by decide⟩ : Q) p310s6_27 = true := ps_chunks_cons p310c6_27 p310u6_28
theorem p310u6_26 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨53, 32, by decide⟩ : Q) p310s6_26 = true := ps_chunks_cons p310c6_26 p310u6_27
theorem p310u6_25 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨105, 64, by decide⟩ : Q) p310s6_25 = true := ps_chunks_cons p310c6_25 p310u6_26
theorem p310u6_24 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨13, 8, by decide⟩ : Q) p310s6_24 = true := ps_chunks_cons p310c6_24 p310u6_25
theorem p310u6_23 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨103, 64, by decide⟩ : Q) p310s6_23 = true := ps_chunks_cons p310c6_23 p310u6_24
theorem p310u6_22 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨51, 32, by decide⟩ : Q) p310s6_22 = true := ps_chunks_cons p310c6_22 p310u6_23
theorem p310u6_21 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨101, 64, by decide⟩ : Q) p310s6_21 = true := ps_chunks_cons p310c6_21 p310u6_22
theorem p310u6_20 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨25, 16, by decide⟩ : Q) p310s6_20 = true := ps_chunks_cons p310c6_20 p310u6_21
theorem p310u6_19 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨99, 64, by decide⟩ : Q) p310s6_19 = true := ps_chunks_cons p310c6_19 p310u6_20
theorem p310u6_18 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨49, 32, by decide⟩ : Q) p310s6_18 = true := ps_chunks_cons p310c6_18 p310u6_19
theorem p310u6_17 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨97, 64, by decide⟩ : Q) p310s6_17 = true := ps_chunks_cons p310c6_17 p310u6_18
theorem p310u6_16 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨3, 2, by decide⟩ : Q) p310s6_16 = true := ps_chunks_cons p310c6_16 p310u6_17
theorem p310u6_15 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨95, 64, by decide⟩ : Q) p310s6_15 = true := ps_chunks_cons p310c6_15 p310u6_16
theorem p310u6_14 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨47, 32, by decide⟩ : Q) p310s6_14 = true := ps_chunks_cons p310c6_14 p310u6_15
theorem p310u6_13 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨93, 64, by decide⟩ : Q) p310s6_13 = true := ps_chunks_cons p310c6_13 p310u6_14
theorem p310u6_12 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨23, 16, by decide⟩ : Q) p310s6_12 = true := ps_chunks_cons p310c6_12 p310u6_13
theorem p310u6_11 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨91, 64, by decide⟩ : Q) p310s6_11 = true := ps_chunks_cons p310c6_11 p310u6_12
theorem p310u6_10 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨45, 32, by decide⟩ : Q) p310s6_10 = true := ps_chunks_cons p310c6_10 p310u6_11
theorem p310u6_9 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨89, 64, by decide⟩ : Q) p310s6_9 = true := ps_chunks_cons p310c6_9 p310u6_10
theorem p310u6_8 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨11, 8, by decide⟩ : Q) p310s6_8 = true := ps_chunks_cons p310c6_8 p310u6_9
theorem p310u6_7 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨87, 64, by decide⟩ : Q) p310s6_7 = true := ps_chunks_cons p310c6_7 p310u6_8
theorem p310u6_6 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨43, 32, by decide⟩ : Q) p310s6_6 = true := ps_chunks_cons p310c6_6 p310u6_7
theorem p310u6_5 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨85, 64, by decide⟩ : Q) p310s6_5 = true := ps_chunks_cons p310c6_5 p310u6_6
theorem p310u6_4 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨21, 16, by decide⟩ : Q) p310s6_4 = true := ps_chunks_cons p310c6_4 p310u6_5
theorem p310u6_3 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨83, 64, by decide⟩ : Q) p310s6_3 = true := ps_chunks_cons p310c6_3 p310u6_4
theorem p310u6_2 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨41, 32, by decide⟩ : Q) p310s6_2 = true := ps_chunks_cons p310c6_2 p310u6_3
theorem p310u6_1 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨81, 64, by decide⟩ : Q) p310s6_1 = true := ps_chunks_cons p310c6_1 p310u6_2
theorem p310u6_0 : psChunks p310D p310G p310Y p310k6 (⟨5, 4, by decide⟩ : Q) 1048575 (⟨5, 4, by decide⟩ : Q) p310s6_0 = true := ps_chunks_cons p310c6_0 p310u6_1
theorem p310v6 : psChkB p310D p310G p310Y 1048575 (⟨5, 4, by decide⟩ : Q) p310k6 = true := ps_chkB_mk p310o6 p310u6_0

theorem p310u7_30 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨79, 32, by decide⟩ : Q) p310s7_30 = true := rfl
theorem p310u7_29 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨39, 16, by decide⟩ : Q) p310s7_29 = true := ps_chunks_cons p310c7_29 p310u7_30
theorem p310u7_28 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨77, 32, by decide⟩ : Q) p310s7_28 = true := ps_chunks_cons p310c7_28 p310u7_29
theorem p310u7_27 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨19, 8, by decide⟩ : Q) p310s7_27 = true := ps_chunks_cons p310c7_27 p310u7_28
theorem p310u7_26 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨75, 32, by decide⟩ : Q) p310s7_26 = true := ps_chunks_cons p310c7_26 p310u7_27
theorem p310u7_25 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨37, 16, by decide⟩ : Q) p310s7_25 = true := ps_chunks_cons p310c7_25 p310u7_26
theorem p310u7_24 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨73, 32, by decide⟩ : Q) p310s7_24 = true := ps_chunks_cons p310c7_24 p310u7_25
theorem p310u7_23 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨9, 4, by decide⟩ : Q) p310s7_23 = true := ps_chunks_cons p310c7_23 p310u7_24
theorem p310u7_22 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨71, 32, by decide⟩ : Q) p310s7_22 = true := ps_chunks_cons p310c7_22 p310u7_23
theorem p310u7_21 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨35, 16, by decide⟩ : Q) p310s7_21 = true := ps_chunks_cons p310c7_21 p310u7_22
theorem p310u7_20 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨69, 32, by decide⟩ : Q) p310s7_20 = true := ps_chunks_cons p310c7_20 p310u7_21
theorem p310u7_19 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨17, 8, by decide⟩ : Q) p310s7_19 = true := ps_chunks_cons p310c7_19 p310u7_20
theorem p310u7_18 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨67, 32, by decide⟩ : Q) p310s7_18 = true := ps_chunks_cons p310c7_18 p310u7_19
theorem p310u7_17 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨33, 16, by decide⟩ : Q) p310s7_17 = true := ps_chunks_cons p310c7_17 p310u7_18
theorem p310u7_16 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨65, 32, by decide⟩ : Q) p310s7_16 = true := ps_chunks_cons p310c7_16 p310u7_17
theorem p310u7_15 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨2, 1, by decide⟩ : Q) p310s7_15 = true := ps_chunks_cons p310c7_15 p310u7_16
theorem p310u7_14 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨63, 32, by decide⟩ : Q) p310s7_14 = true := ps_chunks_cons p310c7_14 p310u7_15
theorem p310u7_13 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨31, 16, by decide⟩ : Q) p310s7_13 = true := ps_chunks_cons p310c7_13 p310u7_14
theorem p310u7_12 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨61, 32, by decide⟩ : Q) p310s7_12 = true := ps_chunks_cons p310c7_12 p310u7_13
theorem p310u7_11 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨121, 64, by decide⟩ : Q) p310s7_11 = true := ps_chunks_cons p310c7_11 p310u7_12
theorem p310u7_10 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨15, 8, by decide⟩ : Q) p310s7_10 = true := ps_chunks_cons p310c7_10 p310u7_11
theorem p310u7_9 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨119, 64, by decide⟩ : Q) p310s7_9 = true := ps_chunks_cons p310c7_9 p310u7_10
theorem p310u7_8 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨59, 32, by decide⟩ : Q) p310s7_8 = true := ps_chunks_cons p310c7_8 p310u7_9
theorem p310u7_7 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨117, 64, by decide⟩ : Q) p310s7_7 = true := ps_chunks_cons p310c7_7 p310u7_8
theorem p310u7_6 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨29, 16, by decide⟩ : Q) p310s7_6 = true := ps_chunks_cons p310c7_6 p310u7_7
theorem p310u7_5 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨115, 64, by decide⟩ : Q) p310s7_5 = true := ps_chunks_cons p310c7_5 p310u7_6
theorem p310u7_4 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨57, 32, by decide⟩ : Q) p310s7_4 = true := ps_chunks_cons p310c7_4 p310u7_5
theorem p310u7_3 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨113, 64, by decide⟩ : Q) p310s7_3 = true := ps_chunks_cons p310c7_3 p310u7_4
theorem p310u7_2 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨7, 4, by decide⟩ : Q) p310s7_2 = true := ps_chunks_cons p310c7_2 p310u7_3
theorem p310u7_1 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨111, 64, by decide⟩ : Q) p310s7_1 = true := ps_chunks_cons p310c7_1 p310u7_2
theorem p310u7_0 : psChunks p310D p310G p310Y p310k7 (⟨55, 32, by decide⟩ : Q) 1048575 (⟨55, 32, by decide⟩ : Q) p310s7_0 = true := ps_chunks_cons p310c7_0 p310u7_1
theorem p310v7 : psChkB p310D p310G p310Y 1048575 (⟨55, 32, by decide⟩ : Q) p310k7 = true := ps_chkB_mk p310o7 p310u7_0

theorem p310u8_30 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨109, 32, by decide⟩ : Q) p310s8_30 = true := rfl
theorem p310u8_29 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨27, 8, by decide⟩ : Q) p310s8_29 = true := ps_chunks_cons p310c8_29 p310u8_30
theorem p310u8_28 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨107, 32, by decide⟩ : Q) p310s8_28 = true := ps_chunks_cons p310c8_28 p310u8_29
theorem p310u8_27 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨53, 16, by decide⟩ : Q) p310s8_27 = true := ps_chunks_cons p310c8_27 p310u8_28
theorem p310u8_26 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨105, 32, by decide⟩ : Q) p310s8_26 = true := ps_chunks_cons p310c8_26 p310u8_27
theorem p310u8_25 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨13, 4, by decide⟩ : Q) p310s8_25 = true := ps_chunks_cons p310c8_25 p310u8_26
theorem p310u8_24 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨103, 32, by decide⟩ : Q) p310s8_24 = true := ps_chunks_cons p310c8_24 p310u8_25
theorem p310u8_23 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨51, 16, by decide⟩ : Q) p310s8_23 = true := ps_chunks_cons p310c8_23 p310u8_24
theorem p310u8_22 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨101, 32, by decide⟩ : Q) p310s8_22 = true := ps_chunks_cons p310c8_22 p310u8_23
theorem p310u8_21 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨25, 8, by decide⟩ : Q) p310s8_21 = true := ps_chunks_cons p310c8_21 p310u8_22
theorem p310u8_20 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨99, 32, by decide⟩ : Q) p310s8_20 = true := ps_chunks_cons p310c8_20 p310u8_21
theorem p310u8_19 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨49, 16, by decide⟩ : Q) p310s8_19 = true := ps_chunks_cons p310c8_19 p310u8_20
theorem p310u8_18 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨97, 32, by decide⟩ : Q) p310s8_18 = true := ps_chunks_cons p310c8_18 p310u8_19
theorem p310u8_17 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨3, 1, by decide⟩ : Q) p310s8_17 = true := ps_chunks_cons p310c8_17 p310u8_18
theorem p310u8_16 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨95, 32, by decide⟩ : Q) p310s8_16 = true := ps_chunks_cons p310c8_16 p310u8_17
theorem p310u8_15 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨47, 16, by decide⟩ : Q) p310s8_15 = true := ps_chunks_cons p310c8_15 p310u8_16
theorem p310u8_14 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨93, 32, by decide⟩ : Q) p310s8_14 = true := ps_chunks_cons p310c8_14 p310u8_15
theorem p310u8_13 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨23, 8, by decide⟩ : Q) p310s8_13 = true := ps_chunks_cons p310c8_13 p310u8_14
theorem p310u8_12 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨91, 32, by decide⟩ : Q) p310s8_12 = true := ps_chunks_cons p310c8_12 p310u8_13
theorem p310u8_11 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨45, 16, by decide⟩ : Q) p310s8_11 = true := ps_chunks_cons p310c8_11 p310u8_12
theorem p310u8_10 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨89, 32, by decide⟩ : Q) p310s8_10 = true := ps_chunks_cons p310c8_10 p310u8_11
theorem p310u8_9 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨11, 4, by decide⟩ : Q) p310s8_9 = true := ps_chunks_cons p310c8_9 p310u8_10
theorem p310u8_8 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨87, 32, by decide⟩ : Q) p310s8_8 = true := ps_chunks_cons p310c8_8 p310u8_9
theorem p310u8_7 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨43, 16, by decide⟩ : Q) p310s8_7 = true := ps_chunks_cons p310c8_7 p310u8_8
theorem p310u8_6 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨85, 32, by decide⟩ : Q) p310s8_6 = true := ps_chunks_cons p310c8_6 p310u8_7
theorem p310u8_5 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨21, 8, by decide⟩ : Q) p310s8_5 = true := ps_chunks_cons p310c8_5 p310u8_6
theorem p310u8_4 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨83, 32, by decide⟩ : Q) p310s8_4 = true := ps_chunks_cons p310c8_4 p310u8_5
theorem p310u8_3 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨41, 16, by decide⟩ : Q) p310s8_3 = true := ps_chunks_cons p310c8_3 p310u8_4
theorem p310u8_2 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨81, 32, by decide⟩ : Q) p310s8_2 = true := ps_chunks_cons p310c8_2 p310u8_3
theorem p310u8_1 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨5, 2, by decide⟩ : Q) p310s8_1 = true := ps_chunks_cons p310c8_1 p310u8_2
theorem p310u8_0 : psChunks p310D p310G p310Y p310k8 (⟨79, 32, by decide⟩ : Q) 1048575 (⟨79, 32, by decide⟩ : Q) p310s8_0 = true := ps_chunks_cons p310c8_0 p310u8_1
theorem p310v8 : psChkB p310D p310G p310Y 1048575 (⟨79, 32, by decide⟩ : Q) p310k8 = true := ps_chkB_mk p310o8 p310u8_0

theorem p310u9_30 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨75, 16, by decide⟩ : Q) p310s9_30 = true := rfl
theorem p310u9_29 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨37, 8, by decide⟩ : Q) p310s9_29 = true := ps_chunks_cons p310c9_29 p310u9_30
theorem p310u9_28 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨73, 16, by decide⟩ : Q) p310s9_28 = true := ps_chunks_cons p310c9_28 p310u9_29
theorem p310u9_27 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨9, 2, by decide⟩ : Q) p310s9_27 = true := ps_chunks_cons p310c9_27 p310u9_28
theorem p310u9_26 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨71, 16, by decide⟩ : Q) p310s9_26 = true := ps_chunks_cons p310c9_26 p310u9_27
theorem p310u9_25 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨35, 8, by decide⟩ : Q) p310s9_25 = true := ps_chunks_cons p310c9_25 p310u9_26
theorem p310u9_24 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨69, 16, by decide⟩ : Q) p310s9_24 = true := ps_chunks_cons p310c9_24 p310u9_25
theorem p310u9_23 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨17, 4, by decide⟩ : Q) p310s9_23 = true := ps_chunks_cons p310c9_23 p310u9_24
theorem p310u9_22 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨67, 16, by decide⟩ : Q) p310s9_22 = true := ps_chunks_cons p310c9_22 p310u9_23
theorem p310u9_21 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨33, 8, by decide⟩ : Q) p310s9_21 = true := ps_chunks_cons p310c9_21 p310u9_22
theorem p310u9_20 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨65, 16, by decide⟩ : Q) p310s9_20 = true := ps_chunks_cons p310c9_20 p310u9_21
theorem p310u9_19 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨4, 1, by decide⟩ : Q) p310s9_19 = true := ps_chunks_cons p310c9_19 p310u9_20
theorem p310u9_18 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨127, 32, by decide⟩ : Q) p310s9_18 = true := ps_chunks_cons p310c9_18 p310u9_19
theorem p310u9_17 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨63, 16, by decide⟩ : Q) p310s9_17 = true := ps_chunks_cons p310c9_17 p310u9_18
theorem p310u9_16 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨125, 32, by decide⟩ : Q) p310s9_16 = true := ps_chunks_cons p310c9_16 p310u9_17
theorem p310u9_15 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨31, 8, by decide⟩ : Q) p310s9_15 = true := ps_chunks_cons p310c9_15 p310u9_16
theorem p310u9_14 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨123, 32, by decide⟩ : Q) p310s9_14 = true := ps_chunks_cons p310c9_14 p310u9_15
theorem p310u9_13 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨61, 16, by decide⟩ : Q) p310s9_13 = true := ps_chunks_cons p310c9_13 p310u9_14
theorem p310u9_12 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨121, 32, by decide⟩ : Q) p310s9_12 = true := ps_chunks_cons p310c9_12 p310u9_13
theorem p310u9_11 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨15, 4, by decide⟩ : Q) p310s9_11 = true := ps_chunks_cons p310c9_11 p310u9_12
theorem p310u9_10 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨119, 32, by decide⟩ : Q) p310s9_10 = true := ps_chunks_cons p310c9_10 p310u9_11
theorem p310u9_9 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨59, 16, by decide⟩ : Q) p310s9_9 = true := ps_chunks_cons p310c9_9 p310u9_10
theorem p310u9_8 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨117, 32, by decide⟩ : Q) p310s9_8 = true := ps_chunks_cons p310c9_8 p310u9_9
theorem p310u9_7 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨29, 8, by decide⟩ : Q) p310s9_7 = true := ps_chunks_cons p310c9_7 p310u9_8
theorem p310u9_6 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨115, 32, by decide⟩ : Q) p310s9_6 = true := ps_chunks_cons p310c9_6 p310u9_7
theorem p310u9_5 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨57, 16, by decide⟩ : Q) p310s9_5 = true := ps_chunks_cons p310c9_5 p310u9_6
theorem p310u9_4 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨113, 32, by decide⟩ : Q) p310s9_4 = true := ps_chunks_cons p310c9_4 p310u9_5
theorem p310u9_3 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨7, 2, by decide⟩ : Q) p310s9_3 = true := ps_chunks_cons p310c9_3 p310u9_4
theorem p310u9_2 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨111, 32, by decide⟩ : Q) p310s9_2 = true := ps_chunks_cons p310c9_2 p310u9_3
theorem p310u9_1 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨55, 16, by decide⟩ : Q) p310s9_1 = true := ps_chunks_cons p310c9_1 p310u9_2
theorem p310u9_0 : psChunks p310D p310G p310Y p310k9 (⟨109, 32, by decide⟩ : Q) 1048575 (⟨109, 32, by decide⟩ : Q) p310s9_0 = true := ps_chunks_cons p310c9_0 p310u9_1
theorem p310v9 : psChkB p310D p310G p310Y 1048575 (⟨109, 32, by decide⟩ : Q) p310k9 = true := ps_chkB_mk p310o9 p310u9_0

theorem p310u10_28 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨305, 48, by decide⟩ : Q) p310s10_28 = true := rfl
theorem p310u10_27 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨101, 16, by decide⟩ : Q) p310s10_27 = true := ps_chunks_cons p310c10_27 p310u10_28
theorem p310u10_26 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨201, 32, by decide⟩ : Q) p310s10_26 = true := ps_chunks_cons p310c10_26 p310u10_27
theorem p310u10_25 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨25, 4, by decide⟩ : Q) p310s10_25 = true := ps_chunks_cons p310c10_25 p310u10_26
theorem p310u10_24 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨99, 16, by decide⟩ : Q) p310s10_24 = true := ps_chunks_cons p310c10_24 p310u10_25
theorem p310u10_23 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨49, 8, by decide⟩ : Q) p310s10_23 = true := ps_chunks_cons p310c10_23 p310u10_24
theorem p310u10_22 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨97, 16, by decide⟩ : Q) p310s10_22 = true := ps_chunks_cons p310c10_22 p310u10_23
theorem p310u10_21 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨6, 1, by decide⟩ : Q) p310s10_21 = true := ps_chunks_cons p310c10_21 p310u10_22
theorem p310u10_20 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨95, 16, by decide⟩ : Q) p310s10_20 = true := ps_chunks_cons p310c10_20 p310u10_21
theorem p310u10_19 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨47, 8, by decide⟩ : Q) p310s10_19 = true := ps_chunks_cons p310c10_19 p310u10_20
theorem p310u10_18 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨93, 16, by decide⟩ : Q) p310s10_18 = true := ps_chunks_cons p310c10_18 p310u10_19
theorem p310u10_17 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨23, 4, by decide⟩ : Q) p310s10_17 = true := ps_chunks_cons p310c10_17 p310u10_18
theorem p310u10_16 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨91, 16, by decide⟩ : Q) p310s10_16 = true := ps_chunks_cons p310c10_16 p310u10_17
theorem p310u10_15 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨45, 8, by decide⟩ : Q) p310s10_15 = true := ps_chunks_cons p310c10_15 p310u10_16
theorem p310u10_14 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨89, 16, by decide⟩ : Q) p310s10_14 = true := ps_chunks_cons p310c10_14 p310u10_15
theorem p310u10_13 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨11, 2, by decide⟩ : Q) p310s10_13 = true := ps_chunks_cons p310c10_13 p310u10_14
theorem p310u10_12 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨87, 16, by decide⟩ : Q) p310s10_12 = true := ps_chunks_cons p310c10_12 p310u10_13
theorem p310u10_11 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨43, 8, by decide⟩ : Q) p310s10_11 = true := ps_chunks_cons p310c10_11 p310u10_12
theorem p310u10_10 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨85, 16, by decide⟩ : Q) p310s10_10 = true := ps_chunks_cons p310c10_10 p310u10_11
theorem p310u10_9 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨21, 4, by decide⟩ : Q) p310s10_9 = true := ps_chunks_cons p310c10_9 p310u10_10
theorem p310u10_8 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨83, 16, by decide⟩ : Q) p310s10_8 = true := ps_chunks_cons p310c10_8 p310u10_9
theorem p310u10_7 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨41, 8, by decide⟩ : Q) p310s10_7 = true := ps_chunks_cons p310c10_7 p310u10_8
theorem p310u10_6 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨81, 16, by decide⟩ : Q) p310s10_6 = true := ps_chunks_cons p310c10_6 p310u10_7
theorem p310u10_5 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨5, 1, by decide⟩ : Q) p310s10_5 = true := ps_chunks_cons p310c10_5 p310u10_6
theorem p310u10_4 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨79, 16, by decide⟩ : Q) p310s10_4 = true := ps_chunks_cons p310c10_4 p310u10_5
theorem p310u10_3 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨39, 8, by decide⟩ : Q) p310s10_3 = true := ps_chunks_cons p310c10_3 p310u10_4
theorem p310u10_2 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨77, 16, by decide⟩ : Q) p310s10_2 = true := ps_chunks_cons p310c10_2 p310u10_3
theorem p310u10_1 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨19, 4, by decide⟩ : Q) p310s10_1 = true := ps_chunks_cons p310c10_1 p310u10_2
theorem p310u10_0 : psChunks p310D p310G p310Y p310k10 (⟨75, 16, by decide⟩ : Q) 1048575 (⟨75, 16, by decide⟩ : Q) p310s10_0 = true := ps_chunks_cons p310c10_0 p310u10_1
theorem p310v10 : psChkB p310D p310G p310Y 1048575 (⟨75, 16, by decide⟩ : Q) p310k10 = true := ps_chkB_mk p310o10 p310u10_0

theorem p310u11_30 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨175, 24, by decide⟩ : Q) p310s11_30 = true := rfl
theorem p310u11_29 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨697, 96, by decide⟩ : Q) p310s11_29 = true := ps_chunks_cons p310c11_29 p310u11_30
theorem p310u11_28 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨347, 48, by decide⟩ : Q) p310s11_28 = true := ps_chunks_cons p310c11_28 p310u11_29
theorem p310u11_27 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨691, 96, by decide⟩ : Q) p310s11_27 = true := ps_chunks_cons p310c11_27 p310u11_28
theorem p310u11_26 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨43, 6, by decide⟩ : Q) p310s11_26 = true := ps_chunks_cons p310c11_26 p310u11_27
theorem p310u11_25 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨685, 96, by decide⟩ : Q) p310s11_25 = true := ps_chunks_cons p310c11_25 p310u11_26
theorem p310u11_24 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨341, 48, by decide⟩ : Q) p310s11_24 = true := ps_chunks_cons p310c11_24 p310u11_25
theorem p310u11_23 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨679, 96, by decide⟩ : Q) p310s11_23 = true := ps_chunks_cons p310c11_23 p310u11_24
theorem p310u11_22 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨169, 24, by decide⟩ : Q) p310s11_22 = true := ps_chunks_cons p310c11_22 p310u11_23
theorem p310u11_21 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨673, 96, by decide⟩ : Q) p310s11_21 = true := ps_chunks_cons p310c11_21 p310u11_22
theorem p310u11_20 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨335, 48, by decide⟩ : Q) p310s11_20 = true := ps_chunks_cons p310c11_20 p310u11_21
theorem p310u11_19 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨667, 96, by decide⟩ : Q) p310s11_19 = true := ps_chunks_cons p310c11_19 p310u11_20
theorem p310u11_18 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨83, 12, by decide⟩ : Q) p310s11_18 = true := ps_chunks_cons p310c11_18 p310u11_19
theorem p310u11_17 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨661, 96, by decide⟩ : Q) p310s11_17 = true := ps_chunks_cons p310c11_17 p310u11_18
theorem p310u11_16 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨329, 48, by decide⟩ : Q) p310s11_16 = true := ps_chunks_cons p310c11_16 p310u11_17
theorem p310u11_15 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨655, 96, by decide⟩ : Q) p310s11_15 = true := ps_chunks_cons p310c11_15 p310u11_16
theorem p310u11_14 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨163, 24, by decide⟩ : Q) p310s11_14 = true := ps_chunks_cons p310c11_14 p310u11_15
theorem p310u11_13 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨649, 96, by decide⟩ : Q) p310s11_13 = true := ps_chunks_cons p310c11_13 p310u11_14
theorem p310u11_12 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨323, 48, by decide⟩ : Q) p310s11_12 = true := ps_chunks_cons p310c11_12 p310u11_13
theorem p310u11_11 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨643, 96, by decide⟩ : Q) p310s11_11 = true := ps_chunks_cons p310c11_11 p310u11_12
theorem p310u11_10 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨20, 3, by decide⟩ : Q) p310s11_10 = true := ps_chunks_cons p310c11_10 p310u11_11
theorem p310u11_9 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨637, 96, by decide⟩ : Q) p310s11_9 = true := ps_chunks_cons p310c11_9 p310u11_10
theorem p310u11_8 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨317, 48, by decide⟩ : Q) p310s11_8 = true := ps_chunks_cons p310c11_8 p310u11_9
theorem p310u11_7 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨631, 96, by decide⟩ : Q) p310s11_7 = true := ps_chunks_cons p310c11_7 p310u11_8
theorem p310u11_6 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨157, 24, by decide⟩ : Q) p310s11_6 = true := ps_chunks_cons p310c11_6 p310u11_7
theorem p310u11_5 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨625, 96, by decide⟩ : Q) p310s11_5 = true := ps_chunks_cons p310c11_5 p310u11_6
theorem p310u11_4 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨311, 48, by decide⟩ : Q) p310s11_4 = true := ps_chunks_cons p310c11_4 p310u11_5
theorem p310u11_3 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨619, 96, by decide⟩ : Q) p310s11_3 = true := ps_chunks_cons p310c11_3 p310u11_4
theorem p310u11_2 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨77, 12, by decide⟩ : Q) p310s11_2 = true := ps_chunks_cons p310c11_2 p310u11_3
theorem p310u11_1 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨613, 96, by decide⟩ : Q) p310s11_1 = true := ps_chunks_cons p310c11_1 p310u11_2
theorem p310u11_0 : psChunks p310D p310G p310Y p310k11 (⟨305, 48, by decide⟩ : Q) 1048575 (⟨305, 48, by decide⟩ : Q) p310s11_0 = true := ps_chunks_cons p310c11_0 p310u11_1
theorem p310v11 : psChkB p310D p310G p310Y 1048575 (⟨305, 48, by decide⟩ : Q) p310k11 = true := ps_chkB_mk p310o11 p310u11_0

theorem p310u12_30 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨395, 48, by decide⟩ : Q) p310s12_30 = true := rfl
theorem p310u12_29 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨787, 96, by decide⟩ : Q) p310s12_29 = true := ps_chunks_cons p310c12_29 p310u12_30
theorem p310u12_28 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨49, 6, by decide⟩ : Q) p310s12_28 = true := ps_chunks_cons p310c12_28 p310u12_29
theorem p310u12_27 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨781, 96, by decide⟩ : Q) p310s12_27 = true := ps_chunks_cons p310c12_27 p310u12_28
theorem p310u12_26 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨389, 48, by decide⟩ : Q) p310s12_26 = true := ps_chunks_cons p310c12_26 p310u12_27
theorem p310u12_25 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨775, 96, by decide⟩ : Q) p310s12_25 = true := ps_chunks_cons p310c12_25 p310u12_26
theorem p310u12_24 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨193, 24, by decide⟩ : Q) p310s12_24 = true := ps_chunks_cons p310c12_24 p310u12_25
theorem p310u12_23 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨769, 96, by decide⟩ : Q) p310s12_23 = true := ps_chunks_cons p310c12_23 p310u12_24
theorem p310u12_22 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨383, 48, by decide⟩ : Q) p310s12_22 = true := ps_chunks_cons p310c12_22 p310u12_23
theorem p310u12_21 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨763, 96, by decide⟩ : Q) p310s12_21 = true := ps_chunks_cons p310c12_21 p310u12_22
theorem p310u12_20 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨95, 12, by decide⟩ : Q) p310s12_20 = true := ps_chunks_cons p310c12_20 p310u12_21
theorem p310u12_19 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨757, 96, by decide⟩ : Q) p310s12_19 = true := ps_chunks_cons p310c12_19 p310u12_20
theorem p310u12_18 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨377, 48, by decide⟩ : Q) p310s12_18 = true := ps_chunks_cons p310c12_18 p310u12_19
theorem p310u12_17 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨751, 96, by decide⟩ : Q) p310s12_17 = true := ps_chunks_cons p310c12_17 p310u12_18
theorem p310u12_16 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨187, 24, by decide⟩ : Q) p310s12_16 = true := ps_chunks_cons p310c12_16 p310u12_17
theorem p310u12_15 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨745, 96, by decide⟩ : Q) p310s12_15 = true := ps_chunks_cons p310c12_15 p310u12_16
theorem p310u12_14 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨371, 48, by decide⟩ : Q) p310s12_14 = true := ps_chunks_cons p310c12_14 p310u12_15
theorem p310u12_13 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨739, 96, by decide⟩ : Q) p310s12_13 = true := ps_chunks_cons p310c12_13 p310u12_14
theorem p310u12_12 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨23, 3, by decide⟩ : Q) p310s12_12 = true := ps_chunks_cons p310c12_12 p310u12_13
theorem p310u12_11 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨733, 96, by decide⟩ : Q) p310s12_11 = true := ps_chunks_cons p310c12_11 p310u12_12
theorem p310u12_10 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨365, 48, by decide⟩ : Q) p310s12_10 = true := ps_chunks_cons p310c12_10 p310u12_11
theorem p310u12_9 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨727, 96, by decide⟩ : Q) p310s12_9 = true := ps_chunks_cons p310c12_9 p310u12_10
theorem p310u12_8 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨181, 24, by decide⟩ : Q) p310s12_8 = true := ps_chunks_cons p310c12_8 p310u12_9
theorem p310u12_7 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨721, 96, by decide⟩ : Q) p310s12_7 = true := ps_chunks_cons p310c12_7 p310u12_8
theorem p310u12_6 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨359, 48, by decide⟩ : Q) p310s12_6 = true := ps_chunks_cons p310c12_6 p310u12_7
theorem p310u12_5 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨715, 96, by decide⟩ : Q) p310s12_5 = true := ps_chunks_cons p310c12_5 p310u12_6
theorem p310u12_4 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨89, 12, by decide⟩ : Q) p310s12_4 = true := ps_chunks_cons p310c12_4 p310u12_5
theorem p310u12_3 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨709, 96, by decide⟩ : Q) p310s12_3 = true := ps_chunks_cons p310c12_3 p310u12_4
theorem p310u12_2 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨353, 48, by decide⟩ : Q) p310s12_2 = true := ps_chunks_cons p310c12_2 p310u12_3
theorem p310u12_1 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨703, 96, by decide⟩ : Q) p310s12_1 = true := ps_chunks_cons p310c12_1 p310u12_2
theorem p310u12_0 : psChunks p310D p310G p310Y p310k12 (⟨175, 24, by decide⟩ : Q) 1048575 (⟨175, 24, by decide⟩ : Q) p310s12_0 = true := ps_chunks_cons p310c12_0 p310u12_1
theorem p310v12 : psChkB p310D p310G p310Y 1048575 (⟨175, 24, by decide⟩ : Q) p310k12 = true := ps_chkB_mk p310o12 p310u12_0

theorem p310u13_30 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨55, 6, by decide⟩ : Q) p310s13_30 = true := rfl
theorem p310u13_29 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨877, 96, by decide⟩ : Q) p310s13_29 = true := ps_chunks_cons p310c13_29 p310u13_30
theorem p310u13_28 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨437, 48, by decide⟩ : Q) p310s13_28 = true := ps_chunks_cons p310c13_28 p310u13_29
theorem p310u13_27 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨871, 96, by decide⟩ : Q) p310s13_27 = true := ps_chunks_cons p310c13_27 p310u13_28
theorem p310u13_26 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨217, 24, by decide⟩ : Q) p310s13_26 = true := ps_chunks_cons p310c13_26 p310u13_27
theorem p310u13_25 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨865, 96, by decide⟩ : Q) p310s13_25 = true := ps_chunks_cons p310c13_25 p310u13_26
theorem p310u13_24 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨431, 48, by decide⟩ : Q) p310s13_24 = true := ps_chunks_cons p310c13_24 p310u13_25
theorem p310u13_23 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨859, 96, by decide⟩ : Q) p310s13_23 = true := ps_chunks_cons p310c13_23 p310u13_24
theorem p310u13_22 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨107, 12, by decide⟩ : Q) p310s13_22 = true := ps_chunks_cons p310c13_22 p310u13_23
theorem p310u13_21 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨853, 96, by decide⟩ : Q) p310s13_21 = true := ps_chunks_cons p310c13_21 p310u13_22
theorem p310u13_20 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨425, 48, by decide⟩ : Q) p310s13_20 = true := ps_chunks_cons p310c13_20 p310u13_21
theorem p310u13_19 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨847, 96, by decide⟩ : Q) p310s13_19 = true := ps_chunks_cons p310c13_19 p310u13_20
theorem p310u13_18 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨211, 24, by decide⟩ : Q) p310s13_18 = true := ps_chunks_cons p310c13_18 p310u13_19
theorem p310u13_17 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨841, 96, by decide⟩ : Q) p310s13_17 = true := ps_chunks_cons p310c13_17 p310u13_18
theorem p310u13_16 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨419, 48, by decide⟩ : Q) p310s13_16 = true := ps_chunks_cons p310c13_16 p310u13_17
theorem p310u13_15 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨835, 96, by decide⟩ : Q) p310s13_15 = true := ps_chunks_cons p310c13_15 p310u13_16
theorem p310u13_14 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨26, 3, by decide⟩ : Q) p310s13_14 = true := ps_chunks_cons p310c13_14 p310u13_15
theorem p310u13_13 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨829, 96, by decide⟩ : Q) p310s13_13 = true := ps_chunks_cons p310c13_13 p310u13_14
theorem p310u13_12 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨413, 48, by decide⟩ : Q) p310s13_12 = true := ps_chunks_cons p310c13_12 p310u13_13
theorem p310u13_11 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨823, 96, by decide⟩ : Q) p310s13_11 = true := ps_chunks_cons p310c13_11 p310u13_12
theorem p310u13_10 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨205, 24, by decide⟩ : Q) p310s13_10 = true := ps_chunks_cons p310c13_10 p310u13_11
theorem p310u13_9 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨817, 96, by decide⟩ : Q) p310s13_9 = true := ps_chunks_cons p310c13_9 p310u13_10
theorem p310u13_8 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨407, 48, by decide⟩ : Q) p310s13_8 = true := ps_chunks_cons p310c13_8 p310u13_9
theorem p310u13_7 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨811, 96, by decide⟩ : Q) p310s13_7 = true := ps_chunks_cons p310c13_7 p310u13_8
theorem p310u13_6 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨101, 12, by decide⟩ : Q) p310s13_6 = true := ps_chunks_cons p310c13_6 p310u13_7
theorem p310u13_5 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨805, 96, by decide⟩ : Q) p310s13_5 = true := ps_chunks_cons p310c13_5 p310u13_6
theorem p310u13_4 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨401, 48, by decide⟩ : Q) p310s13_4 = true := ps_chunks_cons p310c13_4 p310u13_5
theorem p310u13_3 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨799, 96, by decide⟩ : Q) p310s13_3 = true := ps_chunks_cons p310c13_3 p310u13_4
theorem p310u13_2 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨199, 24, by decide⟩ : Q) p310s13_2 = true := ps_chunks_cons p310c13_2 p310u13_3
theorem p310u13_1 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨793, 96, by decide⟩ : Q) p310s13_1 = true := ps_chunks_cons p310c13_1 p310u13_2
theorem p310u13_0 : psChunks p310D p310G p310Y p310k13 (⟨395, 48, by decide⟩ : Q) 1048575 (⟨395, 48, by decide⟩ : Q) p310s13_0 = true := ps_chunks_cons p310c13_0 p310u13_1
theorem p310v13 : psChkB p310D p310G p310Y 1048575 (⟨395, 48, by decide⟩ : Q) p310k13 = true := ps_chkB_mk p310o13 p310u13_0

theorem p310u14_30 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨485, 48, by decide⟩ : Q) p310s14_30 = true := rfl
theorem p310u14_29 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨967, 96, by decide⟩ : Q) p310s14_29 = true := ps_chunks_cons p310c14_29 p310u14_30
theorem p310u14_28 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨241, 24, by decide⟩ : Q) p310s14_28 = true := ps_chunks_cons p310c14_28 p310u14_29
theorem p310u14_27 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨961, 96, by decide⟩ : Q) p310s14_27 = true := ps_chunks_cons p310c14_27 p310u14_28
theorem p310u14_26 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨479, 48, by decide⟩ : Q) p310s14_26 = true := ps_chunks_cons p310c14_26 p310u14_27
theorem p310u14_25 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨955, 96, by decide⟩ : Q) p310s14_25 = true := ps_chunks_cons p310c14_25 p310u14_26
theorem p310u14_24 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨119, 12, by decide⟩ : Q) p310s14_24 = true := ps_chunks_cons p310c14_24 p310u14_25
theorem p310u14_23 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨949, 96, by decide⟩ : Q) p310s14_23 = true := ps_chunks_cons p310c14_23 p310u14_24
theorem p310u14_22 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨473, 48, by decide⟩ : Q) p310s14_22 = true := ps_chunks_cons p310c14_22 p310u14_23
theorem p310u14_21 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨943, 96, by decide⟩ : Q) p310s14_21 = true := ps_chunks_cons p310c14_21 p310u14_22
theorem p310u14_20 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨235, 24, by decide⟩ : Q) p310s14_20 = true := ps_chunks_cons p310c14_20 p310u14_21
theorem p310u14_19 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨937, 96, by decide⟩ : Q) p310s14_19 = true := ps_chunks_cons p310c14_19 p310u14_20
theorem p310u14_18 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨467, 48, by decide⟩ : Q) p310s14_18 = true := ps_chunks_cons p310c14_18 p310u14_19
theorem p310u14_17 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨931, 96, by decide⟩ : Q) p310s14_17 = true := ps_chunks_cons p310c14_17 p310u14_18
theorem p310u14_16 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨29, 3, by decide⟩ : Q) p310s14_16 = true := ps_chunks_cons p310c14_16 p310u14_17
theorem p310u14_15 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨925, 96, by decide⟩ : Q) p310s14_15 = true := ps_chunks_cons p310c14_15 p310u14_16
theorem p310u14_14 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨461, 48, by decide⟩ : Q) p310s14_14 = true := ps_chunks_cons p310c14_14 p310u14_15
theorem p310u14_13 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨919, 96, by decide⟩ : Q) p310s14_13 = true := ps_chunks_cons p310c14_13 p310u14_14
theorem p310u14_12 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨229, 24, by decide⟩ : Q) p310s14_12 = true := ps_chunks_cons p310c14_12 p310u14_13
theorem p310u14_11 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨913, 96, by decide⟩ : Q) p310s14_11 = true := ps_chunks_cons p310c14_11 p310u14_12
theorem p310u14_10 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨455, 48, by decide⟩ : Q) p310s14_10 = true := ps_chunks_cons p310c14_10 p310u14_11
theorem p310u14_9 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨907, 96, by decide⟩ : Q) p310s14_9 = true := ps_chunks_cons p310c14_9 p310u14_10
theorem p310u14_8 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨113, 12, by decide⟩ : Q) p310s14_8 = true := ps_chunks_cons p310c14_8 p310u14_9
theorem p310u14_7 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨901, 96, by decide⟩ : Q) p310s14_7 = true := ps_chunks_cons p310c14_7 p310u14_8
theorem p310u14_6 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨449, 48, by decide⟩ : Q) p310s14_6 = true := ps_chunks_cons p310c14_6 p310u14_7
theorem p310u14_5 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨895, 96, by decide⟩ : Q) p310s14_5 = true := ps_chunks_cons p310c14_5 p310u14_6
theorem p310u14_4 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨223, 24, by decide⟩ : Q) p310s14_4 = true := ps_chunks_cons p310c14_4 p310u14_5
theorem p310u14_3 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨889, 96, by decide⟩ : Q) p310s14_3 = true := ps_chunks_cons p310c14_3 p310u14_4
theorem p310u14_2 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨443, 48, by decide⟩ : Q) p310s14_2 = true := ps_chunks_cons p310c14_2 p310u14_3
theorem p310u14_1 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨883, 96, by decide⟩ : Q) p310s14_1 = true := ps_chunks_cons p310c14_1 p310u14_2
theorem p310u14_0 : psChunks p310D p310G p310Y p310k14 (⟨55, 6, by decide⟩ : Q) 1048575 (⟨55, 6, by decide⟩ : Q) p310s14_0 = true := ps_chunks_cons p310c14_0 p310u14_1
theorem p310v14 : psChkB p310D p310G p310Y 1048575 (⟨55, 6, by decide⟩ : Q) p310k14 = true := ps_chkB_mk p310o14 p310u14_0

theorem p310u15_30 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1051, 96, by decide⟩ : Q) p310s15_30 = true := rfl
theorem p310u15_29 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨2099, 192, by decide⟩ : Q) p310s15_29 = true := ps_chunks_cons p310c15_29 p310u15_30
theorem p310u15_28 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨131, 12, by decide⟩ : Q) p310s15_28 = true := ps_chunks_cons p310c15_28 p310u15_29
theorem p310u15_27 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨2093, 192, by decide⟩ : Q) p310s15_27 = true := ps_chunks_cons p310c15_27 p310u15_28
theorem p310u15_26 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1045, 96, by decide⟩ : Q) p310s15_26 = true := ps_chunks_cons p310c15_26 p310u15_27
theorem p310u15_25 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨2087, 192, by decide⟩ : Q) p310s15_25 = true := ps_chunks_cons p310c15_25 p310u15_26
theorem p310u15_24 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨521, 48, by decide⟩ : Q) p310s15_24 = true := ps_chunks_cons p310c15_24 p310u15_25
theorem p310u15_23 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1039, 96, by decide⟩ : Q) p310s15_23 = true := ps_chunks_cons p310c15_23 p310u15_24
theorem p310u15_22 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨259, 24, by decide⟩ : Q) p310s15_22 = true := ps_chunks_cons p310c15_22 p310u15_23
theorem p310u15_21 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1033, 96, by decide⟩ : Q) p310s15_21 = true := ps_chunks_cons p310c15_21 p310u15_22
theorem p310u15_20 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨515, 48, by decide⟩ : Q) p310s15_20 = true := ps_chunks_cons p310c15_20 p310u15_21
theorem p310u15_19 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1027, 96, by decide⟩ : Q) p310s15_19 = true := ps_chunks_cons p310c15_19 p310u15_20
theorem p310u15_18 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨32, 3, by decide⟩ : Q) p310s15_18 = true := ps_chunks_cons p310c15_18 p310u15_19
theorem p310u15_17 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1021, 96, by decide⟩ : Q) p310s15_17 = true := ps_chunks_cons p310c15_17 p310u15_18
theorem p310u15_16 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨509, 48, by decide⟩ : Q) p310s15_16 = true := ps_chunks_cons p310c15_16 p310u15_17
theorem p310u15_15 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1015, 96, by decide⟩ : Q) p310s15_15 = true := ps_chunks_cons p310c15_15 p310u15_16
theorem p310u15_14 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨253, 24, by decide⟩ : Q) p310s15_14 = true := ps_chunks_cons p310c15_14 p310u15_15
theorem p310u15_13 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1009, 96, by decide⟩ : Q) p310s15_13 = true := ps_chunks_cons p310c15_13 p310u15_14
theorem p310u15_12 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨503, 48, by decide⟩ : Q) p310s15_12 = true := ps_chunks_cons p310c15_12 p310u15_13
theorem p310u15_11 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨1003, 96, by decide⟩ : Q) p310s15_11 = true := ps_chunks_cons p310c15_11 p310u15_12
theorem p310u15_10 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨125, 12, by decide⟩ : Q) p310s15_10 = true := ps_chunks_cons p310c15_10 p310u15_11
theorem p310u15_9 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨997, 96, by decide⟩ : Q) p310s15_9 = true := ps_chunks_cons p310c15_9 p310u15_10
theorem p310u15_8 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨497, 48, by decide⟩ : Q) p310s15_8 = true := ps_chunks_cons p310c15_8 p310u15_9
theorem p310u15_7 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨991, 96, by decide⟩ : Q) p310s15_7 = true := ps_chunks_cons p310c15_7 p310u15_8
theorem p310u15_6 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨247, 24, by decide⟩ : Q) p310s15_6 = true := ps_chunks_cons p310c15_6 p310u15_7
theorem p310u15_5 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨985, 96, by decide⟩ : Q) p310s15_5 = true := ps_chunks_cons p310c15_5 p310u15_6
theorem p310u15_4 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨491, 48, by decide⟩ : Q) p310s15_4 = true := ps_chunks_cons p310c15_4 p310u15_5
theorem p310u15_3 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨979, 96, by decide⟩ : Q) p310s15_3 = true := ps_chunks_cons p310c15_3 p310u15_4
theorem p310u15_2 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨61, 6, by decide⟩ : Q) p310s15_2 = true := ps_chunks_cons p310c15_2 p310u15_3
theorem p310u15_1 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨973, 96, by decide⟩ : Q) p310s15_1 = true := ps_chunks_cons p310c15_1 p310u15_2
theorem p310u15_0 : psChunks p310D p310G p310Y p310k15 (⟨485, 48, by decide⟩ : Q) 1048575 (⟨485, 48, by decide⟩ : Q) p310s15_0 = true := ps_chunks_cons p310c15_0 p310u15_1
theorem p310v15 : psChkB p310D p310G p310Y 1048575 (⟨485, 48, by decide⟩ : Q) p310k15 = true := ps_chkB_mk p310o15 p310u15_0

theorem p310u16_30 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨137, 12, by decide⟩ : Q) p310s16_30 = true := rfl
theorem p310u16_29 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2189, 192, by decide⟩ : Q) p310s16_29 = true := ps_chunks_cons p310c16_29 p310u16_30
theorem p310u16_28 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1093, 96, by decide⟩ : Q) p310s16_28 = true := ps_chunks_cons p310c16_28 p310u16_29
theorem p310u16_27 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2183, 192, by decide⟩ : Q) p310s16_27 = true := ps_chunks_cons p310c16_27 p310u16_28
theorem p310u16_26 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨545, 48, by decide⟩ : Q) p310s16_26 = true := ps_chunks_cons p310c16_26 p310u16_27
theorem p310u16_25 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2177, 192, by decide⟩ : Q) p310s16_25 = true := ps_chunks_cons p310c16_25 p310u16_26
theorem p310u16_24 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1087, 96, by decide⟩ : Q) p310s16_24 = true := ps_chunks_cons p310c16_24 p310u16_25
theorem p310u16_23 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2171, 192, by decide⟩ : Q) p310s16_23 = true := ps_chunks_cons p310c16_23 p310u16_24
theorem p310u16_22 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨271, 24, by decide⟩ : Q) p310s16_22 = true := ps_chunks_cons p310c16_22 p310u16_23
theorem p310u16_21 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2165, 192, by decide⟩ : Q) p310s16_21 = true := ps_chunks_cons p310c16_21 p310u16_22
theorem p310u16_20 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1081, 96, by decide⟩ : Q) p310s16_20 = true := ps_chunks_cons p310c16_20 p310u16_21
theorem p310u16_19 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2159, 192, by decide⟩ : Q) p310s16_19 = true := ps_chunks_cons p310c16_19 p310u16_20
theorem p310u16_18 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨539, 48, by decide⟩ : Q) p310s16_18 = true := ps_chunks_cons p310c16_18 p310u16_19
theorem p310u16_17 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2153, 192, by decide⟩ : Q) p310s16_17 = true := ps_chunks_cons p310c16_17 p310u16_18
theorem p310u16_16 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1075, 96, by decide⟩ : Q) p310s16_16 = true := ps_chunks_cons p310c16_16 p310u16_17
theorem p310u16_15 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2147, 192, by decide⟩ : Q) p310s16_15 = true := ps_chunks_cons p310c16_15 p310u16_16
theorem p310u16_14 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨67, 6, by decide⟩ : Q) p310s16_14 = true := ps_chunks_cons p310c16_14 p310u16_15
theorem p310u16_13 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2141, 192, by decide⟩ : Q) p310s16_13 = true := ps_chunks_cons p310c16_13 p310u16_14
theorem p310u16_12 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1069, 96, by decide⟩ : Q) p310s16_12 = true := ps_chunks_cons p310c16_12 p310u16_13
theorem p310u16_11 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2135, 192, by decide⟩ : Q) p310s16_11 = true := ps_chunks_cons p310c16_11 p310u16_12
theorem p310u16_10 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨533, 48, by decide⟩ : Q) p310s16_10 = true := ps_chunks_cons p310c16_10 p310u16_11
theorem p310u16_9 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2129, 192, by decide⟩ : Q) p310s16_9 = true := ps_chunks_cons p310c16_9 p310u16_10
theorem p310u16_8 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1063, 96, by decide⟩ : Q) p310s16_8 = true := ps_chunks_cons p310c16_8 p310u16_9
theorem p310u16_7 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2123, 192, by decide⟩ : Q) p310s16_7 = true := ps_chunks_cons p310c16_7 p310u16_8
theorem p310u16_6 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨265, 24, by decide⟩ : Q) p310s16_6 = true := ps_chunks_cons p310c16_6 p310u16_7
theorem p310u16_5 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2117, 192, by decide⟩ : Q) p310s16_5 = true := ps_chunks_cons p310c16_5 p310u16_6
theorem p310u16_4 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1057, 96, by decide⟩ : Q) p310s16_4 = true := ps_chunks_cons p310c16_4 p310u16_5
theorem p310u16_3 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2111, 192, by decide⟩ : Q) p310s16_3 = true := ps_chunks_cons p310c16_3 p310u16_4
theorem p310u16_2 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨527, 48, by decide⟩ : Q) p310s16_2 = true := ps_chunks_cons p310c16_2 p310u16_3
theorem p310u16_1 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨2105, 192, by decide⟩ : Q) p310s16_1 = true := ps_chunks_cons p310c16_1 p310u16_2
theorem p310u16_0 : psChunks p310D p310G p310Y p310k16 (⟨1051, 96, by decide⟩ : Q) 1048575 (⟨1051, 96, by decide⟩ : Q) p310s16_0 = true := ps_chunks_cons p310c16_0 p310u16_1
theorem p310v16 : psChkB p310D p310G p310Y 1048575 (⟨1051, 96, by decide⟩ : Q) p310k16 = true := ps_chkB_mk p310o16 p310u16_0

theorem p310u17_30 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨1123, 96, by decide⟩ : Q) p310s17_30 = true := rfl
theorem p310u17_29 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4489, 384, by decide⟩ : Q) p310s17_29 = true := ps_chunks_cons p310c17_29 p310u17_30
theorem p310u17_28 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2243, 192, by decide⟩ : Q) p310s17_28 = true := ps_chunks_cons p310c17_28 p310u17_29
theorem p310u17_27 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4483, 384, by decide⟩ : Q) p310s17_27 = true := ps_chunks_cons p310c17_27 p310u17_28
theorem p310u17_26 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨35, 3, by decide⟩ : Q) p310s17_26 = true := ps_chunks_cons p310c17_26 p310u17_27
theorem p310u17_25 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4477, 384, by decide⟩ : Q) p310s17_25 = true := ps_chunks_cons p310c17_25 p310u17_26
theorem p310u17_24 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2237, 192, by decide⟩ : Q) p310s17_24 = true := ps_chunks_cons p310c17_24 p310u17_25
theorem p310u17_23 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4471, 384, by decide⟩ : Q) p310s17_23 = true := ps_chunks_cons p310c17_23 p310u17_24
theorem p310u17_22 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨1117, 96, by decide⟩ : Q) p310s17_22 = true := ps_chunks_cons p310c17_22 p310u17_23
theorem p310u17_21 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4465, 384, by decide⟩ : Q) p310s17_21 = true := ps_chunks_cons p310c17_21 p310u17_22
theorem p310u17_20 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2231, 192, by decide⟩ : Q) p310s17_20 = true := ps_chunks_cons p310c17_20 p310u17_21
theorem p310u17_19 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4459, 384, by decide⟩ : Q) p310s17_19 = true := ps_chunks_cons p310c17_19 p310u17_20
theorem p310u17_18 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨557, 48, by decide⟩ : Q) p310s17_18 = true := ps_chunks_cons p310c17_18 p310u17_19
theorem p310u17_17 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4453, 384, by decide⟩ : Q) p310s17_17 = true := ps_chunks_cons p310c17_17 p310u17_18
theorem p310u17_16 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2225, 192, by decide⟩ : Q) p310s17_16 = true := ps_chunks_cons p310c17_16 p310u17_17
theorem p310u17_15 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4447, 384, by decide⟩ : Q) p310s17_15 = true := ps_chunks_cons p310c17_15 p310u17_16
theorem p310u17_14 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨1111, 96, by decide⟩ : Q) p310s17_14 = true := ps_chunks_cons p310c17_14 p310u17_15
theorem p310u17_13 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4441, 384, by decide⟩ : Q) p310s17_13 = true := ps_chunks_cons p310c17_13 p310u17_14
theorem p310u17_12 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2219, 192, by decide⟩ : Q) p310s17_12 = true := ps_chunks_cons p310c17_12 p310u17_13
theorem p310u17_11 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4435, 384, by decide⟩ : Q) p310s17_11 = true := ps_chunks_cons p310c17_11 p310u17_12
theorem p310u17_10 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨277, 24, by decide⟩ : Q) p310s17_10 = true := ps_chunks_cons p310c17_10 p310u17_11
theorem p310u17_9 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4429, 384, by decide⟩ : Q) p310s17_9 = true := ps_chunks_cons p310c17_9 p310u17_10
theorem p310u17_8 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2213, 192, by decide⟩ : Q) p310s17_8 = true := ps_chunks_cons p310c17_8 p310u17_9
theorem p310u17_7 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨4423, 384, by decide⟩ : Q) p310s17_7 = true := ps_chunks_cons p310c17_7 p310u17_8
theorem p310u17_6 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨1105, 96, by decide⟩ : Q) p310s17_6 = true := ps_chunks_cons p310c17_6 p310u17_7
theorem p310u17_5 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2207, 192, by decide⟩ : Q) p310s17_5 = true := ps_chunks_cons p310c17_5 p310u17_6
theorem p310u17_4 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨551, 48, by decide⟩ : Q) p310s17_4 = true := ps_chunks_cons p310c17_4 p310u17_5
theorem p310u17_3 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2201, 192, by decide⟩ : Q) p310s17_3 = true := ps_chunks_cons p310c17_3 p310u17_4
theorem p310u17_2 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨1099, 96, by decide⟩ : Q) p310s17_2 = true := ps_chunks_cons p310c17_2 p310u17_3
theorem p310u17_1 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨2195, 192, by decide⟩ : Q) p310s17_1 = true := ps_chunks_cons p310c17_1 p310u17_2
theorem p310u17_0 : psChunks p310D p310G p310Y p310k17 (⟨137, 12, by decide⟩ : Q) 1048575 (⟨137, 12, by decide⟩ : Q) p310s17_0 = true := ps_chunks_cons p310c17_0 p310u17_1
theorem p310v17 : psChkB p310D p310G p310Y 1048575 (⟨137, 12, by decide⟩ : Q) p310k17 = true := ps_chkB_mk p310o17 p310u17_0

theorem p310u18_30 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2291, 192, by decide⟩ : Q) p310s18_30 = true := rfl
theorem p310u18_29 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4579, 384, by decide⟩ : Q) p310s18_29 = true := ps_chunks_cons p310c18_29 p310u18_30
theorem p310u18_28 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨143, 12, by decide⟩ : Q) p310s18_28 = true := ps_chunks_cons p310c18_28 p310u18_29
theorem p310u18_27 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4573, 384, by decide⟩ : Q) p310s18_27 = true := ps_chunks_cons p310c18_27 p310u18_28
theorem p310u18_26 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2285, 192, by decide⟩ : Q) p310s18_26 = true := ps_chunks_cons p310c18_26 p310u18_27
theorem p310u18_25 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4567, 384, by decide⟩ : Q) p310s18_25 = true := ps_chunks_cons p310c18_25 p310u18_26
theorem p310u18_24 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨1141, 96, by decide⟩ : Q) p310s18_24 = true := ps_chunks_cons p310c18_24 p310u18_25
theorem p310u18_23 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4561, 384, by decide⟩ : Q) p310s18_23 = true := ps_chunks_cons p310c18_23 p310u18_24
theorem p310u18_22 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2279, 192, by decide⟩ : Q) p310s18_22 = true := ps_chunks_cons p310c18_22 p310u18_23
theorem p310u18_21 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4555, 384, by decide⟩ : Q) p310s18_21 = true := ps_chunks_cons p310c18_21 p310u18_22
theorem p310u18_20 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨569, 48, by decide⟩ : Q) p310s18_20 = true := ps_chunks_cons p310c18_20 p310u18_21
theorem p310u18_19 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4549, 384, by decide⟩ : Q) p310s18_19 = true := ps_chunks_cons p310c18_19 p310u18_20
theorem p310u18_18 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2273, 192, by decide⟩ : Q) p310s18_18 = true := ps_chunks_cons p310c18_18 p310u18_19
theorem p310u18_17 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4543, 384, by decide⟩ : Q) p310s18_17 = true := ps_chunks_cons p310c18_17 p310u18_18
theorem p310u18_16 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨1135, 96, by decide⟩ : Q) p310s18_16 = true := ps_chunks_cons p310c18_16 p310u18_17
theorem p310u18_15 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4537, 384, by decide⟩ : Q) p310s18_15 = true := ps_chunks_cons p310c18_15 p310u18_16
theorem p310u18_14 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2267, 192, by decide⟩ : Q) p310s18_14 = true := ps_chunks_cons p310c18_14 p310u18_15
theorem p310u18_13 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4531, 384, by decide⟩ : Q) p310s18_13 = true := ps_chunks_cons p310c18_13 p310u18_14
theorem p310u18_12 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨283, 24, by decide⟩ : Q) p310s18_12 = true := ps_chunks_cons p310c18_12 p310u18_13
theorem p310u18_11 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4525, 384, by decide⟩ : Q) p310s18_11 = true := ps_chunks_cons p310c18_11 p310u18_12
theorem p310u18_10 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2261, 192, by decide⟩ : Q) p310s18_10 = true := ps_chunks_cons p310c18_10 p310u18_11
theorem p310u18_9 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4519, 384, by decide⟩ : Q) p310s18_9 = true := ps_chunks_cons p310c18_9 p310u18_10
theorem p310u18_8 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨1129, 96, by decide⟩ : Q) p310s18_8 = true := ps_chunks_cons p310c18_8 p310u18_9
theorem p310u18_7 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4513, 384, by decide⟩ : Q) p310s18_7 = true := ps_chunks_cons p310c18_7 p310u18_8
theorem p310u18_6 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2255, 192, by decide⟩ : Q) p310s18_6 = true := ps_chunks_cons p310c18_6 p310u18_7
theorem p310u18_5 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4507, 384, by decide⟩ : Q) p310s18_5 = true := ps_chunks_cons p310c18_5 p310u18_6
theorem p310u18_4 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨563, 48, by decide⟩ : Q) p310s18_4 = true := ps_chunks_cons p310c18_4 p310u18_5
theorem p310u18_3 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4501, 384, by decide⟩ : Q) p310s18_3 = true := ps_chunks_cons p310c18_3 p310u18_4
theorem p310u18_2 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨2249, 192, by decide⟩ : Q) p310s18_2 = true := ps_chunks_cons p310c18_2 p310u18_3
theorem p310u18_1 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨4495, 384, by decide⟩ : Q) p310s18_1 = true := ps_chunks_cons p310c18_1 p310u18_2
theorem p310u18_0 : psChunks p310D p310G p310Y p310k18 (⟨1123, 96, by decide⟩ : Q) 1048575 (⟨1123, 96, by decide⟩ : Q) p310s18_0 = true := ps_chunks_cons p310c18_0 p310u18_1
theorem p310v18 : psChkB p310D p310G p310Y 1048575 (⟨1123, 96, by decide⟩ : Q) p310k18 = true := ps_chkB_mk p310o18 p310u18_0

theorem p310u19_30 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨73, 6, by decide⟩ : Q) p310s19_30 = true := rfl
theorem p310u19_29 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4669, 384, by decide⟩ : Q) p310s19_29 = true := ps_chunks_cons p310c19_29 p310u19_30
theorem p310u19_28 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2333, 192, by decide⟩ : Q) p310s19_28 = true := ps_chunks_cons p310c19_28 p310u19_29
theorem p310u19_27 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4663, 384, by decide⟩ : Q) p310s19_27 = true := ps_chunks_cons p310c19_27 p310u19_28
theorem p310u19_26 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨1165, 96, by decide⟩ : Q) p310s19_26 = true := ps_chunks_cons p310c19_26 p310u19_27
theorem p310u19_25 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4657, 384, by decide⟩ : Q) p310s19_25 = true := ps_chunks_cons p310c19_25 p310u19_26
theorem p310u19_24 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2327, 192, by decide⟩ : Q) p310s19_24 = true := ps_chunks_cons p310c19_24 p310u19_25
theorem p310u19_23 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4651, 384, by decide⟩ : Q) p310s19_23 = true := ps_chunks_cons p310c19_23 p310u19_24
theorem p310u19_22 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨581, 48, by decide⟩ : Q) p310s19_22 = true := ps_chunks_cons p310c19_22 p310u19_23
theorem p310u19_21 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4645, 384, by decide⟩ : Q) p310s19_21 = true := ps_chunks_cons p310c19_21 p310u19_22
theorem p310u19_20 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2321, 192, by decide⟩ : Q) p310s19_20 = true := ps_chunks_cons p310c19_20 p310u19_21
theorem p310u19_19 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4639, 384, by decide⟩ : Q) p310s19_19 = true := ps_chunks_cons p310c19_19 p310u19_20
theorem p310u19_18 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨1159, 96, by decide⟩ : Q) p310s19_18 = true := ps_chunks_cons p310c19_18 p310u19_19
theorem p310u19_17 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4633, 384, by decide⟩ : Q) p310s19_17 = true := ps_chunks_cons p310c19_17 p310u19_18
theorem p310u19_16 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2315, 192, by decide⟩ : Q) p310s19_16 = true := ps_chunks_cons p310c19_16 p310u19_17
theorem p310u19_15 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4627, 384, by decide⟩ : Q) p310s19_15 = true := ps_chunks_cons p310c19_15 p310u19_16
theorem p310u19_14 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨289, 24, by decide⟩ : Q) p310s19_14 = true := ps_chunks_cons p310c19_14 p310u19_15
theorem p310u19_13 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4621, 384, by decide⟩ : Q) p310s19_13 = true := ps_chunks_cons p310c19_13 p310u19_14
theorem p310u19_12 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2309, 192, by decide⟩ : Q) p310s19_12 = true := ps_chunks_cons p310c19_12 p310u19_13
theorem p310u19_11 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4615, 384, by decide⟩ : Q) p310s19_11 = true := ps_chunks_cons p310c19_11 p310u19_12
theorem p310u19_10 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨1153, 96, by decide⟩ : Q) p310s19_10 = true := ps_chunks_cons p310c19_10 p310u19_11
theorem p310u19_9 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4609, 384, by decide⟩ : Q) p310s19_9 = true := ps_chunks_cons p310c19_9 p310u19_10
theorem p310u19_8 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2303, 192, by decide⟩ : Q) p310s19_8 = true := ps_chunks_cons p310c19_8 p310u19_9
theorem p310u19_7 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4603, 384, by decide⟩ : Q) p310s19_7 = true := ps_chunks_cons p310c19_7 p310u19_8
theorem p310u19_6 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨575, 48, by decide⟩ : Q) p310s19_6 = true := ps_chunks_cons p310c19_6 p310u19_7
theorem p310u19_5 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4597, 384, by decide⟩ : Q) p310s19_5 = true := ps_chunks_cons p310c19_5 p310u19_6
theorem p310u19_4 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2297, 192, by decide⟩ : Q) p310s19_4 = true := ps_chunks_cons p310c19_4 p310u19_5
theorem p310u19_3 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4591, 384, by decide⟩ : Q) p310s19_3 = true := ps_chunks_cons p310c19_3 p310u19_4
theorem p310u19_2 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨1147, 96, by decide⟩ : Q) p310s19_2 = true := ps_chunks_cons p310c19_2 p310u19_3
theorem p310u19_1 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨4585, 384, by decide⟩ : Q) p310s19_1 = true := ps_chunks_cons p310c19_1 p310u19_2
theorem p310u19_0 : psChunks p310D p310G p310Y p310k19 (⟨2291, 192, by decide⟩ : Q) 1048575 (⟨2291, 192, by decide⟩ : Q) p310s19_0 = true := ps_chunks_cons p310c19_0 p310u19_1
theorem p310v19 : psChkB p310D p310G p310Y 1048575 (⟨2291, 192, by decide⟩ : Q) p310k19 = true := ps_chkB_mk p310o19 p310u19_0

theorem p310u20_30 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨2375, 192, by decide⟩ : Q) p310s20_30 = true := rfl
theorem p310u20_29 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨9497, 768, by decide⟩ : Q) p310s20_29 = true := ps_chunks_cons p310c20_29 p310u20_30
theorem p310u20_28 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4747, 384, by decide⟩ : Q) p310s20_28 = true := ps_chunks_cons p310c20_28 p310u20_29
theorem p310u20_27 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨9491, 768, by decide⟩ : Q) p310s20_27 = true := ps_chunks_cons p310c20_27 p310u20_28
theorem p310u20_26 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨593, 48, by decide⟩ : Q) p310s20_26 = true := ps_chunks_cons p310c20_26 p310u20_27
theorem p310u20_25 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨9485, 768, by decide⟩ : Q) p310s20_25 = true := ps_chunks_cons p310c20_25 p310u20_26
theorem p310u20_24 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4741, 384, by decide⟩ : Q) p310s20_24 = true := ps_chunks_cons p310c20_24 p310u20_25
theorem p310u20_23 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨9479, 768, by decide⟩ : Q) p310s20_23 = true := ps_chunks_cons p310c20_23 p310u20_24
theorem p310u20_22 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨2369, 192, by decide⟩ : Q) p310s20_22 = true := ps_chunks_cons p310c20_22 p310u20_23
theorem p310u20_21 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4735, 384, by decide⟩ : Q) p310s20_21 = true := ps_chunks_cons p310c20_21 p310u20_22
theorem p310u20_20 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨1183, 96, by decide⟩ : Q) p310s20_20 = true := ps_chunks_cons p310c20_20 p310u20_21
theorem p310u20_19 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4729, 384, by decide⟩ : Q) p310s20_19 = true := ps_chunks_cons p310c20_19 p310u20_20
theorem p310u20_18 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨2363, 192, by decide⟩ : Q) p310s20_18 = true := ps_chunks_cons p310c20_18 p310u20_19
theorem p310u20_17 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4723, 384, by decide⟩ : Q) p310s20_17 = true := ps_chunks_cons p310c20_17 p310u20_18
theorem p310u20_16 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨295, 24, by decide⟩ : Q) p310s20_16 = true := ps_chunks_cons p310c20_16 p310u20_17
theorem p310u20_15 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4717, 384, by decide⟩ : Q) p310s20_15 = true := ps_chunks_cons p310c20_15 p310u20_16
theorem p310u20_14 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨2357, 192, by decide⟩ : Q) p310s20_14 = true := ps_chunks_cons p310c20_14 p310u20_15
theorem p310u20_13 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4711, 384, by decide⟩ : Q) p310s20_13 = true := ps_chunks_cons p310c20_13 p310u20_14
theorem p310u20_12 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨1177, 96, by decide⟩ : Q) p310s20_12 = true := ps_chunks_cons p310c20_12 p310u20_13
theorem p310u20_11 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4705, 384, by decide⟩ : Q) p310s20_11 = true := ps_chunks_cons p310c20_11 p310u20_12
theorem p310u20_10 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨2351, 192, by decide⟩ : Q) p310s20_10 = true := ps_chunks_cons p310c20_10 p310u20_11
theorem p310u20_9 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4699, 384, by decide⟩ : Q) p310s20_9 = true := ps_chunks_cons p310c20_9 p310u20_10
theorem p310u20_8 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨587, 48, by decide⟩ : Q) p310s20_8 = true := ps_chunks_cons p310c20_8 p310u20_9
theorem p310u20_7 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4693, 384, by decide⟩ : Q) p310s20_7 = true := ps_chunks_cons p310c20_7 p310u20_8
theorem p310u20_6 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨2345, 192, by decide⟩ : Q) p310s20_6 = true := ps_chunks_cons p310c20_6 p310u20_7
theorem p310u20_5 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4687, 384, by decide⟩ : Q) p310s20_5 = true := ps_chunks_cons p310c20_5 p310u20_6
theorem p310u20_4 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨1171, 96, by decide⟩ : Q) p310s20_4 = true := ps_chunks_cons p310c20_4 p310u20_5
theorem p310u20_3 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4681, 384, by decide⟩ : Q) p310s20_3 = true := ps_chunks_cons p310c20_3 p310u20_4
theorem p310u20_2 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨2339, 192, by decide⟩ : Q) p310s20_2 = true := ps_chunks_cons p310c20_2 p310u20_3
theorem p310u20_1 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨4675, 384, by decide⟩ : Q) p310s20_1 = true := ps_chunks_cons p310c20_1 p310u20_2
theorem p310u20_0 : psChunks p310D p310G p310Y p310k20 (⟨73, 6, by decide⟩ : Q) 1048575 (⟨73, 6, by decide⟩ : Q) p310s20_0 = true := ps_chunks_cons p310c20_0 p310u20_1
theorem p310v20 : psChkB p310D p310G p310Y 1048575 (⟨73, 6, by decide⟩ : Q) p310k20 = true := ps_chkB_mk p310o20 p310u20_0

theorem p310u21_30 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4795, 384, by decide⟩ : Q) p310s21_30 = true := rfl
theorem p310u21_29 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9587, 768, by decide⟩ : Q) p310s21_29 = true := ps_chunks_cons p310c21_29 p310u21_30
theorem p310u21_28 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨599, 48, by decide⟩ : Q) p310s21_28 = true := ps_chunks_cons p310c21_28 p310u21_29
theorem p310u21_27 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9581, 768, by decide⟩ : Q) p310s21_27 = true := ps_chunks_cons p310c21_27 p310u21_28
theorem p310u21_26 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4789, 384, by decide⟩ : Q) p310s21_26 = true := ps_chunks_cons p310c21_26 p310u21_27
theorem p310u21_25 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9575, 768, by decide⟩ : Q) p310s21_25 = true := ps_chunks_cons p310c21_25 p310u21_26
theorem p310u21_24 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨2393, 192, by decide⟩ : Q) p310s21_24 = true := ps_chunks_cons p310c21_24 p310u21_25
theorem p310u21_23 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9569, 768, by decide⟩ : Q) p310s21_23 = true := ps_chunks_cons p310c21_23 p310u21_24
theorem p310u21_22 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4783, 384, by decide⟩ : Q) p310s21_22 = true := ps_chunks_cons p310c21_22 p310u21_23
theorem p310u21_21 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9563, 768, by decide⟩ : Q) p310s21_21 = true := ps_chunks_cons p310c21_21 p310u21_22
theorem p310u21_20 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨1195, 96, by decide⟩ : Q) p310s21_20 = true := ps_chunks_cons p310c21_20 p310u21_21
theorem p310u21_19 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9557, 768, by decide⟩ : Q) p310s21_19 = true := ps_chunks_cons p310c21_19 p310u21_20
theorem p310u21_18 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4777, 384, by decide⟩ : Q) p310s21_18 = true := ps_chunks_cons p310c21_18 p310u21_19
theorem p310u21_17 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9551, 768, by decide⟩ : Q) p310s21_17 = true := ps_chunks_cons p310c21_17 p310u21_18
theorem p310u21_16 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨2387, 192, by decide⟩ : Q) p310s21_16 = true := ps_chunks_cons p310c21_16 p310u21_17
theorem p310u21_15 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9545, 768, by decide⟩ : Q) p310s21_15 = true := ps_chunks_cons p310c21_15 p310u21_16
theorem p310u21_14 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4771, 384, by decide⟩ : Q) p310s21_14 = true := ps_chunks_cons p310c21_14 p310u21_15
theorem p310u21_13 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9539, 768, by decide⟩ : Q) p310s21_13 = true := ps_chunks_cons p310c21_13 p310u21_14
theorem p310u21_12 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨149, 12, by decide⟩ : Q) p310s21_12 = true := ps_chunks_cons p310c21_12 p310u21_13
theorem p310u21_11 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9533, 768, by decide⟩ : Q) p310s21_11 = true := ps_chunks_cons p310c21_11 p310u21_12
theorem p310u21_10 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4765, 384, by decide⟩ : Q) p310s21_10 = true := ps_chunks_cons p310c21_10 p310u21_11
theorem p310u21_9 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9527, 768, by decide⟩ : Q) p310s21_9 = true := ps_chunks_cons p310c21_9 p310u21_10
theorem p310u21_8 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨2381, 192, by decide⟩ : Q) p310s21_8 = true := ps_chunks_cons p310c21_8 p310u21_9
theorem p310u21_7 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9521, 768, by decide⟩ : Q) p310s21_7 = true := ps_chunks_cons p310c21_7 p310u21_8
theorem p310u21_6 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4759, 384, by decide⟩ : Q) p310s21_6 = true := ps_chunks_cons p310c21_6 p310u21_7
theorem p310u21_5 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9515, 768, by decide⟩ : Q) p310s21_5 = true := ps_chunks_cons p310c21_5 p310u21_6
theorem p310u21_4 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨1189, 96, by decide⟩ : Q) p310s21_4 = true := ps_chunks_cons p310c21_4 p310u21_5
theorem p310u21_3 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9509, 768, by decide⟩ : Q) p310s21_3 = true := ps_chunks_cons p310c21_3 p310u21_4
theorem p310u21_2 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨4753, 384, by decide⟩ : Q) p310s21_2 = true := ps_chunks_cons p310c21_2 p310u21_3
theorem p310u21_1 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨9503, 768, by decide⟩ : Q) p310s21_1 = true := ps_chunks_cons p310c21_1 p310u21_2
theorem p310u21_0 : psChunks p310D p310G p310Y p310k21 (⟨2375, 192, by decide⟩ : Q) 1048575 (⟨2375, 192, by decide⟩ : Q) p310s21_0 = true := ps_chunks_cons p310c21_0 p310u21_1
theorem p310v21 : psChkB p310D p310G p310Y 1048575 (⟨2375, 192, by decide⟩ : Q) p310k21 = true := ps_chkB_mk p310o21 p310u21_0

theorem p310u22_30 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨605, 48, by decide⟩ : Q) p310s22_30 = true := rfl
theorem p310u22_29 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9677, 768, by decide⟩ : Q) p310s22_29 = true := ps_chunks_cons p310c22_29 p310u22_30
theorem p310u22_28 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4837, 384, by decide⟩ : Q) p310s22_28 = true := ps_chunks_cons p310c22_28 p310u22_29
theorem p310u22_27 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9671, 768, by decide⟩ : Q) p310s22_27 = true := ps_chunks_cons p310c22_27 p310u22_28
theorem p310u22_26 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨2417, 192, by decide⟩ : Q) p310s22_26 = true := ps_chunks_cons p310c22_26 p310u22_27
theorem p310u22_25 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9665, 768, by decide⟩ : Q) p310s22_25 = true := ps_chunks_cons p310c22_25 p310u22_26
theorem p310u22_24 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4831, 384, by decide⟩ : Q) p310s22_24 = true := ps_chunks_cons p310c22_24 p310u22_25
theorem p310u22_23 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9659, 768, by decide⟩ : Q) p310s22_23 = true := ps_chunks_cons p310c22_23 p310u22_24
theorem p310u22_22 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨1207, 96, by decide⟩ : Q) p310s22_22 = true := ps_chunks_cons p310c22_22 p310u22_23
theorem p310u22_21 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9653, 768, by decide⟩ : Q) p310s22_21 = true := ps_chunks_cons p310c22_21 p310u22_22
theorem p310u22_20 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4825, 384, by decide⟩ : Q) p310s22_20 = true := ps_chunks_cons p310c22_20 p310u22_21
theorem p310u22_19 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9647, 768, by decide⟩ : Q) p310s22_19 = true := ps_chunks_cons p310c22_19 p310u22_20
theorem p310u22_18 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨2411, 192, by decide⟩ : Q) p310s22_18 = true := ps_chunks_cons p310c22_18 p310u22_19
theorem p310u22_17 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9641, 768, by decide⟩ : Q) p310s22_17 = true := ps_chunks_cons p310c22_17 p310u22_18
theorem p310u22_16 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4819, 384, by decide⟩ : Q) p310s22_16 = true := ps_chunks_cons p310c22_16 p310u22_17
theorem p310u22_15 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9635, 768, by decide⟩ : Q) p310s22_15 = true := ps_chunks_cons p310c22_15 p310u22_16
theorem p310u22_14 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨301, 24, by decide⟩ : Q) p310s22_14 = true := ps_chunks_cons p310c22_14 p310u22_15
theorem p310u22_13 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9629, 768, by decide⟩ : Q) p310s22_13 = true := ps_chunks_cons p310c22_13 p310u22_14
theorem p310u22_12 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4813, 384, by decide⟩ : Q) p310s22_12 = true := ps_chunks_cons p310c22_12 p310u22_13
theorem p310u22_11 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9623, 768, by decide⟩ : Q) p310s22_11 = true := ps_chunks_cons p310c22_11 p310u22_12
theorem p310u22_10 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨2405, 192, by decide⟩ : Q) p310s22_10 = true := ps_chunks_cons p310c22_10 p310u22_11
theorem p310u22_9 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9617, 768, by decide⟩ : Q) p310s22_9 = true := ps_chunks_cons p310c22_9 p310u22_10
theorem p310u22_8 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4807, 384, by decide⟩ : Q) p310s22_8 = true := ps_chunks_cons p310c22_8 p310u22_9
theorem p310u22_7 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9611, 768, by decide⟩ : Q) p310s22_7 = true := ps_chunks_cons p310c22_7 p310u22_8
theorem p310u22_6 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨1201, 96, by decide⟩ : Q) p310s22_6 = true := ps_chunks_cons p310c22_6 p310u22_7
theorem p310u22_5 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9605, 768, by decide⟩ : Q) p310s22_5 = true := ps_chunks_cons p310c22_5 p310u22_6
theorem p310u22_4 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4801, 384, by decide⟩ : Q) p310s22_4 = true := ps_chunks_cons p310c22_4 p310u22_5
theorem p310u22_3 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9599, 768, by decide⟩ : Q) p310s22_3 = true := ps_chunks_cons p310c22_3 p310u22_4
theorem p310u22_2 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨2399, 192, by decide⟩ : Q) p310s22_2 = true := ps_chunks_cons p310c22_2 p310u22_3
theorem p310u22_1 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨9593, 768, by decide⟩ : Q) p310s22_1 = true := ps_chunks_cons p310c22_1 p310u22_2
theorem p310u22_0 : psChunks p310D p310G p310Y p310k22 (⟨4795, 384, by decide⟩ : Q) 1048575 (⟨4795, 384, by decide⟩ : Q) p310s22_0 = true := ps_chunks_cons p310c22_0 p310u22_1
theorem p310v22 : psChkB p310D p310G p310Y 1048575 (⟨4795, 384, by decide⟩ : Q) p310k22 = true := ps_chkB_mk p310o22 p310u22_0

theorem p310u23_30 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨307, 24, by decide⟩ : Q) p310s23_30 = true := rfl
theorem p310u23_29 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4909, 384, by decide⟩ : Q) p310s23_29 = true := ps_chunks_cons p310c23_29 p310u23_30
theorem p310u23_28 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨2453, 192, by decide⟩ : Q) p310s23_28 = true := ps_chunks_cons p310c23_28 p310u23_29
theorem p310u23_27 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4903, 384, by decide⟩ : Q) p310s23_27 = true := ps_chunks_cons p310c23_27 p310u23_28
theorem p310u23_26 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨1225, 96, by decide⟩ : Q) p310s23_26 = true := ps_chunks_cons p310c23_26 p310u23_27
theorem p310u23_25 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4897, 384, by decide⟩ : Q) p310s23_25 = true := ps_chunks_cons p310c23_25 p310u23_26
theorem p310u23_24 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨2447, 192, by decide⟩ : Q) p310s23_24 = true := ps_chunks_cons p310c23_24 p310u23_25
theorem p310u23_23 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4891, 384, by decide⟩ : Q) p310s23_23 = true := ps_chunks_cons p310c23_23 p310u23_24
theorem p310u23_22 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨611, 48, by decide⟩ : Q) p310s23_22 = true := ps_chunks_cons p310c23_22 p310u23_23
theorem p310u23_21 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4885, 384, by decide⟩ : Q) p310s23_21 = true := ps_chunks_cons p310c23_21 p310u23_22
theorem p310u23_20 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨2441, 192, by decide⟩ : Q) p310s23_20 = true := ps_chunks_cons p310c23_20 p310u23_21
theorem p310u23_19 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4879, 384, by decide⟩ : Q) p310s23_19 = true := ps_chunks_cons p310c23_19 p310u23_20
theorem p310u23_18 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨1219, 96, by decide⟩ : Q) p310s23_18 = true := ps_chunks_cons p310c23_18 p310u23_19
theorem p310u23_17 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4873, 384, by decide⟩ : Q) p310s23_17 = true := ps_chunks_cons p310c23_17 p310u23_18
theorem p310u23_16 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨2435, 192, by decide⟩ : Q) p310s23_16 = true := ps_chunks_cons p310c23_16 p310u23_17
theorem p310u23_15 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4867, 384, by decide⟩ : Q) p310s23_15 = true := ps_chunks_cons p310c23_15 p310u23_16
theorem p310u23_14 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨38, 3, by decide⟩ : Q) p310s23_14 = true := ps_chunks_cons p310c23_14 p310u23_15
theorem p310u23_13 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4861, 384, by decide⟩ : Q) p310s23_13 = true := ps_chunks_cons p310c23_13 p310u23_14
theorem p310u23_12 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨2429, 192, by decide⟩ : Q) p310s23_12 = true := ps_chunks_cons p310c23_12 p310u23_13
theorem p310u23_11 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨9713, 768, by decide⟩ : Q) p310s23_11 = true := ps_chunks_cons p310c23_11 p310u23_12
theorem p310u23_10 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4855, 384, by decide⟩ : Q) p310s23_10 = true := ps_chunks_cons p310c23_10 p310u23_11
theorem p310u23_9 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨9707, 768, by decide⟩ : Q) p310s23_9 = true := ps_chunks_cons p310c23_9 p310u23_10
theorem p310u23_8 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨1213, 96, by decide⟩ : Q) p310s23_8 = true := ps_chunks_cons p310c23_8 p310u23_9
theorem p310u23_7 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨9701, 768, by decide⟩ : Q) p310s23_7 = true := ps_chunks_cons p310c23_7 p310u23_8
theorem p310u23_6 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4849, 384, by decide⟩ : Q) p310s23_6 = true := ps_chunks_cons p310c23_6 p310u23_7
theorem p310u23_5 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨9695, 768, by decide⟩ : Q) p310s23_5 = true := ps_chunks_cons p310c23_5 p310u23_6
theorem p310u23_4 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨2423, 192, by decide⟩ : Q) p310s23_4 = true := ps_chunks_cons p310c23_4 p310u23_5
theorem p310u23_3 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨9689, 768, by decide⟩ : Q) p310s23_3 = true := ps_chunks_cons p310c23_3 p310u23_4
theorem p310u23_2 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨4843, 384, by decide⟩ : Q) p310s23_2 = true := ps_chunks_cons p310c23_2 p310u23_3
theorem p310u23_1 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨9683, 768, by decide⟩ : Q) p310s23_1 = true := ps_chunks_cons p310c23_1 p310u23_2
theorem p310u23_0 : psChunks p310D p310G p310Y p310k23 (⟨605, 48, by decide⟩ : Q) 1048575 (⟨605, 48, by decide⟩ : Q) p310s23_0 = true := ps_chunks_cons p310c23_0 p310u23_1
theorem p310v23 : psChkB p310D p310G p310Y 1048575 (⟨605, 48, by decide⟩ : Q) p310k23 = true := ps_chkB_mk p310o23 p310u23_0

theorem p310u24_30 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨2525, 192, by decide⟩ : Q) p310s24_30 = true := rfl
theorem p310u24_29 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5047, 384, by decide⟩ : Q) p310s24_29 = true := ps_chunks_cons p310c24_29 p310u24_30
theorem p310u24_28 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨1261, 96, by decide⟩ : Q) p310s24_28 = true := ps_chunks_cons p310c24_28 p310u24_29
theorem p310u24_27 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5041, 384, by decide⟩ : Q) p310s24_27 = true := ps_chunks_cons p310c24_27 p310u24_28
theorem p310u24_26 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨2519, 192, by decide⟩ : Q) p310s24_26 = true := ps_chunks_cons p310c24_26 p310u24_27
theorem p310u24_25 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5035, 384, by decide⟩ : Q) p310s24_25 = true := ps_chunks_cons p310c24_25 p310u24_26
theorem p310u24_24 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨629, 48, by decide⟩ : Q) p310s24_24 = true := ps_chunks_cons p310c24_24 p310u24_25
theorem p310u24_23 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5029, 384, by decide⟩ : Q) p310s24_23 = true := ps_chunks_cons p310c24_23 p310u24_24
theorem p310u24_22 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨2513, 192, by decide⟩ : Q) p310s24_22 = true := ps_chunks_cons p310c24_22 p310u24_23
theorem p310u24_21 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5023, 384, by decide⟩ : Q) p310s24_21 = true := ps_chunks_cons p310c24_21 p310u24_22
theorem p310u24_20 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨1255, 96, by decide⟩ : Q) p310s24_20 = true := ps_chunks_cons p310c24_20 p310u24_21
theorem p310u24_19 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5017, 384, by decide⟩ : Q) p310s24_19 = true := ps_chunks_cons p310c24_19 p310u24_20
theorem p310u24_18 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨2507, 192, by decide⟩ : Q) p310s24_18 = true := ps_chunks_cons p310c24_18 p310u24_19
theorem p310u24_17 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5011, 384, by decide⟩ : Q) p310s24_17 = true := ps_chunks_cons p310c24_17 p310u24_18
theorem p310u24_16 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨5005, 384, by decide⟩ : Q) p310s24_16 = true := ps_chunks_cons p310c24_16 p310u24_17
theorem p310u24_15 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4999, 384, by decide⟩ : Q) p310s24_15 = true := ps_chunks_cons p310c24_15 p310u24_16
theorem p310u24_14 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4993, 384, by decide⟩ : Q) p310s24_14 = true := ps_chunks_cons p310c24_14 p310u24_15
theorem p310u24_13 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4987, 384, by decide⟩ : Q) p310s24_13 = true := ps_chunks_cons p310c24_13 p310u24_14
theorem p310u24_12 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4981, 384, by decide⟩ : Q) p310s24_12 = true := ps_chunks_cons p310c24_12 p310u24_13
theorem p310u24_11 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4975, 384, by decide⟩ : Q) p310s24_11 = true := ps_chunks_cons p310c24_11 p310u24_12
theorem p310u24_10 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4969, 384, by decide⟩ : Q) p310s24_10 = true := ps_chunks_cons p310c24_10 p310u24_11
theorem p310u24_9 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4963, 384, by decide⟩ : Q) p310s24_9 = true := ps_chunks_cons p310c24_9 p310u24_10
theorem p310u24_8 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4957, 384, by decide⟩ : Q) p310s24_8 = true := ps_chunks_cons p310c24_8 p310u24_9
theorem p310u24_7 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4951, 384, by decide⟩ : Q) p310s24_7 = true := ps_chunks_cons p310c24_7 p310u24_8
theorem p310u24_6 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4945, 384, by decide⟩ : Q) p310s24_6 = true := ps_chunks_cons p310c24_6 p310u24_7
theorem p310u24_5 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4939, 384, by decide⟩ : Q) p310s24_5 = true := ps_chunks_cons p310c24_5 p310u24_6
theorem p310u24_4 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4933, 384, by decide⟩ : Q) p310s24_4 = true := ps_chunks_cons p310c24_4 p310u24_5
theorem p310u24_3 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4927, 384, by decide⟩ : Q) p310s24_3 = true := ps_chunks_cons p310c24_3 p310u24_4
theorem p310u24_2 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4921, 384, by decide⟩ : Q) p310s24_2 = true := ps_chunks_cons p310c24_2 p310u24_3
theorem p310u24_1 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨4915, 384, by decide⟩ : Q) p310s24_1 = true := ps_chunks_cons p310c24_1 p310u24_2
theorem p310u24_0 : psChunks p310D p310G p310Y p310k24 (⟨307, 24, by decide⟩ : Q) 1048575 (⟨307, 24, by decide⟩ : Q) p310s24_0 = true := ps_chunks_cons p310c24_0 p310u24_1
theorem p310v24 : psChkB p310D p310G p310Y 1048575 (⟨307, 24, by decide⟩ : Q) p310k24 = true := ps_chkB_mk p310o24 p310u24_0

theorem p310u25_30 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨20377, 1536, by decide⟩ : Q) p310s25_30 = true := rfl
theorem p310u25_29 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10187, 768, by decide⟩ : Q) p310s25_29 = true := ps_chunks_cons p310c25_29 p310u25_30
theorem p310u25_28 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨20371, 1536, by decide⟩ : Q) p310s25_28 = true := ps_chunks_cons p310c25_28 p310u25_29
theorem p310u25_27 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨1273, 96, by decide⟩ : Q) p310s25_27 = true := ps_chunks_cons p310c25_27 p310u25_28
theorem p310u25_26 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨20365, 1536, by decide⟩ : Q) p310s25_26 = true := ps_chunks_cons p310c25_26 p310u25_27
theorem p310u25_25 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10181, 768, by decide⟩ : Q) p310s25_25 = true := ps_chunks_cons p310c25_25 p310u25_26
theorem p310u25_24 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨20359, 1536, by decide⟩ : Q) p310s25_24 = true := ps_chunks_cons p310c25_24 p310u25_25
theorem p310u25_23 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨5089, 384, by decide⟩ : Q) p310s25_23 = true := ps_chunks_cons p310c25_23 p310u25_24
theorem p310u25_22 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨20353, 1536, by decide⟩ : Q) p310s25_22 = true := ps_chunks_cons p310c25_22 p310u25_23
theorem p310u25_21 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10175, 768, by decide⟩ : Q) p310s25_21 = true := ps_chunks_cons p310c25_21 p310u25_22
theorem p310u25_20 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨2543, 192, by decide⟩ : Q) p310s25_20 = true := ps_chunks_cons p310c25_20 p310u25_21
theorem p310u25_19 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10169, 768, by decide⟩ : Q) p310s25_19 = true := ps_chunks_cons p310c25_19 p310u25_20
theorem p310u25_18 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨5083, 384, by decide⟩ : Q) p310s25_18 = true := ps_chunks_cons p310c25_18 p310u25_19
theorem p310u25_17 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10163, 768, by decide⟩ : Q) p310s25_17 = true := ps_chunks_cons p310c25_17 p310u25_18
theorem p310u25_16 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨635, 48, by decide⟩ : Q) p310s25_16 = true := ps_chunks_cons p310c25_16 p310u25_17
theorem p310u25_15 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10157, 768, by decide⟩ : Q) p310s25_15 = true := ps_chunks_cons p310c25_15 p310u25_16
theorem p310u25_14 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨5077, 384, by decide⟩ : Q) p310s25_14 = true := ps_chunks_cons p310c25_14 p310u25_15
theorem p310u25_13 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10151, 768, by decide⟩ : Q) p310s25_13 = true := ps_chunks_cons p310c25_13 p310u25_14
theorem p310u25_12 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨2537, 192, by decide⟩ : Q) p310s25_12 = true := ps_chunks_cons p310c25_12 p310u25_13
theorem p310u25_11 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10145, 768, by decide⟩ : Q) p310s25_11 = true := ps_chunks_cons p310c25_11 p310u25_12
theorem p310u25_10 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨5071, 384, by decide⟩ : Q) p310s25_10 = true := ps_chunks_cons p310c25_10 p310u25_11
theorem p310u25_9 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10139, 768, by decide⟩ : Q) p310s25_9 = true := ps_chunks_cons p310c25_9 p310u25_10
theorem p310u25_8 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨1267, 96, by decide⟩ : Q) p310s25_8 = true := ps_chunks_cons p310c25_8 p310u25_9
theorem p310u25_7 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10133, 768, by decide⟩ : Q) p310s25_7 = true := ps_chunks_cons p310c25_7 p310u25_8
theorem p310u25_6 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨5065, 384, by decide⟩ : Q) p310s25_6 = true := ps_chunks_cons p310c25_6 p310u25_7
theorem p310u25_5 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨10127, 768, by decide⟩ : Q) p310s25_5 = true := ps_chunks_cons p310c25_5 p310u25_6
theorem p310u25_4 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨2531, 192, by decide⟩ : Q) p310s25_4 = true := ps_chunks_cons p310c25_4 p310u25_5
theorem p310u25_3 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨5059, 384, by decide⟩ : Q) p310s25_3 = true := ps_chunks_cons p310c25_3 p310u25_4
theorem p310u25_2 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨79, 6, by decide⟩ : Q) p310s25_2 = true := ps_chunks_cons p310c25_2 p310u25_3
theorem p310u25_1 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨5053, 384, by decide⟩ : Q) p310s25_1 = true := ps_chunks_cons p310c25_1 p310u25_2
theorem p310u25_0 : psChunks p310D p310G p310Y p310k25 (⟨2525, 192, by decide⟩ : Q) 1048575 (⟨2525, 192, by decide⟩ : Q) p310s25_0 = true := ps_chunks_cons p310c25_0 p310u25_1
theorem p310v25 : psChkB p310D p310G p310Y 1048575 (⟨2525, 192, by decide⟩ : Q) p310k25 = true := ps_chkB_mk p310o25 p310u25_0

theorem p310u26_30 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10235, 768, by decide⟩ : Q) p310s26_30 = true := rfl
theorem p310u26_29 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨1279, 96, by decide⟩ : Q) p310s26_29 = true := ps_chunks_cons p310c26_29 p310u26_30
theorem p310u26_28 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20461, 1536, by decide⟩ : Q) p310s26_28 = true := ps_chunks_cons p310c26_28 p310u26_29
theorem p310u26_27 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10229, 768, by decide⟩ : Q) p310s26_27 = true := ps_chunks_cons p310c26_27 p310u26_28
theorem p310u26_26 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20455, 1536, by decide⟩ : Q) p310s26_26 = true := ps_chunks_cons p310c26_26 p310u26_27
theorem p310u26_25 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨5113, 384, by decide⟩ : Q) p310s26_25 = true := ps_chunks_cons p310c26_25 p310u26_26
theorem p310u26_24 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20449, 1536, by decide⟩ : Q) p310s26_24 = true := ps_chunks_cons p310c26_24 p310u26_25
theorem p310u26_23 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10223, 768, by decide⟩ : Q) p310s26_23 = true := ps_chunks_cons p310c26_23 p310u26_24
theorem p310u26_22 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20443, 1536, by decide⟩ : Q) p310s26_22 = true := ps_chunks_cons p310c26_22 p310u26_23
theorem p310u26_21 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨2555, 192, by decide⟩ : Q) p310s26_21 = true := ps_chunks_cons p310c26_21 p310u26_22
theorem p310u26_20 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20437, 1536, by decide⟩ : Q) p310s26_20 = true := ps_chunks_cons p310c26_20 p310u26_21
theorem p310u26_19 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10217, 768, by decide⟩ : Q) p310s26_19 = true := ps_chunks_cons p310c26_19 p310u26_20
theorem p310u26_18 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20431, 1536, by decide⟩ : Q) p310s26_18 = true := ps_chunks_cons p310c26_18 p310u26_19
theorem p310u26_17 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨5107, 384, by decide⟩ : Q) p310s26_17 = true := ps_chunks_cons p310c26_17 p310u26_18
theorem p310u26_16 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20425, 1536, by decide⟩ : Q) p310s26_16 = true := ps_chunks_cons p310c26_16 p310u26_17
theorem p310u26_15 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10211, 768, by decide⟩ : Q) p310s26_15 = true := ps_chunks_cons p310c26_15 p310u26_16
theorem p310u26_14 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20419, 1536, by decide⟩ : Q) p310s26_14 = true := ps_chunks_cons p310c26_14 p310u26_15
theorem p310u26_13 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨319, 24, by decide⟩ : Q) p310s26_13 = true := ps_chunks_cons p310c26_13 p310u26_14
theorem p310u26_12 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20413, 1536, by decide⟩ : Q) p310s26_12 = true := ps_chunks_cons p310c26_12 p310u26_13
theorem p310u26_11 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10205, 768, by decide⟩ : Q) p310s26_11 = true := ps_chunks_cons p310c26_11 p310u26_12
theorem p310u26_10 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20407, 1536, by decide⟩ : Q) p310s26_10 = true := ps_chunks_cons p310c26_10 p310u26_11
theorem p310u26_9 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨5101, 384, by decide⟩ : Q) p310s26_9 = true := ps_chunks_cons p310c26_9 p310u26_10
theorem p310u26_8 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20401, 1536, by decide⟩ : Q) p310s26_8 = true := ps_chunks_cons p310c26_8 p310u26_9
theorem p310u26_7 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10199, 768, by decide⟩ : Q) p310s26_7 = true := ps_chunks_cons p310c26_7 p310u26_8
theorem p310u26_6 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20395, 1536, by decide⟩ : Q) p310s26_6 = true := ps_chunks_cons p310c26_6 p310u26_7
theorem p310u26_5 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨2549, 192, by decide⟩ : Q) p310s26_5 = true := ps_chunks_cons p310c26_5 p310u26_6
theorem p310u26_4 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20389, 1536, by decide⟩ : Q) p310s26_4 = true := ps_chunks_cons p310c26_4 p310u26_5
theorem p310u26_3 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨10193, 768, by decide⟩ : Q) p310s26_3 = true := ps_chunks_cons p310c26_3 p310u26_4
theorem p310u26_2 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20383, 1536, by decide⟩ : Q) p310s26_2 = true := ps_chunks_cons p310c26_2 p310u26_3
theorem p310u26_1 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨5095, 384, by decide⟩ : Q) p310s26_1 = true := ps_chunks_cons p310c26_1 p310u26_2
theorem p310u26_0 : psChunks p310D p310G p310Y p310k26 (⟨20377, 1536, by decide⟩ : Q) 1048575 (⟨20377, 1536, by decide⟩ : Q) p310s26_0 = true := ps_chunks_cons p310c26_0 p310u26_1
theorem p310v26 : psChkB p310D p310G p310Y 1048575 (⟨20377, 1536, by decide⟩ : Q) p310k26 = true := ps_chkB_mk p310o26 p310u26_0

theorem p310u27_23 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨1291, 96, by decide⟩ : Q) p310s27_23 = true := rfl
theorem p310u27_22 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10325, 768, by decide⟩ : Q) p310s27_22 = true := ps_chunks_cons p310c27_22 p310u27_23
theorem p310u27_21 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10319, 768, by decide⟩ : Q) p310s27_21 = true := ps_chunks_cons p310c27_21 p310u27_22
theorem p310u27_20 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10313, 768, by decide⟩ : Q) p310s27_20 = true := ps_chunks_cons p310c27_20 p310u27_21
theorem p310u27_19 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10307, 768, by decide⟩ : Q) p310s27_19 = true := ps_chunks_cons p310c27_19 p310u27_20
theorem p310u27_18 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10301, 768, by decide⟩ : Q) p310s27_18 = true := ps_chunks_cons p310c27_18 p310u27_19
theorem p310u27_17 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10295, 768, by decide⟩ : Q) p310s27_17 = true := ps_chunks_cons p310c27_17 p310u27_18
theorem p310u27_16 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10289, 768, by decide⟩ : Q) p310s27_16 = true := ps_chunks_cons p310c27_16 p310u27_17
theorem p310u27_15 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10283, 768, by decide⟩ : Q) p310s27_15 = true := ps_chunks_cons p310c27_15 p310u27_16
theorem p310u27_14 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10277, 768, by decide⟩ : Q) p310s27_14 = true := ps_chunks_cons p310c27_14 p310u27_15
theorem p310u27_13 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨5137, 384, by decide⟩ : Q) p310s27_13 = true := ps_chunks_cons p310c27_13 p310u27_14
theorem p310u27_12 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10271, 768, by decide⟩ : Q) p310s27_12 = true := ps_chunks_cons p310c27_12 p310u27_13
theorem p310u27_11 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨2567, 192, by decide⟩ : Q) p310s27_11 = true := ps_chunks_cons p310c27_11 p310u27_12
theorem p310u27_10 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10265, 768, by decide⟩ : Q) p310s27_10 = true := ps_chunks_cons p310c27_10 p310u27_11
theorem p310u27_9 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨5131, 384, by decide⟩ : Q) p310s27_9 = true := ps_chunks_cons p310c27_9 p310u27_10
theorem p310u27_8 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10259, 768, by decide⟩ : Q) p310s27_8 = true := ps_chunks_cons p310c27_8 p310u27_9
theorem p310u27_7 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨641, 48, by decide⟩ : Q) p310s27_7 = true := ps_chunks_cons p310c27_7 p310u27_8
theorem p310u27_6 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10253, 768, by decide⟩ : Q) p310s27_6 = true := ps_chunks_cons p310c27_6 p310u27_7
theorem p310u27_5 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨5125, 384, by decide⟩ : Q) p310s27_5 = true := ps_chunks_cons p310c27_5 p310u27_6
theorem p310u27_4 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10247, 768, by decide⟩ : Q) p310s27_4 = true := ps_chunks_cons p310c27_4 p310u27_5
theorem p310u27_3 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨2561, 192, by decide⟩ : Q) p310s27_3 = true := ps_chunks_cons p310c27_3 p310u27_4
theorem p310u27_2 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10241, 768, by decide⟩ : Q) p310s27_2 = true := ps_chunks_cons p310c27_2 p310u27_3
theorem p310u27_1 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨5119, 384, by decide⟩ : Q) p310s27_1 = true := ps_chunks_cons p310c27_1 p310u27_2
theorem p310u27_0 : psChunks p310D p310G p310Y p310k27 (⟨10235, 768, by decide⟩ : Q) 1048575 (⟨10235, 768, by decide⟩ : Q) p310s27_0 = true := ps_chunks_cons p310c27_0 p310u27_1
theorem p310v27 : psChkB p310D p310G p310Y 1048575 (⟨10235, 768, by decide⟩ : Q) p310k27 = true := ps_chkB_mk p310o27 p310u27_0

theorem p310u28_19 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5257, 384, by decide⟩ : Q) p310s28_19 = true := rfl
theorem p310u28_18 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5251, 384, by decide⟩ : Q) p310s28_18 = true := ps_chunks_cons p310c28_18 p310u28_19
theorem p310u28_17 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5245, 384, by decide⟩ : Q) p310s28_17 = true := ps_chunks_cons p310c28_17 p310u28_18
theorem p310u28_16 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5239, 384, by decide⟩ : Q) p310s28_16 = true := ps_chunks_cons p310c28_16 p310u28_17
theorem p310u28_15 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5233, 384, by decide⟩ : Q) p310s28_15 = true := ps_chunks_cons p310c28_15 p310u28_16
theorem p310u28_14 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5227, 384, by decide⟩ : Q) p310s28_14 = true := ps_chunks_cons p310c28_14 p310u28_15
theorem p310u28_13 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5221, 384, by decide⟩ : Q) p310s28_13 = true := ps_chunks_cons p310c28_13 p310u28_14
theorem p310u28_12 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5215, 384, by decide⟩ : Q) p310s28_12 = true := ps_chunks_cons p310c28_12 p310u28_13
theorem p310u28_11 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5209, 384, by decide⟩ : Q) p310s28_11 = true := ps_chunks_cons p310c28_11 p310u28_12
theorem p310u28_10 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5203, 384, by decide⟩ : Q) p310s28_10 = true := ps_chunks_cons p310c28_10 p310u28_11
theorem p310u28_9 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5197, 384, by decide⟩ : Q) p310s28_9 = true := ps_chunks_cons p310c28_9 p310u28_10
theorem p310u28_8 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5191, 384, by decide⟩ : Q) p310s28_8 = true := ps_chunks_cons p310c28_8 p310u28_9
theorem p310u28_7 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5185, 384, by decide⟩ : Q) p310s28_7 = true := ps_chunks_cons p310c28_7 p310u28_8
theorem p310u28_6 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨2591, 192, by decide⟩ : Q) p310s28_6 = true := ps_chunks_cons p310c28_6 p310u28_7
theorem p310u28_5 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5179, 384, by decide⟩ : Q) p310s28_5 = true := ps_chunks_cons p310c28_5 p310u28_6
theorem p310u28_4 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨647, 48, by decide⟩ : Q) p310s28_4 = true := ps_chunks_cons p310c28_4 p310u28_5
theorem p310u28_3 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5173, 384, by decide⟩ : Q) p310s28_3 = true := ps_chunks_cons p310c28_3 p310u28_4
theorem p310u28_2 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨2585, 192, by decide⟩ : Q) p310s28_2 = true := ps_chunks_cons p310c28_2 p310u28_3
theorem p310u28_1 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨5167, 384, by decide⟩ : Q) p310s28_1 = true := ps_chunks_cons p310c28_1 p310u28_2
theorem p310u28_0 : psChunks p310D p310G p310Y p310k28 (⟨1291, 96, by decide⟩ : Q) 1048575 (⟨1291, 96, by decide⟩ : Q) p310s28_0 = true := ps_chunks_cons p310c28_0 p310u28_1
theorem p310v28 : psChkB p310D p310G p310Y 1048575 (⟨1291, 96, by decide⟩ : Q) p310k28 = true := ps_chkB_mk p310o28 p310u28_0

theorem p310u29_21 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5443, 384, by decide⟩ : Q) p310s29_21 = true := rfl
theorem p310u29_20 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5431, 384, by decide⟩ : Q) p310s29_20 = true := ps_chunks_cons p310c29_20 p310u29_21
theorem p310u29_19 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5419, 384, by decide⟩ : Q) p310s29_19 = true := ps_chunks_cons p310c29_19 p310u29_20
theorem p310u29_18 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5407, 384, by decide⟩ : Q) p310s29_18 = true := ps_chunks_cons p310c29_18 p310u29_19
theorem p310u29_17 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5395, 384, by decide⟩ : Q) p310s29_17 = true := ps_chunks_cons p310c29_17 p310u29_18
theorem p310u29_16 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5383, 384, by decide⟩ : Q) p310s29_16 = true := ps_chunks_cons p310c29_16 p310u29_17
theorem p310u29_15 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5371, 384, by decide⟩ : Q) p310s29_15 = true := ps_chunks_cons p310c29_15 p310u29_16
theorem p310u29_14 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5359, 384, by decide⟩ : Q) p310s29_14 = true := ps_chunks_cons p310c29_14 p310u29_15
theorem p310u29_13 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5347, 384, by decide⟩ : Q) p310s29_13 = true := ps_chunks_cons p310c29_13 p310u29_14
theorem p310u29_12 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5335, 384, by decide⟩ : Q) p310s29_12 = true := ps_chunks_cons p310c29_12 p310u29_13
theorem p310u29_11 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5323, 384, by decide⟩ : Q) p310s29_11 = true := ps_chunks_cons p310c29_11 p310u29_12
theorem p310u29_10 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5317, 384, by decide⟩ : Q) p310s29_10 = true := ps_chunks_cons p310c29_10 p310u29_11
theorem p310u29_9 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5311, 384, by decide⟩ : Q) p310s29_9 = true := ps_chunks_cons p310c29_9 p310u29_10
theorem p310u29_8 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5305, 384, by decide⟩ : Q) p310s29_8 = true := ps_chunks_cons p310c29_8 p310u29_9
theorem p310u29_7 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5299, 384, by decide⟩ : Q) p310s29_7 = true := ps_chunks_cons p310c29_7 p310u29_8
theorem p310u29_6 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5293, 384, by decide⟩ : Q) p310s29_6 = true := ps_chunks_cons p310c29_6 p310u29_7
theorem p310u29_5 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5287, 384, by decide⟩ : Q) p310s29_5 = true := ps_chunks_cons p310c29_5 p310u29_6
theorem p310u29_4 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5281, 384, by decide⟩ : Q) p310s29_4 = true := ps_chunks_cons p310c29_4 p310u29_5
theorem p310u29_3 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5275, 384, by decide⟩ : Q) p310s29_3 = true := ps_chunks_cons p310c29_3 p310u29_4
theorem p310u29_2 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5269, 384, by decide⟩ : Q) p310s29_2 = true := ps_chunks_cons p310c29_2 p310u29_3
theorem p310u29_1 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5263, 384, by decide⟩ : Q) p310s29_1 = true := ps_chunks_cons p310c29_1 p310u29_2
theorem p310u29_0 : psChunks p310D p310G p310Y p310k29 (⟨5257, 384, by decide⟩ : Q) 1048575 (⟨5257, 384, by decide⟩ : Q) p310s29_0 = true := ps_chunks_cons p310c29_0 p310u29_1
theorem p310v29 : psChkB p310D p310G p310Y 1048575 (⟨5257, 384, by decide⟩ : Q) p310k29 = true := ps_chkB_mk p310o29 p310u29_0

theorem p310u30_14 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5815, 384, by decide⟩ : Q) p310s30_14 = true := rfl
theorem p310u30_13 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5779, 384, by decide⟩ : Q) p310s30_13 = true := ps_chunks_cons p310c30_13 p310u30_14
theorem p310u30_12 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5731, 384, by decide⟩ : Q) p310s30_12 = true := ps_chunks_cons p310c30_12 p310u30_13
theorem p310u30_11 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5683, 384, by decide⟩ : Q) p310s30_11 = true := ps_chunks_cons p310c30_11 p310u30_12
theorem p310u30_10 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5635, 384, by decide⟩ : Q) p310s30_10 = true := ps_chunks_cons p310c30_10 p310u30_11
theorem p310u30_9 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5611, 384, by decide⟩ : Q) p310s30_9 = true := ps_chunks_cons p310c30_9 p310u30_10
theorem p310u30_8 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5587, 384, by decide⟩ : Q) p310s30_8 = true := ps_chunks_cons p310c30_8 p310u30_9
theorem p310u30_7 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5563, 384, by decide⟩ : Q) p310s30_7 = true := ps_chunks_cons p310c30_7 p310u30_8
theorem p310u30_6 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5539, 384, by decide⟩ : Q) p310s30_6 = true := ps_chunks_cons p310c30_6 p310u30_7
theorem p310u30_5 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5515, 384, by decide⟩ : Q) p310s30_5 = true := ps_chunks_cons p310c30_5 p310u30_6
theorem p310u30_4 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5491, 384, by decide⟩ : Q) p310s30_4 = true := ps_chunks_cons p310c30_4 p310u30_5
theorem p310u30_3 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5479, 384, by decide⟩ : Q) p310s30_3 = true := ps_chunks_cons p310c30_3 p310u30_4
theorem p310u30_2 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5467, 384, by decide⟩ : Q) p310s30_2 = true := ps_chunks_cons p310c30_2 p310u30_3
theorem p310u30_1 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5455, 384, by decide⟩ : Q) p310s30_1 = true := ps_chunks_cons p310c30_1 p310u30_2
theorem p310u30_0 : psChunks p310D p310G p310Y p310k30 (⟨5443, 384, by decide⟩ : Q) 1048575 (⟨5443, 384, by decide⟩ : Q) p310s30_0 = true := ps_chunks_cons p310c30_0 p310u30_1
theorem p310v30 : psChkB p310D p310G p310Y 1048575 (⟨5443, 384, by decide⟩ : Q) p310k30 = true := ps_chkB_mk p310o30 p310u30_0

theorem p310u31_12 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6455, 384, by decide⟩ : Q) p310s31_12 = true := rfl
theorem p310u31_11 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6439, 384, by decide⟩ : Q) p310s31_11 = true := ps_chunks_cons p310c31_11 p310u31_12
theorem p310u31_10 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6391, 384, by decide⟩ : Q) p310s31_10 = true := ps_chunks_cons p310c31_10 p310u31_11
theorem p310u31_9 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6343, 384, by decide⟩ : Q) p310s31_9 = true := ps_chunks_cons p310c31_9 p310u31_10
theorem p310u31_8 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6295, 384, by decide⟩ : Q) p310s31_8 = true := ps_chunks_cons p310c31_8 p310u31_9
theorem p310u31_7 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6247, 384, by decide⟩ : Q) p310s31_7 = true := ps_chunks_cons p310c31_7 p310u31_8
theorem p310u31_6 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6199, 384, by decide⟩ : Q) p310s31_6 = true := ps_chunks_cons p310c31_6 p310u31_7
theorem p310u31_5 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6151, 384, by decide⟩ : Q) p310s31_5 = true := ps_chunks_cons p310c31_5 p310u31_6
theorem p310u31_4 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6103, 384, by decide⟩ : Q) p310s31_4 = true := ps_chunks_cons p310c31_4 p310u31_5
theorem p310u31_3 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨6055, 384, by decide⟩ : Q) p310s31_3 = true := ps_chunks_cons p310c31_3 p310u31_4
theorem p310u31_2 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨5959, 384, by decide⟩ : Q) p310s31_2 = true := ps_chunks_cons p310c31_2 p310u31_3
theorem p310u31_1 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨5863, 384, by decide⟩ : Q) p310s31_1 = true := ps_chunks_cons p310c31_1 p310u31_2
theorem p310u31_0 : psChunks p310D p310G p310Y p310k31 (⟨5815, 384, by decide⟩ : Q) 1048575 (⟨5815, 384, by decide⟩ : Q) p310s31_0 = true := ps_chunks_cons p310c31_0 p310u31_1
theorem p310v31 : psChkB p310D p310G p310Y 1048575 (⟨5815, 384, by decide⟩ : Q) p310k31 = true := ps_chkB_mk p310o31 p310u31_0

theorem p310u32_30 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6863, 384, by decide⟩ : Q) p310s32_30 = true := rfl
theorem p310u32_29 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6857, 384, by decide⟩ : Q) p310s32_29 = true := ps_chunks_cons p310c32_29 p310u32_30
theorem p310u32_28 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6851, 384, by decide⟩ : Q) p310s32_28 = true := ps_chunks_cons p310c32_28 p310u32_29
theorem p310u32_27 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6845, 384, by decide⟩ : Q) p310s32_27 = true := ps_chunks_cons p310c32_27 p310u32_28
theorem p310u32_26 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6839, 384, by decide⟩ : Q) p310s32_26 = true := ps_chunks_cons p310c32_26 p310u32_27
theorem p310u32_25 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6833, 384, by decide⟩ : Q) p310s32_25 = true := ps_chunks_cons p310c32_25 p310u32_26
theorem p310u32_24 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6827, 384, by decide⟩ : Q) p310s32_24 = true := ps_chunks_cons p310c32_24 p310u32_25
theorem p310u32_23 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6821, 384, by decide⟩ : Q) p310s32_23 = true := ps_chunks_cons p310c32_23 p310u32_24
theorem p310u32_22 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6815, 384, by decide⟩ : Q) p310s32_22 = true := ps_chunks_cons p310c32_22 p310u32_23
theorem p310u32_21 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6809, 384, by decide⟩ : Q) p310s32_21 = true := ps_chunks_cons p310c32_21 p310u32_22
theorem p310u32_20 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6803, 384, by decide⟩ : Q) p310s32_20 = true := ps_chunks_cons p310c32_20 p310u32_21
theorem p310u32_19 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6791, 384, by decide⟩ : Q) p310s32_19 = true := ps_chunks_cons p310c32_19 p310u32_20
theorem p310u32_18 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6779, 384, by decide⟩ : Q) p310s32_18 = true := ps_chunks_cons p310c32_18 p310u32_19
theorem p310u32_17 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6767, 384, by decide⟩ : Q) p310s32_17 = true := ps_chunks_cons p310c32_17 p310u32_18
theorem p310u32_16 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6755, 384, by decide⟩ : Q) p310s32_16 = true := ps_chunks_cons p310c32_16 p310u32_17
theorem p310u32_15 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6743, 384, by decide⟩ : Q) p310s32_15 = true := ps_chunks_cons p310c32_15 p310u32_16
theorem p310u32_14 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6731, 384, by decide⟩ : Q) p310s32_14 = true := ps_chunks_cons p310c32_14 p310u32_15
theorem p310u32_13 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6719, 384, by decide⟩ : Q) p310s32_13 = true := ps_chunks_cons p310c32_13 p310u32_14
theorem p310u32_12 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6707, 384, by decide⟩ : Q) p310s32_12 = true := ps_chunks_cons p310c32_12 p310u32_13
theorem p310u32_11 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6695, 384, by decide⟩ : Q) p310s32_11 = true := ps_chunks_cons p310c32_11 p310u32_12
theorem p310u32_10 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6683, 384, by decide⟩ : Q) p310s32_10 = true := ps_chunks_cons p310c32_10 p310u32_11
theorem p310u32_9 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6671, 384, by decide⟩ : Q) p310s32_9 = true := ps_chunks_cons p310c32_9 p310u32_10
theorem p310u32_8 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6647, 384, by decide⟩ : Q) p310s32_8 = true := ps_chunks_cons p310c32_8 p310u32_9
theorem p310u32_7 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6623, 384, by decide⟩ : Q) p310s32_7 = true := ps_chunks_cons p310c32_7 p310u32_8
theorem p310u32_6 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6599, 384, by decide⟩ : Q) p310s32_6 = true := ps_chunks_cons p310c32_6 p310u32_7
theorem p310u32_5 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6575, 384, by decide⟩ : Q) p310s32_5 = true := ps_chunks_cons p310c32_5 p310u32_6
theorem p310u32_4 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6551, 384, by decide⟩ : Q) p310s32_4 = true := ps_chunks_cons p310c32_4 p310u32_5
theorem p310u32_3 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6527, 384, by decide⟩ : Q) p310s32_3 = true := ps_chunks_cons p310c32_3 p310u32_4
theorem p310u32_2 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6503, 384, by decide⟩ : Q) p310s32_2 = true := ps_chunks_cons p310c32_2 p310u32_3
theorem p310u32_1 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6479, 384, by decide⟩ : Q) p310s32_1 = true := ps_chunks_cons p310c32_1 p310u32_2
theorem p310u32_0 : psChunks p310D p310G p310Y p310k32 (⟨6455, 384, by decide⟩ : Q) 1048575 (⟨6455, 384, by decide⟩ : Q) p310s32_0 = true := ps_chunks_cons p310c32_0 p310u32_1
theorem p310v32 : psChkB p310D p310G p310Y 1048575 (⟨6455, 384, by decide⟩ : Q) p310k32 = true := ps_chkB_mk p310o32 p310u32_0

theorem p310u33_19 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨2501, 128, by decide⟩ : Q) p310s33_19 = true := rfl
theorem p310u33_18 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7403, 384, by decide⟩ : Q) p310s33_18 = true := ps_chunks_cons p310c33_18 p310u33_19
theorem p310u33_17 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7307, 384, by decide⟩ : Q) p310s33_17 = true := ps_chunks_cons p310c33_17 p310u33_18
theorem p310u33_16 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7211, 384, by decide⟩ : Q) p310s33_16 = true := ps_chunks_cons p310c33_16 p310u33_17
theorem p310u33_15 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7163, 384, by decide⟩ : Q) p310s33_15 = true := ps_chunks_cons p310c33_15 p310u33_16
theorem p310u33_14 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7115, 384, by decide⟩ : Q) p310s33_14 = true := ps_chunks_cons p310c33_14 p310u33_15
theorem p310u33_13 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7067, 384, by decide⟩ : Q) p310s33_13 = true := ps_chunks_cons p310c33_13 p310u33_14
theorem p310u33_12 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7043, 384, by decide⟩ : Q) p310s33_12 = true := ps_chunks_cons p310c33_12 p310u33_13
theorem p310u33_11 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨7019, 384, by decide⟩ : Q) p310s33_11 = true := ps_chunks_cons p310c33_11 p310u33_12
theorem p310u33_10 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6995, 384, by decide⟩ : Q) p310s33_10 = true := ps_chunks_cons p310c33_10 p310u33_11
theorem p310u33_9 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6971, 384, by decide⟩ : Q) p310s33_9 = true := ps_chunks_cons p310c33_9 p310u33_10
theorem p310u33_8 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6959, 384, by decide⟩ : Q) p310s33_8 = true := ps_chunks_cons p310c33_8 p310u33_9
theorem p310u33_7 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6947, 384, by decide⟩ : Q) p310s33_7 = true := ps_chunks_cons p310c33_7 p310u33_8
theorem p310u33_6 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6935, 384, by decide⟩ : Q) p310s33_6 = true := ps_chunks_cons p310c33_6 p310u33_7
theorem p310u33_5 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6923, 384, by decide⟩ : Q) p310s33_5 = true := ps_chunks_cons p310c33_5 p310u33_6
theorem p310u33_4 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6911, 384, by decide⟩ : Q) p310s33_4 = true := ps_chunks_cons p310c33_4 p310u33_5
theorem p310u33_3 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6899, 384, by decide⟩ : Q) p310s33_3 = true := ps_chunks_cons p310c33_3 p310u33_4
theorem p310u33_2 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6887, 384, by decide⟩ : Q) p310s33_2 = true := ps_chunks_cons p310c33_2 p310u33_3
theorem p310u33_1 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6875, 384, by decide⟩ : Q) p310s33_1 = true := ps_chunks_cons p310c33_1 p310u33_2
theorem p310u33_0 : psChunks p310D p310G p310Y p310k33 (⟨6863, 384, by decide⟩ : Q) 1048575 (⟨6863, 384, by decide⟩ : Q) p310s33_0 = true := ps_chunks_cons p310c33_0 p310u33_1
theorem p310v33 : psChkB p310D p310G p310Y 1048575 (⟨6863, 384, by decide⟩ : Q) p310k33 = true := ps_chkB_mk p310o33 p310u33_0

theorem p310u34_4 : psChunks p310D p310G p310Y p310k34 (⟨2501, 128, by decide⟩ : Q) 1048575 (⟨8143, 384, by decide⟩ : Q) p310s34_4 = true := rfl
theorem p310u34_3 : psChunks p310D p310G p310Y p310k34 (⟨2501, 128, by decide⟩ : Q) 1048575 (⟨2693, 128, by decide⟩ : Q) p310s34_3 = true := ps_chunks_cons p310c34_3 p310u34_4
theorem p310u34_2 : psChunks p310D p310G p310Y p310k34 (⟨2501, 128, by decide⟩ : Q) 1048575 (⟨2629, 128, by decide⟩ : Q) p310s34_2 = true := ps_chunks_cons p310c34_2 p310u34_3
theorem p310u34_1 : psChunks p310D p310G p310Y p310k34 (⟨2501, 128, by decide⟩ : Q) 1048575 (⟨2565, 128, by decide⟩ : Q) p310s34_1 = true := ps_chunks_cons p310c34_1 p310u34_2
theorem p310u34_0 : psChunks p310D p310G p310Y p310k34 (⟨2501, 128, by decide⟩ : Q) 1048575 (⟨2501, 128, by decide⟩ : Q) p310s34_0 = true := ps_chunks_cons p310c34_0 p310u34_1
theorem p310v34 : psChkB p310D p310G p310Y 1048575 (⟨2501, 128, by decide⟩ : Q) p310k34 = true := ps_chkB_mk p310o34 p310u34_0

theorem p310u35_4 : psChunks p310D p310G p310Y p310k35 (⟨8143, 384, by decide⟩ : Q) 1048575 (⟨8783, 384, by decide⟩ : Q) p310s35_4 = true := rfl
theorem p310u35_3 : psChunks p310D p310G p310Y p310k35 (⟨8143, 384, by decide⟩ : Q) 1048575 (⟨8719, 384, by decide⟩ : Q) p310s35_3 = true := ps_chunks_cons p310c35_3 p310u35_4
theorem p310u35_2 : psChunks p310D p310G p310Y p310k35 (⟨8143, 384, by decide⟩ : Q) 1048575 (⟨8527, 384, by decide⟩ : Q) p310s35_2 = true := ps_chunks_cons p310c35_2 p310u35_3
theorem p310u35_1 : psChunks p310D p310G p310Y p310k35 (⟨8143, 384, by decide⟩ : Q) 1048575 (⟨8335, 384, by decide⟩ : Q) p310s35_1 = true := ps_chunks_cons p310c35_1 p310u35_2
theorem p310u35_0 : psChunks p310D p310G p310Y p310k35 (⟨8143, 384, by decide⟩ : Q) 1048575 (⟨8143, 384, by decide⟩ : Q) p310s35_0 = true := ps_chunks_cons p310c35_0 p310u35_1
theorem p310v35 : psChkB p310D p310G p310Y 1048575 (⟨8143, 384, by decide⟩ : Q) p310k35 = true := ps_chkB_mk p310o35 p310u35_0

theorem p310u36_4 : psChunks p310D p310G p310Y p310k36 (⟨8783, 384, by decide⟩ : Q) 1048575 (⟨3141, 128, by decide⟩ : Q) p310s36_4 = true := rfl
theorem p310u36_3 : psChunks p310D p310G p310Y p310k36 (⟨8783, 384, by decide⟩ : Q) 1048575 (⟨9359, 384, by decide⟩ : Q) p310s36_3 = true := ps_chunks_cons p310c36_3 p310u36_4
theorem p310u36_2 : psChunks p310D p310G p310Y p310k36 (⟨8783, 384, by decide⟩ : Q) 1048575 (⟨9167, 384, by decide⟩ : Q) p310s36_2 = true := ps_chunks_cons p310c36_2 p310u36_3
theorem p310u36_1 : psChunks p310D p310G p310Y p310k36 (⟨8783, 384, by decide⟩ : Q) 1048575 (⟨8975, 384, by decide⟩ : Q) p310s36_1 = true := ps_chunks_cons p310c36_1 p310u36_2
theorem p310u36_0 : psChunks p310D p310G p310Y p310k36 (⟨8783, 384, by decide⟩ : Q) 1048575 (⟨8783, 384, by decide⟩ : Q) p310s36_0 = true := ps_chunks_cons p310c36_0 p310u36_1
theorem p310v36 : psChkB p310D p310G p310Y 1048575 (⟨8783, 384, by decide⟩ : Q) p310k36 = true := ps_chkB_mk p310o36 p310u36_0

theorem p310u37_4 : psChunks p310D p310G p310Y p310k37 (⟨3141, 128, by decide⟩ : Q) 1048575 (⟨10063, 384, by decide⟩ : Q) p310s37_4 = true := rfl
theorem p310u37_3 : psChunks p310D p310G p310Y p310k37 (⟨3141, 128, by decide⟩ : Q) 1048575 (⟨3333, 128, by decide⟩ : Q) p310s37_3 = true := ps_chunks_cons p310c37_3 p310u37_4
theorem p310u37_2 : psChunks p310D p310G p310Y p310k37 (⟨3141, 128, by decide⟩ : Q) 1048575 (⟨3269, 128, by decide⟩ : Q) p310s37_2 = true := ps_chunks_cons p310c37_2 p310u37_3
theorem p310u37_1 : psChunks p310D p310G p310Y p310k37 (⟨3141, 128, by decide⟩ : Q) 1048575 (⟨3205, 128, by decide⟩ : Q) p310s37_1 = true := ps_chunks_cons p310c37_1 p310u37_2
theorem p310u37_0 : psChunks p310D p310G p310Y p310k37 (⟨3141, 128, by decide⟩ : Q) 1048575 (⟨3141, 128, by decide⟩ : Q) p310s37_0 = true := ps_chunks_cons p310c37_0 p310u37_1
theorem p310v37 : psChkB p310D p310G p310Y 1048575 (⟨3141, 128, by decide⟩ : Q) p310k37 = true := ps_chkB_mk p310o37 p310u37_0

theorem p310u38_4 : psChunks p310D p310G p310Y p310k38 (⟨10063, 384, by decide⟩ : Q) 1048575 (⟨10703, 384, by decide⟩ : Q) p310s38_4 = true := rfl
theorem p310u38_3 : psChunks p310D p310G p310Y p310k38 (⟨10063, 384, by decide⟩ : Q) 1048575 (⟨10639, 384, by decide⟩ : Q) p310s38_3 = true := ps_chunks_cons p310c38_3 p310u38_4
theorem p310u38_2 : psChunks p310D p310G p310Y p310k38 (⟨10063, 384, by decide⟩ : Q) 1048575 (⟨10447, 384, by decide⟩ : Q) p310s38_2 = true := ps_chunks_cons p310c38_2 p310u38_3
theorem p310u38_1 : psChunks p310D p310G p310Y p310k38 (⟨10063, 384, by decide⟩ : Q) 1048575 (⟨10255, 384, by decide⟩ : Q) p310s38_1 = true := ps_chunks_cons p310c38_1 p310u38_2
theorem p310u38_0 : psChunks p310D p310G p310Y p310k38 (⟨10063, 384, by decide⟩ : Q) 1048575 (⟨10063, 384, by decide⟩ : Q) p310s38_0 = true := ps_chunks_cons p310c38_0 p310u38_1
theorem p310v38 : psChkB p310D p310G p310Y 1048575 (⟨10063, 384, by decide⟩ : Q) p310k38 = true := ps_chkB_mk p310o38 p310u38_0

theorem p310u39_12 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨3781, 128, by decide⟩ : Q) p310s39_12 = true := rfl
theorem p310u39_11 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨11231, 384, by decide⟩ : Q) p310s39_11 = true := ps_chunks_cons p310c39_11 p310u39_12
theorem p310u39_10 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨11135, 384, by decide⟩ : Q) p310s39_10 = true := ps_chunks_cons p310c39_10 p310u39_11
theorem p310u39_9 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨11087, 384, by decide⟩ : Q) p310s39_9 = true := ps_chunks_cons p310c39_9 p310u39_10
theorem p310u39_8 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨11063, 384, by decide⟩ : Q) p310s39_8 = true := ps_chunks_cons p310c39_8 p310u39_9
theorem p310u39_7 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨11051, 384, by decide⟩ : Q) p310s39_7 = true := ps_chunks_cons p310c39_7 p310u39_8
theorem p310u39_6 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨11039, 384, by decide⟩ : Q) p310s39_6 = true := ps_chunks_cons p310c39_6 p310u39_7
theorem p310u39_5 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨11015, 384, by decide⟩ : Q) p310s39_5 = true := ps_chunks_cons p310c39_5 p310u39_6
theorem p310u39_4 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨10991, 384, by decide⟩ : Q) p310s39_4 = true := ps_chunks_cons p310c39_4 p310u39_5
theorem p310u39_3 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨10943, 384, by decide⟩ : Q) p310s39_3 = true := ps_chunks_cons p310c39_3 p310u39_4
theorem p310u39_2 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨10895, 384, by decide⟩ : Q) p310s39_2 = true := ps_chunks_cons p310c39_2 p310u39_3
theorem p310u39_1 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨10799, 384, by decide⟩ : Q) p310s39_1 = true := ps_chunks_cons p310c39_1 p310u39_2
theorem p310u39_0 : psChunks p310D p310G p310Y p310k39 (⟨10703, 384, by decide⟩ : Q) 1048575 (⟨10703, 384, by decide⟩ : Q) p310s39_0 = true := ps_chunks_cons p310c39_0 p310u39_1
theorem p310v39 : psChkB p310D p310G p310Y 1048575 (⟨10703, 384, by decide⟩ : Q) p310k39 = true := ps_chkB_mk p310o39 p310u39_0

theorem p310u40_4 : psChunks p310D p310G p310Y p310k40 (⟨3781, 128, by decide⟩ : Q) 1048575 (⟨11983, 384, by decide⟩ : Q) p310s40_4 = true := rfl
theorem p310u40_3 : psChunks p310D p310G p310Y p310k40 (⟨3781, 128, by decide⟩ : Q) 1048575 (⟨3973, 128, by decide⟩ : Q) p310s40_3 = true := ps_chunks_cons p310c40_3 p310u40_4
theorem p310u40_2 : psChunks p310D p310G p310Y p310k40 (⟨3781, 128, by decide⟩ : Q) 1048575 (⟨3909, 128, by decide⟩ : Q) p310s40_2 = true := ps_chunks_cons p310c40_2 p310u40_3
theorem p310u40_1 : psChunks p310D p310G p310Y p310k40 (⟨3781, 128, by decide⟩ : Q) 1048575 (⟨3845, 128, by decide⟩ : Q) p310s40_1 = true := ps_chunks_cons p310c40_1 p310u40_2
theorem p310u40_0 : psChunks p310D p310G p310Y p310k40 (⟨3781, 128, by decide⟩ : Q) 1048575 (⟨3781, 128, by decide⟩ : Q) p310s40_0 = true := ps_chunks_cons p310c40_0 p310u40_1
theorem p310v40 : psChkB p310D p310G p310Y 1048575 (⟨3781, 128, by decide⟩ : Q) p310k40 = true := ps_chkB_mk p310o40 p310u40_0

theorem p310u41_4 : psChunks p310D p310G p310Y p310k41 (⟨11983, 384, by decide⟩ : Q) 1048575 (⟨12623, 384, by decide⟩ : Q) p310s41_4 = true := rfl
theorem p310u41_3 : psChunks p310D p310G p310Y p310k41 (⟨11983, 384, by decide⟩ : Q) 1048575 (⟨12559, 384, by decide⟩ : Q) p310s41_3 = true := ps_chunks_cons p310c41_3 p310u41_4
theorem p310u41_2 : psChunks p310D p310G p310Y p310k41 (⟨11983, 384, by decide⟩ : Q) 1048575 (⟨12367, 384, by decide⟩ : Q) p310s41_2 = true := ps_chunks_cons p310c41_2 p310u41_3
theorem p310u41_1 : psChunks p310D p310G p310Y p310k41 (⟨11983, 384, by decide⟩ : Q) 1048575 (⟨12175, 384, by decide⟩ : Q) p310s41_1 = true := ps_chunks_cons p310c41_1 p310u41_2
theorem p310u41_0 : psChunks p310D p310G p310Y p310k41 (⟨11983, 384, by decide⟩ : Q) 1048575 (⟨11983, 384, by decide⟩ : Q) p310s41_0 = true := ps_chunks_cons p310c41_0 p310u41_1
theorem p310v41 : psChkB p310D p310G p310Y 1048575 (⟨11983, 384, by decide⟩ : Q) p310k41 = true := ps_chkB_mk p310o41 p310u41_0

theorem p310u42_4 : psChunks p310D p310G p310Y p310k42 (⟨12623, 384, by decide⟩ : Q) 1048575 (⟨4421, 128, by decide⟩ : Q) p310s42_4 = true := rfl
theorem p310u42_3 : psChunks p310D p310G p310Y p310k42 (⟨12623, 384, by decide⟩ : Q) 1048575 (⟨13199, 384, by decide⟩ : Q) p310s42_3 = true := ps_chunks_cons p310c42_3 p310u42_4
theorem p310u42_2 : psChunks p310D p310G p310Y p310k42 (⟨12623, 384, by decide⟩ : Q) 1048575 (⟨13007, 384, by decide⟩ : Q) p310s42_2 = true := ps_chunks_cons p310c42_2 p310u42_3
theorem p310u42_1 : psChunks p310D p310G p310Y p310k42 (⟨12623, 384, by decide⟩ : Q) 1048575 (⟨12815, 384, by decide⟩ : Q) p310s42_1 = true := ps_chunks_cons p310c42_1 p310u42_2
theorem p310u42_0 : psChunks p310D p310G p310Y p310k42 (⟨12623, 384, by decide⟩ : Q) 1048575 (⟨12623, 384, by decide⟩ : Q) p310s42_0 = true := ps_chunks_cons p310c42_0 p310u42_1
theorem p310v42 : psChkB p310D p310G p310Y 1048575 (⟨12623, 384, by decide⟩ : Q) p310k42 = true := ps_chkB_mk p310o42 p310u42_0

theorem p310u43_4 : psChunks p310D p310G p310Y p310k43 (⟨4421, 128, by decide⟩ : Q) 1048575 (⟨13903, 384, by decide⟩ : Q) p310s43_4 = true := rfl
theorem p310u43_3 : psChunks p310D p310G p310Y p310k43 (⟨4421, 128, by decide⟩ : Q) 1048575 (⟨4613, 128, by decide⟩ : Q) p310s43_3 = true := ps_chunks_cons p310c43_3 p310u43_4
theorem p310u43_2 : psChunks p310D p310G p310Y p310k43 (⟨4421, 128, by decide⟩ : Q) 1048575 (⟨4549, 128, by decide⟩ : Q) p310s43_2 = true := ps_chunks_cons p310c43_2 p310u43_3
theorem p310u43_1 : psChunks p310D p310G p310Y p310k43 (⟨4421, 128, by decide⟩ : Q) 1048575 (⟨4485, 128, by decide⟩ : Q) p310s43_1 = true := ps_chunks_cons p310c43_1 p310u43_2
theorem p310u43_0 : psChunks p310D p310G p310Y p310k43 (⟨4421, 128, by decide⟩ : Q) 1048575 (⟨4421, 128, by decide⟩ : Q) p310s43_0 = true := ps_chunks_cons p310c43_0 p310u43_1
theorem p310v43 : psChkB p310D p310G p310Y 1048575 (⟨4421, 128, by decide⟩ : Q) p310k43 = true := ps_chkB_mk p310o43 p310u43_0

theorem p310u44_4 : psChunks p310D p310G p310Y p310k44 (⟨13903, 384, by decide⟩ : Q) 1048575 (⟨14543, 384, by decide⟩ : Q) p310s44_4 = true := rfl
theorem p310u44_3 : psChunks p310D p310G p310Y p310k44 (⟨13903, 384, by decide⟩ : Q) 1048575 (⟨14479, 384, by decide⟩ : Q) p310s44_3 = true := ps_chunks_cons p310c44_3 p310u44_4
theorem p310u44_2 : psChunks p310D p310G p310Y p310k44 (⟨13903, 384, by decide⟩ : Q) 1048575 (⟨14287, 384, by decide⟩ : Q) p310s44_2 = true := ps_chunks_cons p310c44_2 p310u44_3
theorem p310u44_1 : psChunks p310D p310G p310Y p310k44 (⟨13903, 384, by decide⟩ : Q) 1048575 (⟨14095, 384, by decide⟩ : Q) p310s44_1 = true := ps_chunks_cons p310c44_1 p310u44_2
theorem p310u44_0 : psChunks p310D p310G p310Y p310k44 (⟨13903, 384, by decide⟩ : Q) 1048575 (⟨13903, 384, by decide⟩ : Q) p310s44_0 = true := ps_chunks_cons p310c44_0 p310u44_1
theorem p310v44 : psChkB p310D p310G p310Y 1048575 (⟨13903, 384, by decide⟩ : Q) p310k44 = true := ps_chkB_mk p310o44 p310u44_0

theorem p310u45_8 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨5061, 128, by decide⟩ : Q) p310s45_8 = true := rfl
theorem p310u45_7 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨15167, 384, by decide⟩ : Q) p310s45_7 = true := ps_chunks_cons p310c45_7 p310u45_8
theorem p310u45_6 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨14975, 384, by decide⟩ : Q) p310s45_6 = true := ps_chunks_cons p310c45_6 p310u45_7
theorem p310u45_5 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨14879, 384, by decide⟩ : Q) p310s45_5 = true := ps_chunks_cons p310c45_5 p310u45_6
theorem p310u45_4 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨14831, 384, by decide⟩ : Q) p310s45_4 = true := ps_chunks_cons p310c45_4 p310u45_5
theorem p310u45_3 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨14783, 384, by decide⟩ : Q) p310s45_3 = true := ps_chunks_cons p310c45_3 p310u45_4
theorem p310u45_2 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨14735, 384, by decide⟩ : Q) p310s45_2 = true := ps_chunks_cons p310c45_2 p310u45_3
theorem p310u45_1 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨14639, 384, by decide⟩ : Q) p310s45_1 = true := ps_chunks_cons p310c45_1 p310u45_2
theorem p310u45_0 : psChunks p310D p310G p310Y p310k45 (⟨14543, 384, by decide⟩ : Q) 1048575 (⟨14543, 384, by decide⟩ : Q) p310s45_0 = true := ps_chunks_cons p310c45_0 p310u45_1
theorem p310v45 : psChkB p310D p310G p310Y 1048575 (⟨14543, 384, by decide⟩ : Q) p310k45 = true := ps_chkB_mk p310o45 p310u45_0

theorem p310u46_4 : psChunks p310D p310G p310Y p310k46 (⟨5061, 128, by decide⟩ : Q) 1048575 (⟨15823, 384, by decide⟩ : Q) p310s46_4 = true := rfl
theorem p310u46_3 : psChunks p310D p310G p310Y p310k46 (⟨5061, 128, by decide⟩ : Q) 1048575 (⟨5253, 128, by decide⟩ : Q) p310s46_3 = true := ps_chunks_cons p310c46_3 p310u46_4
theorem p310u46_2 : psChunks p310D p310G p310Y p310k46 (⟨5061, 128, by decide⟩ : Q) 1048575 (⟨5189, 128, by decide⟩ : Q) p310s46_2 = true := ps_chunks_cons p310c46_2 p310u46_3
theorem p310u46_1 : psChunks p310D p310G p310Y p310k46 (⟨5061, 128, by decide⟩ : Q) 1048575 (⟨5125, 128, by decide⟩ : Q) p310s46_1 = true := ps_chunks_cons p310c46_1 p310u46_2
theorem p310u46_0 : psChunks p310D p310G p310Y p310k46 (⟨5061, 128, by decide⟩ : Q) 1048575 (⟨5061, 128, by decide⟩ : Q) p310s46_0 = true := ps_chunks_cons p310c46_0 p310u46_1
theorem p310v46 : psChkB p310D p310G p310Y 1048575 (⟨5061, 128, by decide⟩ : Q) p310k46 = true := ps_chkB_mk p310o46 p310u46_0

theorem p310u47_4 : psChunks p310D p310G p310Y p310k47 (⟨15823, 384, by decide⟩ : Q) 1048575 (⟨16463, 384, by decide⟩ : Q) p310s47_4 = true := rfl
theorem p310u47_3 : psChunks p310D p310G p310Y p310k47 (⟨15823, 384, by decide⟩ : Q) 1048575 (⟨16399, 384, by decide⟩ : Q) p310s47_3 = true := ps_chunks_cons p310c47_3 p310u47_4
theorem p310u47_2 : psChunks p310D p310G p310Y p310k47 (⟨15823, 384, by decide⟩ : Q) 1048575 (⟨16207, 384, by decide⟩ : Q) p310s47_2 = true := ps_chunks_cons p310c47_2 p310u47_3
theorem p310u47_1 : psChunks p310D p310G p310Y p310k47 (⟨15823, 384, by decide⟩ : Q) 1048575 (⟨16015, 384, by decide⟩ : Q) p310s47_1 = true := ps_chunks_cons p310c47_1 p310u47_2
theorem p310u47_0 : psChunks p310D p310G p310Y p310k47 (⟨15823, 384, by decide⟩ : Q) 1048575 (⟨15823, 384, by decide⟩ : Q) p310s47_0 = true := ps_chunks_cons p310c47_0 p310u47_1
theorem p310v47 : psChkB p310D p310G p310Y 1048575 (⟨15823, 384, by decide⟩ : Q) p310k47 = true := ps_chkB_mk p310o47 p310u47_0

theorem p310u48_4 : psChunks p310D p310G p310Y p310k48 (⟨16463, 384, by decide⟩ : Q) 1048575 (⟨5701, 128, by decide⟩ : Q) p310s48_4 = true := rfl
theorem p310u48_3 : psChunks p310D p310G p310Y p310k48 (⟨16463, 384, by decide⟩ : Q) 1048575 (⟨17039, 384, by decide⟩ : Q) p310s48_3 = true := ps_chunks_cons p310c48_3 p310u48_4
theorem p310u48_2 : psChunks p310D p310G p310Y p310k48 (⟨16463, 384, by decide⟩ : Q) 1048575 (⟨16847, 384, by decide⟩ : Q) p310s48_2 = true := ps_chunks_cons p310c48_2 p310u48_3
theorem p310u48_1 : psChunks p310D p310G p310Y p310k48 (⟨16463, 384, by decide⟩ : Q) 1048575 (⟨16655, 384, by decide⟩ : Q) p310s48_1 = true := ps_chunks_cons p310c48_1 p310u48_2
theorem p310u48_0 : psChunks p310D p310G p310Y p310k48 (⟨16463, 384, by decide⟩ : Q) 1048575 (⟨16463, 384, by decide⟩ : Q) p310s48_0 = true := ps_chunks_cons p310c48_0 p310u48_1
theorem p310v48 : psChkB p310D p310G p310Y 1048575 (⟨16463, 384, by decide⟩ : Q) p310k48 = true := ps_chkB_mk p310o48 p310u48_0

theorem p310u49_4 : psChunks p310D p310G p310Y p310k49 (⟨5701, 128, by decide⟩ : Q) 1048575 (⟨17743, 384, by decide⟩ : Q) p310s49_4 = true := rfl
theorem p310u49_3 : psChunks p310D p310G p310Y p310k49 (⟨5701, 128, by decide⟩ : Q) 1048575 (⟨5893, 128, by decide⟩ : Q) p310s49_3 = true := ps_chunks_cons p310c49_3 p310u49_4
theorem p310u49_2 : psChunks p310D p310G p310Y p310k49 (⟨5701, 128, by decide⟩ : Q) 1048575 (⟨5829, 128, by decide⟩ : Q) p310s49_2 = true := ps_chunks_cons p310c49_2 p310u49_3
theorem p310u49_1 : psChunks p310D p310G p310Y p310k49 (⟨5701, 128, by decide⟩ : Q) 1048575 (⟨5765, 128, by decide⟩ : Q) p310s49_1 = true := ps_chunks_cons p310c49_1 p310u49_2
theorem p310u49_0 : psChunks p310D p310G p310Y p310k49 (⟨5701, 128, by decide⟩ : Q) 1048575 (⟨5701, 128, by decide⟩ : Q) p310s49_0 = true := ps_chunks_cons p310c49_0 p310u49_1
theorem p310v49 : psChkB p310D p310G p310Y 1048575 (⟨5701, 128, by decide⟩ : Q) p310k49 = true := ps_chkB_mk p310o49 p310u49_0

theorem p310u50_4 : psChunks p310D p310G p310Y p310k50 (⟨17743, 384, by decide⟩ : Q) 1048575 (⟨18383, 384, by decide⟩ : Q) p310s50_4 = true := rfl
theorem p310u50_3 : psChunks p310D p310G p310Y p310k50 (⟨17743, 384, by decide⟩ : Q) 1048575 (⟨18319, 384, by decide⟩ : Q) p310s50_3 = true := ps_chunks_cons p310c50_3 p310u50_4
theorem p310u50_2 : psChunks p310D p310G p310Y p310k50 (⟨17743, 384, by decide⟩ : Q) 1048575 (⟨18127, 384, by decide⟩ : Q) p310s50_2 = true := ps_chunks_cons p310c50_2 p310u50_3
theorem p310u50_1 : psChunks p310D p310G p310Y p310k50 (⟨17743, 384, by decide⟩ : Q) 1048575 (⟨17935, 384, by decide⟩ : Q) p310s50_1 = true := ps_chunks_cons p310c50_1 p310u50_2
theorem p310u50_0 : psChunks p310D p310G p310Y p310k50 (⟨17743, 384, by decide⟩ : Q) 1048575 (⟨17743, 384, by decide⟩ : Q) p310s50_0 = true := ps_chunks_cons p310c50_0 p310u50_1
theorem p310v50 : psChkB p310D p310G p310Y 1048575 (⟨17743, 384, by decide⟩ : Q) p310k50 = true := ps_chkB_mk p310o50 p310u50_0

theorem p310u51_6 : psChunks p310D p310G p310Y p310k51 (⟨18383, 384, by decide⟩ : Q) 1048575 (⟨6341, 128, by decide⟩ : Q) p310s51_6 = true := rfl
theorem p310u51_5 : psChunks p310D p310G p310Y p310k51 (⟨18383, 384, by decide⟩ : Q) 1048575 (⟨18959, 384, by decide⟩ : Q) p310s51_5 = true := ps_chunks_cons p310c51_5 p310u51_6
theorem p310u51_4 : psChunks p310D p310G p310Y p310k51 (⟨18383, 384, by decide⟩ : Q) 1048575 (⟨18767, 384, by decide⟩ : Q) p310s51_4 = true := ps_chunks_cons p310c51_4 p310u51_5
theorem p310u51_3 : psChunks p310D p310G p310Y p310k51 (⟨18383, 384, by decide⟩ : Q) 1048575 (⟨18671, 384, by decide⟩ : Q) p310s51_3 = true := ps_chunks_cons p310c51_3 p310u51_4
theorem p310u51_2 : psChunks p310D p310G p310Y p310k51 (⟨18383, 384, by decide⟩ : Q) 1048575 (⟨18575, 384, by decide⟩ : Q) p310s51_2 = true := ps_chunks_cons p310c51_2 p310u51_3
theorem p310u51_1 : psChunks p310D p310G p310Y p310k51 (⟨18383, 384, by decide⟩ : Q) 1048575 (⟨18479, 384, by decide⟩ : Q) p310s51_1 = true := ps_chunks_cons p310c51_1 p310u51_2
theorem p310u51_0 : psChunks p310D p310G p310Y p310k51 (⟨18383, 384, by decide⟩ : Q) 1048575 (⟨18383, 384, by decide⟩ : Q) p310s51_0 = true := ps_chunks_cons p310c51_0 p310u51_1
theorem p310v51 : psChkB p310D p310G p310Y 1048575 (⟨18383, 384, by decide⟩ : Q) p310k51 = true := ps_chkB_mk p310o51 p310u51_0

theorem p310u52_4 : psChunks p310D p310G p310Y p310k52 (⟨6341, 128, by decide⟩ : Q) 1048575 (⟨19663, 384, by decide⟩ : Q) p310s52_4 = true := rfl
theorem p310u52_3 : psChunks p310D p310G p310Y p310k52 (⟨6341, 128, by decide⟩ : Q) 1048575 (⟨6533, 128, by decide⟩ : Q) p310s52_3 = true := ps_chunks_cons p310c52_3 p310u52_4
theorem p310u52_2 : psChunks p310D p310G p310Y p310k52 (⟨6341, 128, by decide⟩ : Q) 1048575 (⟨6469, 128, by decide⟩ : Q) p310s52_2 = true := ps_chunks_cons p310c52_2 p310u52_3
theorem p310u52_1 : psChunks p310D p310G p310Y p310k52 (⟨6341, 128, by decide⟩ : Q) 1048575 (⟨6405, 128, by decide⟩ : Q) p310s52_1 = true := ps_chunks_cons p310c52_1 p310u52_2
theorem p310u52_0 : psChunks p310D p310G p310Y p310k52 (⟨6341, 128, by decide⟩ : Q) 1048575 (⟨6341, 128, by decide⟩ : Q) p310s52_0 = true := ps_chunks_cons p310c52_0 p310u52_1
theorem p310v52 : psChkB p310D p310G p310Y 1048575 (⟨6341, 128, by decide⟩ : Q) p310k52 = true := ps_chkB_mk p310o52 p310u52_0

theorem p310u53_4 : psChunks p310D p310G p310Y p310k53 (⟨19663, 384, by decide⟩ : Q) 1048575 (⟨20303, 384, by decide⟩ : Q) p310s53_4 = true := rfl
theorem p310u53_3 : psChunks p310D p310G p310Y p310k53 (⟨19663, 384, by decide⟩ : Q) 1048575 (⟨20239, 384, by decide⟩ : Q) p310s53_3 = true := ps_chunks_cons p310c53_3 p310u53_4
theorem p310u53_2 : psChunks p310D p310G p310Y p310k53 (⟨19663, 384, by decide⟩ : Q) 1048575 (⟨20047, 384, by decide⟩ : Q) p310s53_2 = true := ps_chunks_cons p310c53_2 p310u53_3
theorem p310u53_1 : psChunks p310D p310G p310Y p310k53 (⟨19663, 384, by decide⟩ : Q) 1048575 (⟨19855, 384, by decide⟩ : Q) p310s53_1 = true := ps_chunks_cons p310c53_1 p310u53_2
theorem p310u53_0 : psChunks p310D p310G p310Y p310k53 (⟨19663, 384, by decide⟩ : Q) 1048575 (⟨19663, 384, by decide⟩ : Q) p310s53_0 = true := ps_chunks_cons p310c53_0 p310u53_1
theorem p310v53 : psChkB p310D p310G p310Y 1048575 (⟨19663, 384, by decide⟩ : Q) p310k53 = true := ps_chkB_mk p310o53 p310u53_0

theorem p310u54_4 : psChunks p310D p310G p310Y p310k54 (⟨20303, 384, by decide⟩ : Q) 1048575 (⟨6981, 128, by decide⟩ : Q) p310s54_4 = true := rfl
theorem p310u54_3 : psChunks p310D p310G p310Y p310k54 (⟨20303, 384, by decide⟩ : Q) 1048575 (⟨20879, 384, by decide⟩ : Q) p310s54_3 = true := ps_chunks_cons p310c54_3 p310u54_4
theorem p310u54_2 : psChunks p310D p310G p310Y p310k54 (⟨20303, 384, by decide⟩ : Q) 1048575 (⟨20687, 384, by decide⟩ : Q) p310s54_2 = true := ps_chunks_cons p310c54_2 p310u54_3
theorem p310u54_1 : psChunks p310D p310G p310Y p310k54 (⟨20303, 384, by decide⟩ : Q) 1048575 (⟨20495, 384, by decide⟩ : Q) p310s54_1 = true := ps_chunks_cons p310c54_1 p310u54_2
theorem p310u54_0 : psChunks p310D p310G p310Y p310k54 (⟨20303, 384, by decide⟩ : Q) 1048575 (⟨20303, 384, by decide⟩ : Q) p310s54_0 = true := ps_chunks_cons p310c54_0 p310u54_1
theorem p310v54 : psChkB p310D p310G p310Y 1048575 (⟨20303, 384, by decide⟩ : Q) p310k54 = true := ps_chkB_mk p310o54 p310u54_0

theorem p310u55_4 : psChunks p310D p310G p310Y p310k55 (⟨6981, 128, by decide⟩ : Q) 1048575 (⟨21583, 384, by decide⟩ : Q) p310s55_4 = true := rfl
theorem p310u55_3 : psChunks p310D p310G p310Y p310k55 (⟨6981, 128, by decide⟩ : Q) 1048575 (⟨7173, 128, by decide⟩ : Q) p310s55_3 = true := ps_chunks_cons p310c55_3 p310u55_4
theorem p310u55_2 : psChunks p310D p310G p310Y p310k55 (⟨6981, 128, by decide⟩ : Q) 1048575 (⟨7109, 128, by decide⟩ : Q) p310s55_2 = true := ps_chunks_cons p310c55_2 p310u55_3
theorem p310u55_1 : psChunks p310D p310G p310Y p310k55 (⟨6981, 128, by decide⟩ : Q) 1048575 (⟨7045, 128, by decide⟩ : Q) p310s55_1 = true := ps_chunks_cons p310c55_1 p310u55_2
theorem p310u55_0 : psChunks p310D p310G p310Y p310k55 (⟨6981, 128, by decide⟩ : Q) 1048575 (⟨6981, 128, by decide⟩ : Q) p310s55_0 = true := ps_chunks_cons p310c55_0 p310u55_1
theorem p310v55 : psChkB p310D p310G p310Y 1048575 (⟨6981, 128, by decide⟩ : Q) p310k55 = true := ps_chkB_mk p310o55 p310u55_0

theorem p310u56_4 : psChunks p310D p310G p310Y p310k56 (⟨21583, 384, by decide⟩ : Q) 1048575 (⟨22223, 384, by decide⟩ : Q) p310s56_4 = true := rfl
theorem p310u56_3 : psChunks p310D p310G p310Y p310k56 (⟨21583, 384, by decide⟩ : Q) 1048575 (⟨22159, 384, by decide⟩ : Q) p310s56_3 = true := ps_chunks_cons p310c56_3 p310u56_4
theorem p310u56_2 : psChunks p310D p310G p310Y p310k56 (⟨21583, 384, by decide⟩ : Q) 1048575 (⟨21967, 384, by decide⟩ : Q) p310s56_2 = true := ps_chunks_cons p310c56_2 p310u56_3
theorem p310u56_1 : psChunks p310D p310G p310Y p310k56 (⟨21583, 384, by decide⟩ : Q) 1048575 (⟨21775, 384, by decide⟩ : Q) p310s56_1 = true := ps_chunks_cons p310c56_1 p310u56_2
theorem p310u56_0 : psChunks p310D p310G p310Y p310k56 (⟨21583, 384, by decide⟩ : Q) 1048575 (⟨21583, 384, by decide⟩ : Q) p310s56_0 = true := ps_chunks_cons p310c56_0 p310u56_1
theorem p310v56 : psChkB p310D p310G p310Y 1048575 (⟨21583, 384, by decide⟩ : Q) p310k56 = true := ps_chkB_mk p310o56 p310u56_0

theorem p310u57_5 : psChunks p310D p310G p310Y p310k57 (⟨22223, 384, by decide⟩ : Q) 1048575 (⟨7621, 128, by decide⟩ : Q) p310s57_5 = true := rfl
theorem p310u57_4 : psChunks p310D p310G p310Y p310k57 (⟨22223, 384, by decide⟩ : Q) 1048575 (⟨22799, 384, by decide⟩ : Q) p310s57_4 = true := ps_chunks_cons p310c57_4 p310u57_5
theorem p310u57_3 : psChunks p310D p310G p310Y p310k57 (⟨22223, 384, by decide⟩ : Q) 1048575 (⟨22607, 384, by decide⟩ : Q) p310s57_3 = true := ps_chunks_cons p310c57_3 p310u57_4
theorem p310u57_2 : psChunks p310D p310G p310Y p310k57 (⟨22223, 384, by decide⟩ : Q) 1048575 (⟨22511, 384, by decide⟩ : Q) p310s57_2 = true := ps_chunks_cons p310c57_2 p310u57_3
theorem p310u57_1 : psChunks p310D p310G p310Y p310k57 (⟨22223, 384, by decide⟩ : Q) 1048575 (⟨22415, 384, by decide⟩ : Q) p310s57_1 = true := ps_chunks_cons p310c57_1 p310u57_2
theorem p310u57_0 : psChunks p310D p310G p310Y p310k57 (⟨22223, 384, by decide⟩ : Q) 1048575 (⟨22223, 384, by decide⟩ : Q) p310s57_0 = true := ps_chunks_cons p310c57_0 p310u57_1
theorem p310v57 : psChkB p310D p310G p310Y 1048575 (⟨22223, 384, by decide⟩ : Q) p310k57 = true := ps_chkB_mk p310o57 p310u57_0

theorem p310u58_4 : psChunks p310D p310G p310Y p310k58 (⟨7621, 128, by decide⟩ : Q) 1048575 (⟨23503, 384, by decide⟩ : Q) p310s58_4 = true := rfl
theorem p310u58_3 : psChunks p310D p310G p310Y p310k58 (⟨7621, 128, by decide⟩ : Q) 1048575 (⟨7813, 128, by decide⟩ : Q) p310s58_3 = true := ps_chunks_cons p310c58_3 p310u58_4
theorem p310u58_2 : psChunks p310D p310G p310Y p310k58 (⟨7621, 128, by decide⟩ : Q) 1048575 (⟨7749, 128, by decide⟩ : Q) p310s58_2 = true := ps_chunks_cons p310c58_2 p310u58_3
theorem p310u58_1 : psChunks p310D p310G p310Y p310k58 (⟨7621, 128, by decide⟩ : Q) 1048575 (⟨7685, 128, by decide⟩ : Q) p310s58_1 = true := ps_chunks_cons p310c58_1 p310u58_2
theorem p310u58_0 : psChunks p310D p310G p310Y p310k58 (⟨7621, 128, by decide⟩ : Q) 1048575 (⟨7621, 128, by decide⟩ : Q) p310s58_0 = true := ps_chunks_cons p310c58_0 p310u58_1
theorem p310v58 : psChkB p310D p310G p310Y 1048575 (⟨7621, 128, by decide⟩ : Q) p310k58 = true := ps_chkB_mk p310o58 p310u58_0

theorem p310u59_4 : psChunks p310D p310G p310Y p310k59 (⟨23503, 384, by decide⟩ : Q) 1048575 (⟨24143, 384, by decide⟩ : Q) p310s59_4 = true := rfl
theorem p310u59_3 : psChunks p310D p310G p310Y p310k59 (⟨23503, 384, by decide⟩ : Q) 1048575 (⟨24079, 384, by decide⟩ : Q) p310s59_3 = true := ps_chunks_cons p310c59_3 p310u59_4
theorem p310u59_2 : psChunks p310D p310G p310Y p310k59 (⟨23503, 384, by decide⟩ : Q) 1048575 (⟨23887, 384, by decide⟩ : Q) p310s59_2 = true := ps_chunks_cons p310c59_2 p310u59_3
theorem p310u59_1 : psChunks p310D p310G p310Y p310k59 (⟨23503, 384, by decide⟩ : Q) 1048575 (⟨23695, 384, by decide⟩ : Q) p310s59_1 = true := ps_chunks_cons p310c59_1 p310u59_2
theorem p310u59_0 : psChunks p310D p310G p310Y p310k59 (⟨23503, 384, by decide⟩ : Q) 1048575 (⟨23503, 384, by decide⟩ : Q) p310s59_0 = true := ps_chunks_cons p310c59_0 p310u59_1
theorem p310v59 : psChkB p310D p310G p310Y 1048575 (⟨23503, 384, by decide⟩ : Q) p310k59 = true := ps_chkB_mk p310o59 p310u59_0

theorem p310u60_4 : psChunks p310D p310G p310Y p310k60 (⟨24143, 384, by decide⟩ : Q) 1048575 (⟨8261, 128, by decide⟩ : Q) p310s60_4 = true := rfl
theorem p310u60_3 : psChunks p310D p310G p310Y p310k60 (⟨24143, 384, by decide⟩ : Q) 1048575 (⟨24719, 384, by decide⟩ : Q) p310s60_3 = true := ps_chunks_cons p310c60_3 p310u60_4
theorem p310u60_2 : psChunks p310D p310G p310Y p310k60 (⟨24143, 384, by decide⟩ : Q) 1048575 (⟨24527, 384, by decide⟩ : Q) p310s60_2 = true := ps_chunks_cons p310c60_2 p310u60_3
theorem p310u60_1 : psChunks p310D p310G p310Y p310k60 (⟨24143, 384, by decide⟩ : Q) 1048575 (⟨24335, 384, by decide⟩ : Q) p310s60_1 = true := ps_chunks_cons p310c60_1 p310u60_2
theorem p310u60_0 : psChunks p310D p310G p310Y p310k60 (⟨24143, 384, by decide⟩ : Q) 1048575 (⟨24143, 384, by decide⟩ : Q) p310s60_0 = true := ps_chunks_cons p310c60_0 p310u60_1
theorem p310v60 : psChkB p310D p310G p310Y 1048575 (⟨24143, 384, by decide⟩ : Q) p310k60 = true := ps_chkB_mk p310o60 p310u60_0

theorem p310u61_4 : psChunks p310D p310G p310Y p310k61 (⟨8261, 128, by decide⟩ : Q) 1048575 (⟨25423, 384, by decide⟩ : Q) p310s61_4 = true := rfl
theorem p310u61_3 : psChunks p310D p310G p310Y p310k61 (⟨8261, 128, by decide⟩ : Q) 1048575 (⟨8453, 128, by decide⟩ : Q) p310s61_3 = true := ps_chunks_cons p310c61_3 p310u61_4
theorem p310u61_2 : psChunks p310D p310G p310Y p310k61 (⟨8261, 128, by decide⟩ : Q) 1048575 (⟨8389, 128, by decide⟩ : Q) p310s61_2 = true := ps_chunks_cons p310c61_2 p310u61_3
theorem p310u61_1 : psChunks p310D p310G p310Y p310k61 (⟨8261, 128, by decide⟩ : Q) 1048575 (⟨8325, 128, by decide⟩ : Q) p310s61_1 = true := ps_chunks_cons p310c61_1 p310u61_2
theorem p310u61_0 : psChunks p310D p310G p310Y p310k61 (⟨8261, 128, by decide⟩ : Q) 1048575 (⟨8261, 128, by decide⟩ : Q) p310s61_0 = true := ps_chunks_cons p310c61_0 p310u61_1
theorem p310v61 : psChkB p310D p310G p310Y 1048575 (⟨8261, 128, by decide⟩ : Q) p310k61 = true := ps_chkB_mk p310o61 p310u61_0

theorem p310u62_4 : psChunks p310D p310G p310Y p310k62 (⟨25423, 384, by decide⟩ : Q) 1048575 (⟨26063, 384, by decide⟩ : Q) p310s62_4 = true := rfl
theorem p310u62_3 : psChunks p310D p310G p310Y p310k62 (⟨25423, 384, by decide⟩ : Q) 1048575 (⟨25999, 384, by decide⟩ : Q) p310s62_3 = true := ps_chunks_cons p310c62_3 p310u62_4
theorem p310u62_2 : psChunks p310D p310G p310Y p310k62 (⟨25423, 384, by decide⟩ : Q) 1048575 (⟨25807, 384, by decide⟩ : Q) p310s62_2 = true := ps_chunks_cons p310c62_2 p310u62_3
theorem p310u62_1 : psChunks p310D p310G p310Y p310k62 (⟨25423, 384, by decide⟩ : Q) 1048575 (⟨25615, 384, by decide⟩ : Q) p310s62_1 = true := ps_chunks_cons p310c62_1 p310u62_2
theorem p310u62_0 : psChunks p310D p310G p310Y p310k62 (⟨25423, 384, by decide⟩ : Q) 1048575 (⟨25423, 384, by decide⟩ : Q) p310s62_0 = true := ps_chunks_cons p310c62_0 p310u62_1
theorem p310v62 : psChkB p310D p310G p310Y 1048575 (⟨25423, 384, by decide⟩ : Q) p310k62 = true := ps_chkB_mk p310o62 p310u62_0

theorem p310u63_4 : psChunks p310D p310G p310Y p310k63 (⟨26063, 384, by decide⟩ : Q) 1048575 (⟨8901, 128, by decide⟩ : Q) p310s63_4 = true := rfl
theorem p310u63_3 : psChunks p310D p310G p310Y p310k63 (⟨26063, 384, by decide⟩ : Q) 1048575 (⟨26639, 384, by decide⟩ : Q) p310s63_3 = true := ps_chunks_cons p310c63_3 p310u63_4
theorem p310u63_2 : psChunks p310D p310G p310Y p310k63 (⟨26063, 384, by decide⟩ : Q) 1048575 (⟨26447, 384, by decide⟩ : Q) p310s63_2 = true := ps_chunks_cons p310c63_2 p310u63_3
theorem p310u63_1 : psChunks p310D p310G p310Y p310k63 (⟨26063, 384, by decide⟩ : Q) 1048575 (⟨26255, 384, by decide⟩ : Q) p310s63_1 = true := ps_chunks_cons p310c63_1 p310u63_2
theorem p310u63_0 : psChunks p310D p310G p310Y p310k63 (⟨26063, 384, by decide⟩ : Q) 1048575 (⟨26063, 384, by decide⟩ : Q) p310s63_0 = true := ps_chunks_cons p310c63_0 p310u63_1
theorem p310v63 : psChkB p310D p310G p310Y 1048575 (⟨26063, 384, by decide⟩ : Q) p310k63 = true := ps_chkB_mk p310o63 p310u63_0

theorem p310u64_4 : psChunks p310D p310G p310Y p310k64 (⟨8901, 128, by decide⟩ : Q) 1048575 (⟨27343, 384, by decide⟩ : Q) p310s64_4 = true := rfl
theorem p310u64_3 : psChunks p310D p310G p310Y p310k64 (⟨8901, 128, by decide⟩ : Q) 1048575 (⟨9093, 128, by decide⟩ : Q) p310s64_3 = true := ps_chunks_cons p310c64_3 p310u64_4
theorem p310u64_2 : psChunks p310D p310G p310Y p310k64 (⟨8901, 128, by decide⟩ : Q) 1048575 (⟨9029, 128, by decide⟩ : Q) p310s64_2 = true := ps_chunks_cons p310c64_2 p310u64_3
theorem p310u64_1 : psChunks p310D p310G p310Y p310k64 (⟨8901, 128, by decide⟩ : Q) 1048575 (⟨8965, 128, by decide⟩ : Q) p310s64_1 = true := ps_chunks_cons p310c64_1 p310u64_2
theorem p310u64_0 : psChunks p310D p310G p310Y p310k64 (⟨8901, 128, by decide⟩ : Q) 1048575 (⟨8901, 128, by decide⟩ : Q) p310s64_0 = true := ps_chunks_cons p310c64_0 p310u64_1
theorem p310v64 : psChkB p310D p310G p310Y 1048575 (⟨8901, 128, by decide⟩ : Q) p310k64 = true := ps_chkB_mk p310o64 p310u64_0

theorem p310u65_4 : psChunks p310D p310G p310Y p310k65 (⟨27343, 384, by decide⟩ : Q) 1048575 (⟨27983, 384, by decide⟩ : Q) p310s65_4 = true := rfl
theorem p310u65_3 : psChunks p310D p310G p310Y p310k65 (⟨27343, 384, by decide⟩ : Q) 1048575 (⟨27919, 384, by decide⟩ : Q) p310s65_3 = true := ps_chunks_cons p310c65_3 p310u65_4
theorem p310u65_2 : psChunks p310D p310G p310Y p310k65 (⟨27343, 384, by decide⟩ : Q) 1048575 (⟨27727, 384, by decide⟩ : Q) p310s65_2 = true := ps_chunks_cons p310c65_2 p310u65_3
theorem p310u65_1 : psChunks p310D p310G p310Y p310k65 (⟨27343, 384, by decide⟩ : Q) 1048575 (⟨27535, 384, by decide⟩ : Q) p310s65_1 = true := ps_chunks_cons p310c65_1 p310u65_2
theorem p310u65_0 : psChunks p310D p310G p310Y p310k65 (⟨27343, 384, by decide⟩ : Q) 1048575 (⟨27343, 384, by decide⟩ : Q) p310s65_0 = true := ps_chunks_cons p310c65_0 p310u65_1
theorem p310v65 : psChkB p310D p310G p310Y 1048575 (⟨27343, 384, by decide⟩ : Q) p310k65 = true := ps_chkB_mk p310o65 p310u65_0

theorem p310u66_4 : psChunks p310D p310G p310Y p310k66 (⟨27983, 384, by decide⟩ : Q) 1048575 (⟨9541, 128, by decide⟩ : Q) p310s66_4 = true := rfl
theorem p310u66_3 : psChunks p310D p310G p310Y p310k66 (⟨27983, 384, by decide⟩ : Q) 1048575 (⟨28559, 384, by decide⟩ : Q) p310s66_3 = true := ps_chunks_cons p310c66_3 p310u66_4
theorem p310u66_2 : psChunks p310D p310G p310Y p310k66 (⟨27983, 384, by decide⟩ : Q) 1048575 (⟨28367, 384, by decide⟩ : Q) p310s66_2 = true := ps_chunks_cons p310c66_2 p310u66_3
theorem p310u66_1 : psChunks p310D p310G p310Y p310k66 (⟨27983, 384, by decide⟩ : Q) 1048575 (⟨28175, 384, by decide⟩ : Q) p310s66_1 = true := ps_chunks_cons p310c66_1 p310u66_2
theorem p310u66_0 : psChunks p310D p310G p310Y p310k66 (⟨27983, 384, by decide⟩ : Q) 1048575 (⟨27983, 384, by decide⟩ : Q) p310s66_0 = true := ps_chunks_cons p310c66_0 p310u66_1
theorem p310v66 : psChkB p310D p310G p310Y 1048575 (⟨27983, 384, by decide⟩ : Q) p310k66 = true := ps_chkB_mk p310o66 p310u66_0

theorem p310u67_4 : psChunks p310D p310G p310Y p310k67 (⟨9541, 128, by decide⟩ : Q) 1048575 (⟨29263, 384, by decide⟩ : Q) p310s67_4 = true := rfl
theorem p310u67_3 : psChunks p310D p310G p310Y p310k67 (⟨9541, 128, by decide⟩ : Q) 1048575 (⟨9733, 128, by decide⟩ : Q) p310s67_3 = true := ps_chunks_cons p310c67_3 p310u67_4
theorem p310u67_2 : psChunks p310D p310G p310Y p310k67 (⟨9541, 128, by decide⟩ : Q) 1048575 (⟨9669, 128, by decide⟩ : Q) p310s67_2 = true := ps_chunks_cons p310c67_2 p310u67_3
theorem p310u67_1 : psChunks p310D p310G p310Y p310k67 (⟨9541, 128, by decide⟩ : Q) 1048575 (⟨9605, 128, by decide⟩ : Q) p310s67_1 = true := ps_chunks_cons p310c67_1 p310u67_2
theorem p310u67_0 : psChunks p310D p310G p310Y p310k67 (⟨9541, 128, by decide⟩ : Q) 1048575 (⟨9541, 128, by decide⟩ : Q) p310s67_0 = true := ps_chunks_cons p310c67_0 p310u67_1
theorem p310v67 : psChkB p310D p310G p310Y 1048575 (⟨9541, 128, by decide⟩ : Q) p310k67 = true := ps_chkB_mk p310o67 p310u67_0

theorem p310u68_4 : psChunks p310D p310G p310Y p310k68 (⟨29263, 384, by decide⟩ : Q) 1048575 (⟨29903, 384, by decide⟩ : Q) p310s68_4 = true := rfl
theorem p310u68_3 : psChunks p310D p310G p310Y p310k68 (⟨29263, 384, by decide⟩ : Q) 1048575 (⟨29839, 384, by decide⟩ : Q) p310s68_3 = true := ps_chunks_cons p310c68_3 p310u68_4
theorem p310u68_2 : psChunks p310D p310G p310Y p310k68 (⟨29263, 384, by decide⟩ : Q) 1048575 (⟨29647, 384, by decide⟩ : Q) p310s68_2 = true := ps_chunks_cons p310c68_2 p310u68_3
theorem p310u68_1 : psChunks p310D p310G p310Y p310k68 (⟨29263, 384, by decide⟩ : Q) 1048575 (⟨29455, 384, by decide⟩ : Q) p310s68_1 = true := ps_chunks_cons p310c68_1 p310u68_2
theorem p310u68_0 : psChunks p310D p310G p310Y p310k68 (⟨29263, 384, by decide⟩ : Q) 1048575 (⟨29263, 384, by decide⟩ : Q) p310s68_0 = true := ps_chunks_cons p310c68_0 p310u68_1
theorem p310v68 : psChkB p310D p310G p310Y 1048575 (⟨29263, 384, by decide⟩ : Q) p310k68 = true := ps_chkB_mk p310o68 p310u68_0

theorem p310u69_4 : psChunks p310D p310G p310Y p310k69 (⟨29903, 384, by decide⟩ : Q) 1048575 (⟨10181, 128, by decide⟩ : Q) p310s69_4 = true := rfl
theorem p310u69_3 : psChunks p310D p310G p310Y p310k69 (⟨29903, 384, by decide⟩ : Q) 1048575 (⟨30479, 384, by decide⟩ : Q) p310s69_3 = true := ps_chunks_cons p310c69_3 p310u69_4
theorem p310u69_2 : psChunks p310D p310G p310Y p310k69 (⟨29903, 384, by decide⟩ : Q) 1048575 (⟨30287, 384, by decide⟩ : Q) p310s69_2 = true := ps_chunks_cons p310c69_2 p310u69_3
theorem p310u69_1 : psChunks p310D p310G p310Y p310k69 (⟨29903, 384, by decide⟩ : Q) 1048575 (⟨30095, 384, by decide⟩ : Q) p310s69_1 = true := ps_chunks_cons p310c69_1 p310u69_2
theorem p310u69_0 : psChunks p310D p310G p310Y p310k69 (⟨29903, 384, by decide⟩ : Q) 1048575 (⟨29903, 384, by decide⟩ : Q) p310s69_0 = true := ps_chunks_cons p310c69_0 p310u69_1
theorem p310v69 : psChkB p310D p310G p310Y 1048575 (⟨29903, 384, by decide⟩ : Q) p310k69 = true := ps_chkB_mk p310o69 p310u69_0

theorem p310u70_4 : psChunks p310D p310G p310Y p310k70 (⟨10181, 128, by decide⟩ : Q) 1048575 (⟨31183, 384, by decide⟩ : Q) p310s70_4 = true := rfl
theorem p310u70_3 : psChunks p310D p310G p310Y p310k70 (⟨10181, 128, by decide⟩ : Q) 1048575 (⟨10373, 128, by decide⟩ : Q) p310s70_3 = true := ps_chunks_cons p310c70_3 p310u70_4
theorem p310u70_2 : psChunks p310D p310G p310Y p310k70 (⟨10181, 128, by decide⟩ : Q) 1048575 (⟨10309, 128, by decide⟩ : Q) p310s70_2 = true := ps_chunks_cons p310c70_2 p310u70_3
theorem p310u70_1 : psChunks p310D p310G p310Y p310k70 (⟨10181, 128, by decide⟩ : Q) 1048575 (⟨10245, 128, by decide⟩ : Q) p310s70_1 = true := ps_chunks_cons p310c70_1 p310u70_2
theorem p310u70_0 : psChunks p310D p310G p310Y p310k70 (⟨10181, 128, by decide⟩ : Q) 1048575 (⟨10181, 128, by decide⟩ : Q) p310s70_0 = true := ps_chunks_cons p310c70_0 p310u70_1
theorem p310v70 : psChkB p310D p310G p310Y 1048575 (⟨10181, 128, by decide⟩ : Q) p310k70 = true := ps_chkB_mk p310o70 p310u70_0

theorem p310u71_4 : psChunks p310D p310G p310Y p310k71 (⟨31183, 384, by decide⟩ : Q) 1048575 (⟨31823, 384, by decide⟩ : Q) p310s71_4 = true := rfl
theorem p310u71_3 : psChunks p310D p310G p310Y p310k71 (⟨31183, 384, by decide⟩ : Q) 1048575 (⟨31759, 384, by decide⟩ : Q) p310s71_3 = true := ps_chunks_cons p310c71_3 p310u71_4
theorem p310u71_2 : psChunks p310D p310G p310Y p310k71 (⟨31183, 384, by decide⟩ : Q) 1048575 (⟨31567, 384, by decide⟩ : Q) p310s71_2 = true := ps_chunks_cons p310c71_2 p310u71_3
theorem p310u71_1 : psChunks p310D p310G p310Y p310k71 (⟨31183, 384, by decide⟩ : Q) 1048575 (⟨31375, 384, by decide⟩ : Q) p310s71_1 = true := ps_chunks_cons p310c71_1 p310u71_2
theorem p310u71_0 : psChunks p310D p310G p310Y p310k71 (⟨31183, 384, by decide⟩ : Q) 1048575 (⟨31183, 384, by decide⟩ : Q) p310s71_0 = true := ps_chunks_cons p310c71_0 p310u71_1
theorem p310v71 : psChkB p310D p310G p310Y 1048575 (⟨31183, 384, by decide⟩ : Q) p310k71 = true := ps_chkB_mk p310o71 p310u71_0

theorem p310u72_4 : psChunks p310D p310G p310Y p310k72 (⟨31823, 384, by decide⟩ : Q) 1048575 (⟨10821, 128, by decide⟩ : Q) p310s72_4 = true := rfl
theorem p310u72_3 : psChunks p310D p310G p310Y p310k72 (⟨31823, 384, by decide⟩ : Q) 1048575 (⟨32399, 384, by decide⟩ : Q) p310s72_3 = true := ps_chunks_cons p310c72_3 p310u72_4
theorem p310u72_2 : psChunks p310D p310G p310Y p310k72 (⟨31823, 384, by decide⟩ : Q) 1048575 (⟨32207, 384, by decide⟩ : Q) p310s72_2 = true := ps_chunks_cons p310c72_2 p310u72_3
theorem p310u72_1 : psChunks p310D p310G p310Y p310k72 (⟨31823, 384, by decide⟩ : Q) 1048575 (⟨32015, 384, by decide⟩ : Q) p310s72_1 = true := ps_chunks_cons p310c72_1 p310u72_2
theorem p310u72_0 : psChunks p310D p310G p310Y p310k72 (⟨31823, 384, by decide⟩ : Q) 1048575 (⟨31823, 384, by decide⟩ : Q) p310s72_0 = true := ps_chunks_cons p310c72_0 p310u72_1
theorem p310v72 : psChkB p310D p310G p310Y 1048575 (⟨31823, 384, by decide⟩ : Q) p310k72 = true := ps_chkB_mk p310o72 p310u72_0

theorem p310u73_4 : psChunks p310D p310G p310Y p310k73 (⟨10821, 128, by decide⟩ : Q) 1048575 (⟨33103, 384, by decide⟩ : Q) p310s73_4 = true := rfl
theorem p310u73_3 : psChunks p310D p310G p310Y p310k73 (⟨10821, 128, by decide⟩ : Q) 1048575 (⟨11013, 128, by decide⟩ : Q) p310s73_3 = true := ps_chunks_cons p310c73_3 p310u73_4
theorem p310u73_2 : psChunks p310D p310G p310Y p310k73 (⟨10821, 128, by decide⟩ : Q) 1048575 (⟨10949, 128, by decide⟩ : Q) p310s73_2 = true := ps_chunks_cons p310c73_2 p310u73_3
theorem p310u73_1 : psChunks p310D p310G p310Y p310k73 (⟨10821, 128, by decide⟩ : Q) 1048575 (⟨10885, 128, by decide⟩ : Q) p310s73_1 = true := ps_chunks_cons p310c73_1 p310u73_2
theorem p310u73_0 : psChunks p310D p310G p310Y p310k73 (⟨10821, 128, by decide⟩ : Q) 1048575 (⟨10821, 128, by decide⟩ : Q) p310s73_0 = true := ps_chunks_cons p310c73_0 p310u73_1
theorem p310v73 : psChkB p310D p310G p310Y 1048575 (⟨10821, 128, by decide⟩ : Q) p310k73 = true := ps_chkB_mk p310o73 p310u73_0

theorem p310u74_4 : psChunks p310D p310G p310Y p310k74 (⟨33103, 384, by decide⟩ : Q) 1048575 (⟨33743, 384, by decide⟩ : Q) p310s74_4 = true := rfl
theorem p310u74_3 : psChunks p310D p310G p310Y p310k74 (⟨33103, 384, by decide⟩ : Q) 1048575 (⟨33679, 384, by decide⟩ : Q) p310s74_3 = true := ps_chunks_cons p310c74_3 p310u74_4
theorem p310u74_2 : psChunks p310D p310G p310Y p310k74 (⟨33103, 384, by decide⟩ : Q) 1048575 (⟨33487, 384, by decide⟩ : Q) p310s74_2 = true := ps_chunks_cons p310c74_2 p310u74_3
theorem p310u74_1 : psChunks p310D p310G p310Y p310k74 (⟨33103, 384, by decide⟩ : Q) 1048575 (⟨33295, 384, by decide⟩ : Q) p310s74_1 = true := ps_chunks_cons p310c74_1 p310u74_2
theorem p310u74_0 : psChunks p310D p310G p310Y p310k74 (⟨33103, 384, by decide⟩ : Q) 1048575 (⟨33103, 384, by decide⟩ : Q) p310s74_0 = true := ps_chunks_cons p310c74_0 p310u74_1
theorem p310v74 : psChkB p310D p310G p310Y 1048575 (⟨33103, 384, by decide⟩ : Q) p310k74 = true := ps_chkB_mk p310o74 p310u74_0

theorem p310u75_4 : psChunks p310D p310G p310Y p310k75 (⟨33743, 384, by decide⟩ : Q) 1048575 (⟨11461, 128, by decide⟩ : Q) p310s75_4 = true := rfl
theorem p310u75_3 : psChunks p310D p310G p310Y p310k75 (⟨33743, 384, by decide⟩ : Q) 1048575 (⟨34319, 384, by decide⟩ : Q) p310s75_3 = true := ps_chunks_cons p310c75_3 p310u75_4
theorem p310u75_2 : psChunks p310D p310G p310Y p310k75 (⟨33743, 384, by decide⟩ : Q) 1048575 (⟨34127, 384, by decide⟩ : Q) p310s75_2 = true := ps_chunks_cons p310c75_2 p310u75_3
theorem p310u75_1 : psChunks p310D p310G p310Y p310k75 (⟨33743, 384, by decide⟩ : Q) 1048575 (⟨33935, 384, by decide⟩ : Q) p310s75_1 = true := ps_chunks_cons p310c75_1 p310u75_2
theorem p310u75_0 : psChunks p310D p310G p310Y p310k75 (⟨33743, 384, by decide⟩ : Q) 1048575 (⟨33743, 384, by decide⟩ : Q) p310s75_0 = true := ps_chunks_cons p310c75_0 p310u75_1
theorem p310v75 : psChkB p310D p310G p310Y 1048575 (⟨33743, 384, by decide⟩ : Q) p310k75 = true := ps_chkB_mk p310o75 p310u75_0

theorem p310u76_4 : psChunks p310D p310G p310Y p310k76 (⟨11461, 128, by decide⟩ : Q) 1048575 (⟨35023, 384, by decide⟩ : Q) p310s76_4 = true := rfl
theorem p310u76_3 : psChunks p310D p310G p310Y p310k76 (⟨11461, 128, by decide⟩ : Q) 1048575 (⟨11653, 128, by decide⟩ : Q) p310s76_3 = true := ps_chunks_cons p310c76_3 p310u76_4
theorem p310u76_2 : psChunks p310D p310G p310Y p310k76 (⟨11461, 128, by decide⟩ : Q) 1048575 (⟨11589, 128, by decide⟩ : Q) p310s76_2 = true := ps_chunks_cons p310c76_2 p310u76_3
theorem p310u76_1 : psChunks p310D p310G p310Y p310k76 (⟨11461, 128, by decide⟩ : Q) 1048575 (⟨11525, 128, by decide⟩ : Q) p310s76_1 = true := ps_chunks_cons p310c76_1 p310u76_2
theorem p310u76_0 : psChunks p310D p310G p310Y p310k76 (⟨11461, 128, by decide⟩ : Q) 1048575 (⟨11461, 128, by decide⟩ : Q) p310s76_0 = true := ps_chunks_cons p310c76_0 p310u76_1
theorem p310v76 : psChkB p310D p310G p310Y 1048575 (⟨11461, 128, by decide⟩ : Q) p310k76 = true := ps_chkB_mk p310o76 p310u76_0

theorem p310u77_4 : psChunks p310D p310G p310Y p310k77 (⟨35023, 384, by decide⟩ : Q) 1048575 (⟨35663, 384, by decide⟩ : Q) p310s77_4 = true := rfl
theorem p310u77_3 : psChunks p310D p310G p310Y p310k77 (⟨35023, 384, by decide⟩ : Q) 1048575 (⟨35599, 384, by decide⟩ : Q) p310s77_3 = true := ps_chunks_cons p310c77_3 p310u77_4
theorem p310u77_2 : psChunks p310D p310G p310Y p310k77 (⟨35023, 384, by decide⟩ : Q) 1048575 (⟨35407, 384, by decide⟩ : Q) p310s77_2 = true := ps_chunks_cons p310c77_2 p310u77_3
theorem p310u77_1 : psChunks p310D p310G p310Y p310k77 (⟨35023, 384, by decide⟩ : Q) 1048575 (⟨35215, 384, by decide⟩ : Q) p310s77_1 = true := ps_chunks_cons p310c77_1 p310u77_2
theorem p310u77_0 : psChunks p310D p310G p310Y p310k77 (⟨35023, 384, by decide⟩ : Q) 1048575 (⟨35023, 384, by decide⟩ : Q) p310s77_0 = true := ps_chunks_cons p310c77_0 p310u77_1
theorem p310v77 : psChkB p310D p310G p310Y 1048575 (⟨35023, 384, by decide⟩ : Q) p310k77 = true := ps_chkB_mk p310o77 p310u77_0

theorem p310u78_4 : psChunks p310D p310G p310Y p310k78 (⟨35663, 384, by decide⟩ : Q) 1048575 (⟨12101, 128, by decide⟩ : Q) p310s78_4 = true := rfl
theorem p310u78_3 : psChunks p310D p310G p310Y p310k78 (⟨35663, 384, by decide⟩ : Q) 1048575 (⟨36239, 384, by decide⟩ : Q) p310s78_3 = true := ps_chunks_cons p310c78_3 p310u78_4
theorem p310u78_2 : psChunks p310D p310G p310Y p310k78 (⟨35663, 384, by decide⟩ : Q) 1048575 (⟨36047, 384, by decide⟩ : Q) p310s78_2 = true := ps_chunks_cons p310c78_2 p310u78_3
theorem p310u78_1 : psChunks p310D p310G p310Y p310k78 (⟨35663, 384, by decide⟩ : Q) 1048575 (⟨35855, 384, by decide⟩ : Q) p310s78_1 = true := ps_chunks_cons p310c78_1 p310u78_2
theorem p310u78_0 : psChunks p310D p310G p310Y p310k78 (⟨35663, 384, by decide⟩ : Q) 1048575 (⟨35663, 384, by decide⟩ : Q) p310s78_0 = true := ps_chunks_cons p310c78_0 p310u78_1
theorem p310v78 : psChkB p310D p310G p310Y 1048575 (⟨35663, 384, by decide⟩ : Q) p310k78 = true := ps_chkB_mk p310o78 p310u78_0

theorem p310u79_4 : psChunks p310D p310G p310Y p310k79 (⟨12101, 128, by decide⟩ : Q) 1048575 (⟨36943, 384, by decide⟩ : Q) p310s79_4 = true := rfl
theorem p310u79_3 : psChunks p310D p310G p310Y p310k79 (⟨12101, 128, by decide⟩ : Q) 1048575 (⟨12293, 128, by decide⟩ : Q) p310s79_3 = true := ps_chunks_cons p310c79_3 p310u79_4
theorem p310u79_2 : psChunks p310D p310G p310Y p310k79 (⟨12101, 128, by decide⟩ : Q) 1048575 (⟨12229, 128, by decide⟩ : Q) p310s79_2 = true := ps_chunks_cons p310c79_2 p310u79_3
theorem p310u79_1 : psChunks p310D p310G p310Y p310k79 (⟨12101, 128, by decide⟩ : Q) 1048575 (⟨12165, 128, by decide⟩ : Q) p310s79_1 = true := ps_chunks_cons p310c79_1 p310u79_2
theorem p310u79_0 : psChunks p310D p310G p310Y p310k79 (⟨12101, 128, by decide⟩ : Q) 1048575 (⟨12101, 128, by decide⟩ : Q) p310s79_0 = true := ps_chunks_cons p310c79_0 p310u79_1
theorem p310v79 : psChkB p310D p310G p310Y 1048575 (⟨12101, 128, by decide⟩ : Q) p310k79 = true := ps_chkB_mk p310o79 p310u79_0

theorem p310u80_4 : psChunks p310D p310G p310Y p310k80 (⟨36943, 384, by decide⟩ : Q) 1048575 (⟨37583, 384, by decide⟩ : Q) p310s80_4 = true := rfl
theorem p310u80_3 : psChunks p310D p310G p310Y p310k80 (⟨36943, 384, by decide⟩ : Q) 1048575 (⟨37519, 384, by decide⟩ : Q) p310s80_3 = true := ps_chunks_cons p310c80_3 p310u80_4
theorem p310u80_2 : psChunks p310D p310G p310Y p310k80 (⟨36943, 384, by decide⟩ : Q) 1048575 (⟨37327, 384, by decide⟩ : Q) p310s80_2 = true := ps_chunks_cons p310c80_2 p310u80_3
theorem p310u80_1 : psChunks p310D p310G p310Y p310k80 (⟨36943, 384, by decide⟩ : Q) 1048575 (⟨37135, 384, by decide⟩ : Q) p310s80_1 = true := ps_chunks_cons p310c80_1 p310u80_2
theorem p310u80_0 : psChunks p310D p310G p310Y p310k80 (⟨36943, 384, by decide⟩ : Q) 1048575 (⟨36943, 384, by decide⟩ : Q) p310s80_0 = true := ps_chunks_cons p310c80_0 p310u80_1
theorem p310v80 : psChkB p310D p310G p310Y 1048575 (⟨36943, 384, by decide⟩ : Q) p310k80 = true := ps_chkB_mk p310o80 p310u80_0

theorem p310u81_4 : psChunks p310D p310G p310Y p310k81 (⟨37583, 384, by decide⟩ : Q) 1048575 (⟨12741, 128, by decide⟩ : Q) p310s81_4 = true := rfl
theorem p310u81_3 : psChunks p310D p310G p310Y p310k81 (⟨37583, 384, by decide⟩ : Q) 1048575 (⟨38159, 384, by decide⟩ : Q) p310s81_3 = true := ps_chunks_cons p310c81_3 p310u81_4
theorem p310u81_2 : psChunks p310D p310G p310Y p310k81 (⟨37583, 384, by decide⟩ : Q) 1048575 (⟨37967, 384, by decide⟩ : Q) p310s81_2 = true := ps_chunks_cons p310c81_2 p310u81_3
theorem p310u81_1 : psChunks p310D p310G p310Y p310k81 (⟨37583, 384, by decide⟩ : Q) 1048575 (⟨37775, 384, by decide⟩ : Q) p310s81_1 = true := ps_chunks_cons p310c81_1 p310u81_2
theorem p310u81_0 : psChunks p310D p310G p310Y p310k81 (⟨37583, 384, by decide⟩ : Q) 1048575 (⟨37583, 384, by decide⟩ : Q) p310s81_0 = true := ps_chunks_cons p310c81_0 p310u81_1
theorem p310v81 : psChkB p310D p310G p310Y 1048575 (⟨37583, 384, by decide⟩ : Q) p310k81 = true := ps_chkB_mk p310o81 p310u81_0

theorem p310u82_4 : psChunks p310D p310G p310Y p310k82 (⟨12741, 128, by decide⟩ : Q) 1048575 (⟨38863, 384, by decide⟩ : Q) p310s82_4 = true := rfl
theorem p310u82_3 : psChunks p310D p310G p310Y p310k82 (⟨12741, 128, by decide⟩ : Q) 1048575 (⟨12933, 128, by decide⟩ : Q) p310s82_3 = true := ps_chunks_cons p310c82_3 p310u82_4
theorem p310u82_2 : psChunks p310D p310G p310Y p310k82 (⟨12741, 128, by decide⟩ : Q) 1048575 (⟨12869, 128, by decide⟩ : Q) p310s82_2 = true := ps_chunks_cons p310c82_2 p310u82_3
theorem p310u82_1 : psChunks p310D p310G p310Y p310k82 (⟨12741, 128, by decide⟩ : Q) 1048575 (⟨12805, 128, by decide⟩ : Q) p310s82_1 = true := ps_chunks_cons p310c82_1 p310u82_2
theorem p310u82_0 : psChunks p310D p310G p310Y p310k82 (⟨12741, 128, by decide⟩ : Q) 1048575 (⟨12741, 128, by decide⟩ : Q) p310s82_0 = true := ps_chunks_cons p310c82_0 p310u82_1
theorem p310v82 : psChkB p310D p310G p310Y 1048575 (⟨12741, 128, by decide⟩ : Q) p310k82 = true := ps_chkB_mk p310o82 p310u82_0

theorem p310u83_4 : psChunks p310D p310G p310Y p310k83 (⟨38863, 384, by decide⟩ : Q) 1048575 (⟨39503, 384, by decide⟩ : Q) p310s83_4 = true := rfl
theorem p310u83_3 : psChunks p310D p310G p310Y p310k83 (⟨38863, 384, by decide⟩ : Q) 1048575 (⟨39439, 384, by decide⟩ : Q) p310s83_3 = true := ps_chunks_cons p310c83_3 p310u83_4
theorem p310u83_2 : psChunks p310D p310G p310Y p310k83 (⟨38863, 384, by decide⟩ : Q) 1048575 (⟨39247, 384, by decide⟩ : Q) p310s83_2 = true := ps_chunks_cons p310c83_2 p310u83_3
theorem p310u83_1 : psChunks p310D p310G p310Y p310k83 (⟨38863, 384, by decide⟩ : Q) 1048575 (⟨39055, 384, by decide⟩ : Q) p310s83_1 = true := ps_chunks_cons p310c83_1 p310u83_2
theorem p310u83_0 : psChunks p310D p310G p310Y p310k83 (⟨38863, 384, by decide⟩ : Q) 1048575 (⟨38863, 384, by decide⟩ : Q) p310s83_0 = true := ps_chunks_cons p310c83_0 p310u83_1
theorem p310v83 : psChkB p310D p310G p310Y 1048575 (⟨38863, 384, by decide⟩ : Q) p310k83 = true := ps_chkB_mk p310o83 p310u83_0

theorem p310u84_4 : psChunks p310D p310G p310Y p310k84 (⟨39503, 384, by decide⟩ : Q) 1048575 (⟨13381, 128, by decide⟩ : Q) p310s84_4 = true := rfl
theorem p310u84_3 : psChunks p310D p310G p310Y p310k84 (⟨39503, 384, by decide⟩ : Q) 1048575 (⟨40079, 384, by decide⟩ : Q) p310s84_3 = true := ps_chunks_cons p310c84_3 p310u84_4
theorem p310u84_2 : psChunks p310D p310G p310Y p310k84 (⟨39503, 384, by decide⟩ : Q) 1048575 (⟨39887, 384, by decide⟩ : Q) p310s84_2 = true := ps_chunks_cons p310c84_2 p310u84_3
theorem p310u84_1 : psChunks p310D p310G p310Y p310k84 (⟨39503, 384, by decide⟩ : Q) 1048575 (⟨39695, 384, by decide⟩ : Q) p310s84_1 = true := ps_chunks_cons p310c84_1 p310u84_2
theorem p310u84_0 : psChunks p310D p310G p310Y p310k84 (⟨39503, 384, by decide⟩ : Q) 1048575 (⟨39503, 384, by decide⟩ : Q) p310s84_0 = true := ps_chunks_cons p310c84_0 p310u84_1
theorem p310v84 : psChkB p310D p310G p310Y 1048575 (⟨39503, 384, by decide⟩ : Q) p310k84 = true := ps_chkB_mk p310o84 p310u84_0

theorem p310u85_4 : psChunks p310D p310G p310Y p310k85 (⟨13381, 128, by decide⟩ : Q) 1048575 (⟨40783, 384, by decide⟩ : Q) p310s85_4 = true := rfl
theorem p310u85_3 : psChunks p310D p310G p310Y p310k85 (⟨13381, 128, by decide⟩ : Q) 1048575 (⟨13573, 128, by decide⟩ : Q) p310s85_3 = true := ps_chunks_cons p310c85_3 p310u85_4
theorem p310u85_2 : psChunks p310D p310G p310Y p310k85 (⟨13381, 128, by decide⟩ : Q) 1048575 (⟨13509, 128, by decide⟩ : Q) p310s85_2 = true := ps_chunks_cons p310c85_2 p310u85_3
theorem p310u85_1 : psChunks p310D p310G p310Y p310k85 (⟨13381, 128, by decide⟩ : Q) 1048575 (⟨13445, 128, by decide⟩ : Q) p310s85_1 = true := ps_chunks_cons p310c85_1 p310u85_2
theorem p310u85_0 : psChunks p310D p310G p310Y p310k85 (⟨13381, 128, by decide⟩ : Q) 1048575 (⟨13381, 128, by decide⟩ : Q) p310s85_0 = true := ps_chunks_cons p310c85_0 p310u85_1
theorem p310v85 : psChkB p310D p310G p310Y 1048575 (⟨13381, 128, by decide⟩ : Q) p310k85 = true := ps_chkB_mk p310o85 p310u85_0

theorem p310u86_4 : psChunks p310D p310G p310Y p310k86 (⟨40783, 384, by decide⟩ : Q) 1048575 (⟨41423, 384, by decide⟩ : Q) p310s86_4 = true := rfl
theorem p310u86_3 : psChunks p310D p310G p310Y p310k86 (⟨40783, 384, by decide⟩ : Q) 1048575 (⟨41359, 384, by decide⟩ : Q) p310s86_3 = true := ps_chunks_cons p310c86_3 p310u86_4
theorem p310u86_2 : psChunks p310D p310G p310Y p310k86 (⟨40783, 384, by decide⟩ : Q) 1048575 (⟨41167, 384, by decide⟩ : Q) p310s86_2 = true := ps_chunks_cons p310c86_2 p310u86_3
theorem p310u86_1 : psChunks p310D p310G p310Y p310k86 (⟨40783, 384, by decide⟩ : Q) 1048575 (⟨40975, 384, by decide⟩ : Q) p310s86_1 = true := ps_chunks_cons p310c86_1 p310u86_2
theorem p310u86_0 : psChunks p310D p310G p310Y p310k86 (⟨40783, 384, by decide⟩ : Q) 1048575 (⟨40783, 384, by decide⟩ : Q) p310s86_0 = true := ps_chunks_cons p310c86_0 p310u86_1
theorem p310v86 : psChkB p310D p310G p310Y 1048575 (⟨40783, 384, by decide⟩ : Q) p310k86 = true := ps_chkB_mk p310o86 p310u86_0

theorem p310u87_4 : psChunks p310D p310G p310Y p310k87 (⟨41423, 384, by decide⟩ : Q) 1048575 (⟨14021, 128, by decide⟩ : Q) p310s87_4 = true := rfl
theorem p310u87_3 : psChunks p310D p310G p310Y p310k87 (⟨41423, 384, by decide⟩ : Q) 1048575 (⟨41999, 384, by decide⟩ : Q) p310s87_3 = true := ps_chunks_cons p310c87_3 p310u87_4
theorem p310u87_2 : psChunks p310D p310G p310Y p310k87 (⟨41423, 384, by decide⟩ : Q) 1048575 (⟨41807, 384, by decide⟩ : Q) p310s87_2 = true := ps_chunks_cons p310c87_2 p310u87_3
theorem p310u87_1 : psChunks p310D p310G p310Y p310k87 (⟨41423, 384, by decide⟩ : Q) 1048575 (⟨41615, 384, by decide⟩ : Q) p310s87_1 = true := ps_chunks_cons p310c87_1 p310u87_2
theorem p310u87_0 : psChunks p310D p310G p310Y p310k87 (⟨41423, 384, by decide⟩ : Q) 1048575 (⟨41423, 384, by decide⟩ : Q) p310s87_0 = true := ps_chunks_cons p310c87_0 p310u87_1
theorem p310v87 : psChkB p310D p310G p310Y 1048575 (⟨41423, 384, by decide⟩ : Q) p310k87 = true := ps_chkB_mk p310o87 p310u87_0

theorem p310u88_4 : psChunks p310D p310G p310Y p310k88 (⟨14021, 128, by decide⟩ : Q) 1048575 (⟨42703, 384, by decide⟩ : Q) p310s88_4 = true := rfl
theorem p310u88_3 : psChunks p310D p310G p310Y p310k88 (⟨14021, 128, by decide⟩ : Q) 1048575 (⟨14213, 128, by decide⟩ : Q) p310s88_3 = true := ps_chunks_cons p310c88_3 p310u88_4
theorem p310u88_2 : psChunks p310D p310G p310Y p310k88 (⟨14021, 128, by decide⟩ : Q) 1048575 (⟨14149, 128, by decide⟩ : Q) p310s88_2 = true := ps_chunks_cons p310c88_2 p310u88_3
theorem p310u88_1 : psChunks p310D p310G p310Y p310k88 (⟨14021, 128, by decide⟩ : Q) 1048575 (⟨14085, 128, by decide⟩ : Q) p310s88_1 = true := ps_chunks_cons p310c88_1 p310u88_2
theorem p310u88_0 : psChunks p310D p310G p310Y p310k88 (⟨14021, 128, by decide⟩ : Q) 1048575 (⟨14021, 128, by decide⟩ : Q) p310s88_0 = true := ps_chunks_cons p310c88_0 p310u88_1
theorem p310v88 : psChkB p310D p310G p310Y 1048575 (⟨14021, 128, by decide⟩ : Q) p310k88 = true := ps_chkB_mk p310o88 p310u88_0

theorem p310u89_4 : psChunks p310D p310G p310Y p310k89 (⟨42703, 384, by decide⟩ : Q) 1048575 (⟨43343, 384, by decide⟩ : Q) p310s89_4 = true := rfl
theorem p310u89_3 : psChunks p310D p310G p310Y p310k89 (⟨42703, 384, by decide⟩ : Q) 1048575 (⟨43279, 384, by decide⟩ : Q) p310s89_3 = true := ps_chunks_cons p310c89_3 p310u89_4
theorem p310u89_2 : psChunks p310D p310G p310Y p310k89 (⟨42703, 384, by decide⟩ : Q) 1048575 (⟨43087, 384, by decide⟩ : Q) p310s89_2 = true := ps_chunks_cons p310c89_2 p310u89_3
theorem p310u89_1 : psChunks p310D p310G p310Y p310k89 (⟨42703, 384, by decide⟩ : Q) 1048575 (⟨42895, 384, by decide⟩ : Q) p310s89_1 = true := ps_chunks_cons p310c89_1 p310u89_2
theorem p310u89_0 : psChunks p310D p310G p310Y p310k89 (⟨42703, 384, by decide⟩ : Q) 1048575 (⟨42703, 384, by decide⟩ : Q) p310s89_0 = true := ps_chunks_cons p310c89_0 p310u89_1
theorem p310v89 : psChkB p310D p310G p310Y 1048575 (⟨42703, 384, by decide⟩ : Q) p310k89 = true := ps_chkB_mk p310o89 p310u89_0

theorem p310u90_4 : psChunks p310D p310G p310Y p310k90 (⟨43343, 384, by decide⟩ : Q) 1048575 (⟨14661, 128, by decide⟩ : Q) p310s90_4 = true := rfl
theorem p310u90_3 : psChunks p310D p310G p310Y p310k90 (⟨43343, 384, by decide⟩ : Q) 1048575 (⟨43919, 384, by decide⟩ : Q) p310s90_3 = true := ps_chunks_cons p310c90_3 p310u90_4
theorem p310u90_2 : psChunks p310D p310G p310Y p310k90 (⟨43343, 384, by decide⟩ : Q) 1048575 (⟨43727, 384, by decide⟩ : Q) p310s90_2 = true := ps_chunks_cons p310c90_2 p310u90_3
theorem p310u90_1 : psChunks p310D p310G p310Y p310k90 (⟨43343, 384, by decide⟩ : Q) 1048575 (⟨43535, 384, by decide⟩ : Q) p310s90_1 = true := ps_chunks_cons p310c90_1 p310u90_2
theorem p310u90_0 : psChunks p310D p310G p310Y p310k90 (⟨43343, 384, by decide⟩ : Q) 1048575 (⟨43343, 384, by decide⟩ : Q) p310s90_0 = true := ps_chunks_cons p310c90_0 p310u90_1
theorem p310v90 : psChkB p310D p310G p310Y 1048575 (⟨43343, 384, by decide⟩ : Q) p310k90 = true := ps_chkB_mk p310o90 p310u90_0

theorem p310u91_4 : psChunks p310D p310G p310Y p310k91 (⟨14661, 128, by decide⟩ : Q) 1048575 (⟨44623, 384, by decide⟩ : Q) p310s91_4 = true := rfl
theorem p310u91_3 : psChunks p310D p310G p310Y p310k91 (⟨14661, 128, by decide⟩ : Q) 1048575 (⟨14853, 128, by decide⟩ : Q) p310s91_3 = true := ps_chunks_cons p310c91_3 p310u91_4
theorem p310u91_2 : psChunks p310D p310G p310Y p310k91 (⟨14661, 128, by decide⟩ : Q) 1048575 (⟨14789, 128, by decide⟩ : Q) p310s91_2 = true := ps_chunks_cons p310c91_2 p310u91_3
theorem p310u91_1 : psChunks p310D p310G p310Y p310k91 (⟨14661, 128, by decide⟩ : Q) 1048575 (⟨14725, 128, by decide⟩ : Q) p310s91_1 = true := ps_chunks_cons p310c91_1 p310u91_2
theorem p310u91_0 : psChunks p310D p310G p310Y p310k91 (⟨14661, 128, by decide⟩ : Q) 1048575 (⟨14661, 128, by decide⟩ : Q) p310s91_0 = true := ps_chunks_cons p310c91_0 p310u91_1
theorem p310v91 : psChkB p310D p310G p310Y 1048575 (⟨14661, 128, by decide⟩ : Q) p310k91 = true := ps_chkB_mk p310o91 p310u91_0

theorem p310u92_4 : psChunks p310D p310G p310Y p310k92 (⟨44623, 384, by decide⟩ : Q) 1048575 (⟨45263, 384, by decide⟩ : Q) p310s92_4 = true := rfl
theorem p310u92_3 : psChunks p310D p310G p310Y p310k92 (⟨44623, 384, by decide⟩ : Q) 1048575 (⟨45199, 384, by decide⟩ : Q) p310s92_3 = true := ps_chunks_cons p310c92_3 p310u92_4
theorem p310u92_2 : psChunks p310D p310G p310Y p310k92 (⟨44623, 384, by decide⟩ : Q) 1048575 (⟨45007, 384, by decide⟩ : Q) p310s92_2 = true := ps_chunks_cons p310c92_2 p310u92_3
theorem p310u92_1 : psChunks p310D p310G p310Y p310k92 (⟨44623, 384, by decide⟩ : Q) 1048575 (⟨44815, 384, by decide⟩ : Q) p310s92_1 = true := ps_chunks_cons p310c92_1 p310u92_2
theorem p310u92_0 : psChunks p310D p310G p310Y p310k92 (⟨44623, 384, by decide⟩ : Q) 1048575 (⟨44623, 384, by decide⟩ : Q) p310s92_0 = true := ps_chunks_cons p310c92_0 p310u92_1
theorem p310v92 : psChkB p310D p310G p310Y 1048575 (⟨44623, 384, by decide⟩ : Q) p310k92 = true := ps_chkB_mk p310o92 p310u92_0

theorem p310u93_4 : psChunks p310D p310G p310Y p310k93 (⟨45263, 384, by decide⟩ : Q) 1048575 (⟨15301, 128, by decide⟩ : Q) p310s93_4 = true := rfl
theorem p310u93_3 : psChunks p310D p310G p310Y p310k93 (⟨45263, 384, by decide⟩ : Q) 1048575 (⟨45839, 384, by decide⟩ : Q) p310s93_3 = true := ps_chunks_cons p310c93_3 p310u93_4
theorem p310u93_2 : psChunks p310D p310G p310Y p310k93 (⟨45263, 384, by decide⟩ : Q) 1048575 (⟨45647, 384, by decide⟩ : Q) p310s93_2 = true := ps_chunks_cons p310c93_2 p310u93_3
theorem p310u93_1 : psChunks p310D p310G p310Y p310k93 (⟨45263, 384, by decide⟩ : Q) 1048575 (⟨45455, 384, by decide⟩ : Q) p310s93_1 = true := ps_chunks_cons p310c93_1 p310u93_2
theorem p310u93_0 : psChunks p310D p310G p310Y p310k93 (⟨45263, 384, by decide⟩ : Q) 1048575 (⟨45263, 384, by decide⟩ : Q) p310s93_0 = true := ps_chunks_cons p310c93_0 p310u93_1
theorem p310v93 : psChkB p310D p310G p310Y 1048575 (⟨45263, 384, by decide⟩ : Q) p310k93 = true := ps_chkB_mk p310o93 p310u93_0

theorem p310u94_4 : psChunks p310D p310G p310Y p310k94 (⟨15301, 128, by decide⟩ : Q) 1048575 (⟨46543, 384, by decide⟩ : Q) p310s94_4 = true := rfl
theorem p310u94_3 : psChunks p310D p310G p310Y p310k94 (⟨15301, 128, by decide⟩ : Q) 1048575 (⟨15493, 128, by decide⟩ : Q) p310s94_3 = true := ps_chunks_cons p310c94_3 p310u94_4
theorem p310u94_2 : psChunks p310D p310G p310Y p310k94 (⟨15301, 128, by decide⟩ : Q) 1048575 (⟨15429, 128, by decide⟩ : Q) p310s94_2 = true := ps_chunks_cons p310c94_2 p310u94_3
theorem p310u94_1 : psChunks p310D p310G p310Y p310k94 (⟨15301, 128, by decide⟩ : Q) 1048575 (⟨15365, 128, by decide⟩ : Q) p310s94_1 = true := ps_chunks_cons p310c94_1 p310u94_2
theorem p310u94_0 : psChunks p310D p310G p310Y p310k94 (⟨15301, 128, by decide⟩ : Q) 1048575 (⟨15301, 128, by decide⟩ : Q) p310s94_0 = true := ps_chunks_cons p310c94_0 p310u94_1
theorem p310v94 : psChkB p310D p310G p310Y 1048575 (⟨15301, 128, by decide⟩ : Q) p310k94 = true := ps_chkB_mk p310o94 p310u94_0

theorem p310u95_4 : psChunks p310D p310G p310Y p310k95 (⟨46543, 384, by decide⟩ : Q) 1048575 (⟨47183, 384, by decide⟩ : Q) p310s95_4 = true := rfl
theorem p310u95_3 : psChunks p310D p310G p310Y p310k95 (⟨46543, 384, by decide⟩ : Q) 1048575 (⟨47119, 384, by decide⟩ : Q) p310s95_3 = true := ps_chunks_cons p310c95_3 p310u95_4
theorem p310u95_2 : psChunks p310D p310G p310Y p310k95 (⟨46543, 384, by decide⟩ : Q) 1048575 (⟨46927, 384, by decide⟩ : Q) p310s95_2 = true := ps_chunks_cons p310c95_2 p310u95_3
theorem p310u95_1 : psChunks p310D p310G p310Y p310k95 (⟨46543, 384, by decide⟩ : Q) 1048575 (⟨46735, 384, by decide⟩ : Q) p310s95_1 = true := ps_chunks_cons p310c95_1 p310u95_2
theorem p310u95_0 : psChunks p310D p310G p310Y p310k95 (⟨46543, 384, by decide⟩ : Q) 1048575 (⟨46543, 384, by decide⟩ : Q) p310s95_0 = true := ps_chunks_cons p310c95_0 p310u95_1
theorem p310v95 : psChkB p310D p310G p310Y 1048575 (⟨46543, 384, by decide⟩ : Q) p310k95 = true := ps_chkB_mk p310o95 p310u95_0

theorem p310u96_4 : psChunks p310D p310G p310Y p310k96 (⟨47183, 384, by decide⟩ : Q) 1048575 (⟨15941, 128, by decide⟩ : Q) p310s96_4 = true := rfl
theorem p310u96_3 : psChunks p310D p310G p310Y p310k96 (⟨47183, 384, by decide⟩ : Q) 1048575 (⟨47759, 384, by decide⟩ : Q) p310s96_3 = true := ps_chunks_cons p310c96_3 p310u96_4
theorem p310u96_2 : psChunks p310D p310G p310Y p310k96 (⟨47183, 384, by decide⟩ : Q) 1048575 (⟨47567, 384, by decide⟩ : Q) p310s96_2 = true := ps_chunks_cons p310c96_2 p310u96_3
theorem p310u96_1 : psChunks p310D p310G p310Y p310k96 (⟨47183, 384, by decide⟩ : Q) 1048575 (⟨47375, 384, by decide⟩ : Q) p310s96_1 = true := ps_chunks_cons p310c96_1 p310u96_2
theorem p310u96_0 : psChunks p310D p310G p310Y p310k96 (⟨47183, 384, by decide⟩ : Q) 1048575 (⟨47183, 384, by decide⟩ : Q) p310s96_0 = true := ps_chunks_cons p310c96_0 p310u96_1
theorem p310v96 : psChkB p310D p310G p310Y 1048575 (⟨47183, 384, by decide⟩ : Q) p310k96 = true := ps_chkB_mk p310o96 p310u96_0

theorem p310u97_4 : psChunks p310D p310G p310Y p310k97 (⟨15941, 128, by decide⟩ : Q) 1048575 (⟨48463, 384, by decide⟩ : Q) p310s97_4 = true := rfl
theorem p310u97_3 : psChunks p310D p310G p310Y p310k97 (⟨15941, 128, by decide⟩ : Q) 1048575 (⟨16133, 128, by decide⟩ : Q) p310s97_3 = true := ps_chunks_cons p310c97_3 p310u97_4
theorem p310u97_2 : psChunks p310D p310G p310Y p310k97 (⟨15941, 128, by decide⟩ : Q) 1048575 (⟨16069, 128, by decide⟩ : Q) p310s97_2 = true := ps_chunks_cons p310c97_2 p310u97_3
theorem p310u97_1 : psChunks p310D p310G p310Y p310k97 (⟨15941, 128, by decide⟩ : Q) 1048575 (⟨16005, 128, by decide⟩ : Q) p310s97_1 = true := ps_chunks_cons p310c97_1 p310u97_2
theorem p310u97_0 : psChunks p310D p310G p310Y p310k97 (⟨15941, 128, by decide⟩ : Q) 1048575 (⟨15941, 128, by decide⟩ : Q) p310s97_0 = true := ps_chunks_cons p310c97_0 p310u97_1
theorem p310v97 : psChkB p310D p310G p310Y 1048575 (⟨15941, 128, by decide⟩ : Q) p310k97 = true := ps_chkB_mk p310o97 p310u97_0

theorem p310u98_4 : psChunks p310D p310G p310Y p310k98 (⟨48463, 384, by decide⟩ : Q) 1048575 (⟨49103, 384, by decide⟩ : Q) p310s98_4 = true := rfl
theorem p310u98_3 : psChunks p310D p310G p310Y p310k98 (⟨48463, 384, by decide⟩ : Q) 1048575 (⟨49039, 384, by decide⟩ : Q) p310s98_3 = true := ps_chunks_cons p310c98_3 p310u98_4
theorem p310u98_2 : psChunks p310D p310G p310Y p310k98 (⟨48463, 384, by decide⟩ : Q) 1048575 (⟨48847, 384, by decide⟩ : Q) p310s98_2 = true := ps_chunks_cons p310c98_2 p310u98_3
theorem p310u98_1 : psChunks p310D p310G p310Y p310k98 (⟨48463, 384, by decide⟩ : Q) 1048575 (⟨48655, 384, by decide⟩ : Q) p310s98_1 = true := ps_chunks_cons p310c98_1 p310u98_2
theorem p310u98_0 : psChunks p310D p310G p310Y p310k98 (⟨48463, 384, by decide⟩ : Q) 1048575 (⟨48463, 384, by decide⟩ : Q) p310s98_0 = true := ps_chunks_cons p310c98_0 p310u98_1
theorem p310v98 : psChkB p310D p310G p310Y 1048575 (⟨48463, 384, by decide⟩ : Q) p310k98 = true := ps_chkB_mk p310o98 p310u98_0

theorem p310u99_4 : psChunks p310D p310G p310Y p310k99 (⟨49103, 384, by decide⟩ : Q) 1048575 (⟨16581, 128, by decide⟩ : Q) p310s99_4 = true := rfl
theorem p310u99_3 : psChunks p310D p310G p310Y p310k99 (⟨49103, 384, by decide⟩ : Q) 1048575 (⟨49679, 384, by decide⟩ : Q) p310s99_3 = true := ps_chunks_cons p310c99_3 p310u99_4
theorem p310u99_2 : psChunks p310D p310G p310Y p310k99 (⟨49103, 384, by decide⟩ : Q) 1048575 (⟨49487, 384, by decide⟩ : Q) p310s99_2 = true := ps_chunks_cons p310c99_2 p310u99_3
theorem p310u99_1 : psChunks p310D p310G p310Y p310k99 (⟨49103, 384, by decide⟩ : Q) 1048575 (⟨49295, 384, by decide⟩ : Q) p310s99_1 = true := ps_chunks_cons p310c99_1 p310u99_2
theorem p310u99_0 : psChunks p310D p310G p310Y p310k99 (⟨49103, 384, by decide⟩ : Q) 1048575 (⟨49103, 384, by decide⟩ : Q) p310s99_0 = true := ps_chunks_cons p310c99_0 p310u99_1
theorem p310v99 : psChkB p310D p310G p310Y 1048575 (⟨49103, 384, by decide⟩ : Q) p310k99 = true := ps_chkB_mk p310o99 p310u99_0

theorem p310u100_4 : psChunks p310D p310G p310Y p310k100 (⟨16581, 128, by decide⟩ : Q) 1048575 (⟨50383, 384, by decide⟩ : Q) p310s100_4 = true := rfl
theorem p310u100_3 : psChunks p310D p310G p310Y p310k100 (⟨16581, 128, by decide⟩ : Q) 1048575 (⟨16773, 128, by decide⟩ : Q) p310s100_3 = true := ps_chunks_cons p310c100_3 p310u100_4
theorem p310u100_2 : psChunks p310D p310G p310Y p310k100 (⟨16581, 128, by decide⟩ : Q) 1048575 (⟨16709, 128, by decide⟩ : Q) p310s100_2 = true := ps_chunks_cons p310c100_2 p310u100_3
theorem p310u100_1 : psChunks p310D p310G p310Y p310k100 (⟨16581, 128, by decide⟩ : Q) 1048575 (⟨16645, 128, by decide⟩ : Q) p310s100_1 = true := ps_chunks_cons p310c100_1 p310u100_2
theorem p310u100_0 : psChunks p310D p310G p310Y p310k100 (⟨16581, 128, by decide⟩ : Q) 1048575 (⟨16581, 128, by decide⟩ : Q) p310s100_0 = true := ps_chunks_cons p310c100_0 p310u100_1
theorem p310v100 : psChkB p310D p310G p310Y 1048575 (⟨16581, 128, by decide⟩ : Q) p310k100 = true := ps_chkB_mk p310o100 p310u100_0

theorem p310u101_4 : psChunks p310D p310G p310Y p310k101 (⟨50383, 384, by decide⟩ : Q) 1048575 (⟨51023, 384, by decide⟩ : Q) p310s101_4 = true := rfl
theorem p310u101_3 : psChunks p310D p310G p310Y p310k101 (⟨50383, 384, by decide⟩ : Q) 1048575 (⟨50959, 384, by decide⟩ : Q) p310s101_3 = true := ps_chunks_cons p310c101_3 p310u101_4
theorem p310u101_2 : psChunks p310D p310G p310Y p310k101 (⟨50383, 384, by decide⟩ : Q) 1048575 (⟨50767, 384, by decide⟩ : Q) p310s101_2 = true := ps_chunks_cons p310c101_2 p310u101_3
theorem p310u101_1 : psChunks p310D p310G p310Y p310k101 (⟨50383, 384, by decide⟩ : Q) 1048575 (⟨50575, 384, by decide⟩ : Q) p310s101_1 = true := ps_chunks_cons p310c101_1 p310u101_2
theorem p310u101_0 : psChunks p310D p310G p310Y p310k101 (⟨50383, 384, by decide⟩ : Q) 1048575 (⟨50383, 384, by decide⟩ : Q) p310s101_0 = true := ps_chunks_cons p310c101_0 p310u101_1
theorem p310v101 : psChkB p310D p310G p310Y 1048575 (⟨50383, 384, by decide⟩ : Q) p310k101 = true := ps_chkB_mk p310o101 p310u101_0

theorem p310u102_4 : psChunks p310D p310G p310Y p310k102 (⟨51023, 384, by decide⟩ : Q) 1048575 (⟨17221, 128, by decide⟩ : Q) p310s102_4 = true := rfl
theorem p310u102_3 : psChunks p310D p310G p310Y p310k102 (⟨51023, 384, by decide⟩ : Q) 1048575 (⟨51599, 384, by decide⟩ : Q) p310s102_3 = true := ps_chunks_cons p310c102_3 p310u102_4
theorem p310u102_2 : psChunks p310D p310G p310Y p310k102 (⟨51023, 384, by decide⟩ : Q) 1048575 (⟨51407, 384, by decide⟩ : Q) p310s102_2 = true := ps_chunks_cons p310c102_2 p310u102_3
theorem p310u102_1 : psChunks p310D p310G p310Y p310k102 (⟨51023, 384, by decide⟩ : Q) 1048575 (⟨51215, 384, by decide⟩ : Q) p310s102_1 = true := ps_chunks_cons p310c102_1 p310u102_2
theorem p310u102_0 : psChunks p310D p310G p310Y p310k102 (⟨51023, 384, by decide⟩ : Q) 1048575 (⟨51023, 384, by decide⟩ : Q) p310s102_0 = true := ps_chunks_cons p310c102_0 p310u102_1
theorem p310v102 : psChkB p310D p310G p310Y 1048575 (⟨51023, 384, by decide⟩ : Q) p310k102 = true := ps_chkB_mk p310o102 p310u102_0

theorem p310u103_4 : psChunks p310D p310G p310Y p310k103 (⟨17221, 128, by decide⟩ : Q) 1048575 (⟨52303, 384, by decide⟩ : Q) p310s103_4 = true := rfl
theorem p310u103_3 : psChunks p310D p310G p310Y p310k103 (⟨17221, 128, by decide⟩ : Q) 1048575 (⟨17413, 128, by decide⟩ : Q) p310s103_3 = true := ps_chunks_cons p310c103_3 p310u103_4
theorem p310u103_2 : psChunks p310D p310G p310Y p310k103 (⟨17221, 128, by decide⟩ : Q) 1048575 (⟨17349, 128, by decide⟩ : Q) p310s103_2 = true := ps_chunks_cons p310c103_2 p310u103_3
theorem p310u103_1 : psChunks p310D p310G p310Y p310k103 (⟨17221, 128, by decide⟩ : Q) 1048575 (⟨17285, 128, by decide⟩ : Q) p310s103_1 = true := ps_chunks_cons p310c103_1 p310u103_2
theorem p310u103_0 : psChunks p310D p310G p310Y p310k103 (⟨17221, 128, by decide⟩ : Q) 1048575 (⟨17221, 128, by decide⟩ : Q) p310s103_0 = true := ps_chunks_cons p310c103_0 p310u103_1
theorem p310v103 : psChkB p310D p310G p310Y 1048575 (⟨17221, 128, by decide⟩ : Q) p310k103 = true := ps_chkB_mk p310o103 p310u103_0

theorem p310u104_4 : psChunks p310D p310G p310Y p310k104 (⟨52303, 384, by decide⟩ : Q) 1048575 (⟨52943, 384, by decide⟩ : Q) p310s104_4 = true := rfl
theorem p310u104_3 : psChunks p310D p310G p310Y p310k104 (⟨52303, 384, by decide⟩ : Q) 1048575 (⟨52879, 384, by decide⟩ : Q) p310s104_3 = true := ps_chunks_cons p310c104_3 p310u104_4
theorem p310u104_2 : psChunks p310D p310G p310Y p310k104 (⟨52303, 384, by decide⟩ : Q) 1048575 (⟨52687, 384, by decide⟩ : Q) p310s104_2 = true := ps_chunks_cons p310c104_2 p310u104_3
theorem p310u104_1 : psChunks p310D p310G p310Y p310k104 (⟨52303, 384, by decide⟩ : Q) 1048575 (⟨52495, 384, by decide⟩ : Q) p310s104_1 = true := ps_chunks_cons p310c104_1 p310u104_2
theorem p310u104_0 : psChunks p310D p310G p310Y p310k104 (⟨52303, 384, by decide⟩ : Q) 1048575 (⟨52303, 384, by decide⟩ : Q) p310s104_0 = true := ps_chunks_cons p310c104_0 p310u104_1
theorem p310v104 : psChkB p310D p310G p310Y 1048575 (⟨52303, 384, by decide⟩ : Q) p310k104 = true := ps_chkB_mk p310o104 p310u104_0

theorem p310u105_4 : psChunks p310D p310G p310Y p310k105 (⟨52943, 384, by decide⟩ : Q) 1048575 (⟨17861, 128, by decide⟩ : Q) p310s105_4 = true := rfl
theorem p310u105_3 : psChunks p310D p310G p310Y p310k105 (⟨52943, 384, by decide⟩ : Q) 1048575 (⟨53519, 384, by decide⟩ : Q) p310s105_3 = true := ps_chunks_cons p310c105_3 p310u105_4
theorem p310u105_2 : psChunks p310D p310G p310Y p310k105 (⟨52943, 384, by decide⟩ : Q) 1048575 (⟨53327, 384, by decide⟩ : Q) p310s105_2 = true := ps_chunks_cons p310c105_2 p310u105_3
theorem p310u105_1 : psChunks p310D p310G p310Y p310k105 (⟨52943, 384, by decide⟩ : Q) 1048575 (⟨53135, 384, by decide⟩ : Q) p310s105_1 = true := ps_chunks_cons p310c105_1 p310u105_2
theorem p310u105_0 : psChunks p310D p310G p310Y p310k105 (⟨52943, 384, by decide⟩ : Q) 1048575 (⟨52943, 384, by decide⟩ : Q) p310s105_0 = true := ps_chunks_cons p310c105_0 p310u105_1
theorem p310v105 : psChkB p310D p310G p310Y 1048575 (⟨52943, 384, by decide⟩ : Q) p310k105 = true := ps_chkB_mk p310o105 p310u105_0

theorem p310u106_4 : psChunks p310D p310G p310Y p310k106 (⟨17861, 128, by decide⟩ : Q) 1048575 (⟨54223, 384, by decide⟩ : Q) p310s106_4 = true := rfl
theorem p310u106_3 : psChunks p310D p310G p310Y p310k106 (⟨17861, 128, by decide⟩ : Q) 1048575 (⟨18053, 128, by decide⟩ : Q) p310s106_3 = true := ps_chunks_cons p310c106_3 p310u106_4
theorem p310u106_2 : psChunks p310D p310G p310Y p310k106 (⟨17861, 128, by decide⟩ : Q) 1048575 (⟨17989, 128, by decide⟩ : Q) p310s106_2 = true := ps_chunks_cons p310c106_2 p310u106_3
theorem p310u106_1 : psChunks p310D p310G p310Y p310k106 (⟨17861, 128, by decide⟩ : Q) 1048575 (⟨17925, 128, by decide⟩ : Q) p310s106_1 = true := ps_chunks_cons p310c106_1 p310u106_2
theorem p310u106_0 : psChunks p310D p310G p310Y p310k106 (⟨17861, 128, by decide⟩ : Q) 1048575 (⟨17861, 128, by decide⟩ : Q) p310s106_0 = true := ps_chunks_cons p310c106_0 p310u106_1
theorem p310v106 : psChkB p310D p310G p310Y 1048575 (⟨17861, 128, by decide⟩ : Q) p310k106 = true := ps_chkB_mk p310o106 p310u106_0

theorem p310u107_4 : psChunks p310D p310G p310Y p310k107 (⟨54223, 384, by decide⟩ : Q) 1048575 (⟨54863, 384, by decide⟩ : Q) p310s107_4 = true := rfl
theorem p310u107_3 : psChunks p310D p310G p310Y p310k107 (⟨54223, 384, by decide⟩ : Q) 1048575 (⟨54799, 384, by decide⟩ : Q) p310s107_3 = true := ps_chunks_cons p310c107_3 p310u107_4
theorem p310u107_2 : psChunks p310D p310G p310Y p310k107 (⟨54223, 384, by decide⟩ : Q) 1048575 (⟨54607, 384, by decide⟩ : Q) p310s107_2 = true := ps_chunks_cons p310c107_2 p310u107_3
theorem p310u107_1 : psChunks p310D p310G p310Y p310k107 (⟨54223, 384, by decide⟩ : Q) 1048575 (⟨54415, 384, by decide⟩ : Q) p310s107_1 = true := ps_chunks_cons p310c107_1 p310u107_2
theorem p310u107_0 : psChunks p310D p310G p310Y p310k107 (⟨54223, 384, by decide⟩ : Q) 1048575 (⟨54223, 384, by decide⟩ : Q) p310s107_0 = true := ps_chunks_cons p310c107_0 p310u107_1
theorem p310v107 : psChkB p310D p310G p310Y 1048575 (⟨54223, 384, by decide⟩ : Q) p310k107 = true := ps_chkB_mk p310o107 p310u107_0

theorem p310u108_4 : psChunks p310D p310G p310Y p310k108 (⟨54863, 384, by decide⟩ : Q) 1048575 (⟨18501, 128, by decide⟩ : Q) p310s108_4 = true := rfl
theorem p310u108_3 : psChunks p310D p310G p310Y p310k108 (⟨54863, 384, by decide⟩ : Q) 1048575 (⟨55439, 384, by decide⟩ : Q) p310s108_3 = true := ps_chunks_cons p310c108_3 p310u108_4
theorem p310u108_2 : psChunks p310D p310G p310Y p310k108 (⟨54863, 384, by decide⟩ : Q) 1048575 (⟨55247, 384, by decide⟩ : Q) p310s108_2 = true := ps_chunks_cons p310c108_2 p310u108_3
theorem p310u108_1 : psChunks p310D p310G p310Y p310k108 (⟨54863, 384, by decide⟩ : Q) 1048575 (⟨55055, 384, by decide⟩ : Q) p310s108_1 = true := ps_chunks_cons p310c108_1 p310u108_2
theorem p310u108_0 : psChunks p310D p310G p310Y p310k108 (⟨54863, 384, by decide⟩ : Q) 1048575 (⟨54863, 384, by decide⟩ : Q) p310s108_0 = true := ps_chunks_cons p310c108_0 p310u108_1
theorem p310v108 : psChkB p310D p310G p310Y 1048575 (⟨54863, 384, by decide⟩ : Q) p310k108 = true := ps_chkB_mk p310o108 p310u108_0

theorem p310u109_4 : psChunks p310D p310G p310Y p310k109 (⟨18501, 128, by decide⟩ : Q) 1048575 (⟨56143, 384, by decide⟩ : Q) p310s109_4 = true := rfl
theorem p310u109_3 : psChunks p310D p310G p310Y p310k109 (⟨18501, 128, by decide⟩ : Q) 1048575 (⟨18693, 128, by decide⟩ : Q) p310s109_3 = true := ps_chunks_cons p310c109_3 p310u109_4
theorem p310u109_2 : psChunks p310D p310G p310Y p310k109 (⟨18501, 128, by decide⟩ : Q) 1048575 (⟨18629, 128, by decide⟩ : Q) p310s109_2 = true := ps_chunks_cons p310c109_2 p310u109_3
theorem p310u109_1 : psChunks p310D p310G p310Y p310k109 (⟨18501, 128, by decide⟩ : Q) 1048575 (⟨18565, 128, by decide⟩ : Q) p310s109_1 = true := ps_chunks_cons p310c109_1 p310u109_2
theorem p310u109_0 : psChunks p310D p310G p310Y p310k109 (⟨18501, 128, by decide⟩ : Q) 1048575 (⟨18501, 128, by decide⟩ : Q) p310s109_0 = true := ps_chunks_cons p310c109_0 p310u109_1
theorem p310v109 : psChkB p310D p310G p310Y 1048575 (⟨18501, 128, by decide⟩ : Q) p310k109 = true := ps_chkB_mk p310o109 p310u109_0

theorem p310u110_4 : psChunks p310D p310G p310Y p310k110 (⟨56143, 384, by decide⟩ : Q) 1048575 (⟨56783, 384, by decide⟩ : Q) p310s110_4 = true := rfl
theorem p310u110_3 : psChunks p310D p310G p310Y p310k110 (⟨56143, 384, by decide⟩ : Q) 1048575 (⟨56719, 384, by decide⟩ : Q) p310s110_3 = true := ps_chunks_cons p310c110_3 p310u110_4
theorem p310u110_2 : psChunks p310D p310G p310Y p310k110 (⟨56143, 384, by decide⟩ : Q) 1048575 (⟨56527, 384, by decide⟩ : Q) p310s110_2 = true := ps_chunks_cons p310c110_2 p310u110_3
theorem p310u110_1 : psChunks p310D p310G p310Y p310k110 (⟨56143, 384, by decide⟩ : Q) 1048575 (⟨56335, 384, by decide⟩ : Q) p310s110_1 = true := ps_chunks_cons p310c110_1 p310u110_2
theorem p310u110_0 : psChunks p310D p310G p310Y p310k110 (⟨56143, 384, by decide⟩ : Q) 1048575 (⟨56143, 384, by decide⟩ : Q) p310s110_0 = true := ps_chunks_cons p310c110_0 p310u110_1
theorem p310v110 : psChkB p310D p310G p310Y 1048575 (⟨56143, 384, by decide⟩ : Q) p310k110 = true := ps_chkB_mk p310o110 p310u110_0

theorem p310u111_4 : psChunks p310D p310G p310Y p310k111 (⟨56783, 384, by decide⟩ : Q) 1048575 (⟨19141, 128, by decide⟩ : Q) p310s111_4 = true := rfl
theorem p310u111_3 : psChunks p310D p310G p310Y p310k111 (⟨56783, 384, by decide⟩ : Q) 1048575 (⟨57359, 384, by decide⟩ : Q) p310s111_3 = true := ps_chunks_cons p310c111_3 p310u111_4
theorem p310u111_2 : psChunks p310D p310G p310Y p310k111 (⟨56783, 384, by decide⟩ : Q) 1048575 (⟨57167, 384, by decide⟩ : Q) p310s111_2 = true := ps_chunks_cons p310c111_2 p310u111_3
theorem p310u111_1 : psChunks p310D p310G p310Y p310k111 (⟨56783, 384, by decide⟩ : Q) 1048575 (⟨56975, 384, by decide⟩ : Q) p310s111_1 = true := ps_chunks_cons p310c111_1 p310u111_2
theorem p310u111_0 : psChunks p310D p310G p310Y p310k111 (⟨56783, 384, by decide⟩ : Q) 1048575 (⟨56783, 384, by decide⟩ : Q) p310s111_0 = true := ps_chunks_cons p310c111_0 p310u111_1
theorem p310v111 : psChkB p310D p310G p310Y 1048575 (⟨56783, 384, by decide⟩ : Q) p310k111 = true := ps_chkB_mk p310o111 p310u111_0

theorem p310u112_4 : psChunks p310D p310G p310Y p310k112 (⟨19141, 128, by decide⟩ : Q) 1048575 (⟨58063, 384, by decide⟩ : Q) p310s112_4 = true := rfl
theorem p310u112_3 : psChunks p310D p310G p310Y p310k112 (⟨19141, 128, by decide⟩ : Q) 1048575 (⟨19333, 128, by decide⟩ : Q) p310s112_3 = true := ps_chunks_cons p310c112_3 p310u112_4
theorem p310u112_2 : psChunks p310D p310G p310Y p310k112 (⟨19141, 128, by decide⟩ : Q) 1048575 (⟨19269, 128, by decide⟩ : Q) p310s112_2 = true := ps_chunks_cons p310c112_2 p310u112_3
theorem p310u112_1 : psChunks p310D p310G p310Y p310k112 (⟨19141, 128, by decide⟩ : Q) 1048575 (⟨19205, 128, by decide⟩ : Q) p310s112_1 = true := ps_chunks_cons p310c112_1 p310u112_2
theorem p310u112_0 : psChunks p310D p310G p310Y p310k112 (⟨19141, 128, by decide⟩ : Q) 1048575 (⟨19141, 128, by decide⟩ : Q) p310s112_0 = true := ps_chunks_cons p310c112_0 p310u112_1
theorem p310v112 : psChkB p310D p310G p310Y 1048575 (⟨19141, 128, by decide⟩ : Q) p310k112 = true := ps_chkB_mk p310o112 p310u112_0

theorem p310u113_4 : psChunks p310D p310G p310Y p310k113 (⟨58063, 384, by decide⟩ : Q) 1048575 (⟨58703, 384, by decide⟩ : Q) p310s113_4 = true := rfl
theorem p310u113_3 : psChunks p310D p310G p310Y p310k113 (⟨58063, 384, by decide⟩ : Q) 1048575 (⟨58639, 384, by decide⟩ : Q) p310s113_3 = true := ps_chunks_cons p310c113_3 p310u113_4
theorem p310u113_2 : psChunks p310D p310G p310Y p310k113 (⟨58063, 384, by decide⟩ : Q) 1048575 (⟨58447, 384, by decide⟩ : Q) p310s113_2 = true := ps_chunks_cons p310c113_2 p310u113_3
theorem p310u113_1 : psChunks p310D p310G p310Y p310k113 (⟨58063, 384, by decide⟩ : Q) 1048575 (⟨58255, 384, by decide⟩ : Q) p310s113_1 = true := ps_chunks_cons p310c113_1 p310u113_2
theorem p310u113_0 : psChunks p310D p310G p310Y p310k113 (⟨58063, 384, by decide⟩ : Q) 1048575 (⟨58063, 384, by decide⟩ : Q) p310s113_0 = true := ps_chunks_cons p310c113_0 p310u113_1
theorem p310v113 : psChkB p310D p310G p310Y 1048575 (⟨58063, 384, by decide⟩ : Q) p310k113 = true := ps_chkB_mk p310o113 p310u113_0

theorem p310u114_4 : psChunks p310D p310G p310Y p310k114 (⟨58703, 384, by decide⟩ : Q) 1048575 (⟨19781, 128, by decide⟩ : Q) p310s114_4 = true := rfl
theorem p310u114_3 : psChunks p310D p310G p310Y p310k114 (⟨58703, 384, by decide⟩ : Q) 1048575 (⟨59279, 384, by decide⟩ : Q) p310s114_3 = true := ps_chunks_cons p310c114_3 p310u114_4
theorem p310u114_2 : psChunks p310D p310G p310Y p310k114 (⟨58703, 384, by decide⟩ : Q) 1048575 (⟨59087, 384, by decide⟩ : Q) p310s114_2 = true := ps_chunks_cons p310c114_2 p310u114_3
theorem p310u114_1 : psChunks p310D p310G p310Y p310k114 (⟨58703, 384, by decide⟩ : Q) 1048575 (⟨58895, 384, by decide⟩ : Q) p310s114_1 = true := ps_chunks_cons p310c114_1 p310u114_2
theorem p310u114_0 : psChunks p310D p310G p310Y p310k114 (⟨58703, 384, by decide⟩ : Q) 1048575 (⟨58703, 384, by decide⟩ : Q) p310s114_0 = true := ps_chunks_cons p310c114_0 p310u114_1
theorem p310v114 : psChkB p310D p310G p310Y 1048575 (⟨58703, 384, by decide⟩ : Q) p310k114 = true := ps_chkB_mk p310o114 p310u114_0

theorem p310u115_4 : psChunks p310D p310G p310Y p310k115 (⟨19781, 128, by decide⟩ : Q) 1048575 (⟨59983, 384, by decide⟩ : Q) p310s115_4 = true := rfl
theorem p310u115_3 : psChunks p310D p310G p310Y p310k115 (⟨19781, 128, by decide⟩ : Q) 1048575 (⟨19973, 128, by decide⟩ : Q) p310s115_3 = true := ps_chunks_cons p310c115_3 p310u115_4
theorem p310u115_2 : psChunks p310D p310G p310Y p310k115 (⟨19781, 128, by decide⟩ : Q) 1048575 (⟨19909, 128, by decide⟩ : Q) p310s115_2 = true := ps_chunks_cons p310c115_2 p310u115_3
theorem p310u115_1 : psChunks p310D p310G p310Y p310k115 (⟨19781, 128, by decide⟩ : Q) 1048575 (⟨19845, 128, by decide⟩ : Q) p310s115_1 = true := ps_chunks_cons p310c115_1 p310u115_2
theorem p310u115_0 : psChunks p310D p310G p310Y p310k115 (⟨19781, 128, by decide⟩ : Q) 1048575 (⟨19781, 128, by decide⟩ : Q) p310s115_0 = true := ps_chunks_cons p310c115_0 p310u115_1
theorem p310v115 : psChkB p310D p310G p310Y 1048575 (⟨19781, 128, by decide⟩ : Q) p310k115 = true := ps_chkB_mk p310o115 p310u115_0

theorem p310u116_4 : psChunks p310D p310G p310Y p310k116 (⟨59983, 384, by decide⟩ : Q) 1048575 (⟨60623, 384, by decide⟩ : Q) p310s116_4 = true := rfl
theorem p310u116_3 : psChunks p310D p310G p310Y p310k116 (⟨59983, 384, by decide⟩ : Q) 1048575 (⟨60559, 384, by decide⟩ : Q) p310s116_3 = true := ps_chunks_cons p310c116_3 p310u116_4
theorem p310u116_2 : psChunks p310D p310G p310Y p310k116 (⟨59983, 384, by decide⟩ : Q) 1048575 (⟨60367, 384, by decide⟩ : Q) p310s116_2 = true := ps_chunks_cons p310c116_2 p310u116_3
theorem p310u116_1 : psChunks p310D p310G p310Y p310k116 (⟨59983, 384, by decide⟩ : Q) 1048575 (⟨60175, 384, by decide⟩ : Q) p310s116_1 = true := ps_chunks_cons p310c116_1 p310u116_2
theorem p310u116_0 : psChunks p310D p310G p310Y p310k116 (⟨59983, 384, by decide⟩ : Q) 1048575 (⟨59983, 384, by decide⟩ : Q) p310s116_0 = true := ps_chunks_cons p310c116_0 p310u116_1
theorem p310v116 : psChkB p310D p310G p310Y 1048575 (⟨59983, 384, by decide⟩ : Q) p310k116 = true := ps_chkB_mk p310o116 p310u116_0

theorem p310u117_4 : psChunks p310D p310G p310Y p310k117 (⟨60623, 384, by decide⟩ : Q) 1048575 (⟨20421, 128, by decide⟩ : Q) p310s117_4 = true := rfl
theorem p310u117_3 : psChunks p310D p310G p310Y p310k117 (⟨60623, 384, by decide⟩ : Q) 1048575 (⟨61199, 384, by decide⟩ : Q) p310s117_3 = true := ps_chunks_cons p310c117_3 p310u117_4
theorem p310u117_2 : psChunks p310D p310G p310Y p310k117 (⟨60623, 384, by decide⟩ : Q) 1048575 (⟨61007, 384, by decide⟩ : Q) p310s117_2 = true := ps_chunks_cons p310c117_2 p310u117_3
theorem p310u117_1 : psChunks p310D p310G p310Y p310k117 (⟨60623, 384, by decide⟩ : Q) 1048575 (⟨60815, 384, by decide⟩ : Q) p310s117_1 = true := ps_chunks_cons p310c117_1 p310u117_2
theorem p310u117_0 : psChunks p310D p310G p310Y p310k117 (⟨60623, 384, by decide⟩ : Q) 1048575 (⟨60623, 384, by decide⟩ : Q) p310s117_0 = true := ps_chunks_cons p310c117_0 p310u117_1
theorem p310v117 : psChkB p310D p310G p310Y 1048575 (⟨60623, 384, by decide⟩ : Q) p310k117 = true := ps_chkB_mk p310o117 p310u117_0

theorem p310u118_4 : psChunks p310D p310G p310Y p310k118 (⟨20421, 128, by decide⟩ : Q) 1048575 (⟨61903, 384, by decide⟩ : Q) p310s118_4 = true := rfl
theorem p310u118_3 : psChunks p310D p310G p310Y p310k118 (⟨20421, 128, by decide⟩ : Q) 1048575 (⟨20613, 128, by decide⟩ : Q) p310s118_3 = true := ps_chunks_cons p310c118_3 p310u118_4
theorem p310u118_2 : psChunks p310D p310G p310Y p310k118 (⟨20421, 128, by decide⟩ : Q) 1048575 (⟨20549, 128, by decide⟩ : Q) p310s118_2 = true := ps_chunks_cons p310c118_2 p310u118_3
theorem p310u118_1 : psChunks p310D p310G p310Y p310k118 (⟨20421, 128, by decide⟩ : Q) 1048575 (⟨20485, 128, by decide⟩ : Q) p310s118_1 = true := ps_chunks_cons p310c118_1 p310u118_2
theorem p310u118_0 : psChunks p310D p310G p310Y p310k118 (⟨20421, 128, by decide⟩ : Q) 1048575 (⟨20421, 128, by decide⟩ : Q) p310s118_0 = true := ps_chunks_cons p310c118_0 p310u118_1
theorem p310v118 : psChkB p310D p310G p310Y 1048575 (⟨20421, 128, by decide⟩ : Q) p310k118 = true := ps_chkB_mk p310o118 p310u118_0

theorem p310u119_4 : psChunks p310D p310G p310Y p310k119 (⟨61903, 384, by decide⟩ : Q) 1048575 (⟨62543, 384, by decide⟩ : Q) p310s119_4 = true := rfl
theorem p310u119_3 : psChunks p310D p310G p310Y p310k119 (⟨61903, 384, by decide⟩ : Q) 1048575 (⟨62479, 384, by decide⟩ : Q) p310s119_3 = true := ps_chunks_cons p310c119_3 p310u119_4
theorem p310u119_2 : psChunks p310D p310G p310Y p310k119 (⟨61903, 384, by decide⟩ : Q) 1048575 (⟨62287, 384, by decide⟩ : Q) p310s119_2 = true := ps_chunks_cons p310c119_2 p310u119_3
theorem p310u119_1 : psChunks p310D p310G p310Y p310k119 (⟨61903, 384, by decide⟩ : Q) 1048575 (⟨62095, 384, by decide⟩ : Q) p310s119_1 = true := ps_chunks_cons p310c119_1 p310u119_2
theorem p310u119_0 : psChunks p310D p310G p310Y p310k119 (⟨61903, 384, by decide⟩ : Q) 1048575 (⟨61903, 384, by decide⟩ : Q) p310s119_0 = true := ps_chunks_cons p310c119_0 p310u119_1
theorem p310v119 : psChkB p310D p310G p310Y 1048575 (⟨61903, 384, by decide⟩ : Q) p310k119 = true := ps_chkB_mk p310o119 p310u119_0

theorem p310u120_4 : psChunks p310D p310G p310Y p310k120 (⟨62543, 384, by decide⟩ : Q) 1048575 (⟨21061, 128, by decide⟩ : Q) p310s120_4 = true := rfl
theorem p310u120_3 : psChunks p310D p310G p310Y p310k120 (⟨62543, 384, by decide⟩ : Q) 1048575 (⟨63119, 384, by decide⟩ : Q) p310s120_3 = true := ps_chunks_cons p310c120_3 p310u120_4
theorem p310u120_2 : psChunks p310D p310G p310Y p310k120 (⟨62543, 384, by decide⟩ : Q) 1048575 (⟨62927, 384, by decide⟩ : Q) p310s120_2 = true := ps_chunks_cons p310c120_2 p310u120_3
theorem p310u120_1 : psChunks p310D p310G p310Y p310k120 (⟨62543, 384, by decide⟩ : Q) 1048575 (⟨62735, 384, by decide⟩ : Q) p310s120_1 = true := ps_chunks_cons p310c120_1 p310u120_2
theorem p310u120_0 : psChunks p310D p310G p310Y p310k120 (⟨62543, 384, by decide⟩ : Q) 1048575 (⟨62543, 384, by decide⟩ : Q) p310s120_0 = true := ps_chunks_cons p310c120_0 p310u120_1
theorem p310v120 : psChkB p310D p310G p310Y 1048575 (⟨62543, 384, by decide⟩ : Q) p310k120 = true := ps_chkB_mk p310o120 p310u120_0

theorem p310u121_4 : psChunks p310D p310G p310Y p310k121 (⟨21061, 128, by decide⟩ : Q) 1048575 (⟨63823, 384, by decide⟩ : Q) p310s121_4 = true := rfl
theorem p310u121_3 : psChunks p310D p310G p310Y p310k121 (⟨21061, 128, by decide⟩ : Q) 1048575 (⟨21253, 128, by decide⟩ : Q) p310s121_3 = true := ps_chunks_cons p310c121_3 p310u121_4
theorem p310u121_2 : psChunks p310D p310G p310Y p310k121 (⟨21061, 128, by decide⟩ : Q) 1048575 (⟨21189, 128, by decide⟩ : Q) p310s121_2 = true := ps_chunks_cons p310c121_2 p310u121_3
theorem p310u121_1 : psChunks p310D p310G p310Y p310k121 (⟨21061, 128, by decide⟩ : Q) 1048575 (⟨21125, 128, by decide⟩ : Q) p310s121_1 = true := ps_chunks_cons p310c121_1 p310u121_2
theorem p310u121_0 : psChunks p310D p310G p310Y p310k121 (⟨21061, 128, by decide⟩ : Q) 1048575 (⟨21061, 128, by decide⟩ : Q) p310s121_0 = true := ps_chunks_cons p310c121_0 p310u121_1
theorem p310v121 : psChkB p310D p310G p310Y 1048575 (⟨21061, 128, by decide⟩ : Q) p310k121 = true := ps_chkB_mk p310o121 p310u121_0

theorem p310u122_4 : psChunks p310D p310G p310Y p310k122 (⟨63823, 384, by decide⟩ : Q) 1048575 (⟨64463, 384, by decide⟩ : Q) p310s122_4 = true := rfl
theorem p310u122_3 : psChunks p310D p310G p310Y p310k122 (⟨63823, 384, by decide⟩ : Q) 1048575 (⟨64399, 384, by decide⟩ : Q) p310s122_3 = true := ps_chunks_cons p310c122_3 p310u122_4
theorem p310u122_2 : psChunks p310D p310G p310Y p310k122 (⟨63823, 384, by decide⟩ : Q) 1048575 (⟨64207, 384, by decide⟩ : Q) p310s122_2 = true := ps_chunks_cons p310c122_2 p310u122_3
theorem p310u122_1 : psChunks p310D p310G p310Y p310k122 (⟨63823, 384, by decide⟩ : Q) 1048575 (⟨64015, 384, by decide⟩ : Q) p310s122_1 = true := ps_chunks_cons p310c122_1 p310u122_2
theorem p310u122_0 : psChunks p310D p310G p310Y p310k122 (⟨63823, 384, by decide⟩ : Q) 1048575 (⟨63823, 384, by decide⟩ : Q) p310s122_0 = true := ps_chunks_cons p310c122_0 p310u122_1
theorem p310v122 : psChkB p310D p310G p310Y 1048575 (⟨63823, 384, by decide⟩ : Q) p310k122 = true := ps_chkB_mk p310o122 p310u122_0

theorem p310u123_4 : psChunks p310D p310G p310Y p310k123 (⟨64463, 384, by decide⟩ : Q) 1048575 (⟨21701, 128, by decide⟩ : Q) p310s123_4 = true := rfl
theorem p310u123_3 : psChunks p310D p310G p310Y p310k123 (⟨64463, 384, by decide⟩ : Q) 1048575 (⟨65039, 384, by decide⟩ : Q) p310s123_3 = true := ps_chunks_cons p310c123_3 p310u123_4
theorem p310u123_2 : psChunks p310D p310G p310Y p310k123 (⟨64463, 384, by decide⟩ : Q) 1048575 (⟨64847, 384, by decide⟩ : Q) p310s123_2 = true := ps_chunks_cons p310c123_2 p310u123_3
theorem p310u123_1 : psChunks p310D p310G p310Y p310k123 (⟨64463, 384, by decide⟩ : Q) 1048575 (⟨64655, 384, by decide⟩ : Q) p310s123_1 = true := ps_chunks_cons p310c123_1 p310u123_2
theorem p310u123_0 : psChunks p310D p310G p310Y p310k123 (⟨64463, 384, by decide⟩ : Q) 1048575 (⟨64463, 384, by decide⟩ : Q) p310s123_0 = true := ps_chunks_cons p310c123_0 p310u123_1
theorem p310v123 : psChkB p310D p310G p310Y 1048575 (⟨64463, 384, by decide⟩ : Q) p310k123 = true := ps_chkB_mk p310o123 p310u123_0

theorem p310u124_4 : psChunks p310D p310G p310Y p310k124 (⟨21701, 128, by decide⟩ : Q) 1048575 (⟨65743, 384, by decide⟩ : Q) p310s124_4 = true := rfl
theorem p310u124_3 : psChunks p310D p310G p310Y p310k124 (⟨21701, 128, by decide⟩ : Q) 1048575 (⟨21893, 128, by decide⟩ : Q) p310s124_3 = true := ps_chunks_cons p310c124_3 p310u124_4
theorem p310u124_2 : psChunks p310D p310G p310Y p310k124 (⟨21701, 128, by decide⟩ : Q) 1048575 (⟨21829, 128, by decide⟩ : Q) p310s124_2 = true := ps_chunks_cons p310c124_2 p310u124_3
theorem p310u124_1 : psChunks p310D p310G p310Y p310k124 (⟨21701, 128, by decide⟩ : Q) 1048575 (⟨21765, 128, by decide⟩ : Q) p310s124_1 = true := ps_chunks_cons p310c124_1 p310u124_2
theorem p310u124_0 : psChunks p310D p310G p310Y p310k124 (⟨21701, 128, by decide⟩ : Q) 1048575 (⟨21701, 128, by decide⟩ : Q) p310s124_0 = true := ps_chunks_cons p310c124_0 p310u124_1
theorem p310v124 : psChkB p310D p310G p310Y 1048575 (⟨21701, 128, by decide⟩ : Q) p310k124 = true := ps_chkB_mk p310o124 p310u124_0

theorem p310u125_4 : psChunks p310D p310G p310Y p310k125 (⟨65743, 384, by decide⟩ : Q) 1048575 (⟨66383, 384, by decide⟩ : Q) p310s125_4 = true := rfl
theorem p310u125_3 : psChunks p310D p310G p310Y p310k125 (⟨65743, 384, by decide⟩ : Q) 1048575 (⟨66319, 384, by decide⟩ : Q) p310s125_3 = true := ps_chunks_cons p310c125_3 p310u125_4
theorem p310u125_2 : psChunks p310D p310G p310Y p310k125 (⟨65743, 384, by decide⟩ : Q) 1048575 (⟨66127, 384, by decide⟩ : Q) p310s125_2 = true := ps_chunks_cons p310c125_2 p310u125_3
theorem p310u125_1 : psChunks p310D p310G p310Y p310k125 (⟨65743, 384, by decide⟩ : Q) 1048575 (⟨65935, 384, by decide⟩ : Q) p310s125_1 = true := ps_chunks_cons p310c125_1 p310u125_2
theorem p310u125_0 : psChunks p310D p310G p310Y p310k125 (⟨65743, 384, by decide⟩ : Q) 1048575 (⟨65743, 384, by decide⟩ : Q) p310s125_0 = true := ps_chunks_cons p310c125_0 p310u125_1
theorem p310v125 : psChkB p310D p310G p310Y 1048575 (⟨65743, 384, by decide⟩ : Q) p310k125 = true := ps_chkB_mk p310o125 p310u125_0

theorem p310u126_4 : psChunks p310D p310G p310Y p310k126 (⟨66383, 384, by decide⟩ : Q) 1048575 (⟨22341, 128, by decide⟩ : Q) p310s126_4 = true := rfl
theorem p310u126_3 : psChunks p310D p310G p310Y p310k126 (⟨66383, 384, by decide⟩ : Q) 1048575 (⟨66959, 384, by decide⟩ : Q) p310s126_3 = true := ps_chunks_cons p310c126_3 p310u126_4
theorem p310u126_2 : psChunks p310D p310G p310Y p310k126 (⟨66383, 384, by decide⟩ : Q) 1048575 (⟨66767, 384, by decide⟩ : Q) p310s126_2 = true := ps_chunks_cons p310c126_2 p310u126_3
theorem p310u126_1 : psChunks p310D p310G p310Y p310k126 (⟨66383, 384, by decide⟩ : Q) 1048575 (⟨66575, 384, by decide⟩ : Q) p310s126_1 = true := ps_chunks_cons p310c126_1 p310u126_2
theorem p310u126_0 : psChunks p310D p310G p310Y p310k126 (⟨66383, 384, by decide⟩ : Q) 1048575 (⟨66383, 384, by decide⟩ : Q) p310s126_0 = true := ps_chunks_cons p310c126_0 p310u126_1
theorem p310v126 : psChkB p310D p310G p310Y 1048575 (⟨66383, 384, by decide⟩ : Q) p310k126 = true := ps_chkB_mk p310o126 p310u126_0

theorem p310u127_4 : psChunks p310D p310G p310Y p310k127 (⟨22341, 128, by decide⟩ : Q) 1048575 (⟨67663, 384, by decide⟩ : Q) p310s127_4 = true := rfl
theorem p310u127_3 : psChunks p310D p310G p310Y p310k127 (⟨22341, 128, by decide⟩ : Q) 1048575 (⟨22533, 128, by decide⟩ : Q) p310s127_3 = true := ps_chunks_cons p310c127_3 p310u127_4
theorem p310u127_2 : psChunks p310D p310G p310Y p310k127 (⟨22341, 128, by decide⟩ : Q) 1048575 (⟨22469, 128, by decide⟩ : Q) p310s127_2 = true := ps_chunks_cons p310c127_2 p310u127_3
theorem p310u127_1 : psChunks p310D p310G p310Y p310k127 (⟨22341, 128, by decide⟩ : Q) 1048575 (⟨22405, 128, by decide⟩ : Q) p310s127_1 = true := ps_chunks_cons p310c127_1 p310u127_2
theorem p310u127_0 : psChunks p310D p310G p310Y p310k127 (⟨22341, 128, by decide⟩ : Q) 1048575 (⟨22341, 128, by decide⟩ : Q) p310s127_0 = true := ps_chunks_cons p310c127_0 p310u127_1
theorem p310v127 : psChkB p310D p310G p310Y 1048575 (⟨22341, 128, by decide⟩ : Q) p310k127 = true := ps_chkB_mk p310o127 p310u127_0

theorem p310u128_4 : psChunks p310D p310G p310Y p310k128 (⟨67663, 384, by decide⟩ : Q) 1048575 (⟨68303, 384, by decide⟩ : Q) p310s128_4 = true := rfl
theorem p310u128_3 : psChunks p310D p310G p310Y p310k128 (⟨67663, 384, by decide⟩ : Q) 1048575 (⟨68239, 384, by decide⟩ : Q) p310s128_3 = true := ps_chunks_cons p310c128_3 p310u128_4
theorem p310u128_2 : psChunks p310D p310G p310Y p310k128 (⟨67663, 384, by decide⟩ : Q) 1048575 (⟨68047, 384, by decide⟩ : Q) p310s128_2 = true := ps_chunks_cons p310c128_2 p310u128_3
theorem p310u128_1 : psChunks p310D p310G p310Y p310k128 (⟨67663, 384, by decide⟩ : Q) 1048575 (⟨67855, 384, by decide⟩ : Q) p310s128_1 = true := ps_chunks_cons p310c128_1 p310u128_2
theorem p310u128_0 : psChunks p310D p310G p310Y p310k128 (⟨67663, 384, by decide⟩ : Q) 1048575 (⟨67663, 384, by decide⟩ : Q) p310s128_0 = true := ps_chunks_cons p310c128_0 p310u128_1
theorem p310v128 : psChkB p310D p310G p310Y 1048575 (⟨67663, 384, by decide⟩ : Q) p310k128 = true := ps_chkB_mk p310o128 p310u128_0

theorem p310u129_4 : psChunks p310D p310G p310Y p310k129 (⟨68303, 384, by decide⟩ : Q) 1048575 (⟨22981, 128, by decide⟩ : Q) p310s129_4 = true := rfl
theorem p310u129_3 : psChunks p310D p310G p310Y p310k129 (⟨68303, 384, by decide⟩ : Q) 1048575 (⟨68879, 384, by decide⟩ : Q) p310s129_3 = true := ps_chunks_cons p310c129_3 p310u129_4
theorem p310u129_2 : psChunks p310D p310G p310Y p310k129 (⟨68303, 384, by decide⟩ : Q) 1048575 (⟨68687, 384, by decide⟩ : Q) p310s129_2 = true := ps_chunks_cons p310c129_2 p310u129_3
theorem p310u129_1 : psChunks p310D p310G p310Y p310k129 (⟨68303, 384, by decide⟩ : Q) 1048575 (⟨68495, 384, by decide⟩ : Q) p310s129_1 = true := ps_chunks_cons p310c129_1 p310u129_2
theorem p310u129_0 : psChunks p310D p310G p310Y p310k129 (⟨68303, 384, by decide⟩ : Q) 1048575 (⟨68303, 384, by decide⟩ : Q) p310s129_0 = true := ps_chunks_cons p310c129_0 p310u129_1
theorem p310v129 : psChkB p310D p310G p310Y 1048575 (⟨68303, 384, by decide⟩ : Q) p310k129 = true := ps_chkB_mk p310o129 p310u129_0

theorem p310u130_4 : psChunks p310D p310G p310Y p310k130 (⟨22981, 128, by decide⟩ : Q) 1048575 (⟨69583, 384, by decide⟩ : Q) p310s130_4 = true := rfl
theorem p310u130_3 : psChunks p310D p310G p310Y p310k130 (⟨22981, 128, by decide⟩ : Q) 1048575 (⟨23173, 128, by decide⟩ : Q) p310s130_3 = true := ps_chunks_cons p310c130_3 p310u130_4
theorem p310u130_2 : psChunks p310D p310G p310Y p310k130 (⟨22981, 128, by decide⟩ : Q) 1048575 (⟨23109, 128, by decide⟩ : Q) p310s130_2 = true := ps_chunks_cons p310c130_2 p310u130_3
theorem p310u130_1 : psChunks p310D p310G p310Y p310k130 (⟨22981, 128, by decide⟩ : Q) 1048575 (⟨23045, 128, by decide⟩ : Q) p310s130_1 = true := ps_chunks_cons p310c130_1 p310u130_2
theorem p310u130_0 : psChunks p310D p310G p310Y p310k130 (⟨22981, 128, by decide⟩ : Q) 1048575 (⟨22981, 128, by decide⟩ : Q) p310s130_0 = true := ps_chunks_cons p310c130_0 p310u130_1
theorem p310v130 : psChkB p310D p310G p310Y 1048575 (⟨22981, 128, by decide⟩ : Q) p310k130 = true := ps_chkB_mk p310o130 p310u130_0

theorem p310u131_4 : psChunks p310D p310G p310Y p310k131 (⟨69583, 384, by decide⟩ : Q) 1048575 (⟨70223, 384, by decide⟩ : Q) p310s131_4 = true := rfl
theorem p310u131_3 : psChunks p310D p310G p310Y p310k131 (⟨69583, 384, by decide⟩ : Q) 1048575 (⟨70159, 384, by decide⟩ : Q) p310s131_3 = true := ps_chunks_cons p310c131_3 p310u131_4
theorem p310u131_2 : psChunks p310D p310G p310Y p310k131 (⟨69583, 384, by decide⟩ : Q) 1048575 (⟨69967, 384, by decide⟩ : Q) p310s131_2 = true := ps_chunks_cons p310c131_2 p310u131_3
theorem p310u131_1 : psChunks p310D p310G p310Y p310k131 (⟨69583, 384, by decide⟩ : Q) 1048575 (⟨69775, 384, by decide⟩ : Q) p310s131_1 = true := ps_chunks_cons p310c131_1 p310u131_2
theorem p310u131_0 : psChunks p310D p310G p310Y p310k131 (⟨69583, 384, by decide⟩ : Q) 1048575 (⟨69583, 384, by decide⟩ : Q) p310s131_0 = true := ps_chunks_cons p310c131_0 p310u131_1
theorem p310v131 : psChkB p310D p310G p310Y 1048575 (⟨69583, 384, by decide⟩ : Q) p310k131 = true := ps_chkB_mk p310o131 p310u131_0

theorem p310u132_4 : psChunks p310D p310G p310Y p310k132 (⟨70223, 384, by decide⟩ : Q) 1048575 (⟨23621, 128, by decide⟩ : Q) p310s132_4 = true := rfl
theorem p310u132_3 : psChunks p310D p310G p310Y p310k132 (⟨70223, 384, by decide⟩ : Q) 1048575 (⟨70799, 384, by decide⟩ : Q) p310s132_3 = true := ps_chunks_cons p310c132_3 p310u132_4
theorem p310u132_2 : psChunks p310D p310G p310Y p310k132 (⟨70223, 384, by decide⟩ : Q) 1048575 (⟨70607, 384, by decide⟩ : Q) p310s132_2 = true := ps_chunks_cons p310c132_2 p310u132_3
theorem p310u132_1 : psChunks p310D p310G p310Y p310k132 (⟨70223, 384, by decide⟩ : Q) 1048575 (⟨70415, 384, by decide⟩ : Q) p310s132_1 = true := ps_chunks_cons p310c132_1 p310u132_2
theorem p310u132_0 : psChunks p310D p310G p310Y p310k132 (⟨70223, 384, by decide⟩ : Q) 1048575 (⟨70223, 384, by decide⟩ : Q) p310s132_0 = true := ps_chunks_cons p310c132_0 p310u132_1
theorem p310v132 : psChkB p310D p310G p310Y 1048575 (⟨70223, 384, by decide⟩ : Q) p310k132 = true := ps_chkB_mk p310o132 p310u132_0

theorem p310u133_4 : psChunks p310D p310G p310Y p310k133 (⟨23621, 128, by decide⟩ : Q) 1048575 (⟨71503, 384, by decide⟩ : Q) p310s133_4 = true := rfl
theorem p310u133_3 : psChunks p310D p310G p310Y p310k133 (⟨23621, 128, by decide⟩ : Q) 1048575 (⟨23813, 128, by decide⟩ : Q) p310s133_3 = true := ps_chunks_cons p310c133_3 p310u133_4
theorem p310u133_2 : psChunks p310D p310G p310Y p310k133 (⟨23621, 128, by decide⟩ : Q) 1048575 (⟨23749, 128, by decide⟩ : Q) p310s133_2 = true := ps_chunks_cons p310c133_2 p310u133_3
theorem p310u133_1 : psChunks p310D p310G p310Y p310k133 (⟨23621, 128, by decide⟩ : Q) 1048575 (⟨23685, 128, by decide⟩ : Q) p310s133_1 = true := ps_chunks_cons p310c133_1 p310u133_2
theorem p310u133_0 : psChunks p310D p310G p310Y p310k133 (⟨23621, 128, by decide⟩ : Q) 1048575 (⟨23621, 128, by decide⟩ : Q) p310s133_0 = true := ps_chunks_cons p310c133_0 p310u133_1
theorem p310v133 : psChkB p310D p310G p310Y 1048575 (⟨23621, 128, by decide⟩ : Q) p310k133 = true := ps_chkB_mk p310o133 p310u133_0

theorem p310u134_4 : psChunks p310D p310G p310Y p310k134 (⟨71503, 384, by decide⟩ : Q) 1048575 (⟨72143, 384, by decide⟩ : Q) p310s134_4 = true := rfl
theorem p310u134_3 : psChunks p310D p310G p310Y p310k134 (⟨71503, 384, by decide⟩ : Q) 1048575 (⟨72079, 384, by decide⟩ : Q) p310s134_3 = true := ps_chunks_cons p310c134_3 p310u134_4
theorem p310u134_2 : psChunks p310D p310G p310Y p310k134 (⟨71503, 384, by decide⟩ : Q) 1048575 (⟨71887, 384, by decide⟩ : Q) p310s134_2 = true := ps_chunks_cons p310c134_2 p310u134_3
theorem p310u134_1 : psChunks p310D p310G p310Y p310k134 (⟨71503, 384, by decide⟩ : Q) 1048575 (⟨71695, 384, by decide⟩ : Q) p310s134_1 = true := ps_chunks_cons p310c134_1 p310u134_2
theorem p310u134_0 : psChunks p310D p310G p310Y p310k134 (⟨71503, 384, by decide⟩ : Q) 1048575 (⟨71503, 384, by decide⟩ : Q) p310s134_0 = true := ps_chunks_cons p310c134_0 p310u134_1
theorem p310v134 : psChkB p310D p310G p310Y 1048575 (⟨71503, 384, by decide⟩ : Q) p310k134 = true := ps_chkB_mk p310o134 p310u134_0

theorem p310u135_4 : psChunks p310D p310G p310Y p310k135 (⟨72143, 384, by decide⟩ : Q) 1048575 (⟨24261, 128, by decide⟩ : Q) p310s135_4 = true := rfl
theorem p310u135_3 : psChunks p310D p310G p310Y p310k135 (⟨72143, 384, by decide⟩ : Q) 1048575 (⟨72719, 384, by decide⟩ : Q) p310s135_3 = true := ps_chunks_cons p310c135_3 p310u135_4
theorem p310u135_2 : psChunks p310D p310G p310Y p310k135 (⟨72143, 384, by decide⟩ : Q) 1048575 (⟨72527, 384, by decide⟩ : Q) p310s135_2 = true := ps_chunks_cons p310c135_2 p310u135_3
theorem p310u135_1 : psChunks p310D p310G p310Y p310k135 (⟨72143, 384, by decide⟩ : Q) 1048575 (⟨72335, 384, by decide⟩ : Q) p310s135_1 = true := ps_chunks_cons p310c135_1 p310u135_2
theorem p310u135_0 : psChunks p310D p310G p310Y p310k135 (⟨72143, 384, by decide⟩ : Q) 1048575 (⟨72143, 384, by decide⟩ : Q) p310s135_0 = true := ps_chunks_cons p310c135_0 p310u135_1
theorem p310v135 : psChkB p310D p310G p310Y 1048575 (⟨72143, 384, by decide⟩ : Q) p310k135 = true := ps_chkB_mk p310o135 p310u135_0

theorem p310u136_4 : psChunks p310D p310G p310Y p310k136 (⟨24261, 128, by decide⟩ : Q) 1048575 (⟨73423, 384, by decide⟩ : Q) p310s136_4 = true := rfl
theorem p310u136_3 : psChunks p310D p310G p310Y p310k136 (⟨24261, 128, by decide⟩ : Q) 1048575 (⟨24453, 128, by decide⟩ : Q) p310s136_3 = true := ps_chunks_cons p310c136_3 p310u136_4
theorem p310u136_2 : psChunks p310D p310G p310Y p310k136 (⟨24261, 128, by decide⟩ : Q) 1048575 (⟨24389, 128, by decide⟩ : Q) p310s136_2 = true := ps_chunks_cons p310c136_2 p310u136_3
theorem p310u136_1 : psChunks p310D p310G p310Y p310k136 (⟨24261, 128, by decide⟩ : Q) 1048575 (⟨24325, 128, by decide⟩ : Q) p310s136_1 = true := ps_chunks_cons p310c136_1 p310u136_2
theorem p310u136_0 : psChunks p310D p310G p310Y p310k136 (⟨24261, 128, by decide⟩ : Q) 1048575 (⟨24261, 128, by decide⟩ : Q) p310s136_0 = true := ps_chunks_cons p310c136_0 p310u136_1
theorem p310v136 : psChkB p310D p310G p310Y 1048575 (⟨24261, 128, by decide⟩ : Q) p310k136 = true := ps_chkB_mk p310o136 p310u136_0

theorem p310u137_4 : psChunks p310D p310G p310Y p310k137 (⟨73423, 384, by decide⟩ : Q) 1048575 (⟨74063, 384, by decide⟩ : Q) p310s137_4 = true := rfl
theorem p310u137_3 : psChunks p310D p310G p310Y p310k137 (⟨73423, 384, by decide⟩ : Q) 1048575 (⟨73999, 384, by decide⟩ : Q) p310s137_3 = true := ps_chunks_cons p310c137_3 p310u137_4
theorem p310u137_2 : psChunks p310D p310G p310Y p310k137 (⟨73423, 384, by decide⟩ : Q) 1048575 (⟨73807, 384, by decide⟩ : Q) p310s137_2 = true := ps_chunks_cons p310c137_2 p310u137_3
theorem p310u137_1 : psChunks p310D p310G p310Y p310k137 (⟨73423, 384, by decide⟩ : Q) 1048575 (⟨73615, 384, by decide⟩ : Q) p310s137_1 = true := ps_chunks_cons p310c137_1 p310u137_2
theorem p310u137_0 : psChunks p310D p310G p310Y p310k137 (⟨73423, 384, by decide⟩ : Q) 1048575 (⟨73423, 384, by decide⟩ : Q) p310s137_0 = true := ps_chunks_cons p310c137_0 p310u137_1
theorem p310v137 : psChkB p310D p310G p310Y 1048575 (⟨73423, 384, by decide⟩ : Q) p310k137 = true := ps_chkB_mk p310o137 p310u137_0

theorem p310u138_4 : psChunks p310D p310G p310Y p310k138 (⟨74063, 384, by decide⟩ : Q) 1048575 (⟨24901, 128, by decide⟩ : Q) p310s138_4 = true := rfl
theorem p310u138_3 : psChunks p310D p310G p310Y p310k138 (⟨74063, 384, by decide⟩ : Q) 1048575 (⟨74639, 384, by decide⟩ : Q) p310s138_3 = true := ps_chunks_cons p310c138_3 p310u138_4
theorem p310u138_2 : psChunks p310D p310G p310Y p310k138 (⟨74063, 384, by decide⟩ : Q) 1048575 (⟨74447, 384, by decide⟩ : Q) p310s138_2 = true := ps_chunks_cons p310c138_2 p310u138_3
theorem p310u138_1 : psChunks p310D p310G p310Y p310k138 (⟨74063, 384, by decide⟩ : Q) 1048575 (⟨74255, 384, by decide⟩ : Q) p310s138_1 = true := ps_chunks_cons p310c138_1 p310u138_2
theorem p310u138_0 : psChunks p310D p310G p310Y p310k138 (⟨74063, 384, by decide⟩ : Q) 1048575 (⟨74063, 384, by decide⟩ : Q) p310s138_0 = true := ps_chunks_cons p310c138_0 p310u138_1
theorem p310v138 : psChkB p310D p310G p310Y 1048575 (⟨74063, 384, by decide⟩ : Q) p310k138 = true := ps_chkB_mk p310o138 p310u138_0

theorem p310u139_4 : psChunks p310D p310G p310Y p310k139 (⟨24901, 128, by decide⟩ : Q) 1048575 (⟨75343, 384, by decide⟩ : Q) p310s139_4 = true := rfl
theorem p310u139_3 : psChunks p310D p310G p310Y p310k139 (⟨24901, 128, by decide⟩ : Q) 1048575 (⟨25093, 128, by decide⟩ : Q) p310s139_3 = true := ps_chunks_cons p310c139_3 p310u139_4
theorem p310u139_2 : psChunks p310D p310G p310Y p310k139 (⟨24901, 128, by decide⟩ : Q) 1048575 (⟨25029, 128, by decide⟩ : Q) p310s139_2 = true := ps_chunks_cons p310c139_2 p310u139_3
theorem p310u139_1 : psChunks p310D p310G p310Y p310k139 (⟨24901, 128, by decide⟩ : Q) 1048575 (⟨24965, 128, by decide⟩ : Q) p310s139_1 = true := ps_chunks_cons p310c139_1 p310u139_2
theorem p310u139_0 : psChunks p310D p310G p310Y p310k139 (⟨24901, 128, by decide⟩ : Q) 1048575 (⟨24901, 128, by decide⟩ : Q) p310s139_0 = true := ps_chunks_cons p310c139_0 p310u139_1
theorem p310v139 : psChkB p310D p310G p310Y 1048575 (⟨24901, 128, by decide⟩ : Q) p310k139 = true := ps_chkB_mk p310o139 p310u139_0

theorem p310u140_4 : psChunks p310D p310G p310Y p310k140 (⟨75343, 384, by decide⟩ : Q) 1048575 (⟨75983, 384, by decide⟩ : Q) p310s140_4 = true := rfl
theorem p310u140_3 : psChunks p310D p310G p310Y p310k140 (⟨75343, 384, by decide⟩ : Q) 1048575 (⟨75919, 384, by decide⟩ : Q) p310s140_3 = true := ps_chunks_cons p310c140_3 p310u140_4
theorem p310u140_2 : psChunks p310D p310G p310Y p310k140 (⟨75343, 384, by decide⟩ : Q) 1048575 (⟨75727, 384, by decide⟩ : Q) p310s140_2 = true := ps_chunks_cons p310c140_2 p310u140_3
theorem p310u140_1 : psChunks p310D p310G p310Y p310k140 (⟨75343, 384, by decide⟩ : Q) 1048575 (⟨75535, 384, by decide⟩ : Q) p310s140_1 = true := ps_chunks_cons p310c140_1 p310u140_2
theorem p310u140_0 : psChunks p310D p310G p310Y p310k140 (⟨75343, 384, by decide⟩ : Q) 1048575 (⟨75343, 384, by decide⟩ : Q) p310s140_0 = true := ps_chunks_cons p310c140_0 p310u140_1
theorem p310v140 : psChkB p310D p310G p310Y 1048575 (⟨75343, 384, by decide⟩ : Q) p310k140 = true := ps_chkB_mk p310o140 p310u140_0

theorem p310u141_4 : psChunks p310D p310G p310Y p310k141 (⟨75983, 384, by decide⟩ : Q) 1048575 (⟨25541, 128, by decide⟩ : Q) p310s141_4 = true := rfl
theorem p310u141_3 : psChunks p310D p310G p310Y p310k141 (⟨75983, 384, by decide⟩ : Q) 1048575 (⟨76559, 384, by decide⟩ : Q) p310s141_3 = true := ps_chunks_cons p310c141_3 p310u141_4
theorem p310u141_2 : psChunks p310D p310G p310Y p310k141 (⟨75983, 384, by decide⟩ : Q) 1048575 (⟨76367, 384, by decide⟩ : Q) p310s141_2 = true := ps_chunks_cons p310c141_2 p310u141_3
theorem p310u141_1 : psChunks p310D p310G p310Y p310k141 (⟨75983, 384, by decide⟩ : Q) 1048575 (⟨76175, 384, by decide⟩ : Q) p310s141_1 = true := ps_chunks_cons p310c141_1 p310u141_2
theorem p310u141_0 : psChunks p310D p310G p310Y p310k141 (⟨75983, 384, by decide⟩ : Q) 1048575 (⟨75983, 384, by decide⟩ : Q) p310s141_0 = true := ps_chunks_cons p310c141_0 p310u141_1
theorem p310v141 : psChkB p310D p310G p310Y 1048575 (⟨75983, 384, by decide⟩ : Q) p310k141 = true := ps_chkB_mk p310o141 p310u141_0

theorem p310u142_4 : psChunks p310D p310G p310Y p310k142 (⟨25541, 128, by decide⟩ : Q) 1048575 (⟨77263, 384, by decide⟩ : Q) p310s142_4 = true := rfl
theorem p310u142_3 : psChunks p310D p310G p310Y p310k142 (⟨25541, 128, by decide⟩ : Q) 1048575 (⟨25733, 128, by decide⟩ : Q) p310s142_3 = true := ps_chunks_cons p310c142_3 p310u142_4
theorem p310u142_2 : psChunks p310D p310G p310Y p310k142 (⟨25541, 128, by decide⟩ : Q) 1048575 (⟨25669, 128, by decide⟩ : Q) p310s142_2 = true := ps_chunks_cons p310c142_2 p310u142_3
theorem p310u142_1 : psChunks p310D p310G p310Y p310k142 (⟨25541, 128, by decide⟩ : Q) 1048575 (⟨25605, 128, by decide⟩ : Q) p310s142_1 = true := ps_chunks_cons p310c142_1 p310u142_2
theorem p310u142_0 : psChunks p310D p310G p310Y p310k142 (⟨25541, 128, by decide⟩ : Q) 1048575 (⟨25541, 128, by decide⟩ : Q) p310s142_0 = true := ps_chunks_cons p310c142_0 p310u142_1
theorem p310v142 : psChkB p310D p310G p310Y 1048575 (⟨25541, 128, by decide⟩ : Q) p310k142 = true := ps_chkB_mk p310o142 p310u142_0

theorem p310u143_4 : psChunks p310D p310G p310Y p310k143 (⟨77263, 384, by decide⟩ : Q) 1048575 (⟨77903, 384, by decide⟩ : Q) p310s143_4 = true := rfl
theorem p310u143_3 : psChunks p310D p310G p310Y p310k143 (⟨77263, 384, by decide⟩ : Q) 1048575 (⟨77839, 384, by decide⟩ : Q) p310s143_3 = true := ps_chunks_cons p310c143_3 p310u143_4
theorem p310u143_2 : psChunks p310D p310G p310Y p310k143 (⟨77263, 384, by decide⟩ : Q) 1048575 (⟨77647, 384, by decide⟩ : Q) p310s143_2 = true := ps_chunks_cons p310c143_2 p310u143_3
theorem p310u143_1 : psChunks p310D p310G p310Y p310k143 (⟨77263, 384, by decide⟩ : Q) 1048575 (⟨77455, 384, by decide⟩ : Q) p310s143_1 = true := ps_chunks_cons p310c143_1 p310u143_2
theorem p310u143_0 : psChunks p310D p310G p310Y p310k143 (⟨77263, 384, by decide⟩ : Q) 1048575 (⟨77263, 384, by decide⟩ : Q) p310s143_0 = true := ps_chunks_cons p310c143_0 p310u143_1
theorem p310v143 : psChkB p310D p310G p310Y 1048575 (⟨77263, 384, by decide⟩ : Q) p310k143 = true := ps_chkB_mk p310o143 p310u143_0

theorem p310u144_4 : psChunks p310D p310G p310Y p310k144 (⟨77903, 384, by decide⟩ : Q) 1048575 (⟨26181, 128, by decide⟩ : Q) p310s144_4 = true := rfl
theorem p310u144_3 : psChunks p310D p310G p310Y p310k144 (⟨77903, 384, by decide⟩ : Q) 1048575 (⟨78479, 384, by decide⟩ : Q) p310s144_3 = true := ps_chunks_cons p310c144_3 p310u144_4
theorem p310u144_2 : psChunks p310D p310G p310Y p310k144 (⟨77903, 384, by decide⟩ : Q) 1048575 (⟨78287, 384, by decide⟩ : Q) p310s144_2 = true := ps_chunks_cons p310c144_2 p310u144_3
theorem p310u144_1 : psChunks p310D p310G p310Y p310k144 (⟨77903, 384, by decide⟩ : Q) 1048575 (⟨78095, 384, by decide⟩ : Q) p310s144_1 = true := ps_chunks_cons p310c144_1 p310u144_2
theorem p310u144_0 : psChunks p310D p310G p310Y p310k144 (⟨77903, 384, by decide⟩ : Q) 1048575 (⟨77903, 384, by decide⟩ : Q) p310s144_0 = true := ps_chunks_cons p310c144_0 p310u144_1
theorem p310v144 : psChkB p310D p310G p310Y 1048575 (⟨77903, 384, by decide⟩ : Q) p310k144 = true := ps_chkB_mk p310o144 p310u144_0

theorem p310u145_4 : psChunks p310D p310G p310Y p310k145 (⟨26181, 128, by decide⟩ : Q) 1048575 (⟨79183, 384, by decide⟩ : Q) p310s145_4 = true := rfl
theorem p310u145_3 : psChunks p310D p310G p310Y p310k145 (⟨26181, 128, by decide⟩ : Q) 1048575 (⟨26373, 128, by decide⟩ : Q) p310s145_3 = true := ps_chunks_cons p310c145_3 p310u145_4
theorem p310u145_2 : psChunks p310D p310G p310Y p310k145 (⟨26181, 128, by decide⟩ : Q) 1048575 (⟨26309, 128, by decide⟩ : Q) p310s145_2 = true := ps_chunks_cons p310c145_2 p310u145_3
theorem p310u145_1 : psChunks p310D p310G p310Y p310k145 (⟨26181, 128, by decide⟩ : Q) 1048575 (⟨26245, 128, by decide⟩ : Q) p310s145_1 = true := ps_chunks_cons p310c145_1 p310u145_2
theorem p310u145_0 : psChunks p310D p310G p310Y p310k145 (⟨26181, 128, by decide⟩ : Q) 1048575 (⟨26181, 128, by decide⟩ : Q) p310s145_0 = true := ps_chunks_cons p310c145_0 p310u145_1
theorem p310v145 : psChkB p310D p310G p310Y 1048575 (⟨26181, 128, by decide⟩ : Q) p310k145 = true := ps_chkB_mk p310o145 p310u145_0

theorem p310u146_4 : psChunks p310D p310G p310Y p310k146 (⟨79183, 384, by decide⟩ : Q) 1048575 (⟨79823, 384, by decide⟩ : Q) p310s146_4 = true := rfl
theorem p310u146_3 : psChunks p310D p310G p310Y p310k146 (⟨79183, 384, by decide⟩ : Q) 1048575 (⟨79759, 384, by decide⟩ : Q) p310s146_3 = true := ps_chunks_cons p310c146_3 p310u146_4
theorem p310u146_2 : psChunks p310D p310G p310Y p310k146 (⟨79183, 384, by decide⟩ : Q) 1048575 (⟨79567, 384, by decide⟩ : Q) p310s146_2 = true := ps_chunks_cons p310c146_2 p310u146_3
theorem p310u146_1 : psChunks p310D p310G p310Y p310k146 (⟨79183, 384, by decide⟩ : Q) 1048575 (⟨79375, 384, by decide⟩ : Q) p310s146_1 = true := ps_chunks_cons p310c146_1 p310u146_2
theorem p310u146_0 : psChunks p310D p310G p310Y p310k146 (⟨79183, 384, by decide⟩ : Q) 1048575 (⟨79183, 384, by decide⟩ : Q) p310s146_0 = true := ps_chunks_cons p310c146_0 p310u146_1
theorem p310v146 : psChkB p310D p310G p310Y 1048575 (⟨79183, 384, by decide⟩ : Q) p310k146 = true := ps_chkB_mk p310o146 p310u146_0

theorem p310u147_4 : psChunks p310D p310G p310Y p310k147 (⟨79823, 384, by decide⟩ : Q) 1048575 (⟨26821, 128, by decide⟩ : Q) p310s147_4 = true := rfl
theorem p310u147_3 : psChunks p310D p310G p310Y p310k147 (⟨79823, 384, by decide⟩ : Q) 1048575 (⟨80399, 384, by decide⟩ : Q) p310s147_3 = true := ps_chunks_cons p310c147_3 p310u147_4
theorem p310u147_2 : psChunks p310D p310G p310Y p310k147 (⟨79823, 384, by decide⟩ : Q) 1048575 (⟨80207, 384, by decide⟩ : Q) p310s147_2 = true := ps_chunks_cons p310c147_2 p310u147_3
theorem p310u147_1 : psChunks p310D p310G p310Y p310k147 (⟨79823, 384, by decide⟩ : Q) 1048575 (⟨80015, 384, by decide⟩ : Q) p310s147_1 = true := ps_chunks_cons p310c147_1 p310u147_2
theorem p310u147_0 : psChunks p310D p310G p310Y p310k147 (⟨79823, 384, by decide⟩ : Q) 1048575 (⟨79823, 384, by decide⟩ : Q) p310s147_0 = true := ps_chunks_cons p310c147_0 p310u147_1
theorem p310v147 : psChkB p310D p310G p310Y 1048575 (⟨79823, 384, by decide⟩ : Q) p310k147 = true := ps_chkB_mk p310o147 p310u147_0

theorem p310u148_4 : psChunks p310D p310G p310Y p310k148 (⟨26821, 128, by decide⟩ : Q) 1048575 (⟨81103, 384, by decide⟩ : Q) p310s148_4 = true := rfl
theorem p310u148_3 : psChunks p310D p310G p310Y p310k148 (⟨26821, 128, by decide⟩ : Q) 1048575 (⟨27013, 128, by decide⟩ : Q) p310s148_3 = true := ps_chunks_cons p310c148_3 p310u148_4
theorem p310u148_2 : psChunks p310D p310G p310Y p310k148 (⟨26821, 128, by decide⟩ : Q) 1048575 (⟨26949, 128, by decide⟩ : Q) p310s148_2 = true := ps_chunks_cons p310c148_2 p310u148_3
theorem p310u148_1 : psChunks p310D p310G p310Y p310k148 (⟨26821, 128, by decide⟩ : Q) 1048575 (⟨26885, 128, by decide⟩ : Q) p310s148_1 = true := ps_chunks_cons p310c148_1 p310u148_2
theorem p310u148_0 : psChunks p310D p310G p310Y p310k148 (⟨26821, 128, by decide⟩ : Q) 1048575 (⟨26821, 128, by decide⟩ : Q) p310s148_0 = true := ps_chunks_cons p310c148_0 p310u148_1
theorem p310v148 : psChkB p310D p310G p310Y 1048575 (⟨26821, 128, by decide⟩ : Q) p310k148 = true := ps_chkB_mk p310o148 p310u148_0

theorem p310u149_4 : psChunks p310D p310G p310Y p310k149 (⟨81103, 384, by decide⟩ : Q) 1048575 (⟨81743, 384, by decide⟩ : Q) p310s149_4 = true := rfl
theorem p310u149_3 : psChunks p310D p310G p310Y p310k149 (⟨81103, 384, by decide⟩ : Q) 1048575 (⟨81679, 384, by decide⟩ : Q) p310s149_3 = true := ps_chunks_cons p310c149_3 p310u149_4
theorem p310u149_2 : psChunks p310D p310G p310Y p310k149 (⟨81103, 384, by decide⟩ : Q) 1048575 (⟨81487, 384, by decide⟩ : Q) p310s149_2 = true := ps_chunks_cons p310c149_2 p310u149_3
theorem p310u149_1 : psChunks p310D p310G p310Y p310k149 (⟨81103, 384, by decide⟩ : Q) 1048575 (⟨81295, 384, by decide⟩ : Q) p310s149_1 = true := ps_chunks_cons p310c149_1 p310u149_2
theorem p310u149_0 : psChunks p310D p310G p310Y p310k149 (⟨81103, 384, by decide⟩ : Q) 1048575 (⟨81103, 384, by decide⟩ : Q) p310s149_0 = true := ps_chunks_cons p310c149_0 p310u149_1
theorem p310v149 : psChkB p310D p310G p310Y 1048575 (⟨81103, 384, by decide⟩ : Q) p310k149 = true := ps_chkB_mk p310o149 p310u149_0

theorem p310u150_4 : psChunks p310D p310G p310Y p310k150 (⟨81743, 384, by decide⟩ : Q) 1048575 (⟨27461, 128, by decide⟩ : Q) p310s150_4 = true := rfl
theorem p310u150_3 : psChunks p310D p310G p310Y p310k150 (⟨81743, 384, by decide⟩ : Q) 1048575 (⟨82319, 384, by decide⟩ : Q) p310s150_3 = true := ps_chunks_cons p310c150_3 p310u150_4
theorem p310u150_2 : psChunks p310D p310G p310Y p310k150 (⟨81743, 384, by decide⟩ : Q) 1048575 (⟨82127, 384, by decide⟩ : Q) p310s150_2 = true := ps_chunks_cons p310c150_2 p310u150_3
theorem p310u150_1 : psChunks p310D p310G p310Y p310k150 (⟨81743, 384, by decide⟩ : Q) 1048575 (⟨81935, 384, by decide⟩ : Q) p310s150_1 = true := ps_chunks_cons p310c150_1 p310u150_2
theorem p310u150_0 : psChunks p310D p310G p310Y p310k150 (⟨81743, 384, by decide⟩ : Q) 1048575 (⟨81743, 384, by decide⟩ : Q) p310s150_0 = true := ps_chunks_cons p310c150_0 p310u150_1
theorem p310v150 : psChkB p310D p310G p310Y 1048575 (⟨81743, 384, by decide⟩ : Q) p310k150 = true := ps_chkB_mk p310o150 p310u150_0

theorem p310u151_4 : psChunks p310D p310G p310Y p310k151 (⟨27461, 128, by decide⟩ : Q) 1048575 (⟨83023, 384, by decide⟩ : Q) p310s151_4 = true := rfl
theorem p310u151_3 : psChunks p310D p310G p310Y p310k151 (⟨27461, 128, by decide⟩ : Q) 1048575 (⟨27653, 128, by decide⟩ : Q) p310s151_3 = true := ps_chunks_cons p310c151_3 p310u151_4
theorem p310u151_2 : psChunks p310D p310G p310Y p310k151 (⟨27461, 128, by decide⟩ : Q) 1048575 (⟨27589, 128, by decide⟩ : Q) p310s151_2 = true := ps_chunks_cons p310c151_2 p310u151_3
theorem p310u151_1 : psChunks p310D p310G p310Y p310k151 (⟨27461, 128, by decide⟩ : Q) 1048575 (⟨27525, 128, by decide⟩ : Q) p310s151_1 = true := ps_chunks_cons p310c151_1 p310u151_2
theorem p310u151_0 : psChunks p310D p310G p310Y p310k151 (⟨27461, 128, by decide⟩ : Q) 1048575 (⟨27461, 128, by decide⟩ : Q) p310s151_0 = true := ps_chunks_cons p310c151_0 p310u151_1
theorem p310v151 : psChkB p310D p310G p310Y 1048575 (⟨27461, 128, by decide⟩ : Q) p310k151 = true := ps_chkB_mk p310o151 p310u151_0

theorem p310u152_4 : psChunks p310D p310G p310Y p310k152 (⟨83023, 384, by decide⟩ : Q) 1048575 (⟨83663, 384, by decide⟩ : Q) p310s152_4 = true := rfl
theorem p310u152_3 : psChunks p310D p310G p310Y p310k152 (⟨83023, 384, by decide⟩ : Q) 1048575 (⟨83599, 384, by decide⟩ : Q) p310s152_3 = true := ps_chunks_cons p310c152_3 p310u152_4
theorem p310u152_2 : psChunks p310D p310G p310Y p310k152 (⟨83023, 384, by decide⟩ : Q) 1048575 (⟨83407, 384, by decide⟩ : Q) p310s152_2 = true := ps_chunks_cons p310c152_2 p310u152_3
theorem p310u152_1 : psChunks p310D p310G p310Y p310k152 (⟨83023, 384, by decide⟩ : Q) 1048575 (⟨83215, 384, by decide⟩ : Q) p310s152_1 = true := ps_chunks_cons p310c152_1 p310u152_2
theorem p310u152_0 : psChunks p310D p310G p310Y p310k152 (⟨83023, 384, by decide⟩ : Q) 1048575 (⟨83023, 384, by decide⟩ : Q) p310s152_0 = true := ps_chunks_cons p310c152_0 p310u152_1
theorem p310v152 : psChkB p310D p310G p310Y 1048575 (⟨83023, 384, by decide⟩ : Q) p310k152 = true := ps_chkB_mk p310o152 p310u152_0

theorem p310u153_4 : psChunks p310D p310G p310Y p310k153 (⟨83663, 384, by decide⟩ : Q) 1048575 (⟨28101, 128, by decide⟩ : Q) p310s153_4 = true := rfl
theorem p310u153_3 : psChunks p310D p310G p310Y p310k153 (⟨83663, 384, by decide⟩ : Q) 1048575 (⟨84239, 384, by decide⟩ : Q) p310s153_3 = true := ps_chunks_cons p310c153_3 p310u153_4
theorem p310u153_2 : psChunks p310D p310G p310Y p310k153 (⟨83663, 384, by decide⟩ : Q) 1048575 (⟨84047, 384, by decide⟩ : Q) p310s153_2 = true := ps_chunks_cons p310c153_2 p310u153_3
theorem p310u153_1 : psChunks p310D p310G p310Y p310k153 (⟨83663, 384, by decide⟩ : Q) 1048575 (⟨83855, 384, by decide⟩ : Q) p310s153_1 = true := ps_chunks_cons p310c153_1 p310u153_2
theorem p310u153_0 : psChunks p310D p310G p310Y p310k153 (⟨83663, 384, by decide⟩ : Q) 1048575 (⟨83663, 384, by decide⟩ : Q) p310s153_0 = true := ps_chunks_cons p310c153_0 p310u153_1
theorem p310v153 : psChkB p310D p310G p310Y 1048575 (⟨83663, 384, by decide⟩ : Q) p310k153 = true := ps_chkB_mk p310o153 p310u153_0

theorem p310u154_4 : psChunks p310D p310G p310Y p310k154 (⟨28101, 128, by decide⟩ : Q) 1048575 (⟨84943, 384, by decide⟩ : Q) p310s154_4 = true := rfl
theorem p310u154_3 : psChunks p310D p310G p310Y p310k154 (⟨28101, 128, by decide⟩ : Q) 1048575 (⟨28293, 128, by decide⟩ : Q) p310s154_3 = true := ps_chunks_cons p310c154_3 p310u154_4
theorem p310u154_2 : psChunks p310D p310G p310Y p310k154 (⟨28101, 128, by decide⟩ : Q) 1048575 (⟨28229, 128, by decide⟩ : Q) p310s154_2 = true := ps_chunks_cons p310c154_2 p310u154_3
theorem p310u154_1 : psChunks p310D p310G p310Y p310k154 (⟨28101, 128, by decide⟩ : Q) 1048575 (⟨28165, 128, by decide⟩ : Q) p310s154_1 = true := ps_chunks_cons p310c154_1 p310u154_2
theorem p310u154_0 : psChunks p310D p310G p310Y p310k154 (⟨28101, 128, by decide⟩ : Q) 1048575 (⟨28101, 128, by decide⟩ : Q) p310s154_0 = true := ps_chunks_cons p310c154_0 p310u154_1
theorem p310v154 : psChkB p310D p310G p310Y 1048575 (⟨28101, 128, by decide⟩ : Q) p310k154 = true := ps_chkB_mk p310o154 p310u154_0

theorem p310u155_4 : psChunks p310D p310G p310Y p310k155 (⟨84943, 384, by decide⟩ : Q) 1048575 (⟨85583, 384, by decide⟩ : Q) p310s155_4 = true := rfl
theorem p310u155_3 : psChunks p310D p310G p310Y p310k155 (⟨84943, 384, by decide⟩ : Q) 1048575 (⟨85519, 384, by decide⟩ : Q) p310s155_3 = true := ps_chunks_cons p310c155_3 p310u155_4
theorem p310u155_2 : psChunks p310D p310G p310Y p310k155 (⟨84943, 384, by decide⟩ : Q) 1048575 (⟨85327, 384, by decide⟩ : Q) p310s155_2 = true := ps_chunks_cons p310c155_2 p310u155_3
theorem p310u155_1 : psChunks p310D p310G p310Y p310k155 (⟨84943, 384, by decide⟩ : Q) 1048575 (⟨85135, 384, by decide⟩ : Q) p310s155_1 = true := ps_chunks_cons p310c155_1 p310u155_2
theorem p310u155_0 : psChunks p310D p310G p310Y p310k155 (⟨84943, 384, by decide⟩ : Q) 1048575 (⟨84943, 384, by decide⟩ : Q) p310s155_0 = true := ps_chunks_cons p310c155_0 p310u155_1
theorem p310v155 : psChkB p310D p310G p310Y 1048575 (⟨84943, 384, by decide⟩ : Q) p310k155 = true := ps_chkB_mk p310o155 p310u155_0

theorem p310u156_4 : psChunks p310D p310G p310Y p310k156 (⟨85583, 384, by decide⟩ : Q) 1048575 (⟨28741, 128, by decide⟩ : Q) p310s156_4 = true := rfl
theorem p310u156_3 : psChunks p310D p310G p310Y p310k156 (⟨85583, 384, by decide⟩ : Q) 1048575 (⟨86159, 384, by decide⟩ : Q) p310s156_3 = true := ps_chunks_cons p310c156_3 p310u156_4
theorem p310u156_2 : psChunks p310D p310G p310Y p310k156 (⟨85583, 384, by decide⟩ : Q) 1048575 (⟨85967, 384, by decide⟩ : Q) p310s156_2 = true := ps_chunks_cons p310c156_2 p310u156_3
theorem p310u156_1 : psChunks p310D p310G p310Y p310k156 (⟨85583, 384, by decide⟩ : Q) 1048575 (⟨85775, 384, by decide⟩ : Q) p310s156_1 = true := ps_chunks_cons p310c156_1 p310u156_2
theorem p310u156_0 : psChunks p310D p310G p310Y p310k156 (⟨85583, 384, by decide⟩ : Q) 1048575 (⟨85583, 384, by decide⟩ : Q) p310s156_0 = true := ps_chunks_cons p310c156_0 p310u156_1
theorem p310v156 : psChkB p310D p310G p310Y 1048575 (⟨85583, 384, by decide⟩ : Q) p310k156 = true := ps_chkB_mk p310o156 p310u156_0

theorem p310u157_4 : psChunks p310D p310G p310Y p310k157 (⟨28741, 128, by decide⟩ : Q) 1048575 (⟨86863, 384, by decide⟩ : Q) p310s157_4 = true := rfl
theorem p310u157_3 : psChunks p310D p310G p310Y p310k157 (⟨28741, 128, by decide⟩ : Q) 1048575 (⟨28933, 128, by decide⟩ : Q) p310s157_3 = true := ps_chunks_cons p310c157_3 p310u157_4
theorem p310u157_2 : psChunks p310D p310G p310Y p310k157 (⟨28741, 128, by decide⟩ : Q) 1048575 (⟨28869, 128, by decide⟩ : Q) p310s157_2 = true := ps_chunks_cons p310c157_2 p310u157_3
theorem p310u157_1 : psChunks p310D p310G p310Y p310k157 (⟨28741, 128, by decide⟩ : Q) 1048575 (⟨28805, 128, by decide⟩ : Q) p310s157_1 = true := ps_chunks_cons p310c157_1 p310u157_2
theorem p310u157_0 : psChunks p310D p310G p310Y p310k157 (⟨28741, 128, by decide⟩ : Q) 1048575 (⟨28741, 128, by decide⟩ : Q) p310s157_0 = true := ps_chunks_cons p310c157_0 p310u157_1
theorem p310v157 : psChkB p310D p310G p310Y 1048575 (⟨28741, 128, by decide⟩ : Q) p310k157 = true := ps_chkB_mk p310o157 p310u157_0

theorem p310u158_4 : psChunks p310D p310G p310Y p310k158 (⟨86863, 384, by decide⟩ : Q) 1048575 (⟨87503, 384, by decide⟩ : Q) p310s158_4 = true := rfl
theorem p310u158_3 : psChunks p310D p310G p310Y p310k158 (⟨86863, 384, by decide⟩ : Q) 1048575 (⟨87439, 384, by decide⟩ : Q) p310s158_3 = true := ps_chunks_cons p310c158_3 p310u158_4
theorem p310u158_2 : psChunks p310D p310G p310Y p310k158 (⟨86863, 384, by decide⟩ : Q) 1048575 (⟨87247, 384, by decide⟩ : Q) p310s158_2 = true := ps_chunks_cons p310c158_2 p310u158_3
theorem p310u158_1 : psChunks p310D p310G p310Y p310k158 (⟨86863, 384, by decide⟩ : Q) 1048575 (⟨87055, 384, by decide⟩ : Q) p310s158_1 = true := ps_chunks_cons p310c158_1 p310u158_2
theorem p310u158_0 : psChunks p310D p310G p310Y p310k158 (⟨86863, 384, by decide⟩ : Q) 1048575 (⟨86863, 384, by decide⟩ : Q) p310s158_0 = true := ps_chunks_cons p310c158_0 p310u158_1
theorem p310v158 : psChkB p310D p310G p310Y 1048575 (⟨86863, 384, by decide⟩ : Q) p310k158 = true := ps_chkB_mk p310o158 p310u158_0

theorem p310u159_4 : psChunks p310D p310G p310Y p310k159 (⟨87503, 384, by decide⟩ : Q) 1048575 (⟨29381, 128, by decide⟩ : Q) p310s159_4 = true := rfl
theorem p310u159_3 : psChunks p310D p310G p310Y p310k159 (⟨87503, 384, by decide⟩ : Q) 1048575 (⟨88079, 384, by decide⟩ : Q) p310s159_3 = true := ps_chunks_cons p310c159_3 p310u159_4
theorem p310u159_2 : psChunks p310D p310G p310Y p310k159 (⟨87503, 384, by decide⟩ : Q) 1048575 (⟨87887, 384, by decide⟩ : Q) p310s159_2 = true := ps_chunks_cons p310c159_2 p310u159_3
theorem p310u159_1 : psChunks p310D p310G p310Y p310k159 (⟨87503, 384, by decide⟩ : Q) 1048575 (⟨87695, 384, by decide⟩ : Q) p310s159_1 = true := ps_chunks_cons p310c159_1 p310u159_2
theorem p310u159_0 : psChunks p310D p310G p310Y p310k159 (⟨87503, 384, by decide⟩ : Q) 1048575 (⟨87503, 384, by decide⟩ : Q) p310s159_0 = true := ps_chunks_cons p310c159_0 p310u159_1
theorem p310v159 : psChkB p310D p310G p310Y 1048575 (⟨87503, 384, by decide⟩ : Q) p310k159 = true := ps_chkB_mk p310o159 p310u159_0

theorem p310u160_4 : psChunks p310D p310G p310Y p310k160 (⟨29381, 128, by decide⟩ : Q) 1048575 (⟨88783, 384, by decide⟩ : Q) p310s160_4 = true := rfl
theorem p310u160_3 : psChunks p310D p310G p310Y p310k160 (⟨29381, 128, by decide⟩ : Q) 1048575 (⟨29573, 128, by decide⟩ : Q) p310s160_3 = true := ps_chunks_cons p310c160_3 p310u160_4
theorem p310u160_2 : psChunks p310D p310G p310Y p310k160 (⟨29381, 128, by decide⟩ : Q) 1048575 (⟨29509, 128, by decide⟩ : Q) p310s160_2 = true := ps_chunks_cons p310c160_2 p310u160_3
theorem p310u160_1 : psChunks p310D p310G p310Y p310k160 (⟨29381, 128, by decide⟩ : Q) 1048575 (⟨29445, 128, by decide⟩ : Q) p310s160_1 = true := ps_chunks_cons p310c160_1 p310u160_2
theorem p310u160_0 : psChunks p310D p310G p310Y p310k160 (⟨29381, 128, by decide⟩ : Q) 1048575 (⟨29381, 128, by decide⟩ : Q) p310s160_0 = true := ps_chunks_cons p310c160_0 p310u160_1
theorem p310v160 : psChkB p310D p310G p310Y 1048575 (⟨29381, 128, by decide⟩ : Q) p310k160 = true := ps_chkB_mk p310o160 p310u160_0

theorem p310u161_4 : psChunks p310D p310G p310Y p310k161 (⟨88783, 384, by decide⟩ : Q) 1048575 (⟨89423, 384, by decide⟩ : Q) p310s161_4 = true := rfl
theorem p310u161_3 : psChunks p310D p310G p310Y p310k161 (⟨88783, 384, by decide⟩ : Q) 1048575 (⟨89359, 384, by decide⟩ : Q) p310s161_3 = true := ps_chunks_cons p310c161_3 p310u161_4
theorem p310u161_2 : psChunks p310D p310G p310Y p310k161 (⟨88783, 384, by decide⟩ : Q) 1048575 (⟨89167, 384, by decide⟩ : Q) p310s161_2 = true := ps_chunks_cons p310c161_2 p310u161_3
theorem p310u161_1 : psChunks p310D p310G p310Y p310k161 (⟨88783, 384, by decide⟩ : Q) 1048575 (⟨88975, 384, by decide⟩ : Q) p310s161_1 = true := ps_chunks_cons p310c161_1 p310u161_2
theorem p310u161_0 : psChunks p310D p310G p310Y p310k161 (⟨88783, 384, by decide⟩ : Q) 1048575 (⟨88783, 384, by decide⟩ : Q) p310s161_0 = true := ps_chunks_cons p310c161_0 p310u161_1
theorem p310v161 : psChkB p310D p310G p310Y 1048575 (⟨88783, 384, by decide⟩ : Q) p310k161 = true := ps_chkB_mk p310o161 p310u161_0

theorem p310u162_4 : psChunks p310D p310G p310Y p310k162 (⟨89423, 384, by decide⟩ : Q) 1048575 (⟨30021, 128, by decide⟩ : Q) p310s162_4 = true := rfl
theorem p310u162_3 : psChunks p310D p310G p310Y p310k162 (⟨89423, 384, by decide⟩ : Q) 1048575 (⟨89999, 384, by decide⟩ : Q) p310s162_3 = true := ps_chunks_cons p310c162_3 p310u162_4
theorem p310u162_2 : psChunks p310D p310G p310Y p310k162 (⟨89423, 384, by decide⟩ : Q) 1048575 (⟨89807, 384, by decide⟩ : Q) p310s162_2 = true := ps_chunks_cons p310c162_2 p310u162_3
theorem p310u162_1 : psChunks p310D p310G p310Y p310k162 (⟨89423, 384, by decide⟩ : Q) 1048575 (⟨89615, 384, by decide⟩ : Q) p310s162_1 = true := ps_chunks_cons p310c162_1 p310u162_2
theorem p310u162_0 : psChunks p310D p310G p310Y p310k162 (⟨89423, 384, by decide⟩ : Q) 1048575 (⟨89423, 384, by decide⟩ : Q) p310s162_0 = true := ps_chunks_cons p310c162_0 p310u162_1
theorem p310v162 : psChkB p310D p310G p310Y 1048575 (⟨89423, 384, by decide⟩ : Q) p310k162 = true := ps_chkB_mk p310o162 p310u162_0

theorem p310u163_4 : psChunks p310D p310G p310Y p310k163 (⟨30021, 128, by decide⟩ : Q) 1048575 (⟨90703, 384, by decide⟩ : Q) p310s163_4 = true := rfl
theorem p310u163_3 : psChunks p310D p310G p310Y p310k163 (⟨30021, 128, by decide⟩ : Q) 1048575 (⟨30213, 128, by decide⟩ : Q) p310s163_3 = true := ps_chunks_cons p310c163_3 p310u163_4
theorem p310u163_2 : psChunks p310D p310G p310Y p310k163 (⟨30021, 128, by decide⟩ : Q) 1048575 (⟨30149, 128, by decide⟩ : Q) p310s163_2 = true := ps_chunks_cons p310c163_2 p310u163_3
theorem p310u163_1 : psChunks p310D p310G p310Y p310k163 (⟨30021, 128, by decide⟩ : Q) 1048575 (⟨30085, 128, by decide⟩ : Q) p310s163_1 = true := ps_chunks_cons p310c163_1 p310u163_2
theorem p310u163_0 : psChunks p310D p310G p310Y p310k163 (⟨30021, 128, by decide⟩ : Q) 1048575 (⟨30021, 128, by decide⟩ : Q) p310s163_0 = true := ps_chunks_cons p310c163_0 p310u163_1
theorem p310v163 : psChkB p310D p310G p310Y 1048575 (⟨30021, 128, by decide⟩ : Q) p310k163 = true := ps_chkB_mk p310o163 p310u163_0

theorem p310u164_4 : psChunks p310D p310G p310Y p310k164 (⟨90703, 384, by decide⟩ : Q) 1048575 (⟨91343, 384, by decide⟩ : Q) p310s164_4 = true := rfl
theorem p310u164_3 : psChunks p310D p310G p310Y p310k164 (⟨90703, 384, by decide⟩ : Q) 1048575 (⟨91279, 384, by decide⟩ : Q) p310s164_3 = true := ps_chunks_cons p310c164_3 p310u164_4
theorem p310u164_2 : psChunks p310D p310G p310Y p310k164 (⟨90703, 384, by decide⟩ : Q) 1048575 (⟨91087, 384, by decide⟩ : Q) p310s164_2 = true := ps_chunks_cons p310c164_2 p310u164_3
theorem p310u164_1 : psChunks p310D p310G p310Y p310k164 (⟨90703, 384, by decide⟩ : Q) 1048575 (⟨90895, 384, by decide⟩ : Q) p310s164_1 = true := ps_chunks_cons p310c164_1 p310u164_2
theorem p310u164_0 : psChunks p310D p310G p310Y p310k164 (⟨90703, 384, by decide⟩ : Q) 1048575 (⟨90703, 384, by decide⟩ : Q) p310s164_0 = true := ps_chunks_cons p310c164_0 p310u164_1
theorem p310v164 : psChkB p310D p310G p310Y 1048575 (⟨90703, 384, by decide⟩ : Q) p310k164 = true := ps_chkB_mk p310o164 p310u164_0

theorem p310u165_4 : psChunks p310D p310G p310Y p310k165 (⟨91343, 384, by decide⟩ : Q) 1048575 (⟨30661, 128, by decide⟩ : Q) p310s165_4 = true := rfl
theorem p310u165_3 : psChunks p310D p310G p310Y p310k165 (⟨91343, 384, by decide⟩ : Q) 1048575 (⟨91919, 384, by decide⟩ : Q) p310s165_3 = true := ps_chunks_cons p310c165_3 p310u165_4
theorem p310u165_2 : psChunks p310D p310G p310Y p310k165 (⟨91343, 384, by decide⟩ : Q) 1048575 (⟨91727, 384, by decide⟩ : Q) p310s165_2 = true := ps_chunks_cons p310c165_2 p310u165_3
theorem p310u165_1 : psChunks p310D p310G p310Y p310k165 (⟨91343, 384, by decide⟩ : Q) 1048575 (⟨91535, 384, by decide⟩ : Q) p310s165_1 = true := ps_chunks_cons p310c165_1 p310u165_2
theorem p310u165_0 : psChunks p310D p310G p310Y p310k165 (⟨91343, 384, by decide⟩ : Q) 1048575 (⟨91343, 384, by decide⟩ : Q) p310s165_0 = true := ps_chunks_cons p310c165_0 p310u165_1
theorem p310v165 : psChkB p310D p310G p310Y 1048575 (⟨91343, 384, by decide⟩ : Q) p310k165 = true := ps_chkB_mk p310o165 p310u165_0

theorem p310u166_4 : psChunks p310D p310G p310Y p310k166 (⟨30661, 128, by decide⟩ : Q) 1048575 (⟨92623, 384, by decide⟩ : Q) p310s166_4 = true := rfl
theorem p310u166_3 : psChunks p310D p310G p310Y p310k166 (⟨30661, 128, by decide⟩ : Q) 1048575 (⟨30853, 128, by decide⟩ : Q) p310s166_3 = true := ps_chunks_cons p310c166_3 p310u166_4
theorem p310u166_2 : psChunks p310D p310G p310Y p310k166 (⟨30661, 128, by decide⟩ : Q) 1048575 (⟨30789, 128, by decide⟩ : Q) p310s166_2 = true := ps_chunks_cons p310c166_2 p310u166_3
theorem p310u166_1 : psChunks p310D p310G p310Y p310k166 (⟨30661, 128, by decide⟩ : Q) 1048575 (⟨30725, 128, by decide⟩ : Q) p310s166_1 = true := ps_chunks_cons p310c166_1 p310u166_2
theorem p310u166_0 : psChunks p310D p310G p310Y p310k166 (⟨30661, 128, by decide⟩ : Q) 1048575 (⟨30661, 128, by decide⟩ : Q) p310s166_0 = true := ps_chunks_cons p310c166_0 p310u166_1
theorem p310v166 : psChkB p310D p310G p310Y 1048575 (⟨30661, 128, by decide⟩ : Q) p310k166 = true := ps_chkB_mk p310o166 p310u166_0

theorem p310u167_4 : psChunks p310D p310G p310Y p310k167 (⟨92623, 384, by decide⟩ : Q) 1048575 (⟨93263, 384, by decide⟩ : Q) p310s167_4 = true := rfl
theorem p310u167_3 : psChunks p310D p310G p310Y p310k167 (⟨92623, 384, by decide⟩ : Q) 1048575 (⟨93199, 384, by decide⟩ : Q) p310s167_3 = true := ps_chunks_cons p310c167_3 p310u167_4
theorem p310u167_2 : psChunks p310D p310G p310Y p310k167 (⟨92623, 384, by decide⟩ : Q) 1048575 (⟨93007, 384, by decide⟩ : Q) p310s167_2 = true := ps_chunks_cons p310c167_2 p310u167_3
theorem p310u167_1 : psChunks p310D p310G p310Y p310k167 (⟨92623, 384, by decide⟩ : Q) 1048575 (⟨92815, 384, by decide⟩ : Q) p310s167_1 = true := ps_chunks_cons p310c167_1 p310u167_2
theorem p310u167_0 : psChunks p310D p310G p310Y p310k167 (⟨92623, 384, by decide⟩ : Q) 1048575 (⟨92623, 384, by decide⟩ : Q) p310s167_0 = true := ps_chunks_cons p310c167_0 p310u167_1
theorem p310v167 : psChkB p310D p310G p310Y 1048575 (⟨92623, 384, by decide⟩ : Q) p310k167 = true := ps_chkB_mk p310o167 p310u167_0

theorem p310u168_4 : psChunks p310D p310G p310Y p310k168 (⟨93263, 384, by decide⟩ : Q) 1048575 (⟨31301, 128, by decide⟩ : Q) p310s168_4 = true := rfl
theorem p310u168_3 : psChunks p310D p310G p310Y p310k168 (⟨93263, 384, by decide⟩ : Q) 1048575 (⟨93839, 384, by decide⟩ : Q) p310s168_3 = true := ps_chunks_cons p310c168_3 p310u168_4
theorem p310u168_2 : psChunks p310D p310G p310Y p310k168 (⟨93263, 384, by decide⟩ : Q) 1048575 (⟨93647, 384, by decide⟩ : Q) p310s168_2 = true := ps_chunks_cons p310c168_2 p310u168_3
theorem p310u168_1 : psChunks p310D p310G p310Y p310k168 (⟨93263, 384, by decide⟩ : Q) 1048575 (⟨93455, 384, by decide⟩ : Q) p310s168_1 = true := ps_chunks_cons p310c168_1 p310u168_2
theorem p310u168_0 : psChunks p310D p310G p310Y p310k168 (⟨93263, 384, by decide⟩ : Q) 1048575 (⟨93263, 384, by decide⟩ : Q) p310s168_0 = true := ps_chunks_cons p310c168_0 p310u168_1
theorem p310v168 : psChkB p310D p310G p310Y 1048575 (⟨93263, 384, by decide⟩ : Q) p310k168 = true := ps_chkB_mk p310o168 p310u168_0

theorem p310u169_4 : psChunks p310D p310G p310Y p310k169 (⟨31301, 128, by decide⟩ : Q) 1048575 (⟨94543, 384, by decide⟩ : Q) p310s169_4 = true := rfl
theorem p310u169_3 : psChunks p310D p310G p310Y p310k169 (⟨31301, 128, by decide⟩ : Q) 1048575 (⟨31493, 128, by decide⟩ : Q) p310s169_3 = true := ps_chunks_cons p310c169_3 p310u169_4
theorem p310u169_2 : psChunks p310D p310G p310Y p310k169 (⟨31301, 128, by decide⟩ : Q) 1048575 (⟨31429, 128, by decide⟩ : Q) p310s169_2 = true := ps_chunks_cons p310c169_2 p310u169_3
theorem p310u169_1 : psChunks p310D p310G p310Y p310k169 (⟨31301, 128, by decide⟩ : Q) 1048575 (⟨31365, 128, by decide⟩ : Q) p310s169_1 = true := ps_chunks_cons p310c169_1 p310u169_2
theorem p310u169_0 : psChunks p310D p310G p310Y p310k169 (⟨31301, 128, by decide⟩ : Q) 1048575 (⟨31301, 128, by decide⟩ : Q) p310s169_0 = true := ps_chunks_cons p310c169_0 p310u169_1
theorem p310v169 : psChkB p310D p310G p310Y 1048575 (⟨31301, 128, by decide⟩ : Q) p310k169 = true := ps_chkB_mk p310o169 p310u169_0

theorem p310u170_4 : psChunks p310D p310G p310Y p310k170 (⟨94543, 384, by decide⟩ : Q) 1048575 (⟨95183, 384, by decide⟩ : Q) p310s170_4 = true := rfl
theorem p310u170_3 : psChunks p310D p310G p310Y p310k170 (⟨94543, 384, by decide⟩ : Q) 1048575 (⟨95119, 384, by decide⟩ : Q) p310s170_3 = true := ps_chunks_cons p310c170_3 p310u170_4
theorem p310u170_2 : psChunks p310D p310G p310Y p310k170 (⟨94543, 384, by decide⟩ : Q) 1048575 (⟨94927, 384, by decide⟩ : Q) p310s170_2 = true := ps_chunks_cons p310c170_2 p310u170_3
theorem p310u170_1 : psChunks p310D p310G p310Y p310k170 (⟨94543, 384, by decide⟩ : Q) 1048575 (⟨94735, 384, by decide⟩ : Q) p310s170_1 = true := ps_chunks_cons p310c170_1 p310u170_2
theorem p310u170_0 : psChunks p310D p310G p310Y p310k170 (⟨94543, 384, by decide⟩ : Q) 1048575 (⟨94543, 384, by decide⟩ : Q) p310s170_0 = true := ps_chunks_cons p310c170_0 p310u170_1
theorem p310v170 : psChkB p310D p310G p310Y 1048575 (⟨94543, 384, by decide⟩ : Q) p310k170 = true := ps_chkB_mk p310o170 p310u170_0

theorem p310u171_4 : psChunks p310D p310G p310Y p310k171 (⟨95183, 384, by decide⟩ : Q) 1048575 (⟨31941, 128, by decide⟩ : Q) p310s171_4 = true := rfl
theorem p310u171_3 : psChunks p310D p310G p310Y p310k171 (⟨95183, 384, by decide⟩ : Q) 1048575 (⟨95759, 384, by decide⟩ : Q) p310s171_3 = true := ps_chunks_cons p310c171_3 p310u171_4
theorem p310u171_2 : psChunks p310D p310G p310Y p310k171 (⟨95183, 384, by decide⟩ : Q) 1048575 (⟨95567, 384, by decide⟩ : Q) p310s171_2 = true := ps_chunks_cons p310c171_2 p310u171_3
theorem p310u171_1 : psChunks p310D p310G p310Y p310k171 (⟨95183, 384, by decide⟩ : Q) 1048575 (⟨95375, 384, by decide⟩ : Q) p310s171_1 = true := ps_chunks_cons p310c171_1 p310u171_2
theorem p310u171_0 : psChunks p310D p310G p310Y p310k171 (⟨95183, 384, by decide⟩ : Q) 1048575 (⟨95183, 384, by decide⟩ : Q) p310s171_0 = true := ps_chunks_cons p310c171_0 p310u171_1
theorem p310v171 : psChkB p310D p310G p310Y 1048575 (⟨95183, 384, by decide⟩ : Q) p310k171 = true := ps_chkB_mk p310o171 p310u171_0

theorem p310u172_4 : psChunks p310D p310G p310Y p310k172 (⟨31941, 128, by decide⟩ : Q) 1048575 (⟨96463, 384, by decide⟩ : Q) p310s172_4 = true := rfl
theorem p310u172_3 : psChunks p310D p310G p310Y p310k172 (⟨31941, 128, by decide⟩ : Q) 1048575 (⟨32133, 128, by decide⟩ : Q) p310s172_3 = true := ps_chunks_cons p310c172_3 p310u172_4
theorem p310u172_2 : psChunks p310D p310G p310Y p310k172 (⟨31941, 128, by decide⟩ : Q) 1048575 (⟨32069, 128, by decide⟩ : Q) p310s172_2 = true := ps_chunks_cons p310c172_2 p310u172_3
theorem p310u172_1 : psChunks p310D p310G p310Y p310k172 (⟨31941, 128, by decide⟩ : Q) 1048575 (⟨32005, 128, by decide⟩ : Q) p310s172_1 = true := ps_chunks_cons p310c172_1 p310u172_2
theorem p310u172_0 : psChunks p310D p310G p310Y p310k172 (⟨31941, 128, by decide⟩ : Q) 1048575 (⟨31941, 128, by decide⟩ : Q) p310s172_0 = true := ps_chunks_cons p310c172_0 p310u172_1
theorem p310v172 : psChkB p310D p310G p310Y 1048575 (⟨31941, 128, by decide⟩ : Q) p310k172 = true := ps_chkB_mk p310o172 p310u172_0

theorem p310u173_4 : psChunks p310D p310G p310Y p310k173 (⟨96463, 384, by decide⟩ : Q) 1048575 (⟨97103, 384, by decide⟩ : Q) p310s173_4 = true := rfl
theorem p310u173_3 : psChunks p310D p310G p310Y p310k173 (⟨96463, 384, by decide⟩ : Q) 1048575 (⟨97039, 384, by decide⟩ : Q) p310s173_3 = true := ps_chunks_cons p310c173_3 p310u173_4
theorem p310u173_2 : psChunks p310D p310G p310Y p310k173 (⟨96463, 384, by decide⟩ : Q) 1048575 (⟨96847, 384, by decide⟩ : Q) p310s173_2 = true := ps_chunks_cons p310c173_2 p310u173_3
theorem p310u173_1 : psChunks p310D p310G p310Y p310k173 (⟨96463, 384, by decide⟩ : Q) 1048575 (⟨96655, 384, by decide⟩ : Q) p310s173_1 = true := ps_chunks_cons p310c173_1 p310u173_2
theorem p310u173_0 : psChunks p310D p310G p310Y p310k173 (⟨96463, 384, by decide⟩ : Q) 1048575 (⟨96463, 384, by decide⟩ : Q) p310s173_0 = true := ps_chunks_cons p310c173_0 p310u173_1
theorem p310v173 : psChkB p310D p310G p310Y 1048575 (⟨96463, 384, by decide⟩ : Q) p310k173 = true := ps_chkB_mk p310o173 p310u173_0

theorem p310u174_4 : psChunks p310D p310G p310Y p310k174 (⟨97103, 384, by decide⟩ : Q) 1048575 (⟨32581, 128, by decide⟩ : Q) p310s174_4 = true := rfl
theorem p310u174_3 : psChunks p310D p310G p310Y p310k174 (⟨97103, 384, by decide⟩ : Q) 1048575 (⟨97679, 384, by decide⟩ : Q) p310s174_3 = true := ps_chunks_cons p310c174_3 p310u174_4
theorem p310u174_2 : psChunks p310D p310G p310Y p310k174 (⟨97103, 384, by decide⟩ : Q) 1048575 (⟨97487, 384, by decide⟩ : Q) p310s174_2 = true := ps_chunks_cons p310c174_2 p310u174_3
theorem p310u174_1 : psChunks p310D p310G p310Y p310k174 (⟨97103, 384, by decide⟩ : Q) 1048575 (⟨97295, 384, by decide⟩ : Q) p310s174_1 = true := ps_chunks_cons p310c174_1 p310u174_2
theorem p310u174_0 : psChunks p310D p310G p310Y p310k174 (⟨97103, 384, by decide⟩ : Q) 1048575 (⟨97103, 384, by decide⟩ : Q) p310s174_0 = true := ps_chunks_cons p310c174_0 p310u174_1
theorem p310v174 : psChkB p310D p310G p310Y 1048575 (⟨97103, 384, by decide⟩ : Q) p310k174 = true := ps_chkB_mk p310o174 p310u174_0

theorem p310u175_4 : psChunks p310D p310G p310Y p310k175 (⟨32581, 128, by decide⟩ : Q) 1048575 (⟨98383, 384, by decide⟩ : Q) p310s175_4 = true := rfl
theorem p310u175_3 : psChunks p310D p310G p310Y p310k175 (⟨32581, 128, by decide⟩ : Q) 1048575 (⟨32773, 128, by decide⟩ : Q) p310s175_3 = true := ps_chunks_cons p310c175_3 p310u175_4
theorem p310u175_2 : psChunks p310D p310G p310Y p310k175 (⟨32581, 128, by decide⟩ : Q) 1048575 (⟨32709, 128, by decide⟩ : Q) p310s175_2 = true := ps_chunks_cons p310c175_2 p310u175_3
theorem p310u175_1 : psChunks p310D p310G p310Y p310k175 (⟨32581, 128, by decide⟩ : Q) 1048575 (⟨32645, 128, by decide⟩ : Q) p310s175_1 = true := ps_chunks_cons p310c175_1 p310u175_2
theorem p310u175_0 : psChunks p310D p310G p310Y p310k175 (⟨32581, 128, by decide⟩ : Q) 1048575 (⟨32581, 128, by decide⟩ : Q) p310s175_0 = true := ps_chunks_cons p310c175_0 p310u175_1
theorem p310v175 : psChkB p310D p310G p310Y 1048575 (⟨32581, 128, by decide⟩ : Q) p310k175 = true := ps_chkB_mk p310o175 p310u175_0

theorem p310u176_4 : psChunks p310D p310G p310Y p310k176 (⟨98383, 384, by decide⟩ : Q) 1048575 (⟨99023, 384, by decide⟩ : Q) p310s176_4 = true := rfl
theorem p310u176_3 : psChunks p310D p310G p310Y p310k176 (⟨98383, 384, by decide⟩ : Q) 1048575 (⟨98959, 384, by decide⟩ : Q) p310s176_3 = true := ps_chunks_cons p310c176_3 p310u176_4
theorem p310u176_2 : psChunks p310D p310G p310Y p310k176 (⟨98383, 384, by decide⟩ : Q) 1048575 (⟨98767, 384, by decide⟩ : Q) p310s176_2 = true := ps_chunks_cons p310c176_2 p310u176_3
theorem p310u176_1 : psChunks p310D p310G p310Y p310k176 (⟨98383, 384, by decide⟩ : Q) 1048575 (⟨98575, 384, by decide⟩ : Q) p310s176_1 = true := ps_chunks_cons p310c176_1 p310u176_2
theorem p310u176_0 : psChunks p310D p310G p310Y p310k176 (⟨98383, 384, by decide⟩ : Q) 1048575 (⟨98383, 384, by decide⟩ : Q) p310s176_0 = true := ps_chunks_cons p310c176_0 p310u176_1
theorem p310v176 : psChkB p310D p310G p310Y 1048575 (⟨98383, 384, by decide⟩ : Q) p310k176 = true := ps_chkB_mk p310o176 p310u176_0

theorem p310u177_4 : psChunks p310D p310G p310Y p310k177 (⟨99023, 384, by decide⟩ : Q) 1048575 (⟨33221, 128, by decide⟩ : Q) p310s177_4 = true := rfl
theorem p310u177_3 : psChunks p310D p310G p310Y p310k177 (⟨99023, 384, by decide⟩ : Q) 1048575 (⟨99599, 384, by decide⟩ : Q) p310s177_3 = true := ps_chunks_cons p310c177_3 p310u177_4
theorem p310u177_2 : psChunks p310D p310G p310Y p310k177 (⟨99023, 384, by decide⟩ : Q) 1048575 (⟨99407, 384, by decide⟩ : Q) p310s177_2 = true := ps_chunks_cons p310c177_2 p310u177_3
theorem p310u177_1 : psChunks p310D p310G p310Y p310k177 (⟨99023, 384, by decide⟩ : Q) 1048575 (⟨99215, 384, by decide⟩ : Q) p310s177_1 = true := ps_chunks_cons p310c177_1 p310u177_2
theorem p310u177_0 : psChunks p310D p310G p310Y p310k177 (⟨99023, 384, by decide⟩ : Q) 1048575 (⟨99023, 384, by decide⟩ : Q) p310s177_0 = true := ps_chunks_cons p310c177_0 p310u177_1
theorem p310v177 : psChkB p310D p310G p310Y 1048575 (⟨99023, 384, by decide⟩ : Q) p310k177 = true := ps_chkB_mk p310o177 p310u177_0

theorem p310u178_4 : psChunks p310D p310G p310Y p310k178 (⟨33221, 128, by decide⟩ : Q) 1048575 (⟨100303, 384, by decide⟩ : Q) p310s178_4 = true := rfl
theorem p310u178_3 : psChunks p310D p310G p310Y p310k178 (⟨33221, 128, by decide⟩ : Q) 1048575 (⟨33413, 128, by decide⟩ : Q) p310s178_3 = true := ps_chunks_cons p310c178_3 p310u178_4
theorem p310u178_2 : psChunks p310D p310G p310Y p310k178 (⟨33221, 128, by decide⟩ : Q) 1048575 (⟨33349, 128, by decide⟩ : Q) p310s178_2 = true := ps_chunks_cons p310c178_2 p310u178_3
theorem p310u178_1 : psChunks p310D p310G p310Y p310k178 (⟨33221, 128, by decide⟩ : Q) 1048575 (⟨33285, 128, by decide⟩ : Q) p310s178_1 = true := ps_chunks_cons p310c178_1 p310u178_2
theorem p310u178_0 : psChunks p310D p310G p310Y p310k178 (⟨33221, 128, by decide⟩ : Q) 1048575 (⟨33221, 128, by decide⟩ : Q) p310s178_0 = true := ps_chunks_cons p310c178_0 p310u178_1
theorem p310v178 : psChkB p310D p310G p310Y 1048575 (⟨33221, 128, by decide⟩ : Q) p310k178 = true := ps_chkB_mk p310o178 p310u178_0

theorem p310u179_4 : psChunks p310D p310G p310Y p310k179 (⟨100303, 384, by decide⟩ : Q) 1048575 (⟨100943, 384, by decide⟩ : Q) p310s179_4 = true := rfl
theorem p310u179_3 : psChunks p310D p310G p310Y p310k179 (⟨100303, 384, by decide⟩ : Q) 1048575 (⟨100879, 384, by decide⟩ : Q) p310s179_3 = true := ps_chunks_cons p310c179_3 p310u179_4
theorem p310u179_2 : psChunks p310D p310G p310Y p310k179 (⟨100303, 384, by decide⟩ : Q) 1048575 (⟨100687, 384, by decide⟩ : Q) p310s179_2 = true := ps_chunks_cons p310c179_2 p310u179_3
theorem p310u179_1 : psChunks p310D p310G p310Y p310k179 (⟨100303, 384, by decide⟩ : Q) 1048575 (⟨100495, 384, by decide⟩ : Q) p310s179_1 = true := ps_chunks_cons p310c179_1 p310u179_2
theorem p310u179_0 : psChunks p310D p310G p310Y p310k179 (⟨100303, 384, by decide⟩ : Q) 1048575 (⟨100303, 384, by decide⟩ : Q) p310s179_0 = true := ps_chunks_cons p310c179_0 p310u179_1
theorem p310v179 : psChkB p310D p310G p310Y 1048575 (⟨100303, 384, by decide⟩ : Q) p310k179 = true := ps_chkB_mk p310o179 p310u179_0

theorem p310u180_4 : psChunks p310D p310G p310Y p310k180 (⟨100943, 384, by decide⟩ : Q) 1048575 (⟨33861, 128, by decide⟩ : Q) p310s180_4 = true := rfl
theorem p310u180_3 : psChunks p310D p310G p310Y p310k180 (⟨100943, 384, by decide⟩ : Q) 1048575 (⟨101519, 384, by decide⟩ : Q) p310s180_3 = true := ps_chunks_cons p310c180_3 p310u180_4
theorem p310u180_2 : psChunks p310D p310G p310Y p310k180 (⟨100943, 384, by decide⟩ : Q) 1048575 (⟨101327, 384, by decide⟩ : Q) p310s180_2 = true := ps_chunks_cons p310c180_2 p310u180_3
theorem p310u180_1 : psChunks p310D p310G p310Y p310k180 (⟨100943, 384, by decide⟩ : Q) 1048575 (⟨101135, 384, by decide⟩ : Q) p310s180_1 = true := ps_chunks_cons p310c180_1 p310u180_2
theorem p310u180_0 : psChunks p310D p310G p310Y p310k180 (⟨100943, 384, by decide⟩ : Q) 1048575 (⟨100943, 384, by decide⟩ : Q) p310s180_0 = true := ps_chunks_cons p310c180_0 p310u180_1
theorem p310v180 : psChkB p310D p310G p310Y 1048575 (⟨100943, 384, by decide⟩ : Q) p310k180 = true := ps_chkB_mk p310o180 p310u180_0

theorem p310u181_4 : psChunks p310D p310G p310Y p310k181 (⟨33861, 128, by decide⟩ : Q) 1048575 (⟨102223, 384, by decide⟩ : Q) p310s181_4 = true := rfl
theorem p310u181_3 : psChunks p310D p310G p310Y p310k181 (⟨33861, 128, by decide⟩ : Q) 1048575 (⟨34053, 128, by decide⟩ : Q) p310s181_3 = true := ps_chunks_cons p310c181_3 p310u181_4
theorem p310u181_2 : psChunks p310D p310G p310Y p310k181 (⟨33861, 128, by decide⟩ : Q) 1048575 (⟨33989, 128, by decide⟩ : Q) p310s181_2 = true := ps_chunks_cons p310c181_2 p310u181_3
theorem p310u181_1 : psChunks p310D p310G p310Y p310k181 (⟨33861, 128, by decide⟩ : Q) 1048575 (⟨33925, 128, by decide⟩ : Q) p310s181_1 = true := ps_chunks_cons p310c181_1 p310u181_2
theorem p310u181_0 : psChunks p310D p310G p310Y p310k181 (⟨33861, 128, by decide⟩ : Q) 1048575 (⟨33861, 128, by decide⟩ : Q) p310s181_0 = true := ps_chunks_cons p310c181_0 p310u181_1
theorem p310v181 : psChkB p310D p310G p310Y 1048575 (⟨33861, 128, by decide⟩ : Q) p310k181 = true := ps_chkB_mk p310o181 p310u181_0

theorem p310u182_4 : psChunks p310D p310G p310Y p310k182 (⟨102223, 384, by decide⟩ : Q) 1048575 (⟨102863, 384, by decide⟩ : Q) p310s182_4 = true := rfl
theorem p310u182_3 : psChunks p310D p310G p310Y p310k182 (⟨102223, 384, by decide⟩ : Q) 1048575 (⟨102799, 384, by decide⟩ : Q) p310s182_3 = true := ps_chunks_cons p310c182_3 p310u182_4
theorem p310u182_2 : psChunks p310D p310G p310Y p310k182 (⟨102223, 384, by decide⟩ : Q) 1048575 (⟨102607, 384, by decide⟩ : Q) p310s182_2 = true := ps_chunks_cons p310c182_2 p310u182_3
theorem p310u182_1 : psChunks p310D p310G p310Y p310k182 (⟨102223, 384, by decide⟩ : Q) 1048575 (⟨102415, 384, by decide⟩ : Q) p310s182_1 = true := ps_chunks_cons p310c182_1 p310u182_2
theorem p310u182_0 : psChunks p310D p310G p310Y p310k182 (⟨102223, 384, by decide⟩ : Q) 1048575 (⟨102223, 384, by decide⟩ : Q) p310s182_0 = true := ps_chunks_cons p310c182_0 p310u182_1
theorem p310v182 : psChkB p310D p310G p310Y 1048575 (⟨102223, 384, by decide⟩ : Q) p310k182 = true := ps_chkB_mk p310o182 p310u182_0

theorem p310u183_4 : psChunks p310D p310G p310Y p310k183 (⟨102863, 384, by decide⟩ : Q) 1048575 (⟨34501, 128, by decide⟩ : Q) p310s183_4 = true := rfl
theorem p310u183_3 : psChunks p310D p310G p310Y p310k183 (⟨102863, 384, by decide⟩ : Q) 1048575 (⟨103439, 384, by decide⟩ : Q) p310s183_3 = true := ps_chunks_cons p310c183_3 p310u183_4
theorem p310u183_2 : psChunks p310D p310G p310Y p310k183 (⟨102863, 384, by decide⟩ : Q) 1048575 (⟨103247, 384, by decide⟩ : Q) p310s183_2 = true := ps_chunks_cons p310c183_2 p310u183_3
theorem p310u183_1 : psChunks p310D p310G p310Y p310k183 (⟨102863, 384, by decide⟩ : Q) 1048575 (⟨103055, 384, by decide⟩ : Q) p310s183_1 = true := ps_chunks_cons p310c183_1 p310u183_2
theorem p310u183_0 : psChunks p310D p310G p310Y p310k183 (⟨102863, 384, by decide⟩ : Q) 1048575 (⟨102863, 384, by decide⟩ : Q) p310s183_0 = true := ps_chunks_cons p310c183_0 p310u183_1
theorem p310v183 : psChkB p310D p310G p310Y 1048575 (⟨102863, 384, by decide⟩ : Q) p310k183 = true := ps_chkB_mk p310o183 p310u183_0

theorem p310u184_4 : psChunks p310D p310G p310Y p310k184 (⟨34501, 128, by decide⟩ : Q) 1048575 (⟨104143, 384, by decide⟩ : Q) p310s184_4 = true := rfl
theorem p310u184_3 : psChunks p310D p310G p310Y p310k184 (⟨34501, 128, by decide⟩ : Q) 1048575 (⟨34693, 128, by decide⟩ : Q) p310s184_3 = true := ps_chunks_cons p310c184_3 p310u184_4
theorem p310u184_2 : psChunks p310D p310G p310Y p310k184 (⟨34501, 128, by decide⟩ : Q) 1048575 (⟨34629, 128, by decide⟩ : Q) p310s184_2 = true := ps_chunks_cons p310c184_2 p310u184_3
theorem p310u184_1 : psChunks p310D p310G p310Y p310k184 (⟨34501, 128, by decide⟩ : Q) 1048575 (⟨34565, 128, by decide⟩ : Q) p310s184_1 = true := ps_chunks_cons p310c184_1 p310u184_2
theorem p310u184_0 : psChunks p310D p310G p310Y p310k184 (⟨34501, 128, by decide⟩ : Q) 1048575 (⟨34501, 128, by decide⟩ : Q) p310s184_0 = true := ps_chunks_cons p310c184_0 p310u184_1
theorem p310v184 : psChkB p310D p310G p310Y 1048575 (⟨34501, 128, by decide⟩ : Q) p310k184 = true := ps_chkB_mk p310o184 p310u184_0

theorem p310u185_4 : psChunks p310D p310G p310Y p310k185 (⟨104143, 384, by decide⟩ : Q) 1048575 (⟨104783, 384, by decide⟩ : Q) p310s185_4 = true := rfl
theorem p310u185_3 : psChunks p310D p310G p310Y p310k185 (⟨104143, 384, by decide⟩ : Q) 1048575 (⟨104719, 384, by decide⟩ : Q) p310s185_3 = true := ps_chunks_cons p310c185_3 p310u185_4
theorem p310u185_2 : psChunks p310D p310G p310Y p310k185 (⟨104143, 384, by decide⟩ : Q) 1048575 (⟨104527, 384, by decide⟩ : Q) p310s185_2 = true := ps_chunks_cons p310c185_2 p310u185_3
theorem p310u185_1 : psChunks p310D p310G p310Y p310k185 (⟨104143, 384, by decide⟩ : Q) 1048575 (⟨104335, 384, by decide⟩ : Q) p310s185_1 = true := ps_chunks_cons p310c185_1 p310u185_2
theorem p310u185_0 : psChunks p310D p310G p310Y p310k185 (⟨104143, 384, by decide⟩ : Q) 1048575 (⟨104143, 384, by decide⟩ : Q) p310s185_0 = true := ps_chunks_cons p310c185_0 p310u185_1
theorem p310v185 : psChkB p310D p310G p310Y 1048575 (⟨104143, 384, by decide⟩ : Q) p310k185 = true := ps_chkB_mk p310o185 p310u185_0

theorem p310u186_4 : psChunks p310D p310G p310Y p310k186 (⟨104783, 384, by decide⟩ : Q) 1048575 (⟨35141, 128, by decide⟩ : Q) p310s186_4 = true := rfl
theorem p310u186_3 : psChunks p310D p310G p310Y p310k186 (⟨104783, 384, by decide⟩ : Q) 1048575 (⟨105359, 384, by decide⟩ : Q) p310s186_3 = true := ps_chunks_cons p310c186_3 p310u186_4
theorem p310u186_2 : psChunks p310D p310G p310Y p310k186 (⟨104783, 384, by decide⟩ : Q) 1048575 (⟨105167, 384, by decide⟩ : Q) p310s186_2 = true := ps_chunks_cons p310c186_2 p310u186_3
theorem p310u186_1 : psChunks p310D p310G p310Y p310k186 (⟨104783, 384, by decide⟩ : Q) 1048575 (⟨104975, 384, by decide⟩ : Q) p310s186_1 = true := ps_chunks_cons p310c186_1 p310u186_2
theorem p310u186_0 : psChunks p310D p310G p310Y p310k186 (⟨104783, 384, by decide⟩ : Q) 1048575 (⟨104783, 384, by decide⟩ : Q) p310s186_0 = true := ps_chunks_cons p310c186_0 p310u186_1
theorem p310v186 : psChkB p310D p310G p310Y 1048575 (⟨104783, 384, by decide⟩ : Q) p310k186 = true := ps_chkB_mk p310o186 p310u186_0

theorem p310u187_4 : psChunks p310D p310G p310Y p310k187 (⟨35141, 128, by decide⟩ : Q) 1048575 (⟨106063, 384, by decide⟩ : Q) p310s187_4 = true := rfl
theorem p310u187_3 : psChunks p310D p310G p310Y p310k187 (⟨35141, 128, by decide⟩ : Q) 1048575 (⟨35333, 128, by decide⟩ : Q) p310s187_3 = true := ps_chunks_cons p310c187_3 p310u187_4
theorem p310u187_2 : psChunks p310D p310G p310Y p310k187 (⟨35141, 128, by decide⟩ : Q) 1048575 (⟨35269, 128, by decide⟩ : Q) p310s187_2 = true := ps_chunks_cons p310c187_2 p310u187_3
theorem p310u187_1 : psChunks p310D p310G p310Y p310k187 (⟨35141, 128, by decide⟩ : Q) 1048575 (⟨35205, 128, by decide⟩ : Q) p310s187_1 = true := ps_chunks_cons p310c187_1 p310u187_2
theorem p310u187_0 : psChunks p310D p310G p310Y p310k187 (⟨35141, 128, by decide⟩ : Q) 1048575 (⟨35141, 128, by decide⟩ : Q) p310s187_0 = true := ps_chunks_cons p310c187_0 p310u187_1
theorem p310v187 : psChkB p310D p310G p310Y 1048575 (⟨35141, 128, by decide⟩ : Q) p310k187 = true := ps_chkB_mk p310o187 p310u187_0

theorem p310u188_4 : psChunks p310D p310G p310Y p310k188 (⟨106063, 384, by decide⟩ : Q) 1048575 (⟨106703, 384, by decide⟩ : Q) p310s188_4 = true := rfl
theorem p310u188_3 : psChunks p310D p310G p310Y p310k188 (⟨106063, 384, by decide⟩ : Q) 1048575 (⟨106639, 384, by decide⟩ : Q) p310s188_3 = true := ps_chunks_cons p310c188_3 p310u188_4
theorem p310u188_2 : psChunks p310D p310G p310Y p310k188 (⟨106063, 384, by decide⟩ : Q) 1048575 (⟨106447, 384, by decide⟩ : Q) p310s188_2 = true := ps_chunks_cons p310c188_2 p310u188_3
theorem p310u188_1 : psChunks p310D p310G p310Y p310k188 (⟨106063, 384, by decide⟩ : Q) 1048575 (⟨106255, 384, by decide⟩ : Q) p310s188_1 = true := ps_chunks_cons p310c188_1 p310u188_2
theorem p310u188_0 : psChunks p310D p310G p310Y p310k188 (⟨106063, 384, by decide⟩ : Q) 1048575 (⟨106063, 384, by decide⟩ : Q) p310s188_0 = true := ps_chunks_cons p310c188_0 p310u188_1
theorem p310v188 : psChkB p310D p310G p310Y 1048575 (⟨106063, 384, by decide⟩ : Q) p310k188 = true := ps_chkB_mk p310o188 p310u188_0

theorem p310u189_4 : psChunks p310D p310G p310Y p310k189 (⟨106703, 384, by decide⟩ : Q) 1048575 (⟨35781, 128, by decide⟩ : Q) p310s189_4 = true := rfl
theorem p310u189_3 : psChunks p310D p310G p310Y p310k189 (⟨106703, 384, by decide⟩ : Q) 1048575 (⟨107279, 384, by decide⟩ : Q) p310s189_3 = true := ps_chunks_cons p310c189_3 p310u189_4
theorem p310u189_2 : psChunks p310D p310G p310Y p310k189 (⟨106703, 384, by decide⟩ : Q) 1048575 (⟨107087, 384, by decide⟩ : Q) p310s189_2 = true := ps_chunks_cons p310c189_2 p310u189_3
theorem p310u189_1 : psChunks p310D p310G p310Y p310k189 (⟨106703, 384, by decide⟩ : Q) 1048575 (⟨106895, 384, by decide⟩ : Q) p310s189_1 = true := ps_chunks_cons p310c189_1 p310u189_2
theorem p310u189_0 : psChunks p310D p310G p310Y p310k189 (⟨106703, 384, by decide⟩ : Q) 1048575 (⟨106703, 384, by decide⟩ : Q) p310s189_0 = true := ps_chunks_cons p310c189_0 p310u189_1
theorem p310v189 : psChkB p310D p310G p310Y 1048575 (⟨106703, 384, by decide⟩ : Q) p310k189 = true := ps_chkB_mk p310o189 p310u189_0

theorem p310u190_4 : psChunks p310D p310G p310Y p310k190 (⟨35781, 128, by decide⟩ : Q) 1048575 (⟨107983, 384, by decide⟩ : Q) p310s190_4 = true := rfl
theorem p310u190_3 : psChunks p310D p310G p310Y p310k190 (⟨35781, 128, by decide⟩ : Q) 1048575 (⟨35973, 128, by decide⟩ : Q) p310s190_3 = true := ps_chunks_cons p310c190_3 p310u190_4
theorem p310u190_2 : psChunks p310D p310G p310Y p310k190 (⟨35781, 128, by decide⟩ : Q) 1048575 (⟨35909, 128, by decide⟩ : Q) p310s190_2 = true := ps_chunks_cons p310c190_2 p310u190_3
theorem p310u190_1 : psChunks p310D p310G p310Y p310k190 (⟨35781, 128, by decide⟩ : Q) 1048575 (⟨35845, 128, by decide⟩ : Q) p310s190_1 = true := ps_chunks_cons p310c190_1 p310u190_2
theorem p310u190_0 : psChunks p310D p310G p310Y p310k190 (⟨35781, 128, by decide⟩ : Q) 1048575 (⟨35781, 128, by decide⟩ : Q) p310s190_0 = true := ps_chunks_cons p310c190_0 p310u190_1
theorem p310v190 : psChkB p310D p310G p310Y 1048575 (⟨35781, 128, by decide⟩ : Q) p310k190 = true := ps_chkB_mk p310o190 p310u190_0

theorem p310u191_4 : psChunks p310D p310G p310Y p310k191 (⟨107983, 384, by decide⟩ : Q) 1048575 (⟨108623, 384, by decide⟩ : Q) p310s191_4 = true := rfl
theorem p310u191_3 : psChunks p310D p310G p310Y p310k191 (⟨107983, 384, by decide⟩ : Q) 1048575 (⟨108559, 384, by decide⟩ : Q) p310s191_3 = true := ps_chunks_cons p310c191_3 p310u191_4
theorem p310u191_2 : psChunks p310D p310G p310Y p310k191 (⟨107983, 384, by decide⟩ : Q) 1048575 (⟨108367, 384, by decide⟩ : Q) p310s191_2 = true := ps_chunks_cons p310c191_2 p310u191_3
theorem p310u191_1 : psChunks p310D p310G p310Y p310k191 (⟨107983, 384, by decide⟩ : Q) 1048575 (⟨108175, 384, by decide⟩ : Q) p310s191_1 = true := ps_chunks_cons p310c191_1 p310u191_2
theorem p310u191_0 : psChunks p310D p310G p310Y p310k191 (⟨107983, 384, by decide⟩ : Q) 1048575 (⟨107983, 384, by decide⟩ : Q) p310s191_0 = true := ps_chunks_cons p310c191_0 p310u191_1
theorem p310v191 : psChkB p310D p310G p310Y 1048575 (⟨107983, 384, by decide⟩ : Q) p310k191 = true := ps_chkB_mk p310o191 p310u191_0

theorem p310u192_4 : psChunks p310D p310G p310Y p310k192 (⟨108623, 384, by decide⟩ : Q) 1048575 (⟨36421, 128, by decide⟩ : Q) p310s192_4 = true := rfl
theorem p310u192_3 : psChunks p310D p310G p310Y p310k192 (⟨108623, 384, by decide⟩ : Q) 1048575 (⟨109199, 384, by decide⟩ : Q) p310s192_3 = true := ps_chunks_cons p310c192_3 p310u192_4
theorem p310u192_2 : psChunks p310D p310G p310Y p310k192 (⟨108623, 384, by decide⟩ : Q) 1048575 (⟨109007, 384, by decide⟩ : Q) p310s192_2 = true := ps_chunks_cons p310c192_2 p310u192_3
theorem p310u192_1 : psChunks p310D p310G p310Y p310k192 (⟨108623, 384, by decide⟩ : Q) 1048575 (⟨108815, 384, by decide⟩ : Q) p310s192_1 = true := ps_chunks_cons p310c192_1 p310u192_2
theorem p310u192_0 : psChunks p310D p310G p310Y p310k192 (⟨108623, 384, by decide⟩ : Q) 1048575 (⟨108623, 384, by decide⟩ : Q) p310s192_0 = true := ps_chunks_cons p310c192_0 p310u192_1
theorem p310v192 : psChkB p310D p310G p310Y 1048575 (⟨108623, 384, by decide⟩ : Q) p310k192 = true := ps_chkB_mk p310o192 p310u192_0

theorem p310u193_4 : psChunks p310D p310G p310Y p310k193 (⟨36421, 128, by decide⟩ : Q) 1048575 (⟨109903, 384, by decide⟩ : Q) p310s193_4 = true := rfl
theorem p310u193_3 : psChunks p310D p310G p310Y p310k193 (⟨36421, 128, by decide⟩ : Q) 1048575 (⟨36613, 128, by decide⟩ : Q) p310s193_3 = true := ps_chunks_cons p310c193_3 p310u193_4
theorem p310u193_2 : psChunks p310D p310G p310Y p310k193 (⟨36421, 128, by decide⟩ : Q) 1048575 (⟨36549, 128, by decide⟩ : Q) p310s193_2 = true := ps_chunks_cons p310c193_2 p310u193_3
theorem p310u193_1 : psChunks p310D p310G p310Y p310k193 (⟨36421, 128, by decide⟩ : Q) 1048575 (⟨36485, 128, by decide⟩ : Q) p310s193_1 = true := ps_chunks_cons p310c193_1 p310u193_2
theorem p310u193_0 : psChunks p310D p310G p310Y p310k193 (⟨36421, 128, by decide⟩ : Q) 1048575 (⟨36421, 128, by decide⟩ : Q) p310s193_0 = true := ps_chunks_cons p310c193_0 p310u193_1
theorem p310v193 : psChkB p310D p310G p310Y 1048575 (⟨36421, 128, by decide⟩ : Q) p310k193 = true := ps_chkB_mk p310o193 p310u193_0

theorem p310u194_4 : psChunks p310D p310G p310Y p310k194 (⟨109903, 384, by decide⟩ : Q) 1048575 (⟨110543, 384, by decide⟩ : Q) p310s194_4 = true := rfl
theorem p310u194_3 : psChunks p310D p310G p310Y p310k194 (⟨109903, 384, by decide⟩ : Q) 1048575 (⟨110479, 384, by decide⟩ : Q) p310s194_3 = true := ps_chunks_cons p310c194_3 p310u194_4
theorem p310u194_2 : psChunks p310D p310G p310Y p310k194 (⟨109903, 384, by decide⟩ : Q) 1048575 (⟨110287, 384, by decide⟩ : Q) p310s194_2 = true := ps_chunks_cons p310c194_2 p310u194_3
theorem p310u194_1 : psChunks p310D p310G p310Y p310k194 (⟨109903, 384, by decide⟩ : Q) 1048575 (⟨110095, 384, by decide⟩ : Q) p310s194_1 = true := ps_chunks_cons p310c194_1 p310u194_2
theorem p310u194_0 : psChunks p310D p310G p310Y p310k194 (⟨109903, 384, by decide⟩ : Q) 1048575 (⟨109903, 384, by decide⟩ : Q) p310s194_0 = true := ps_chunks_cons p310c194_0 p310u194_1
theorem p310v194 : psChkB p310D p310G p310Y 1048575 (⟨109903, 384, by decide⟩ : Q) p310k194 = true := ps_chkB_mk p310o194 p310u194_0

theorem p310u195_4 : psChunks p310D p310G p310Y p310k195 (⟨110543, 384, by decide⟩ : Q) 1048575 (⟨37061, 128, by decide⟩ : Q) p310s195_4 = true := rfl
theorem p310u195_3 : psChunks p310D p310G p310Y p310k195 (⟨110543, 384, by decide⟩ : Q) 1048575 (⟨111119, 384, by decide⟩ : Q) p310s195_3 = true := ps_chunks_cons p310c195_3 p310u195_4
theorem p310u195_2 : psChunks p310D p310G p310Y p310k195 (⟨110543, 384, by decide⟩ : Q) 1048575 (⟨110927, 384, by decide⟩ : Q) p310s195_2 = true := ps_chunks_cons p310c195_2 p310u195_3
theorem p310u195_1 : psChunks p310D p310G p310Y p310k195 (⟨110543, 384, by decide⟩ : Q) 1048575 (⟨110735, 384, by decide⟩ : Q) p310s195_1 = true := ps_chunks_cons p310c195_1 p310u195_2
theorem p310u195_0 : psChunks p310D p310G p310Y p310k195 (⟨110543, 384, by decide⟩ : Q) 1048575 (⟨110543, 384, by decide⟩ : Q) p310s195_0 = true := ps_chunks_cons p310c195_0 p310u195_1
theorem p310v195 : psChkB p310D p310G p310Y 1048575 (⟨110543, 384, by decide⟩ : Q) p310k195 = true := ps_chkB_mk p310o195 p310u195_0

theorem p310u196_4 : psChunks p310D p310G p310Y p310k196 (⟨37061, 128, by decide⟩ : Q) 1048575 (⟨111823, 384, by decide⟩ : Q) p310s196_4 = true := rfl
theorem p310u196_3 : psChunks p310D p310G p310Y p310k196 (⟨37061, 128, by decide⟩ : Q) 1048575 (⟨37253, 128, by decide⟩ : Q) p310s196_3 = true := ps_chunks_cons p310c196_3 p310u196_4
theorem p310u196_2 : psChunks p310D p310G p310Y p310k196 (⟨37061, 128, by decide⟩ : Q) 1048575 (⟨37189, 128, by decide⟩ : Q) p310s196_2 = true := ps_chunks_cons p310c196_2 p310u196_3
theorem p310u196_1 : psChunks p310D p310G p310Y p310k196 (⟨37061, 128, by decide⟩ : Q) 1048575 (⟨37125, 128, by decide⟩ : Q) p310s196_1 = true := ps_chunks_cons p310c196_1 p310u196_2
theorem p310u196_0 : psChunks p310D p310G p310Y p310k196 (⟨37061, 128, by decide⟩ : Q) 1048575 (⟨37061, 128, by decide⟩ : Q) p310s196_0 = true := ps_chunks_cons p310c196_0 p310u196_1
theorem p310v196 : psChkB p310D p310G p310Y 1048575 (⟨37061, 128, by decide⟩ : Q) p310k196 = true := ps_chkB_mk p310o196 p310u196_0

theorem p310u197_4 : psChunks p310D p310G p310Y p310k197 (⟨111823, 384, by decide⟩ : Q) 1048575 (⟨112463, 384, by decide⟩ : Q) p310s197_4 = true := rfl
theorem p310u197_3 : psChunks p310D p310G p310Y p310k197 (⟨111823, 384, by decide⟩ : Q) 1048575 (⟨112399, 384, by decide⟩ : Q) p310s197_3 = true := ps_chunks_cons p310c197_3 p310u197_4
theorem p310u197_2 : psChunks p310D p310G p310Y p310k197 (⟨111823, 384, by decide⟩ : Q) 1048575 (⟨112207, 384, by decide⟩ : Q) p310s197_2 = true := ps_chunks_cons p310c197_2 p310u197_3
theorem p310u197_1 : psChunks p310D p310G p310Y p310k197 (⟨111823, 384, by decide⟩ : Q) 1048575 (⟨112015, 384, by decide⟩ : Q) p310s197_1 = true := ps_chunks_cons p310c197_1 p310u197_2
theorem p310u197_0 : psChunks p310D p310G p310Y p310k197 (⟨111823, 384, by decide⟩ : Q) 1048575 (⟨111823, 384, by decide⟩ : Q) p310s197_0 = true := ps_chunks_cons p310c197_0 p310u197_1
theorem p310v197 : psChkB p310D p310G p310Y 1048575 (⟨111823, 384, by decide⟩ : Q) p310k197 = true := ps_chkB_mk p310o197 p310u197_0

theorem p310u198_4 : psChunks p310D p310G p310Y p310k198 (⟨112463, 384, by decide⟩ : Q) 1048575 (⟨37701, 128, by decide⟩ : Q) p310s198_4 = true := rfl
theorem p310u198_3 : psChunks p310D p310G p310Y p310k198 (⟨112463, 384, by decide⟩ : Q) 1048575 (⟨113039, 384, by decide⟩ : Q) p310s198_3 = true := ps_chunks_cons p310c198_3 p310u198_4
theorem p310u198_2 : psChunks p310D p310G p310Y p310k198 (⟨112463, 384, by decide⟩ : Q) 1048575 (⟨112847, 384, by decide⟩ : Q) p310s198_2 = true := ps_chunks_cons p310c198_2 p310u198_3
theorem p310u198_1 : psChunks p310D p310G p310Y p310k198 (⟨112463, 384, by decide⟩ : Q) 1048575 (⟨112655, 384, by decide⟩ : Q) p310s198_1 = true := ps_chunks_cons p310c198_1 p310u198_2
theorem p310u198_0 : psChunks p310D p310G p310Y p310k198 (⟨112463, 384, by decide⟩ : Q) 1048575 (⟨112463, 384, by decide⟩ : Q) p310s198_0 = true := ps_chunks_cons p310c198_0 p310u198_1
theorem p310v198 : psChkB p310D p310G p310Y 1048575 (⟨112463, 384, by decide⟩ : Q) p310k198 = true := ps_chkB_mk p310o198 p310u198_0

theorem p310u199_4 : psChunks p310D p310G p310Y p310k199 (⟨37701, 128, by decide⟩ : Q) 1048575 (⟨113743, 384, by decide⟩ : Q) p310s199_4 = true := rfl
theorem p310u199_3 : psChunks p310D p310G p310Y p310k199 (⟨37701, 128, by decide⟩ : Q) 1048575 (⟨37893, 128, by decide⟩ : Q) p310s199_3 = true := ps_chunks_cons p310c199_3 p310u199_4
theorem p310u199_2 : psChunks p310D p310G p310Y p310k199 (⟨37701, 128, by decide⟩ : Q) 1048575 (⟨37829, 128, by decide⟩ : Q) p310s199_2 = true := ps_chunks_cons p310c199_2 p310u199_3
theorem p310u199_1 : psChunks p310D p310G p310Y p310k199 (⟨37701, 128, by decide⟩ : Q) 1048575 (⟨37765, 128, by decide⟩ : Q) p310s199_1 = true := ps_chunks_cons p310c199_1 p310u199_2
theorem p310u199_0 : psChunks p310D p310G p310Y p310k199 (⟨37701, 128, by decide⟩ : Q) 1048575 (⟨37701, 128, by decide⟩ : Q) p310s199_0 = true := ps_chunks_cons p310c199_0 p310u199_1
theorem p310v199 : psChkB p310D p310G p310Y 1048575 (⟨37701, 128, by decide⟩ : Q) p310k199 = true := ps_chkB_mk p310o199 p310u199_0

theorem p310u200_4 : psChunks p310D p310G p310Y p310k200 (⟨113743, 384, by decide⟩ : Q) 1048575 (⟨114383, 384, by decide⟩ : Q) p310s200_4 = true := rfl
theorem p310u200_3 : psChunks p310D p310G p310Y p310k200 (⟨113743, 384, by decide⟩ : Q) 1048575 (⟨114319, 384, by decide⟩ : Q) p310s200_3 = true := ps_chunks_cons p310c200_3 p310u200_4
theorem p310u200_2 : psChunks p310D p310G p310Y p310k200 (⟨113743, 384, by decide⟩ : Q) 1048575 (⟨114127, 384, by decide⟩ : Q) p310s200_2 = true := ps_chunks_cons p310c200_2 p310u200_3
theorem p310u200_1 : psChunks p310D p310G p310Y p310k200 (⟨113743, 384, by decide⟩ : Q) 1048575 (⟨113935, 384, by decide⟩ : Q) p310s200_1 = true := ps_chunks_cons p310c200_1 p310u200_2
theorem p310u200_0 : psChunks p310D p310G p310Y p310k200 (⟨113743, 384, by decide⟩ : Q) 1048575 (⟨113743, 384, by decide⟩ : Q) p310s200_0 = true := ps_chunks_cons p310c200_0 p310u200_1
theorem p310v200 : psChkB p310D p310G p310Y 1048575 (⟨113743, 384, by decide⟩ : Q) p310k200 = true := ps_chkB_mk p310o200 p310u200_0

theorem p310u201_4 : psChunks p310D p310G p310Y p310k201 (⟨114383, 384, by decide⟩ : Q) 1048575 (⟨38341, 128, by decide⟩ : Q) p310s201_4 = true := rfl
theorem p310u201_3 : psChunks p310D p310G p310Y p310k201 (⟨114383, 384, by decide⟩ : Q) 1048575 (⟨114959, 384, by decide⟩ : Q) p310s201_3 = true := ps_chunks_cons p310c201_3 p310u201_4
theorem p310u201_2 : psChunks p310D p310G p310Y p310k201 (⟨114383, 384, by decide⟩ : Q) 1048575 (⟨114767, 384, by decide⟩ : Q) p310s201_2 = true := ps_chunks_cons p310c201_2 p310u201_3
theorem p310u201_1 : psChunks p310D p310G p310Y p310k201 (⟨114383, 384, by decide⟩ : Q) 1048575 (⟨114575, 384, by decide⟩ : Q) p310s201_1 = true := ps_chunks_cons p310c201_1 p310u201_2
theorem p310u201_0 : psChunks p310D p310G p310Y p310k201 (⟨114383, 384, by decide⟩ : Q) 1048575 (⟨114383, 384, by decide⟩ : Q) p310s201_0 = true := ps_chunks_cons p310c201_0 p310u201_1
theorem p310v201 : psChkB p310D p310G p310Y 1048575 (⟨114383, 384, by decide⟩ : Q) p310k201 = true := ps_chkB_mk p310o201 p310u201_0

theorem p310u202_4 : psChunks p310D p310G p310Y p310k202 (⟨38341, 128, by decide⟩ : Q) 1048575 (⟨115663, 384, by decide⟩ : Q) p310s202_4 = true := rfl
theorem p310u202_3 : psChunks p310D p310G p310Y p310k202 (⟨38341, 128, by decide⟩ : Q) 1048575 (⟨38533, 128, by decide⟩ : Q) p310s202_3 = true := ps_chunks_cons p310c202_3 p310u202_4
theorem p310u202_2 : psChunks p310D p310G p310Y p310k202 (⟨38341, 128, by decide⟩ : Q) 1048575 (⟨38469, 128, by decide⟩ : Q) p310s202_2 = true := ps_chunks_cons p310c202_2 p310u202_3
theorem p310u202_1 : psChunks p310D p310G p310Y p310k202 (⟨38341, 128, by decide⟩ : Q) 1048575 (⟨38405, 128, by decide⟩ : Q) p310s202_1 = true := ps_chunks_cons p310c202_1 p310u202_2
theorem p310u202_0 : psChunks p310D p310G p310Y p310k202 (⟨38341, 128, by decide⟩ : Q) 1048575 (⟨38341, 128, by decide⟩ : Q) p310s202_0 = true := ps_chunks_cons p310c202_0 p310u202_1
theorem p310v202 : psChkB p310D p310G p310Y 1048575 (⟨38341, 128, by decide⟩ : Q) p310k202 = true := ps_chkB_mk p310o202 p310u202_0

theorem p310u203_4 : psChunks p310D p310G p310Y p310k203 (⟨115663, 384, by decide⟩ : Q) 1048575 (⟨116303, 384, by decide⟩ : Q) p310s203_4 = true := rfl
theorem p310u203_3 : psChunks p310D p310G p310Y p310k203 (⟨115663, 384, by decide⟩ : Q) 1048575 (⟨116239, 384, by decide⟩ : Q) p310s203_3 = true := ps_chunks_cons p310c203_3 p310u203_4
theorem p310u203_2 : psChunks p310D p310G p310Y p310k203 (⟨115663, 384, by decide⟩ : Q) 1048575 (⟨116047, 384, by decide⟩ : Q) p310s203_2 = true := ps_chunks_cons p310c203_2 p310u203_3
theorem p310u203_1 : psChunks p310D p310G p310Y p310k203 (⟨115663, 384, by decide⟩ : Q) 1048575 (⟨115855, 384, by decide⟩ : Q) p310s203_1 = true := ps_chunks_cons p310c203_1 p310u203_2
theorem p310u203_0 : psChunks p310D p310G p310Y p310k203 (⟨115663, 384, by decide⟩ : Q) 1048575 (⟨115663, 384, by decide⟩ : Q) p310s203_0 = true := ps_chunks_cons p310c203_0 p310u203_1
theorem p310v203 : psChkB p310D p310G p310Y 1048575 (⟨115663, 384, by decide⟩ : Q) p310k203 = true := ps_chkB_mk p310o203 p310u203_0

theorem p310u204_4 : psChunks p310D p310G p310Y p310k204 (⟨116303, 384, by decide⟩ : Q) 1048575 (⟨38981, 128, by decide⟩ : Q) p310s204_4 = true := rfl
theorem p310u204_3 : psChunks p310D p310G p310Y p310k204 (⟨116303, 384, by decide⟩ : Q) 1048575 (⟨116879, 384, by decide⟩ : Q) p310s204_3 = true := ps_chunks_cons p310c204_3 p310u204_4
theorem p310u204_2 : psChunks p310D p310G p310Y p310k204 (⟨116303, 384, by decide⟩ : Q) 1048575 (⟨116687, 384, by decide⟩ : Q) p310s204_2 = true := ps_chunks_cons p310c204_2 p310u204_3
theorem p310u204_1 : psChunks p310D p310G p310Y p310k204 (⟨116303, 384, by decide⟩ : Q) 1048575 (⟨116495, 384, by decide⟩ : Q) p310s204_1 = true := ps_chunks_cons p310c204_1 p310u204_2
theorem p310u204_0 : psChunks p310D p310G p310Y p310k204 (⟨116303, 384, by decide⟩ : Q) 1048575 (⟨116303, 384, by decide⟩ : Q) p310s204_0 = true := ps_chunks_cons p310c204_0 p310u204_1
theorem p310v204 : psChkB p310D p310G p310Y 1048575 (⟨116303, 384, by decide⟩ : Q) p310k204 = true := ps_chkB_mk p310o204 p310u204_0

theorem p310u205_4 : psChunks p310D p310G p310Y p310k205 (⟨38981, 128, by decide⟩ : Q) 1048575 (⟨117583, 384, by decide⟩ : Q) p310s205_4 = true := rfl
theorem p310u205_3 : psChunks p310D p310G p310Y p310k205 (⟨38981, 128, by decide⟩ : Q) 1048575 (⟨39173, 128, by decide⟩ : Q) p310s205_3 = true := ps_chunks_cons p310c205_3 p310u205_4
theorem p310u205_2 : psChunks p310D p310G p310Y p310k205 (⟨38981, 128, by decide⟩ : Q) 1048575 (⟨39109, 128, by decide⟩ : Q) p310s205_2 = true := ps_chunks_cons p310c205_2 p310u205_3
theorem p310u205_1 : psChunks p310D p310G p310Y p310k205 (⟨38981, 128, by decide⟩ : Q) 1048575 (⟨39045, 128, by decide⟩ : Q) p310s205_1 = true := ps_chunks_cons p310c205_1 p310u205_2
theorem p310u205_0 : psChunks p310D p310G p310Y p310k205 (⟨38981, 128, by decide⟩ : Q) 1048575 (⟨38981, 128, by decide⟩ : Q) p310s205_0 = true := ps_chunks_cons p310c205_0 p310u205_1
theorem p310v205 : psChkB p310D p310G p310Y 1048575 (⟨38981, 128, by decide⟩ : Q) p310k205 = true := ps_chkB_mk p310o205 p310u205_0

theorem p310u206_4 : psChunks p310D p310G p310Y p310k206 (⟨117583, 384, by decide⟩ : Q) 1048575 (⟨118223, 384, by decide⟩ : Q) p310s206_4 = true := rfl
theorem p310u206_3 : psChunks p310D p310G p310Y p310k206 (⟨117583, 384, by decide⟩ : Q) 1048575 (⟨118159, 384, by decide⟩ : Q) p310s206_3 = true := ps_chunks_cons p310c206_3 p310u206_4
theorem p310u206_2 : psChunks p310D p310G p310Y p310k206 (⟨117583, 384, by decide⟩ : Q) 1048575 (⟨117967, 384, by decide⟩ : Q) p310s206_2 = true := ps_chunks_cons p310c206_2 p310u206_3
theorem p310u206_1 : psChunks p310D p310G p310Y p310k206 (⟨117583, 384, by decide⟩ : Q) 1048575 (⟨117775, 384, by decide⟩ : Q) p310s206_1 = true := ps_chunks_cons p310c206_1 p310u206_2
theorem p310u206_0 : psChunks p310D p310G p310Y p310k206 (⟨117583, 384, by decide⟩ : Q) 1048575 (⟨117583, 384, by decide⟩ : Q) p310s206_0 = true := ps_chunks_cons p310c206_0 p310u206_1
theorem p310v206 : psChkB p310D p310G p310Y 1048575 (⟨117583, 384, by decide⟩ : Q) p310k206 = true := ps_chkB_mk p310o206 p310u206_0

theorem p310u207_4 : psChunks p310D p310G p310Y p310k207 (⟨118223, 384, by decide⟩ : Q) 1048575 (⟨39621, 128, by decide⟩ : Q) p310s207_4 = true := rfl
theorem p310u207_3 : psChunks p310D p310G p310Y p310k207 (⟨118223, 384, by decide⟩ : Q) 1048575 (⟨118799, 384, by decide⟩ : Q) p310s207_3 = true := ps_chunks_cons p310c207_3 p310u207_4
theorem p310u207_2 : psChunks p310D p310G p310Y p310k207 (⟨118223, 384, by decide⟩ : Q) 1048575 (⟨118607, 384, by decide⟩ : Q) p310s207_2 = true := ps_chunks_cons p310c207_2 p310u207_3
theorem p310u207_1 : psChunks p310D p310G p310Y p310k207 (⟨118223, 384, by decide⟩ : Q) 1048575 (⟨118415, 384, by decide⟩ : Q) p310s207_1 = true := ps_chunks_cons p310c207_1 p310u207_2
theorem p310u207_0 : psChunks p310D p310G p310Y p310k207 (⟨118223, 384, by decide⟩ : Q) 1048575 (⟨118223, 384, by decide⟩ : Q) p310s207_0 = true := ps_chunks_cons p310c207_0 p310u207_1
theorem p310v207 : psChkB p310D p310G p310Y 1048575 (⟨118223, 384, by decide⟩ : Q) p310k207 = true := ps_chkB_mk p310o207 p310u207_0

theorem p310u208_4 : psChunks p310D p310G p310Y p310k208 (⟨39621, 128, by decide⟩ : Q) 1048575 (⟨119503, 384, by decide⟩ : Q) p310s208_4 = true := rfl
theorem p310u208_3 : psChunks p310D p310G p310Y p310k208 (⟨39621, 128, by decide⟩ : Q) 1048575 (⟨39813, 128, by decide⟩ : Q) p310s208_3 = true := ps_chunks_cons p310c208_3 p310u208_4
theorem p310u208_2 : psChunks p310D p310G p310Y p310k208 (⟨39621, 128, by decide⟩ : Q) 1048575 (⟨39749, 128, by decide⟩ : Q) p310s208_2 = true := ps_chunks_cons p310c208_2 p310u208_3
theorem p310u208_1 : psChunks p310D p310G p310Y p310k208 (⟨39621, 128, by decide⟩ : Q) 1048575 (⟨39685, 128, by decide⟩ : Q) p310s208_1 = true := ps_chunks_cons p310c208_1 p310u208_2
theorem p310u208_0 : psChunks p310D p310G p310Y p310k208 (⟨39621, 128, by decide⟩ : Q) 1048575 (⟨39621, 128, by decide⟩ : Q) p310s208_0 = true := ps_chunks_cons p310c208_0 p310u208_1
theorem p310v208 : psChkB p310D p310G p310Y 1048575 (⟨39621, 128, by decide⟩ : Q) p310k208 = true := ps_chkB_mk p310o208 p310u208_0

theorem p310u209_4 : psChunks p310D p310G p310Y p310k209 (⟨119503, 384, by decide⟩ : Q) 1048575 (⟨120143, 384, by decide⟩ : Q) p310s209_4 = true := rfl
theorem p310u209_3 : psChunks p310D p310G p310Y p310k209 (⟨119503, 384, by decide⟩ : Q) 1048575 (⟨120079, 384, by decide⟩ : Q) p310s209_3 = true := ps_chunks_cons p310c209_3 p310u209_4
theorem p310u209_2 : psChunks p310D p310G p310Y p310k209 (⟨119503, 384, by decide⟩ : Q) 1048575 (⟨119887, 384, by decide⟩ : Q) p310s209_2 = true := ps_chunks_cons p310c209_2 p310u209_3
theorem p310u209_1 : psChunks p310D p310G p310Y p310k209 (⟨119503, 384, by decide⟩ : Q) 1048575 (⟨119695, 384, by decide⟩ : Q) p310s209_1 = true := ps_chunks_cons p310c209_1 p310u209_2
theorem p310u209_0 : psChunks p310D p310G p310Y p310k209 (⟨119503, 384, by decide⟩ : Q) 1048575 (⟨119503, 384, by decide⟩ : Q) p310s209_0 = true := ps_chunks_cons p310c209_0 p310u209_1
theorem p310v209 : psChkB p310D p310G p310Y 1048575 (⟨119503, 384, by decide⟩ : Q) p310k209 = true := ps_chkB_mk p310o209 p310u209_0

theorem p310u210_4 : psChunks p310D p310G p310Y p310k210 (⟨120143, 384, by decide⟩ : Q) 1048575 (⟨40261, 128, by decide⟩ : Q) p310s210_4 = true := rfl
theorem p310u210_3 : psChunks p310D p310G p310Y p310k210 (⟨120143, 384, by decide⟩ : Q) 1048575 (⟨120719, 384, by decide⟩ : Q) p310s210_3 = true := ps_chunks_cons p310c210_3 p310u210_4
theorem p310u210_2 : psChunks p310D p310G p310Y p310k210 (⟨120143, 384, by decide⟩ : Q) 1048575 (⟨120527, 384, by decide⟩ : Q) p310s210_2 = true := ps_chunks_cons p310c210_2 p310u210_3
theorem p310u210_1 : psChunks p310D p310G p310Y p310k210 (⟨120143, 384, by decide⟩ : Q) 1048575 (⟨120335, 384, by decide⟩ : Q) p310s210_1 = true := ps_chunks_cons p310c210_1 p310u210_2
theorem p310u210_0 : psChunks p310D p310G p310Y p310k210 (⟨120143, 384, by decide⟩ : Q) 1048575 (⟨120143, 384, by decide⟩ : Q) p310s210_0 = true := ps_chunks_cons p310c210_0 p310u210_1
theorem p310v210 : psChkB p310D p310G p310Y 1048575 (⟨120143, 384, by decide⟩ : Q) p310k210 = true := ps_chkB_mk p310o210 p310u210_0

theorem p310u211_4 : psChunks p310D p310G p310Y p310k211 (⟨40261, 128, by decide⟩ : Q) 1048575 (⟨121423, 384, by decide⟩ : Q) p310s211_4 = true := rfl
theorem p310u211_3 : psChunks p310D p310G p310Y p310k211 (⟨40261, 128, by decide⟩ : Q) 1048575 (⟨40453, 128, by decide⟩ : Q) p310s211_3 = true := ps_chunks_cons p310c211_3 p310u211_4
theorem p310u211_2 : psChunks p310D p310G p310Y p310k211 (⟨40261, 128, by decide⟩ : Q) 1048575 (⟨40389, 128, by decide⟩ : Q) p310s211_2 = true := ps_chunks_cons p310c211_2 p310u211_3
theorem p310u211_1 : psChunks p310D p310G p310Y p310k211 (⟨40261, 128, by decide⟩ : Q) 1048575 (⟨40325, 128, by decide⟩ : Q) p310s211_1 = true := ps_chunks_cons p310c211_1 p310u211_2
theorem p310u211_0 : psChunks p310D p310G p310Y p310k211 (⟨40261, 128, by decide⟩ : Q) 1048575 (⟨40261, 128, by decide⟩ : Q) p310s211_0 = true := ps_chunks_cons p310c211_0 p310u211_1
theorem p310v211 : psChkB p310D p310G p310Y 1048575 (⟨40261, 128, by decide⟩ : Q) p310k211 = true := ps_chkB_mk p310o211 p310u211_0

theorem p310u212_4 : psChunks p310D p310G p310Y p310k212 (⟨121423, 384, by decide⟩ : Q) 1048575 (⟨122063, 384, by decide⟩ : Q) p310s212_4 = true := rfl
theorem p310u212_3 : psChunks p310D p310G p310Y p310k212 (⟨121423, 384, by decide⟩ : Q) 1048575 (⟨121999, 384, by decide⟩ : Q) p310s212_3 = true := ps_chunks_cons p310c212_3 p310u212_4
theorem p310u212_2 : psChunks p310D p310G p310Y p310k212 (⟨121423, 384, by decide⟩ : Q) 1048575 (⟨121807, 384, by decide⟩ : Q) p310s212_2 = true := ps_chunks_cons p310c212_2 p310u212_3
theorem p310u212_1 : psChunks p310D p310G p310Y p310k212 (⟨121423, 384, by decide⟩ : Q) 1048575 (⟨121615, 384, by decide⟩ : Q) p310s212_1 = true := ps_chunks_cons p310c212_1 p310u212_2
theorem p310u212_0 : psChunks p310D p310G p310Y p310k212 (⟨121423, 384, by decide⟩ : Q) 1048575 (⟨121423, 384, by decide⟩ : Q) p310s212_0 = true := ps_chunks_cons p310c212_0 p310u212_1
theorem p310v212 : psChkB p310D p310G p310Y 1048575 (⟨121423, 384, by decide⟩ : Q) p310k212 = true := ps_chkB_mk p310o212 p310u212_0

theorem p310u213_4 : psChunks p310D p310G p310Y p310k213 (⟨122063, 384, by decide⟩ : Q) 1048575 (⟨40901, 128, by decide⟩ : Q) p310s213_4 = true := rfl
theorem p310u213_3 : psChunks p310D p310G p310Y p310k213 (⟨122063, 384, by decide⟩ : Q) 1048575 (⟨122639, 384, by decide⟩ : Q) p310s213_3 = true := ps_chunks_cons p310c213_3 p310u213_4
theorem p310u213_2 : psChunks p310D p310G p310Y p310k213 (⟨122063, 384, by decide⟩ : Q) 1048575 (⟨122447, 384, by decide⟩ : Q) p310s213_2 = true := ps_chunks_cons p310c213_2 p310u213_3
theorem p310u213_1 : psChunks p310D p310G p310Y p310k213 (⟨122063, 384, by decide⟩ : Q) 1048575 (⟨122255, 384, by decide⟩ : Q) p310s213_1 = true := ps_chunks_cons p310c213_1 p310u213_2
theorem p310u213_0 : psChunks p310D p310G p310Y p310k213 (⟨122063, 384, by decide⟩ : Q) 1048575 (⟨122063, 384, by decide⟩ : Q) p310s213_0 = true := ps_chunks_cons p310c213_0 p310u213_1
theorem p310v213 : psChkB p310D p310G p310Y 1048575 (⟨122063, 384, by decide⟩ : Q) p310k213 = true := ps_chkB_mk p310o213 p310u213_0

theorem p310u214_4 : psChunks p310D p310G p310Y p310k214 (⟨40901, 128, by decide⟩ : Q) 1048575 (⟨123343, 384, by decide⟩ : Q) p310s214_4 = true := rfl
theorem p310u214_3 : psChunks p310D p310G p310Y p310k214 (⟨40901, 128, by decide⟩ : Q) 1048575 (⟨41093, 128, by decide⟩ : Q) p310s214_3 = true := ps_chunks_cons p310c214_3 p310u214_4
theorem p310u214_2 : psChunks p310D p310G p310Y p310k214 (⟨40901, 128, by decide⟩ : Q) 1048575 (⟨41029, 128, by decide⟩ : Q) p310s214_2 = true := ps_chunks_cons p310c214_2 p310u214_3
theorem p310u214_1 : psChunks p310D p310G p310Y p310k214 (⟨40901, 128, by decide⟩ : Q) 1048575 (⟨40965, 128, by decide⟩ : Q) p310s214_1 = true := ps_chunks_cons p310c214_1 p310u214_2
theorem p310u214_0 : psChunks p310D p310G p310Y p310k214 (⟨40901, 128, by decide⟩ : Q) 1048575 (⟨40901, 128, by decide⟩ : Q) p310s214_0 = true := ps_chunks_cons p310c214_0 p310u214_1
theorem p310v214 : psChkB p310D p310G p310Y 1048575 (⟨40901, 128, by decide⟩ : Q) p310k214 = true := ps_chkB_mk p310o214 p310u214_0

theorem p310u215_4 : psChunks p310D p310G p310Y p310k215 (⟨123343, 384, by decide⟩ : Q) 1048575 (⟨123983, 384, by decide⟩ : Q) p310s215_4 = true := rfl
theorem p310u215_3 : psChunks p310D p310G p310Y p310k215 (⟨123343, 384, by decide⟩ : Q) 1048575 (⟨123919, 384, by decide⟩ : Q) p310s215_3 = true := ps_chunks_cons p310c215_3 p310u215_4
theorem p310u215_2 : psChunks p310D p310G p310Y p310k215 (⟨123343, 384, by decide⟩ : Q) 1048575 (⟨123727, 384, by decide⟩ : Q) p310s215_2 = true := ps_chunks_cons p310c215_2 p310u215_3
theorem p310u215_1 : psChunks p310D p310G p310Y p310k215 (⟨123343, 384, by decide⟩ : Q) 1048575 (⟨123535, 384, by decide⟩ : Q) p310s215_1 = true := ps_chunks_cons p310c215_1 p310u215_2
theorem p310u215_0 : psChunks p310D p310G p310Y p310k215 (⟨123343, 384, by decide⟩ : Q) 1048575 (⟨123343, 384, by decide⟩ : Q) p310s215_0 = true := ps_chunks_cons p310c215_0 p310u215_1
theorem p310v215 : psChkB p310D p310G p310Y 1048575 (⟨123343, 384, by decide⟩ : Q) p310k215 = true := ps_chkB_mk p310o215 p310u215_0

theorem p310u216_4 : psChunks p310D p310G p310Y p310k216 (⟨123983, 384, by decide⟩ : Q) 1048575 (⟨41541, 128, by decide⟩ : Q) p310s216_4 = true := rfl
theorem p310u216_3 : psChunks p310D p310G p310Y p310k216 (⟨123983, 384, by decide⟩ : Q) 1048575 (⟨124559, 384, by decide⟩ : Q) p310s216_3 = true := ps_chunks_cons p310c216_3 p310u216_4
theorem p310u216_2 : psChunks p310D p310G p310Y p310k216 (⟨123983, 384, by decide⟩ : Q) 1048575 (⟨124367, 384, by decide⟩ : Q) p310s216_2 = true := ps_chunks_cons p310c216_2 p310u216_3
theorem p310u216_1 : psChunks p310D p310G p310Y p310k216 (⟨123983, 384, by decide⟩ : Q) 1048575 (⟨124175, 384, by decide⟩ : Q) p310s216_1 = true := ps_chunks_cons p310c216_1 p310u216_2
theorem p310u216_0 : psChunks p310D p310G p310Y p310k216 (⟨123983, 384, by decide⟩ : Q) 1048575 (⟨123983, 384, by decide⟩ : Q) p310s216_0 = true := ps_chunks_cons p310c216_0 p310u216_1
theorem p310v216 : psChkB p310D p310G p310Y 1048575 (⟨123983, 384, by decide⟩ : Q) p310k216 = true := ps_chkB_mk p310o216 p310u216_0

theorem p310u217_4 : psChunks p310D p310G p310Y p310k217 (⟨41541, 128, by decide⟩ : Q) 1048575 (⟨125263, 384, by decide⟩ : Q) p310s217_4 = true := rfl
theorem p310u217_3 : psChunks p310D p310G p310Y p310k217 (⟨41541, 128, by decide⟩ : Q) 1048575 (⟨41733, 128, by decide⟩ : Q) p310s217_3 = true := ps_chunks_cons p310c217_3 p310u217_4
theorem p310u217_2 : psChunks p310D p310G p310Y p310k217 (⟨41541, 128, by decide⟩ : Q) 1048575 (⟨41669, 128, by decide⟩ : Q) p310s217_2 = true := ps_chunks_cons p310c217_2 p310u217_3
theorem p310u217_1 : psChunks p310D p310G p310Y p310k217 (⟨41541, 128, by decide⟩ : Q) 1048575 (⟨41605, 128, by decide⟩ : Q) p310s217_1 = true := ps_chunks_cons p310c217_1 p310u217_2
theorem p310u217_0 : psChunks p310D p310G p310Y p310k217 (⟨41541, 128, by decide⟩ : Q) 1048575 (⟨41541, 128, by decide⟩ : Q) p310s217_0 = true := ps_chunks_cons p310c217_0 p310u217_1
theorem p310v217 : psChkB p310D p310G p310Y 1048575 (⟨41541, 128, by decide⟩ : Q) p310k217 = true := ps_chkB_mk p310o217 p310u217_0

theorem p310u218_4 : psChunks p310D p310G p310Y p310k218 (⟨125263, 384, by decide⟩ : Q) 1048575 (⟨125903, 384, by decide⟩ : Q) p310s218_4 = true := rfl
theorem p310u218_3 : psChunks p310D p310G p310Y p310k218 (⟨125263, 384, by decide⟩ : Q) 1048575 (⟨125839, 384, by decide⟩ : Q) p310s218_3 = true := ps_chunks_cons p310c218_3 p310u218_4
theorem p310u218_2 : psChunks p310D p310G p310Y p310k218 (⟨125263, 384, by decide⟩ : Q) 1048575 (⟨125647, 384, by decide⟩ : Q) p310s218_2 = true := ps_chunks_cons p310c218_2 p310u218_3
theorem p310u218_1 : psChunks p310D p310G p310Y p310k218 (⟨125263, 384, by decide⟩ : Q) 1048575 (⟨125455, 384, by decide⟩ : Q) p310s218_1 = true := ps_chunks_cons p310c218_1 p310u218_2
theorem p310u218_0 : psChunks p310D p310G p310Y p310k218 (⟨125263, 384, by decide⟩ : Q) 1048575 (⟨125263, 384, by decide⟩ : Q) p310s218_0 = true := ps_chunks_cons p310c218_0 p310u218_1
theorem p310v218 : psChkB p310D p310G p310Y 1048575 (⟨125263, 384, by decide⟩ : Q) p310k218 = true := ps_chkB_mk p310o218 p310u218_0

theorem p310u219_4 : psChunks p310D p310G p310Y p310k219 (⟨125903, 384, by decide⟩ : Q) 1048575 (⟨42181, 128, by decide⟩ : Q) p310s219_4 = true := rfl
theorem p310u219_3 : psChunks p310D p310G p310Y p310k219 (⟨125903, 384, by decide⟩ : Q) 1048575 (⟨126479, 384, by decide⟩ : Q) p310s219_3 = true := ps_chunks_cons p310c219_3 p310u219_4
theorem p310u219_2 : psChunks p310D p310G p310Y p310k219 (⟨125903, 384, by decide⟩ : Q) 1048575 (⟨126287, 384, by decide⟩ : Q) p310s219_2 = true := ps_chunks_cons p310c219_2 p310u219_3
theorem p310u219_1 : psChunks p310D p310G p310Y p310k219 (⟨125903, 384, by decide⟩ : Q) 1048575 (⟨126095, 384, by decide⟩ : Q) p310s219_1 = true := ps_chunks_cons p310c219_1 p310u219_2
theorem p310u219_0 : psChunks p310D p310G p310Y p310k219 (⟨125903, 384, by decide⟩ : Q) 1048575 (⟨125903, 384, by decide⟩ : Q) p310s219_0 = true := ps_chunks_cons p310c219_0 p310u219_1
theorem p310v219 : psChkB p310D p310G p310Y 1048575 (⟨125903, 384, by decide⟩ : Q) p310k219 = true := ps_chkB_mk p310o219 p310u219_0

theorem p310u220_4 : psChunks p310D p310G p310Y p310k220 (⟨42181, 128, by decide⟩ : Q) 1048575 (⟨127183, 384, by decide⟩ : Q) p310s220_4 = true := rfl
theorem p310u220_3 : psChunks p310D p310G p310Y p310k220 (⟨42181, 128, by decide⟩ : Q) 1048575 (⟨42373, 128, by decide⟩ : Q) p310s220_3 = true := ps_chunks_cons p310c220_3 p310u220_4
theorem p310u220_2 : psChunks p310D p310G p310Y p310k220 (⟨42181, 128, by decide⟩ : Q) 1048575 (⟨42309, 128, by decide⟩ : Q) p310s220_2 = true := ps_chunks_cons p310c220_2 p310u220_3
theorem p310u220_1 : psChunks p310D p310G p310Y p310k220 (⟨42181, 128, by decide⟩ : Q) 1048575 (⟨42245, 128, by decide⟩ : Q) p310s220_1 = true := ps_chunks_cons p310c220_1 p310u220_2
theorem p310u220_0 : psChunks p310D p310G p310Y p310k220 (⟨42181, 128, by decide⟩ : Q) 1048575 (⟨42181, 128, by decide⟩ : Q) p310s220_0 = true := ps_chunks_cons p310c220_0 p310u220_1
theorem p310v220 : psChkB p310D p310G p310Y 1048575 (⟨42181, 128, by decide⟩ : Q) p310k220 = true := ps_chkB_mk p310o220 p310u220_0

theorem p310u221_4 : psChunks p310D p310G p310Y p310k221 (⟨127183, 384, by decide⟩ : Q) 1048575 (⟨127823, 384, by decide⟩ : Q) p310s221_4 = true := rfl
theorem p310u221_3 : psChunks p310D p310G p310Y p310k221 (⟨127183, 384, by decide⟩ : Q) 1048575 (⟨127759, 384, by decide⟩ : Q) p310s221_3 = true := ps_chunks_cons p310c221_3 p310u221_4
theorem p310u221_2 : psChunks p310D p310G p310Y p310k221 (⟨127183, 384, by decide⟩ : Q) 1048575 (⟨127567, 384, by decide⟩ : Q) p310s221_2 = true := ps_chunks_cons p310c221_2 p310u221_3
theorem p310u221_1 : psChunks p310D p310G p310Y p310k221 (⟨127183, 384, by decide⟩ : Q) 1048575 (⟨127375, 384, by decide⟩ : Q) p310s221_1 = true := ps_chunks_cons p310c221_1 p310u221_2
theorem p310u221_0 : psChunks p310D p310G p310Y p310k221 (⟨127183, 384, by decide⟩ : Q) 1048575 (⟨127183, 384, by decide⟩ : Q) p310s221_0 = true := ps_chunks_cons p310c221_0 p310u221_1
theorem p310v221 : psChkB p310D p310G p310Y 1048575 (⟨127183, 384, by decide⟩ : Q) p310k221 = true := ps_chkB_mk p310o221 p310u221_0

theorem p310u222_4 : psChunks p310D p310G p310Y p310k222 (⟨127823, 384, by decide⟩ : Q) 1048575 (⟨42821, 128, by decide⟩ : Q) p310s222_4 = true := rfl
theorem p310u222_3 : psChunks p310D p310G p310Y p310k222 (⟨127823, 384, by decide⟩ : Q) 1048575 (⟨128399, 384, by decide⟩ : Q) p310s222_3 = true := ps_chunks_cons p310c222_3 p310u222_4
theorem p310u222_2 : psChunks p310D p310G p310Y p310k222 (⟨127823, 384, by decide⟩ : Q) 1048575 (⟨128207, 384, by decide⟩ : Q) p310s222_2 = true := ps_chunks_cons p310c222_2 p310u222_3
theorem p310u222_1 : psChunks p310D p310G p310Y p310k222 (⟨127823, 384, by decide⟩ : Q) 1048575 (⟨128015, 384, by decide⟩ : Q) p310s222_1 = true := ps_chunks_cons p310c222_1 p310u222_2
theorem p310u222_0 : psChunks p310D p310G p310Y p310k222 (⟨127823, 384, by decide⟩ : Q) 1048575 (⟨127823, 384, by decide⟩ : Q) p310s222_0 = true := ps_chunks_cons p310c222_0 p310u222_1
theorem p310v222 : psChkB p310D p310G p310Y 1048575 (⟨127823, 384, by decide⟩ : Q) p310k222 = true := ps_chkB_mk p310o222 p310u222_0

theorem p310u223_4 : psChunks p310D p310G p310Y p310k223 (⟨42821, 128, by decide⟩ : Q) 1048575 (⟨129103, 384, by decide⟩ : Q) p310s223_4 = true := rfl
theorem p310u223_3 : psChunks p310D p310G p310Y p310k223 (⟨42821, 128, by decide⟩ : Q) 1048575 (⟨43013, 128, by decide⟩ : Q) p310s223_3 = true := ps_chunks_cons p310c223_3 p310u223_4
theorem p310u223_2 : psChunks p310D p310G p310Y p310k223 (⟨42821, 128, by decide⟩ : Q) 1048575 (⟨42949, 128, by decide⟩ : Q) p310s223_2 = true := ps_chunks_cons p310c223_2 p310u223_3
theorem p310u223_1 : psChunks p310D p310G p310Y p310k223 (⟨42821, 128, by decide⟩ : Q) 1048575 (⟨42885, 128, by decide⟩ : Q) p310s223_1 = true := ps_chunks_cons p310c223_1 p310u223_2
theorem p310u223_0 : psChunks p310D p310G p310Y p310k223 (⟨42821, 128, by decide⟩ : Q) 1048575 (⟨42821, 128, by decide⟩ : Q) p310s223_0 = true := ps_chunks_cons p310c223_0 p310u223_1
theorem p310v223 : psChkB p310D p310G p310Y 1048575 (⟨42821, 128, by decide⟩ : Q) p310k223 = true := ps_chkB_mk p310o223 p310u223_0

theorem p310u224_4 : psChunks p310D p310G p310Y p310k224 (⟨129103, 384, by decide⟩ : Q) 1048575 (⟨129743, 384, by decide⟩ : Q) p310s224_4 = true := rfl
theorem p310u224_3 : psChunks p310D p310G p310Y p310k224 (⟨129103, 384, by decide⟩ : Q) 1048575 (⟨129679, 384, by decide⟩ : Q) p310s224_3 = true := ps_chunks_cons p310c224_3 p310u224_4
theorem p310u224_2 : psChunks p310D p310G p310Y p310k224 (⟨129103, 384, by decide⟩ : Q) 1048575 (⟨129487, 384, by decide⟩ : Q) p310s224_2 = true := ps_chunks_cons p310c224_2 p310u224_3
theorem p310u224_1 : psChunks p310D p310G p310Y p310k224 (⟨129103, 384, by decide⟩ : Q) 1048575 (⟨129295, 384, by decide⟩ : Q) p310s224_1 = true := ps_chunks_cons p310c224_1 p310u224_2
theorem p310u224_0 : psChunks p310D p310G p310Y p310k224 (⟨129103, 384, by decide⟩ : Q) 1048575 (⟨129103, 384, by decide⟩ : Q) p310s224_0 = true := ps_chunks_cons p310c224_0 p310u224_1
theorem p310v224 : psChkB p310D p310G p310Y 1048575 (⟨129103, 384, by decide⟩ : Q) p310k224 = true := ps_chkB_mk p310o224 p310u224_0

theorem p310u225_4 : psChunks p310D p310G p310Y p310k225 (⟨129743, 384, by decide⟩ : Q) 1048575 (⟨43461, 128, by decide⟩ : Q) p310s225_4 = true := rfl
theorem p310u225_3 : psChunks p310D p310G p310Y p310k225 (⟨129743, 384, by decide⟩ : Q) 1048575 (⟨130319, 384, by decide⟩ : Q) p310s225_3 = true := ps_chunks_cons p310c225_3 p310u225_4
theorem p310u225_2 : psChunks p310D p310G p310Y p310k225 (⟨129743, 384, by decide⟩ : Q) 1048575 (⟨130127, 384, by decide⟩ : Q) p310s225_2 = true := ps_chunks_cons p310c225_2 p310u225_3
theorem p310u225_1 : psChunks p310D p310G p310Y p310k225 (⟨129743, 384, by decide⟩ : Q) 1048575 (⟨129935, 384, by decide⟩ : Q) p310s225_1 = true := ps_chunks_cons p310c225_1 p310u225_2
theorem p310u225_0 : psChunks p310D p310G p310Y p310k225 (⟨129743, 384, by decide⟩ : Q) 1048575 (⟨129743, 384, by decide⟩ : Q) p310s225_0 = true := ps_chunks_cons p310c225_0 p310u225_1
theorem p310v225 : psChkB p310D p310G p310Y 1048575 (⟨129743, 384, by decide⟩ : Q) p310k225 = true := ps_chkB_mk p310o225 p310u225_0

theorem p310u226_1 : psChunks p310D p310G p310Y p310k226 (⟨43461, 128, by decide⟩ : Q) 1048575 (⟨340, 1, by decide⟩ : Q) p310s226_1 = true := rfl
theorem p310u226_0 : psChunks p310D p310G p310Y p310k226 (⟨43461, 128, by decide⟩ : Q) 1048575 (⟨43461, 128, by decide⟩ : Q) p310s226_0 = true := ps_chunks_cons p310c226_0 p310u226_1
theorem p310v226 : psChkB p310D p310G p310Y 1048575 (⟨43461, 128, by decide⟩ : Q) p310k226 = true := ps_chkB_mk p310o226 p310u226_0

def p310S227 : List PsBlk := []
def p310S226 : List PsBlk := p310k226 :: p310S227
def p310S225 : List PsBlk := p310k225 :: p310S226
def p310S224 : List PsBlk := p310k224 :: p310S225
def p310S223 : List PsBlk := p310k223 :: p310S224
def p310S222 : List PsBlk := p310k222 :: p310S223
def p310S221 : List PsBlk := p310k221 :: p310S222
def p310S220 : List PsBlk := p310k220 :: p310S221
def p310S219 : List PsBlk := p310k219 :: p310S220
def p310S218 : List PsBlk := p310k218 :: p310S219
def p310S217 : List PsBlk := p310k217 :: p310S218
def p310S216 : List PsBlk := p310k216 :: p310S217
def p310S215 : List PsBlk := p310k215 :: p310S216
def p310S214 : List PsBlk := p310k214 :: p310S215
def p310S213 : List PsBlk := p310k213 :: p310S214
def p310S212 : List PsBlk := p310k212 :: p310S213
def p310S211 : List PsBlk := p310k211 :: p310S212
def p310S210 : List PsBlk := p310k210 :: p310S211
def p310S209 : List PsBlk := p310k209 :: p310S210
def p310S208 : List PsBlk := p310k208 :: p310S209
def p310S207 : List PsBlk := p310k207 :: p310S208
def p310S206 : List PsBlk := p310k206 :: p310S207
def p310S205 : List PsBlk := p310k205 :: p310S206
def p310S204 : List PsBlk := p310k204 :: p310S205
def p310S203 : List PsBlk := p310k203 :: p310S204
def p310S202 : List PsBlk := p310k202 :: p310S203
def p310S201 : List PsBlk := p310k201 :: p310S202
def p310S200 : List PsBlk := p310k200 :: p310S201
def p310S199 : List PsBlk := p310k199 :: p310S200
def p310S198 : List PsBlk := p310k198 :: p310S199
def p310S197 : List PsBlk := p310k197 :: p310S198
def p310S196 : List PsBlk := p310k196 :: p310S197
def p310S195 : List PsBlk := p310k195 :: p310S196
def p310S194 : List PsBlk := p310k194 :: p310S195
def p310S193 : List PsBlk := p310k193 :: p310S194
def p310S192 : List PsBlk := p310k192 :: p310S193
def p310S191 : List PsBlk := p310k191 :: p310S192
def p310S190 : List PsBlk := p310k190 :: p310S191
def p310S189 : List PsBlk := p310k189 :: p310S190
def p310S188 : List PsBlk := p310k188 :: p310S189
def p310S187 : List PsBlk := p310k187 :: p310S188
def p310S186 : List PsBlk := p310k186 :: p310S187
def p310S185 : List PsBlk := p310k185 :: p310S186
def p310S184 : List PsBlk := p310k184 :: p310S185
def p310S183 : List PsBlk := p310k183 :: p310S184
def p310S182 : List PsBlk := p310k182 :: p310S183
def p310S181 : List PsBlk := p310k181 :: p310S182
def p310S180 : List PsBlk := p310k180 :: p310S181
def p310S179 : List PsBlk := p310k179 :: p310S180
def p310S178 : List PsBlk := p310k178 :: p310S179
def p310S177 : List PsBlk := p310k177 :: p310S178
def p310S176 : List PsBlk := p310k176 :: p310S177
def p310S175 : List PsBlk := p310k175 :: p310S176
def p310S174 : List PsBlk := p310k174 :: p310S175
def p310S173 : List PsBlk := p310k173 :: p310S174
def p310S172 : List PsBlk := p310k172 :: p310S173
def p310S171 : List PsBlk := p310k171 :: p310S172
def p310S170 : List PsBlk := p310k170 :: p310S171
def p310S169 : List PsBlk := p310k169 :: p310S170
def p310S168 : List PsBlk := p310k168 :: p310S169
def p310S167 : List PsBlk := p310k167 :: p310S168
def p310S166 : List PsBlk := p310k166 :: p310S167
def p310S165 : List PsBlk := p310k165 :: p310S166
def p310S164 : List PsBlk := p310k164 :: p310S165
def p310S163 : List PsBlk := p310k163 :: p310S164
def p310S162 : List PsBlk := p310k162 :: p310S163
def p310S161 : List PsBlk := p310k161 :: p310S162
def p310S160 : List PsBlk := p310k160 :: p310S161
def p310S159 : List PsBlk := p310k159 :: p310S160
def p310S158 : List PsBlk := p310k158 :: p310S159
def p310S157 : List PsBlk := p310k157 :: p310S158
def p310S156 : List PsBlk := p310k156 :: p310S157
def p310S155 : List PsBlk := p310k155 :: p310S156
def p310S154 : List PsBlk := p310k154 :: p310S155
def p310S153 : List PsBlk := p310k153 :: p310S154
def p310S152 : List PsBlk := p310k152 :: p310S153
def p310S151 : List PsBlk := p310k151 :: p310S152
def p310S150 : List PsBlk := p310k150 :: p310S151
def p310S149 : List PsBlk := p310k149 :: p310S150
def p310S148 : List PsBlk := p310k148 :: p310S149
def p310S147 : List PsBlk := p310k147 :: p310S148
def p310S146 : List PsBlk := p310k146 :: p310S147
def p310S145 : List PsBlk := p310k145 :: p310S146
def p310S144 : List PsBlk := p310k144 :: p310S145
def p310S143 : List PsBlk := p310k143 :: p310S144
def p310S142 : List PsBlk := p310k142 :: p310S143
def p310S141 : List PsBlk := p310k141 :: p310S142
def p310S140 : List PsBlk := p310k140 :: p310S141
def p310S139 : List PsBlk := p310k139 :: p310S140
def p310S138 : List PsBlk := p310k138 :: p310S139
def p310S137 : List PsBlk := p310k137 :: p310S138
def p310S136 : List PsBlk := p310k136 :: p310S137
def p310S135 : List PsBlk := p310k135 :: p310S136
def p310S134 : List PsBlk := p310k134 :: p310S135
def p310S133 : List PsBlk := p310k133 :: p310S134
def p310S132 : List PsBlk := p310k132 :: p310S133
def p310S131 : List PsBlk := p310k131 :: p310S132
def p310S130 : List PsBlk := p310k130 :: p310S131
def p310S129 : List PsBlk := p310k129 :: p310S130
def p310S128 : List PsBlk := p310k128 :: p310S129
def p310S127 : List PsBlk := p310k127 :: p310S128
def p310S126 : List PsBlk := p310k126 :: p310S127
def p310S125 : List PsBlk := p310k125 :: p310S126
def p310S124 : List PsBlk := p310k124 :: p310S125
def p310S123 : List PsBlk := p310k123 :: p310S124
def p310S122 : List PsBlk := p310k122 :: p310S123
def p310S121 : List PsBlk := p310k121 :: p310S122
def p310S120 : List PsBlk := p310k120 :: p310S121
def p310S119 : List PsBlk := p310k119 :: p310S120
def p310S118 : List PsBlk := p310k118 :: p310S119
def p310S117 : List PsBlk := p310k117 :: p310S118
def p310S116 : List PsBlk := p310k116 :: p310S117
def p310S115 : List PsBlk := p310k115 :: p310S116
def p310S114 : List PsBlk := p310k114 :: p310S115
def p310S113 : List PsBlk := p310k113 :: p310S114
def p310S112 : List PsBlk := p310k112 :: p310S113
def p310S111 : List PsBlk := p310k111 :: p310S112
def p310S110 : List PsBlk := p310k110 :: p310S111
def p310S109 : List PsBlk := p310k109 :: p310S110
def p310S108 : List PsBlk := p310k108 :: p310S109
def p310S107 : List PsBlk := p310k107 :: p310S108
def p310S106 : List PsBlk := p310k106 :: p310S107
def p310S105 : List PsBlk := p310k105 :: p310S106
def p310S104 : List PsBlk := p310k104 :: p310S105
def p310S103 : List PsBlk := p310k103 :: p310S104
def p310S102 : List PsBlk := p310k102 :: p310S103
def p310S101 : List PsBlk := p310k101 :: p310S102
def p310S100 : List PsBlk := p310k100 :: p310S101
def p310S99 : List PsBlk := p310k99 :: p310S100
def p310S98 : List PsBlk := p310k98 :: p310S99
def p310S97 : List PsBlk := p310k97 :: p310S98
def p310S96 : List PsBlk := p310k96 :: p310S97
def p310S95 : List PsBlk := p310k95 :: p310S96
def p310S94 : List PsBlk := p310k94 :: p310S95
def p310S93 : List PsBlk := p310k93 :: p310S94
def p310S92 : List PsBlk := p310k92 :: p310S93
def p310S91 : List PsBlk := p310k91 :: p310S92
def p310S90 : List PsBlk := p310k90 :: p310S91
def p310S89 : List PsBlk := p310k89 :: p310S90
def p310S88 : List PsBlk := p310k88 :: p310S89
def p310S87 : List PsBlk := p310k87 :: p310S88
def p310S86 : List PsBlk := p310k86 :: p310S87
def p310S85 : List PsBlk := p310k85 :: p310S86
def p310S84 : List PsBlk := p310k84 :: p310S85
def p310S83 : List PsBlk := p310k83 :: p310S84
def p310S82 : List PsBlk := p310k82 :: p310S83
def p310S81 : List PsBlk := p310k81 :: p310S82
def p310S80 : List PsBlk := p310k80 :: p310S81
def p310S79 : List PsBlk := p310k79 :: p310S80
def p310S78 : List PsBlk := p310k78 :: p310S79
def p310S77 : List PsBlk := p310k77 :: p310S78
def p310S76 : List PsBlk := p310k76 :: p310S77
def p310S75 : List PsBlk := p310k75 :: p310S76
def p310S74 : List PsBlk := p310k74 :: p310S75
def p310S73 : List PsBlk := p310k73 :: p310S74
def p310S72 : List PsBlk := p310k72 :: p310S73
def p310S71 : List PsBlk := p310k71 :: p310S72
def p310S70 : List PsBlk := p310k70 :: p310S71
def p310S69 : List PsBlk := p310k69 :: p310S70
def p310S68 : List PsBlk := p310k68 :: p310S69
def p310S67 : List PsBlk := p310k67 :: p310S68
def p310S66 : List PsBlk := p310k66 :: p310S67
def p310S65 : List PsBlk := p310k65 :: p310S66
def p310S64 : List PsBlk := p310k64 :: p310S65
def p310S63 : List PsBlk := p310k63 :: p310S64
def p310S62 : List PsBlk := p310k62 :: p310S63
def p310S61 : List PsBlk := p310k61 :: p310S62
def p310S60 : List PsBlk := p310k60 :: p310S61
def p310S59 : List PsBlk := p310k59 :: p310S60
def p310S58 : List PsBlk := p310k58 :: p310S59
def p310S57 : List PsBlk := p310k57 :: p310S58
def p310S56 : List PsBlk := p310k56 :: p310S57
def p310S55 : List PsBlk := p310k55 :: p310S56
def p310S54 : List PsBlk := p310k54 :: p310S55
def p310S53 : List PsBlk := p310k53 :: p310S54
def p310S52 : List PsBlk := p310k52 :: p310S53
def p310S51 : List PsBlk := p310k51 :: p310S52
def p310S50 : List PsBlk := p310k50 :: p310S51
def p310S49 : List PsBlk := p310k49 :: p310S50
def p310S48 : List PsBlk := p310k48 :: p310S49
def p310S47 : List PsBlk := p310k47 :: p310S48
def p310S46 : List PsBlk := p310k46 :: p310S47
def p310S45 : List PsBlk := p310k45 :: p310S46
def p310S44 : List PsBlk := p310k44 :: p310S45
def p310S43 : List PsBlk := p310k43 :: p310S44
def p310S42 : List PsBlk := p310k42 :: p310S43
def p310S41 : List PsBlk := p310k41 :: p310S42
def p310S40 : List PsBlk := p310k40 :: p310S41
def p310S39 : List PsBlk := p310k39 :: p310S40
def p310S38 : List PsBlk := p310k38 :: p310S39
def p310S37 : List PsBlk := p310k37 :: p310S38
def p310S36 : List PsBlk := p310k36 :: p310S37
def p310S35 : List PsBlk := p310k35 :: p310S36
def p310S34 : List PsBlk := p310k34 :: p310S35
def p310S33 : List PsBlk := p310k33 :: p310S34
def p310S32 : List PsBlk := p310k32 :: p310S33
def p310S31 : List PsBlk := p310k31 :: p310S32
def p310S30 : List PsBlk := p310k30 :: p310S31
def p310S29 : List PsBlk := p310k29 :: p310S30
def p310S28 : List PsBlk := p310k28 :: p310S29
def p310S27 : List PsBlk := p310k27 :: p310S28
def p310S26 : List PsBlk := p310k26 :: p310S27
def p310S25 : List PsBlk := p310k25 :: p310S26
def p310S24 : List PsBlk := p310k24 :: p310S25
def p310S23 : List PsBlk := p310k23 :: p310S24
def p310S22 : List PsBlk := p310k22 :: p310S23
def p310S21 : List PsBlk := p310k21 :: p310S22
def p310S20 : List PsBlk := p310k20 :: p310S21
def p310S19 : List PsBlk := p310k19 :: p310S20
def p310S18 : List PsBlk := p310k18 :: p310S19
def p310S17 : List PsBlk := p310k17 :: p310S18
def p310S16 : List PsBlk := p310k16 :: p310S17
def p310S15 : List PsBlk := p310k15 :: p310S16
def p310S14 : List PsBlk := p310k14 :: p310S15
def p310S13 : List PsBlk := p310k13 :: p310S14
def p310S12 : List PsBlk := p310k12 :: p310S13
def p310S11 : List PsBlk := p310k11 :: p310S12
def p310S10 : List PsBlk := p310k10 :: p310S11
def p310S9 : List PsBlk := p310k9 :: p310S10
def p310S8 : List PsBlk := p310k8 :: p310S9
def p310S7 : List PsBlk := p310k7 :: p310S8
def p310S6 : List PsBlk := p310k6 :: p310S7
def p310S5 : List PsBlk := p310k5 :: p310S6
def p310S4 : List PsBlk := p310k4 :: p310S5
def p310S3 : List PsBlk := p310k3 :: p310S4
def p310S2 : List PsBlk := p310k2 :: p310S3
def p310S1 : List PsBlk := p310k1 :: p310S2
def p310S0 : List PsBlk := p310k0 :: p310S1

theorem p310h227 : psChkC p310D p310G p310Y 1048575 (⟨340, 1, by decide⟩ : Q) p310S227 = true := rfl
theorem p310h226 : psChkC p310D p310G p310Y 1048575 (⟨43461, 128, by decide⟩ : Q) p310S226 = true := ps_chkC_cons p310v226 p310h227
theorem p310h225 : psChkC p310D p310G p310Y 1048575 (⟨129743, 384, by decide⟩ : Q) p310S225 = true := ps_chkC_cons p310v225 p310h226
theorem p310h224 : psChkC p310D p310G p310Y 1048575 (⟨129103, 384, by decide⟩ : Q) p310S224 = true := ps_chkC_cons p310v224 p310h225
theorem p310h223 : psChkC p310D p310G p310Y 1048575 (⟨42821, 128, by decide⟩ : Q) p310S223 = true := ps_chkC_cons p310v223 p310h224
theorem p310h222 : psChkC p310D p310G p310Y 1048575 (⟨127823, 384, by decide⟩ : Q) p310S222 = true := ps_chkC_cons p310v222 p310h223
theorem p310h221 : psChkC p310D p310G p310Y 1048575 (⟨127183, 384, by decide⟩ : Q) p310S221 = true := ps_chkC_cons p310v221 p310h222
theorem p310h220 : psChkC p310D p310G p310Y 1048575 (⟨42181, 128, by decide⟩ : Q) p310S220 = true := ps_chkC_cons p310v220 p310h221
theorem p310h219 : psChkC p310D p310G p310Y 1048575 (⟨125903, 384, by decide⟩ : Q) p310S219 = true := ps_chkC_cons p310v219 p310h220
theorem p310h218 : psChkC p310D p310G p310Y 1048575 (⟨125263, 384, by decide⟩ : Q) p310S218 = true := ps_chkC_cons p310v218 p310h219
theorem p310h217 : psChkC p310D p310G p310Y 1048575 (⟨41541, 128, by decide⟩ : Q) p310S217 = true := ps_chkC_cons p310v217 p310h218
theorem p310h216 : psChkC p310D p310G p310Y 1048575 (⟨123983, 384, by decide⟩ : Q) p310S216 = true := ps_chkC_cons p310v216 p310h217
theorem p310h215 : psChkC p310D p310G p310Y 1048575 (⟨123343, 384, by decide⟩ : Q) p310S215 = true := ps_chkC_cons p310v215 p310h216
theorem p310h214 : psChkC p310D p310G p310Y 1048575 (⟨40901, 128, by decide⟩ : Q) p310S214 = true := ps_chkC_cons p310v214 p310h215
theorem p310h213 : psChkC p310D p310G p310Y 1048575 (⟨122063, 384, by decide⟩ : Q) p310S213 = true := ps_chkC_cons p310v213 p310h214
theorem p310h212 : psChkC p310D p310G p310Y 1048575 (⟨121423, 384, by decide⟩ : Q) p310S212 = true := ps_chkC_cons p310v212 p310h213
theorem p310h211 : psChkC p310D p310G p310Y 1048575 (⟨40261, 128, by decide⟩ : Q) p310S211 = true := ps_chkC_cons p310v211 p310h212
theorem p310h210 : psChkC p310D p310G p310Y 1048575 (⟨120143, 384, by decide⟩ : Q) p310S210 = true := ps_chkC_cons p310v210 p310h211
theorem p310h209 : psChkC p310D p310G p310Y 1048575 (⟨119503, 384, by decide⟩ : Q) p310S209 = true := ps_chkC_cons p310v209 p310h210
theorem p310h208 : psChkC p310D p310G p310Y 1048575 (⟨39621, 128, by decide⟩ : Q) p310S208 = true := ps_chkC_cons p310v208 p310h209
theorem p310h207 : psChkC p310D p310G p310Y 1048575 (⟨118223, 384, by decide⟩ : Q) p310S207 = true := ps_chkC_cons p310v207 p310h208
theorem p310h206 : psChkC p310D p310G p310Y 1048575 (⟨117583, 384, by decide⟩ : Q) p310S206 = true := ps_chkC_cons p310v206 p310h207
theorem p310h205 : psChkC p310D p310G p310Y 1048575 (⟨38981, 128, by decide⟩ : Q) p310S205 = true := ps_chkC_cons p310v205 p310h206
theorem p310h204 : psChkC p310D p310G p310Y 1048575 (⟨116303, 384, by decide⟩ : Q) p310S204 = true := ps_chkC_cons p310v204 p310h205
theorem p310h203 : psChkC p310D p310G p310Y 1048575 (⟨115663, 384, by decide⟩ : Q) p310S203 = true := ps_chkC_cons p310v203 p310h204
theorem p310h202 : psChkC p310D p310G p310Y 1048575 (⟨38341, 128, by decide⟩ : Q) p310S202 = true := ps_chkC_cons p310v202 p310h203
theorem p310h201 : psChkC p310D p310G p310Y 1048575 (⟨114383, 384, by decide⟩ : Q) p310S201 = true := ps_chkC_cons p310v201 p310h202
theorem p310h200 : psChkC p310D p310G p310Y 1048575 (⟨113743, 384, by decide⟩ : Q) p310S200 = true := ps_chkC_cons p310v200 p310h201
theorem p310h199 : psChkC p310D p310G p310Y 1048575 (⟨37701, 128, by decide⟩ : Q) p310S199 = true := ps_chkC_cons p310v199 p310h200
theorem p310h198 : psChkC p310D p310G p310Y 1048575 (⟨112463, 384, by decide⟩ : Q) p310S198 = true := ps_chkC_cons p310v198 p310h199
theorem p310h197 : psChkC p310D p310G p310Y 1048575 (⟨111823, 384, by decide⟩ : Q) p310S197 = true := ps_chkC_cons p310v197 p310h198
theorem p310h196 : psChkC p310D p310G p310Y 1048575 (⟨37061, 128, by decide⟩ : Q) p310S196 = true := ps_chkC_cons p310v196 p310h197
theorem p310h195 : psChkC p310D p310G p310Y 1048575 (⟨110543, 384, by decide⟩ : Q) p310S195 = true := ps_chkC_cons p310v195 p310h196
theorem p310h194 : psChkC p310D p310G p310Y 1048575 (⟨109903, 384, by decide⟩ : Q) p310S194 = true := ps_chkC_cons p310v194 p310h195
theorem p310h193 : psChkC p310D p310G p310Y 1048575 (⟨36421, 128, by decide⟩ : Q) p310S193 = true := ps_chkC_cons p310v193 p310h194
theorem p310h192 : psChkC p310D p310G p310Y 1048575 (⟨108623, 384, by decide⟩ : Q) p310S192 = true := ps_chkC_cons p310v192 p310h193
theorem p310h191 : psChkC p310D p310G p310Y 1048575 (⟨107983, 384, by decide⟩ : Q) p310S191 = true := ps_chkC_cons p310v191 p310h192
theorem p310h190 : psChkC p310D p310G p310Y 1048575 (⟨35781, 128, by decide⟩ : Q) p310S190 = true := ps_chkC_cons p310v190 p310h191
theorem p310h189 : psChkC p310D p310G p310Y 1048575 (⟨106703, 384, by decide⟩ : Q) p310S189 = true := ps_chkC_cons p310v189 p310h190
theorem p310h188 : psChkC p310D p310G p310Y 1048575 (⟨106063, 384, by decide⟩ : Q) p310S188 = true := ps_chkC_cons p310v188 p310h189
theorem p310h187 : psChkC p310D p310G p310Y 1048575 (⟨35141, 128, by decide⟩ : Q) p310S187 = true := ps_chkC_cons p310v187 p310h188
theorem p310h186 : psChkC p310D p310G p310Y 1048575 (⟨104783, 384, by decide⟩ : Q) p310S186 = true := ps_chkC_cons p310v186 p310h187
theorem p310h185 : psChkC p310D p310G p310Y 1048575 (⟨104143, 384, by decide⟩ : Q) p310S185 = true := ps_chkC_cons p310v185 p310h186
theorem p310h184 : psChkC p310D p310G p310Y 1048575 (⟨34501, 128, by decide⟩ : Q) p310S184 = true := ps_chkC_cons p310v184 p310h185
theorem p310h183 : psChkC p310D p310G p310Y 1048575 (⟨102863, 384, by decide⟩ : Q) p310S183 = true := ps_chkC_cons p310v183 p310h184
theorem p310h182 : psChkC p310D p310G p310Y 1048575 (⟨102223, 384, by decide⟩ : Q) p310S182 = true := ps_chkC_cons p310v182 p310h183
theorem p310h181 : psChkC p310D p310G p310Y 1048575 (⟨33861, 128, by decide⟩ : Q) p310S181 = true := ps_chkC_cons p310v181 p310h182
theorem p310h180 : psChkC p310D p310G p310Y 1048575 (⟨100943, 384, by decide⟩ : Q) p310S180 = true := ps_chkC_cons p310v180 p310h181
theorem p310h179 : psChkC p310D p310G p310Y 1048575 (⟨100303, 384, by decide⟩ : Q) p310S179 = true := ps_chkC_cons p310v179 p310h180
theorem p310h178 : psChkC p310D p310G p310Y 1048575 (⟨33221, 128, by decide⟩ : Q) p310S178 = true := ps_chkC_cons p310v178 p310h179
theorem p310h177 : psChkC p310D p310G p310Y 1048575 (⟨99023, 384, by decide⟩ : Q) p310S177 = true := ps_chkC_cons p310v177 p310h178
theorem p310h176 : psChkC p310D p310G p310Y 1048575 (⟨98383, 384, by decide⟩ : Q) p310S176 = true := ps_chkC_cons p310v176 p310h177
theorem p310h175 : psChkC p310D p310G p310Y 1048575 (⟨32581, 128, by decide⟩ : Q) p310S175 = true := ps_chkC_cons p310v175 p310h176
theorem p310h174 : psChkC p310D p310G p310Y 1048575 (⟨97103, 384, by decide⟩ : Q) p310S174 = true := ps_chkC_cons p310v174 p310h175
theorem p310h173 : psChkC p310D p310G p310Y 1048575 (⟨96463, 384, by decide⟩ : Q) p310S173 = true := ps_chkC_cons p310v173 p310h174
theorem p310h172 : psChkC p310D p310G p310Y 1048575 (⟨31941, 128, by decide⟩ : Q) p310S172 = true := ps_chkC_cons p310v172 p310h173
theorem p310h171 : psChkC p310D p310G p310Y 1048575 (⟨95183, 384, by decide⟩ : Q) p310S171 = true := ps_chkC_cons p310v171 p310h172
theorem p310h170 : psChkC p310D p310G p310Y 1048575 (⟨94543, 384, by decide⟩ : Q) p310S170 = true := ps_chkC_cons p310v170 p310h171
theorem p310h169 : psChkC p310D p310G p310Y 1048575 (⟨31301, 128, by decide⟩ : Q) p310S169 = true := ps_chkC_cons p310v169 p310h170
theorem p310h168 : psChkC p310D p310G p310Y 1048575 (⟨93263, 384, by decide⟩ : Q) p310S168 = true := ps_chkC_cons p310v168 p310h169
theorem p310h167 : psChkC p310D p310G p310Y 1048575 (⟨92623, 384, by decide⟩ : Q) p310S167 = true := ps_chkC_cons p310v167 p310h168
theorem p310h166 : psChkC p310D p310G p310Y 1048575 (⟨30661, 128, by decide⟩ : Q) p310S166 = true := ps_chkC_cons p310v166 p310h167
theorem p310h165 : psChkC p310D p310G p310Y 1048575 (⟨91343, 384, by decide⟩ : Q) p310S165 = true := ps_chkC_cons p310v165 p310h166
theorem p310h164 : psChkC p310D p310G p310Y 1048575 (⟨90703, 384, by decide⟩ : Q) p310S164 = true := ps_chkC_cons p310v164 p310h165
theorem p310h163 : psChkC p310D p310G p310Y 1048575 (⟨30021, 128, by decide⟩ : Q) p310S163 = true := ps_chkC_cons p310v163 p310h164
theorem p310h162 : psChkC p310D p310G p310Y 1048575 (⟨89423, 384, by decide⟩ : Q) p310S162 = true := ps_chkC_cons p310v162 p310h163
theorem p310h161 : psChkC p310D p310G p310Y 1048575 (⟨88783, 384, by decide⟩ : Q) p310S161 = true := ps_chkC_cons p310v161 p310h162
theorem p310h160 : psChkC p310D p310G p310Y 1048575 (⟨29381, 128, by decide⟩ : Q) p310S160 = true := ps_chkC_cons p310v160 p310h161
theorem p310h159 : psChkC p310D p310G p310Y 1048575 (⟨87503, 384, by decide⟩ : Q) p310S159 = true := ps_chkC_cons p310v159 p310h160
theorem p310h158 : psChkC p310D p310G p310Y 1048575 (⟨86863, 384, by decide⟩ : Q) p310S158 = true := ps_chkC_cons p310v158 p310h159
theorem p310h157 : psChkC p310D p310G p310Y 1048575 (⟨28741, 128, by decide⟩ : Q) p310S157 = true := ps_chkC_cons p310v157 p310h158
theorem p310h156 : psChkC p310D p310G p310Y 1048575 (⟨85583, 384, by decide⟩ : Q) p310S156 = true := ps_chkC_cons p310v156 p310h157
theorem p310h155 : psChkC p310D p310G p310Y 1048575 (⟨84943, 384, by decide⟩ : Q) p310S155 = true := ps_chkC_cons p310v155 p310h156
theorem p310h154 : psChkC p310D p310G p310Y 1048575 (⟨28101, 128, by decide⟩ : Q) p310S154 = true := ps_chkC_cons p310v154 p310h155
theorem p310h153 : psChkC p310D p310G p310Y 1048575 (⟨83663, 384, by decide⟩ : Q) p310S153 = true := ps_chkC_cons p310v153 p310h154
theorem p310h152 : psChkC p310D p310G p310Y 1048575 (⟨83023, 384, by decide⟩ : Q) p310S152 = true := ps_chkC_cons p310v152 p310h153
theorem p310h151 : psChkC p310D p310G p310Y 1048575 (⟨27461, 128, by decide⟩ : Q) p310S151 = true := ps_chkC_cons p310v151 p310h152
theorem p310h150 : psChkC p310D p310G p310Y 1048575 (⟨81743, 384, by decide⟩ : Q) p310S150 = true := ps_chkC_cons p310v150 p310h151
theorem p310h149 : psChkC p310D p310G p310Y 1048575 (⟨81103, 384, by decide⟩ : Q) p310S149 = true := ps_chkC_cons p310v149 p310h150
theorem p310h148 : psChkC p310D p310G p310Y 1048575 (⟨26821, 128, by decide⟩ : Q) p310S148 = true := ps_chkC_cons p310v148 p310h149
theorem p310h147 : psChkC p310D p310G p310Y 1048575 (⟨79823, 384, by decide⟩ : Q) p310S147 = true := ps_chkC_cons p310v147 p310h148
theorem p310h146 : psChkC p310D p310G p310Y 1048575 (⟨79183, 384, by decide⟩ : Q) p310S146 = true := ps_chkC_cons p310v146 p310h147
theorem p310h145 : psChkC p310D p310G p310Y 1048575 (⟨26181, 128, by decide⟩ : Q) p310S145 = true := ps_chkC_cons p310v145 p310h146
theorem p310h144 : psChkC p310D p310G p310Y 1048575 (⟨77903, 384, by decide⟩ : Q) p310S144 = true := ps_chkC_cons p310v144 p310h145
theorem p310h143 : psChkC p310D p310G p310Y 1048575 (⟨77263, 384, by decide⟩ : Q) p310S143 = true := ps_chkC_cons p310v143 p310h144
theorem p310h142 : psChkC p310D p310G p310Y 1048575 (⟨25541, 128, by decide⟩ : Q) p310S142 = true := ps_chkC_cons p310v142 p310h143
theorem p310h141 : psChkC p310D p310G p310Y 1048575 (⟨75983, 384, by decide⟩ : Q) p310S141 = true := ps_chkC_cons p310v141 p310h142
theorem p310h140 : psChkC p310D p310G p310Y 1048575 (⟨75343, 384, by decide⟩ : Q) p310S140 = true := ps_chkC_cons p310v140 p310h141
theorem p310h139 : psChkC p310D p310G p310Y 1048575 (⟨24901, 128, by decide⟩ : Q) p310S139 = true := ps_chkC_cons p310v139 p310h140
theorem p310h138 : psChkC p310D p310G p310Y 1048575 (⟨74063, 384, by decide⟩ : Q) p310S138 = true := ps_chkC_cons p310v138 p310h139
theorem p310h137 : psChkC p310D p310G p310Y 1048575 (⟨73423, 384, by decide⟩ : Q) p310S137 = true := ps_chkC_cons p310v137 p310h138
theorem p310h136 : psChkC p310D p310G p310Y 1048575 (⟨24261, 128, by decide⟩ : Q) p310S136 = true := ps_chkC_cons p310v136 p310h137
theorem p310h135 : psChkC p310D p310G p310Y 1048575 (⟨72143, 384, by decide⟩ : Q) p310S135 = true := ps_chkC_cons p310v135 p310h136
theorem p310h134 : psChkC p310D p310G p310Y 1048575 (⟨71503, 384, by decide⟩ : Q) p310S134 = true := ps_chkC_cons p310v134 p310h135
theorem p310h133 : psChkC p310D p310G p310Y 1048575 (⟨23621, 128, by decide⟩ : Q) p310S133 = true := ps_chkC_cons p310v133 p310h134
theorem p310h132 : psChkC p310D p310G p310Y 1048575 (⟨70223, 384, by decide⟩ : Q) p310S132 = true := ps_chkC_cons p310v132 p310h133
theorem p310h131 : psChkC p310D p310G p310Y 1048575 (⟨69583, 384, by decide⟩ : Q) p310S131 = true := ps_chkC_cons p310v131 p310h132
theorem p310h130 : psChkC p310D p310G p310Y 1048575 (⟨22981, 128, by decide⟩ : Q) p310S130 = true := ps_chkC_cons p310v130 p310h131
theorem p310h129 : psChkC p310D p310G p310Y 1048575 (⟨68303, 384, by decide⟩ : Q) p310S129 = true := ps_chkC_cons p310v129 p310h130
theorem p310h128 : psChkC p310D p310G p310Y 1048575 (⟨67663, 384, by decide⟩ : Q) p310S128 = true := ps_chkC_cons p310v128 p310h129
theorem p310h127 : psChkC p310D p310G p310Y 1048575 (⟨22341, 128, by decide⟩ : Q) p310S127 = true := ps_chkC_cons p310v127 p310h128
theorem p310h126 : psChkC p310D p310G p310Y 1048575 (⟨66383, 384, by decide⟩ : Q) p310S126 = true := ps_chkC_cons p310v126 p310h127
theorem p310h125 : psChkC p310D p310G p310Y 1048575 (⟨65743, 384, by decide⟩ : Q) p310S125 = true := ps_chkC_cons p310v125 p310h126
theorem p310h124 : psChkC p310D p310G p310Y 1048575 (⟨21701, 128, by decide⟩ : Q) p310S124 = true := ps_chkC_cons p310v124 p310h125
theorem p310h123 : psChkC p310D p310G p310Y 1048575 (⟨64463, 384, by decide⟩ : Q) p310S123 = true := ps_chkC_cons p310v123 p310h124
theorem p310h122 : psChkC p310D p310G p310Y 1048575 (⟨63823, 384, by decide⟩ : Q) p310S122 = true := ps_chkC_cons p310v122 p310h123
theorem p310h121 : psChkC p310D p310G p310Y 1048575 (⟨21061, 128, by decide⟩ : Q) p310S121 = true := ps_chkC_cons p310v121 p310h122
theorem p310h120 : psChkC p310D p310G p310Y 1048575 (⟨62543, 384, by decide⟩ : Q) p310S120 = true := ps_chkC_cons p310v120 p310h121
theorem p310h119 : psChkC p310D p310G p310Y 1048575 (⟨61903, 384, by decide⟩ : Q) p310S119 = true := ps_chkC_cons p310v119 p310h120
theorem p310h118 : psChkC p310D p310G p310Y 1048575 (⟨20421, 128, by decide⟩ : Q) p310S118 = true := ps_chkC_cons p310v118 p310h119
theorem p310h117 : psChkC p310D p310G p310Y 1048575 (⟨60623, 384, by decide⟩ : Q) p310S117 = true := ps_chkC_cons p310v117 p310h118
theorem p310h116 : psChkC p310D p310G p310Y 1048575 (⟨59983, 384, by decide⟩ : Q) p310S116 = true := ps_chkC_cons p310v116 p310h117
theorem p310h115 : psChkC p310D p310G p310Y 1048575 (⟨19781, 128, by decide⟩ : Q) p310S115 = true := ps_chkC_cons p310v115 p310h116
theorem p310h114 : psChkC p310D p310G p310Y 1048575 (⟨58703, 384, by decide⟩ : Q) p310S114 = true := ps_chkC_cons p310v114 p310h115
theorem p310h113 : psChkC p310D p310G p310Y 1048575 (⟨58063, 384, by decide⟩ : Q) p310S113 = true := ps_chkC_cons p310v113 p310h114
theorem p310h112 : psChkC p310D p310G p310Y 1048575 (⟨19141, 128, by decide⟩ : Q) p310S112 = true := ps_chkC_cons p310v112 p310h113
theorem p310h111 : psChkC p310D p310G p310Y 1048575 (⟨56783, 384, by decide⟩ : Q) p310S111 = true := ps_chkC_cons p310v111 p310h112
theorem p310h110 : psChkC p310D p310G p310Y 1048575 (⟨56143, 384, by decide⟩ : Q) p310S110 = true := ps_chkC_cons p310v110 p310h111
theorem p310h109 : psChkC p310D p310G p310Y 1048575 (⟨18501, 128, by decide⟩ : Q) p310S109 = true := ps_chkC_cons p310v109 p310h110
theorem p310h108 : psChkC p310D p310G p310Y 1048575 (⟨54863, 384, by decide⟩ : Q) p310S108 = true := ps_chkC_cons p310v108 p310h109
theorem p310h107 : psChkC p310D p310G p310Y 1048575 (⟨54223, 384, by decide⟩ : Q) p310S107 = true := ps_chkC_cons p310v107 p310h108
theorem p310h106 : psChkC p310D p310G p310Y 1048575 (⟨17861, 128, by decide⟩ : Q) p310S106 = true := ps_chkC_cons p310v106 p310h107
theorem p310h105 : psChkC p310D p310G p310Y 1048575 (⟨52943, 384, by decide⟩ : Q) p310S105 = true := ps_chkC_cons p310v105 p310h106
theorem p310h104 : psChkC p310D p310G p310Y 1048575 (⟨52303, 384, by decide⟩ : Q) p310S104 = true := ps_chkC_cons p310v104 p310h105
theorem p310h103 : psChkC p310D p310G p310Y 1048575 (⟨17221, 128, by decide⟩ : Q) p310S103 = true := ps_chkC_cons p310v103 p310h104
theorem p310h102 : psChkC p310D p310G p310Y 1048575 (⟨51023, 384, by decide⟩ : Q) p310S102 = true := ps_chkC_cons p310v102 p310h103
theorem p310h101 : psChkC p310D p310G p310Y 1048575 (⟨50383, 384, by decide⟩ : Q) p310S101 = true := ps_chkC_cons p310v101 p310h102
theorem p310h100 : psChkC p310D p310G p310Y 1048575 (⟨16581, 128, by decide⟩ : Q) p310S100 = true := ps_chkC_cons p310v100 p310h101
theorem p310h99 : psChkC p310D p310G p310Y 1048575 (⟨49103, 384, by decide⟩ : Q) p310S99 = true := ps_chkC_cons p310v99 p310h100
theorem p310h98 : psChkC p310D p310G p310Y 1048575 (⟨48463, 384, by decide⟩ : Q) p310S98 = true := ps_chkC_cons p310v98 p310h99
theorem p310h97 : psChkC p310D p310G p310Y 1048575 (⟨15941, 128, by decide⟩ : Q) p310S97 = true := ps_chkC_cons p310v97 p310h98
theorem p310h96 : psChkC p310D p310G p310Y 1048575 (⟨47183, 384, by decide⟩ : Q) p310S96 = true := ps_chkC_cons p310v96 p310h97
theorem p310h95 : psChkC p310D p310G p310Y 1048575 (⟨46543, 384, by decide⟩ : Q) p310S95 = true := ps_chkC_cons p310v95 p310h96
theorem p310h94 : psChkC p310D p310G p310Y 1048575 (⟨15301, 128, by decide⟩ : Q) p310S94 = true := ps_chkC_cons p310v94 p310h95
theorem p310h93 : psChkC p310D p310G p310Y 1048575 (⟨45263, 384, by decide⟩ : Q) p310S93 = true := ps_chkC_cons p310v93 p310h94
theorem p310h92 : psChkC p310D p310G p310Y 1048575 (⟨44623, 384, by decide⟩ : Q) p310S92 = true := ps_chkC_cons p310v92 p310h93
theorem p310h91 : psChkC p310D p310G p310Y 1048575 (⟨14661, 128, by decide⟩ : Q) p310S91 = true := ps_chkC_cons p310v91 p310h92
theorem p310h90 : psChkC p310D p310G p310Y 1048575 (⟨43343, 384, by decide⟩ : Q) p310S90 = true := ps_chkC_cons p310v90 p310h91
theorem p310h89 : psChkC p310D p310G p310Y 1048575 (⟨42703, 384, by decide⟩ : Q) p310S89 = true := ps_chkC_cons p310v89 p310h90
theorem p310h88 : psChkC p310D p310G p310Y 1048575 (⟨14021, 128, by decide⟩ : Q) p310S88 = true := ps_chkC_cons p310v88 p310h89
theorem p310h87 : psChkC p310D p310G p310Y 1048575 (⟨41423, 384, by decide⟩ : Q) p310S87 = true := ps_chkC_cons p310v87 p310h88
theorem p310h86 : psChkC p310D p310G p310Y 1048575 (⟨40783, 384, by decide⟩ : Q) p310S86 = true := ps_chkC_cons p310v86 p310h87
theorem p310h85 : psChkC p310D p310G p310Y 1048575 (⟨13381, 128, by decide⟩ : Q) p310S85 = true := ps_chkC_cons p310v85 p310h86
theorem p310h84 : psChkC p310D p310G p310Y 1048575 (⟨39503, 384, by decide⟩ : Q) p310S84 = true := ps_chkC_cons p310v84 p310h85
theorem p310h83 : psChkC p310D p310G p310Y 1048575 (⟨38863, 384, by decide⟩ : Q) p310S83 = true := ps_chkC_cons p310v83 p310h84
theorem p310h82 : psChkC p310D p310G p310Y 1048575 (⟨12741, 128, by decide⟩ : Q) p310S82 = true := ps_chkC_cons p310v82 p310h83
theorem p310h81 : psChkC p310D p310G p310Y 1048575 (⟨37583, 384, by decide⟩ : Q) p310S81 = true := ps_chkC_cons p310v81 p310h82
theorem p310h80 : psChkC p310D p310G p310Y 1048575 (⟨36943, 384, by decide⟩ : Q) p310S80 = true := ps_chkC_cons p310v80 p310h81
theorem p310h79 : psChkC p310D p310G p310Y 1048575 (⟨12101, 128, by decide⟩ : Q) p310S79 = true := ps_chkC_cons p310v79 p310h80
theorem p310h78 : psChkC p310D p310G p310Y 1048575 (⟨35663, 384, by decide⟩ : Q) p310S78 = true := ps_chkC_cons p310v78 p310h79
theorem p310h77 : psChkC p310D p310G p310Y 1048575 (⟨35023, 384, by decide⟩ : Q) p310S77 = true := ps_chkC_cons p310v77 p310h78
theorem p310h76 : psChkC p310D p310G p310Y 1048575 (⟨11461, 128, by decide⟩ : Q) p310S76 = true := ps_chkC_cons p310v76 p310h77
theorem p310h75 : psChkC p310D p310G p310Y 1048575 (⟨33743, 384, by decide⟩ : Q) p310S75 = true := ps_chkC_cons p310v75 p310h76
theorem p310h74 : psChkC p310D p310G p310Y 1048575 (⟨33103, 384, by decide⟩ : Q) p310S74 = true := ps_chkC_cons p310v74 p310h75
theorem p310h73 : psChkC p310D p310G p310Y 1048575 (⟨10821, 128, by decide⟩ : Q) p310S73 = true := ps_chkC_cons p310v73 p310h74
theorem p310h72 : psChkC p310D p310G p310Y 1048575 (⟨31823, 384, by decide⟩ : Q) p310S72 = true := ps_chkC_cons p310v72 p310h73
theorem p310h71 : psChkC p310D p310G p310Y 1048575 (⟨31183, 384, by decide⟩ : Q) p310S71 = true := ps_chkC_cons p310v71 p310h72
theorem p310h70 : psChkC p310D p310G p310Y 1048575 (⟨10181, 128, by decide⟩ : Q) p310S70 = true := ps_chkC_cons p310v70 p310h71
theorem p310h69 : psChkC p310D p310G p310Y 1048575 (⟨29903, 384, by decide⟩ : Q) p310S69 = true := ps_chkC_cons p310v69 p310h70
theorem p310h68 : psChkC p310D p310G p310Y 1048575 (⟨29263, 384, by decide⟩ : Q) p310S68 = true := ps_chkC_cons p310v68 p310h69
theorem p310h67 : psChkC p310D p310G p310Y 1048575 (⟨9541, 128, by decide⟩ : Q) p310S67 = true := ps_chkC_cons p310v67 p310h68
theorem p310h66 : psChkC p310D p310G p310Y 1048575 (⟨27983, 384, by decide⟩ : Q) p310S66 = true := ps_chkC_cons p310v66 p310h67
theorem p310h65 : psChkC p310D p310G p310Y 1048575 (⟨27343, 384, by decide⟩ : Q) p310S65 = true := ps_chkC_cons p310v65 p310h66
theorem p310h64 : psChkC p310D p310G p310Y 1048575 (⟨8901, 128, by decide⟩ : Q) p310S64 = true := ps_chkC_cons p310v64 p310h65
theorem p310h63 : psChkC p310D p310G p310Y 1048575 (⟨26063, 384, by decide⟩ : Q) p310S63 = true := ps_chkC_cons p310v63 p310h64
theorem p310h62 : psChkC p310D p310G p310Y 1048575 (⟨25423, 384, by decide⟩ : Q) p310S62 = true := ps_chkC_cons p310v62 p310h63
theorem p310h61 : psChkC p310D p310G p310Y 1048575 (⟨8261, 128, by decide⟩ : Q) p310S61 = true := ps_chkC_cons p310v61 p310h62
theorem p310h60 : psChkC p310D p310G p310Y 1048575 (⟨24143, 384, by decide⟩ : Q) p310S60 = true := ps_chkC_cons p310v60 p310h61
theorem p310h59 : psChkC p310D p310G p310Y 1048575 (⟨23503, 384, by decide⟩ : Q) p310S59 = true := ps_chkC_cons p310v59 p310h60
theorem p310h58 : psChkC p310D p310G p310Y 1048575 (⟨7621, 128, by decide⟩ : Q) p310S58 = true := ps_chkC_cons p310v58 p310h59
theorem p310h57 : psChkC p310D p310G p310Y 1048575 (⟨22223, 384, by decide⟩ : Q) p310S57 = true := ps_chkC_cons p310v57 p310h58
theorem p310h56 : psChkC p310D p310G p310Y 1048575 (⟨21583, 384, by decide⟩ : Q) p310S56 = true := ps_chkC_cons p310v56 p310h57
theorem p310h55 : psChkC p310D p310G p310Y 1048575 (⟨6981, 128, by decide⟩ : Q) p310S55 = true := ps_chkC_cons p310v55 p310h56
theorem p310h54 : psChkC p310D p310G p310Y 1048575 (⟨20303, 384, by decide⟩ : Q) p310S54 = true := ps_chkC_cons p310v54 p310h55
theorem p310h53 : psChkC p310D p310G p310Y 1048575 (⟨19663, 384, by decide⟩ : Q) p310S53 = true := ps_chkC_cons p310v53 p310h54
theorem p310h52 : psChkC p310D p310G p310Y 1048575 (⟨6341, 128, by decide⟩ : Q) p310S52 = true := ps_chkC_cons p310v52 p310h53
theorem p310h51 : psChkC p310D p310G p310Y 1048575 (⟨18383, 384, by decide⟩ : Q) p310S51 = true := ps_chkC_cons p310v51 p310h52
theorem p310h50 : psChkC p310D p310G p310Y 1048575 (⟨17743, 384, by decide⟩ : Q) p310S50 = true := ps_chkC_cons p310v50 p310h51
theorem p310h49 : psChkC p310D p310G p310Y 1048575 (⟨5701, 128, by decide⟩ : Q) p310S49 = true := ps_chkC_cons p310v49 p310h50
theorem p310h48 : psChkC p310D p310G p310Y 1048575 (⟨16463, 384, by decide⟩ : Q) p310S48 = true := ps_chkC_cons p310v48 p310h49
theorem p310h47 : psChkC p310D p310G p310Y 1048575 (⟨15823, 384, by decide⟩ : Q) p310S47 = true := ps_chkC_cons p310v47 p310h48
theorem p310h46 : psChkC p310D p310G p310Y 1048575 (⟨5061, 128, by decide⟩ : Q) p310S46 = true := ps_chkC_cons p310v46 p310h47
theorem p310h45 : psChkC p310D p310G p310Y 1048575 (⟨14543, 384, by decide⟩ : Q) p310S45 = true := ps_chkC_cons p310v45 p310h46
theorem p310h44 : psChkC p310D p310G p310Y 1048575 (⟨13903, 384, by decide⟩ : Q) p310S44 = true := ps_chkC_cons p310v44 p310h45
theorem p310h43 : psChkC p310D p310G p310Y 1048575 (⟨4421, 128, by decide⟩ : Q) p310S43 = true := ps_chkC_cons p310v43 p310h44
theorem p310h42 : psChkC p310D p310G p310Y 1048575 (⟨12623, 384, by decide⟩ : Q) p310S42 = true := ps_chkC_cons p310v42 p310h43
theorem p310h41 : psChkC p310D p310G p310Y 1048575 (⟨11983, 384, by decide⟩ : Q) p310S41 = true := ps_chkC_cons p310v41 p310h42
theorem p310h40 : psChkC p310D p310G p310Y 1048575 (⟨3781, 128, by decide⟩ : Q) p310S40 = true := ps_chkC_cons p310v40 p310h41
theorem p310h39 : psChkC p310D p310G p310Y 1048575 (⟨10703, 384, by decide⟩ : Q) p310S39 = true := ps_chkC_cons p310v39 p310h40
theorem p310h38 : psChkC p310D p310G p310Y 1048575 (⟨10063, 384, by decide⟩ : Q) p310S38 = true := ps_chkC_cons p310v38 p310h39
theorem p310h37 : psChkC p310D p310G p310Y 1048575 (⟨3141, 128, by decide⟩ : Q) p310S37 = true := ps_chkC_cons p310v37 p310h38
theorem p310h36 : psChkC p310D p310G p310Y 1048575 (⟨8783, 384, by decide⟩ : Q) p310S36 = true := ps_chkC_cons p310v36 p310h37
theorem p310h35 : psChkC p310D p310G p310Y 1048575 (⟨8143, 384, by decide⟩ : Q) p310S35 = true := ps_chkC_cons p310v35 p310h36
theorem p310h34 : psChkC p310D p310G p310Y 1048575 (⟨2501, 128, by decide⟩ : Q) p310S34 = true := ps_chkC_cons p310v34 p310h35
theorem p310h33 : psChkC p310D p310G p310Y 1048575 (⟨6863, 384, by decide⟩ : Q) p310S33 = true := ps_chkC_cons p310v33 p310h34
theorem p310h32 : psChkC p310D p310G p310Y 1048575 (⟨6455, 384, by decide⟩ : Q) p310S32 = true := ps_chkC_cons p310v32 p310h33
theorem p310h31 : psChkC p310D p310G p310Y 1048575 (⟨5815, 384, by decide⟩ : Q) p310S31 = true := ps_chkC_cons p310v31 p310h32
theorem p310h30 : psChkC p310D p310G p310Y 1048575 (⟨5443, 384, by decide⟩ : Q) p310S30 = true := ps_chkC_cons p310v30 p310h31
theorem p310h29 : psChkC p310D p310G p310Y 1048575 (⟨5257, 384, by decide⟩ : Q) p310S29 = true := ps_chkC_cons p310v29 p310h30
theorem p310h28 : psChkC p310D p310G p310Y 1048575 (⟨1291, 96, by decide⟩ : Q) p310S28 = true := ps_chkC_cons p310v28 p310h29
theorem p310h27 : psChkC p310D p310G p310Y 1048575 (⟨10235, 768, by decide⟩ : Q) p310S27 = true := ps_chkC_cons p310v27 p310h28
theorem p310h26 : psChkC p310D p310G p310Y 1048575 (⟨20377, 1536, by decide⟩ : Q) p310S26 = true := ps_chkC_cons p310v26 p310h27
theorem p310h25 : psChkC p310D p310G p310Y 1048575 (⟨2525, 192, by decide⟩ : Q) p310S25 = true := ps_chkC_cons p310v25 p310h26
theorem p310h24 : psChkC p310D p310G p310Y 1048575 (⟨307, 24, by decide⟩ : Q) p310S24 = true := ps_chkC_cons p310v24 p310h25
theorem p310h23 : psChkC p310D p310G p310Y 1048575 (⟨605, 48, by decide⟩ : Q) p310S23 = true := ps_chkC_cons p310v23 p310h24
theorem p310h22 : psChkC p310D p310G p310Y 1048575 (⟨4795, 384, by decide⟩ : Q) p310S22 = true := ps_chkC_cons p310v22 p310h23
theorem p310h21 : psChkC p310D p310G p310Y 1048575 (⟨2375, 192, by decide⟩ : Q) p310S21 = true := ps_chkC_cons p310v21 p310h22
theorem p310h20 : psChkC p310D p310G p310Y 1048575 (⟨73, 6, by decide⟩ : Q) p310S20 = true := ps_chkC_cons p310v20 p310h21
theorem p310h19 : psChkC p310D p310G p310Y 1048575 (⟨2291, 192, by decide⟩ : Q) p310S19 = true := ps_chkC_cons p310v19 p310h20
theorem p310h18 : psChkC p310D p310G p310Y 1048575 (⟨1123, 96, by decide⟩ : Q) p310S18 = true := ps_chkC_cons p310v18 p310h19
theorem p310h17 : psChkC p310D p310G p310Y 1048575 (⟨137, 12, by decide⟩ : Q) p310S17 = true := ps_chkC_cons p310v17 p310h18
theorem p310h16 : psChkC p310D p310G p310Y 1048575 (⟨1051, 96, by decide⟩ : Q) p310S16 = true := ps_chkC_cons p310v16 p310h17
theorem p310h15 : psChkC p310D p310G p310Y 1048575 (⟨485, 48, by decide⟩ : Q) p310S15 = true := ps_chkC_cons p310v15 p310h16
theorem p310h14 : psChkC p310D p310G p310Y 1048575 (⟨55, 6, by decide⟩ : Q) p310S14 = true := ps_chkC_cons p310v14 p310h15
theorem p310h13 : psChkC p310D p310G p310Y 1048575 (⟨395, 48, by decide⟩ : Q) p310S13 = true := ps_chkC_cons p310v13 p310h14
theorem p310h12 : psChkC p310D p310G p310Y 1048575 (⟨175, 24, by decide⟩ : Q) p310S12 = true := ps_chkC_cons p310v12 p310h13
theorem p310h11 : psChkC p310D p310G p310Y 1048575 (⟨305, 48, by decide⟩ : Q) p310S11 = true := ps_chkC_cons p310v11 p310h12
theorem p310h10 : psChkC p310D p310G p310Y 1048575 (⟨75, 16, by decide⟩ : Q) p310S10 = true := ps_chkC_cons p310v10 p310h11
theorem p310h9 : psChkC p310D p310G p310Y 1048575 (⟨109, 32, by decide⟩ : Q) p310S9 = true := ps_chkC_cons p310v9 p310h10
theorem p310h8 : psChkC p310D p310G p310Y 1048575 (⟨79, 32, by decide⟩ : Q) p310S8 = true := ps_chkC_cons p310v8 p310h9
theorem p310h7 : psChkC p310D p310G p310Y 1048575 (⟨55, 32, by decide⟩ : Q) p310S7 = true := ps_chkC_cons p310v7 p310h8
theorem p310h6 : psChkC p310D p310G p310Y 1048575 (⟨5, 4, by decide⟩ : Q) p310S6 = true := ps_chkC_cons p310v6 p310h7
theorem p310h5 : psChkC p310D p310G p310Y 1048575 (⟨57, 64, by decide⟩ : Q) p310S5 = true := ps_chkC_cons p310v5 p310h6
theorem p310h4 : psChkC p310D p310G p310Y 1048575 (⟨21, 32, by decide⟩ : Q) p310S4 = true := ps_chkC_cons p310v4 p310h5
theorem p310h3 : psChkC p310D p310G p310Y 1048575 (⟨27, 64, by decide⟩ : Q) p310S3 = true := ps_chkC_cons p310v3 p310h4
theorem p310h2 : psChkC p310D p310G p310Y 1048575 (⟨3, 16, by decide⟩ : Q) p310S2 = true := ps_chkC_cons p310v2 p310h3
theorem p310h1 : psChkC p310D p310G p310Y 1048575 (⟨1, 16, by decide⟩ : Q) p310S1 = true := ps_chkC_cons p310v1 p310h2
theorem p310h0 : psChkC p310D p310G p310Y 1048575 (0 : Q) p310S0 = true := ps_chkC_cons p310v0 p310h1

/-- **The certificate of the rung `3/10`** (third generation, slope checker). -/
def p310C : PsCert := ⟨p310D, p310Y, p310G, 30, p310lpi, 1048575, p310S0⟩

theorem p310_side : (decide (Q.Le p310a p310C.D.a) && (decide (Q.Le p310C.D.a p310a) && (decide (Q.Lt 0 p310C.D.ε) &&
    (pxGoodB p310C.D p310C.KE p310C.lpiU && (pyGoodB p310C.D p310C.G && pxHbB p310C.D.a p310C.KE))))) = true := by decide +kernel

theorem p310_chk0 : pzChk0 p310C.D p310C.Y p310C.k = true := by decide +kernel

theorem p310_tailC : pzTailOK p310C.D p310C.Y (psEnd 0 p310C.bs) = true := by decide +kernel

/-- **`psCertChk (3/10) p310C = true`.** -/
theorem p310_chk : psCertChk p310a p310C = true := ps_certChk_mk p310_side p310_chk0 p310h0 p310_tailC

/-- **`3/10` is in the certified Weil frontier** (three generations): `a*_cert ≥ 3/10`. -/
theorem wcutX_310 : WCutX p310a := wcutX_of_chkS p310_chk

/-- **Weil positivity on `PWL (3/10)`** with margin `1/1000`. Unconditional; RH stays open. -/
theorem weil_pos_P310 (f : PWL p310a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    R.Le (R.ofQ (⟨1, 1000, by decide⟩ : Q) * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) :=
  ps_cert_sound p310_chk f hpos

/-- **`Re W(f ∗ f̃) ≥ 0` for every `f ∈ PWL (3/10)` with sorted knots.** -/
theorem weil_nonneg_P310 (f : PWL p310a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    R.Le (R.ofQ 0) (gWArith f.spec.adm).re :=
  wcutX_wpos wcutX_310 f hpos

end Cx

end TDLean.Constructive
