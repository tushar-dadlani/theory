/-
  TDLean.Spectral.FirstZeroChk16Full

  ORACLE: spectral-theory/FirstZeroChk16.v

  `chk16`, unconditionally: the precision-46 interval midpoint sum
  `Imsum 46 25 32 14 32 12 30 5 4 46 16 (13/6144) 768` (768 panels of `gint 16` on `[0, 13/8]`)
  returns an interval whose lower end is `≥ 195375/10⁸` (`chk16 : chk16_statement`, the Rocq
  statement verbatim; `FirstZeroChk16.chk16_statement` was the pending form).

  METHOD. Rocq runs `vm_compute` once. Lean's kernel re-evaluates the accumulated fold `Imsum`
  at quadratic cost, so the proof goes through the checked table `FirstZeroChk16Tbl.acc16` of
  the 769 partial sums (`FirstZeroBridge.Imsum_of_steps`): each of the 768 steps
  `stepI (A16 k) k = some (A16 (k+1))` is its own `decide +kernel` declaration
  (`FirstZeroChk16S0` … `S23`, 32 per module), the blocks are glued by `stepsOk_append`, and the
  final comparison `195375/10⁸ ≤ (A16 768).ilo` is decided. No `native_decide`; the table is
  checked, not trusted. The lower end `(A16 768).ilo = 137512762349/2⁴⁶ ≈ 0.0019541652`.

  COST. 24 modules of 32 step declarations, each module 62–181 s wall (about 30 s of it import
  loading), about 33 min in all; peak resident memory 5.7–6.4 GB per Lean process (the import
  baseline is about 3.7 GB; memory grows roughly 70 MB per step inside a module, which is why the
  blocks are small). See LEDGER §3.14a, wave 2.

  FINDINGS. True as stated. Axioms: see `Audit/SpectralZerosWave2.lean`.
-/
import TDLean.Spectral.FirstZeroChk16
import TDLean.Spectral.FirstZeroChk16S0
import TDLean.Spectral.FirstZeroChk16S1
import TDLean.Spectral.FirstZeroChk16S2
import TDLean.Spectral.FirstZeroChk16S3
import TDLean.Spectral.FirstZeroChk16S4
import TDLean.Spectral.FirstZeroChk16S5
import TDLean.Spectral.FirstZeroChk16S6
import TDLean.Spectral.FirstZeroChk16S7
import TDLean.Spectral.FirstZeroChk16S8
import TDLean.Spectral.FirstZeroChk16S9
import TDLean.Spectral.FirstZeroChk16S10
import TDLean.Spectral.FirstZeroChk16S11
import TDLean.Spectral.FirstZeroChk16S12
import TDLean.Spectral.FirstZeroChk16S13
import TDLean.Spectral.FirstZeroChk16S14
import TDLean.Spectral.FirstZeroChk16S15
import TDLean.Spectral.FirstZeroChk16S16
import TDLean.Spectral.FirstZeroChk16S17
import TDLean.Spectral.FirstZeroChk16S18
import TDLean.Spectral.FirstZeroChk16S19
import TDLean.Spectral.FirstZeroChk16S20
import TDLean.Spectral.FirstZeroChk16S21
import TDLean.Spectral.FirstZeroChk16S22
import TDLean.Spectral.FirstZeroChk16S23

namespace TDLean.Spectral.FirstZeroChk16

open TDLean.Spectral.IntervalArith
open TDLean.Spectral.XirSignChange (Imsum)
open TDLean.Spectral.FirstZeroBridge (stepI eqI stepsOk Imsum_of_steps)

/-- All 768 steps, from the 24 certified blocks. -/
theorem steps16 : stepsOk 16 (13 / 6144) A16 0 768 = true := by
  have h1 := stepsOk_append _ _ A16 32 32 0 steps16_0 steps16_1
  have h2 := stepsOk_append _ _ A16 64 32 0 h1 steps16_2
  have h3 := stepsOk_append _ _ A16 96 32 0 h2 steps16_3
  have h4 := stepsOk_append _ _ A16 128 32 0 h3 steps16_4
  have h5 := stepsOk_append _ _ A16 160 32 0 h4 steps16_5
  have h6 := stepsOk_append _ _ A16 192 32 0 h5 steps16_6
  have h7 := stepsOk_append _ _ A16 224 32 0 h6 steps16_7
  have h8 := stepsOk_append _ _ A16 256 32 0 h7 steps16_8
  have h9 := stepsOk_append _ _ A16 288 32 0 h8 steps16_9
  have h10 := stepsOk_append _ _ A16 320 32 0 h9 steps16_10
  have h11 := stepsOk_append _ _ A16 352 32 0 h10 steps16_11
  have h12 := stepsOk_append _ _ A16 384 32 0 h11 steps16_12
  have h13 := stepsOk_append _ _ A16 416 32 0 h12 steps16_13
  have h14 := stepsOk_append _ _ A16 448 32 0 h13 steps16_14
  have h15 := stepsOk_append _ _ A16 480 32 0 h14 steps16_15
  have h16 := stepsOk_append _ _ A16 512 32 0 h15 steps16_16
  have h17 := stepsOk_append _ _ A16 544 32 0 h16 steps16_17
  have h18 := stepsOk_append _ _ A16 576 32 0 h17 steps16_18
  have h19 := stepsOk_append _ _ A16 608 32 0 h18 steps16_19
  have h20 := stepsOk_append _ _ A16 640 32 0 h19 steps16_20
  have h21 := stepsOk_append _ _ A16 672 32 0 h20 steps16_21
  have h22 := stepsOk_append _ _ A16 704 32 0 h21 steps16_22
  have h23 := stepsOk_append _ _ A16 736 32 0 h22 steps16_23
  exact h23

/-- The table starts at `Imsum … 0 = some ⟨0, 0⟩`. -/
theorem A16_0 : Imsum 46 25 32 14 32 12 30 5 4 46 16 (13 / 6144) 0 = some (A16 0) :=
  FirstZeroBridge.eqI_sound _ _ (by decide +kernel)

/-- `Imsum … 16 (13/6144) 768 = some (A16 768)`, kernel-checked step by step. -/
theorem Imsum16 : Imsum 46 25 32 14 32 12 30 5 4 46 16 (13 / 6144) 768 = some (A16 768) :=
  Imsum_of_steps 16 (13 / 6144) A16 768 A16_0 steps16

/-- ORACLE: spectral-theory/FirstZeroChk16.v : chk16.
The interval midpoint sum of `gint 16` (768 panels, `h = 13/6144`) has lower end
`≥ 0.00195375`. Kernel-checked (`decide +kernel`, 768 step declarations; no `native_decide`). -/
theorem chk16 : chk16_statement := by
  unfold chk16_statement
  rw [Imsum16]
  decide +kernel

end TDLean.Spectral.FirstZeroChk16
