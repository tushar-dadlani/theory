/-
  TDLean.Spectral.XiCountData50

  ORACLE: spectral-theory/XiCountData.v (Part F, the concrete value check)

  WHAT THE ROCQ FILE PROVES HERE. `Ncount_50_ge_9 : 9 ≤ Ncount 50`: the nine distinct
  critical-line zeros of modulus `< 50` of `ZeroCountSandwich.zero_count_sandwich` (from the
  `NineZeros` sign-change certificate) lie in a complete peel list of `ξ` on `‖z‖ < 50`
  (`XiPeelEntire.xi_XiPeel`), so the abstract count `XiCountData.Ncount` sees them.

  PORT. Ported with its name, by the Rocq proof (through `XiCountData.nodup_le_Ncount`, which
  packages `xi_XiPeel` + `NoDup` inclusion + `Ncount_max`). It sits in its own module so that
  `XiCountData` (imported by `XiMultiplicity`, `XiLexCount`) does not pull in the zero
  certificates. The Lean certificate is `ZeroCountSandwich.zero_count_sandwich`
  (`NineZeros.nine_zeros`, whose sign at `t = 16` is `FirstZeroT16.xir_16_neg`).

  BEYOND ROCQ. `Ncount_50_ge_18 : 18 ≤ Ncount 50`, from the eighteen zeros `½ ± itₖ` of
  `ZeroCountSandwich.zero_count_sandwich_18` (the conjugate ordinates too).

  FINDINGS. True as stated, by an actual count (not vacuous). Numerically `Ncount 50 = 20`
  (ten ordinates `14.13 … 49.77` and their conjugates); the upper bound is not proved here
  (`ZeroCountSandwich.Bxi_50_le` gives only `≤ 11482`). Axioms:
  `[propext, Classical.choice, Quot.sound]`, the tier of `XiCountData`.
-/
import TDLean.Spectral.XiCountData
import TDLean.Spectral.ZeroCountSandwich

namespace TDLean.Spectral.XiCountData

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_50_ge_9.
At least nine zeros of `ξ` (with multiplicity) in `‖z‖ < 50`. -/
theorem Ncount_50_ge_9 : 9 ≤ Ncount 50 := by
  obtain ⟨l, hnd, hlen, hprop, -⟩ := ZeroCountSandwich.zero_count_sandwich
  rw [← hlen]
  exact nodup_le_Ncount 50 (by norm_num) l hnd fun w hw => ⟨(hprop w hw).1, (hprop w hw).2.2⟩

/-- `18 ≤ Ncount 50` (beyond Rocq): the nine ordinates and their conjugates. -/
theorem Ncount_50_ge_18 : 18 ≤ Ncount 50 := by
  obtain ⟨l, hnd, hlen, hprop, -⟩ := ZeroCountSandwich.zero_count_sandwich_18
  rw [← hlen]
  exact nodup_le_Ncount 50 (by norm_num) l hnd fun w hw => ⟨(hprop w hw).1, (hprop w hw).2.2⟩

end TDLean.Spectral.XiCountData
