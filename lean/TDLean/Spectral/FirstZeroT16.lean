/-
  TDLean.Spectral.FirstZeroT16

  ORACLE: spectral-theory/FirstZeroT16.v

  WHAT THE ROCQ FILE PROVES. It turns the boolean check `FirstZeroChk16.chk16` (a 768-panel
  interval midpoint sum of `gint 16` on `[0, 13/8]`) into a sign: `pos768 : 0 < 768`,
  `h16 : 13/6144 = 13/8/768` (as reals), `msum16_b : 0.00195375 ≤ msum (gint 16) 0 (13/8/768)
  768` (from `chk16` by `Imsum_sound`), and `xir_16_neg : xir 16 < 0` (through
  `XirSignChange.xir_neg_of` with `Mfin_16 ≤ 6.1`, `ET_ub ≤ 6·10⁻⁸`: the certified lower sum
  `0.00195375` minus the error `≈ 1.9·10⁻⁶` exceeds the threshold `1/(2(¼ + 256)) = 1/512.5`).

  PORT. All four are ported with their names, unconditionally and by the Rocq route.
  * `pos768`, `h16`: confirmed.
  * `msum16_b`: confirmed. Its only input, Rocq's `chk16`, is proved in Lean
    (`FirstZeroChk16.chk16`, module `FirstZeroChk16Full`: 768 `decide +kernel` step checks of
    the partial-sum table, no `native_decide`); the proof is the Rocq proof (`Imsum_sound`, read
    off the lower end), kept as `msum16_b_of_chk16` with `chk16` as a hypothesis.
  * `xir_16_neg`: confirmed by the Rocq route (`XirSignChange.xir_neg_of` with `Mfin_16`,
    `ET_ub` and `msum16_b`; `xir_16_neg_of_chk16 FirstZeroChk16.chk16`). An independent
    certificate also exists (`FirstZeroChk16.xir_16_neg`: 129 kernel-checked `Igint` nodes,
    Simpson weights, `ReTC_simpson` at `n = 64`).

  FINDINGS. True as stated. Nothing about zeros (that is `FirstZero.v`). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FirstZeroChk16Full
import TDLean.Spectral.XirConstants

namespace TDLean.Spectral.FirstZeroT16

open Real
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.CoherenceSingularity (xir)

/-- ORACLE: spectral-theory/FirstZeroT16.v : pos768. `0 < 768` in `ℕ`. -/
theorem pos768 : (0 : ℕ) < 768 := by norm_num

/-- ORACLE: spectral-theory/FirstZeroT16.v : h16. `13/6144 = 13/8/768` as reals. -/
theorem h16 : (((13 / 6144 : ℚ)) : ℝ) = 13 / 8 / ((768 : ℕ) : ℝ) := by
  push_cast; norm_num

/-- The Rocq proof of `msum16_b` with `chk16` (`FirstZeroChk16.chk16_statement`) as a
hypothesis (`Imsum_sound`, read off the lower end). -/
theorem msum16_b_of_chk16 (hchk : FirstZeroChk16.chk16_statement) :
    (((195375 / 100000000 : ℚ)) : ℝ)
      ≤ CompositeQuad.msum (IntegrandLip.gint 16) 0 (13 / 8 / ((768 : ℕ) : ℝ)) 768 := by
  unfold FirstZeroChk16.chk16_statement at hchk
  split at hchk
  · rename_i i hi
    have H := XirSignChange.Imsum_sound 46 25 32 14 32 12 30 5 4 46 16 (13 / 6144) 768 i
      (by norm_num) hi
    have h2 : ((195375 / 100000000 : ℚ) : ℝ) ≤ ((i.ilo : ℚ) : ℝ) := by
      exact_mod_cast of_decide_eq_true hchk
    have e : (13 / 8 / ((768 : ℕ) : ℝ)) = 13 / 6144 := by push_cast; norm_num
    rw [e]
    have := H.1
    push_cast at this h2 ⊢
    linarith
  · cases hchk

/-- ORACLE: spectral-theory/FirstZeroT16.v : msum16_b.
The 768-panel midpoint sum of `gint 16` on `[0, 13/8]` is `≥ 0.00195375`, unconditional: Rocq's
`chk16` is `FirstZeroChk16.chk16` (kernel-checked). -/
theorem msum16_b :
    (((195375 / 100000000 : ℚ)) : ℝ)
      ≤ CompositeQuad.msum (IntegrandLip.gint 16) 0 (13 / 8 / ((768 : ℕ) : ℝ)) 768 :=
  msum16_b_of_chk16 FirstZeroChk16.chk16

/-- The Rocq route to `Ξ(16) < 0` (`xir_neg_of` with `Mfin_16`, `ET_ub`), from `chk16` as a
hypothesis. `xir_16_neg` instantiates it with `FirstZeroChk16.chk16`. -/
theorem xir_16_neg_of_chk16 (hchk : FirstZeroChk16.chk16_statement) : xir 16 < 0 := by
  refine XirSignChange.xir_neg_of 16 (13 / 8) 768 (61 / 10) (6 / 100000000) pos768
    (by norm_num) XirConstants.Mfin_16 XirConstants.ET_ub _ (msum16_b_of_chk16 hchk) ?_
    (by norm_num)
  push_cast
  norm_num

/-- ORACLE: spectral-theory/FirstZeroT16.v : xir_16_neg.
**`Ξ(16) < 0`**, unconditional, by the Rocq route (`msum16_b`, i.e. the kernel-checked `chk16`,
through `xir_neg_of`). The independent certificate is `FirstZeroChk16.xir_16_neg`. -/
theorem xir_16_neg : xir 16 < 0 := xir_16_neg_of_chk16 FirstZeroChk16.chk16

end TDLean.Spectral.FirstZeroT16
