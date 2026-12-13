/-
  TDLean.Spectral.ThirdZero

  ORACLE: spectral-theory/ThirdZero.v

  WHAT THE ROCQ FILE PROVES. `third_zero_exists`: some `22 < t < 26` has `XiC (½ + it) = 0` and
  the η collapse; `three_distinct_zeros_exist`: zeros in `(10, 16)`, `(16, 22)`, `(22, 26)`,
  each with `XiC = 0` and the collapse. From `Ξ(10) > 0 > Ξ(16)`, `Ξ(22) > 0 > Ξ(26)`.

  PORT. Both confirmed, same statements and proofs, unconditional (all four signs
  kernel-checked; `Ξ(26) < 0` is `ThirdZeroT26.xir_26_neg`).

  BEYOND ROCQ. `third_zero_exists_zeta`: the same zero with `ξ(½ + it) = 0` and `ζ(½ + it) = 0`
  (`ζ = TDLean.Zeta.zetaCont`). `ThirdZeroChk26.three_zeros_critical_line` already had three
  zeros of ζ with brackets `(14,15)`, `(15,22)`, `(22,26)`.

  FINDINGS. True as stated. The header's cost-curve table (margins and panel counts at
  t = 16, 22, 26) is commentary, consistent with the Lean certificates. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SecondZero
import TDLean.Spectral.ThirdZeroT26

namespace TDLean.Spectral.ThirdZero

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.EtaZetaStripC (ceta_partial ccollapses)

/-- `Ξ(22) · Ξ(26) < 0`, kernel-checked. -/
theorem xir_22_26_opp : xir 22 * xir 26 < 0 :=
  mul_neg_of_pos_of_neg SecondZeroT22.xir_22_pos ThirdZeroT26.xir_26_neg

/-- ORACLE: spectral-theory/ThirdZero.v : third_zero_exists.
Some `22 < t < 26` has `XiC (½ + it) = 0` and the η collapse. Unconditional. -/
theorem third_zero_exists :
    ∃ t, (22 < t ∧ t < 26) ∧ XiC (crit t) = 0 ∧ ccollapses (ceta_partial (crit t)) := by
  obtain ⟨t, ht, hX, -, hc⟩ :=
    CritLineZeroCollapse.crit_sign_change_gives_zero_collapse 22 26 (by norm_num) xir_22_26_opp
  exact ⟨t, ht, hX, hc⟩

/-- ORACLE: spectral-theory/ThirdZero.v : three_distinct_zeros_exist.
Zeros of `XiC (½ + i·)` in `(10, 16)`, `(16, 22)`, `(22, 26)`, each with the η collapse. -/
theorem three_distinct_zeros_exist :
    ∃ t1 t2 t3, (10 < t1 ∧ t1 < 16) ∧ (16 < t2 ∧ t2 < 22) ∧ (22 < t3 ∧ t3 < 26)
      ∧ XiC (crit t1) = 0 ∧ XiC (crit t2) = 0 ∧ XiC (crit t3) = 0
      ∧ ccollapses (ceta_partial (crit t1)) ∧ ccollapses (ceta_partial (crit t2))
      ∧ ccollapses (ceta_partial (crit t3)) := by
  obtain ⟨t1, h1, X1, c1⟩ := FirstZero.first_zero_exists
  obtain ⟨t2, h2, X2, c2⟩ := SecondZero.second_zero_exists
  obtain ⟨t3, h3, X3, c3⟩ := third_zero_exists
  exact ⟨t1, t2, t3, h1, h2, h3, X1, X2, X3, c1, c2, c3⟩

/-- Beyond Rocq. The third zero with `ξ(½ + it) = 0` and `ζ(½ + it) = 0`
(`ζ = TDLean.Zeta.zetaCont`). -/
theorem third_zero_exists_zeta :
    ∃ t, (22 < t ∧ t < 26) ∧ XiC (crit t) = 0 ∧ TDLean.FE.xi (1 / 2 + t * I) = 0 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0 ∧ ccollapses (ceta_partial (crit t)) :=
  FirstZero.crit_zero_payload 22 26 (by norm_num) xir_22_26_opp

end TDLean.Spectral.ThirdZero
