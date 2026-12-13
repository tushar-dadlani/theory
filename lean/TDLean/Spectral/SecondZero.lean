/-
  TDLean.Spectral.SecondZero

  ORACLE: spectral-theory/SecondZero.v

  WHAT THE ROCQ FILE PROVES. `second_zero_exists`: some `16 < t < 22` has `XiC (½ + it) = 0` and
  the η collapse; `two_distinct_zeros_exist`: zeros `t₁ ∈ (10, 16)`, `t₂ ∈ (16, 22)` (hence
  distinct), both with `XiC = 0` and the collapse. From the signs `Ξ(10) > 0`, `Ξ(16) < 0`,
  `Ξ(22) > 0` and `crit_sign_change_gives_zero_collapse`.

  PORT. Both confirmed, same statements and proofs, unconditional (the three signs are
  kernel-checked: `FirstZeroT10.xir_10_pos`, `FirstZeroT16.xir_16_neg`,
  `SecondZeroT22.xir_22_pos`).

  BEYOND ROCQ. `second_zero_exists_zeta`: the same zero with `ξ(½ + it) = 0` and
  `ζ(½ + it) = 0` for the repository's `ζ = TDLean.Zeta.zetaCont` (see `FirstZero` for why
  these are genuine zeros of ζ). The repository already had a zero in `(15, 22)`
  (`SecondZeroChk22.zetaCont_zero_15_22`).

  FINDINGS. True as stated. The Rocq header's cost discussion (margins `3.3·10⁻⁶` vs `1.6·10⁻⁸`)
  is commentary. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FirstZero
import TDLean.Spectral.SecondZeroT22

namespace TDLean.Spectral.SecondZero

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.EtaZetaStripC (ceta_partial ccollapses)

/-- `Ξ(16) · Ξ(22) < 0`, kernel-checked. -/
theorem xir_16_22_opp : xir 16 * xir 22 < 0 :=
  mul_neg_of_neg_of_pos FirstZeroT16.xir_16_neg SecondZeroT22.xir_22_pos

/-- ORACLE: spectral-theory/SecondZero.v : second_zero_exists.
Some `16 < t < 22` has `XiC (½ + it) = 0` and the η collapse. Unconditional. -/
theorem second_zero_exists :
    ∃ t, (16 < t ∧ t < 22) ∧ XiC (crit t) = 0 ∧ ccollapses (ceta_partial (crit t)) := by
  obtain ⟨t, ht, hX, -, hc⟩ :=
    CritLineZeroCollapse.crit_sign_change_gives_zero_collapse 16 22 (by norm_num) xir_16_22_opp
  exact ⟨t, ht, hX, hc⟩

/-- ORACLE: spectral-theory/SecondZero.v : two_distinct_zeros_exist.
Zeros `t₁ ∈ (10, 16)`, `t₂ ∈ (16, 22)` of `XiC (½ + i·)`, both with the η collapse. -/
theorem two_distinct_zeros_exist :
    ∃ t1 t2, (10 < t1 ∧ t1 < 16) ∧ (16 < t2 ∧ t2 < 22)
      ∧ XiC (crit t1) = 0 ∧ XiC (crit t2) = 0
      ∧ ccollapses (ceta_partial (crit t1)) ∧ ccollapses (ceta_partial (crit t2)) := by
  obtain ⟨t1, h1, X1, c1⟩ := FirstZero.first_zero_exists
  obtain ⟨t2, h2, X2, c2⟩ := second_zero_exists
  exact ⟨t1, t2, h1, h2, X1, X2, c1, c2⟩

/-- Beyond Rocq. The second zero with `ξ(½ + it) = 0` and `ζ(½ + it) = 0`
(`ζ = TDLean.Zeta.zetaCont`). -/
theorem second_zero_exists_zeta :
    ∃ t, (16 < t ∧ t < 22) ∧ XiC (crit t) = 0 ∧ TDLean.FE.xi (1 / 2 + t * I) = 0 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0 ∧ ccollapses (ceta_partial (crit t)) :=
  FirstZero.crit_zero_payload 16 22 (by norm_num) xir_16_22_opp

end TDLean.Spectral.SecondZero
