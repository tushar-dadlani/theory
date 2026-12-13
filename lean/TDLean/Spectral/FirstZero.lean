/-
  TDLean.Spectral.FirstZero

  ORACLE: spectral-theory/FirstZero.v

  WHAT THE ROCQ FILE PROVES. One theorem, `first_zero_exists`: some `t` with `10 < t < 16` has
  `XiC (½ + it) = 0` and `ccollapses (ceta_partial (½ + it))` (the alternating η partial sums at
  `½ + it` tend to `0`). Proof: `Ξ(10) > 0` (`FirstZeroT10.xir_10_pos`), `Ξ(16) < 0`
  (`FirstZeroT16.xir_16_neg`), then `CritLineZeroCollapse.crit_sign_change_gives_zero_collapse`.

  PORT. `first_zero_exists`: confirmed, same statement, same proof, unconditional (both signs
  are kernel-checked in Lean: `FirstZeroT10.xir_10_pos`, `FirstZeroT16.xir_16_neg`).

  WHICH OBJECT THE ZERO IS A ZERO OF. In Lean `XiC` is not a free-standing Rocq object:
  `RiemannXiEntire.XiC_eq_xi : XiC = TDLean.FE.xi`, the repository's Riemann
  `ξ(s) = s(s − 1)/2 · Λ(s)` with `Λ` the Mellin-defined completed zeta. And `ξ(½ + it) = 0`
  forces `ζ(½ + it) = 0` for the repository's from-scratch `ζ = TDLean.Zeta.zetaCont`
  (`SecondZeroChk22.zetaCont_zero_of_xir`, through `FE.xi_eq_zero_iff`,
  `FE.completedZeta_eq_zero_iff`), which agrees with mathlib's `riemannZeta` on `Re s > 0`,
  `s ≠ 1` (`Audit.BridgeMathlibRH.zetaCont_eq_riemannZeta`; the `riemannZeta` form is in
  `Audit/SpectralZerosMathlib.lean`). So the Rocq caveat that `XiC` is tied to `ζ` only on the
  real ray does NOT apply to the Lean `XiC`: the zero below is a genuine nontrivial zero of ζ.

  BEYOND ROCQ.
  * `crit_zero_payload`: from a sign change of `Ξ` on `(a, b)`, one `t` carrying all of
    `XiC (crit t) = 0`, `FE.xi (½ + it) = 0`, `zetaCont (½ + it) = 0` and the collapse.
  * `first_zero_exists_zeta`: the zero in `(10, 16)` with that full payload.
  * The bracket is not the sharpest in the repository: `CritLineZeroCollapse.zero_collapse_14_15`
    already places a zero in `(14, 15)`. Neither file proves the zero is unique in its bracket.

  FINDINGS. True as stated. "First" means first exhibited, not "the lowest zero": nothing here
  shows there is no zero in `(0, 10)`. Nothing about RH. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CritLineZeroCollapse
import TDLean.Spectral.FirstZeroT10
import TDLean.Spectral.FirstZeroT16

namespace TDLean.Spectral.FirstZero

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir crit_eq)
open TDLean.Spectral.EtaZetaStripC (ceta_partial ccollapses)

/-- Beyond Rocq. A sign change of `Ξ` on `(a, b)` gives one `t ∈ (a, b)` with `XiC (½ + it) = 0`,
`ξ(½ + it) = 0` (`ξ = TDLean.FE.xi`), `ζ(½ + it) = 0` (`ζ = TDLean.Zeta.zetaCont`) and the
η partial sums at `½ + it` collapsing. Conditional on the sign change. -/
theorem crit_zero_payload (a b : ℝ) (hab : a < b) (hs : xir a * xir b < 0) :
    ∃ t, (a < t ∧ t < b) ∧ XiC (crit t) = 0 ∧ TDLean.FE.xi (1 / 2 + t * I) = 0 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0 ∧ ccollapses (ceta_partial (crit t)) := by
  obtain ⟨t, ht, hX, -, hc⟩ :=
    CritLineZeroCollapse.crit_sign_change_gives_zero_collapse a b hab hs
  have hx : xir t = 0 := by
    have h := CoherenceSingularity.XiC_crit_eq t
    rw [hX] at h
    exact_mod_cast h.symm
  exact ⟨t, ht, hX, (ZeroCounting.xir_zero_iff_xi t).1 hx,
    SecondZeroChk22.zetaCont_zero_of_xir t hx, hc⟩

/-- `Ξ(10) · Ξ(16) < 0`, kernel-checked. -/
theorem xir_10_16_opp : xir 10 * xir 16 < 0 :=
  mul_neg_of_pos_of_neg FirstZeroT10.xir_10_pos FirstZeroT16.xir_16_neg

/-- ORACLE: spectral-theory/FirstZero.v : first_zero_exists.
**A zero of `XiC` on the critical line**: some `10 < t < 16` has `XiC (½ + it) = 0` and the
alternating partial sums at `½ + it` collapse. Unconditional (`XiC = TDLean.FE.xi`). -/
theorem first_zero_exists :
    ∃ t, (10 < t ∧ t < 16) ∧ XiC (crit t) = 0 ∧ ccollapses (ceta_partial (crit t)) := by
  obtain ⟨t, ht, hX, -, hc⟩ :=
    CritLineZeroCollapse.crit_sign_change_gives_zero_collapse 10 16 (by norm_num) xir_10_16_opp
  exact ⟨t, ht, hX, hc⟩

/-- Beyond Rocq. **A nontrivial zero of `ζ` on the critical line, with the full payload**:
some `10 < t < 16` has `XiC (½ + it) = 0`, `ξ(½ + it) = 0`, `ζ(½ + it) = 0`
(`ζ = TDLean.Zeta.zetaCont`) and the η collapse. -/
theorem first_zero_exists_zeta :
    ∃ t, (10 < t ∧ t < 16) ∧ XiC (crit t) = 0 ∧ TDLean.FE.xi (1 / 2 + t * I) = 0 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0 ∧ ccollapses (ceta_partial (crit t)) :=
  crit_zero_payload 10 16 (by norm_num) xir_10_16_opp

end TDLean.Spectral.FirstZero
