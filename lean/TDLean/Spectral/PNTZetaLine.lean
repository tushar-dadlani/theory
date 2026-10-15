/-
  TDLean.Spectral.PNTZetaLine

  ORACLE: spectral-theory/PNTZetaLine.v

  WHAT IS PROVED. The Rocq file names the zero-free line
  `ZeroFreeLine := ∀ t ≠ 0, zetaC (1 + it) ≠ 0` and proves it (`zero_free_line_holds`, from
  `ZetaLineNonzero.zetaC_line_nonzero`, the 3-4-1 route). It names Newman's Tauberian step
  `NewmanTransfer := ZeroFreeLine → pnt_theta` (unproved in Rocq) and derives from it:
  `pnt_theta` (`pnt_of_newman_transfer`), `pnt_theta ↔ ZeroFreeLine`
  (`pnt_iff_zfl_given_newman`), the primorial rate `log (N#)/N → 1`
  (`primorial_of_newman_transfer`), all bundled in `pnt_zeta_line_reduction`; and the
  converse `pnt_theta → ZeroFreeLine` (`zfl_of_pnt`), which ignores its hypothesis. All 6 Rocq
  results and both definitions are ported with their names.

  IDENTIFICATIONS (beyond Rocq).
  * `zeroFreeLine_iff`: `ZeroFreeLine ↔ ∀ t ≠ 0, TDLean.Zeta.zetaCont (1 + it) ≠ 0` (the
    domain proofs are automatic for `t ≠ 0`).
  * `newman_transfer_holds : NewmanTransfer`. In Lean `pnt_theta` is a theorem
    (`PrimorialChebyshev.pnt_theta_holds`, from the repository's PNT `TDLean.PNT.tendsto_theta`,
    proved by Newman's route in `TDLean.Newman`), so the implication holds because its
    conclusion does. Hence the Rocq reductions become unconditional:
    `pnt_iff_zfl` (`pnt_theta ↔ ZeroFreeLine`, both sides true) and `primorial_rate`.

  FINDINGS. All true as stated. `zfl_of_pnt` is vacuous as an implication (its conclusion is
  already a theorem), as the Rocq comment says. `newman_transfer_holds` is likewise vacuous as
  an implication: it does not isolate the Tauberian step, it holds because PNT is already
  proved; the analytic content is in `TDLean.PNT`/`TDLean.Newman`, not here. `ZeroFreeLine` is
  exactly non-vanishing of ζ on `Re s = 1`; nothing about zeros with `Re s < 1` or about RH.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaLineNonzero
import TDLean.Spectral.PrimorialChebyshev

namespace TDLean.Spectral.PNTZetaLine

open Filter Topology TDLean.Spectral.CZeta TDLean.Spectral.PrimorialChebyshev

/-- ORACLE (definition): spectral-theory/PNTZetaLine.v : ZeroFreeLine.
`zetaC (1 + it) ≠ 0` for every real `t ≠ 0`. -/
def ZeroFreeLine : Prop :=
  ∀ t : ℝ, t ≠ 0 → ∀ (H0 : 0 < (⟨1, t⟩ : ℂ).re) (H1 : 1 - (⟨1, t⟩ : ℂ) ≠ 0),
    zetaC ⟨1, t⟩ H0 H1 ≠ 0

/-- ORACLE: spectral-theory/PNTZetaLine.v : zero_free_line_holds.
The zero-free line holds (3-4-1 route, `ZetaLineNonzero.zetaC_line_nonzero`). -/
theorem zero_free_line_holds : ZeroFreeLine :=
  ZetaLineNonzero.zetaC_line_nonzero

/-- `ZeroFreeLine` is non-vanishing of the repository's ζ on `Re s = 1`, `s ≠ 1`. -/
theorem zeroFreeLine_iff :
    ZeroFreeLine ↔ ∀ t : ℝ, t ≠ 0 → TDLean.Zeta.zetaCont ⟨1, t⟩ ≠ 0 := by
  constructor
  · intro H t ht
    have H0 : 0 < (⟨1, t⟩ : ℂ).re := by simp
    have H1 : 1 - (⟨1, t⟩ : ℂ) ≠ 0 := fun h => ht (by
      simpa using (congrArg Complex.im h).symm)
    rw [← zetaC_eq_zetaCont _ H0 H1]; exact H t ht H0 H1
  · intro H t ht H0 H1
    rw [zetaC_eq_zetaCont]; exact H t ht

/-- ORACLE (definition): spectral-theory/PNTZetaLine.v : NewmanTransfer.
`ZeroFreeLine → pnt_theta`. -/
def NewmanTransfer : Prop := ZeroFreeLine → pnt_theta

/-- ORACLE: spectral-theory/PNTZetaLine.v : pnt_of_newman_transfer. -/
theorem pnt_of_newman_transfer : NewmanTransfer → pnt_theta :=
  fun Hnt => Hnt zero_free_line_holds

/-- ORACLE: spectral-theory/PNTZetaLine.v : zfl_of_pnt.
Vacuous as an implication: the conclusion is a theorem (`zero_free_line_holds`). -/
theorem zfl_of_pnt : pnt_theta → ZeroFreeLine :=
  fun _ => zero_free_line_holds

/-- ORACLE: spectral-theory/PNTZetaLine.v : pnt_iff_zfl_given_newman. -/
theorem pnt_iff_zfl_given_newman : NewmanTransfer → (pnt_theta ↔ ZeroFreeLine) :=
  fun Hnt => ⟨fun _ => zero_free_line_holds, fun _ => pnt_of_newman_transfer Hnt⟩

/-- ORACLE: spectral-theory/PNTZetaLine.v : primorial_of_newman_transfer.
Rocq's `Un_cv` read as `Tendsto` (`CoqReals.Un_cv_iff`). -/
theorem primorial_of_newman_transfer :
    NewmanTransfer →
      Tendsto (fun N : ℕ => Real.log (Nprimorial N : ℝ) / N) atTop (𝓝 1) :=
  fun Hnt => pnt_iff_primorial_rate.1 (pnt_of_newman_transfer Hnt)

/-- ORACLE: spectral-theory/PNTZetaLine.v : pnt_zeta_line_reduction. -/
theorem pnt_zeta_line_reduction :
    ZeroFreeLine ∧ (NewmanTransfer → pnt_theta) ∧
      (NewmanTransfer → (pnt_theta ↔ ZeroFreeLine)) ∧
      (NewmanTransfer →
        Tendsto (fun N : ℕ => Real.log (Nprimorial N : ℝ) / N) atTop (𝓝 1)) :=
  ⟨zero_free_line_holds, pnt_of_newman_transfer, pnt_iff_zfl_given_newman,
    primorial_of_newman_transfer⟩

/-! ## Beyond Rocq: the transfer holds because PNT is a theorem here -/

/-- `NewmanTransfer` holds (Rocq: open). Its conclusion `pnt_theta` is the repository's PNT
(`pnt_theta_holds`), so this is vacuous as an implication. -/
theorem newman_transfer_holds : NewmanTransfer := fun _ => pnt_theta_holds

/-- `θ(N)/N → 1` and `ζ(1 + it) ≠ 0` (`t ≠ 0`) are both theorems, hence equivalent. -/
theorem pnt_iff_zfl : pnt_theta ↔ ZeroFreeLine :=
  pnt_iff_zfl_given_newman newman_transfer_holds

/-- The primorial rate `log (N#)/N → 1`, unconditionally, with mathlib's `primorial`. -/
theorem primorial_rate :
    Tendsto (fun N : ℕ => Real.log (primorial N : ℝ) / N) atTop (𝓝 1) :=
  PrimorialChebyshev.primorial_rate

end TDLean.Spectral.PNTZetaLine
