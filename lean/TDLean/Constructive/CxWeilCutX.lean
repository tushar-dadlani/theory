/-
  TDLean.Constructive.CxWeilCutX -- **W966: the certified Weil frontier with three certificate generations**
  (move 11, phase B).

  The cut `Cx.WCut` of W953 is defined over `Cx.WCert` (generations 1 and 2) and is not edited. Generation 3
  (`Cx.PzCert`, checker `Cx.pzCertChk`, W964: oscillatory pairs, period-reduced block starts) enters through a new
  certificate type with new constructors, **`Cx.WCertX`** = `old (C : WCert)` | `v3 (C : PzCert)` | `v3s (C : PsCert)`
  (`Cx.PsCert`: the same data checked by the second-order slope checker `Cx.psChkB`, W965), its checker
  **`Cx.wcChkX`**, and the cut **`Cx.WCutX q`** `:⇔ ∃ q' ≥ q, ∃ C : WCertX, wcChkX q' C = true` (`Σ⁰₁`).

  Proved: **`Cx.wcutX_iff`**: `WCutX q ↔ WCut q ∨ ∃ q' ≥ q, (∃ C₃, pzCertChk q' C₃ = true) ∨ (∃ C₃, psCertChk q' C₃ = true)`
  (so `WCutX` is exactly the disjunctive extension of `WCut`), `Cx.wcutX_of_wcut`, `Cx.wcutX_of_chk3`, `Cx.wcutX_of_chkS`, **`Cx.wcutX_down`** (downward closed),
  **`Cx.wcutX_sound`** (a uniform rational margin `ε > 0` with `ε·∫_ℝ |f̂|² ≤ 2·Re W(f ∗ f̃)` on `PWL q`),
  **`Cx.wcutX_wpos`**: `WCutX q ⇒ P(q)`.

  Not proved (as in W953): completeness of the certificates (a conjecture supported by the numerics of move 11) and
  Weil's criterion RH ⇔ `∀ a, P(a)`. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilCut
import TDLean.Constructive.CxPhiSlope

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A certificate of any of the three generations.** -/
inductive WCertX where
  | old (C : WCert)
  | v3 (C : PzCert)
  | v3s (C : PsCert)

/-- **The checker**: `C` is a valid certificate for the support `q`. -/
def wcChkX (q : Q) : WCertX → Bool
  | .old C => wcChk q C
  | .v3 C => pzCertChk q C
  | .v3s C => psCertChk q C

/-- The margin of a certificate. -/
def wcEpsX : WCertX → Q
  | .old C => wcEps C
  | .v3 C => C.D.ε
  | .v3s C => C.D.ε

theorem wcX_sound {q : Q} {C : WCertX} (h : wcChkX q C = true) (f : PWL q) (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ (wcEpsX C) * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  cases C with
  | old C => exact wc_sound h f hpos
  | v3 C => exact pz_cert_sound h f hpos
  | v3s C => exact ps_cert_sound h f hpos

theorem wcX_eps {q : Q} {C : WCertX} (h : wcChkX q C = true) : Q.Lt 0 (wcEpsX C) := by
  cases C with
  | old C => exact wc_eps h
  | v3 C => exact pz_cert_eps h
  | v3s C => exact ps_cert_eps h

/-- **The certified Weil frontier, three generations**: some certificate is valid for a support `q' ≥ q`. `Σ⁰₁`. -/
def WCutX (q : Q) : Prop := ∃ q' : Q, Q.Le q q' ∧ ∃ C : WCertX, wcChkX q' C = true

/-- **`WCutX` is the disjunctive extension of `WCut` by generation 3** (either checker of generation 3). -/
theorem wcutX_iff {q : Q} : WCutX q ↔ (WCut q ∨ ∃ q' : Q, Q.Le q q' ∧
    ((∃ C : PzCert, pzCertChk q' C = true) ∨ ∃ C : PsCert, psCertChk q' C = true)) := by
  constructor
  · rintro ⟨q', h1, C, hC⟩
    cases C with
    | old C => exact Or.inl ⟨q', h1, C, hC⟩
    | v3 C => exact Or.inr ⟨q', h1, Or.inl ⟨C, hC⟩⟩
    | v3s C => exact Or.inr ⟨q', h1, Or.inr ⟨C, hC⟩⟩
  · rintro (⟨q', h1, C, hC⟩ | ⟨q', h1, ⟨C, hC⟩ | ⟨C, hC⟩⟩)
    · exact ⟨q', h1, .old C, hC⟩
    · exact ⟨q', h1, .v3 C, hC⟩
    · exact ⟨q', h1, .v3s C, hC⟩

theorem wcutX_of_wcut {q : Q} (h : WCut q) : WCutX q := wcutX_iff.2 (Or.inl h)

theorem wcutX_of_chk3 {q : Q} {C : PzCert} (h : pzCertChk q C = true) : WCutX q := ⟨q, Q.le_refl q, .v3 C, h⟩

theorem wcutX_of_chkS {q : Q} {C : PsCert} (h : psCertChk q C = true) : WCutX q := ⟨q, Q.le_refl q, .v3s C, h⟩

/-- The cut is downward closed. -/
theorem wcutX_down {q q' : Q} (h : Q.Le q' q) : WCutX q → WCutX q'
  | ⟨q'', h1, C, hC⟩ => ⟨q'', Q.le_trans h h1, C, hC⟩

/-- **Soundness with a uniform margin.** -/
theorem wcutX_sound {q : Q} : WCutX q → ∃ ε : Q, Q.Lt 0 ε ∧ ∀ f : PWL q, (∀ p, p ∈ f.spec.L → Q.Le 0 p.1) →
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re)
  | ⟨_, h1, C, hC⟩ => ⟨wcEpsX C, wcX_eps hC, fun f hpos => wcX_sound hC (f.liftW h1) hpos⟩

/-- **`WCutX q ⇒ P(q)`.** -/
theorem wcutX_wpos {q : Q} (h : WCutX q) : WPos q := fun f hpos => by
  obtain ⟨ε, hε, hf⟩ := wcutX_sound h
  exact wc_nonneg_of (Q.le_of_lt hε) (wf_I0_nn f) (hf f hpos)

end Cx

end TDLean.Constructive
