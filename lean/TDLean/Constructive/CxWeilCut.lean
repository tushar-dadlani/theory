/-
  TDLean.Constructive.CxWeilCut -- **W953: the certified Weil frontier as a Σ⁰₁ lower cut** (move 11, phase B).

  `P(q)` (**`Cx.WPos q`**): `Re W(f ∗ f̃) ≥ 0` for every continuous piecewise-linear `f` with sorted rational knots in
  `[−q, q]` (`Cx.PWL q`), `W = gWArith` the arithmetic side of Weil's explicit formula. `P` is downward closed
  (`Cx.wpos_down`) but `Π⁰₁`: its supremum is not a real of the tower. Its certified part is a lower cut, modelled
  on `Cx.ZCut` (CxThetaCut):

  * a certificate (`Cx.WCert`) is finite rational data of either generation: `Cx.PxCert` (W951, interval checker
    of W940) or `Cx.PyCert` (W952, the faster block checker); **`Cx.wcChk q C : Bool`** checks it for the support `q`;
  * **`Cx.WCut q`** `:⇔ ∃ q' ≥ q, ∃ C, wcChk q' C = true`, a `Σ⁰₁` statement about rational data.

  Proved: **`Cx.wcut_down`** (downward closed), **`Cx.wcut_sound`**: `WCut q` ⇒ there is a rational `ε > 0` with
  `ε·∫_ℝ |f̂|² ≤ 2·Re W(f ∗ f̃)` for every `f ∈ PWL q` with sorted knots (a uniform margin), **`Cx.wcut_wpos`**:
  `WCut q ⇒ P(q)`. The first member `1/5` is in `Cx.CxWeilCut15` (`Cx.wcut_15`). So `WCut` is the lower cut of a
  left-c.e. lower real `a*_cert` with `a*_cert ≤ sup {q : P(q)}`.

  **Not proved (stated honestly).** Completeness, i.e. `P(q')` with a positive margin for some `q' > q` implies
  `WCut q` (Krein extension plus approximation: every margin admits a finite dual certificate), is a conjecture
  supported by the numerics of move 11 §2.3. Weil's criterion RH ⇔ `∀ a, P(a)` is classical and is not proved here
  (move 11 phase C would give RH ⇒ `∀ a, P(a)`). RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiFast

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`P(q)`**: Weil positivity for every piecewise-linear test function with sorted knots in `[−q, q]`. -/
def WPos (q : Q) : Prop :=
  ∀ f : PWL q, (∀ p, p ∈ f.spec.L → Q.Le 0 p.1) → R.Le (R.ofQ 0) (gWArith f.spec.adm).re

theorem wpos_down {q q' : Q} (h : Q.Le q' q) (hP : WPos q) : WPos q' := fun f hpos => hP (f.liftW h) hpos

/-- **A certificate of either generation.** -/
inductive WCert where
  | v1 (C : PxCert)
  | v2 (C : PyCert)

/-- **The checker**: `C` is a valid certificate for the support `q`. -/
def wcChk (q : Q) : WCert → Bool
  | .v1 C => pxCertChk q C
  | .v2 C => pyCertChk q C

/-- The margin of a certificate. -/
def wcEps : WCert → Q
  | .v1 C => C.D.ε
  | .v2 C => C.D.ε

theorem wc_sound {q : Q} {C : WCert} (h : wcChk q C = true) (f : PWL q) (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ (wcEps C) * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  cases C with
  | v1 C => exact px_cert_sound h f hpos
  | v2 C => exact py_cert_sound h f hpos

theorem wc_eps {q : Q} {C : WCert} (h : wcChk q C = true) : Q.Lt 0 (wcEps C) := by
  cases C with
  | v1 C => exact px_cert_eps h
  | v2 C => exact py_cert_eps h

/-- **The certified Weil frontier**: some certificate is valid for a support `q' ≥ q`. `Σ⁰₁`. -/
def WCut (q : Q) : Prop := ∃ q' : Q, Q.Le q q' ∧ ∃ C : WCert, wcChk q' C = true

theorem wcut_of_chk {q : Q} {C : WCert} (h : wcChk q C = true) : WCut q := ⟨q, Q.le_refl q, C, h⟩

/-- The cut is downward closed. -/
theorem wcut_down {q q' : Q} (h : Q.Le q' q) : WCut q → WCut q'
  | ⟨q'', h1, C, hC⟩ => ⟨q'', Q.le_trans h h1, C, hC⟩

/-- **Soundness with a uniform margin.** -/
theorem wcut_sound {q : Q} : WCut q → ∃ ε : Q, Q.Lt 0 ε ∧ ∀ f : PWL q, (∀ p, p ∈ f.spec.L → Q.Le 0 p.1) →
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re)
  | ⟨_, h1, C, hC⟩ => ⟨wcEps C, wc_eps hC, fun f hpos => wc_sound hC (f.liftW h1) hpos⟩

/-- **`WCut q ⇒ P(q)`.** -/
theorem wcut_wpos {q : Q} (h : WCut q) : WPos q := fun f hpos => by
  obtain ⟨ε, hε, hf⟩ := wcut_sound h
  exact wc_nonneg_of (Q.le_of_lt hε) (wf_I0_nn f) (hf f hpos)

/-- Assembling `pyCertChk` from its parts (for rung modules). -/
theorem py_certChk_mk {q : Q} {C : PyCert}
    (hs : (decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
      (pyGoodB C.D C.G && pxHbB C.D.a C.KE))))) = true)
    (h0 : pxChk0 C.D C.k = true) (hL : pyChkC C.D C.G C.k 0 C.bs = true) (hT : pxTailOK C.D (pyEnd 0 C.bs) = true) :
    pyCertChk q C = true := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
  simp only [pyCertChk, a1, a2, a3, a4, a5, a6, h0, hL, hT, Bool.and_self]

end Cx

end TDLean.Constructive
