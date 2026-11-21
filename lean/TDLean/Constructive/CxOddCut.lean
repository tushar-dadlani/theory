/-
  TDLean.Constructive.CxOddCut -- **W1145: certificates for the mean-zero class and its certified Weil frontier**
  (move 16, H2 option A).

  * **`Cx.FzCert`**: a generation-4 certificate with the prime cosine of `n = 2` (`Cx.FkCert`, `pr = true`) and the free
    atom `c₀·(−sin(2au)/u)` (`Cx.FzPar`); checker **`Cx.fzCertChk`**;
  * **`Cx.fz_cert_sound`**: `ε·∫_ℝ |f̂|² ≤ 2 Re gWArith(|f̂|²)` for every `f ∈ PWL q` with sorted knots and `∫ f = 0`
    (`Cx.PWL.MZ`), via `Cx.fk_allZ` (W1144) and `Cx.wb_posZ` (W1143);
  * `Cx.WPosZ q`: Weil positivity on the mean-zero class `PWLz(q)`; **`Cx.WCertZ`** = `old (C : WCertY)` | `v5 (C : FzCert)`,
    **`Cx.WCutZ q :⇔ ∃ q' ≥ q, ∃ C, wcChkZ q' C = true`**, **`Cx.wcutZ_of_wcutY`** (every full-class certificate is one for
    the smaller class), **`Cx.wcutZ_down`**, **`Cx.wcutZ_sound`** (uniform rational margin), **`Cx.wcutZ_wposZ`**.
  Not proved: completeness (conjecture; the numerics of move 16 H2 suggest the atom makes the pointwise dual complete for
  the mean-zero class), and any link to RH beyond "RH ⇒ every rung" (Weil). A rung `WCutZ q` is positivity on a class at
  one support; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddFk
import TDLean.Constructive.CxOddW
import TDLean.Constructive.CxWeilCutY

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A certificate for the mean-zero class.** -/
structure FzCert where
  C : FkCert
  O : FzPar

/-- The atom's coefficient `c₀`. -/
abbrev FzCert.c0 (Z : FzCert) : Q := fkq Z.C.D.P Z.O.c

/-- **The checker for the mean-zero class.** -/
def fzCertChk (q : Q) (Z : FzCert) : Bool :=
  decide (Q.Le q Z.C.D.a) && (decide (Q.Le Z.C.D.a q) && (decide (Q.Lt 0 Z.C.D.ε) && (pxGoodB Z.C.D Z.C.KE Z.C.lpiU &&
  (pyGoodB Z.C.D Z.C.G && (fkParOK Z.C.D Z.C.F && (fkDY Z.C.D.P Z.C.Y && (fkDX Z.C.D.P Z.C.D.L &&
  (decide (Q.Le (invSucc Z.C.k + invSucc Z.C.k) (fkq Z.C.D.P Z.C.dk)) && (Z.C.F.pr && (fkPrB Z.C && (fzOK Z.C.D Z.O &&
  (fzS0OK Z.C.D Z.O Z.C.k && (decide (Q.Le (mq (Z.O.Tt + 1)) (fkq Z.C.D.P (fkEnd 0 Z.C.bs))) &&
  (pzChk0 (fzDn Z.C.D Z.C.F Z.O) Z.C.Y Z.C.k && (fkChkCZ Z.C.D Z.C.G Z.C.F Z.O Z.C.Y Z.C.dk 0 Z.C.bs &&
  pzTailOK (fzDt Z.C.D Z.C.F Z.O) Z.C.Y (fkq Z.C.D.P (fkEnd 0 Z.C.bs)))))))))))))))))

/-- **Soundness**: a valid certificate gives Weil positivity with margin `ε` on the mean-zero class. -/
theorem fz_cert_sound {q : Q} {Z : FzCert} (h : fzCertChk q Z = true) (f : PWL q) (hz : f.MZ)
    (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ Z.C.D.ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  simp only [fzCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq1, _, _, hG, hP, hF, hY, hX, hdk, hp, hpr, hO, hs0, hTt, h0, hL, hT⟩ := h
  have G := px_goodB hG
  unfold fkPrB at hpr
  rw [hp] at hpr
  simp only [cond, Bool.and_eq_true, decide_eq_true_eq] at hpr
  obtain ⟨hb3, k1, k2, l1, l2⟩ := hpr
  have hk1 : R.Le (R.ofQ (fkq Z.C.D.P Z.C.F.kL)) wpK := R.le_trans (R.ofQ_le k1) wp_K_enc.1
  have hk2 : R.Le wpK (R.ofQ (fkq Z.C.D.P Z.C.F.kH)) := R.le_trans wp_K_enc.2 (R.ofQ_le k2)
  have hl1 : R.Le (R.ofQ (Z.C.F.pa + Z.C.F.pa)) (R.lnat 1) := R.le_trans (R.ofQ_le l1) wp_lnat1_enc.1
  have hl2 : R.Le (R.lnat 1) (R.ofQ (Z.C.F.pa + Z.C.F.pa) + R.ofQ (fkq Z.C.D.P Z.C.F.dl)) :=
    R.le_trans wp_lnat1_enc.2 (R.le_trans (R.ofQ_le l2) (R.le_of_eqv R.ofQ_add))
  have H : FkHypZ Z.C.D Z.C.G Z.C.F Z.O wpK (R.lnat 1) Z.C.Y := ⟨⟨G, hP, hF, hk1, hk2, hl1, hl2, hY, hX⟩, hO⟩
  exact wb_posZ (f.liftW hq1) hz G.ha hpos (wp_hb3B hb3) Z.C.D.K Z.C.D.L Z.C.Y Z.c0 Z.C.D.ε fun u =>
    R.le_trans (fk_allZ H hdk Z.C.bs h0 hs0 hL hT hTt u) (R.le_of_eqv (R.add_respects (R.add_respects
      (R.eqv_symm (pz_expl Z.C.D.a Z.C.D.K Z.C.D.L Z.C.Y u)) (R.eqv_refl _)) (R.eqv_refl _)))

theorem fz_cert_eps {q : Q} {Z : FzCert} (h : fzCertChk q Z = true) : Q.Lt 0 Z.C.D.ε := by
  simp only [fzCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1

/-- Assembling `fzCertChk` from its parts (for rung modules). -/
theorem fz_certChk_mk {q : Q} {Z : FzCert}
    (hs : (decide (Q.Le q Z.C.D.a) && (decide (Q.Le Z.C.D.a q) && (decide (Q.Lt 0 Z.C.D.ε) && (pxGoodB Z.C.D Z.C.KE Z.C.lpiU &&
      (pyGoodB Z.C.D Z.C.G && (fkParOK Z.C.D Z.C.F && (fkDY Z.C.D.P Z.C.Y && (fkDX Z.C.D.P Z.C.D.L &&
      (decide (Q.Le (invSucc Z.C.k + invSucc Z.C.k) (fkq Z.C.D.P Z.C.dk)) && (Z.C.F.pr && (fkPrB Z.C && (fzOK Z.C.D Z.O &&
      fzS0OK Z.C.D Z.O Z.C.k)))))))))))) = true)
    (hTt : decide (Q.Le (mq (Z.O.Tt + 1)) (fkq Z.C.D.P (fkEnd 0 Z.C.bs))) = true)
    (h0 : pzChk0 (fzDn Z.C.D Z.C.F Z.O) Z.C.Y Z.C.k = true) (hL : fkChkCZ Z.C.D Z.C.G Z.C.F Z.O Z.C.Y Z.C.dk 0 Z.C.bs = true)
    (hT : pzTailOK (fzDt Z.C.D Z.C.F Z.O) Z.C.Y (fkq Z.C.D.P (fkEnd 0 Z.C.bs)) = true) : fzCertChk q Z = true := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hs
  simp only [fzCertChk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hTt, h0, hL, hT, Bool.and_self]

/-- Glue lemmas for rung modules. -/
theorem fz_chunks_cons {D : PxPar} {G : PyPar} {F : FkPar} {O : FzPar} {Y : List WbY} {b : FkBlk} {xb dk x : Int} {c : List Int}
    {cs : List (List Int)} (h1 : fkChkLZ D G F O Y b xb dk (x :: c) = true)
    (h2 : fkChunksZ D G F O Y b xb dk (fkLast x c) cs = true) : fkChunksZ D G F O Y b xb dk x (c :: cs) = true := by
  simp only [fkChunksZ, h1, h2, Bool.and_self]

theorem fz_chkB_mk {D : PxPar} {G : PyPar} {F : FkPar} {O : FzPar} {Y : List WbY} {dk x : Int} {b : FkBlk}
    (h1 : fkBlkOK D G F x b = true) (h2 : fkChunksZ D G F O Y b x dk x b.cs = true) : fkChkBZ D G F O Y dk x b = true := by
  simp only [fkChkBZ, h1, h2, Bool.and_self]

theorem fz_chkC_cons {D : PxPar} {G : PyPar} {F : FkPar} {O : FzPar} {Y : List WbY} {dk x : Int} {b : FkBlk} {bs : List FkBlk}
    (h1 : fkChkBZ D G F O Y dk x b = true) (h2 : fkChkCZ D G F O Y dk (fkEndB x b.cs) bs = true) :
    fkChkCZ D G F O Y dk x (b :: bs) = true := by
  simp only [fkChkCZ, h1, h2, Bool.and_self]

/-! ## The frontier of the mean-zero class -/

/-- **Weil positivity on the mean-zero class** `PWLz(q) = {f ∈ PWL(q) : ∫ f = 0}` (sorted knots). -/
def WPosZ (q : Q) : Prop :=
  ∀ f : PWL q, f.MZ → (∀ p, p ∈ f.spec.L → Q.Le 0 p.1) → R.Le (R.ofQ 0) (gWArith f.spec.adm).re

theorem wposZ_of_wpos {q : Q} (h : WPos q) : WPosZ q := fun f _ hpos => h f hpos

theorem wposZ_down {q q' : Q} (h : Q.Le q' q) (hP : WPosZ q) : WPosZ q' := fun f hz hpos => hP (f.liftW h) hz hpos

/-- **A certificate for the mean-zero class**: any earlier one, or one with the atom. -/
inductive WCertZ where
  | old (C : WCertY)
  | v5 (Z : FzCert)

def wcChkZ (q : Q) : WCertZ → Bool
  | .old C => wcChkY q C
  | .v5 Z => fzCertChk q Z

def wcEpsZ : WCertZ → Q
  | .old C => wcEpsY C
  | .v5 Z => Z.C.D.ε

theorem wcZ_sound {q : Q} {C : WCertZ} (h : wcChkZ q C = true) (f : PWL q) (hz : f.MZ) (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ (wcEpsZ C) * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  cases C with
  | old C => exact wcY_sound h f hpos
  | v5 Z => exact fz_cert_sound h f hz hpos

theorem wcZ_eps {q : Q} {C : WCertZ} (h : wcChkZ q C = true) : Q.Lt 0 (wcEpsZ C) := by
  cases C with
  | old C => exact wcY_eps h
  | v5 Z => exact fz_cert_eps h

/-- **The certified Weil frontier of the mean-zero class.** `Σ⁰₁`. -/
def WCutZ (q : Q) : Prop := ∃ q' : Q, Q.Le q q' ∧ ∃ C : WCertZ, wcChkZ q' C = true

theorem wcutZ_iff {q : Q} : WCutZ q ↔ (WCutY q ∨ ∃ q' : Q, Q.Le q q' ∧ ∃ Z : FzCert, fzCertChk q' Z = true) := by
  constructor
  · rintro ⟨q', h1, C, hC⟩
    cases C with
    | old C => exact Or.inl ⟨q', h1, C, hC⟩
    | v5 Z => exact Or.inr ⟨q', h1, Z, hC⟩
  · rintro (⟨q', h1, C, hC⟩ | ⟨q', h1, Z, hC⟩)
    · exact ⟨q', h1, .old C, hC⟩
    · exact ⟨q', h1, .v5 Z, hC⟩

/-- **`PWLz ⊂ PWL`**: the full-class frontier lies inside the mean-zero one. -/
theorem wcutZ_of_wcutY {q : Q} (h : WCutY q) : WCutZ q := wcutZ_iff.2 (Or.inl h)

theorem wcutZ_of_chk {q : Q} {Z : FzCert} (h : fzCertChk q Z = true) : WCutZ q := ⟨q, Q.le_refl q, .v5 Z, h⟩

theorem wcutZ_down {q q' : Q} (h : Q.Le q' q) : WCutZ q → WCutZ q'
  | ⟨q'', h1, C, hC⟩ => ⟨q'', Q.le_trans h h1, C, hC⟩

/-- **Soundness with a uniform margin.** -/
theorem wcutZ_sound {q : Q} : WCutZ q → ∃ ε : Q, Q.Lt 0 ε ∧ ∀ f : PWL q, f.MZ → (∀ p, p ∈ f.spec.L → Q.Le 0 p.1) →
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re)
  | ⟨_, h1, C, hC⟩ => ⟨wcEpsZ C, wcZ_eps hC, fun f hz hpos => wcZ_sound hC (f.liftW h1) hz hpos⟩

/-- **`WCutZ q ⇒ P_z(q)`.** -/
theorem wcutZ_wposZ {q : Q} (h : WCutZ q) : WPosZ q := fun f hz hpos => by
  obtain ⟨ε, hε, hf⟩ := wcutZ_sound h
  exact wc_nonneg_of (Q.le_of_lt hε) (wf_I0_nn f) (hf f hz hpos)

end Cx

end TDLean.Constructive
