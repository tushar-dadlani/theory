/-
  TDLean.Constructive.CxWeilCutY -- **W982: certificates of generation 4 (fixed-point slope checker, prime cosine of n = 2)
  and the certified Weil frontier with four generations** (move 11).

  * **`Cx.FkCert`**: the data of a generation-4 certificate (parameters `Cx.PxPar`, pairs, `Cx.PyPar`, fixed-point
    parameters `Cx.FkPar`, blocks `Cx.FkBlk`); checker **`Cx.fkCertChk`**. With `pr = false` it needs `2a ≤ log 2` (no prime
    term, `Cx.wb_pos3`, W962); with `pr = true` it needs `2a ≤ log 3` and the prime cosine `−wpK·cos(u log 2)` is part of the
    weight (`Cx.wb_pos3P`, W981), its constant and frequency enclosed by `Cx.wp_K_enc`, `Cx.wp_lnat1_enc`.
  * **`Cx.fk_cert_sound`**: `ε·∫_ℝ |f̂|² ≤ 2 Re gWArith(|f̂|²)` for every `f ∈ PWL q` with sorted knots.
  * **`Cx.WCertY`** = `old (C : WCertX)` | `v4 (C : FkCert)`, **`Cx.WCutY q :⇔ ∃ q' ≥ q, ∃ C, wcChkY q' C = true`**;
    **`Cx.wcutY_iff`** (`WCutY q ↔ WCutX q ∨ ∃ q' ≥ q, ∃ C, fkCertChk q' C = true`), **`Cx.wcutY_down`**,
    **`Cx.wcutY_sound`** (uniform rational margin), **`Cx.wcutY_wpos`** (`WCutY q ⇒ P(q)`).
  Not proved: completeness of the certificates (a conjecture supported by the numerics of move 11) and Weil's criterion
  RH ⇔ `∀ a, P(a)`. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiFk
import TDLean.Constructive.CxWeilCutX
import TDLean.Constructive.CxWeilPrimeW

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A dual certificate of generation 4.** -/
structure FkCert where
  D : PxPar
  Y : List WbY
  G : PyPar
  F : FkPar
  KE : Nat
  lpiU : Q
  k : Nat
  dk : Int
  bs : List FkBlk

/-- The support condition and the prime data: `pr = false`: `2a ≤ log 2`, `κ_L = 0`; `pr = true`: `2a ≤ log 3` and the
  enclosures of `wpK` and `log 2`. -/
def fkPrB (C : FkCert) : Bool :=
  cond C.F.pr (wpHb3B C.D.a C.KE && (decide (Q.Le (fkq C.D.P C.F.kL) wpKL) && (decide (Q.Le wpKH (fkq C.D.P C.F.kH)) &&
    (decide (Q.Le (C.F.pa + C.F.pa) wpLL) && decide (Q.Le wpLH (C.F.pa + C.F.pa + fkq C.D.P C.F.dl))))))
    (pxHbB C.D.a C.KE && (decide (C.F.kL = 0) && fkNn C.F.kH))

/-- **The checker of generation 4.** -/
def fkCertChk (q : Q) (C : FkCert) : Bool :=
  decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
  (pyGoodB C.D C.G && (fkParOK C.D C.F && (fkDY C.D.P C.Y && (fkDX C.D.P C.D.L &&
  (decide (Q.Le (invSucc C.k + invSucc C.k) (fkq C.D.P C.dk)) && (fkPrB C && (pzChk0 (fkDe C.D C.F) C.Y C.k &&
  (fkChkC C.D C.G C.F C.Y C.dk 0 C.bs && pzTailOK (fkDe C.D C.F) C.Y (fkq C.D.P (fkEnd 0 C.bs)))))))))))))

/-- **Soundness of a certificate of generation 4.** -/
theorem fk_cert_sound {q : Q} {C : FkCert} (h : fkCertChk q C = true) (f : PWL q)
    (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ C.D.ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  simp only [fkCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq1, _, _, hG, hP, hF, hY, hX, hdk, hpr, h0, hL, hT⟩ := h
  have G := px_goodB hG
  have hF' := hF
  simp only [fkParOK, Bool.and_eq_true, decide_eq_true_eq] at hF'
  have hdl : 0 ≤ C.F.dl := fkNn_t hF'.2.2.2.2.2.2.1
  have hpa : Q.Le 0 C.F.pa := hF'.2.2.2.2.2.2.2.1
  unfold fkPrB at hpr
  cases hp : C.F.pr
  · rw [hp] at hpr
    simp only [cond, Bool.and_eq_true, decide_eq_true_eq] at hpr
    obtain ⟨hb, hkL, hkH⟩ := hpr
    have hk1 : R.Le (R.ofQ (fkq C.D.P C.F.kL)) (R.ofQ 0) := by rw [hkL]; exact R.ofQ_le (Q.le_of_eqv (fkq_zero _))
    have hk2 : R.Le (R.ofQ 0) (R.ofQ (fkq C.D.P C.F.kH)) := R.ofQ_le (fkq_nn (fkNn_t hkH))
    have hl2 : R.Le (R.ofQ (C.F.pa + C.F.pa)) (R.ofQ (C.F.pa + C.F.pa) + R.ofQ (fkq C.D.P C.F.dl)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (C.F.pa + C.F.pa)) (e2 := .add (.const (C.F.pa + C.F.pa)) (.const 0))
        fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (fkq_nn hdl)))
    have H : FkHyp C.D C.G C.F (R.ofQ 0) (R.ofQ (C.F.pa + C.F.pa)) C.Y := ⟨G, hP, hF, hk1, hk2, R.le_refl _, hl2, hY, hX⟩
    exact wb_pos3 (f.liftW hq1) G.ha hpos (px_hbB hb) C.D.K C.D.L C.Y C.D.ε fun u =>
      R.le_trans (fk_all H hdk C.bs h0 hL hT u) (R.le_of_eqv (R.eqv_trans (R.eqv_trans (R.add_respects (R.eqv_refl _)
        (RE.eqv [R.cos (R.ofQ (C.F.pa + C.F.pa) * u)] (e1 := .neg (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by qrc))
        (RE.eqv [pzR C.D.a C.D.K C.D.L C.Y u] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc))
        (R.eqv_symm (pz_expl C.D.a C.D.K C.D.L C.Y u))))
  · rw [hp] at hpr
    simp only [cond, Bool.and_eq_true, decide_eq_true_eq] at hpr
    obtain ⟨hb3, k1, k2, l1, l2⟩ := hpr
    have hk1 : R.Le (R.ofQ (fkq C.D.P C.F.kL)) wpK := R.le_trans (R.ofQ_le k1) wp_K_enc.1
    have hk2 : R.Le wpK (R.ofQ (fkq C.D.P C.F.kH)) := R.le_trans wp_K_enc.2 (R.ofQ_le k2)
    have hl1 : R.Le (R.ofQ (C.F.pa + C.F.pa)) (R.lnat 1) := R.le_trans (R.ofQ_le l1) wp_lnat1_enc.1
    have hl2 : R.Le (R.lnat 1) (R.ofQ (C.F.pa + C.F.pa) + R.ofQ (fkq C.D.P C.F.dl)) :=
      R.le_trans wp_lnat1_enc.2 (R.le_trans (R.ofQ_le l2) (R.le_of_eqv R.ofQ_add))
    have H : FkHyp C.D C.G C.F wpK (R.lnat 1) C.Y := ⟨G, hP, hF, hk1, hk2, hl1, hl2, hY, hX⟩
    exact wb_pos3P (f.liftW hq1) G.ha hpos (wp_hb3B hb3) C.D.K C.D.L C.Y C.D.ε fun u =>
      R.le_trans (fk_all H hdk C.bs h0 hL hT u) (R.le_of_eqv (R.add_respects (R.eqv_symm (pz_expl C.D.a C.D.K C.D.L C.Y u))
        (R.eqv_refl _)))

theorem fk_cert_eps {q : Q} {C : FkCert} (h : fkCertChk q C = true) : Q.Lt 0 C.D.ε := by
  simp only [fkCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1

/-- Assembling `fkCertChk` from its parts (for rung modules). -/
theorem fk_certChk_mk {q : Q} {C : FkCert}
    (hs : (decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
      (pyGoodB C.D C.G && (fkParOK C.D C.F && (fkDY C.D.P C.Y && (fkDX C.D.P C.D.L &&
      (decide (Q.Le (invSucc C.k + invSucc C.k) (fkq C.D.P C.dk)) && fkPrB C))))))))) = true)
    (h0 : pzChk0 (fkDe C.D C.F) C.Y C.k = true) (hL : fkChkC C.D C.G C.F C.Y C.dk 0 C.bs = true)
    (hT : pzTailOK (fkDe C.D C.F) C.Y (fkq C.D.P (fkEnd 0 C.bs)) = true) : fkCertChk q C = true := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hs
  simp only [fkCertChk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h0, hL, hT, Bool.and_self]

/-- Glue lemmas for rung modules. -/
theorem fk_chunks_cons {D : PxPar} {G : PyPar} {F : FkPar} {Y : List WbY} {b : FkBlk} {xb dk x : Int} {c : List Int}
    {cs : List (List Int)} (h1 : fkChkL D G F Y b xb dk (x :: c) = true) (h2 : fkChunks D G F Y b xb dk (fkLast x c) cs = true) :
    fkChunks D G F Y b xb dk x (c :: cs) = true := by
  simp only [fkChunks, h1, h2, Bool.and_self]

theorem fk_chkB_mk {D : PxPar} {G : PyPar} {F : FkPar} {Y : List WbY} {dk x : Int} {b : FkBlk} (h1 : fkBlkOK D G F x b = true)
    (h2 : fkChunks D G F Y b x dk x b.cs = true) : fkChkB D G F Y dk x b = true := by
  simp only [fkChkB, h1, h2, Bool.and_self]

theorem fk_chkC_cons {D : PxPar} {G : PyPar} {F : FkPar} {Y : List WbY} {dk x : Int} {b : FkBlk} {bs : List FkBlk}
    (h1 : fkChkB D G F Y dk x b = true) (h2 : fkChkC D G F Y dk (fkEndB x b.cs) bs = true) : fkChkC D G F Y dk x (b :: bs) = true := by
  simp only [fkChkC, h1, h2, Bool.and_self]

/-! ## The frontier with four generations -/

/-- **A certificate of any generation.** -/
inductive WCertY where
  | old (C : WCertX)
  | v4 (C : FkCert)

def wcChkY (q : Q) : WCertY → Bool
  | .old C => wcChkX q C
  | .v4 C => fkCertChk q C

def wcEpsY : WCertY → Q
  | .old C => wcEpsX C
  | .v4 C => C.D.ε

theorem wcY_sound {q : Q} {C : WCertY} (h : wcChkY q C = true) (f : PWL q) (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ (wcEpsY C) * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  cases C with
  | old C => exact wcX_sound h f hpos
  | v4 C => exact fk_cert_sound h f hpos

theorem wcY_eps {q : Q} {C : WCertY} (h : wcChkY q C = true) : Q.Lt 0 (wcEpsY C) := by
  cases C with
  | old C => exact wcX_eps h
  | v4 C => exact fk_cert_eps h

/-- **The certified Weil frontier, four generations**: some certificate is valid for a support `q' ≥ q`. `Σ⁰₁`. -/
def WCutY (q : Q) : Prop := ∃ q' : Q, Q.Le q q' ∧ ∃ C : WCertY, wcChkY q' C = true

/-- **`WCutY` is the disjunctive extension of `WCutX` by generation 4.** -/
theorem wcutY_iff {q : Q} : WCutY q ↔ (WCutX q ∨ ∃ q' : Q, Q.Le q q' ∧ ∃ C : FkCert, fkCertChk q' C = true) := by
  constructor
  · rintro ⟨q', h1, C, hC⟩
    cases C with
    | old C => exact Or.inl ⟨q', h1, C, hC⟩
    | v4 C => exact Or.inr ⟨q', h1, C, hC⟩
  · rintro (⟨q', h1, C, hC⟩ | ⟨q', h1, C, hC⟩)
    · exact ⟨q', h1, .old C, hC⟩
    · exact ⟨q', h1, .v4 C, hC⟩

theorem wcutY_of_wcutX {q : Q} (h : WCutX q) : WCutY q := wcutY_iff.2 (Or.inl h)

theorem wcutY_of_chk4 {q : Q} {C : FkCert} (h : fkCertChk q C = true) : WCutY q := ⟨q, Q.le_refl q, .v4 C, h⟩

/-- The cut is downward closed. -/
theorem wcutY_down {q q' : Q} (h : Q.Le q' q) : WCutY q → WCutY q'
  | ⟨q'', h1, C, hC⟩ => ⟨q'', Q.le_trans h h1, C, hC⟩

/-- **Soundness with a uniform margin.** -/
theorem wcutY_sound {q : Q} : WCutY q → ∃ ε : Q, Q.Lt 0 ε ∧ ∀ f : PWL q, (∀ p, p ∈ f.spec.L → Q.Le 0 p.1) →
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re)
  | ⟨_, h1, C, hC⟩ => ⟨wcEpsY C, wcY_eps hC, fun f hpos => wcY_sound hC (f.liftW h1) hpos⟩

/-- **`WCutY q ⇒ P(q)`.** -/
theorem wcutY_wpos {q : Q} (h : WCutY q) : WPos q := fun f hpos => by
  obtain ⟨ε, hε, hf⟩ := wcutY_sound h
  exact wc_nonneg_of (Q.le_of_lt hε) (wf_I0_nn f) (hf f hpos)

end Cx

end TDLean.Constructive
