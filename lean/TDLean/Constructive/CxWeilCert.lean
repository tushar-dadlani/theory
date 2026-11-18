/-
  TDLean.Constructive.CxWeilCert -- **W951: dual certificates for Weil positivity as finite data with a Boolean
  checker** (move 11, phase B).

  A certificate of the first generation (`Cx.PxCert`) is finite rational data: the parameters `Cx.PxPar` of the
  weight `Cx.pxR` (support `a`, `K` Weierstrass terms, the extension atoms, rounding, Taylor depth, `ε`), a Taylor
  degree `KE` for `e^{a}` and `e^{2a}`, an upper bound `lpiU` of `log π`, the near-zero index `k` and the
  breakpoints `xs` of the cover of `[0, T]`. **`Cx.pxCertChk q C : Bool`** checks: `a = q`, `ε > 0`, the global
  hypotheses (`Cx.pxGoodB`, `Cx.px_goodB`: Boolean form of `Cx.PxGood`), `2a ≤ log 2` by a Taylor bound
  (`Cx.pxHbB`), the near-zero check, all interval checks (`Cx.pxChkL`) and the tail check at `T = pxLast 0 xs`.

  **`Cx.px_cert_sound`**: `pxCertChk q C = true` ⇒ for every `f ∈ PWL q` with sorted knots,
  `ε·∫_ℝ |f̂|² ≤ 2·Re gWArith(|f̂|²)`; **`Cx.px_cert_nonneg`**: `0 ≤ Re gWArith`. `Cx.PWL.liftW` enlarges the
  support bound (`PWL q ⊆ PWL q'` for `q ≤ q'`; the spectral weight does not change).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiCover
import TDLean.Constructive.CxEulerVal
import TDLean.Constructive.CxWeilFamH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Global hypotheses as a Boolean -/

abbrev pxBd (a : Q) : Nat := R.bound (R.ofQ a)

/-- The decidable form of `Cx.PxGood` (with `e^{a}` by a Taylor polynomial of degree `KE` and `log π ≤ lpiU`). -/
def pxGoodB (D : PxPar) (KE : Nat) (lpiU : Q) : Bool :=
  decide (Q.Le 0 D.a) && (decide (2 * D.M ≤ D.NT) && (decide (Q.Le (tm (mq D.M) D.NT) D.eT) && (decide (1 ≤ D.M') &&
  (decide (Q.Le 0 D.eL) && (decide (2 * pxBd D.a ≤ KE) && (decide (Q.Le D.eL (tay D.a KE + -(tm (mq (pxBd D.a)) KE))) &&
  (decide (Q.Le (tay D.a KE + tm (mq (pxBd D.a)) KE) D.eH) && (expOK lpiU (kE lpiU) &&
  (decide (Q.Le piU (expLo lpiU (kE lpiU))) && decide (Q.Le D.c0L (-lpiU + -uQ + -(mq 3 * invSucc 3 * invSucc D.K))))))))))))

theorem px_goodB {D : PxPar} {KE : Nat} {lpiU : Q} (h : pxGoodB D KE lpiU = true) : PxGood D := by
  simp only [pxGoodB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hNT, heT, hM', heL, hK, hE1, hE2, hl1, hl2, hc⟩ := h
  have hl : R.Le R.lpi (R.ofQ lpiU) := lpi_hi hl1 hl2
  refine ⟨ha, hNT, heT, hM', R.le_trans (R.ofQ_le hE1) (R.exp_ofQ_ge D.a hK), R.le_trans (R.exp_ofQ_le D.a hK) (R.ofQ_le hE2),
    heL, ?_⟩
  refine R.le_trans (R.ofQ_le hc) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-lpiU + -uQ + -(mq 3 * invSucc 3 * invSucc D.K)))
    (e2 := .add (.add (.neg (.const lpiU)) (.neg (.const uQ))) (.neg (.const (mq 3 * invSucc 3 * invSucc D.K)))) fun v => Q.eqv_refl _))
    (R.add_le_add (R.add_le_add (R.neg_le_neg hl) (R.neg_le_neg eulerGamma_le)) (R.le_refl _)))

/-- `2a ≤ log 2` by `e^{2a} ≤ T_KE(2a) + M^KE/KE! ≤ 2`. -/
def pxHbB (a : Q) (KE : Nat) : Bool :=
  decide (2 * pxBd (a + a) ≤ KE) && decide (Q.Le (tay (a + a) KE + tm (mq (pxBd (a + a))) KE) (mq (1 + 1)))

theorem px_hbB {a : Q} {KE : Nat} (h : pxHbB a KE = true) : R.Le (R.ofQ (a + a)) (R.lnat 1) := by
  simp only [pxHbB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact lnat_geQ (R.le_trans (R.exp_ofQ_le (a + a) h.1) (R.ofQ_le h.2))

/-! ## The certificate and its checker -/

/-- **A dual certificate of the first generation** (W940–W941): parameters, the Taylor degree for `e^{a}`, `e^{2a}`, an
  upper bound for `log π`, the near-zero index and the breakpoints of the cover of `[0, T]`. -/
structure PxCert where
  D : PxPar
  KE : Nat
  lpiU : Q
  k : Nat
  xs : List Q

/-- **The checker**: the certificate is valid for the support `q`. -/
def pxCertChk (q : Q) (C : PxCert) : Bool :=
  decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
  (pxHbB C.D.a C.KE && (pxChk0 C.D C.k && (pxChkL C.D C.k (0 :: C.xs) && pxTailOK C.D (pxLast 0 C.xs)))))))

/-- A knot list with support in `[−q, q]` has support in `[−q', q']` for `q ≤ q'` (same spectral weight). -/
def PWL.liftW {q q' : Q} (f : PWL q) (h : Q.Le q q') : PWL q' :=
  ⟨f.K, f.s0, f.s1, fun p hp => Q.le_trans (f.sup p hp) h⟩

/-- **Soundness of a certificate of the first generation.** -/
theorem px_cert_sound {q : Q} {C : PxCert} (h : pxCertChk q C = true) (f : PWL q)
    (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ C.D.ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  simp only [pxCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq1, _, _, hG, hb, h0, hL, hT⟩ := h
  have G := px_goodB hG
  exact wb_pos (f.liftW hq1) G.ha hpos (px_hbB hb) C.D.K C.D.L C.D.ε
    (fun u => R.le_trans (px_all G C.xs h0 hL hT u) (R.le_of_eqv (R.eqv_symm (px_expl C.D.a C.D.K C.D.L u))))

/-- The margin of a passing certificate is positive. -/
theorem px_cert_eps {q : Q} {C : PxCert} (h : pxCertChk q C = true) : Q.Lt 0 C.D.ε := by
  simp only [pxCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1

/-- From the margin form: `0 ≤ Re W`. -/
theorem wc_nonneg_of {ε : Q} (hε : Q.Le 0 ε) {I W : R} (hI : R.Le (R.ofQ 0) I)
    (h : R.Le (R.ofQ ε * I) (R.ofQ (qr 2 0) * W)) : R.Le (R.ofQ 0) W := by
  have p : R.Le (R.ofQ 0) (R.ofQ ε * I) := R.mul_nonneg (R.ofQ_le hε) hI
  have h2 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (invSucc 1) by decide)) (R.le_trans p h)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.le_trans h2 (R.le_of_eqv ?_))
  exact RE.eqv [W] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qr 2 0)) (.var 0))) (e2 := .var 0) fun v => by qrc

/-- **`0 ≤ Re W(f ∗ f̃)`** for every `f ∈ PWL q` with sorted knots, from a passing certificate. -/
theorem px_cert_nonneg {q : Q} {C : PxCert} (h : pxCertChk q C = true) (f : PWL q)
    (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) : R.Le (R.ofQ 0) (gWArith f.spec.adm).re :=
  wc_nonneg_of (Q.le_of_lt (px_cert_eps h)) (wf_I0_nn f) (px_cert_sound h f hpos)

end Cx

end TDLean.Constructive
