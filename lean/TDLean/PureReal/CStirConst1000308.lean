/-
  TDLean.PureReal.CStirConst1000308 -- **H268: `2.5064 ≤ C ≤ 2.5073`, the constant of Stirling's formula,
  with no axioms at all** (the parts of `TDLean.Constructive.CxStirConst1000` the height-308 chain uses).

  From `Γ(1001) = 1000!` as in the constructive module, with one change: the exponential `e^X`, `X ≈ 5911`, is evaluated
  as `(e^{X/32})^{32}` (five squarings, `C.stOK32`, `C.stir_box32`) instead of `(e^{X/16})^{16}`: the pure lower
  enclosure `expLo` at `X/16 ≈ 369.5` (about 770 Taylor steps) overflows the kernel stack, at `X/32 ≈ 185` it does not.
  The datum `C.stirD1000` is the constructive one.

  Guards: `TDLean/Audit/PureRealWave315.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirConst308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `x = 32 · (x/32)`. -/
theorem q_div32 (x : Q) : Q.Eqv x (qn 32 * (x * invSucc 31)) := by pring

/-- The thirty-second parts of `X₂ + ε` and `X₁ − ε`. -/
abbrev stZ2 (D : StirD) : Q := (stX2 D + rhoBd D.M) * invSucc 31
abbrev stZ1 (D : StirD) : Q := (stX1 D + -rhoBd D.M) * invSucc 31

/-- The checks of the Stirling datum with five squarings. -/
abbrev stOK32 (D : StirD) : Prop :=
  expOK D.l1 (kE D.l1) = true ∧ Q.Le (expHi D.l1 (kE D.l1)) (qn ((D.M + 1) * (D.M + 1))) ∧
  expOK D.l2 (kE D.l2) = true ∧ Q.Le (qn ((D.M + 1) * (D.M + 1))) (expLo D.l2 (kE D.l2)) ∧
  Q.Le 0 D.c1 ∧ Q.Le 0 D.c2 ∧
  expOK (stZ2 D) (kE (stZ2 D)) = true ∧
  Q.Le (D.c1 * sq2Q 5 (expHi (stZ2 D) (kE (stZ2 D)))) (qn (fact D.M)) ∧
  expOK (stZ1 D) (kE (stZ1 D)) = true ∧ Q.Le 0 (expLo (stZ1 D) (kE (stZ1 D))) ∧
  Q.Le (qn (fact D.M)) (D.c2 * sq2Q 5 (expLo (stZ1 D) (kE (stZ1 D))))

/-- **`c₁ ≤ C ≤ c₂`** for every datum passing the five-squaring checks. -/
theorem stir_box32 (D : StirD) (h : stOK32 D) : R.Le (R.ofQ D.c1) cStir ∧ R.Le cStir (R.ofQ D.c2) := by
  obtain ⟨hl1, hl2, hl3, hl4, hc1, hc2, hx2, hx2', hx1, hx1n', hx1'⟩ := h
  have hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (gpt D.M).re := gpt_re_ge (2 * 1 + 1) D.M
  have hS : R.Le (n1 (gpt D.M)) (R.ofQ (qn (D.M + 1))) := gpt_norm_le D.M
  have hG := gam_gpt_fact (2 * 1 + 1) D.M hd hS
  have hs := stirling_all (j := 1) hd hS
  -- `D.M! = C · exp(E)` with `E` real
  have him : R.Eqv (phk (gpt D.M) hd 0 + rhoA hd).im (R.ofQ 0) :=
    R.eqv_trans (R.add_respects (phk0_im_real hd (gpt_im D.M)) (rhoA_im_real hd (gpt_im D.M)))
      (RE.eqvQ [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (by decide +kernel))
  have hreal : R.Eqv (R.ofQ (qn (fact D.M))) (cStir * R.exp (phk (gpt D.M) hd 0 + rhoA hd).re) := by
    have e1 : Eqv (ofR (R.ofQ (qn (fact D.M)))) (ofR cStir * cexp (phk (gpt D.M) hd 0 + rhoA hd)) :=
      eqv_trans (eqv_symm hG) (eqv_trans hs (mul_respects stirC_real (eqv_refl _)))
    have e2 := e1.1
    refine R.eqv_trans e2 ?_
    have eM : R.Eqv (ofR cStir * cexp (phk (gpt D.M) hd 0 + rhoA hd)).re (cStir * (cexp (phk (gpt D.M) hd 0 + rhoA hd)).re) :=
      RE.eqvQ [cStir, (cexp (phk (gpt D.M) hd 0 + rhoA hd)).re, (cexp (phk (gpt D.M) hd 0 + rhoA hd)).im]
        (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1)) (by decide +kernel)
    refine R.eqv_trans eM (R.mul_respects (R.eqv_refl _) (R.eqv_trans (cexp_re_eqv _) ?_))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.cos_respects him) R.cos_zero)) ?_
    exact RE.eqvQ [R.exp (phk (gpt D.M) hd 0 + rhoA hd).re] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel)
  -- the real part of `φ`: `(D.M + ½)·½ log((D.M+1)²) − (D.M+1)`
  have harg := gpt_logarg D.M
  have hpos : R.PosBound ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) :=
    (R.posBound_of_ge _ (re_shift hd 0)).sumSq _
  have hlog : R.Le (R.ofQ D.l1) (R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) ∧ R.Le (R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) (R.ofQ D.l2) :=
    ⟨log_lo _ hl1 hl2 (R.le_of_eqv (R.eqv_symm harg)), log_hi _ hl3 (R.le_of_eqv harg) hl4⟩
  have hre : R.Eqv (gpt D.M).re (R.ofQ (qn (D.M + 1))) := gpt_re D.M
  have hL : R.Eqv (lzk (gpt D.M) hd 0).re (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) := by
    show R.Eqv (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) _) _
    exact R.mul_respects (R.eqv_refl _) (R.log_respects _ _ (R.eqv_refl _))
  have hph : R.Eqv (phk (gpt D.M) hd 0).re ((R.ofQ (qn (D.M + 1)) + -R.ofQ qhalf) * (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) + -R.ofQ (qn (D.M + 1))) :=
    R.eqv_trans (phk0_re_real hd (gpt_im D.M)) (R.add_respects (R.mul_respects (R.add_respects hre (R.eqv_refl _)) hL) (R.neg_respects hre))
  have hcoef : R.Le (R.ofQ 0) (R.ofQ (qn (D.M + 1)) + -R.ofQ qhalf) := R.sub_nonneg (R.ofQ_le (half_le_mq_succ' D.M))
  have hhalf : R.Le (R.ofQ 0) (R.ofQ qhalf) := R.ofQ_le (by unfold qhalf; decide)
  have hρ := rhoA_re_bd' hd (Y' := D.M) (R.le_of_eqv (R.eqv_symm hre))
  have hRe : R.Eqv (phk (gpt D.M) hd 0 + rhoA hd).re ((R.ofQ (qn (D.M + 1)) + -R.ofQ qhalf) * (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) + -R.ofQ (qn (D.M + 1)) + (rhoA hd).re) :=
    R.add_respects hph (R.eqv_refl _)
  have ecoef : R.Eqv (R.ofQ (qn D.M + qhalf)) (R.ofQ (qn (D.M + 1)) + -R.ofQ qhalf) :=
    RE.eqv [] (e1 := .const (qn D.M + qhalf)) (e2 := .add (.const (qn (D.M + 1))) (.neg (.const qhalf))) fun v => cstirc_re9 D
  -- `X₁ − ε ≤ Re E ≤ X₂ + ε`
  have hlo : R.Le (R.ofQ (stX1 D + -rhoBd D.M)) (phk (gpt D.M) hd 0 + rhoA hd).re := by
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (stX1 D + -rhoBd D.M))
      (e2 := .add (.add (.mul (.const (qn D.M + qhalf)) (.const (qhalf * D.l1))) (.neg (.const (qn (D.M + 1))))) (.const (-rhoBd D.M)))
      fun _ => Q.eqv_refl' _) (R.le_of_le_of_eqv ?_ (R.eqv_symm hRe))
    refine R.add_le_add (R.add_le_add ?_ (R.le_refl _)) (R.neg_le_of_abs_le hρ)
    refine R.le_of_eqv_of_le (R.mul_respects ecoef (ofQ_mul2 _ _)) (R.mul_le_mul_left hcoef (R.mul_le_mul_left hhalf hlog.1))
  have hhi : R.Le (phk (gpt D.M) hd 0 + rhoA hd).re (R.ofQ (stX2 D + rhoBd D.M)) := by
    refine R.le_of_le_of_eqv (R.le_of_eqv_of_le hRe ?_) (RE.eqv [] (e2 := .const (stX2 D + rhoBd D.M))
      (e1 := .add (.add (.mul (.const (qn D.M + qhalf)) (.const (qhalf * D.l2))) (.neg (.const (qn (D.M + 1))))) (.const (rhoBd D.M)))
      fun _ => Q.eqv_refl' _)
    refine R.add_le_add (R.add_le_add ?_ (R.le_refl _)) (R.le_trans (R.le_abs_self' _) hρ)
    refine R.le_of_le_of_eqv (R.mul_le_mul_left hcoef (R.mul_le_mul_left hhalf hlog.2)) (R.eqv_symm (R.mul_respects ecoef (ofQ_mul2 _ _)))
  have hx2n : Q.Le 0 (stZ2 D) := by
    exact of_decide_eq_true (xe_band (xe_band hx2).1).1
  have hx1n : Q.Le 0 (stZ1 D) := by
    exact of_decide_eq_true (xe_band (xe_band hx1).1).1
  have hC0 := cStir_nonneg
  -- `e^{X₂+ε} = (e^{Y₂})^{16}` and `e^{X₁−ε} = (e^{Y₁})^{16}`
  have e16a : R.Eqv (R.exp (R.ofQ (stX2 D + rhoBd D.M))) (R.sq2 5 (R.exp (R.ofQ (stZ2 D)))) :=
    R.eqv_trans (R.exp_respects (R.eqv_trans (R.ofQ_eqv (q_div32 _)) (ofQ_mul2 _ _))) (exp_sq2 5 _)
  have e16b : R.Eqv (R.exp (R.ofQ (stX1 D + -rhoBd D.M))) (R.sq2 5 (R.exp (R.ofQ (stZ1 D)))) :=
    R.eqv_trans (R.exp_respects (R.eqv_trans (R.ofQ_eqv (q_div32 _)) (ofQ_mul2 _ _))) (exp_sq2 5 _)
  have hup : R.Le (R.exp (R.ofQ (stX2 D + rhoBd D.M))) (R.ofQ (sq2Q 5 (expHi (stZ2 D) (kE (stZ2 D))))) :=
    R.le_of_eqv_of_le e16a (R.le_of_le_of_eqv (R.sq2_mono 5 (R.exp_nonneg _) (expEnc_spec hx2).2) (R.eqv_symm (sq2_ofQ 5 _)))
  have hdn : R.Le (R.ofQ (sq2Q 5 (expLo (stZ1 D) (kE (stZ1 D))))) (R.exp (R.ofQ (stX1 D + -rhoBd D.M))) :=
    R.le_of_eqv_of_le (sq2_ofQ 5 _) (R.le_of_le_of_eqv (R.sq2_mono 5 (R.ofQ_le hx1n') (expEnc_spec hx1).1) (R.eqv_symm e16b))
  have hpos2 : R.Le (R.ofQ (invSucc 0)) (R.exp (R.ofQ (stX2 D + rhoBd D.M))) :=
    one_le_exp_of (Q.le_of_le_of_eqv (Q.mul_nonneg hx2n (by decide : Q.Le 0 (qn 32))) (Q.eqv_symm' (Q.eqv_trans' (q_div32 _) (Q.mul_comm _ _))))
  have hpos1 : R.Le (R.ofQ (invSucc 0)) (R.exp (R.ofQ (stX1 D + -rhoBd D.M))) :=
    one_le_exp_of (Q.le_of_le_of_eqv (Q.mul_nonneg hx1n (by decide : Q.Le 0 (qn 32))) (Q.eqv_symm' (Q.eqv_trans' (q_div32 _) (Q.mul_comm _ _))))
  constructor
  · -- `c₁ e^{X₂+ε} ≤ M! = C e^{Re E} ≤ C e^{X₂+ε}`
    have h1 : R.Le (R.ofQ D.c1 * R.exp (R.ofQ (stX2 D + rhoBd D.M))) (R.ofQ (qn (fact D.M))) :=
      R.le_trans (R.mul_le_mul_left (R.ofQ_le hc1) hup)
        (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le hx2'))
    have h2 : R.Le (R.ofQ (qn (fact D.M))) (cStir * R.exp (R.ofQ (stX2 D + rhoBd D.M))) :=
      R.le_of_eqv_of_le hreal (R.mul_le_mul_left hC0 (R.exp_mono hhi))
    refine R.le_cancelS hpos2 ?_
    exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.le_trans h1 h2) (R.mul_comm _ _))
  · -- `C e^{X₁−ε} ≤ C e^{Re E} = M! ≤ c₂ e^{X₁−ε}`
    have h1 : R.Le (cStir * R.exp (R.ofQ (stX1 D + -rhoBd D.M))) (R.ofQ (qn (fact D.M))) :=
      R.le_of_le_of_eqv (R.mul_le_mul_left hC0 (R.exp_mono hlo)) (R.eqv_symm hreal)
    have h2 : R.Le (R.ofQ (qn (fact D.M))) (R.ofQ D.c2 * R.exp (R.ofQ (stX1 D + -rhoBd D.M))) :=
      R.le_trans (R.ofQ_le hx1') (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left (R.ofQ_le hc2) hdn))
    refine R.le_cancelS hpos1 ?_
    exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.le_trans h1 h2) (R.mul_comm _ _))

/-- `M = 1000`, the bracket `log(1001²) ∈ [13.8175095586, 13.8175095587]`, and `C ∈ [2.5064, 2.5073]`. -/
def stirD1000 : StirD :=
  ⟨1000, ⟨138175095586, 10000000000, by decide⟩, ⟨138175095587, 10000000000, by decide⟩,
    ⟨25064, 10000, by decide⟩, ⟨25073, 10000, by decide⟩⟩

set_option maxRecDepth 1000000 in
theorem stirD1000_ok : stOK32 stirD1000 := by decide +kernel

/-- **`2.5064 ≤ C ≤ 2.5073`** for the Stirling constant `C = stirC` (`Γ(w) = C e^{φ(w) + ρ(w)}`). -/
theorem stir_bracket :
    R.Le (R.ofQ ⟨25064, 10000, by decide⟩) cStir ∧ R.Le cStir (R.ofQ ⟨25073, 10000, by decide⟩) :=
  stir_box32 stirD1000 stirD1000_ok

end C

end TDLean.PureReal
