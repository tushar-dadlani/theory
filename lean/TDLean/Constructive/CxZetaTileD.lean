/-
  TDLean.Constructive.CxZetaTileD -- **W777: the derivative of `(s − 1) ζ(s)` on a rectangle, from the Taylor
  expansion of a tile.**

  The tile certificate of W760 (`Cx.zgBox4`) encloses `G(s) = (s − 1) ζ(s)` on a rectangle: a Taylor polynomial
  `P` with coefficient boxes, and an error bound `Cx.ztErr4`. This file gets `G′` from the same data.

  * `Cx.ztile_err4`: `‖G(s) − P(s − c)‖ ≤ ztErr4` on the rectangle, `P` with the exact coefficients `Cx.g4cf`
    (the proof of `Cx.zetaG_box4`, stopped before the coefficients are enclosed); `Cx.g4cf_box`: the exact
    coefficients lie in the boxes of the expansion.
  * `Cx.hornDB`, `Cx.hornDB_spec`: Horner's rule for `P′` on boxes.
  * `Cx.Gz_deriv_err`: Cauchy's estimate (`Cx.deriv_err_pt`) for the total `G` (`Cx.Gz` of `CxZetaChain`): if
    `‖G − P‖ ≤ 1/(A+1)` on a disc of radius `4/(m+1)` then `‖G′ − P′‖ ≤ 8(m+1)/(A+1)` at its centre.
  * **`Cx.ztileD_box`**: `G′(x) ∈ hornDB + errB` for every `x` of a rectangle, when `‖G − P‖ ≤ 1/(A+1)` on a
    rectangle that contains it widened by `Cx.dbR m`.
  * `Cx.gz_err_up`, `Cx.gz_err_sym`: that bound from the rectangle check `Cx.zgOK4`, in the upper half plane and,
    for a real centre, across the real axis (`Cx.g4cf_real`: the coefficients are real; `Cx.ztile_err4_low`:
    reflection). The rectangle check itself asks for `Im s ≥ 0`.
  * **`Cx.zlogd_split`**: `ζ′/ζ = G′/G − 1/(s − 1)`.

  Scope: tools. No expansion is instantiated here and no value of `ζ′/ζ` is certified; the conditions `RQ515`
  and `TQ515` of W775 are not proved here. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaTile4
import TDLean.Constructive.CxZetaChain
import TDLean.Constructive.CxEFShift
import TDLean.Constructive.CxZetaConj
import TDLean.Constructive.CxZetaEps
import TDLean.Constructive.CxXiConj
import TDLean.Constructive.CxGammaScale
import TDLean.Constructive.CxZetaLogDeriv
import TDLean.Constructive.CxWindPoly
import TDLean.Constructive.CxSpeiserSign
import TDLean.Constructive.CxCE

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace Cx

/-! ## The error of the Taylor polynomial, as a norm -/

theorem err_of_split {G P E : Cx} {q : Q} (h : Eqv G (P + E)) (hE : R.Le (norm E) (R.ofQ q)) :
    R.Le (norm (G + -P)) (R.ofQ q) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects h (eqv_refl _)) (CE.eqv [P, E]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
    (fun v => by cering) (fun v => by cering)))) hE

section Tile

variable {s : Cx} {σ1 σ2 τ1 τ2 : Q} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
  (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ τ2))

include hx1 hx2 ht1 ht2

set_option linter.unusedSectionVars false

/-- **`‖(s − 1) ζ_E(s) − P(s − c)‖ ≤ ztErr4`** on the rectangle: the Taylor polynomial `P` of the expansion,
  with exact coefficients `g4cf`. (The proof of `zetaG_box4`, stopped before the coefficients are enclosed.) -/
theorem zetaG_err4 (T : ZT) (h : zgOK4 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T)
    (a : Apart0 (s + -ofR (R.ofQ 1))) {K j : Nat} (hD : DBound (fun m => emterm s (T.D.N0 + 1 + m)) K j) :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * zetaE T.D.N0 s a hD + -psumN (g4cf T.c T.D.N0) (s + -cqc T.c) T.K))
      (R.ofQ (ztErr4 σ1 σ2 τ1 τ2 T)) := by
  simp only [zgOK4, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hσ, hτ⟩, hc1⟩, hc2⟩, hSq⟩, hN0⟩, hxm⟩, hEo⟩, hEo4⟩ := h
  have hE : R.Le (R.exp (R.ofQ T.xm)) (R.ofQ (ztE T)) := (expEnc_spec hEo).2
  have hE4 : R.Le (R.exp (R.ofQ (ztXm4 σ1 T))) (R.ofQ (ztE4 σ1 T)) := (expEnc_spec hEo4).2
  have hnd := norm_del3 hx1 hx2 ht1 ht2 T.c
  have hdel := del_box3 hx1 hx2 ht1 ht2 T.c
  have hsB := norm_s3 hx1 hx2 ht1 ht2 hσ hτ
  have hS' : R.Le (norm s) (R.ofQ (mq T.D.S)) := R.le_trans hsB (R.ofQ_le hSq)
  have hbn : ∀ n, n ≤ T.D.N0 + 1 → InZB (npow (cqc T.c) n) (T.D.bs.getD n zb0) := fun n hn =>
    tchk_c hc1 hc2 (ztTerms_pt hall n hn)
  have hln : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.ofQ (T.D.ds.getD n td0).l1) (R.lnat n) ∧
      R.Le (R.lnat n) (R.ofQ (T.D.ds.getD n td0).l2) := fun n hn => tchk_l (ztTerms_pt hall n hn)
  have hl2 : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.lnat n) (R.ofQ (zdD T.D).l2) := fun n hn =>
    R.le_trans (R.lnat_le hn) (hln (T.D.N0 + 1) (Nat.le_refl _)).2
  have htk : ∀ n, n ≤ T.D.N0 + 1 → ∀ k, InZB (tcf T.c n k) (tkB T.D n k) := fun n hn k =>
    trB_spec (hbn n hn) (lamI_spec (hln n hn).1 (hln n hn).2 k)
  have hhs : ∀ k, InZB (hcf T.c k T.D.N0) (hsK T k) := fun k => by
    by_cases hk : k ≤ T.K
    · rw [hsK, if_pos hk]
      exact hs_spec T.D.N0 (fun n hn k _ => htk n (Nat.le_succ_of_le hn) k) (ztTerms_step hall) k hk
    · rw [hsK, if_neg hk]
      exact hcB_spec k T.D.N0 fun n hn => htk n (Nat.le_succ_of_le hn) k
  have hq : ∀ k, InZB (qcf T.c T.D.N0 k) (qkB T k) := fun k =>
    inZB_add (hhs k)
      (inZB_mulC (qcR (invSucc 1)) (htk _ (Nat.le_refl _) k))
  have htkN : ∀ k, InZB (tcf T.c (T.D.N0 + 1) k) (tkB T.D (T.D.N0 + 1) k) := htk _ (Nat.le_refl _)
  have ht2c : ∀ k, InZB (t2cf T.c (T.D.N0 + 1) k) (t2B T k) := fun k =>
    inZB_add (inZB_mulC T.c (htkN k)) (qsh_box htkN k)
  have hPerr : R.Le (norm (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))
      (R.ofQ (ztPerr T)) :=
    term_tay hnd (hl2 _ (Nat.le_refl _)) hxm hE (norm_le_of_box (hbn _ (Nat.le_refl _)))
  have hHerr : R.Le (norm (zsum s T.D.N0 + -psumN (fun k => hcf T.c k T.D.N0) (s + -cqc T.c) T.K))
      (R.ofQ (ztHerr T)) :=
    head_tay hnd hxm hE T.D.N0 (fun n hn => hbn n (Nat.le_succ_of_le hn)) (fun n hn => hl2 n (Nat.le_succ_of_le hn))
  have hm1 := sm1_box3 hx1 hx2 ht1 ht2
  have htop : R.Le (norm (qcf T.c T.D.N0 T.K * pow (s + -cqc T.c) (T.K + 1)))
      (R.ofQ (bxNrm (qkB T T.K) * qpw (ztDd σ1 σ2 τ1 τ2 T.c) (T.K + 1))) :=
    nmul (norm_le_of_box (hq T.K)) (norm_pow_le hnd _)
  have hQe : R.Le (norm ((zsum s T.D.N0 + ofR (R.ofQ (invSucc 1)) * npow s (T.D.N0 + 1)) +
      -psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K)) (R.ofQ (ztHerr T + Q.abs (invSucc 1) * ztPerr T)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans
      (psumN_add (fun k => hcf T.c k T.D.N0) (fun k => ofR (R.ofQ (invSucc 1)) * tcf T.c (T.D.N0 + 1) k) _ T.K)
      (add_respects (eqv_refl _) (psumN_smul _ _ _ _))))) (tl_qerr _ _ _ _ _)))
      (nadd hHerr (nmul (nofQ _) hPerr))
  have hEr : R.Le (norm ((s + -ofR (R.ofQ 1)) * ((zsum s T.D.N0 + ofR (R.ofQ (invSucc 1)) * npow s (T.D.N0 + 1)) +
      -psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K) + cqc (qcR (mq (T.D.N0 + 1 + 1))) *
        (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)))
      (R.ofQ (bxNrm (sm1Box3 σ1 σ2 τ1 τ2) * (ztHerr T + Q.abs (invSucc 1) * ztPerr T) +
        qcNrm (qcR (mq (T.D.N0 + 1 + 1))) * ztPerr T)) :=
    nadd (nmul (norm_le_of_box hm1) hQe) (nmul (norm_cqc _) hPerr)
  -- the folded third term
  have hE3 : R.Le (norm (ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) *
      ((t2cf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1) +
        (s + -ofR (R.ofQ 1)) * (tcf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1))) +
        (s + -ofR (R.ofQ 1)) * (s * (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))))))
      (R.ofQ (zt3Err σ1 σ2 τ1 τ2 T)) :=
    nmul (nofQ _) (nmul (nofQ _) (nadd (nadd (nmul (norm_le_of_box (ht2c T.K)) (norm_pow_le hnd _))
      (nmul (norm_le_of_box hm1) (nmul (norm_le_of_box (htkN T.K)) (norm_pow_le hnd _))))
      (nmul (norm_le_of_box hm1) (nmul hsB hPerr))))
  have hms : Eqv ((s + -ofR (R.ofQ 1)) * (s * npow s (T.D.N0 + 1)))
      (((psumN (t3cf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K +
        t2cf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1)) +
        (s + -ofR (R.ofQ 1)) * (tcf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1))) +
        (s + -ofR (R.ofQ 1)) * (s * (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))) :=
    eqv_trans (t4_T3b _ _ _ (psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)) (add_respects
      (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm (tl_split s (cqc T.c))) (eqv_refl _))
        (psumN_mul_lin (cqc T.c) (s + -cqc T.c) (tcf T.c (T.D.N0 + 1)) T.K)))
        (eqv_trans (mul_add _ _ _) (add_respects (eqv_trans (mul_respects (tl_m1 s T.c) (eqv_refl _))
          (psumN_mul_lin (cqc (T.c.1 + -1, T.c.2)) (s + -cqc T.c) (t2cf T.c (T.D.N0 + 1)) T.K)) (eqv_refl _))))
      (eqv_refl _))
  have hmT : Eqv ((s + -ofR (R.ofQ 1)) * ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (T.D.N0 + 1)))
      (psumN (fun k => ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) * t3cf T.c (T.D.N0 + 1) k))
          (s + -cqc T.c) T.K +
        ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) *
          ((t2cf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1) +
            (s + -ofR (R.ofQ 1)) * (tcf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1))) +
            (s + -ofR (R.ofQ 1)) * (s * (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))))) :=
    eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (npow_succ_s s _)))
      (eqv_trans (t4_T3a _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hms))
        (eqv_trans (t4_T3c _ _ _ _ _ _) (add_respects (eqv_symm (eqv_trans
          (psumN_smul (ofR (R.ofQ (invSucc 11)))
            (fun k => ofR (R.ofQ (invSucc (T.D.N0 + 1))) * t3cf T.c (T.D.N0 + 1) k) _ T.K)
          (mul_respects (eqv_refl _) (psumN_smul _ (t3cf T.c (T.D.N0 + 1)) _ T.K)))) (eqv_refl _)))))
  -- the tail
  have hMod : R.Le (R.exp (-(s.re * R.lnat (T.D.N0 + 1)))) (R.ofQ ((zdD T.D).p2 * ztE4 σ1 T)) :=
    mod_shift (c1 := T.c.1) (dd := qmx 0 (T.c.1 + -σ1))
      (R.le_trans (zx_sub_hi (R.le_refl _) hx1) (R.ofQ_le (qmx_right _ _))) (R.ofQ_le (qmx_left _ _))
      (R.lnat_nonneg _) (hl2 _ (Nat.le_refl _)) (rup_ge _ _) hE4
      (tchk_mod hc1 (ztTerms_pt hall (T.D.N0 + 1) (Nat.le_refl _)))
  have hTl := tail_fac hS' (R.le_trans (R.ofQ_le hσ) hx1) hN0 a (norm_emS_le4 hsB) hD hMod
  have hmD : R.Le (norm ((s + -ofR (R.ofQ 1)) * dLim (fun m => emterm s (T.D.N0 + 1 + m)) hD))
      (R.ofQ (2 * Q.abs (ztTail4 σ1 σ2 τ2 T))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans hTl
      (R.mul_le_mul_left' (norm_nonneg _) (R.ofQ_le (Q.le_abs_self _))))) ?_)
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) (R.le_of_le_of_eqv
      (R.mul_le_mul_nonneg (norm_mul_inv_two _ a) (R.ofQ_le (Q.abs_nonneg _))) (R.eqv_symm (ofQ_mul2 _ _)))
  have hNp : Eqv (npow (s + -ofR (R.ofQ 1)) (T.D.N0 + 1) * ((s + -ofR (R.ofQ 1)) * inv (s + -ofR (R.ofQ 1)) a))
      (cqc (qcR (mq (T.D.N0 + 1 + 1))) * npow s (T.D.N0 + 1)) :=
    eqv_trans (mul_respects (npow_sub_one s _) (mul_inv _ a)) (eqv_trans (mul_one_eqv _) (mul_comm _ _))
  unfold zetaE
  refine err_of_split ?_ (R.le_trans (nadd (nadd (nadd htop hEr) hE3) hmD) (R.ofQ_le (rup_ge _ _)))
  refine eqv_trans (tl_G1 _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects ?_ hmT) (eqv_refl _))
    (eqv_trans (t4_G5 _ _ _ _ _ _) (add_respects (eqv_symm (psumN_add (gcf T.c T.D.N0)
      (fun k => ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) * t3cf T.c (T.D.N0 + 1) k)) _ T.K))
      (eqv_refl _))))
  refine eqv_trans (add_respects (eqv_refl _) hNp) (eqv_trans (tl_G2 _ _ (psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K)
    _ _ (psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)) (add_respects ?_ (eqv_refl _)))
  exact eqv_trans (add_respects (eqv_trans (mul_respects (tl_m1 s T.c) (eqv_refl _)) (psumN_mul_lin _ _ _ _))
    (eqv_symm (psumN_smul _ _ _ _))) (eqv_trans (tl_G3 _ _ _) (add_respects (eqv_symm (psumN_add
      (fun k => cqc (T.c.1 + -1, T.c.2) * qcf T.c T.D.N0 k + qsh (qcf T.c T.D.N0) k)
      (fun k => cqc (qcR (mq (T.D.N0 + 1 + 1))) * tcf T.c (T.D.N0 + 1) k) _ T.K)) (eqv_refl _)))

end Tile

/-- **`‖(s − 1) ζ(s) − P(s − c)‖ ≤ ztErr4`** on the rectangle, for any strip data. -/
theorem ztile_err4 {σ1 σ2 τ1 τ2 : Q} (T : ZT) (h : zgOK4 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T)
    {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2)) (ht1 : R.Le (R.ofQ τ1) s.im)
    (ht2 : R.Le s.im (R.ofQ τ2)) {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (norm (zeta1 j S s hs hS + -psumN (g4cf T.c T.D.N0) (s + -cqc T.c) T.K))
      (R.ofQ (ztErr4 σ1 σ2 τ1 τ2 T)) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans (eqv_symm (zeta1_eq hs hS a))
    (mul_respects (eqv_refl _) (zetaE_eqv_zetaC hs hS a (ztile_dbound4 hx1 hx2 ht1 ht2 T h a)))) (eqv_refl _)))
    (zetaG_err4 hx1 hx2 ht1 ht2 T h hall a _)

/-- **The coefficient boxes**: the exact Taylor coefficients `g4cf` lie in the boxes `gsK` of the expansion. -/
theorem g4cf_box (T : ZT) (hc1 : Q.Le 0 T.c.1) (hc2 : Q.Le 0 T.c.2) (hall : ZTTerms T) (hco : ZTCoef T) :
    ∀ k, InZB (g4cf T.c T.D.N0 k) (gsK T k) := by
  have hbn : ∀ n, n ≤ T.D.N0 + 1 → InZB (npow (cqc T.c) n) (T.D.bs.getD n zb0) := fun n hn =>
    tchk_c hc1 hc2 (ztTerms_pt hall n hn)
  have hln : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.ofQ (T.D.ds.getD n td0).l1) (R.lnat n) ∧
      R.Le (R.lnat n) (R.ofQ (T.D.ds.getD n td0).l2) := fun n hn => tchk_l (ztTerms_pt hall n hn)
  have hl2 : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.lnat n) (R.ofQ (zdD T.D).l2) := fun n hn =>
    R.le_trans (R.lnat_le hn) (hln (T.D.N0 + 1) (Nat.le_refl _)).2
  have htk : ∀ n, n ≤ T.D.N0 + 1 → ∀ k, InZB (tcf T.c n k) (tkB T.D n k) := fun n hn k =>
    trB_spec (hbn n hn) (lamI_spec (hln n hn).1 (hln n hn).2 k)
  have hhs : ∀ k, InZB (hcf T.c k T.D.N0) (hsK T k) := fun k => by
    by_cases hk : k ≤ T.K
    · rw [hsK, if_pos hk]
      exact hs_spec T.D.N0 (fun n hn k _ => htk n (Nat.le_succ_of_le hn) k) (ztTerms_step hall) k hk
    · rw [hsK, if_neg hk]
      exact hcB_spec k T.D.N0 fun n hn => htk n (Nat.le_succ_of_le hn) k
  have hq : ∀ k, InZB (qcf T.c T.D.N0 k) (qkB T k) := fun k =>
    inZB_add (hhs k)
      (inZB_mulC (qcR (invSucc 1)) (htk _ (Nat.le_refl _) k))
  have hg : ∀ k, InZB (gcf T.c T.D.N0 k) (gcB T k) := fun k =>
    inZB_add (inZB_add (inZB_mulC _ (hq k)) (qsh_box hq k)) (inZB_mulC _ (htk _ (Nat.le_refl _) k))
  have htkN : ∀ k, InZB (tcf T.c (T.D.N0 + 1) k) (tkB T.D (T.D.N0 + 1) k) := htk _ (Nat.le_refl _)
  have ht2c : ∀ k, InZB (t2cf T.c (T.D.N0 + 1) k) (t2B T k) := fun k =>
    inZB_add (inZB_mulC T.c (htkN k)) (qsh_box htkN k)
  have ht3c : ∀ k, InZB (t3cf T.c (T.D.N0 + 1) k) (t3B T k) := fun k =>
    inZB_add (inZB_mulC _ (ht2c k)) (qsh_box ht2c k)
  have hg4 : ∀ k, InZB (g4cf T.c T.D.N0 k) (g4B T k) := fun k =>
    inZB_add (hg k) (inZB_mulC (qcR (invSucc 11)) (inZB_mulC (qcR (invSucc (T.D.N0 + 1))) (ht3c k)))
  have hgs : ∀ k, InZB (g4cf T.c T.D.N0 k) (gsK T k) := fun k => by
    by_cases hk : k ≤ T.K
    · rw [gsK, if_pos hk]
      exact inZB_sub (gsChk_spec T.K hco k hk) (hg4 k)
    · rw [gsK, if_neg hk]
      exact hg4 k
  exact hgs

/-! ## The polynomial as a list, and Horner's rule for its derivative -/

/-- The coefficient list `[a 0, …, a n]`. -/
def plist : (Nat → Cx) → Nat → List Cx
  | a, 0 => [a 0]
  | a, n + 1 => a 0 :: plist (fun k => a (k + 1)) n

theorem peval_plist (z : Cx) : ∀ (n : Nat) (a : Nat → Cx), Eqv (peval (plist a n) z) (psumN a z n)
  | 0, a => eqv_trans (t4_c0 _ _) (eqv_symm (mul_one_eqv _))
  | n + 1, a => eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
      (peval_plist z n _)) (mul_comm _ _))) (eqv_symm (psumN_horner a z n))

/-- Horner's rule for the derivative on boxes: `P′ = Q + δ Q′` for `P = a₀ + δ Q`. -/
def hornDB : (Nat → ZBox) → ZBox → Nat → ZBox
  | _, _, 0 => zb0
  | b, Δ, n + 1 => zbAdd (hornB (fun k => b (k + 1)) Δ n) (zbMul Δ (hornDB (fun k => b (k + 1)) Δ n))

theorem inZB_zero : InZB (ofR (R.ofQ 0)) zb0 := ⟨R.le_refl _, R.le_refl _, R.le_refl _, R.le_refl _⟩

theorem hornDB_spec {z : Cx} {Δ : ZBox} (hz : InZB z Δ) : ∀ (n : Nat) (a : Nat → Cx) (b : Nat → ZBox),
    (∀ k, InZB (a k) (b k)) → InZB (peval (pder (plist a n)) z) (hornDB b Δ n)
  | 0, a, b, _ => inZB_eqv (eqv_symm (eqv_trans (peval_pder_cons _ [] _) (t4_c0 _ _))) inZB_zero
  | n + 1, a, b, h => inZB_eqv (eqv_symm (eqv_trans (peval_pder_cons _ _ _)
      (add_respects (peval_plist z n _) (eqv_refl _))))
      (inZB_add (hornB_spec hz n _ _ fun k => h (k + 1)) (inZB_mul hz (hornDB_spec hz n _ _ fun k => h (k + 1))))

/-! ## The Cauchy disc around a point of a rectangle -/

/-- The radius reached by the Cauchy disc `DB` around the rational reading of a point. -/
def dbR (m : Nat) : Q := mq 4 * rho m + (invSucc (32 * m + 31) + invSucc (32 * m + 31))

theorem dbR_nonneg (m : Nat) : Q.Le 0 (dbR m) :=
  Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg m))
    (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))

theorem db_near {m : Nat} {x z : Cx} (hz : DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z) :
    R.Le (norm (z + -x)) (R.ofQ (dbR m)) :=
  R.le_of_eqv_of_le (norm_respects (CE.eqv [z, x, ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2]
      (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (fun v => by cering) (fun v => by cering)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz (R.le_of_eqv_of_le (norm_neg _) (norm_qa _ x)))
      (R.le_of_eqv R.ofQ_add)))

/-- A point within `r` of a point of a rectangle lies in the rectangle widened by `r`. -/
theorem near_rect {x z : Cx} {r a1 a2 b1 b2 : Q} (h : R.Le (norm (x + -z)) (R.ofQ r))
    (hx : InZB x ((a1, a2), (b1, b2))) : InZB z ((a1 + -r, a2 + r), (b1 + -r, b2 + r)) :=
  have hr : R.Le (R.abs (x.re + -z.re)) (R.ofQ r) := R.le_trans (abs_re_le (x + -z)) h
  have hi : R.Le (R.abs (x.im + -z.im)) (R.ofQ r) := R.le_trans (abs_im_le (x + -z)) h
  ⟨near_lo hx.1 hr, near_hi hx.2.1 hr, near_lo hx.2.2.1 hi, near_hi hx.2.2.2 hi⟩

/-- A rectangle inside the region `Reg σL y₀` of the total `G`. -/
theorem reg_of_rect {σL y0 σ1 σ2 τ1 τ2 : Q} {z : Cx} (h1 : Q.Le σL σ1) (h2 : Q.Le σ2 3)
    (h3 : Q.Le (y0 + -τ1) 1) (h4 : Q.Le (τ2 + -y0) 1) (hz : InZB z ((σ1, σ2), (τ1, τ2))) : Reg σL y0 z :=
  ⟨R.le_trans (R.ofQ_le h1) hz.1, R.le_trans hz.2.1 (R.ofQ_le h2),
    R.abs_le_of_both (R.le_trans (zx_sub_hi hz.2.2.2 (R.le_refl _)) (R.ofQ_le h4))
      (R.le_of_eqv_of_le (RE.eqv [z.im, R.ofQ y0] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring)
        (R.le_trans (zx_sub_hi (R.le_refl _) hz.2.2.1) (R.ofQ_le h3)))⟩

/-! ## Apartness from the pole on a rectangle -/

def apart1_of_re {s : Cx} {a : Q} {k : Nat} (h : R.Le (R.ofQ a) s.re) (ha : Q.Le (invSucc k) (a + -1)) :
    Apart s (ofR (R.ofQ 1)) :=
  ⟨k, R.le_trans (R.ofQ_le ha) (R.le_trans (zx_sub_lo h (R.le_refl _))
    (R.le_trans (R.le_abs_self' _) (abs_re_le (s + -ofR (R.ofQ 1)))))⟩

def apart1_of_im {s : Cx} {a : Q} {k : Nat} (h : R.Le (R.ofQ a) s.im) (ha : Q.Le (invSucc k) (a + -0)) :
    Apart s (ofR (R.ofQ 1)) :=
  ⟨k, R.le_trans (R.ofQ_le ha) (R.le_trans (zx_sub_lo h (R.le_refl _))
    (R.le_trans (R.le_abs_self' _) (abs_im_le (s + -ofR (R.ofQ 1)))))⟩

/-! ## Real centres: the coefficients are real, and the expansion reflects -/

theorem cqc_real (c : CQ) (h : c.2 = 0) : Eqv (conj (cqc c)) (cqc c) :=
  ⟨R.eqv_refl _, by
    show R.Eqv (-(R.ofQ c.2)) (R.ofQ c.2)
    rw [h]
    exact RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by show Q.Eqv (-(0 : Q)) 0; decide⟩

theorem mulc_real {a z : Cx} (ha : Eqv (conj a) a) (hz : Eqv (conj z) z) : Eqv (conj (a * z)) (a * z) :=
  eqv_trans (cj_mul _ _) (mul_respects ha hz)

theorem tcf_real {c : CQ} (hc : Eqv (conj (cqc c)) (cqc c)) (n k : Nat) : Eqv (conj (tcf c n k)) (tcf c n k) :=
  eqv_trans (cj_mulR _ _) (mul_respects (eqv_trans (cj_npow _ _) (npow_respects hc n)) (eqv_refl _))

theorem hcf_real {c : CQ} (hc : Eqv (conj (cqc c)) (cqc c)) (k : Nat) : ∀ N, Eqv (conj (hcf c k N)) (hcf c k N)
  | 0 => tcf_real hc 0 k
  | N + 1 => eqv_trans (cj_add _ _) (add_respects (hcf_real hc k N) (tcf_real hc (N + 1) k))

theorem qsh_real {q : Nat → Cx} (h : ∀ k, Eqv (conj (q k)) (q k)) : ∀ k, Eqv (conj (qsh q k)) (qsh q k)
  | 0 => cj_ofR _
  | k + 1 => h k

theorem qcf_real {c : CQ} (hc : Eqv (conj (cqc c)) (cqc c)) (N k : Nat) : Eqv (conj (qcf c N k)) (qcf c N k) :=
  eqv_trans (cj_add _ _) (add_respects (hcf_real hc k N) (eqv_trans (cj_Rmul _ _)
    (mul_respects (eqv_refl _) (tcf_real hc (N + 1) k))))

theorem gcf_real {c : CQ} (hc : Eqv (conj (cqc c)) (cqc c))
    (hc1 : Eqv (conj (cqc (c.1 + -1, c.2))) (cqc (c.1 + -1, c.2))) (N k : Nat) :
    Eqv (conj (gcf c N k)) (gcf c N k) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_add _ _) (add_respects (mulc_real hc1 (qcf_real hc N k))
    (qsh_real (qcf_real hc N) k))) (mulc_real (cqc_real _ rfl) (tcf_real hc (N + 1) k)))

theorem t2cf_real {c : CQ} (hc : Eqv (conj (cqc c)) (cqc c)) (n k : Nat) : Eqv (conj (t2cf c n k)) (t2cf c n k) :=
  eqv_trans (cj_add _ _) (add_respects (mulc_real hc (tcf_real hc n k)) (qsh_real (tcf_real hc n) k))

theorem t3cf_real {c : CQ} (hc : Eqv (conj (cqc c)) (cqc c))
    (hc1 : Eqv (conj (cqc (c.1 + -1, c.2))) (cqc (c.1 + -1, c.2))) (n k : Nat) :
    Eqv (conj (t3cf c n k)) (t3cf c n k) :=
  eqv_trans (cj_add _ _) (add_respects (mulc_real hc1 (t2cf_real hc n k)) (qsh_real (t2cf_real hc n) k))

/-- **For a real centre the Taylor coefficients of `(s − 1) ζ(s)` are real.** -/
theorem g4cf_real {c : CQ} (hc : Eqv (conj (cqc c)) (cqc c))
    (hc1 : Eqv (conj (cqc (c.1 + -1, c.2))) (cqc (c.1 + -1, c.2))) (N k : Nat) :
    Eqv (conj (g4cf c N k)) (g4cf c N k) :=
  eqv_trans (cj_add _ _) (add_respects (gcf_real hc hc1 N k) (eqv_trans (cj_Rmul _ _)
    (mul_respects (eqv_refl _) (eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (t3cf_real hc hc1 (N + 1) k))))))

/-- **The error of a real-centred expansion below the real axis**, by reflection: the rectangle check is
  made on `[σ₁, σ₂] × [0, τ₂]`, the point has `Im s ∈ [τ₁, 0]` with `−τ₁ ≤ τ₂`. -/
theorem ztile_err4_low (T : ZT) {σ1 σ2 τ1 τ2 : Q} (h : zgOK4 σ1 σ2 0 τ2 T = true) (hall : ZTTerms T)
    (hc : T.c.2 = 0) (hτ : Q.Le (-τ1) τ2) {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
    (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ 0)) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart (conj s) (ofR (R.ofQ 1))) :
    R.Le (norm (zeta1 j S s hs hS + -psumN (g4cf T.c T.D.N0) (s + -cqc T.c) T.K))
      (R.ofQ (ztErr4 σ1 σ2 0 τ2 T)) := by
  have hS' : R.Le (norm (conj s)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (cj_norm s) hS
  have hc0 := cqc_real T.c hc
  have hc1 : Eqv (conj (cqc (T.c.1 + -1, T.c.2))) (cqc (T.c.1 + -1, T.c.2)) := cqc_real _ hc
  have ht1' : R.Le (R.ofQ 0) (conj s).im :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0))
      fun _ => by show Q.Eqv (0 : Q) (-(0 : Q)); decide)) (R.neg_le_neg ht2)
  have ht2' : R.Le (conj s).im (R.ofQ τ2) :=
    R.le_trans (R.neg_le_neg ht1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const τ1))
      (e2 := .const (-τ1)) fun _ => Q.eqv_refl _)) (R.ofQ_le hτ))
  have key := ztile_err4 T h hall (s := conj s) hx1 hx2 ht1' ht2' hs hS' a
  exact R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (cj_norm _)) (norm_respects (eqv_trans (cj_sub _ _)
    (add_respects (eqv_symm (zeta1_conj_eqv hs hS hs hS')) (neg_respects (eqv_trans
      (cj_psumN _ (g4cf_real hc0 hc1 _) _ _) (psumN_respects _ (eqv_trans (cj_sub _ _)
        (add_respects (eqv_refl _) (neg_respects hc0))) _))))))) key

/-! ## The derivative of `(s − 1) ζ(s)` on a rectangle -/

section
variable {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
  (hy : Q.Le (Q.abs y0) (mq Sy))

/-- **Cauchy's estimate for the total `G`**: a polynomial within `1/(A+1)` of `G` on the disc `DB` around the
  reading of `x` has its derivative within `8(m+1)/(A+1)` of `G′` at `x`. -/
theorem Gz_deriv_err {m : Nat} {x : Cx} (c : Cx) (p : List Cx) {A : Nat}
    (hreg : ∀ z, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z → Reg σL y0 z)
    (herr : ∀ w, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m w →
      R.Le (norm (Gz hj h0 h3 hy w + -peval p (w + -c))) (R.ofQ (invSucc A))) :
    R.Le (norm (Gz' hj h0 h3 hy x + -peval (pder p) (x + -c)))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)) := by
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE j (Sy + 4)
  have hG := hasDerivOnD_mono (D := Reg σL y0)
    (D' := DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m) hreg (Gz_der hj h0 h3 hy hd)
  have key := deriv_err_pt (x := x) hG (fun e => Gz_resp hj h0 h3 hy e) (fun e => Gz'_resp hj h0 h3 hy e)
    (fun z _ => Gz_bd hj h0 h3 hy z) (fun z _ => Gz'_bd hj h0 h3 hy z) c (Rc := (Sy + 4) + cxM c)
    (fun z hz => bd_add (reg_edom hj h0 h3 hy (hreg z hz)).2 (bd_neg (norm_le_cxM c)))
    (κ := ofR (R.ofQ 1)) (Cκ := 1) one_bd1 p (A := A)
    (fun w hw => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (one_mul_eqv' _))))
      (herr w (DS_sub _ _ hw)))
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (one_mul_eqv' _))))) key

/-- **The error on a rectangle in the upper half plane**, for the total `G`. -/
theorem gz_err_up (T : ZT) {σ1 σ2 τ1 τ2 : Q} (h : zgOK4 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T) {A : Nat}
    (hA : Q.Le (ztErr4 σ1 σ2 τ1 τ2 T) (invSucc A)) (hr1 : Q.Le σL σ1) (hr2 : Q.Le σ2 3)
    (hr3 : Q.Le (y0 + -τ1) 1) (hr4 : Q.Le (τ2 + -y0) 1) {z : Cx} (hz : InZB z ((σ1, σ2), (τ1, τ2)))
    (a : Apart z (ofR (R.ofQ 1))) :
    R.Le (norm (Gz hj h0 h3 hy z + -psumN (g4cf T.c T.D.N0) (z + -cqc T.c) T.K)) (R.ofQ (invSucc A)) :=
  have hreg := reg_of_rect hr1 hr2 hr3 hr4 hz
  have hE := reg_edom hj h0 h3 hy hreg
  R.le_of_eqv_of_le (norm_respects (add_respects (Gz_eq hj h0 h3 hy hreg hE.1 hE.2) (eqv_refl _)))
    (R.le_trans (ztile_err4 T h hall hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hE.1 hE.2 a) (R.ofQ_le hA))

/-- **The error on a rectangle across the real axis**, for a real-centred expansion: the rectangle check is
  made on the upper half `[σ₁, σ₂] × [0, τ₂]` only. -/
theorem gz_err_sym (T : ZT) {σ1 σ2 τ1 τ2 : Q} (h : zgOK4 σ1 σ2 0 τ2 T = true) (hall : ZTTerms T)
    (hc : T.c.2 = 0) (hτ : Q.Le (-τ1) τ2) {A : Nat} (hA : Q.Le (ztErr4 σ1 σ2 0 τ2 T) (invSucc A))
    (hr1 : Q.Le σL σ1) (hr2 : Q.Le σ2 3) (hr3 : Q.Le (y0 + -τ1) 1) (hr4 : Q.Le (τ2 + -y0) 1) {z : Cx}
    (hz : InZB z ((σ1, σ2), (τ1, τ2))) (a : Apart z (ofR (R.ofQ 1))) (a' : Apart (conj z) (ofR (R.ofQ 1))) :
    R.Le (norm (Gz hj h0 h3 hy z + -psumN (g4cf T.c T.D.N0) (z + -cqc T.c) T.K)) (R.ofQ (invSucc A)) :=
  have hreg := reg_of_rect hr1 hr2 hr3 hr4 hz
  have hE := reg_edom hj h0 h3 hy hreg
  R.le_of_eqv_of_le (norm_respects (add_respects (Gz_eq hj h0 h3 hy hreg hE.1 hE.2) (eqv_refl _)))
    (R.le_trans (R.le_cases z.im
      (fun hle => ztile_err4_low T h hall hc hτ hz.1 hz.2.1 hz.2.2.1 hle hE.1 hE.2 a')
      (fun hge => ztile_err4 T h hall hz.1 hz.2.1 hge hz.2.2.2 hE.1 hE.2 a)) (R.ofQ_le hA))

/-- **`G′(x) ∈ hornDB + errB`** for every `x` of the rectangle `[a₁, a₂] × [b₁, b₂]`: the derivative of the
  Taylor polynomial of the expansion by Horner's rule on the coefficient boxes, and Cauchy's estimate for the
  error, from a bound `1/(A+1)` for `‖G − P‖` on a rectangle containing the widened one. -/
theorem ztileD_box (T : ZT) (hc1 : Q.Le 0 T.c.1) (hc2 : Q.Le 0 T.c.2) (hall : ZTTerms T) (hco : ZTCoef T)
    {m A : Nat} {a1 a2 b1 b2 σ1 σ2 τ1 τ2 : Q}
    (hin : zbSub ((a1 + -dbR m, a2 + dbR m), (b1 + -dbR m, b2 + dbR m)) ((σ1, σ2), (τ1, τ2)) = true)
    (hr1 : Q.Le σL σ1) (hr2 : Q.Le σ2 3) (hr3 : Q.Le (y0 + -τ1) 1) (hr4 : Q.Le (τ2 + -y0) 1)
    (herr : ∀ z, InZB z ((σ1, σ2), (τ1, τ2)) →
      R.Le (norm (Gz hj h0 h3 hy z + -psumN (g4cf T.c T.D.N0) (z + -cqc T.c) T.K)) (R.ofQ (invSucc A)))
    {x : Cx} (hx : InZB x ((a1, a2), (b1, b2))) {j' S' : Nat} (hs : ZStrip j' x)
    (hS : R.Le (norm x) (R.ofQ (mq S'))) :
    InZB (zeta1D j' S' x hs hS) (zbAdd (hornDB (gsK T) (ztDel a1 a2 b1 b2 T.c) T.K)
      (errB (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A))) := by
  have hbig : ∀ z, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z →
      InZB z ((σ1, σ2), (τ1, τ2)) := fun z hz =>
    inZB_sub hin (near_rect (R.le_of_eqv_of_le (norm_sub_comm _ _) (db_near hz)) hx)
  have hxb : InZB x ((σ1, σ2), (τ1, τ2)) :=
    inZB_sub hin (near_rect (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero x)))
      (R.ofQ_le (dbR_nonneg m))) hx)
  have hxr := reg_of_rect hr1 hr2 hr3 hr4 hxb
  have hd := Gz_deriv_err hj h0 h3 hy (cqc T.c) (plist (g4cf T.c T.D.N0) T.K)
    (fun z hz => reg_of_rect hr1 hr2 hr3 hr4 (hbig z hz))
    (fun w hw => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (peval_plist _ _ _))))
      (herr w (hbig w hw)))
  exact inZB_eqv (eqv_trans (tl_split _ _) (eqv_trans (Gz'_eq hj h0 h3 hy hxr)
    (zeta1D_resp _ _ hs hS (eqv_refl x))))
    (inZB_add (hornDB_spec (del_box3 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 T.c) T.K _ _ (g4cf_box T hc1 hc2 hall hco))
      (inZB_errB hd))

end

/-! ## The logarithmic derivative of `ζ` from that of `(s − 1) ζ(s)` -/

theorem zl_inv_alg (Z w Y : Cx) : Eqv (Z * (w * Y)) (w * Z * Y) :=
  CE.eqv [Z, w, Y] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem zl_main_alg (w I η η' Y : Cx) :
    Eqv ((ofR (R.ofQ 0) + (ofR (R.ofQ 1) * η + w * η')) * Y + -I)
      ((-(I * I) + η') * (w * Y) + (I * ((ofR (R.ofQ 1) + w * η) * Y + -ofR (R.ofQ 1)) +
        (I * Y + -(Y * η)) * (w * I + -ofR (R.ofQ 1)))) :=
  CE.eqv [w, I, η, η', Y]
    (e1 := .add (.mul (.add (.const 0) (.add (.mul (.const 1) (.var 2)) (.mul (.var 0) (.var 3)))) (.var 4))
      (.neg (.var 1)))
    (e2 := .add (.mul (.add (.neg (.mul (.var 1) (.var 1))) (.var 3)) (.mul (.var 0) (.var 4)))
      (.add (.mul (.var 1) (.add (.mul (.add (.const 1) (.mul (.var 0) (.var 2))) (.var 4)) (.neg (.const 1))))
        (.mul (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.var 4) (.var 2))))
          (.add (.mul (.var 0) (.var 1)) (.neg (.const 1))))))
    (fun v => by cering) (fun v => by cering)

theorem zl_clean_alg (L I X : Cx) :
    Eqv (L + (I * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) + X * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)))) L :=
  CE.eqv [L, I, X]
    (e1 := .add (.var 0) (.add (.mul (.var 1) (.add (.const 1) (.neg (.const 1))))
      (.mul (.var 2) (.add (.const 1) (.neg (.const 1))))))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **`ζ′/ζ = G′/G − 1/(s − 1)`** for `G = (s − 1) ζ(s)`, wherever `ζ` and `G` are apart from `0`. -/
theorem zlogd_split {j S k : Nat} {s : Cx} (h : CDom j S k s)
    (aZ : Apart0 (zetaC j S s h.1.1 h.1.2 ⟨k, h.2⟩)) (aG : Apart0 (zeta1 j S s h.1.1 h.1.2)) :
    Eqv (zetaCD j S k s h * inv _ aZ) (zeta1D j S s h.1.1 h.1.2 * inv _ aG + -pinv k s h.2) := by
  have hV : Eqv (inv _ aZ) ((s + -ofR (R.ofQ 1)) * inv _ aG) :=
    inv_unique (mul_inv _ aZ) (eqv_trans (zl_inv_alg _ _ _) (eqv_trans
      (mul_respects (zeta1_eq h.1.1 h.1.2 ⟨k, h.2⟩) (eqv_refl _)) (mul_inv _ aG)))
  exact eqv_trans (mul_respects (eqv_refl _) hV) (eqv_symm (eqv_trans
    (zl_main_alg (s + -ofR (R.ofQ 1)) (pinv k s h.2) (eta j S s h.1.1 h.1.2) (etaD j S s h.1.1 h.1.2) (inv _ aG))
    (eqv_trans (add_respects (eqv_refl _) (add_respects
      (mul_respects (eqv_refl _) (add_respects (mul_inv _ aG) (eqv_refl _)))
      (mul_respects (eqv_refl _) (add_respects (mul_inv _ ⟨k, h.2⟩) (eqv_refl _))))) (zl_clean_alg _ _ _))))

end Cx

end TDLean.Constructive
