/-
  TDLean.PureReal.CEMTayE308 -- **H221: the sharp Euler–Maclaurin tail with an explicit bound for `e`, with no axioms at
  all**: `C.emterm_tayE`, `C.emtail_tayE` are `C.emterm_tay`, `C.emtail_tay` (H218) with the constant `eB 1` (the
  tower's `R.bound` of `e`, which the kernel cannot evaluate: its Cauchy representative is far too large) replaced by
  any natural `E` with `e ≤ E`. The kernel-checked certificates use `E = 3` (`C.exp_one_le3`), so the rational tail bound
  `C.emCKE S K 3` is a small closed rational.

  Guards: `TDLean/Audit/PureRealWave261.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMTay308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- **`e ≤ 3`**, from the rounded exponential enclosure of `CXiEval`. -/
theorem exp_one_le3 : R.Le (R.exp (R.ofQ (qn 1))) (R.ofQ (qn 3)) :=
  R.le_trans (expEnc_spec (x := qn 1) (K := 40) (by decide +kernel)).2 (R.ofQ_le (by decide +kernel))

theorem emterm_bdKE {E : Nat} (hE : R.Le (R.exp (R.ofQ (qn 1))) (R.ofQ (qn E))) {c β : C} {L : R} {CB S : Nat} (hc : R.Le (n1 c) (R.ofQ (qn CB)))
    (hβ : R.Le (n1 β) (R.ofQ (qn (S + 2)))) (hL0 : R.Le (R.ofQ 0) L)
    (hSL : R.Le (R.ofQ (qn (S + 2)) * L) (R.ofQ (qn 1))) (K : Nat) :
    R.Le (n1 (c * (cexp (β * ofR L) + -psumN ecoef (β * ofR L) K)))
      (R.ofQ (qn CB) * (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (R.ofQ (qn (S + 2)) * L) (K + 1) * R.ofQ (qn E)))) := by
  have hw : R.Le (n1 (β * ofR L)) (R.ofQ (qn (S + 2)) * L) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 hβ (R.le_of_eqv (R.eqv_trans (n1_ofR L) (R.abs_of_nonneg' hL0)))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
  have hr := exp_remKs (β * ofR L) K
  have hp := R.pw_mono (n1_nonneg _) hw (K + 1)
  have he : R.Le (R.exp (n1 (β * ofR L))) (R.ofQ (qn E)) :=
    R.le_trans (R.exp_mono (R.le_trans hw hSL)) hE
  have hP0 := R.pw_nonneg (n1_nonneg (β * ofR L)) (K + 1)
  have hE0 := R.exp_nonneg (n1 (β * ofR L))
  have ht0 : R.Le (R.ofQ 0) (R.ofQ (tm (qn 1) (K + 1))) := R.ofQ_le (tm_nonneg 1 _)
  exact R.le_trans (n1_mul_le _ _) (rmul_le2 hc (R.le_trans hr (R.mul_le_mul_left ht0 (rmul_le2 hp he
    (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hL0) (K + 1)) hE0))) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))

abbrev emCKE (S K E : Nat) : Q := qn (5 * emCB S) * (tm (qn 1) (K + 1) * (qn ((S + 2) ^ (K + 1)) * qn E))

theorem emF_tayE {E : Nat} (hE : R.Le (R.exp (R.ofQ (qn 1))) (R.ofQ (qn E))) {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) {L : R} (hL0 : R.Le (R.ofQ 0) L)
    (hSL : R.Le (R.ofQ (qn (S + 2)) * L) (R.ofQ (qn 1))) (K : Nat) :
    R.Le (n1 (emF s L + -(emc0 s + tayF s L K)))
      (R.ofQ (qn (5 * emCB S)) * (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (R.ofQ (qn (S + 2)) * L) (K + 1) * R.ofQ (qn E)))) := by
  obtain ⟨_, c1, c2, c3, c4, c5⟩ := emc_bd hS
  have b1 : R.Le (n1 emb1) (R.ofQ (qn (S + 2))) := R.le_trans one_le_mq1 (mqle (Nat.succ_le_succ (Nat.zero_le (S + 1))))
  have b2 : R.Le (n1 emb2) (R.ofQ (qn (S + 2))) :=
    R.le_trans (norm_q_le2) (mqle (Nat.le_add_left 2 S))
  have b3 : R.Le (n1 (emb3 s)) (R.ofQ (qn (S + 2))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add one_le_mq1 (R.le_of_eqv_of_le (n1_neg _) hS))
      (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 S)) (Nat.le_succ _)))))
  have b4 : R.Le (n1 (emb4 s)) (R.ofQ (qn (S + 2))) := R.le_of_eqv_of_le (n1_neg _) (R.le_trans hS (mqle (Nat.le_add_right S 2)))
  have b5 : R.Le (n1 (emb5 s)) (R.ofQ (qn (S + 2))) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS one_le_mq1)
      (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (Nat.le_succ (S + 1))))))
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (emTK_eqv s L K))))
    (emFT_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
        (emterm_bdKE hE c1 b1 hL0 hSL K) (emterm_bdKE hE c2 b2 hL0 hSL K))) (emterm_bdKE hE c3 b3 hL0 hSL K))) (emterm_bdKE hE c4 b4 hL0 hSL K)))
      (emterm_bdKE hE c5 b5 hL0 hSL K)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.ofQ (tm (qn 1) (K + 1)) * (R.pw (R.ofQ (qn (S + 2)) * L) (K + 1) * R.ofQ (qn E))]
    (e1 := .add (.add (.add (.add (.mul (.const (qn (emCB S))) (.var 0)) (.mul (.const (qn (emCB S))) (.var 0)))
      (.mul (.const (qn (emCB S))) (.var 0))) (.mul (.const (qn (emCB S))) (.var 0))) (.mul (.const (qn (emCB S))) (.var 0)))
    (e2 := .mul (.const (qn (5 * emCB S))) (.var 0)) fun v => ty_re1 (v 0) S

theorem emterm_tayE {E : Nat} (hE : R.Le (R.exp (R.ofQ (qn 1))) (R.ofQ (qn E))) {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (a : Apart0 (s + -ofR (R.ofQ 1)))
    {n : Nat} (hn : S + 2 ≤ n + 1) (K' : Nat) :
    R.Le (n1 (emtermK s n))
      (R.ofQ (qn 2) * R.rpowNeg s.re n *
        (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc n)) (i + 4))) K' +
          n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc n)) (K' + 5)))) := by
  have hL0 := lgap_nonneg n
  have hLh : R.Le (lgap n) (R.ofQ (invSucc n)) := R.lnat_gap_up n
  have hSh : R.Le (R.ofQ (qn (S + 2)) * R.ofQ (invSucc n)) (R.ofQ (qn 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (S + 2))) (.const (invSucc n)))
      (e2 := .const (qn (S + 2) * invSucc n)) fun _ => Q.eqv_refl' _)) (R.ofQ_le (mq_inv_le1 hn))
  have hSL : R.Le (R.ofQ (qn (S + 2)) * lgap n) (R.ofQ (qn 1)) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hLh) hSh
  have hF := emF_tayE hE hS hL0 hSL (K' + 5)
  have hh0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (Q.invSucc_nonneg n)
  -- the crude remainder, with the factor `n + 1`
  have hcr : R.Le (R.ofQ (tm (qn 1) (K' + 5 + 1)) * (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn E)) *
      R.ofQ (qn (n + 1))) (R.ofQ (tm (qn 1) (K' + 5 + 1) * (qn ((S + 2) ^ (K' + 5 + 1)) * qn E)) *
        R.pw (R.ofQ (invSucc n)) (K' + 5)) := by
    have hp : R.Le (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn (n + 1)))
        (R.ofQ (qn ((S + 2) ^ (K' + 5 + 1))) * R.pw (R.ofQ (invSucc n)) (K' + 5)) := by
      refine R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (R.eqv_trans (R.pw_mul _ _ _)
        (R.mul_respects (pw_mq _ _) (R.eqv_refl _)))) (R.ofQ_le (Q.ofNat_nonneg _))) ?_
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw (lgap n) (K' + 5 + 1), R.ofQ (qn (n + 1))]
        (e1 := .mul (.mul (.const (qn ((S + 2) ^ (K' + 5 + 1)))) (.var 0)) (.var 1))
        (e2 := .mul (.const (qn ((S + 2) ^ (K' + 5 + 1)))) (.mul (.var 0) (.var 1))) fun v => ty_re3 (v 0) (v 1) S K')) ?_
      exact R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (pwL_shift hL0 hLh (K' + 5))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1), R.ofQ (qn (n + 1))]
      (e1 := .mul (.mul (.const (tm (qn 1) (K' + 5 + 1))) (.mul (.var 0) (.const (qn E)))) (.var 1))
      (e2 := .mul (.const (tm (qn 1) (K' + 5 + 1) * qn E)) (.mul (.var 0) (.var 1))) fun v => by show Q.Eqv (((tm (qn 1) (K' + 5 + 1)) * ((v 0) * (qn E))) * (v 1)) ((tm (qn 1) (K' + 5 + 1) * qn E) * ((v 0) * (v 1))); generalize qn E = E; generalize v 0 = v0; generalize v 1 = v1; pring)) ?_
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (tm_nonneg 1 _) (Q.ofNat_nonneg _))) hp) (R.le_of_eqv ?_)
    generalize R.pw (R.ofQ (invSucc n)) (K' + 5) = P
    generalize tm (qn 1) (K' + 5 + 1) = T
    generalize (S + 2) ^ (K' + 5 + 1) = M
    exact RE.eqv [P] (e1 := .mul (.const (T * qn E)) (.mul (.const (qn M)) (.var 0)))
      (e2 := .mul (.const (T * (qn M * qn E))) (.var 0)) fun v => by
        show Q.Eqv ((T * qn E) * ((qn M) * (v 0))) ((T * (qn M * qn E)) * (v 0)); generalize v 0 = v0; pring
  -- the main sum, with the factor `n + 1`
  have hmain : R.Le (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K' *
      R.ofQ (qn (n + 1)))
      (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc n)) (i + 4))) K') := by
    refine R.le_of_eqv_of_le (sumR_mul_const _ _ K') (R.sumR_le fun i _ => ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (tm (qn 1) (i + 5)), n1 (dcoef s a (i + 5)), R.pw (lgap n) (i + 5), R.ofQ (qn (n + 1))]
      (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (by decide +kernel))) ?_
    exact R.mul_le_mul_left (R.ofQ_le (tm_nonneg 1 _)) (R.mul_le_mul_left (n1_nonneg _) (pwL_shift hL0 hLh (i + 4)))
  -- assemble
  have hinv0 := n1_nonneg (invA (s + -ofR (R.ofQ 1)) a)
  have hnp := n1_npowN_le s n
  have hN := norm_ofQ_le (n + 1)
  have hr0 : R.Le (R.ofQ 0) (R.rpowNeg s.re n) := R.exp_nonneg _
  have e := inv_cancel_alg (s + -ofR (R.ofQ 1)) (invA _ a) (emtermK s n) (mul_invA _ _)
  have eF := tay_split_alg (emF s (lgap n)) (emc0 s + tayF s (lgap n) (K' + 5))
  have eT := eqv_trans (mul_respects (eqv_refl (invA (s + -ofR (R.ofQ 1)) a)) (tayF_split s (lgap n) K')) (dtay_eqv s a (lgap n) K')
  have hD := norm_dtay s a hL0 K'
  have hT : R.Le (n1 (invA (s + -ofR (R.ofQ 1)) a * (emc0 s + tayF s (lgap n) (K' + 5)) +
      invA (s + -ofR (R.ofQ 1)) a * (emF s (lgap n) + -(emc0 s + tayF s (lgap n) (K' + 5)))))
      (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K' +
        n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (qn (5 * emCB S)) * (R.ofQ (tm (qn 1) (K' + 5 + 1)) *
          (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn E))))) :=
    R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_respects eT) hD)
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left hinv0 hF)))
  have hB0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K' +
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (qn (5 * emCB S)) * (R.ofQ (tm (qn 1) (K' + 5 + 1)) *
        (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn E))))) :=
    tay_add_nn (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _)) (R.mul_nonneg (n1_nonneg _)
      (R.pw_nonneg hL0 _))) K') (R.mul_nonneg hinv0 (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _))
        (R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _)) (R.mul_nonneg (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hL0) _)
          (R.ofQ_le (Q.ofNat_nonneg _))))))
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e (eqv_trans (mul_respects (eqv_refl _) (emterm_idK s n))
    (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects eF (eqv_refl _))))
      (tay_term_alg _ _ _ _ _))))) ?_
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hnp (R.le_trans (n1_mul_le _ _) (rmul_le2 hT hN hB0 (n1_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hr0) (n1_nonneg _)) ?_)
  -- distribute `n + 1`
  have h2 : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.rpowNeg s.re n) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hr0
  refine R.mul_le_mul_left h2 ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K',
    n1 (invA (s + -ofR (R.ofQ 1)) a), R.ofQ (tm (qn 1) (K' + 5 + 1)) * (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn E)),
    R.ofQ (qn (n + 1))]
    (e1 := .mul (.add (.var 0) (.mul (.var 1) (.mul (.const (qn (5 * emCB S))) (.var 2)))) (.var 3))
    (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.const (qn (5 * emCB S))) (.mul (.var 2) (.var 3))))) fun v => ty_re4 (v 0) (v 1) (v 2) (v 3) S)) ?_
  refine R.add_le_add hmain (R.mul_le_mul_left hinv0 ?_)
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hcr) (R.le_of_eqv ?_)
  show R.Eqv _ (R.ofQ (qn (5 * emCB S) * (tm (qn 1) (K' + 5 + 1) * (qn ((S + 2) ^ (K' + 5 + 1)) * qn E))) * _)
  generalize R.pw (R.ofQ (invSucc n)) (K' + 5) = P
  generalize tm (qn 1) (K' + 5 + 1) = T
  generalize (S + 2) ^ (K' + 5 + 1) = M
  generalize 5 * emCB S = C5
  exact RE.eqv [P] (e1 := .mul (.const (qn C5)) (.mul (.const (T * (qn M * qn E))) (.var 0)))
    (e2 := .mul (.const (qn C5 * (T * (qn M * qn E)))) (.var 0)) fun v => by
      show Q.Eqv ((qn C5) * ((T * (qn M * qn E)) * (v 0))) ((qn C5 * (T * (qn M * qn E))) * (v 0)); generalize v 0 = v0; pring

theorem emtail_tayE {E : Nat} (hE : R.Le (R.exp (R.ofQ (qn 1))) (R.ofQ (qn E))) {S N0 K j : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hσ : R.Le (R.ofQ 0) s.re) (hN0 : S + 2 ≤ N0 + 2)
    (hD : DBound (fun m => emtermK s (N0 + 1 + m)) K j) (K' : Nat) :
    R.Le (n1 (dLim _ hD))
      (R.ofQ (qn 2) * R.rpowNeg s.re (N0 + 1) *
        (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
          n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc N0)) (K' + 3))) *
        R.ofQ (invSucc N0)) := by
  have hh00 : R.Le (R.ofQ 0) (R.ofQ (invSucc N0)) := R.ofQ_le (Q.invSucc_nonneg N0)
  have hinv0 := n1_nonneg (invA (s + -ofR (R.ofQ 1)) a)
  have hCK : R.Le (R.ofQ 0) (R.ofQ (emCKE S (K' + 5) E)) :=
    R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _))))
  -- the bracket at `n = N₀ + 1 + m` is at most the bracket at `N₀` times `h_n²`
  have hbr : ∀ m, R.Le (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) *
        R.pw (R.ofQ (invSucc (N0 + 1 + m))) (i + 4))) K' + n1 (invA (s + -ofR (R.ofQ 1)) a) *
          (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc (N0 + 1 + m))) (K' + 5)))
        ((R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
          n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc N0)) (K' + 3))) *
          (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))) := fun m => by
    have hh : Q.Le (invSucc (N0 + 1 + m)) (invSucc N0) := Q.invSucc_anti (Nat.le_trans (Nat.le_succ N0) (Nat.le_add_right _ m))
    have hhn : R.Le (R.ofQ 0) (R.ofQ (invSucc (N0 + 1 + m))) := R.ofQ_le (Q.invSucc_nonneg _)
    have hs1 : R.Le (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) *
        R.pw (R.ofQ (invSucc (N0 + 1 + m))) (i + 4))) K')
        (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' *
          (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))) := by
      refine R.le_trans (R.sumR_le fun i _ => ?_) (R.le_of_eqv (R.eqv_symm (sumR_mul_const _ _ K')))
      refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (tm_nonneg 1 _)) (R.mul_le_mul_left (n1_nonneg _)
        (pw_split2 hhn (R.ofQ_le hh) (i + 2)))) (R.le_of_eqv ?_)
      exact RE.eqvQ [R.ofQ (tm (qn 1) (i + 5)), n1 (dcoef s a (i + 5)), R.pw (R.ofQ (invSucc N0)) (i + 2), R.ofQ (invSucc (N0 + 1 + m))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 3)))))
        (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 3))) (by decide +kernel)
    have hs2 : R.Le (n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc (N0 + 1 + m))) (K' + 5)))
        (n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc N0)) (K' + 3)) *
          (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))) := by
      refine R.le_trans (R.mul_le_mul_left hinv0 (R.mul_le_mul_left hCK (pw_split2 hhn (R.ofQ_le hh) (K' + 3)))) (R.le_of_eqv ?_)
      exact RE.eqvQ [n1 (invA (s + -ofR (R.ofQ 1)) a), R.ofQ (emCKE S (K' + 5) E), R.pw (R.ofQ (invSucc N0)) (K' + 3), R.ofQ (invSucc (N0 + 1 + m))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 3)))))
        (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 3))) (by decide +kernel)
    refine R.le_trans (R.add_le_add hs1 hs2) (R.le_of_eqv ?_)
    exact RE.eqvQ [R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K',
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc N0)) (K' + 3)), R.ofQ (invSucc (N0 + 1 + m))]
      (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 2) (.var 2))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 2))) (by decide +kernel)
  have hB0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc N0)) (K' + 3))) :=
    tay_add_nn (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _))
      (R.mul_nonneg (n1_nonneg _) (R.pw_nonneg hh00 _))) K') (R.mul_nonneg hinv0 (R.mul_nonneg hCK (R.pw_nonneg hh00 _)))
  generalize R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc N0)) (K' + 3)) = B at hbr hB0 ⊢
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.rpowNeg s.re (N0 + 1) * B) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)) hB0
  refine tail_of_sq hD hA0 N0 fun m => ?_
  have h1 := emterm_tayE hE hS a (n := N0 + 1 + m) (Nat.le_trans hN0 (Nat.succ_le_succ (Nat.le_add_right (N0 + 1) m))) K'
  have hr := R.rpow_mono_n hσ (Nat.le_add_right (N0 + 1) m)
  have hhn : R.Le (R.ofQ 0) (R.ofQ (invSucc (N0 + 1 + m))) := R.ofQ_le (Q.invSucc_nonneg _)
  have hsq : R.Eqv (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))
      (R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (N0 + 1 + m))) (.const (invSucc (N0 + 1 + m))))
      (e2 := .const (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) fun _ => Q.eqv_refl' _
  have hc0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) *
      R.pw (R.ofQ (invSucc (N0 + 1 + m))) (i + 4))) K' + n1 (invA (s + -ofR (R.ofQ 1)) a) *
        (R.ofQ (emCKE S (K' + 5) E) * R.pw (R.ofQ (invSucc (N0 + 1 + m))) (K' + 5))) :=
    tay_add_nn (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _)) (R.mul_nonneg (n1_nonneg _)
      (R.pw_nonneg hhn _))) K') (R.mul_nonneg hinv0 (R.mul_nonneg hCK (R.pw_nonneg hhn _)))
  refine R.le_trans h1 (R.le_trans (rmul_le2 (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hr) (hbr m)
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)) hc0) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (qn 2) * R.rpowNeg s.re (N0 + 1), B, R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (by decide +kernel))) ?_
  exact R.mul_le_mul_left hA0 (R.le_of_eqv hsq)

end C

end TDLean.PureReal
