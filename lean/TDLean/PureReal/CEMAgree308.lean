/-
  TDLean.PureReal.CEMAgree308 -- **H215: the sharp Euler-Maclaurin zeta agrees with the continuation, with no axioms at all** (the parts of
  `TDLean.Constructive.CxEMAgree` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave255.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMTail308

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem ag_split (c X Y : C) : Eqv c ((c + -X + -Y) + X + Y) :=
  ⟨RE.eqvQ [c.re, c.im, X.re, X.im, Y.re, Y.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))) (.var 2)) (.var 4))) (by decide +kernel),
  RE.eqvQ [c.re, c.im, X.re, X.im, Y.re, Y.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))) (.var 3)) (.var 5))) (by decide +kernel)⟩
theorem ag_tstep (E e q r a0 a1 a2 b0 b1 b2 : C) : Eqv ((E + q * (a0 + -a1) + r * (b0 + -b1)) + ((e + q * (a1 + -a2)) + r * (b1 + -b2))) ((E + e) + q * (a0 + -a2) + r * (b0 + -b2)) :=
  ⟨RE.eqvQ [E.re, E.im, e.re, e.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a1.re, a1.im, a2.re, a2.im, b0.re, b0.im, b1.re, b1.im, b2.re, b2.im]
    (e1 := (.add (.add (.add (.var 0) (.add (.mul (.var 4) (.add (.var 8) (.neg (.var 10)))) (.neg (.mul (.var 5) (.add (.var 9) (.neg (.var 11))))))) (.add (.mul (.var 6) (.add (.var 14) (.neg (.var 16)))) (.neg (.mul (.var 7) (.add (.var 15) (.neg (.var 17))))))) (.add (.add (.var 2) (.add (.mul (.var 4) (.add (.var 10) (.neg (.var 12)))) (.neg (.mul (.var 5) (.add (.var 11) (.neg (.var 13))))))) (.add (.mul (.var 6) (.add (.var 16) (.neg (.var 18)))) (.neg (.mul (.var 7) (.add (.var 17) (.neg (.var 19)))))))))
    (e2 := (.add (.add (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.add (.var 8) (.neg (.var 12)))) (.neg (.mul (.var 5) (.add (.var 9) (.neg (.var 13))))))) (.add (.mul (.var 6) (.add (.var 14) (.neg (.var 18)))) (.neg (.mul (.var 7) (.add (.var 15) (.neg (.var 19)))))))) (by decide +kernel),
  RE.eqvQ [E.re, E.im, e.re, e.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a1.re, a1.im, a2.re, a2.im, b0.re, b0.im, b1.re, b1.im, b2.re, b2.im]
    (e1 := (.add (.add (.add (.var 1) (.add (.mul (.var 4) (.add (.var 9) (.neg (.var 11)))) (.mul (.var 5) (.add (.var 8) (.neg (.var 10)))))) (.add (.mul (.var 6) (.add (.var 15) (.neg (.var 17)))) (.mul (.var 7) (.add (.var 14) (.neg (.var 16)))))) (.add (.add (.var 3) (.add (.mul (.var 4) (.add (.var 11) (.neg (.var 13)))) (.mul (.var 5) (.add (.var 10) (.neg (.var 12)))))) (.add (.mul (.var 6) (.add (.var 17) (.neg (.var 19)))) (.mul (.var 7) (.add (.var 16) (.neg (.var 18))))))))
    (e2 := (.add (.add (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.add (.var 9) (.neg (.var 13)))) (.mul (.var 5) (.add (.var 8) (.neg (.var 12)))))) (.add (.mul (.var 6) (.add (.var 15) (.neg (.var 19)))) (.mul (.var 7) (.add (.var 14) (.neg (.var 18))))))) (by decide +kernel)⟩
theorem ag_head (I Z P : C) : Eqv (I + (Z + -((ofR (R.ofQ 1) + -P) * I))) (Z + P * I) :=
  ⟨RE.eqvQ [I.re, I.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 0) (.add (.var 2) (.neg (.add (.mul (.add (.const 1) (.neg (.var 4))) (.var 0)) (.neg (.mul (.add (.const 0) (.neg (.var 5))) (.var 1))))))))
    (e2 := (.add (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))) (by decide +kernel),
  RE.eqvQ [I.re, I.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 1) (.add (.var 3) (.neg (.add (.mul (.add (.const 1) (.neg (.var 4))) (.var 1)) (.mul (.add (.const 0) (.neg (.var 5))) (.var 0)))))))
    (e2 := (.add (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))) (by decide +kernel)⟩
theorem ag_comb (I Z P E q r a0 a2 b0 b2 : C) : Eqv (I + (((Z + P * I) + -I) + ((E + q * (a0 + -a2)) + r * (b0 + -b2)))) ((((Z + P * I) + q * a0) + r * b0) + E + -(q * a2) + -(r * b2)) :=
  ⟨RE.eqvQ [I.re, I.im, E.re, E.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a2.re, a2.im, b0.re, b0.im, b2.re, b2.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 0) (.add (.add (.add (.var 16) (.add (.mul (.var 18) (.var 0)) (.neg (.mul (.var 19) (.var 1))))) (.neg (.var 0))) (.add (.add (.var 2) (.add (.mul (.var 4) (.add (.var 8) (.neg (.var 10)))) (.neg (.mul (.var 5) (.add (.var 9) (.neg (.var 11))))))) (.add (.mul (.var 6) (.add (.var 12) (.neg (.var 14)))) (.neg (.mul (.var 7) (.add (.var 13) (.neg (.var 15))))))))))
    (e2 := (.add (.add (.add (.add (.add (.add (.var 16) (.add (.mul (.var 18) (.var 0)) (.neg (.mul (.var 19) (.var 1))))) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))) (.add (.mul (.var 6) (.var 12)) (.neg (.mul (.var 7) (.var 13))))) (.var 2)) (.neg (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11)))))) (.neg (.add (.mul (.var 6) (.var 14)) (.neg (.mul (.var 7) (.var 15))))))) (by decide +kernel),
  RE.eqvQ [I.re, I.im, E.re, E.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a2.re, a2.im, b0.re, b0.im, b2.re, b2.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 1) (.add (.add (.add (.var 17) (.add (.mul (.var 18) (.var 1)) (.mul (.var 19) (.var 0)))) (.neg (.var 1))) (.add (.add (.var 3) (.add (.mul (.var 4) (.add (.var 9) (.neg (.var 11)))) (.mul (.var 5) (.add (.var 8) (.neg (.var 10)))))) (.add (.mul (.var 6) (.add (.var 13) (.neg (.var 15)))) (.mul (.var 7) (.add (.var 12) (.neg (.var 14)))))))))
    (e2 := (.add (.add (.add (.add (.add (.add (.var 17) (.add (.mul (.var 18) (.var 1)) (.mul (.var 19) (.var 0)))) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))) (.add (.mul (.var 6) (.var 13)) (.mul (.var 7) (.var 12)))) (.var 3)) (.neg (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10))))) (.neg (.add (.mul (.var 6) (.var 15)) (.mul (.var 7) (.var 14)))))) (by decide +kernel)⟩
theorem ag_fin (Zc X H E T A B Ze : C) : Eqv (Zc + -Ze) (((Zc + -X) + (X + -(H + E + -A + -B))) + ((E + -T) + -A + -B) + ((H + T) + -Ze)) :=
  ⟨RE.eqvQ [Zc.re, Zc.im, X.re, X.im, H.re, H.im, E.re, E.im, T.re, T.im, A.re, A.im, B.re, B.im, Ze.re, Ze.im]
    (e1 := (.add (.var 0) (.neg (.var 14))))
    (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.add (.add (.add (.var 4) (.var 6)) (.neg (.var 10))) (.neg (.var 12)))))) (.add (.add (.add (.var 6) (.neg (.var 8))) (.neg (.var 10))) (.neg (.var 12)))) (.add (.add (.var 4) (.var 8)) (.neg (.var 14))))) (by decide +kernel),
  RE.eqvQ [Zc.re, Zc.im, X.re, X.im, H.re, H.im, E.re, E.im, T.re, T.im, A.re, A.im, B.re, B.im, Ze.re, Ze.im]
    (e1 := (.add (.var 1) (.neg (.var 15))))
    (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 3) (.neg (.add (.add (.add (.var 5) (.var 7)) (.neg (.var 11))) (.neg (.var 13)))))) (.add (.add (.add (.var 7) (.neg (.var 9))) (.neg (.var 11))) (.neg (.var 13)))) (.add (.add (.var 5) (.var 9)) (.neg (.var 15))))) (by decide +kernel)⟩
theorem ag_h2 (Z P I : C) : Eqv (Z + -((ofR (R.ofQ 1) + -P) * I)) ((Z + P * I) + -I) :=
  ⟨RE.eqvQ [Z.re, Z.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.var 0) (.neg (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.const 0) (.neg (.var 3))) (.var 5)))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.var 4)))) (by decide +kernel),
  RE.eqvQ [Z.re, Z.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.var 1) (.neg (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 5)) (.mul (.add (.const 0) (.neg (.var 3))) (.var 4))))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg (.var 5)))) (by decide +kernel)⟩

theorem dsum_shift (f : Nat → C) (N : Nat) : ∀ M,
    Eqv (dsum f (N + 1 + M)) (dsum f N + dsum (fun m => f (N + 1 + m)) M)
  | 0 => eqv_refl _
  | M + 1 => eqv_trans (add_respects (dsum_shift f N M) (eqv_refl _)) (add_assoc' _ _ _)

/-- `cₙ = eₙ + ½Δaₙ + (s/12)Δbₙ`. -/
theorem cterm_split (s : C) (n : Nat) : Eqv (cterm s n) (emtermK s n +
    ofR (R.ofQ (invSucc 1)) * (npowN s n + -npowN s (n + 1)) +
    (s * ofR (R.ofQ (invSucc 11))) * (npowN (s + ofR (R.ofQ 1)) n + -npowN (s + ofR (R.ofQ 1)) (n + 1))) :=
  ag_split _ _ _

/-- **Telescoping the tail.** -/
theorem cterm_tel (s : C) (N0 : Nat) : ∀ M,
    Eqv (dsum (fun m => cterm s (N0 + 1 + m)) M) (dsum (fun m => emtermK s (N0 + 1 + m)) M +
      ofR (R.ofQ (invSucc 1)) * (npowN s (N0 + 1) + -npowN s (N0 + 1 + M + 1)) +
      (s * ofR (R.ofQ (invSucc 11))) * (npowN (s + ofR (R.ofQ 1)) (N0 + 1) + -npowN (s + ofR (R.ofQ 1)) (N0 + 1 + M + 1)))
  | 0 => cterm_split s (N0 + 1)
  | M + 1 => eqv_trans (add_respects (cterm_tel s N0 M) (cterm_split s (N0 + 1 + (M + 1)))) (ag_tstep _ _ _ _ _ _ _ _ _ _)

/-- **The finite identity.** -/
theorem em_finite (s : C) (a : Apart s (ofR (R.ofQ 1))) (N0 M : Nat) :
    Eqv (invA (s + -ofR (R.ofQ 1)) a + dsum (cterm s) (N0 + 1 + M))
      ((((zsum s N0 + npowN (s + -ofR (R.ofQ 1)) (N0 + 1) * invA (s + -ofR (R.ofQ 1)) a) +
        ofR (R.ofQ (invSucc 1)) * npowN s (N0 + 1)) + (s * ofR (R.ofQ (invSucc 11))) * npowN (s + ofR (R.ofQ 1)) (N0 + 1)) +
        dsum (fun m => emtermK s (N0 + 1 + m)) M + -(ofR (R.ofQ (invSucc 1)) * npowN s (N0 + 1 + M + 1)) +
        -((s * ofR (R.ofQ (invSucc 11))) * npowN (s + ofR (R.ofQ 1)) (N0 + 1 + M + 1))) := by
  have h1 : Eqv (dsum (cterm s) N0) ((zsum s N0 + npowN (s + -ofR (R.ofQ 1)) (N0 + 1) * invA (s + -ofR (R.ofQ 1)) a) +
      -invA (s + -ofR (R.ofQ 1)) a) :=
    eqv_trans (dsum_cterm s a N0) (eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects
      (add_respects (npowN_zero _) (eqv_refl _)) (eqv_refl _)))) (ag_h2 _ _ _))
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (dsum_shift _ N0 M) (add_respects h1 (cterm_tel s N0 M))))
    (ag_comb _ _ _ _ _ _ _ _ _ _)

theorem npow_end_small {j k n : Nat} {s : C} (hs : R.Le (R.ofQ (invSucc j)) s.re) (hn : (k + 1) ^ (j + 1) ≤ n + 1) :
    R.Le (n1 (npowN s n)) (R.ofQ (qn 2) * R.ofQ (invSucc k)) :=
  R.le_trans (n1_npowN_le s n) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans (R.rpow_anti hs n) (R.rpow_small j k n hn)))

theorem zc_sub_alg (I e D : C) : Eqv ((I + e) + -(I + D)) (-(D + -e)) :=
  ⟨RE.eqvQ [I.re, e.re, D.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .neg (.add (.var 2) (.neg (.var 1)))) (by decide +kernel),
    RE.eqvQ [I.im, e.im, D.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .neg (.add (.var 2) (.neg (.var 1)))) (by decide +kernel)⟩

/-- **`ζ_E = ζ_C` on the strip `Re s > 0`.** -/
theorem zetaE_eqv_zetaC {j S N0 K j' : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (a : Apart s (ofR (R.ofQ 1))) (hD : DBound (fun m => emtermK s (N0 + 1 + m)) K j') :
    Eqv (zetaC j S s hs hS a) (zetaEK N0 s a hD) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 6 + 2 * S) fun k => ?_)
  obtain ⟨M, hM⟩ : ∃ M, M = dμ (2 * Kb S) j k + dμ K j' k + (k + 1) ^ (j + 1) := ⟨_, rfl⟩
  have hM1 : dμ (2 * Kb S) j k ≤ M := hM ▸ Nat.le_trans (Nat.le_add_right _ (dμ K j' k)) (Nat.le_add_right _ _)
  have hM2 : dμ K j' k ≤ M := hM ▸ Nat.le_trans (Nat.le_add_left (dμ K j' k) (dμ (2 * Kb S) j k)) (Nat.le_add_right _ _)
  have hM3 : (k + 1) ^ (j + 1) ≤ M := hM ▸ Nat.le_add_left _ _
  have e1 := eta_spec hs hS k (N0 + 1 + M) (Nat.le_trans hM1 (Nat.le_add_left M (N0 + 1)))
  have e2 := dLim_spec hD k M hM2
  have hfin := em_finite s a N0 M
  have hn : (k + 1) ^ (j + 1) ≤ N0 + 1 + M + 1 + 1 :=
    Nat.le_trans hM3 (Nat.le_trans (Nat.le_add_left M (N0 + 1)) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
  have hA : R.Le (n1 (ofR (R.ofQ (invSucc 1)) * npowN s (N0 + 1 + M + 1))) (R.ofQ (qn 1) * (R.ofQ (qn 2) * R.ofQ (invSucc k))) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 (norm_q_le1 (by decide)) (npow_end_small hs hn)
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
  have hs1 : R.Le (R.ofQ (invSucc j)) (s + ofR (R.ofQ 1)).re := R.le_trans hs (le_add_nn (R.ofQ_le (by decide)))
  have hB : R.Le (n1 ((s * ofR (R.ofQ (invSucc 11))) * npowN (s + ofR (R.ofQ 1)) (N0 + 1 + M + 1)))
      ((R.ofQ (qn S) * R.ofQ (qn 1)) * (R.ofQ (qn 2) * R.ofQ (invSucc k))) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 (R.le_trans (n1_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by decide)) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))
      (npow_end_small hs1 hn) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (n1_nonneg _))
  unfold zetaC
  refine R.le_of_eqv_of_le (n1_respects (ag_fin _ (invA (s + -ofR (R.ofQ 1)) a + dsum (cterm s) (N0 + 1 + M)) _ _ _ _ _ _))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (R.eqv_trans (n1_respects (zc_sub_alg _ _ _)) (n1_neg _)) e1)
        (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects hfin (eqv_refl _)) (sub_self_zero _))))))
      (R.le_trans (nadd3 _ _ _) (R.add_le_add (R.add_le_add e2 (R.le_of_eqv_of_le (n1_neg _) hA))
        (R.le_of_eqv_of_le (n1_neg _) hB)))))
      (R.le_of_eqv (n1_zero_eqv (sub_self_zero _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc k + invSucc k)) (.const 0))
      (.add (.add (.const (invSucc k + invSucc k)) (.mul (.const (qn 1)) (.mul (.const (qn 2)) (.const (invSucc k)))))
        (.mul (.mul (.const (qn S)) (.const (qn 1))) (.mul (.const (qn 2)) (.const (invSucc k)))))) (.const 0))
    (e2 := .add (.const 0) (.const (qn (6 + 2 * S) * invSucc k))) fun v => by
      show Q.Eqv ((((invSucc k + invSucc k) + (0)) + (((invSucc k + invSucc k) + ((qn 1) * ((qn 2) * (invSucc k)))) + (((qn S) * (qn 1)) * ((qn 2) * (invSucc k))))) + (0)) ((0) + (qn (6 + 2 * S) * invSucc k))
      pring

end C

end TDLean.PureReal
