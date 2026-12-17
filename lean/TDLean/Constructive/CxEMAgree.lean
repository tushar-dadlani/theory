/-
  TDLean.Constructive.CxEMAgree -- **the Euler–Maclaurin continuation agrees with `ζ_C`** on `Re s > 0`.

  For every `M`: `1/(s−1) + Σ_{n ≤ N₀+1+M} cₙ = H + Σ_{m ≤ M} e_{N₀+1+m} − ½(N₀+M+3)^{−s} − (s/12)(N₀+M+3)^{−s−1}`
  with `H = Σ_{n≤N₀}(n+1)^{−s} + (N₀+2)^{1−s}/(s−1) + ½(N₀+2)^{−s} + (s/12)(N₀+2)^{−s−1}` (`Cx.em_finite`): the head
  from `Cx.dsum_cterm`, the tail by telescoping `cₙ = eₙ + ½Δaₙ + (s/12)Δbₙ` (`Cx.cterm_tel`). Letting `M → ∞`
  on `Re s > 0`: **`ζ_E = ζ_C`** (`Cx.zetaE_eqv_zetaC`), so `ζ_E` is `ζ` on the strip and continues it to `Re s > −3`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMTail
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ag_split (c X Y : Cx) : Eqv c ((c + -X + -Y) + X + Y) :=
  ⟨RE.eqv [c.re, c.im, X.re, X.im, Y.re, Y.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))) (.var 2)) (.var 4))) fun v => by qringc,
  RE.eqv [c.re, c.im, X.re, X.im, Y.re, Y.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))) (.var 3)) (.var 5))) fun v => by qringc⟩
theorem ag_tstep (E e q r a0 a1 a2 b0 b1 b2 : Cx) : Eqv ((E + q * (a0 + -a1) + r * (b0 + -b1)) + ((e + q * (a1 + -a2)) + r * (b1 + -b2))) ((E + e) + q * (a0 + -a2) + r * (b0 + -b2)) :=
  ⟨RE.eqv [E.re, E.im, e.re, e.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a1.re, a1.im, a2.re, a2.im, b0.re, b0.im, b1.re, b1.im, b2.re, b2.im]
    (e1 := (.add (.add (.add (.var 0) (.add (.mul (.var 4) (.add (.var 8) (.neg (.var 10)))) (.neg (.mul (.var 5) (.add (.var 9) (.neg (.var 11))))))) (.add (.mul (.var 6) (.add (.var 14) (.neg (.var 16)))) (.neg (.mul (.var 7) (.add (.var 15) (.neg (.var 17))))))) (.add (.add (.var 2) (.add (.mul (.var 4) (.add (.var 10) (.neg (.var 12)))) (.neg (.mul (.var 5) (.add (.var 11) (.neg (.var 13))))))) (.add (.mul (.var 6) (.add (.var 16) (.neg (.var 18)))) (.neg (.mul (.var 7) (.add (.var 17) (.neg (.var 19)))))))))
    (e2 := (.add (.add (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.add (.var 8) (.neg (.var 12)))) (.neg (.mul (.var 5) (.add (.var 9) (.neg (.var 13))))))) (.add (.mul (.var 6) (.add (.var 14) (.neg (.var 18)))) (.neg (.mul (.var 7) (.add (.var 15) (.neg (.var 19)))))))) fun v => by qringc,
  RE.eqv [E.re, E.im, e.re, e.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a1.re, a1.im, a2.re, a2.im, b0.re, b0.im, b1.re, b1.im, b2.re, b2.im]
    (e1 := (.add (.add (.add (.var 1) (.add (.mul (.var 4) (.add (.var 9) (.neg (.var 11)))) (.mul (.var 5) (.add (.var 8) (.neg (.var 10)))))) (.add (.mul (.var 6) (.add (.var 15) (.neg (.var 17)))) (.mul (.var 7) (.add (.var 14) (.neg (.var 16)))))) (.add (.add (.var 3) (.add (.mul (.var 4) (.add (.var 11) (.neg (.var 13)))) (.mul (.var 5) (.add (.var 10) (.neg (.var 12)))))) (.add (.mul (.var 6) (.add (.var 17) (.neg (.var 19)))) (.mul (.var 7) (.add (.var 16) (.neg (.var 18))))))))
    (e2 := (.add (.add (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.add (.var 9) (.neg (.var 13)))) (.mul (.var 5) (.add (.var 8) (.neg (.var 12)))))) (.add (.mul (.var 6) (.add (.var 15) (.neg (.var 19)))) (.mul (.var 7) (.add (.var 14) (.neg (.var 18))))))) fun v => by qringc⟩
theorem ag_head (I Z P : Cx) : Eqv (I + (Z + -((ofR (R.ofQ 1) + -P) * I))) (Z + P * I) :=
  ⟨RE.eqv [I.re, I.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 0) (.add (.var 2) (.neg (.add (.mul (.add (.const 1) (.neg (.var 4))) (.var 0)) (.neg (.mul (.add (.const 0) (.neg (.var 5))) (.var 1))))))))
    (e2 := (.add (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))) fun v => by qringc,
  RE.eqv [I.re, I.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 1) (.add (.var 3) (.neg (.add (.mul (.add (.const 1) (.neg (.var 4))) (.var 1)) (.mul (.add (.const 0) (.neg (.var 5))) (.var 0)))))))
    (e2 := (.add (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))) fun v => by qringc⟩
theorem ag_comb (I Z P E q r a0 a2 b0 b2 : Cx) : Eqv (I + (((Z + P * I) + -I) + ((E + q * (a0 + -a2)) + r * (b0 + -b2)))) ((((Z + P * I) + q * a0) + r * b0) + E + -(q * a2) + -(r * b2)) :=
  ⟨RE.eqv [I.re, I.im, E.re, E.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a2.re, a2.im, b0.re, b0.im, b2.re, b2.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 0) (.add (.add (.add (.var 16) (.add (.mul (.var 18) (.var 0)) (.neg (.mul (.var 19) (.var 1))))) (.neg (.var 0))) (.add (.add (.var 2) (.add (.mul (.var 4) (.add (.var 8) (.neg (.var 10)))) (.neg (.mul (.var 5) (.add (.var 9) (.neg (.var 11))))))) (.add (.mul (.var 6) (.add (.var 12) (.neg (.var 14)))) (.neg (.mul (.var 7) (.add (.var 13) (.neg (.var 15))))))))))
    (e2 := (.add (.add (.add (.add (.add (.add (.var 16) (.add (.mul (.var 18) (.var 0)) (.neg (.mul (.var 19) (.var 1))))) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))) (.add (.mul (.var 6) (.var 12)) (.neg (.mul (.var 7) (.var 13))))) (.var 2)) (.neg (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11)))))) (.neg (.add (.mul (.var 6) (.var 14)) (.neg (.mul (.var 7) (.var 15))))))) fun v => by qringc,
  RE.eqv [I.re, I.im, E.re, E.im, q.re, q.im, r.re, r.im, a0.re, a0.im, a2.re, a2.im, b0.re, b0.im, b2.re, b2.im, Z.re, Z.im, P.re, P.im]
    (e1 := (.add (.var 1) (.add (.add (.add (.var 17) (.add (.mul (.var 18) (.var 1)) (.mul (.var 19) (.var 0)))) (.neg (.var 1))) (.add (.add (.var 3) (.add (.mul (.var 4) (.add (.var 9) (.neg (.var 11)))) (.mul (.var 5) (.add (.var 8) (.neg (.var 10)))))) (.add (.mul (.var 6) (.add (.var 13) (.neg (.var 15)))) (.mul (.var 7) (.add (.var 12) (.neg (.var 14)))))))))
    (e2 := (.add (.add (.add (.add (.add (.add (.var 17) (.add (.mul (.var 18) (.var 1)) (.mul (.var 19) (.var 0)))) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))) (.add (.mul (.var 6) (.var 13)) (.mul (.var 7) (.var 12)))) (.var 3)) (.neg (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10))))) (.neg (.add (.mul (.var 6) (.var 15)) (.mul (.var 7) (.var 14)))))) fun v => by qringc⟩
theorem ag_fin (Zc X H E T A B Ze : Cx) : Eqv (Zc + -Ze) (((Zc + -X) + (X + -(H + E + -A + -B))) + ((E + -T) + -A + -B) + ((H + T) + -Ze)) :=
  ⟨RE.eqv [Zc.re, Zc.im, X.re, X.im, H.re, H.im, E.re, E.im, T.re, T.im, A.re, A.im, B.re, B.im, Ze.re, Ze.im]
    (e1 := (.add (.var 0) (.neg (.var 14))))
    (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.add (.add (.add (.var 4) (.var 6)) (.neg (.var 10))) (.neg (.var 12)))))) (.add (.add (.add (.var 6) (.neg (.var 8))) (.neg (.var 10))) (.neg (.var 12)))) (.add (.add (.var 4) (.var 8)) (.neg (.var 14))))) fun v => by qringc,
  RE.eqv [Zc.re, Zc.im, X.re, X.im, H.re, H.im, E.re, E.im, T.re, T.im, A.re, A.im, B.re, B.im, Ze.re, Ze.im]
    (e1 := (.add (.var 1) (.neg (.var 15))))
    (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 3) (.neg (.add (.add (.add (.var 5) (.var 7)) (.neg (.var 11))) (.neg (.var 13)))))) (.add (.add (.add (.var 7) (.neg (.var 9))) (.neg (.var 11))) (.neg (.var 13)))) (.add (.add (.var 5) (.var 9)) (.neg (.var 15))))) fun v => by qringc⟩
theorem ag_h2 (Z P I : Cx) : Eqv (Z + -((ofR (R.ofQ 1) + -P) * I)) ((Z + P * I) + -I) :=
  ⟨RE.eqv [Z.re, Z.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.var 0) (.neg (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.const 0) (.neg (.var 3))) (.var 5)))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.var 4)))) fun v => by qringc,
  RE.eqv [Z.re, Z.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.var 1) (.neg (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 5)) (.mul (.add (.const 0) (.neg (.var 3))) (.var 4))))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg (.var 5)))) fun v => by qringc⟩

theorem dsum_shift (f : Nat → Cx) (N : Nat) : ∀ M,
    Eqv (dsum f (N + 1 + M)) (dsum f N + dsum (fun m => f (N + 1 + m)) M)
  | 0 => eqv_refl _
  | M + 1 => eqv_trans (add_respects (dsum_shift f N M) (eqv_refl _)) (add_assoc' _ _ _)

/-- `cₙ = eₙ + ½Δaₙ + (s/12)Δbₙ`. -/
theorem cterm_split (s : Cx) (n : Nat) : Eqv (cterm s n) (emterm s n +
    ofR (R.ofQ (invSucc 1)) * (npow s n + -npow s (n + 1)) +
    (s * ofR (R.ofQ (invSucc 11))) * (npow (s + ofR (R.ofQ 1)) n + -npow (s + ofR (R.ofQ 1)) (n + 1))) :=
  ag_split _ _ _

/-- **Telescoping the tail.** -/
theorem cterm_tel (s : Cx) (N0 : Nat) : ∀ M,
    Eqv (dsum (fun m => cterm s (N0 + 1 + m)) M) (dsum (fun m => emterm s (N0 + 1 + m)) M +
      ofR (R.ofQ (invSucc 1)) * (npow s (N0 + 1) + -npow s (N0 + 1 + M + 1)) +
      (s * ofR (R.ofQ (invSucc 11))) * (npow (s + ofR (R.ofQ 1)) (N0 + 1) + -npow (s + ofR (R.ofQ 1)) (N0 + 1 + M + 1)))
  | 0 => cterm_split s (N0 + 1)
  | M + 1 => eqv_trans (add_respects (cterm_tel s N0 M) (cterm_split s (N0 + 1 + (M + 1)))) (ag_tstep _ _ _ _ _ _ _ _ _ _)

/-- **The finite identity.** -/
theorem em_finite (s : Cx) (a : Apart s (ofR (R.ofQ 1))) (N0 M : Nat) :
    Eqv (inv (s + -ofR (R.ofQ 1)) a + dsum (cterm s) (N0 + 1 + M))
      ((((zsum s N0 + npow (s + -ofR (R.ofQ 1)) (N0 + 1) * inv (s + -ofR (R.ofQ 1)) a) +
        ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1)) + (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1)) +
        dsum (fun m => emterm s (N0 + 1 + m)) M + -(ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1 + M + 1)) +
        -((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1 + M + 1))) := by
  have h1 : Eqv (dsum (cterm s) N0) ((zsum s N0 + npow (s + -ofR (R.ofQ 1)) (N0 + 1) * inv (s + -ofR (R.ofQ 1)) a) +
      -inv (s + -ofR (R.ofQ 1)) a) :=
    eqv_trans (dsum_cterm s a N0) (eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects
      (add_respects (npow_zero _) (eqv_refl _)) (eqv_refl _)))) (ag_h2 _ _ _))
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (dsum_shift _ N0 M) (add_respects h1 (cterm_tel s N0 M))))
    (ag_comb _ _ _ _ _ _ _ _ _ _)

theorem npow_end_small {j k n : Nat} {s : Cx} (hs : R.Le (R.ofQ (invSucc j)) s.re) (hn : (k + 1) ^ (j + 1) ≤ n + 1) :
    R.Le (norm (npow s n)) (R.ofQ (mq 2) * R.ofQ (invSucc k)) :=
  R.le_trans (norm_npow_le s n) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (R.rpow_anti hs n) (R.rpow_small j k n hn)))

theorem zc_sub_alg (I e D : Cx) : Eqv ((I + e) + -(I + D)) (-(D + -e)) :=
  ⟨RE.eqv [I.re, e.re, D.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .neg (.add (.var 2) (.neg (.var 1)))) fun v => by qringc,
    RE.eqv [I.im, e.im, D.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .neg (.add (.var 2) (.neg (.var 1)))) fun v => by qringc⟩

/-- **`ζ_E = ζ_C` on the strip `Re s > 0`.** -/
theorem zetaE_eqv_zetaC {j S N0 K j' : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j') :
    Eqv (zetaC j S s hs hS a) (zetaE N0 s a hD) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 6 + 2 * S) fun k => ?_)
  obtain ⟨M, hM⟩ : ∃ M, M = dμ (2 * Kb S) j k + dμ K j' k + (k + 1) ^ (j + 1) := ⟨_, rfl⟩
  have e1 := eta_spec hs hS k (N0 + 1 + M) (by omega)
  have e2 := dLim_spec hD k M (by omega)
  have hfin := em_finite s a N0 M
  have hn : (k + 1) ^ (j + 1) ≤ N0 + 1 + M + 1 + 1 := by omega
  have hA : R.Le (norm (ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1 + M + 1))) (R.ofQ (mq 1) * (R.ofQ (mq 2) * R.ofQ (invSucc k))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (npow_end_small hs hn)
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hs1 : R.Le (R.ofQ (invSucc j)) (s + ofR (R.ofQ 1)).re := R.le_trans hs (le_add_nn (R.ofQ_le (by unfold Q.Le; decide)))
  have hB : R.Le (norm ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1 + M + 1)))
      ((R.ofQ (mq S) * R.ofQ (mq 1)) * (R.ofQ (mq 2) * R.ofQ (invSucc k))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (npow_end_small hs1 hn) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  unfold zetaC
  refine R.le_of_eqv_of_le (norm_respects (ag_fin _ (inv (s + -ofR (R.ofQ 1)) a + dsum (cterm s) (N0 + 1 + M)) _ _ _ _ _ _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (zc_sub_alg _ _ _)) (norm_neg _)) e1)
        (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects hfin (eqv_refl _)) (sub_self_zero _))))))
      (R.le_trans (nadd3 _ _ _) (R.add_le_add (R.add_le_add e2 (R.le_of_eqv_of_le (norm_neg _) hA))
        (R.le_of_eqv_of_le (norm_neg _) hB)))))
      (R.le_of_eqv (norm_zero_eqv (sub_self_zero _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc k + invSucc k)) (.const 0))
      (.add (.add (.const (invSucc k + invSucc k)) (.mul (.const (mq 1)) (.mul (.const (mq 2)) (.const (invSucc k)))))
        (.mul (.mul (.const (mq S)) (.const (mq 1))) (.mul (.const (mq 2)) (.const (invSucc k)))))) (.const 0))
    (e2 := .add (.const 0) (.const (ofInt ((6 + 2 * S : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
