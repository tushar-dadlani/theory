/-
  TDLean.Constructive.CxZetaLog -- **`|ζ(σ+it)| = O(log t)` near `σ = 1`**.

  * For `n ≥ S ≥ ‖s‖` the terms of `η` satisfy `‖cₙ(s)‖ ≤ 2(1 + (C₁+2)(S+1))(n+1)^{−1−δ}` with
    an absolute `C₁` (`Cx.cterm_le1`), so the tail of `η` past `N` is `≤ 1` once
    `N + 1 ≥ (4 K₁(S) + 1)²` -- polynomial in `S` (`Cx.eta_tail`).
  * The head telescopes: `Σ_{n ≤ N} cₙ(s) = Σ_{n ≤ N} (n+1)^{−s} − (1 − (N+2)^{1−s})/(s−1)`
    (`Cx.dsum_cterm`), so `ζ(s) = Σ_{n ≤ N} (n+1)^{−s} + (N+2)^{1−s}/(s−1) + tail`
    (`Cx.zetaC_split`).
  * **`|ζ(s)| ≤ 2e(1 + log(N+1)) + 4e + 1`** for `σ ≥ 1 − y`, `y log(N+2) ≤ 1`, `|t| ≥ 1`
    (`Cx.zeta_log_bound`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The terms of `η` for `n ≥ ‖s‖` -/

/-- The absolute constant for `n ≥ S`. -/
abbrev Kb1 (S : Nat) : Nat := 1 + (Cbd 1 + 2) * (S + 1)

theorem wgap_small {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) {n : Nat}
    (hn : S ≤ n) : R.Le (norm (wgap s n)) (R.ofQ (mq 1)) :=
  R.le_trans (wgap_le hS n) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (S + 1))) (.const (invSucc n)))
    (e2 := .const (ofInt ((S + 1 : Nat) : Int) * invSucc n)) fun _ => Q.eqv_refl _))
    (R.ofQ_le (Q.le_trans (ofInt_mul_invSucc_le (m := 0) (by omega))
      (by unfold Q.Le invSucc mq ofInt; decide))))

theorem bracket_le1 {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) {n : Nat}
    (hn : S ≤ n) : R.Le (norm (bracket s n)) (R.ofQ (mq (Kb1 S) * invSucc n)) := by
  have hX : R.Le (norm (ofR (xgap n))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (xgap_nonneg n)))
      (xgap_le_one n)
  have hP := R.le_trans (phi_sub_one_le (wgap_small hS hn)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (wgap_le hS n))
  have h2 : R.Le (norm (ofR (xgap n) * (phi (wgap s n) + -ofR (R.ofQ 1))))
      (R.ofQ (mq (Cbd 1 + 2)) * (R.ofQ (mq (S + 1)) * R.ofQ (invSucc n))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hX (norm_nonneg _))
      (R.le_of_eqv_of_le (RE.eqv [norm (phi (wgap s n) + -ofR (R.ofQ 1))]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact one_mul' _) hP))
  have h1 : R.Le (norm (ofR (R.ofQ 1) + -ofR (xgap n))) (R.ofQ (invSucc n)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (one_sub_ofR _)) (norm_ofR _))
      (one_sub_xgap_le n)
  refine R.le_of_eqv_of_le (norm_respects (bracket_alg _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (norm_neg _) h2)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc n)) (.mul (.const (mq (Cbd 1 + 2)))
    (.mul (.const (mq (S + 1))) (.const (invSucc n))))) (e2 := .const (mq (Kb1 S) * invSucc n))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv Kb1; simp only [add_num, add_den, mul_num, mul_den, mq,
        ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem cterm_le1 {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    {n : Nat} (hn : S ≤ n) :
    R.Le (norm (cterm s n))
      (R.ofQ (mq (2 * Kb1 S)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) := by
  have hn0 := R.ofQ_mul_nonneg (ofInt_nonneg 2) (R.rpow_nonneg s.re n)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_npow_le s n)
    (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' hn0 (bracket_le1 hS hn)) ?_))
  have ha := R.rpow_anti (R.add_le_add (R.le_refl (R.ofQ 1)) hs) n
  have e := rpow_div_succ s.re n
  generalize R.rpowNeg s.re n = P at e ⊢
  generalize R.rpowNeg (R.ofQ 1 + s.re) n = P1 at e ha
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [P] (e1 := .mul (.mul (.const (mq 2))
    (.var 0)) (.const (mq (Kb1 S) * invSucc n))) (e2 := .mul (.const (mq (2 * Kb1 S)))
      (.mul (.var 0) (.const (invSucc n)))) fun v => by
        simp only [RE.ev]; generalize v 0 = u
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.mul_respects (R.eqv_refl _) e))) (R.mul_le_mul_ofQ (ofInt_nonneg _) ha)

theorem re3_alg (A B C : Cx) : Eqv (A + B + -C) ((A + -C) + B) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 4))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.var 2)))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 5))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.var 3)))
    fun v => by qring⟩

/-- The terms from `S` on. -/
def ctermT (s : Cx) (S : Nat) (n : Nat) : Cx := if n < S then ofR (R.ofQ 0) else cterm s n

theorem ctermT_bound {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    DBound (ctermT s S) (2 * Kb1 S) j := by
  intro n
  unfold ctermT
  split
  · exact R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.mul_nonneg
      (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
  · next h => exact cterm_le1 hs hS (by omega)

theorem dsum_ctermT {s : Cx} {S N : Nat} (hN : S ≤ N) : ∀ d,
    Eqv (dsum (cterm s) (N + d) + -dsum (cterm s) N)
      (dsum (ctermT s S) (N + d) + -dsum (ctermT s S) N)
  | 0 => eqv_trans (sub_self_zero _) (eqv_symm (sub_self_zero _))
  | d + 1 => by
    have ih := dsum_ctermT (s := s) hN d
    have e : ctermT s S (N + d + 1) = cterm s (N + d + 1) := by
      unfold ctermT; rw [if_neg (by omega)]
    show Eqv (dsum (cterm s) (N + d) + cterm s (N + d + 1) + -dsum (cterm s) N)
      (dsum (ctermT s S) (N + d) + ctermT s S (N + d + 1) + -dsum (ctermT s S) N)
    rw [e]
    exact eqv_trans (re3_alg _ _ _) (eqv_trans (add_respects ih (eqv_refl _))
      (eqv_symm (re3_alg _ _ _)))

theorem sub_via (A B E : Cx) : Eqv (A + -E) ((B + -E) + -(B + -A)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, E.re, E.im]
    (e1 := (.add (.var 0) (.neg (.var 4))))
    (e2 := (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 0))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, E.re, E.im]
    (e1 := (.add (.var 1) (.neg (.var 5))))
    (e2 := (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 1))))))
    fun v => by qring⟩

/-- **The tail of `η`**: `‖Σ_{n ≤ N} cₙ − η‖ ≤ 2K₁(j+1)(N+1)^{−δ}` for `N ≥ S`. -/
theorem eta_tail {j S N : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hN : S ≤ N) :
    R.Le (norm (dsum (cterm s) N + -eta j S s hs hS))
      (R.ofQ (mq (2 * Kb1 S * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  obtain ⟨d, hd⟩ : ∃ d, d = dμ (2 * Kb S) j k := ⟨_, rfl⟩
  have e1 := eta_spec hs hS k (N + d) (by omega)
  have e2 := dsum_ctermT (s := s) hN d
  have e3 := dclose (ctermT_bound hs hS) (Nat.le_add_right N d)
  refine R.le_of_eqv_of_le (norm_respects (sub_via _ (dsum (cterm s) (N + d)) _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add e1 (R.le_of_eqv_of_le (norm_neg _)
      (R.le_of_eqv_of_le (norm_respects e2) e3))) (R.le_of_eqv ?_)))
  exact RE.eqv [R.ofQ (mq (2 * Kb1 S * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem tel_alg2 (A B O P1 P2 I : Cx) :
    Eqv ((A + -((O + -P1) * I)) + (B + -((P1 + -P2) * I))) ((A + B) + -((O + -P2) * I)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, O.re, O.im, P1.re, P1.im, P2.re, P2.im, I.re, I.im]
    (e1 := (.add (.add (.var 0) (.neg (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 10)) (.neg
      (.mul (.add (.var 5) (.neg (.var 7))) (.var 11)))))) (.add (.var 2) (.neg (.add (.mul (.add
      (.var 6) (.neg (.var 8))) (.var 10)) (.neg (.mul (.add (.var 7) (.neg (.var 9))) (.var
      11))))))))
    (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.mul (.add (.var 4) (.neg (.var 8))) (.var
      10)) (.neg (.mul (.add (.var 5) (.neg (.var 9))) (.var 11)))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, O.re, O.im, P1.re, P1.im, P2.re, P2.im, I.re, I.im]
    (e1 := (.add (.add (.var 1) (.neg (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 11)) (.mul
      (.add (.var 5) (.neg (.var 7))) (.var 10))))) (.add (.var 3) (.neg (.add (.mul (.add (.var
      6) (.neg (.var 8))) (.var 11)) (.mul (.add (.var 7) (.neg (.var 9))) (.var 10)))))))
    (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.mul (.add (.var 4) (.neg (.var 8))) (.var
      11)) (.mul (.add (.var 5) (.neg (.var 9))) (.var 10))))))
    fun v => by qring⟩

/-- **The head telescopes**: `Σ_{n ≤ N} cₙ(s) = Σ_{n ≤ N} (n+1)^{−s} − (1 − (N+2)^{1−s})/(s−1)`. -/
theorem dsum_ctel (s : Cx) (a : Apart s (ofR (R.ofQ 1))) : ∀ N,
    Eqv (dsum (cterm s) N) (dsum (npow s) N +
      -((ofR (R.ofQ 1) + -npow (s + -ofR (R.ofQ 1)) (N + 1)) * inv (s + -ofR (R.ofQ 1)) a))
  | 0 => eqv_trans (cterm_identity s a 0) (add_respects (eqv_refl _) (neg_respects
      (mul_respects (add_respects (npow_zero _) (eqv_refl _)) (eqv_refl _))))
  | N + 1 => eqv_trans (add_respects (dsum_ctel s a N) (cterm_identity s a (N + 1)))
      (tel_alg2 _ _ _ _ _ _)

theorem zsplit_alg (I A P T : Cx) :
    Eqv (I + ((A + -((ofR (R.ofQ 1) + -P) * I)) + T)) ((A + P * I) + T) :=
  ⟨RE.eqv [I.re, I.im, A.re, A.im, P.re, P.im, T.re, T.im]
    (e1 := (.add (.var 0) (.add (.add (.var 2) (.neg (.add (.mul (.add (.const 1) (.neg (.var 4)))
      (.var 0)) (.neg (.mul (.add (.const 0) (.neg (.var 5))) (.var 1)))))) (.var 6))))
    (e2 := (.add (.add (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))
      (.var 6)))
    fun v => by qringc,
  RE.eqv [I.re, I.im, A.re, A.im, P.re, P.im, T.re, T.im]
    (e1 := (.add (.var 1) (.add (.add (.var 3) (.neg (.add (.mul (.add (.const 1) (.neg (.var 4)))
      (.var 1)) (.mul (.add (.const 0) (.neg (.var 5))) (.var 0))))) (.var 7))))
    (e2 := (.add (.add (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.var
      7)))
    fun v => by qringc⟩

/-- **`ζ(s) = Σ_{n ≤ N} (n+1)^{−s} + (N+2)^{1−s}/(s−1) + (η − Σ_{n ≤ N} cₙ)`.** -/
theorem zetaC_split {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) (N : Nat) :
    Eqv (zetaC j S s hs hS a) ((dsum (npow s) N + npow (s + -ofR (R.ofQ 1)) (N + 1) *
      inv (s + -ofR (R.ofQ 1)) a) + (eta j S s hs hS + -dsum (cterm s) N)) := by
  have e : Eqv (eta j S s hs hS) (dsum (cterm s) N + (eta j S s hs hS + -dsum (cterm s) N)) :=
    back_alg _ _
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans e (add_respects (dsum_ctel s a N)
    (eqv_refl _)))) (zsplit_alg _ _ _ _)

/-! ## The bound -/

/-- `s` is apart from `1` when `|t| ≥ 1`. -/
def apart1 {s : Cx} (ht : R.Le (R.ofQ 1) (R.abs s.im)) : Apart s (ofR (R.ofQ 1)) :=
  ⟨0, by
    change R.Le (R.ofQ (invSucc 0)) (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ 0))
    refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
      (e2 := .add (.const 0) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.abs_nonneg _) ht))
      (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .var 0)
        (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2))))⟩

/-- `(n+1)^{−σ} ≤ e/(n+1)` for `σ ≥ 1 − y`, `y log(n+1) ≤ 1`. -/
theorem rpow_le_e {σ y : R} {n : Nat} (hy0 : R.Le (R.ofQ 0) y) (hσ : R.Le (R.ofQ 1 + -y) σ)
    (hyl : R.Le (y * R.lnat n) (R.ofQ 1)) :
    R.Le (R.rpowNeg σ n) (R.exp (R.ofQ 1) * R.ofQ (invSucc n)) := by
  have hl := R.lnat_nonneg n
  have h1 : R.Le (-(σ * R.lnat n)) (R.ofQ 1 + -R.lnat n) :=
    R.le_trans (R.neg_le_neg (R.mul_le_mul_nonneg hσ hl)) (R.le_trans (R.le_of_eqv (RE.eqv
      [y, R.lnat n] (e1 := .neg (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qringc))
      (R.add_le_add hyl (R.le_refl _)))
  exact R.le_trans (R.exp_mono h1) (R.le_of_eqv (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat n))))

/-- **`‖Σ_{n ≤ M} (n+1)^{−s}‖ ≤ 2e(1 + log(M+1))`.** -/
theorem npow_sum_bd {s : Cx} {y : R} {N : Nat} (hy0 : R.Le (R.ofQ 0) y)
    (hσ : R.Le (R.ofQ 1 + -y) s.re) (hyL : R.Le (y * R.lnat N) (R.ofQ 1)) : ∀ M, M ≤ N →
    R.Le (norm (dsum (npow s) M))
      (R.ofQ (mq 2) * R.exp (R.ofQ 1) * (R.ofQ 1 + R.lnat M)) := by
  have he := R.exp_nonneg (R.ofQ 1)
  have pt : ∀ n, n ≤ N → R.Le (norm (npow s n))
      (R.ofQ (mq 2) * R.exp (R.ofQ 1) * R.ofQ (invSucc n)) := fun n hn =>
    R.le_trans (norm_npow_le s n) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (rpow_le_e hy0 hσ (R.le_trans (R.mul_le_mul_left' hy0 (R.lnat_le hn)) hyL)))
      (R.le_of_eqv (RE.eqv [R.exp (R.ofQ 1)]
        (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.const (invSucc n))))
        (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (invSucc n))) fun v => by qr2)))
  intro M
  induction M with
  | zero => intro _; exact R.le_trans (pt 0 (Nat.zero_le _)) (R.mul_le_mul_left'
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) he) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 0)) (e2 := .add (.const 1) (.const 0)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.le_refl _)
            (R.lnat_nonneg 0))))
  | succ M ih =>
    intro hM
    have h1 := ih (by omega)
    have h2 := pt (M + 1) hM
    have hg := R.lnat_gap M
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 h2) (R.le_trans
      (R.le_of_eqv (RE.eqv [R.ofQ (mq 2) * R.exp (R.ofQ 1), R.lnat M]
        (e1 := .add (.mul (.var 0) (.add (.const 1) (.var 1))) (.mul (.var 0)
          (.const (invSucc (M + 1)))))
        (e2 := .mul (.var 0) (.add (.add (.const 1) (.var 1)) (.const (invSucc (M + 1)))))
        fun v => by qring)) (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) he)
          (R.le_trans (R.add_le_add (R.le_refl _) hg) (R.le_of_eqv (RE.eqv [R.lnat M,
            R.lnat (M + 1)] (e1 := .add (.add (.const 1) (.var 0)) (.add (.var 1)
              (.neg (.var 0)))) (e2 := .add (.const 1) (.var 1)) fun v => by qring))))))

/-- **`|ζ(σ+it)| ≤ 2e(1 + log(N+1)) + 4e + 1`** for `σ ≥ max(1/2, 1 − y)`, `y log(N+2) ≤ 1`,
  `|t| ≥ 1`, `‖s‖ ≤ S ≤ N`, `(4K₁(S)+1)² ≤ N+1`. -/
theorem zeta_log_bound {S N : Nat} {s : Cx} (hs : ZStrip 1 s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hN : S ≤ N) (hNK : (4 * Kb1 S + 1) ^ (1 + 1) ≤ N + 1)
    (ht : R.Le (R.ofQ 1) (R.abs s.im)) {y : R} (hy0 : R.Le (R.ofQ 0) y)
    (hσ : R.Le (R.ofQ 1 + -y) s.re) (hyL : R.Le (y * R.lnat (N + 1)) (R.ofQ 1)) :
    R.Le (norm (zetaC 1 S s hs hS (apart1 ht)))
      (R.ofQ (mq 2) * R.exp (R.ofQ 1) * (R.ofQ 1 + R.lnat N) +
        R.ofQ (mq 4) * R.exp (R.ofQ 1) + R.ofQ 1) := by
  have he := R.exp_nonneg (R.ofQ 1)
  have hyN : R.Le (y * R.lnat N) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' hy0 (R.lnat_le (Nat.le_succ N))) hyL
  have b1 := npow_sum_bd hy0 hσ hyN N (Nat.le_refl _)
  -- the boundary term
  have hP : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (N + 1))) (R.ofQ (mq 2) * R.exp (R.ofQ 1)) := by
    refine R.le_trans (norm_npow_le _ _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.exp_mono ?_))
    change R.Le (-((s.re + -R.ofQ 1) * R.lnat (N + 1))) (R.ofQ 1)
    refine R.le_trans (R.neg_le_neg (R.mul_le_mul_nonneg (show R.Le (-y) (s.re + -R.ofQ 1) from
      R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .neg (.var 0))
        (e2 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.const 1))) fun v => by qringc))
        (R.add_le_add hσ (R.le_refl _))) (R.lnat_nonneg _))) (R.le_trans (R.le_of_eqv (RE.eqv
          [y, R.lnat (N + 1)] (e1 := .neg (.mul (.neg (.var 0)) (.var 1)))
          (e2 := .mul (.var 0) (.var 1)) fun v => by qring)) hyL)
  have hI := inv_bdK (apart1 ht) rfl
  have b2 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (N + 1) * inv (s + -ofR (R.ofQ 1)) (apart1 ht)))
      (R.ofQ (mq 4) * R.exp (R.ofQ 1)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hP hI (R.mul_nonneg (R.ofQ_le
      (ofInt_nonneg _)) he) (norm_nonneg _)) (R.le_of_eqv (RE.eqv [R.exp (R.ofQ 1)]
        (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (2 * (0 + 1)))))
        (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
            ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))
  -- the tail
  have b3 : R.Le (norm (eta 1 S s hs hS + -dsum (cterm s) N)) (R.ofQ 1) := by
    have t := eta_tail hs hS hN
    have hr := R.rpow_small 1 (4 * Kb1 S) N hNK
    refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans t (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) hr) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (2 * Kb1 S * (1 + 1)))) (.const (invSucc (4 * Kb1 S))))
        (e2 := .const (mq (4 * Kb1 S) * invSucc (4 * Kb1 S))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
            Int.natCast_mul]; first | iring | (push_cast; iring))) (R.le_trans (R.ofQ_le (mq_mul_inv_le _))
              (R.le_refl _)))))
  exact R.le_of_eqv_of_le (norm_respects (zetaC_split hs hS (apart1 ht) N)) (R.le_trans
    (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add b1 b2)) b3))

end Cx

end TDLean.Constructive
