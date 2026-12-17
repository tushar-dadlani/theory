/-
  TDLean.Constructive.CxZetaLip -- **`ζ` is `O(log² t)`-Lipschitz along horizontal segments**.

  For `0 ≤ h`: `|ζ(s+h) − ζ(s)| ≤ h (2e log N (1 + log N) + 4e log(N+1) + 8e) + 2/(k+1)`
  (`Cx.zeta_shift`), from the split `ζ = Σ_{n ≤ N} n^{−s} + N^{1−s}/(s−1) + tail`: each
  `n^{−s−h} − n^{−s} = n^{−s} (e^{−h log n} − 1)` with `|e^{−x} − 1| ≤ x`, the boundary term by
  `1/a − 1/b = (b − a)/(ab)`, and both tails `≤ 1/(k+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPrimorial
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Generic pieces -/

/-- **`‖Σ_{n ≤ M} f n‖ ≤ c (1 + log(M+1))`** for `‖f n‖ ≤ c/(n+1)`. -/
theorem sum_harm_bd {f : Nat → Cx} {c : R} {N : Nat} (hc : R.Le (R.ofQ 0) c)
    (h : ∀ n, n ≤ N → R.Le (norm (f n)) (c * R.ofQ (invSucc n))) : ∀ M, M ≤ N →
    R.Le (norm (dsum f M)) (c * (R.ofQ 1 + R.lnat M)) := by
  intro M
  induction M with
  | zero => intro _; exact R.le_trans (h 0 (Nat.zero_le _)) (R.mul_le_mul_left' hc
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
        (e2 := .add (.const 1) (.const 0)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.le_refl _)
            (R.lnat_nonneg 0))))
  | succ M ih =>
    intro hM
    have h1 := ih (by omega)
    have h2 := h (M + 1) hM
    have hg := R.lnat_gap M
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 h2) (R.le_trans
      (R.le_of_eqv (RE.eqv [c, R.lnat M]
        (e1 := .add (.mul (.var 0) (.add (.const 1) (.var 1))) (.mul (.var 0)
          (.const (invSucc (M + 1)))))
        (e2 := .mul (.var 0) (.add (.add (.const 1) (.var 1)) (.const (invSucc (M + 1)))))
        fun v => by qring)) (R.mul_le_mul_left' hc (R.le_trans (R.add_le_add (R.le_refl _) hg)
          (R.le_of_eqv (RE.eqv [R.lnat M, R.lnat (M + 1)] (e1 := .add (.add (.const 1)
            (.var 0)) (.add (.var 1) (.neg (.var 0)))) (e2 := .add (.const 1) (.var 1))
              fun v => by qring))))))

/-- **`|e^{−x} − 1| ≤ x`** for `x ≥ 0`. -/
theorem exp_gap {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (R.abs (R.exp (-x) + -R.ofQ 1)) x := by
  have h1 : R.Le (R.exp (-x)) (R.ofQ 1) :=
    R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg hx) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)))) (R.le_of_eqv R.exp_zero)
  have h2 := R.one_sub_le_exp_neg hx
  refine R.abs_le_of_both (R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_trans (R.le_of_eqv
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by qr2)) hx))
    (R.le_trans (R.neg_le_neg (R.add_le_add h2 (R.le_refl _))) (R.le_of_eqv (RE.eqv [x]
      (e1 := .neg (.add (.add (.const 1) (.neg (.var 0))) (.neg (.const 1)))) (e2 := .var 0)
      fun v => by qringc)))

/-- **`(n+1)^{−(s+h)} = (n+1)^{−s} e^{−h log(n+1)}`.** -/
theorem npow_shift (s : Cx) (h : R) (n : Nat) :
    Eqv (npow (s + ofR h) n) (npow s n * ofR (R.exp (-(h * R.lnat n)))) := by
  have e : Eqv (-((s + ofR h) * ofR (R.lnat n))) (-(s * ofR (R.lnat n)) + ofR (-(h * R.lnat n))) :=
    ⟨RE.eqv [s.re, s.im, h, R.lnat n]
      (e1 := .neg (.add (.mul (.add (.var 0) (.var 2)) (.var 3))
        (.neg (.mul (.add (.var 1) (.const 0)) (.const 0)))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))))
        (.neg (.mul (.var 2) (.var 3)))) fun v => by qringc,
     RE.eqv [s.re, s.im, h, R.lnat n]
      (e1 := .neg (.add (.mul (.add (.var 0) (.var 2)) (.const 0))
        (.mul (.add (.var 1) (.const 0)) (.var 3))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))) (.const 0))
      fun v => by qringc⟩
  exact eqv_trans (exp_respects e) (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _)
    (exp_ofR _)))

theorem ds_alg (A a B b : Cx) : Eqv ((A + a) + -(B + b)) ((A + -B) + (a + -b)) :=
  ⟨RE.eqv [A.re, A.im, a.re, a.im, B.re, B.im, b.re, b.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
    fun v => by qring,
  RE.eqv [A.re, A.im, a.re, a.im, B.re, B.im, b.re, b.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
    fun v => by qring⟩

theorem dsum_sub (f g : Nat → Cx) : ∀ N,
    Eqv (dsum f N + -dsum g N) (dsum (fun n => f n + -g n) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (ds_alg _ _ _ _) (add_respects (dsum_sub f g N) (eqv_refl _))

theorem ivs_alg (Ia Ib a b : Cx) :
    Eqv ((Ia * Ib) * (b + -a)) (Ia * (b * Ib) + -(Ib * (a * Ia))) :=
  ⟨RE.eqv [Ia.re, Ia.im, Ib.re, Ib.im, a.re, a.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.var
      6) (.neg (.var 4)))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.add (.var 7) (.neg (.var 5)))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var
      3))))) (.neg (.mul (.var 1) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))))
      (.neg (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))
      (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))))))
    fun v => by qring,
  RE.eqv [Ia.re, Ia.im, Ib.re, Ib.im, a.re, a.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.var
      7) (.neg (.var 5)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add
      (.var 6) (.neg (.var 4))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))
      (.mul (.var 1) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))))) (.neg (.add
      (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3)
      (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))))
    fun v => by qring⟩

/-- **`1/a − 1/b = (b − a)/(ab)`.** -/
theorem inv_sub (a b : Cx) (ha : Apart0 a) (hb : Apart0 b) :
    Eqv (inv a ha + -inv b hb) ((inv a ha * inv b hb) * (b + -a)) :=
  eqv_symm (eqv_trans (ivs_alg _ _ _ _) (add_respects (eqv_trans (mul_respects (eqv_refl _)
    (mul_inv b hb)) (mul_one_eqv _)) (neg_respects (eqv_trans (mul_respects (eqv_refl _)
      (mul_inv a ha)) (mul_one_eqv _)))))

theorem bd_alg (P E I1 I0 : Cx) :
    Eqv ((P * E) * I1 + -(P * I0))
      ((P * (E + -ofR (R.ofQ 1))) * I1 + P * (I1 + -I0)) :=
  ⟨RE.eqv [P.re, P.im, E.re, E.im, I1.re, I1.im, I0.re, I0.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var
      4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.neg
      (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul
      (.var 1) (.add (.var 3) (.neg (.const 0)))))) (.var 4)) (.neg (.mul (.add (.mul (.var 0)
      (.add (.var 3) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 2) (.neg (.const 1))))) (.var
      5)))) (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.var
      5) (.neg (.var 7))))))))
    fun v => by qringc,
  RE.eqv [P.re, P.im, E.re, E.im, I1.re, I1.im, I0.re, I0.im]
    (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var
      5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.neg (.add
      (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul
      (.var 1) (.add (.var 3) (.neg (.const 0)))))) (.var 5)) (.mul (.add (.mul (.var 0) (.add
      (.var 3) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 2) (.neg (.const 1))))) (.var 4)))
      (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 1) (.add (.var 4) (.neg
      (.var 6)))))))
    fun v => by qringc⟩

theorem sp_alg (A1 B1 T1 A0 B0 T0 : Cx) :
    Eqv ((A1 + B1) + T1 + -((A0 + B0) + T0)) (((A1 + -A0) + (B1 + -B0)) + (T1 + -T0)) :=
  ⟨RE.eqv [A1.re, A1.im, B1.re, B1.im, T1.re, T1.im, A0.re, A0.im, B0.re, B0.im, T0.re, T0.im]
    (e1 := (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.neg (.add (.add (.var 6) (.var 8))
      (.var 10)))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 6))) (.add (.var 2) (.neg (.var 8)))) (.add
      (.var 4) (.neg (.var 10)))))
    fun v => by qring,
  RE.eqv [A1.re, A1.im, B1.re, B1.im, T1.re, T1.im, A0.re, A0.im, B0.re, B0.im, T0.re, T0.im]
    (e1 := (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.neg (.add (.add (.var 7) (.var 9))
      (.var 11)))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 7))) (.add (.var 3) (.neg (.var 9)))) (.add
      (.var 5) (.neg (.var 11)))))
    fun v => by qring⟩

/-! ## The shift bound -/

/-- **The tail of `η` at precision `k`.** -/
theorem tail_small {S N k : Nat} {s : Cx} (hs : ZStrip 1 s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hN : S ≤ N) (hNK : (4 * Kb1 S * (k + 1) + 1) ^ (1 + 1) ≤ N + 1) :
    R.Le (norm (eta 1 S s hs hS + -dsum (cterm s) N)) (R.ofQ (invSucc k)) := by
  have t := eta_tail hs hS hN
  have hr := R.rpow_small 1 (4 * Kb1 S * (k + 1)) N hNK
  refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans t (R.le_trans
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hr) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (2 * Kb1 S * (1 + 1)))) (.const (invSucc (4 * Kb1 S * (k + 1)))))
      (e2 := .const (ofInt ((4 * Kb1 S : Nat) : Int) * invSucc (4 * Kb1 S * (k + 1))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring))) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))))

theorem pe_alg (P E : Cx) : Eqv (P * E + -P) (P * (E + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [P.re, P.im, E.re, E.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 0)))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.const 1))))
        (.neg (.mul (.var 1) (.add (.var 3) (.neg (.const 0)))))) fun v => by qringc,
   RE.eqv [P.re, P.im, E.re, E.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1)))
      (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.const 0))))
        (.mul (.var 1) (.add (.var 2) (.neg (.const 1))))) fun v => by qringc⟩

theorem e_sub_bd {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (norm (ofR (R.exp (-x)) + -ofR (R.ofQ 1))) x :=
  R.le_trans (norm_ofR_sub _ _) (exp_gap hx)

theorem shift1_alg (s : Cx) (h : R) :
    Eqv ((s + ofR h) + -ofR (R.ofQ 1)) ((s + -ofR (R.ofQ 1)) + ofR h) :=
  ⟨RE.eqv [s.re, h] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.const 1)))
      (e2 := .add (.add (.var 0) (.neg (.const 1))) (.var 1)) fun v => by qringc,
   RE.eqv [s.im] (e1 := .add (.add (.var 0) (.const 0)) (.neg (.const 0)))
      (e2 := .add (.add (.var 0) (.neg (.const 0))) (.const 0)) fun v => by qringc⟩

theorem dh_alg (s : Cx) (h : R) :
    Eqv ((s + -ofR (R.ofQ 1)) + -((s + ofR h) + -ofR (R.ofQ 1))) (-ofR h) :=
  ⟨RE.eqv [s.re, h] (e1 := .add (.add (.var 0) (.neg (.const 1)))
      (.neg (.add (.add (.var 0) (.var 1)) (.neg (.const 1))))) (e2 := .neg (.var 1))
      fun v => by qringc,
   RE.eqv [s.im] (e1 := .add (.add (.var 0) (.neg (.const 0)))
      (.neg (.add (.add (.var 0) (.const 0)) (.neg (.const 0))))) (e2 := .neg (.const 0))
      fun v => by qringc⟩

/-- **The horizontal shift bound**: for `0 ≤ h`,
  `|ζ(s+h) − ζ(s)| ≤ h (2e log N (1 + log N) + 4e log(N+1) + 8e) + 2/(k+1)`. -/
theorem zeta_shift {S N k : Nat} {s : Cx} {h : R} (h0 : R.Le (R.ofQ 0) h)
    (hs : ZStrip 1 s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs' : ZStrip 1 (s + ofR h)) (hS' : R.Le (norm (s + ofR h)) (R.ofQ (mq S)))
    (hN : S ≤ N) (hNK : (4 * Kb1 S * (k + 1) + 1) ^ (1 + 1) ≤ N + 1)
    (ht : R.Le (R.ofQ 1) (R.abs s.im)) (ht' : R.Le (R.ofQ 1) (R.abs (s + ofR h).im))
    {y : R} (hy0 : R.Le (R.ofQ 0) y) (hσ : R.Le (R.ofQ 1 + -y) s.re)
    (hyL : R.Le (y * R.lnat (N + 1)) (R.ofQ 1)) :
    R.Le (norm (zetaC 1 S (s + ofR h) hs' hS' (apart1 ht') + -zetaC 1 S s hs hS (apart1 ht)))
      (h * (R.ofQ (mq 2) * R.exp (R.ofQ 1) * R.lnat N * (R.ofQ 1 + R.lnat N) +
        R.ofQ (mq 4) * R.exp (R.ofQ 1) * R.lnat (N + 1) + R.ofQ (mq 8) * R.exp (R.ofQ 1)) +
        (R.ofQ (invSucc k) + R.ofQ (invSucc k))) := by
  have he := R.exp_nonneg (R.ofQ 1)
  have hyN : R.Le (y * R.lnat N) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' hy0 (R.lnat_le (Nat.le_succ N))) hyL
  -- the partial sums
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.exp (R.ofQ 1) * (h * R.lnat N)) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) he) (R.mul_nonneg h0 (R.lnat_nonneg _))
  have bA : R.Le (norm (dsum (npow (s + ofR h)) N + -dsum (npow s) N))
      (R.ofQ (mq 2) * R.exp (R.ofQ 1) * (h * R.lnat N) * (R.ofQ 1 + R.lnat N)) := by
    refine R.le_of_eqv_of_le (norm_respects (dsum_sub _ _ N)) (sum_harm_bd hc (fun n hn => ?_) N
      (Nat.le_refl _))
    have hl := R.lnat_nonneg n
    have hx : R.Le (R.ofQ 0) (h * R.lnat n) := R.mul_nonneg h0 hl
    have hpt := R.le_trans (norm_npow_le s n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (rpow_le_e hy0 hσ (R.le_trans (R.mul_le_mul_left' hy0 (R.lnat_le hn)) hyN)))
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (npow_shift s h n)
      (eqv_refl _)) (pe_alg _ _))) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hpt
        (e_sub_bd hx) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg he
          (R.ofQ_le (invSucc_nonneg _)))) (norm_nonneg _)) ?_))
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg he (R.ofQ_le (invSucc_nonneg _)))) (R.mul_le_mul_left' h0 (R.lnat_le hn)))
      (R.le_of_eqv (RE.eqv [R.exp (R.ofQ 1), h * R.lnat N]
        (e1 := .mul (.mul (.const (mq 2)) (.mul (.var 0) (.const (invSucc n)))) (.var 1))
        (e2 := .mul (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.const (invSucc n)))
        fun v => by qring))
  -- the boundary terms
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
  have hI' := inv_bdK (apart1 ht') rfl
  have eP : Eqv (npow ((s + ofR h) + -ofR (R.ofQ 1)) (N + 1))
      (npow (s + -ofR (R.ofQ 1)) (N + 1) * ofR (R.exp (-(h * R.lnat (N + 1))))) :=
    eqv_trans (npow_respects (shift1_alg s h) (N + 1)) (npow_shift _ h (N + 1))
  have hx1 : R.Le (R.ofQ 0) (h * R.lnat (N + 1)) := R.mul_nonneg h0 (R.lnat_nonneg _)
  have hdI : R.Le (norm (inv ((s + ofR h) + -ofR (R.ofQ 1)) (apart1 ht') +
      -inv (s + -ofR (R.ofQ 1)) (apart1 ht))) (R.ofQ (mq 4) * h) := by
    refine R.le_of_eqv_of_le (norm_respects (inv_sub _ _ _ _)) (R.le_trans (norm_mul_le _ _)
      (R.le_trans (rmul_le2 (bd_mul hI' hI) (R.le_of_eqv_of_le (norm_respects (dh_alg s h))
        (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv
          (R.abs_of_nonneg h0))))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_))
    exact R.le_of_eqv (RE.eqv [h] (e1 := .mul (.const (mq (2 * (0 + 1) * (2 * (0 + 1)))))
      (.var 0)) (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by qr2)
  have bB : R.Le (norm (npow ((s + ofR h) + -ofR (R.ofQ 1)) (N + 1) *
        inv ((s + ofR h) + -ofR (R.ofQ 1)) (apart1 ht') +
        -(npow (s + -ofR (R.ofQ 1)) (N + 1) * inv (s + -ofR (R.ofQ 1)) (apart1 ht))))
      (R.ofQ (mq 4) * R.exp (R.ofQ 1) * (h * R.lnat (N + 1)) +
        R.ofQ (mq 8) * R.exp (R.ofQ 1) * h) := by
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (mul_respects eP
      (eqv_refl _)) (eqv_refl _)) (bd_alg _ _ _ _))) (R.le_trans (norm_add_le _ _)
        (R.add_le_add ?_ ?_))
    · refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _)
        (rmul_le2 hP (e_sub_bd hx1) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) he)
          (norm_nonneg _))) hI' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) he) hx1)
        (norm_nonneg _)) (R.le_of_eqv ?_))
      exact RE.eqv [R.exp (R.ofQ 1), h * R.lnat (N + 1)]
        (e1 := .mul (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.const (mq (2 * (0 + 1)))))
        (e2 := .mul (.mul (.const (mq 4)) (.var 0)) (.var 1)) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only
            [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)
    · refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hP hdI (R.mul_nonneg
        (R.ofQ_le (ofInt_nonneg _)) he) (norm_nonneg _)) (R.le_of_eqv ?_))
      exact RE.eqv [R.exp (R.ofQ 1), h]
        (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 4)) (.var 1)))
        (e2 := .mul (.mul (.const (mq 8)) (.var 0)) (.var 1)) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only
            [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)
  -- the tails
  have t1 := tail_small hs' hS' hN hNK
  have t0 := tail_small hs hS hN hNK
  have bT : R.Le (norm ((eta 1 S (s + ofR h) hs' hS' + -dsum (cterm (s + ofR h)) N) +
      -(eta 1 S s hs hS + -dsum (cterm s) N))) (R.ofQ (invSucc k) + R.ofQ (invSucc k)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add t1 (R.le_of_eqv_of_le (norm_neg _) t0))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects
    (zetaC_split hs' hS' (apart1 ht') N) (neg_respects (zetaC_split hs hS (apart1 ht) N)))
    (sp_alg _ _ _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add bA bB)) bT) (R.add_le_add (R.le_of_eqv ?_)
        (R.le_refl _))))
  exact RE.eqv [R.exp (R.ofQ 1), h, R.lnat N, R.lnat (N + 1)]
    (e1 := .add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 2)))
        (.add (.const 1) (.var 2)))
      (.add (.mul (.mul (.const (mq 4)) (.var 0)) (.mul (.var 1) (.var 3)))
        (.mul (.mul (.const (mq 8)) (.var 0)) (.var 1))))
    (e2 := .mul (.var 1) (.add (.add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.var 2))
        (.add (.const 1) (.var 2))) (.mul (.mul (.const (mq 4)) (.var 0)) (.var 3)))
      (.mul (.const (mq 8)) (.var 0)))) fun v => by qring

end Cx

end TDLean.Constructive
