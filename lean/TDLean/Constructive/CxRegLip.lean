/-
  TDLean.Constructive.CxRegLip -- **W389a: local Lipschitz bounds are global on the strip piece**.

  `Cx.Reg σ_L y₀ = {σ_L ≤ Re w ≤ 3, |Im w − y₀| ≤ 1}` is convex (`Cx.reg_comb`) and has `L¹`-diameter at most `5`
  for `σ_L ≥ 0` (`Cx.reg_diam`). Cutting the segment `b → a` into `n + 1 = 5(d₀+1) + 1` pieces of length
  `≤ 1/(d₀+1)` and summing, **a Lipschitz bound for nearby points holds for all pairs** (`Cx.reg_lip`).
  With `Cx.deriv_lip` this turns a derivative bound into the global Lipschitz bound of `Cx.ChainHyp`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogChain2
import TDLean.Constructive.CxCauchyPrep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rl_le_comb {lo x y : R} {t : Q} (h0 : Q.Le 0 t) (h1 : Q.Le t 1) (hx : R.Le lo x) (hy : R.Le lo y) :
    R.Le lo (R.ofQ (1 + -t) * y + R.ofQ t * x) := by
  have ht' : Q.Le 0 (1 + -t) := by
    unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; push_cast at *; omega
  refine R.le_trans (R.le_of_eqv (RE.eqv [lo] (e1 := .var 0) (e2 := .add (.mul (.const (1 + -t)) (.var 0)) (.mul (.const t) (.var 0)))
    fun v => by qrlf)) (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le ht') hy) (R.mul_le_mul_left' (R.ofQ_le h0) hx))

theorem rl_comb_le {hi x y : R} {t : Q} (h0 : Q.Le 0 t) (h1 : Q.Le t 1) (hx : R.Le x hi) (hy : R.Le y hi) :
    R.Le (R.ofQ (1 + -t) * y + R.ofQ t * x) hi := by
  have ht' : Q.Le 0 (1 + -t) := by
    unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; push_cast at *; omega
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le ht') hy) (R.mul_le_mul_left' (R.ofQ_le h0) hx))
    (R.le_of_eqv (RE.eqv [hi] (e1 := .add (.mul (.const (1 + -t)) (.var 0)) (.mul (.const t) (.var 0))) (e2 := .var 0)
      fun v => by qrlf))

/-- **The strip piece is convex.** -/
theorem reg_comb {σL y0 : Q} {a b : Cx} (ha : Reg σL y0 a) (hb : Reg σL y0 b) {t : Q} (h0 : Q.Le 0 t) (h1 : Q.Le t 1) :
    Reg σL y0 (b + ofR (R.ofQ t) * (a + -b)) := by
  have er : R.Eqv (b + ofR (R.ofQ t) * (a + -b)).re (R.ofQ (1 + -t) * b.re + R.ofQ t * a.re) :=
    RE.eqv [b.re, a.re, a.im, b.im] (e1 := .add (.var 0) (.add (.mul (.const t) (.add (.var 1) (.neg (.var 0))))
      (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 3)))))))
      (e2 := .add (.mul (.const (1 + -t)) (.var 0)) (.mul (.const t) (.var 1))) fun v => by qrlf
  have ei : R.Eqv ((b + ofR (R.ofQ t) * (a + -b)).im + -R.ofQ y0)
      (R.ofQ (1 + -t) * (b.im + -R.ofQ y0) + R.ofQ t * (a.im + -R.ofQ y0)) :=
    RE.eqv [b.im, a.im, a.re, b.re] (e1 := .add (.add (.var 0) (.add (.mul (.const t) (.add (.var 1) (.neg (.var 0))))
      (.mul (.const 0) (.add (.var 2) (.neg (.var 3)))))) (.neg (.const y0)))
      (e2 := .add (.mul (.const (1 + -t)) (.add (.var 0) (.neg (.const y0)))) (.mul (.const t) (.add (.var 1) (.neg (.const y0)))))
      fun v => by qrlf
  have ht' : Q.Le 0 (1 + -t) := by
    unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; push_cast at *; omega
  refine ⟨R.le_trans (rl_le_comb h0 h1 ha.1 hb.1) (R.le_of_eqv (R.eqv_symm er)),
    R.le_trans (R.le_of_eqv er) (rl_comb_le h0 h1 ha.2.1 hb.2.1), ?_⟩
  refine R.le_trans (R.le_of_eqv (R.abs_respects ei)) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le ht'))
    (R.eqv_refl _)))) (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le h0))
      (R.eqv_refl _))))) ?_
  exact rl_comb_le h0 h1 ha.2.2 hb.2.2

/-- **The diameter is at most `5`** (`σ_L ≥ 0`). -/
theorem reg_diam {σL y0 : Q} (hσ : Q.Le 0 σL) {a b : Cx} (ha : Reg σL y0 a) (hb : Reg σL y0 b) :
    R.Le (norm (a + -b)) (R.ofQ (mq 5)) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ σL) := R.ofQ_le hσ
  have hre : R.Le (R.abs (a.re + -b.re)) (R.ofQ 3) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add ha.2.1 (R.neg_le_neg (R.le_trans h0 hb.1))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 3) (.neg (.const 0))) (e2 := .const 3) fun v => by qrlf))) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [a.re, b.re] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0)))
      fun v => by qr2)) (R.le_trans (R.add_le_add hb.2.1 (R.neg_le_neg (R.le_trans h0 ha.1))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 3) (.neg (.const 0))) (e2 := .const 3) fun v => by qrlf)))
  have him : R.Le (R.abs (a.im + -b.im)) (R.ofQ 2) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a.im, b.im] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.const y0))) (.neg (.add (.var 1) (.neg (.const y0))))) fun v => by qr2)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ha.2.2 (R.le_of_eqv_of_le (R.abs_neg_eqv _) hb.2.2))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const 2) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 3) (.const 2)) (e2 := .const (mq 5))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))

/-- Points of the segment `b → a`: `b + (i/(n+1))(a − b)`. -/
def qSeg (a b : Cx) (n i : Nat) : Cx := b + ofR (R.ofQ (mq i * invSucc n)) * (a + -b)

theorem rl_t_le_one {i n : Nat} (h : i ≤ n + 1) : Q.Le (mq i * invSucc n) 1 := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

theorem qSeg_end_gen {a b : Cx} {t : Q} (e : Q.Eqv t 1) : Eqv (b + ofR (R.ofQ t) * (a + -b)) a :=
  ⟨RE.eqv [b.re, a.re, a.im, b.im] (e1 := .add (.var 0) (.add (.mul (.const t) (.add (.var 1) (.neg (.var 0))))
      (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 3))))))) (e2 := .var 1) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [b.im, a.im, a.re, b.re] (e1 := .add (.var 0) (.add (.mul (.const t) (.add (.var 1) (.neg (.var 0))))
      (.mul (.const 0) (.add (.var 2) (.neg (.var 3)))))) (e2 := .var 1) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem qSeg_zero_gen {a b : Cx} {t : Q} (e : Q.Eqv t 0) : Eqv (b + ofR (R.ofQ t) * (a + -b)) b :=
  ⟨RE.eqv [b.re, a.re, a.im, b.im] (e1 := .add (.var 0) (.add (.mul (.const t) (.add (.var 1) (.neg (.var 0))))
      (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 3))))))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [b.im, a.im, a.re, b.re] (e1 := .add (.var 0) (.add (.mul (.const t) (.add (.var 1) (.neg (.var 0))))
      (.mul (.const 0) (.add (.var 2) (.neg (.var 3)))))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; refine Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.add_respects (Q.mul_respects e (Q.eqv_refl _))
          (Q.eqv_refl _))) ?_; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem qSeg_eqv_end (a b : Cx) (n : Nat) : Eqv (qSeg a b n (n + 1)) a :=
  qSeg_end_gen (by unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))

theorem qSeg_eqv_zero (a b : Cx) (n : Nat) : Eqv (qSeg a b n 0) b :=
  qSeg_zero_gen (by unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))

theorem qSeg_step (a b : Cx) (n i : Nat) :
    R.Eqv (norm (qSeg a b n (i + 1) + -qSeg a b n i)) (R.ofQ (invSucc n) * norm (a + -b)) := by
  have e : Q.Eqv (mq (i + 1) * invSucc n + -(mq i * invSucc n)) (invSucc n) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)
  have e1 : Eqv (qSeg a b n (i + 1) + -qSeg a b n i) (ofR (R.ofQ (invSucc n)) * (a + -b)) :=
    eqv_trans (lf_ps b (ofR (R.ofQ (mq (i + 1) * invSucc n))) (ofR (R.ofQ (mq i * invSucc n))) a)
      (mul_respects (eqv_trans (LogHyp.ofR_sub (mq (i + 1) * invSucc n) (mq i * invSucc n)) ⟨R.ofQ_eqv e, R.eqv_refl _⟩)
        (eqv_refl (a + -b)))
  exact R.eqv_trans (norm_respects e1) (LogHyp.norm_tmul (t := invSucc n) (invSucc_nonneg n) (a + -b))

theorem rl_tri_alg (A B C : Cx) : Eqv (A + -C) ((A + -B) + (B + -C)) :=
  ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qr2,
   RE.eqv [A.im, B.im, C.im] (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qr2⟩

theorem rl_q_five (d : Nat) : Q.Le (invSucc (5 * (d + 1)) * mq 5) (invSucc d) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

/-- **Local Lipschitz bounds are global on the strip piece.** -/
theorem reg_lip {σL y0 : Q} (hσ : Q.Le 0 σL) {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {L d0 : Nat}
    (hloc : ∀ w w', Reg σL y0 w → Reg σL y0 w' → R.Le (norm (w + -w')) (R.ofQ (invSucc d0)) →
      R.Le (norm (F w + -F w')) (R.ofQ (mq L) * norm (w + -w')))
    {a b : Cx} (ha : Reg σL y0 a) (hb : Reg σL y0 b) :
    R.Le (norm (F a + -F b)) (R.ofQ (mq L) * norm (a + -b)) := by
  have hn := norm_nonneg (a + -b)
  have hq : ∀ i, i ≤ 5 * (d0 + 1) + 1 → Reg σL y0 (qSeg a b (5 * (d0 + 1)) i) := fun i hi =>
    reg_comb ha hb (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (rl_t_le_one hi)
  have hstep : ∀ i, R.Le (norm (qSeg a b (5 * (d0 + 1)) (i + 1) + -qSeg a b (5 * (d0 + 1)) i)) (R.ofQ (invSucc d0)) := fun i =>
    R.le_of_eqv_of_le (qSeg_step _ _ _ _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (reg_diam hσ ha hb))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc (5 * (d0 + 1)))) (.const (mq 5)))
        (e2 := .const (invSucc (5 * (d0 + 1)) * mq 5)) fun _ => Q.eqv_refl _)) (R.ofQ_le (rl_q_five d0))))
  have key : ∀ k, k ≤ 5 * (d0 + 1) + 1 → R.Le (norm (F (qSeg a b (5 * (d0 + 1)) k) + -F (qSeg a b (5 * (d0 + 1)) 0)))
      (R.ofQ (mq L) * (R.ofQ (mq k * invSucc (5 * (d0 + 1))) * norm (a + -b))) := by
    intro k
    induction k with
    | zero => intro _; exact R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) hn))
    | succ k ih =>
      intro hk
      refine R.le_of_eqv_of_le (norm_respects (rl_tri_alg _ (F (qSeg a b (5 * (d0 + 1)) k)) _)) (R.le_trans (norm_add_le _ _)
        (R.le_trans (R.add_le_add (R.le_trans (hloc _ _ (hq _ hk) (hq _ (by omega)) (hstep k)) (R.mul_le_mul_left'
          (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (qSeg_step _ _ _ _)))) (ih (by omega))) (R.le_of_eqv ?_)))
      exact RE.eqv [norm (a + -b)] (e1 := .add (.mul (.const (mq L)) (.mul (.const (invSucc (5 * (d0 + 1)))) (.var 0)))
          (.mul (.const (mq L)) (.mul (.const (mq k * invSucc (5 * (d0 + 1)))) (.var 0))))
        (e2 := .mul (.const (mq L)) (.mul (.const (mq (k + 1) * invSucc (5 * (d0 + 1)))) (.var 0))) fun v => by qrlf
  have kf := key (5 * (d0 + 1) + 1) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (hFe (eqv_symm (qSeg_eqv_end a b _))) (neg_respects (hFe (eqv_symm
    (qSeg_eqv_zero a b _)))))) (R.le_trans kf (R.le_of_eqv ?_))
  exact RE.eqv [norm (a + -b)] (e1 := .mul (.const (mq L)) (.mul (.const (mq (5 * (d0 + 1) + 1) * invSucc (5 * (d0 + 1)))) (.var 0)))
    (e2 := .mul (.const (mq L)) (.var 0)) fun v => by qrlf

end Cx

end TDLean.Constructive
