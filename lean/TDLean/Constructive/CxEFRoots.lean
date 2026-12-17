/-
  TDLean.Constructive.CxEFRoots -- **EF2: roots as rational points**.

  The roots `zⱼ` of a polynomial model are reals in the Bishop sense; the residue sums of EF1 need rational points.
  `Cx.rqa n z` reads `z` at precision `n`, within `2/(n+1)` (`Cx.norm_qa`). The clamped kernel is Lipschitz in its
  argument, so replacing each root by its reading moves `Σⱼ 1/(x − zⱼ)` (`Cx.wsumL`, equal to `p′/p` by
  `Cx.pfactor_logder_inv`) by at most `deg · kL · 2/(n+1)` (`Cx.wsum_kSum`). A kernel sum splits along any
  Boolean test into the points that pass and those that fail (`Cx.kSum_filter`), which is how roots will be
  sorted into inside and outside a rectangle.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLocal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The reading of `z` at precision `n`**, a rational point. -/
def rqa (n : Nat) (z : Cx) : Q × Q := (z.re.seq n, z.im.seq n)

theorem abs_seq (y : R) (n : Nat) : R.Le (R.abs (y + -R.ofQ (y.seq n))) (R.ofQ (invSucc n)) := by
  refine R.abs_le_of_both (R.le_trans (R.add_le_add (rhiN y n) (R.le_refl _)) (R.le_of_eqv ?_))
    (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (y.seq n))) (R.neg_le_neg (rloN y n)))
      (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .add (.const (y.seq n + invSucc n)) (.neg (.const (y.seq n))))
      (e2 := .const (invSucc n)) fun v => by qrpr
  · exact RE.eqv [y] (e1 := .neg (.add (.var 0) (.neg (.const (y.seq n)))))
      (e2 := .add (.const (y.seq n)) (.neg (.var 0))) fun v => by qrpr
  · exact RE.eqv [] (e1 := .add (.const (y.seq n)) (.neg (.const (y.seq n + -invSucc n))))
      (e2 := .const (invSucc n)) fun v => by qrpr

/-- **`‖z − qₙ(z)‖ ≤ 2/(n+1)`.** -/
theorem norm_qa (n : Nat) (z : Cx) :
    R.Le (norm (z + -ctr (rqa n z).1 (rqa n z).2)) (R.ofQ (invSucc n + invSucc n)) :=
  R.le_trans (R.add_le_add (abs_seq z.re n) (abs_seq z.im n)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc n)) (.const (invSucc n))) (e2 := .const (invSucc n + invSucc n))
    fun _ => Q.eqv_refl _))

theorem efsub3_alg (x a c : Cx) : Eqv (x + -a + -(x + -c)) (c + -a) :=
  ⟨RE.eqv [x.re, a.re, c.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
    (e2 := .add (.var 2) (.neg (.var 1))) fun v => by qr2,
   RE.eqv [x.im, a.im, c.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
    (e2 := .add (.var 2) (.neg (.var 1))) fun v => by qr2⟩

/-- **One root against its reading**: `‖1/(x − a) − 1/(x − q)‖ ≤ kL·‖a − q‖`, clamped kernels. -/
theorem wkn_kern_close {a x : Cx} {q : Q × Q} {m B : Nat} (ha : PBox 0 0 B (x + -a))
    (hq : PBox 0 0 B (x + -ctr q.1 q.2)) :
    R.Le (norm (wkn a m x + -kern q.1 q.2 m x)) (R.ofQ (mq (kL m B)) * norm (a + -ctr q.1 q.2)) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (wkn_ctr q.1 q.2 m x)))))
    (R.le_trans (kern_lip 0 0 m ha hq) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv (R.eqv_trans (norm_respects (efsub3_alg x a (ctr q.1 q.2))) (norm_sub_comm _ _)))))

theorem sub4_alg (A B C D : Cx) : Eqv (A + B + -(C + D)) (A + -C + (B + -D)) :=
  ⟨RE.eqv [A.re, B.re, C.re, D.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qr2,
   RE.eqv [A.im, B.im, C.im, D.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qr2⟩

theorem efzz_alg : Eqv (ofR (R.ofQ 0) + -ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩

/-- **All roots against their readings**: `‖Σ 1/(x − zⱼ) − Σ 1/(x − qₙ(zⱼ))‖ ≤ deg · kL · 2/(n+1)`. -/
theorem wsum_kSum (m n B : Nat) (x : Cx) : ∀ zs : List Cx,
    (∀ z ∈ zs, PBox 0 0 B (x + -z) ∧ PBox 0 0 B (x + -ctr (rqa n z).1 (rqa n z).2)) →
    R.Le (norm (wsumL zs m x + -kSum m (zs.map (rqa n)) x))
      (R.ofQ (mq zs.length * (mq (kL m B) * (invSucc n + invSucc n))))
  | [], _ => R.le_of_eqv_of_le (norm_zero_eqv efzz_alg) (R.ofQ_le (by
      unfold Q.Le mq ofInt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, List.length_nil]; push_cast; omega))
  | z :: zs, h => by
    have hz := h z List.mem_cons_self
    have ih := wsum_kSum m n B x zs fun w hw => h w (List.mem_cons_of_mem _ hw)
    have h1 := R.le_trans (wkn_kern_close (m := m) hz.1 hz.2)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (norm_qa n z))
    refine R.le_of_eqv_of_le (norm_respects (sub4_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add h1 ih) (R.le_of_eqv ?_)))
    simp only [List.length_cons]
    exact RE.eqv [] (e1 := .add (.mul (.const (mq (kL m B))) (.const (invSucc n + invSucc n)))
        (.const (mq zs.length * (mq (kL m B) * (invSucc n + invSucc n)))))
      (e2 := .const (mq (zs.length + 1) * (mq (kL m B) * (invSucc n + invSucc n)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; push_cast; iring

theorem kf_alg (k A A1 A2 : Cx) (h : Eqv A (A1 + A2)) : Eqv (k + A) (k + A1 + A2) :=
  eqv_trans (add_respects (eqv_refl _) h)
    ⟨RE.eqv [k.re, A1.re, A2.re] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by qr2,
     RE.eqv [k.im, A1.im, A2.im] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by qr2⟩

theorem kf_alg' (k A A1 A2 : Cx) (h : Eqv A (A1 + A2)) : Eqv (k + A) (A1 + (k + A2)) :=
  eqv_trans (add_respects (eqv_refl _) h)
    ⟨RE.eqv [k.re, A1.re, A2.re] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.var 1) (.add (.var 0) (.var 2))) fun v => by qr2,
     RE.eqv [k.im, A1.im, A2.im] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.var 1) (.add (.var 0) (.var 2))) fun v => by qr2⟩

/-- **A kernel sum splits** along a Boolean test. -/
theorem kSum_filter (m : Nat) (b : Q × Q → Bool) (x : Cx) : ∀ qs : List (Q × Q),
    Eqv (kSum m qs x) (kSum m (qs.filter b) x + kSum m (qs.filter (fun q => !b q)) x)
  | [] => eqv_symm (addz_alg _)
  | q :: qs => by
    have ih := kSum_filter m b x qs
    cases hb : b q
    · have e1 : (q :: qs).filter b = qs.filter b := by simp only [List.filter, hb]
      have e2 : (q :: qs).filter (fun q => !b q) = q :: qs.filter (fun q => !b q) := by
        simp only [List.filter, hb, Bool.not_false]
      rw [e1, e2]
      exact kf_alg' _ _ _ _ ih
    · have e1 : (q :: qs).filter b = q :: qs.filter b := by simp only [List.filter, hb]
      have e2 : (q :: qs).filter (fun q => !b q) = qs.filter (fun q => !b q) := by
        simp only [List.filter, hb, Bool.not_true]
      rw [e1, e2]
      exact kf_alg _ _ _ _ ih

end Cx

end TDLean.Constructive
