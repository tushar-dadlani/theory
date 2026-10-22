/-
  TDLean.PureReal.Calculus -- **R6: derivatives and the mean value inequality, with no axioms at
  all** (the parts of `TDLean.Constructive.DerivRules`, `MVI`, `Taylor`, `TaylorLeft` and a few
  scattered real lemmas that Factor wave 5 uses).

  * real lemmas: `|·|` respects equality, of rationals, of negatives, is nonnegative, is bounded by
    `bound`; `≤` with sums and nonnegative rational factors; `|u v| ≤ c|v|` for `|u| ≤ c`;
    `|z| ≤ 0 ⇒ z = 0`; Bishop's `X ≤ Y + c/(n+1)` for all `n` gives `X ≤ Y`; powers `R.pw`;
  * **`R.HasDerivOnR F G M ω`**: Bishop's derivative at real points of `[−M, M]`, the modulus as
    data; the rules for constants, congruence, `t ↦ F(−t)`, and **products**;
  * the partition points `mvPt`, telescoping (`mv_steps`), **the mean value inequality**
    `|F y − F x| ≤ B|y − x|` for `|F'| ≤ B`, and **zero derivative ⇒ constant**
    (`const_of_deriv_zero`).

  Changed from the original: convexity of the partition points uses `t = i/(N+1) ∈ [0,1]` and
  `x + t(y − x) = (1−t)x + ty` (no `Nat` subtraction).

  Guards: `TDLean/Audit/PureRealWave6.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ExpAdd

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Real lemmas -/

theorem R.le_of_le_of_eqv {a b c : R} (h : R.Le a b) (e : R.Eqv b c) : R.Le a c :=
  R.le_trans h (R.le_of_eqv e)

theorem R.le_of_eqv_of_le {a b c : R} (e : R.Eqv a b) (h : R.Le b c) : R.Le a c :=
  R.le_trans (R.le_of_eqv e) h

theorem R.abs_respects {a b : R} (h : R.Eqv a b) : R.Eqv (R.abs a) (R.abs b) := fun n =>
  Q.le_trans (Q.abs_abs_sub_le _ _) (h n)

/-- `a ≤ b`, `c ≤ d` give `a + c ≤ b + d`. -/
theorem R.add_le_add {a b c d : R} (h1 : R.Le a b) (h2 : R.Le c d) : R.Le (a + c) (b + d) := fun n => by
  show Q.Le (a.seq (2 * n + 1) + c.seq (2 * n + 1)) ((b.seq (2 * n + 1) + d.seq (2 * n + 1)) + (invSucc n + invSucc n))
  refine Q.le_trans (Q.add_le_add (h1 _) (h2 _)) (Q.le_of_le_of_eqv (Q.le_refl _) ?_)
  refine Q.eqv_trans' ?_ (Q.add_respects (Q.eqv_refl' _) (Q.add_respects (Q.invSucc_double n) (Q.invSucc_double n)))
  pring

theorem R.abs_ofQ_le {t c : Q} (h : Q.Le (Q.abs t) c) : R.Le (R.abs (R.ofQ t)) (R.ofQ c) := fun n =>
  Q.le_trans h (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

theorem R.ofQ_eqv {p q : Q} (h : Q.Eqv p q) : R.Eqv (R.ofQ p) (R.ofQ q) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm' h) (Q.eqv_refl' _)))
    (Q.abs_sub_self_le (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

theorem R.abs_ofQ_eqv (q : Q) : R.Eqv (R.abs (R.ofQ q)) (R.ofQ (Q.abs q)) :=
  RE.eqv [] (e1 := .abs (.const q)) (e2 := .const (Q.abs q)) fun _ => Q.eqv_refl' _

theorem R.ofQ_mulE (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl' _

theorem R.abs_zero_eqv : R.Eqv (R.abs (R.ofQ 0)) (R.ofQ 0) :=
  R.eqv_trans (R.abs_ofQ_eqv 0) (R.ofQ_eqv (Q.abs_of_nonneg (Q.le_refl 0)))

theorem R.abs_neg_eqv (X : R) : R.Eqv (R.abs (-X)) (R.abs X) :=
  RE.eqv [X] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => Q.abs_neg _

theorem R.abs_nonneg (u : R) : R.Le (R.ofQ 0) (R.abs u) := fun n =>
  Q.le_trans (Q.abs_nonneg _) (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

theorem R.abs_le_bound (c : R) : R.Le (R.abs c) (R.ofQ (qn (R.bound c))) := fun n =>
  Q.le_trans (R.bound_spec c n) (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

theorem R.abs_neg_mq {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) : R.Le (R.abs (-a)) (R.ofQ (qn A)) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv a) ha

theorem R.le_mq {a : R} {A B : Nat} (ha : R.Le a (R.ofQ (qn A))) (h : A ≤ B) : R.Le a (R.ofQ (qn B)) :=
  R.le_trans ha (R.ofQ_le (Q.ofZ_le (Z.ofNat_le h)))

/-- `x^k`. -/
def R.pw (x : R) : Nat → R
  | 0 => R.ofQ 1
  | k + 1 => R.pw x k * x

theorem Q.mul_le_mul_left' {q a b : Q} (hq : Q.Le 0 q) (h : Q.Le a b) : Q.Le (q * a) (q * b) :=
  Z.le_trans (Z.le_of_eqv (by pring)) (Z.le_trans
    (Z.mul_le_mul_nonneg_left h (Z.mul_nonneg (Q.num_nonneg_of_le hq) q.dnn)) (Z.le_of_eqv (by pring)))

theorem err4_le (c : Nat) {p p' m : Nat} (hp : m ≤ p) (hp' : m ≤ p') :
    Q.Le (qn c * ((invSucc p + invSucc p') + (invSucc p + invSucc p))) (qn (4 * c) * invSucc m) :=
  Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.add_nonneg (Q.add_nonneg
    (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)))
    (Q.add_le_add (Q.add_le_add (Q.invSucc_anti hp) (Q.invSucc_anti hp'))
      (Q.add_le_add (Q.invSucc_anti hp) (Q.invSucc_anti hp)))) (Q.le_of_eqv (by pring))

theorem Q.abs_le_ceil (q : Q) : Q.Le (Q.abs q) (qn (Q.ceilQ q)) :=
  Q.le_trans (Q.abs_le_absnum q) (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _)))

/-- **A nonnegative rational factor preserves `≤`.** -/
theorem R.mul_le_mul_ofQ {q : Q} (hq : Q.Le 0 q) {X Y : R} (h : R.Le X Y) : R.Le (R.ofQ q * X) (R.ofQ q * Y) :=
  R.le_of_eventually _ _ (fun j => 4 * Q.ceilQ q * (j + 1)) fun j m hm => by
    have hm' : 4 * Q.ceilQ q * (j + 1) ≤ m := hm
    show Q.Le (q * X.seq (R.midx (R.bound (R.ofQ q) + R.bound X) m))
      (q * Y.seq (R.midx (R.bound (R.ofQ q) + R.bound Y) m) + invSucc j)
    have hr := R.le_midx m (Nat.le_trans (R.one_le_bound (R.ofQ q)) (Nat.le_add_right _ (R.bound X)))
    have hr' := R.le_midx m (Nat.le_trans (R.one_le_bound (R.ofQ q)) (Nat.le_add_right _ (R.bound Y)))
    generalize R.midx (R.bound (R.ofQ q) + R.bound X) m = r at hr
    generalize R.midx (R.bound (R.ofQ q) + R.bound Y) m = r' at hr'
    have s1 := Q.mul_le_mul_left' hq (h r)
    have e : Q.Eqv (q * (Y.seq r + (invSucc r + invSucc r)) - q * Y.seq r')
        (q * ((Y.seq r - Y.seq r') + (invSucc r + invSucc r))) := by pring
    have s2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_respects e) (Q.abs_mul _ _)))
      (Q.mul_le_mul (Q.abs_nonneg _) (Q.abs_le_ceil q) (Q.abs_nonneg _)
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Y.reg r r') (Q.le_of_eqv (Q.abs_of_nonneg
          (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)))))))
    have s3 := Q.le_trans s2 (err4_le (Q.ceilQ q) hr hr')
    exact Q.le_trans s1 (Q.le_trans (Q.le_add_of_abs_sub_le s3) (Q.add_le_add (Q.le_refl _)
      (Q.ofNat_mul_invSucc_le (Nat.le_succ_of_le hm'))))

/-- **A bounded factor**: `|u| ≤ c` (a nonnegative rational) gives `|u v| ≤ c |v|`. -/
theorem R.abs_mul_le_of {u v : R} {c : Q} (hc : Q.Le 0 c) (hu : R.Le (R.abs u) (R.ofQ c)) :
    R.Le (R.abs (u * v)) (R.ofQ c * R.abs v) :=
  R.le_of_eventually _ _ (fun j => 4 * (R.bound v + Q.ceilQ c) * (j + 1)) fun j m hm => by
    have hm' : 4 * (R.bound v + Q.ceilQ c) * (j + 1) ≤ m := hm
    show Q.Le (Q.abs (u.seq (R.midx (R.bound u + R.bound v) m) * v.seq (R.midx (R.bound u + R.bound v) m)))
      (c * Q.abs (v.seq (R.midx (R.bound (R.ofQ c) + R.bound (R.abs v)) m)) + invSucc j)
    have hr := R.le_midx m (Nat.le_trans (R.one_le_bound u) (Nat.le_add_right _ (R.bound v)))
    have hr' := R.le_midx m (Nat.le_trans (R.one_le_bound (R.ofQ c)) (Nat.le_add_right _ (R.bound (R.abs v))))
    generalize R.midx (R.bound u + R.bound v) m = r at hr
    generalize R.midx (R.bound (R.ofQ c) + R.bound (R.abs v)) m = r' at hr'
    have hur : Q.Le (Q.abs (u.seq r)) (c + (invSucc r + invSucc r)) := hu r
    have s1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) hur (Q.abs_nonneg _) (Q.le_refl (Q.abs (v.seq r))))
    have s2 := Q.le_of_le_of_eqv s1 (Q.eqv_trans' (Q.mul_comm _ _) (Q.mul_add _ _ _))
    have s3 := Q.le_trans s2 (Q.add_le_add (Q.le_of_eqv (Q.mul_comm _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) (R.bound_spec v r) (Q.add_nonneg (Q.invSucc_nonneg _)
        (Q.invSucc_nonneg _)) (Q.le_refl _)))
    have s4 : Q.Le (c * Q.abs (v.seq r)) (c * Q.abs (v.seq r') + c * (invSucc r + invSucc r')) :=
      Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans'
        (Q.abs_respects (show Q.Eqv (c * Q.abs (v.seq r) - c * Q.abs (v.seq r'))
          (c * (Q.abs (v.seq r) - Q.abs (v.seq r'))) by pring)) (Q.abs_mul _ _)))
        (Q.mul_le_mul (Q.abs_nonneg _) (Q.le_of_eqv (Q.abs_of_nonneg hc)) (Q.abs_nonneg _)
          (Q.le_trans (Q.abs_abs_sub_le _ _) (v.reg r r'))))
    have tot := Q.le_trans s3 (Q.add_le_add s4 (Q.le_refl _))
    refine Q.le_trans (Q.le_of_le_of_eqv tot (Q.add_assoc _ _ _)) (Q.add_le_add (Q.le_refl _) ?_)
    refine Q.le_trans (Q.add_le_add (Q.mul_le_mul hc (Q.le_ceil c)
      (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
      (Q.add_le_add (Q.invSucc_anti hr) (Q.invSucc_anti hr')))
      (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.add_nonneg (Q.invSucc_nonneg _)
        (Q.invSucc_nonneg _)) (Q.add_le_add (Q.invSucc_anti hr) (Q.invSucc_anti hr)))) ?_
    have hS : 2 * (R.bound v + Q.ceilQ c) * (j + 1) ≤ m + 1 :=
      Nat.le_succ_of_le (Nat.le_trans (Nat.mul_le_mul_right (j + 1)
        (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))) hm')
    exact Q.le_trans (Q.le_of_eqv (by pring)) (Q.ofNat_mul_invSucc_le (p := m) (m := j) hS)

/-- `K·|h| ≤ L·|h|` from the rational `K ≤ L`. -/
theorem R.const_abs_le (h : R) {K L : Q} (hKL : Q.Le K L) : R.Le (R.ofQ K * R.abs h) (R.ofQ L * R.abs h) :=
  RE.le [h] (e1 := .mul (.const K) (.abs (.var 0))) (e2 := .mul (.const L) (.abs (.var 0)))
    fun _ => Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
      (Q.mul_le_mul_left' (Q.abs_nonneg _) hKL) (Q.mul_comm _ _))

theorem R.eqv_zero_of_abs_le {z : R} (h : R.Le (R.abs z) (R.ofQ 0)) : R.Eqv z (R.ofQ 0) :=
  fun n => Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (z.seq n) (z.seq n + -0) by pring))
    (Q.le_of_le_of_eqv (h n) (Q.zero_add _))

/-- `X ≤ Y + c/(n+1)` for every `n` gives `X ≤ Y`. -/
theorem R.le_of_le_add_small {X Y : R} {c : Nat} (h : ∀ n, R.Le X (Y + R.ofQ (qn c * invSucc n))) : R.Le X Y :=
  R.le_of_eventually _ _ (fun j => 8 * (j + 1)) fun j m hm => by
    have hm' : 8 * (j + 1) ≤ m := hm
    have h1 : Q.Le (X.seq m) ((Y.seq (2 * m + 1) + qn c * invSucc (c * (2 * j + 1 + 1))) + (invSucc m + invSucc m)) :=
      h (c * (2 * j + 1 + 1)) m
    have h2 := Q.le_add_of_abs_sub_le (Y.reg (2 * m + 1) m)
    have hc : Q.Le (qn c * invSucc (c * (2 * j + 1 + 1))) (invSucc (2 * j + 1)) := Q.ofNat_mul_invSucc_le (Nat.le_succ _)
    have s := Q.le_trans h1 (Q.add_le_add (Q.add_le_add h2 (Q.le_refl _)) (Q.le_refl _))
    refine Q.le_trans (Q.le_of_le_of_eqv s (show Q.Eqv (((Y.seq m + (invSucc (2 * m + 1) + invSucc m)) +
        qn c * invSucc (c * (2 * j + 1 + 1))) + (invSucc m + invSucc m))
        (Y.seq m + (qn c * invSucc (c * (2 * j + 1 + 1)) +
          ((invSucc (2 * m + 1) + invSucc m) + (invSucc m + invSucc m)))) by pring)) (Q.add_le_add (Q.le_refl _) ?_)
    -- the four `1/(m+1)` terms are at most `1/(2j+2)`
    have h4 : Q.Le ((invSucc (2 * m + 1) + invSucc m) + (invSucc m + invSucc m)) (invSucc (2 * j + 1)) :=
      Q.le_trans (Q.add_le_add (Q.add_le_add (Q.invSucc_anti (RE.le_two_succ m)) (Q.le_refl _)) (Q.le_refl _))
        (Q.le_of_eqv_of_le (show Q.Eqv (qn 4 * invSucc m) _ by pring)
          (Q.ofNat_mul_invSucc_le (Nat.le_succ_of_le (by
            rw [show 4 * (2 * j + 1 + 1) = 8 * (j + 1) by nring]; exact hm'))))
    exact Q.le_trans (Q.add_le_add hc h4) (Q.le_of_eqv (Q.invSucc_double j))

/-! ### The derivative -/

/-- **Bishop's derivative at real points**, with the modulus as data: for reals `|x|, |h| ≤ M`
with `|h| ≤ 1/(ω k + 1)`, `|F(x + h) − F(x) − G(x) h| ≤ (1/(k+1)) |h|`. -/
def R.HasDerivOnR (F G : R → R) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs h) (R.ofQ (qn M)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (R.abs (F (x + h) + -F x + -(G x * h))) (R.ofQ (invSucc k) * R.abs h)

theorem R.small_mono {h : R} {w w' : Nat} (hs : R.Le (R.abs h) (R.ofQ (invSucc w))) (hw : w' ≤ w) :
    R.Le (R.abs h) (R.ofQ (invSucc w')) :=
  R.le_trans hs (R.ofQ_le (Q.invSucc_anti hw))

theorem R.rem_zero_le {E h : R} (hE : R.Eqv E (R.ofQ 0)) (k : Nat) :
    R.Le (R.abs E) (R.ofQ (invSucc k) * R.abs h) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects hE) R.abs_zero_eqv)
    (RE.le [h] (e1 := .const 0) (e2 := .mul (.const (invSucc k)) (.abs (.var 0)))
      fun _ => Q.mul_nonneg (Q.invSucc_nonneg k) (Q.abs_nonneg _))

/-- **Constants** have derivative `0`. -/
theorem R.HasDerivOnR.const (c : R) (M : Nat) (ω : Nat → Nat) :
    R.HasDerivOnR (fun _ => c) (fun _ => R.ofQ 0) M ω := fun k _ h _ _ _ =>
  R.rem_zero_le (RE.eqv [c, h] (e1 := .add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .const 0) fun v => by pring) k

/-- **Changing the derivative within equality.** -/
theorem R.HasDerivOnR.congr {F G G' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR F G M ω) (hG : ∀ t, R.Eqv (G t) (G' t)) : R.HasDerivOnR F G' M ω :=
  fun k x h hx hh hsm => R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.mul_respects (R.eqv_symm (hG x)) (R.eqv_refl _))))) (hD k x h hx hh hsm)

/-- **`(F(−t))' = −F'(−t)`.** -/
theorem R.HasDerivOnR.comp_neg {F F' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR F F' M ω) (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) :
    R.HasDerivOnR (fun t => F (-t)) (fun t => -F' (-t)) M ω := by
  intro k x h hx hh hsm
  have D := hD k (-x) (-h) (R.abs_neg_mq hx) (R.abs_neg_mq hh) (R.le_of_eqv_of_le (R.abs_neg_eqv h) hsm)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (hFr (RE.eqv [x, h] (e1 := .neg (.add (.var 0) (.var 1)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by pring)) (R.eqv_refl _))
    (RE.eqv [F' (-x), h] (e1 := .neg (.mul (.neg (.var 0)) (.var 1)))
      (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by pring)))
    (R.le_of_le_of_eqv D (R.mul_respects (R.eqv_refl _) (R.abs_neg_eqv h)))

/-- The product rule's error constant. -/
theorem prod_K_le (B k : Nat) :
    Q.Le ((qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
      qn B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B)))
      (invSucc k) := by
  have a1 : Q.Le (qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) (invSucc (2 * (2 * k + 1) + 1)) :=
    Q.ofNat_mul_invSucc_le (Nat.le_succ _)
  have a2 : Q.Le (qn B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) *
      (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B))) (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.add_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _)))
      (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.le_refl _) (Q.add_nonneg (Q.invSucc_nonneg _)
        (Q.ofNat_nonneg _)) (Q.add_le_add (Q.invSucc_le_one _) (Q.le_refl _)))) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := B * (B + 1))
      (p := B * (B + 1) * (2 * k + 1 + 1)) (m := 2 * k + 1) (Nat.le_succ _))
    pring
  exact Q.le_trans (Q.add_le_add (Q.add_le_add a1 a1) a2) (Q.le_of_eqv (Q.eqv_trans'
    (Q.add_respects (Q.invSucc_double _) (Q.eqv_refl' _)) (Q.invSucc_double k)))

/-- **The product rule**: `(F₁ F₂)' = G₁ F₂ + F₁ G₂`, for `F₁` (on `x + h`), `F₂`, `G₁`, `G₂`
bounded by `B`. -/
theorem R.HasDerivOnR.mul {F1 G1 F2 G2 : R → R} {M B : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : R.HasDerivOnR F1 G1 M ω1) (h2 : R.HasDerivOnR F2 G2 M ω2)
    (hF1 : ∀ x h, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs h) (R.ofQ (qn M)) →
      R.Le (R.abs (F1 (x + h))) (R.ofQ (qn B)))
    (hF2 : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (F2 x)) (R.ofQ (qn B)))
    (hG1 : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (G1 x)) (R.ofQ (qn B)))
    (hG2 : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (G2 x)) (R.ofQ (qn B))) :
    R.HasDerivOnR (fun x => F1 x * F2 x) (fun x => G1 x * F2 x + F1 x * G2 x) M
      (fun k => ω1 (B * (2 * (2 * k + 1) + 1 + 1)) + ω2 (B * (2 * (2 * k + 1) + 1 + 1)) +
        B * (B + 1) * (2 * k + 1 + 1)) := by
  intro k x h hx hh hsm
  have D1 := h1 _ x h hx hh (R.small_mono hsm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have D2 := h2 _ x h hx hh (R.small_mono hsm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  have hw := R.small_mono hsm (Nat.le_add_left (B * (B + 1) * (2 * k + 1 + 1)) _)
  have hB := Q.ofNat_nonneg B
  have e : R.Eqv (F1 (x + h) * F2 (x + h) + -(F1 x * F2 x) + -((G1 x * F2 x + F1 x * G2 x) * h))
      ((F1 (x + h) * (F2 (x + h) + -F2 x + -(G2 x * h)) + F2 x * (F1 (x + h) + -F1 x +
        -(G1 x * h))) + G2 x * ((F1 (x + h) + -F1 x) * h)) :=
    RE.eqv [F1 (x + h), F2 (x + h), F1 x, F2 x, G1 x, G2 x, h]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
        (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 2) (.var 5))) (.var 6))))
      (e2 := .add (.add (.mul (.var 0) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6)))))
        (.mul (.var 3) (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.var 4) (.var 6))))))
        (.mul (.var 5) (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)))) fun v => by pring
  have P1 := R.le_trans (R.abs_mul_le_of hB (hF1 x h hx hh)) (R.mul_le_mul_ofQ hB D2)
  have P2 := R.le_trans (R.abs_mul_le_of hB (hF2 x hx)) (R.mul_le_mul_ofQ hB D1)
  have dF : R.Eqv (F1 (x + h) + -F1 x) ((F1 (x + h) + -F1 x + -(G1 x * h)) + G1 x * h) :=
    RE.eqv [F1 (x + h), F1 x, G1 x, h] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3)))
      fun v => by pring
  have Q1 := R.le_of_eqv_of_le (R.abs_respects dF) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add D1 (R.abs_mul_le_of hB (hG1 x hx))))
  have Q2 := R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ h))
    (R.le_trans (R.abs_mul_le_of (Q.invSucc_nonneg _) hw) (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) Q1))
  have P3 := R.le_trans (R.abs_mul_le_of hB (hG2 x hx)) (R.mul_le_mul_ofQ hB Q2)
  have tri := R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (R.abs_add_le _ _) (R.le_refl _)))
  refine R.le_trans tri (R.le_trans (R.add_le_add (R.add_le_add P1 P2) P3) ?_)
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le h (prod_K_le B k))
  exact RE.eqv [h]
    (e1 := .add (.add (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.abs (.var 0))))
      (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.abs (.var 0)))))
      (.mul (.const (qn B)) (.mul (.const (invSucc (B * (B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (qn B)) (.abs (.var 0)))))))
    (e2 := .mul (.const ((qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) +
        qn B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
      qn B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + qn B))))
      (.abs (.var 0))) fun v => by pring

/-! ### The mean value inequality -/

/-- The `i`-th of `N + 1` equal steps from `x` to `y`. -/
def R.mvPt (x y : R) (N i : Nat) : R := x + R.ofQ (qn i * invSucc N) * (y + -x)

/-- The step `(y − x)/(N+1)`. -/
def R.mvStep (x y : R) (N : Nat) : R := R.ofQ (invSucc N) * (y + -x)

theorem R.mvPt_zero (x y : R) (N : Nat) : R.Eqv (R.mvPt x y N 0) x :=
  RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (qn 0 * invSucc N)) (.add (.var 1) (.neg (.var 0)))))
    (e2 := .var 0) fun v => by pring

theorem R.mvPt_last (x y : R) (N : Nat) : R.Eqv (R.mvPt x y N (N + 1)) y :=
  RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (qn (N + 1) * invSucc N)) (.add (.var 1) (.neg (.var 0)))))
    (e2 := .var 1) fun v => by pring

theorem R.mvPt_succ (x y : R) (N i : Nat) : R.Eqv (R.mvPt x y N (i + 1)) (R.mvPt x y N i + R.mvStep x y N) :=
  RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (qn (i + 1) * invSucc N)) (.add (.var 1) (.neg (.var 0)))))
    (e2 := .add (.add (.var 0) (.mul (.const (qn i * invSucc N)) (.add (.var 1) (.neg (.var 0)))))
      (.mul (.const (invSucc N)) (.add (.var 1) (.neg (.var 0))))) fun v => by pring

/-- `|c x| ≤ c M` for a nonnegative rational `c` and `|x| ≤ M`. -/
theorem R.abs_ofQ_mul_le {c : Q} (hc : Q.Le 0 c) {x : R} {M : Q} (hx : R.Le (R.abs x) (R.ofQ M)) :
    R.Le (R.abs (R.ofQ c * x)) (R.ofQ c * R.ofQ M) :=
  R.le_trans (R.abs_mul_le_of hc (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg hc)))) (R.mul_le_mul_ofQ hc hx)

/-- **Convexity**: with `t = i/(N+1) ∈ [0, 1]`, `x + t(y − x) = (1−t)x + ty`, so `|pᵢ| ≤ M`. -/
theorem R.mvPt_bound {x y : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M)))
    (hy : R.Le (R.abs y) (R.ofQ (qn M))) {N i : Nat} (hi : i ≤ N + 1) :
    R.Le (R.abs (R.mvPt x y N i)) (R.ofQ (qn M)) := by
  have ht0 : Q.Le 0 (qn i * invSucc N) := Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)
  have ht1 : Q.Le (qn i * invSucc N) 1 :=
    Q.le_of_le_of_eqv (Q.ofNat_mul_invSucc_le (m := 0) (by rw [Nat.zero_add, Nat.mul_one]; exact hi)) (by pring)
  have hs0 : Q.Le 0 (1 - qn i * invSucc N) :=
    Z.le_of_sum (X := 0 * (1 - qn i * invSucc N).den) (Y := (1 - qn i * invSucc N).num * 1)
      (A := (qn i * invSucc N).num * 1) (B := 1 * (qn i * invSucc N).den) ht1 (by pring)
  have e : R.Eqv (R.mvPt x y N i)
      (R.ofQ (1 - qn i * invSucc N) * x + R.ofQ (qn i * invSucc N) * y) :=
    RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (qn i * invSucc N)) (.add (.var 1) (.neg (.var 0)))))
      (e2 := .add (.mul (.const (1 - qn i * invSucc N)) (.var 0)) (.mul (.const (qn i * invSucc N)) (.var 1)))
      fun v => by pring
  have e2 : R.Eqv (R.ofQ (1 - qn i * invSucc N) * R.ofQ (qn M) + R.ofQ (qn i * invSucc N) * R.ofQ (qn M))
      (R.ofQ (qn M)) :=
    RE.eqv [] (e1 := .add (.mul (.const (1 - qn i * invSucc N)) (.const (qn M)))
        (.mul (.const (qn i * invSucc N)) (.const (qn M)))) (e2 := .const (qn M)) fun v => by pring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.le_of_le_of_eqv (R.add_le_add (R.abs_ofQ_mul_le hs0 hx) (R.abs_ofQ_mul_le ht0 hy)) e2))

/-- The number of steps, less one. -/
def mvN (M : Nat) (ω : Nat → Nat) (k : Nat) : Nat := 2 * M * (ω k + 1) + 1

theorem R.abs_sub_le_two {x y : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M)))
    (hy : R.Le (R.abs y) (R.ofQ (qn M))) : R.Le (R.abs (y + -x)) (R.ofQ (qn (2 * M))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hy (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx))
    (RE.eqv [] (e1 := .add (.const (qn M)) (.const (qn M))) (e2 := .const (qn (2 * M))) fun v => by pring))

theorem R.mvStep_small {x y : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M)))
    (hy : R.Le (R.abs y) (R.ofQ (qn M))) (ω : Nat → Nat) (k : Nat) :
    R.Le (R.abs (R.mvStep x y (mvN M ω k))) (R.ofQ (invSucc (ω k))) :=
  R.le_trans (R.abs_ofQ_mul_le (Q.invSucc_nonneg _) (R.abs_sub_le_two hx hy))
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _))
      (R.ofQ_le (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.ofNat_mul_invSucc_le (Nat.le_succ_of_le (Nat.le_succ _))))))

theorem R.mvStep_le {x y : R} {M : Nat} (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (qn M)))
    (hy : R.Le (R.abs y) (R.ofQ (qn M))) (ω : Nat → Nat) (k : Nat) :
    R.Le (R.abs (R.mvStep x y (mvN M ω k))) (R.ofQ (qn M)) :=
  R.le_trans (R.mvStep_small hx hy ω k)
    (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (Q.ofZ_le (Z.ofNat_le hM))))

/-- **The telescoped estimate**: `|F(pᵢ) − F x| ≤ i (B + 1/(k+1)) |step|`. -/
theorem R.mv_steps {F G : R → R} {M : Nat} {ω : Nat → Nat} {B : Q}
    (hD : R.HasDerivOnR F G M ω) (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hG : ∀ z, R.Le (R.abs z) (R.ofQ (qn M)) → R.Le (R.abs (G z)) (R.ofQ B)) (hB : Q.Le 0 B)
    (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn M)))
    (hy : R.Le (R.abs y) (R.ofQ (qn M))) (k : Nat) : ∀ i, i ≤ mvN M ω k + 1 →
    R.Le (R.abs (F (R.mvPt x y (mvN M ω k) i) + -F x))
      (R.ofQ (qn i) * ((R.ofQ B + R.ofQ (invSucc k)) * R.abs (R.mvStep x y (mvN M ω k))))
  | 0, _ => R.le_of_eqv_of_le (R.abs_respects (R.add_respects (hF (R.mvPt_zero x y _)) (R.eqv_refl _)))
      (R.le_of_eqv (RE.eqv [F x, R.mvStep x y (mvN M ω k)]
        (e1 := .abs (.add (.var 0) (.neg (.var 0))))
        (e2 := .mul (.const (qn 0)) (.mul (.add (.const B) (.const (invSucc k))) (.abs (.var 1))))
        fun v => Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 + -v 0) 0 by pring))
          (Q.eqv_trans' (Q.abs_of_nonneg (Q.le_refl 0)) (by pring))))
  | i + 1, hi => by
    have hpi := R.mvPt_bound hx hy (N := mvN M ω k) (i := i) (Nat.le_of_succ_le hi)
    have D := hD k (R.mvPt x y (mvN M ω k) i) (R.mvStep x y (mvN M ω k)) hpi
      (R.mvStep_le hM hx hy ω k) (R.mvStep_small hx hy ω k)
    have Gh := R.abs_mul_le_of (v := R.mvStep x y (mvN M ω k)) hB (hG _ hpi)
    have P := R.mv_steps hD hF hG hB hM hx hy k i (Nat.le_of_succ_le hi)
    have e : R.Eqv (F (R.mvPt x y (mvN M ω k) (i + 1)) + -F x)
        ((F (R.mvPt x y (mvN M ω k) i + R.mvStep x y (mvN M ω k)) + -F (R.mvPt x y (mvN M ω k) i) +
            -(G (R.mvPt x y (mvN M ω k) i) * R.mvStep x y (mvN M ω k))) +
          (G (R.mvPt x y (mvN M ω k) i) * R.mvStep x y (mvN M ω k) + (F (R.mvPt x y (mvN M ω k) i) + -F x))) :=
      R.eqv_trans (R.add_respects (hF (R.mvPt_succ x y _ i)) (R.eqv_refl _))
        (RE.eqv [F (R.mvPt x y (mvN M ω k) i + R.mvStep x y (mvN M ω k)), F (R.mvPt x y (mvN M ω k) i),
            G (R.mvPt x y (mvN M ω k) i) * R.mvStep x y (mvN M ω k), F x]
          (e1 := .add (.var 0) (.neg (.var 3)))
          (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 2) (.add (.var 1) (.neg (.var 3)))))
          fun v => by pring)
    have col : R.Eqv (R.ofQ (invSucc k) * R.abs (R.mvStep x y (mvN M ω k)) +
        (R.ofQ B * R.abs (R.mvStep x y (mvN M ω k)) + R.ofQ (qn i) *
          ((R.ofQ B + R.ofQ (invSucc k)) * R.abs (R.mvStep x y (mvN M ω k)))))
        (R.ofQ (qn (i + 1)) * ((R.ofQ B + R.ofQ (invSucc k)) * R.abs (R.mvStep x y (mvN M ω k)))) :=
      RE.eqv [R.mvStep x y (mvN M ω k)]
        (e1 := .add (.mul (.const (invSucc k)) (.abs (.var 0)))
          (.add (.mul (.const B) (.abs (.var 0))) (.mul (.const (qn i))
            (.mul (.add (.const B) (.const (invSucc k))) (.abs (.var 0))))))
        (e2 := .mul (.const (qn (i + 1))) (.mul (.add (.const B) (.const (invSucc k))) (.abs (.var 0))))
        fun v => by pring
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add D (R.le_trans (R.abs_add_le _ _) (R.add_le_add Gh P))) (R.le_of_eqv col)))

/-- **The mean value inequality**: `F' = G` on `[−M, M]` (`1 ≤ M`), `|G| ≤ B` there:
`|F y − F x| ≤ B|y − x|` for `|x|, |y| ≤ M`. -/
theorem R.mean_value_le {F G : R → R} {M : Nat} {ω : Nat → Nat} {B : Q}
    (hD : R.HasDerivOnR F G M ω) (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hG : ∀ z, R.Le (R.abs z) (R.ofQ (qn M)) → R.Le (R.abs (G z)) (R.ofQ B)) (hB : Q.Le 0 B)
    (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.abs (F y + -F x)) (R.ofQ B * R.abs (y + -x)) :=
  R.le_of_le_add_small (c := 2 * M) fun k => by
    have S := R.mv_steps hD hF hG hB hM hx hy k (mvN M ω k + 1) (Nat.le_refl _)
    have e1 := R.abs_respects (R.add_respects (hF (R.mvPt_last x y (mvN M ω k))) (R.eqv_refl (-F x)))
    have e2 : R.Eqv (R.ofQ (qn (mvN M ω k + 1)) *
        ((R.ofQ B + R.ofQ (invSucc k)) * R.abs (R.mvStep x y (mvN M ω k))))
        (R.ofQ B * R.abs (y + -x) + R.ofQ (invSucc k) * R.abs (y + -x)) :=
      RE.eqv [x, y]
        (e1 := .mul (.const (qn (mvN M ω k + 1))) (.mul (.add (.const B) (.const (invSucc k)))
            (.abs (.mul (.const (invSucc (mvN M ω k))) (.add (.var 1) (.neg (.var 0)))))))
        (e2 := .add (.mul (.const B) (.abs (.add (.var 1) (.neg (.var 0)))))
          (.mul (.const (invSucc k)) (.abs (.add (.var 1) (.neg (.var 0)))))) fun v => by
        refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _)
          (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg (Q.invSucc_nonneg _))
            (Q.eqv_refl' _))))) ?_
        generalize Q.abs (v 1 + -v 0) = A
        pring
    have e3 : R.Le (R.ofQ (invSucc k) * R.abs (y + -x)) (R.ofQ (qn (2 * M) * invSucc k)) :=
      R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) (R.abs_sub_le_two hx hy))
        (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (Q.mul_comm _ _))))
    exact R.le_of_eqv_of_le (R.eqv_symm e1)
      (R.le_trans S (R.le_of_eqv_of_le e2 (R.add_le_add (R.le_refl _) e3)))

/-- **A zero derivative gives a constant**: `F' = 0` on `[−M, M]` gives `F y = F x`. -/
theorem R.const_of_deriv_zero {F : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR F (fun _ => R.ofQ 0) M ω) (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Eqv (F y) (F x) := by
  have m := R.mean_value_le hD hF (B := 0) (fun _ _ => R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_refl 0))))
    (Q.le_refl 0) hM hx hy
  have z := R.eqv_zero_of_abs_le (R.le_of_le_of_eqv m (RE.eqv [y + -x]
    (e1 := .mul (.const 0) (.abs (.var 0))) (e2 := .const 0) fun v => by pring))
  refine R.eqv_trans (RE.eqv [F y, F x] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by pring)
    (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv [F x]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by pring))

end TDLean.PureReal
