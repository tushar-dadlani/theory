/-
  TDLean.PureReal.CFejerPrep -- **H64: tools for Fejér's theorem, with no axioms at all** (the parts of
  `TDLean.Constructive.CxFejerPrep` the RH chain uses): comparison of integrals `|∫ f| ≤ ∫ g` for `|f| ≤ g`
  (`R.integral_abs_le_int`), and lower bounds of `sin` at real points (`R.sin_ge_half_real`, **`R.sin_ge_mid`**: `sin t ≥ a/2`
  on `[a, π − a]`), through the clamp of a rational into `[a, b]` (`Q.clampAB`, by cases on `Q.decLe`) and `sin(π − t) = sin t`
  (`R.sin_pi_sub`).

  Guards: `TDLean/Audit/PureRealWave104.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGaussShift

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **Comparison**: `|∫ₚ^q f| ≤ ∫ₚ^q g` for `|f| ≤ g` on `[−M, M]`, `p ≤ q`. -/
theorem R.integral_abs_le_int {f g : R → R} {M : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f M ω) (hg : R.UCOn g M ω')
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (f y)) (g y)) {p q : Q} (hpq : Q.Le p q) (hp : Q.Le (Q.abs p) (qn M))
    (hq : Q.Le (Q.abs q) (qn M)) : R.Le (R.abs (R.integral hf hp hq)) (R.integral hg hp hq) :=
  R.le_of_le_add_small (c := 2) fun i => by
    have hm := mesh_le p q (N := Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) +
      ω' (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1)) (d := ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) +
        ω' (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1)) (Nat.le_succ _)
    have sf := R.integral_spec hf hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1)) _ (Q.le_trans hm (Q.invSucc_anti (Nat.le_add_right _ _)))
    have sg := R.integral_spec hg hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1)) _ (Q.le_trans hm (Q.invSucc_anti (Nat.le_add_left _ _)))
    generalize Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) +
      ω' (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sf sg
    have hs0 : Q.Le 0 (R.step p q N) := step_nonneg hpq N
    have hRS : R.Le (R.abs (R.RS f p q N)) (R.RS g p q N) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.sumR_le fun j hj => ?_)
      have hB' := hB _ (R.abs_ofQ_le (pt_le hp hq (Nat.le_succ_of_le hj)))
      exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_right_r hB' (R.abs_nonneg _))
        (R.mul_le_mul_left (R.le_trans (R.abs_nonneg _) hB') (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le hs0)))))
    have hc' : Q.Le (Q.abs (q - p)) (qn (Q.ceilQ (Q.abs (q - p)))) := Q.le_ceil _
    have t : Q.Le (invSucc (Q.ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg _) hc') (Q.le_trans (Q.le_of_eqv' (Q.mul_comm _ _)) (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))
    generalize R.integral hf hp hq = I at sf ⊢
    generalize R.integral hg hp hq = J at sg ⊢
    generalize R.RS f p q N = S at sf hRS
    generalize R.RS g p q N = T at sg hRS
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
      generalize v 0 = a; generalize v 1 = b; pring))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans sf (R.ofQ_le t))
        (R.le_trans hRS (R.le_of_eqv_of_le (RE.eqv [J, T] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by
            show Q.Eqv (v 1) (v 0 + -(v 0 + -v 1))
            generalize v 0 = a; generalize v 1 = b; pring)
          (R.add_le_add (R.le_refl J) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans sg (R.ofQ_le t))))))))
        (R.le_of_eqv ?_)))
    exact RE.eqv [J] (e1 := .add (.const (invSucc i)) (.add (.var 0) (.const (invSucc i)))) (e2 := .add (.var 0) (.const (qn 2 * invSucc i))) fun v => by
      show Q.Eqv (invSucc i + (v 0 + invSucc i)) (v 0 + qn 2 * invSucc i)
      generalize v 0 = x; generalize invSucc i = e; pring

/-! ### `sin` at real points -/

/-- The clamp of a rational into `[a, b]` (for `a ≤ b`). -/
def Q.clampAB (a b c : Q) : Q :=
  match Q.decLe c a with
  | isTrue _ => a
  | isFalse _ => match Q.decLe c b with
    | isTrue _ => c
    | isFalse _ => b

theorem Q.clampAB_ge {a b : Q} (hab : Q.Le a b) (c : Q) : Q.Le a (Q.clampAB a b c) := by
  unfold Q.clampAB
  cases Q.decLe c a with
  | isTrue _ => exact Q.le_refl _
  | isFalse h1 =>
    cases Q.decLe c b with
    | isTrue _ => exact Q.le_of_lt (Q.lt_of_not_le h1)
    | isFalse _ => exact hab

theorem Q.clampAB_le {a b : Q} (hab : Q.Le a b) (c : Q) : Q.Le (Q.clampAB a b c) b := by
  unfold Q.clampAB
  cases Q.decLe c a with
  | isTrue _ => exact hab
  | isFalse _ =>
    cases Q.decLe c b with
    | isTrue h2 => exact h2
    | isFalse _ => exact Q.le_refl _

theorem Q.clampAB_close {a b c e : Q} (hab : Q.Le a b) (he : Q.Le 0 e) (h1 : Q.Le a (c + e)) (h2 : Q.Le c (b + e)) :
    Q.Le (Q.abs (Q.clampAB a b c - c)) e := by
  unfold Q.clampAB
  cases Q.decLe c a with
  | isTrue ha => exact Q.abs_sub_le_of h1 (Q.le_trans ha (Q.le_add_of_nonneg_right he))
  | isFalse _ =>
    cases Q.decLe c b with
    | isTrue _ => exact Q.abs_sub_self_le he
    | isFalse hb => exact Q.abs_sub_le_of (Q.le_trans (Q.le_of_lt (Q.lt_of_not_le hb)) (Q.le_add_of_nonneg_right he)) h2

theorem Q.abs_sub_commP (x y : Q) : Q.Eqv (Q.abs (x - y)) (Q.abs (y - x)) :=
  Q.eqv_trans' (Q.abs_respects (show Q.Eqv (x - y) (-(y - x)) by generalize x = a; generalize y = b; pring)) (Q.abs_neg _)

/-- A real point of `[a, b]` is within `3/(n+1)` of a rational point of `[a, b]`. -/
theorem R.nearAB {a b : Q} (hab : Q.Le a b) {t : R} (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.ofQ b)) (n : Nat) :
    R.Le (R.abs (t + -R.ofQ (Q.clampAB a b (t.seq n)))) (R.ofQ (invSucc n + (invSucc n + invSucc n))) := by
  have c := Q.clampAB_close hab (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)) (h1 n) (h2 n)
  generalize Q.clampAB a b (t.seq n) = cc at c ⊢
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const cc)))
    (e2 := .add (.add (.var 0) (.neg (.const (t.seq n)))) (.const (t.seq n + -cc))) fun v => by
      show Q.Eqv (v 0 + -cc) (v 0 + -t.seq n + (t.seq n + -cc))
      generalize v 0 = x; generalize t.seq n = s; pring)) ?_
  exact R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.near_seq t n) (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.abs_sub_commP _ _) c)))
    (R.le_of_eqv R.ofQ_add))

theorem R.abs_le_two_ab {a : Q} (ha : Q.Le 0 a) {b : Q} (hb : Q.Le b 2) {t : R} (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.ofQ b)) :
    R.Le (R.abs t) (R.ofQ (qn 2)) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (-qn 2) 0) ha)) h1) (R.le_trans h2 (R.ofQ_le (Q.le_trans hb (by decide))))

/-- `1/2`. -/
def qhalf : Q := Q.frac 1 1
/-- `1/3`. -/
def qthird : Q := Q.frac 1 2

theorem R.one_mulR (x : R) : R.Eqv (R.ofQ 1 * x) x :=
  RE.eqv [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (1 * v 0) (v 0)
    generalize v 0 = y; pring

theorem near3_eqv (n : Nat) : R.Eqv (R.ofQ (invSucc n + (invSucc n + invSucc n))) (R.ofQ (qn 3 * invSucc n)) :=
  R.ofQ_eqv (by generalize invSucc n = i; pring)

/-- **`sin t ≥ a/2` at real points of `[a, 1]`.** -/
theorem R.sin_ge_half_real {a : Q} (ha0 : Q.Le 0 a) (ha1 : Q.Le a 1) {t : R} (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (R.ofQ (a * qhalf)) (R.sin t) :=
  R.le_of_le_add_small (c := 3) fun n => by
    have hq1 := Q.clampAB_ge ha1 (t.seq n)
    have hq2 := Q.clampAB_le ha1 (t.seq n)
    have hq0 : Q.Le 0 (Q.clampAB a 1 (t.seq n)) := Q.le_trans ha0 hq1
    have L := R.sin_lip1 (M := 2) (by decide) (u := R.ofQ (Q.clampAB a 1 (t.seq n))) (v := t)
      (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg hq0)) (Q.le_trans hq2 (by decide))))
      (R.abs_le_two_ab ha0 (by decide) h1 h2)
    have hs : R.Le (R.ofQ (a * qhalf)) (R.sin (R.ofQ (Q.clampAB a 1 (t.seq n)))) :=
      R.le_trans (R.ofQ_le (Q.mul_le_mul ha0 hq1 (by decide) (Q.le_refl _))) (R.sin_ge_half hq0 hq2)
    exact R.le_trans hs (R.le_trans (R.ge_of_abs_add' L) (R.add_le_add (R.le_refl _)
      (R.le_trans (R.le_of_eqv (R.one_mulR _)) (R.le_trans (R.nearAB ha1 h1 h2 n) (R.le_of_eqv (near3_eqv n))))))

/-- **`sin t ≥ 1/3` at real points of `[1, 2]`.** -/
theorem R.sin_ge_third_real {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) : R.Le (R.ofQ qthird) (R.sin t) :=
  R.le_of_le_add_small (c := 3) fun n => by
    have h12 : Q.Le (1 : Q) 2 := by decide
    have hq1 := Q.clampAB_ge h12 (t.seq n)
    have hq2 := Q.clampAB_le h12 (t.seq n)
    have hq0 : Q.Le 0 (Q.clampAB 1 2 (t.seq n)) := Q.le_trans (by decide) hq1
    have L := R.sin_lip1 (M := 2) (by decide) (u := R.ofQ (Q.clampAB 1 2 (t.seq n))) (v := t)
      (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg hq0)) (Q.le_trans hq2 (by decide))))
      (R.abs_le_two_ab (by decide) (Q.le_refl _) h1 h2)
    exact R.le_trans (R.sin_ge_third hq1 hq2) (R.le_trans (R.ge_of_abs_add' L) (R.add_le_add (R.le_refl _)
      (R.le_trans (R.le_of_eqv (R.one_mulR _)) (R.le_trans (R.nearAB h12 h1 h2 n) (R.le_of_eqv (near3_eqv n))))))

theorem R.le_of_sub_nonpos' {x c : R} (h : R.Le (x + -c) (R.ofQ 0)) : R.Le x c :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, c] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
    show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
    generalize v 0 = a; generalize v 1 = b; pring)) (R.le_trans (R.add_le_add h (R.le_refl c)) (R.le_of_eqv (C.zero_add_r c)))

theorem R.ge_of_sub_nonneg' {x c : R} (h : R.Le (R.ofQ 0) (x + -c)) : R.Le c x :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (C.zero_add_r c))) (R.le_trans (R.add_le_add h (R.le_refl c)) (R.le_of_eqv
    (RE.eqv [x, c] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + -v 1 + v 1) (v 0)
      generalize v 0 = a; generalize v 1 = b; pring)))

/-- `sin(π − t) = sin t`. -/
theorem R.sin_pi_sub (e : R) : R.Eqv (R.sin (R.pi + -e)) (R.sin e) := by
  refine R.eqv_trans (R.sin_add _ _) (R.eqv_trans (R.add_respects (R.mul_respects R.sin_pi (R.cos_neg e))
    (R.mul_respects R.cos_pi (R.sin_neg e))) ?_)
  generalize R.cos e = c; generalize R.sin e = s
  exact RE.eqv [c, s] (e1 := .add (.mul (.const 0) (.var 0)) (.mul (.neg (.const 1)) (.neg (.var 1)))) (e2 := .var 1) fun v => by
    show Q.Eqv (0 * v 0 + -1 * -v 1) (v 1)
    generalize v 0 = a; generalize v 1 = b; pring

/-- **`sin t ≥ a/2` on `[a, π − a]`** for rational `0 ≤ a ≤ 1/2`. -/
theorem R.sin_ge_mid {a : Q} (ha0 : Q.Le 0 a) (ha : Q.Le a qhalf) {t : R} (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.pi + -R.ofQ a)) :
    R.Le (R.ofQ (a * qhalf)) (R.sin t) := by
  have ha1 : Q.Le a 1 := Q.le_trans ha (by decide)
  have hth : Q.Le (a * qhalf) qthird := Q.le_trans (Q.mul_le_mul ha0 ha (by decide) (Q.le_refl _)) (by decide)
  have mid : ∀ s : R, R.Le (R.ofQ a) s → R.Le s (R.ofQ 2) → R.Le (R.ofQ (a * qhalf)) (R.sin s) :=
    fun s hs1 hs2 => R.le_cases (s + -R.ofQ 1) (fun h => R.sin_ge_half_real ha0 ha1 hs1 (R.le_of_sub_nonpos' h))
      (fun h => R.le_trans (R.ofQ_le hth) (R.sin_ge_third_real (R.ge_of_sub_nonneg' h) hs2))
  refine R.le_cases (t + -R.ofQ 2) (fun h => mid t h1 (R.le_of_sub_nonpos' h)) (fun h => ?_)
  have h2' := R.ge_of_sub_nonneg' h
  have t1 : R.Le (R.ofQ a) (R.pi + -t) := by
    have hs := R.sub_nonneg h2
    generalize R.pi = P at hs ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [P, t] (e1 := .const a)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.add (.var 0) (.neg (.const a))) (.neg (.var 1))))) fun v => by
        show Q.Eqv a (v 0 + -v 1 + -(v 0 + -a + -v 1))
        generalize v 0 = x; generalize v 1 = y; generalize a = z; pring))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hs)) (R.le_of_eqv ?_))
    exact RE.eqv [P + -t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + -0) (v 0)
      generalize v 0 = x; pring
  have t2 : R.Le (R.pi + -t) (R.ofQ 2) :=
    R.le_trans (R.add_le_add R.pi_le_fourM (R.neg_le_neg h2')) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 4) (.neg (.const 2))) (e2 := .const 2)
      fun _ => show Q.Eqv (4 + -2) 2 by decide))
  exact R.le_trans (mid _ t1 t2) (R.le_of_eqv (R.sin_pi_sub t))

end TDLean.PureReal
