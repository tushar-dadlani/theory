/-
  TDLean.Constructive.CxRPolyInt -- **the integral of a real polynomial** (W719, sharp Turing sides, part 2).

  Derivatives at the rational points of `[a, b]` (`R.HasDerivIQ`, the notion behind `R.ftcI`):
  * the sum rule, a bounded constant factor, and a change of the primitive at the rational points
    (`R.HasDerivIQ.add`, `R.HasDerivIQ.cmul`, `R.HasDerivIQ.congrF`);
  * **`(x^{n+1})' = (n+1)xⁿ`** (`R.hasDerivIQ_mono`), from the linear-factor rule `R.HasDerivIQ.lin_mul`;
  * for `P(x) = Σ_{k<n} r_k xᵏ` and `F(x) = Σ_{k<n} r_k x^{k+1}/(k+1)` (`Cx.rpP`, `Cx.rpI`): `F' = P`, so
    **`∫ₐᵇ P = F(b) − F(a)`** for any uniformly continuous function agreeing with `P` at the rational points
    (`Cx.integral_rpP`).
  On a horizontal segment through the centre of a polynomial model the real part of the model is such a `P`; this is
  how the discrete Schwarz formula (`Cx.schwarz_c`) is integrated along Turing's sides.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIntDeriv
import TDLean.Constructive.CxLogIntBd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The sum rule** at the rational points. -/
theorem R.HasDerivIQ.add {F f G g : R → R} {a b : Q} {ω1 ω2 : Nat → Nat}
    (h1 : R.HasDerivIQ F f a b ω1) (h2 : R.HasDerivIQ G g a b ω2) :
    R.HasDerivIQ (fun x => F x + G x) (fun x => f x + g x) a b (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k t t' ha htt hb hsm
  have D1 := h1 (2 * k + 1) t t' ha htt hb (Q.le_trans hsm (invSucc_anti (Nat.le_add_right _ _)))
  have D2 := h2 (2 * k + 1) t t' ha htt hb (Q.le_trans hsm (invSucc_anti (Nat.le_add_left _ _)))
  have e : R.Eqv (F (R.ofQ t') + G (R.ofQ t') + -(F (R.ofQ t) + G (R.ofQ t)) +
      -((f (R.ofQ t) + g (R.ofQ t)) * (R.ofQ t' + -R.ofQ t)))
      ((F (R.ofQ t') + -F (R.ofQ t) + -(f (R.ofQ t) * (R.ofQ t' + -R.ofQ t))) +
        (G (R.ofQ t') + -G (R.ofQ t) + -(g (R.ofQ t) * (R.ofQ t' + -R.ofQ t)))) :=
    RE.eqv [F (R.ofQ t'), F (R.ofQ t), f (R.ofQ t), G (R.ofQ t'), G (R.ofQ t), g (R.ofQ t), R.ofQ t', R.ofQ t]
      (e1 := .add (.add (.add (.var 0) (.var 3)) (.neg (.add (.var 1) (.var 4))))
        (.neg (.mul (.add (.var 2) (.var 5)) (.add (.var 6) (.neg (.var 7))))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.add (.var 6) (.neg (.var 7))))))
        (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.add (.var 6) (.neg (.var 7))))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.le_of_le_of_eqv (R.add_le_add D1 D2) (R.half_add _ k)))

/-- **A bounded constant factor**: `(cF)' = c f` for `|c| ≤ C`. -/
theorem R.HasDerivIQ.cmul {F f : R → R} {a b : Q} {ω : Nat → Nat} (c : R) {C : Nat}
    (hc : R.Le (R.abs c) (R.ofQ (mq C))) (h : R.HasDerivIQ F f a b ω) :
    R.HasDerivIQ (fun x => c * F x) (fun x => c * f x) a b (fun k => ω (C * (k + 1))) := by
  intro k t t' ha htt hb hsm
  have D := h (C * (k + 1)) t t' ha htt hb hsm
  have e : R.Eqv (c * F (R.ofQ t') + -(c * F (R.ofQ t)) + -(c * f (R.ofQ t) * (R.ofQ t' + -R.ofQ t)))
      (c * (F (R.ofQ t') + -F (R.ofQ t) + -(f (R.ofQ t) * (R.ofQ t' + -R.ofQ t)))) :=
    RE.eqv [c, F (R.ofQ t'), F (R.ofQ t), f (R.ofQ t), R.ofQ t', R.ofQ t]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
        (.neg (.mul (.mul (.var 0) (.var 3)) (.add (.var 4) (.neg (.var 5))))))
      (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.add (.var 4) (.neg (.var 5)))))))
      fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have hC := ofInt_nonneg C
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hC hc)
    (R.le_trans (R.mul_le_mul_ofQ hC D) ?_))
  refine R.le_of_eqv_of_le (RE.eqv [R.abs (R.ofQ t' + -R.ofQ t)]
    (e1 := .mul (.const (mq C)) (.mul (.const (invSucc (C * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (mq C * invSucc (C * (k + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)
    (R.const_abs_le _ (ofInt_mul_invSucc_le (by omega)))

/-- **Changing the primitive at the rational points.** -/
theorem R.HasDerivIQ.congrF {F G f : R → R} {a b : Q} {ω : Nat → Nat} (h : R.HasDerivIQ F f a b ω)
    (e : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (F (R.ofQ t)) (G (R.ofQ t))) : R.HasDerivIQ G f a b ω :=
  fun k t t' ha htt hb hsm => R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (R.eqv_symm (e t' (Q.le_trans ha htt) hb)) (R.neg_respects (R.eqv_symm (e t ha (Q.le_trans htt hb)))))
    (R.eqv_refl _))) (h k t t' ha htt hb hsm)

theorem pw_mq_le (B : Nat) : ∀ n, R.Le (R.pw (R.ofQ (mq B)) n) (R.ofQ (mq (B ^ n)))
  | 0 => R.ofQ_le (by rw [Nat.pow_zero]; unfold Q.Le mq ofInt; decide)
  | n + 1 => by
    have h0 : R.Le (R.ofQ 0) (R.ofQ (mq B)) := R.ofQ_le (ofInt_nonneg B)
    refine R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg B) (pw_mq_le B n))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq (B ^ n)))) (e2 := .const (mq (B ^ (n + 1))))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Nat.pow_succ]; push_cast; iring)))

theorem abs_pw_le {t : R} {B : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq B))) (n : Nat) :
    R.Le (R.abs (R.pw t n)) (R.ofQ (mq (B ^ n))) :=
  R.le_of_eqv_of_le (R.abs_pwE t n) (R.le_trans (R.pw_mono (R.abs_nonneg _) ht n) (pw_mq_le B n))

/-- **`(x^{n+1})' = (n+1)xⁿ`** at the rational points of `[a, b] ⊆ [−B, B]`. -/
theorem R.hasDerivIQ_mono {a b : Q} {B : Nat}
    (hB : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t)) (R.ofQ (mq B))) :
    ∀ n, ∃ ω, R.HasDerivIQ (fun x => R.pw x (n + 1)) (fun x => R.ofQ (mq (n + 1)) * R.pw x n) a b ω
  | 0 => ⟨fun k => k, R.HasDerivIQ.congr_fn (R.HasDerivIQ.congrF (R.hasDerivIQ_subR 0 a b) (fun t _ _ =>
      RE.eqv [R.ofQ t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc))
      (fun t _ _ => RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq 1)) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)⟩
  | n + 1 => by
    obtain ⟨ω, h⟩ := R.hasDerivIQ_mono hB n
    have hc : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t + -R.ofQ 0)) (R.ofQ (mq B)) := fun t h1 h2 =>
      R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.ofQ t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qringc)) (hB t h1 h2)
    have hu : ∀ t : Q, Q.Le a t → Q.Le t b →
        R.Le (R.abs (R.ofQ (mq (n + 1)) * R.pw (R.ofQ t) n)) (R.ofQ (mq ((n + 1) * B ^ n))) := fun t h1 h2 =>
      R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))))
        (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (abs_pw_le (hB t h1 h2) n))
          (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (n + 1))) (.const (mq (B ^ n))))
            (e2 := .const (mq ((n + 1) * B ^ n))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)))
    refine ⟨_, R.HasDerivIQ.congr_fn (R.HasDerivIQ.congrF (R.HasDerivIQ.lin_mul h hc hu) (fun t _ _ => ?_))
      (fun t _ _ => ?_)⟩
    · show R.Eqv ((R.ofQ t + -R.ofQ 0) * R.pw (R.ofQ t) (n + 1)) (R.pw (R.ofQ t) (n + 1) * R.ofQ t)
      exact RE.eqv [R.ofQ t, R.pw (R.ofQ t) (n + 1)] (e1 := .mul (.add (.var 0) (.neg (.const 0))) (.var 1))
        (e2 := .mul (.var 1) (.var 0)) fun v => by qringc
    · show R.Eqv (R.pw (R.ofQ t) n * R.ofQ t + (R.ofQ t + -R.ofQ 0) * (R.ofQ (mq (n + 1)) * R.pw (R.ofQ t) n))
        (R.ofQ (mq (n + 1 + 1)) * (R.pw (R.ofQ t) n * R.ofQ t))
      exact RE.eqv [R.ofQ t, R.pw (R.ofQ t) n]
        (e1 := .add (.mul (.var 1) (.var 0)) (.mul (.add (.var 0) (.neg (.const 0))) (.mul (.const (mq (n + 1))) (.var 1))))
        (e2 := .mul (.const (mq (n + 1 + 1))) (.mul (.var 1) (.var 0))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- `P(x) = Σ_{k<n} r_k xᵏ`. -/
def rpP (r : Nat → R) : Nat → R → R
  | 0, _ => R.ofQ 0
  | n + 1, x => rpP r n x + r n * R.pw x n

/-- `F(x) = Σ_{k<n} r_k x^{k+1}/(k+1)`. -/
def rpI (r : Nat → R) : Nat → R → R
  | 0, _ => R.ofQ 0
  | n + 1, x => rpI r n x + r n * (R.ofQ (invSucc n) * R.pw x (n + 1))

theorem rpI_respects (r : Nat → R) : ∀ n x y, R.Eqv x y → R.Eqv (rpI r n x) (rpI r n y)
  | 0, _, _, _ => R.eqv_refl _
  | n + 1, x, y, e => R.add_respects (rpI_respects r n x y e)
      (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.pw_respects e _)))

theorem R.hasDerivIQ_zero (a b : Q) : R.HasDerivIQ (fun _ => R.ofQ 0) (fun _ => R.ofQ 0) a b (fun k => k) :=
  fun k t t' _ _ _ _ => R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ t', R.ofQ t]
    (e1 := .add (.add (.const 0) (.neg (.const 0))) (.neg (.mul (.const 0) (.add (.var 0) (.neg (.var 1))))))
    (e2 := .const 0) fun v => by qringc)) (R.abs_of_nonneg (R.le_refl _))))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (R.abs_nonneg _))

/-- **`F' = P`** at the rational points of `[a, b] ⊆ [−B, B]`, for coefficients `|r_k| ≤ C`. -/
theorem R.hasDerivIQ_rpI {a b : Q} {B C : Nat} {r : Nat → R}
    (hB : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t)) (R.ofQ (mq B)))
    : ∀ n, (∀ k, k < n → R.Le (R.abs (r k)) (R.ofQ (mq C))) → ∃ ω, R.HasDerivIQ (rpI r n) (rpP r n) a b ω
  | 0, _ => ⟨fun k => k, R.hasDerivIQ_zero a b⟩
  | n + 1, hr => by
    obtain ⟨ω1, h1⟩ := R.hasDerivIQ_rpI hB n (fun k hk => hr k (by omega))
    obtain ⟨ω2, h2⟩ := R.hasDerivIQ_mono hB n
    have hc : R.Le (R.abs (r n * R.ofQ (invSucc n))) (R.ofQ (mq C)) :=
      R.le_trans (R.abs_mul_le_of (ofInt_nonneg C) (hr n (by omega))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg C)
        (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg n))) (R.ofQ_le (invSucc_le_one n))))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq C)) (.const 1)) (e2 := .const (mq C)) fun v => by qringc)))
    have h3 := R.HasDerivIQ.cmul _ hc h2
    refine ⟨_, R.HasDerivIQ.add h1 (R.HasDerivIQ.congr_fn (R.HasDerivIQ.congrF h3 (fun t _ _ => ?_)) (fun t _ _ => ?_))⟩
    · exact RE.eqv [r n, R.pw (R.ofQ t) (n + 1)] (e1 := .mul (.mul (.var 0) (.const (invSucc n))) (.var 1))
        (e2 := .mul (.var 0) (.mul (.const (invSucc n)) (.var 1))) fun v => by qringc
    · exact RE.eqv [r n, R.pw (R.ofQ t) n] (e1 := .mul (.mul (.var 0) (.const (invSucc n)))
        (.mul (.const (mq (n + 1))) (.var 1))) (e2 := .mul (.var 0) (.var 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **`∫ₐᵇ P = F(b) − F(a)`** for any uniformly continuous `h` agreeing with `P` at the rational points. -/
theorem integral_rpP {h : R → R} {M : Nat} {ω : Nat → Nat} (hh : R.UCOn h M ω) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {B C : Nat} {r : Nat → R}
    (hB : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t)) (R.ofQ (mq B)))
    (n : Nat) (hr : ∀ k, k < n → R.Le (R.abs (r k)) (R.ofQ (mq C)))
    (hag : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (h (R.ofQ t)) (rpP r n (R.ofQ t))) :
    R.Eqv (R.integral hh ha hb) (rpI r n (R.ofQ b) + -rpI r n (R.ofQ a)) := by
  obtain ⟨ω', hd⟩ := R.hasDerivIQ_rpI hB n hr
  exact R.integral_eq_of_derivI hh hab (R.HasDerivIQ.congr_fn hd (fun t h1 h2 => R.eqv_symm (hag t h1 h2)))
    (fun x y e => rpI_respects r n x y e) ha hb

theorem abs_betw {a q b : Q} {M : Nat} (h1 : Q.Le a q) (h2 : Q.Le q b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) : Q.Le (Q.abs q) (mq M) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv q))) (R.abs_le_of_both
    (R.le_trans (R.ofQ_le h2) (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb)))
    (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_trans (R.neg_le_abs _) (R.abs_ofQ_le ha)))))

/-- Finitely many reals have a common bound. -/
theorem fin_bound (r : Nat → R) : ∀ n, ∃ C : Nat, ∀ k, k < n → R.Le (R.abs (r k)) (R.ofQ (mq C))
  | 0 => ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨C, hC⟩ := fin_bound r n
    refine ⟨C + R.bound (r n), fun k hk => ?_⟩
    rcases Nat.lt_or_ge k n with h | h
    · exact R.le_trans (hC k h) (mqle (Nat.le_add_right _ _))
    · have e : k = n := by omega
      subst e
      exact R.le_trans (R.abs_le_bound _) (mqle (Nat.le_add_left _ _))

/-- **`∫ₐᵇ P = F(b) − F(a)`**, the bounds supplied internally. -/
theorem integral_rpP' {h : R → R} {M : Nat} {ω : Nat → Nat} (hh : R.UCOn h M ω) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (r : Nat → R) (n : Nat)
    (hag : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (h (R.ofQ t)) (rpP r n (R.ofQ t))) :
    R.Eqv (R.integral hh ha hb) (rpI r n (R.ofQ b) + -rpI r n (R.ofQ a)) := by
  obtain ⟨C, hC⟩ := fin_bound r n
  exact integral_rpP hh hab ha hb (B := M) (fun t h1 h2 => abs_ofQ_le (abs_betw h1 (Q.le_trans h2 (Q.le_refl _)) ha hb))
    n hC hag

end Cx

end TDLean.Constructive
