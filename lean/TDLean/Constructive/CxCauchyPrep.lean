/-
  TDLean.Constructive.CxCauchyPrep -- preparations for the Cauchy integral formula.

  * `|∫ f| ≤ c |b − a|` and `‖∫₀¹ g‖ ≤ 2c` for rational bounds `c` (`R.integral_abs_le_q`,
    `Cx.int01_bound_q`).
  * **A derivative with a uniform modulus makes the function Lipschitz at small scales**
    (`Cx.deriv_lip`) **and the derivative uniformly continuous** (`Cx.deriv_uc`): comparing the
    two difference quotients at `z` and `w` with the same small real increment `h`,
    `(F'(z) − F'(w)) h` is small against `|h|`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxUC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem total_eqvQ (N : Nat) (c a b : Q) :
    Q.Eqv (ofInt ((N + 1 : Nat) : Int) * (c * Q.abs (R.step a b N))) (c * Q.abs (b - a)) := by
  have e : Q.Eqv (Q.abs (R.step a b N)) (Q.abs (b - a) * invSucc N) :=
    Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (abs_invSucc N))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) e)) ?_
  generalize Q.abs (b - a) = A
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`|∫ₚ^q f| ≤ c |q − p|`** for `f` bounded by a rational `c ≥ 0`. -/
theorem R.integral_abs_le_q {f : R → R} {M : Nat} {ω : Nat → Nat} {c : Q} (hc : Q.Le 0 c)
    (hf : R.UCOn f M ω)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (f y)) (R.ofQ c)) {p q : Q}
    (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    R.Le (R.abs (R.integral hf hp hq)) (R.ofQ (c * Q.abs (q - p))) :=
  R.le_of_le_add_all fun i => by
    have sp := R.integral_spec hf hp hq (ceilQ (Q.abs (q - p)) * (i + 1))
      (ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1))
      (mesh_le p q (Nat.le_succ _))
    generalize ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N
      at sp
    have hRS : R.Le (R.abs (R.RS f p q N)) (R.ofQ (c * Q.abs (q - p))) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le
        (c := fun _ => R.ofQ (c * Q.abs (R.step p q N))) fun i hi => ?_)
        (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqvQ N c p q)))))
      refine R.le_trans (R.abs_mul_le_of hc (hB _ (R.abs_ofQ_le (pt_le hp hq (by omega)))))
        (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .mul (.const c) (.abs (.const (R.step p q N))))
        (e2 := .const (c * Q.abs (R.step p q N))) fun _ => Q.eqv_refl _
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    have e : R.Eqv I ((I + -S) + S) :=
      RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
        fun v => by qring
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add sp hRS) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
    have hc' : Q.Le (Q.abs (q - p)) (ofInt ((ceilQ (Q.abs (q - p)) : Nat) : Int)) := Q.le_ceil _
    have t : Q.Le (invSucc (ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) hc') (Q.le_trans (Q.le_of_eqv
        (Q.mul_comm _ _)) (ofInt_mul_invSucc_le (Nat.le_succ _)))
    exact Q.le_of_le_of_eqv (Q.add_le_add t (Q.le_refl _)) (Q.add_comm _ _)

namespace Cx

theorem duc_alg (Fzh Fz Fwh Fw Dz Dw h : Cx) :
    Eqv ((Dz + -Dw) * h) (((-(Fzh + -Fz + -(Dz * h)) + (Fwh + -Fw + -(Dw * h))) +
      (Fzh + -Fwh)) + -(Fz + -Fw)) :=
  ⟨RE.eqv [Fzh.re, Fzh.im, Fz.re, Fz.im, Fwh.re, Fwh.im, Fw.re, Fw.im, Dz.re, Dz.im, Dw.re,
      Dw.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 12)) (.neg (.mul (.add (.var 9)
      (.neg (.var 11))) (.var 13)))))
    (e2 := (.add (.add (.add (.neg (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var
      8) (.var 12)) (.neg (.mul (.var 9) (.var 13))))))) (.add (.add (.var 4) (.neg (.var 6)))
      (.neg (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))) (.add (.var 0)
      (.neg (.var 4)))) (.neg (.add (.var 2) (.neg (.var 6))))))
    fun v => by qring,
  RE.eqv [Fzh.re, Fzh.im, Fz.re, Fz.im, Fwh.re, Fwh.im, Fw.re, Fw.im, Dz.re, Dz.im, Dw.re,
      Dw.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 13)) (.mul (.add (.var 9) (.neg
      (.var 11))) (.var 12))))
    (e2 := (.add (.add (.add (.neg (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var
      8) (.var 13)) (.mul (.var 9) (.var 12)))))) (.add (.add (.var 5) (.neg (.var 7))) (.neg
      (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))))) (.add (.var 1) (.neg (.var
      5)))) (.neg (.add (.var 3) (.neg (.var 7))))))
    fun v => by qring⟩

theorem diff_alg' (A1 A0 g H : Cx) : Eqv (A1 + -A0) ((A1 + -A0 + -(g * H)) + g * H) :=
  ⟨RE.eqv [A1.re, A1.im, A0.re, A0.im, g.re, g.im, H.re, H.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg
      (.mul (.var 5) (.var 7)))))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var
      7))))))
    fun v => by qring,
  RE.eqv [A1.re, A1.im, A0.re, A0.im, g.re, g.im, H.re, H.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6))))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))
    fun v => by qring⟩

theorem shift_sub (z w h : Cx) : Eqv ((z + h) + -(w + h)) (z + -w) :=
  eqv_trans (add2_alg _ _ _ _) (eqv_trans (add_respects (eqv_refl _) (sub_self_zero _))
    (eqv_symm (add_zero' _)))

/-- **`‖∫₀¹ g‖ ≤ 2c`** for `‖g‖ ≤ c` on `[−1, 1]`, `c` rational. -/
theorem int01_bound_q {g : R → Cx} {ω : Nat → Nat} (hg : UC01 g ω) {c : Q} (hc : Q.Le 0 c)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq 1)) → R.Le (norm (g y)) (R.ofQ c)) :
    R.Le (norm (int01 g hg)) (R.ofQ (c + c)) := by
  have e1 := R.integral_abs_le_q hc (reUC hg) (fun y hy => R.le_trans (abs_re_le _) (hB y hy))
    q_abs0 q_abs1
  have e2 := R.integral_abs_le_q hc (imUC hg) (fun y hy => R.le_trans (abs_im_le _) (hB y hy))
    q_abs0 q_abs1
  have ha : Q.Eqv (Q.abs (1 - 0)) 1 := by unfold Q.Eqv; decide
  exact R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
    (Q.add_respects (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) ha) (qmul_one _))
      (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) ha) (qmul_one _))))))

/-! ## Derivatives with a uniform modulus -/

/-- **Lipschitz at small scales**: `‖F a − F b‖ ≤ (B+1) ‖a − b‖` for `‖a − b‖ ≤ 1/(ω 0 + 1)`. -/
theorem deriv_lip {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F F' : Cx → Cx}
    {ω : Nat → Nat} {B : Nat} (hF : HasDerivOnD D (fun z _ => F z) (fun z _ => F' z) ω)
    (hB : ∀ z, D z → R.Le (norm (F' z)) (R.ofQ (mq B)))
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {a b : Cx} (ha : D a) (hb : D b)
    (hab : R.Le (norm (a + -b)) (R.ofQ (invSucc (ω 0)))) :
    R.Le (norm (F a + -F b)) (R.ofQ (mq (B + 1)) * norm (a + -b)) := by
  have hsh := shift_eqv a b
  have rem := hF 0 b (a + -b) hb (hDe hsh ha) hab
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (hFe hsh) (eqv_refl _))
    (diff_alg' _ _ (F' b) (a + -b)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      rem (norm_mul_le_of (hB b hb))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (a + -b)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0))
    (.mul (.const (mq B)) (.var 0))) (e2 := .mul (.const (mq (B + 1))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`F` is uniformly continuous** on `D`, modulus `ω 0 + (B+1)(k+1)`. -/
theorem deriv_ucF {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F F' : Cx → Cx}
    {ω : Nat → Nat} {B : Nat} (hF : HasDerivOnD D (fun z _ => F z) (fun z _ => F' z) ω)
    (hB : ∀ z, D z → R.Le (norm (F' z)) (R.ofQ (mq B)))
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) :
    ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ω 0 + (B + 1) * (k + 1)))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)) := fun _ _ _ hz hw hzw =>
  R.le_trans (deriv_lip hDe hF hB hFe hz hw (R.le_trans hzw (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))) (small_mul (R.le_trans hzw (R.ofQ_le (invSucc_anti
      (Nat.le_add_left _ _)))))

theorem q_small (S n K : Nat) :
    Q.Le (ofInt (S : Int) * invSucc (S * ((n + 1) * (K + 1)))) (invSucc n * invSucc K) := by
  refine Q.le_trans (ofInt_mul_invSucc_le (m := n * K + n + K) ?_) (Q.le_of_eqv ?_)
  · have e : (n + 1) * (K + 1) = n * K + n + K + 1 := by iring
    rw [e]; omega
  · unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- The modulus of `F'`. -/
abbrev ducω (ω : Nat → Nat) (B Mδ : Nat) (k : Nat) : Nat :=
  ω 0 + 2 * (B + 1) * ((ω (3 * k + 2) + Mδ + 1) * (3 * k + 2 + 1))

/-- **The derivative is uniformly continuous** on `DS`, when `DS` sits in `D` with room for
  small real shifts. -/
theorem deriv_uc {D DS : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F F' : Cx → Cx}
    {ω : Nat → Nat} {B Mδ : Nat} (hF : HasDerivOnD D (fun z _ => F z) (fun z _ => F' z) ω)
    (hB : ∀ z, D z → R.Le (norm (F' z)) (R.ofQ (mq B)))
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (hsub : ∀ z, DS z → D z)
    (hsh : ∀ z n, DS z → Mδ ≤ n → D (z + ofR (R.ofQ (invSucc n)))) :
    ∀ k z w, DS z → DS w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ducω ω B Mδ k))) →
      R.Le (norm (F' z + -F' w)) (R.ofQ (invSucc k)) := by
  intro k z w hz hw hzw
  have hn : Mδ ≤ ω (3 * k + 2) + Mδ := Nat.le_add_left _ _
  have hq0 := R.ofQ_le (invSucc_nonneg (ω (3 * k + 2) + Mδ))
  have hhn : R.Le (norm (ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ)))))
      (R.ofQ (invSucc (ω (3 * k + 2) + Mδ))) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hq0))
  have hhs := R.le_trans hhn (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω (3 * k + 2)) Mδ)))
  have rz := hF _ z _ (hsub z hz) (hsh z _ hz hn) hhs
  have rw := hF _ w _ (hsub w hw) (hsh w _ hw hn) hhs
  have hzw0 := R.le_trans hzw (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hzw1 := R.le_trans hzw (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have l1 := deriv_lip hDe hF hB hFe (hsh z _ hz hn) (hsh w _ hw hn) (R.le_of_eqv_of_le
    (norm_respects (shift_sub z w _)) hzw0)
  have l0 := deriv_lip hDe hF hB hFe (hsub z hz) (hsub w hw) hzw0
  have l1' : R.Le (norm (F (z + ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ)))) +
      -F (w + ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ))))))
      (R.ofQ (mq (B + 1)) * norm (z + -w)) :=
    R.le_of_le_of_eqv l1 (R.mul_respects (R.eqv_refl _) (norm_respects (shift_sub z w _)))
  have hX : R.Eqv (norm ((F' z + -F' w) * ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ)))))
      (R.ofQ (invSucc (ω (3 * k + 2) + Mδ)) * norm (F' z + -F' w)) :=
    R.eqv_trans (norm_respects (mul_comm _ _)) (R.eqv_trans (norm_ofR_mul _ _)
      (R.mul_respects (R.abs_of_nonneg hq0) (R.eqv_refl _)))
  have main := R.le_of_eqv_of_le (R.eqv_symm hX) (R.le_of_eqv_of_le (norm_respects
    (duc_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
        (R.le_of_eqv_of_le (norm_neg _) rz) rw)) l1')) (R.le_of_eqv_of_le (norm_neg _) l0))))
  generalize norm (F' z + -F' w) = X at main ⊢
  generalize norm (z + -w) = d at main hzw1
  generalize norm (ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ)))) = nh at main hhn
  generalize ω (3 * k + 2) + Mδ = n at main hhn hzw1
  have hd : R.Le (R.ofQ (mq (2 * (B + 1))) * d) (R.ofQ (invSucc n * invSucc (3 * k + 2))) :=
    R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hzw1) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .mul (.const (mq (2 * (B + 1)))) (.const (invSucc (2 * (B + 1) * ((n + 1) *
        (3 * k + 2 + 1))))))
      (e2 := .const (ofInt ((2 * (B + 1) : Nat) : Int) * invSucc (2 * (B + 1) * ((n + 1) *
        (3 * k + 2 + 1))))) fun _ => Q.eqv_refl _) (R.ofQ_le (q_small _ _ _)))
  have m2 : R.Le (R.ofQ (invSucc n) * X) (R.ofQ (invSucc n * invSucc (3 * k + 2) +
      invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2))) := by
    refine R.le_trans main (R.le_trans (R.le_of_eqv (RE.eqv [nh, d]
      (e1 := .add (.add (.add (.mul (.const (invSucc (3 * k + 2))) (.var 0))
        (.mul (.const (invSucc (3 * k + 2))) (.var 0))) (.mul (.const (mq (B + 1))) (.var 1)))
        (.mul (.const (mq (B + 1))) (.var 1)))
      (e2 := .add (.add (.mul (.const (invSucc (3 * k + 2))) (.var 0))
        (.mul (.const (invSucc (3 * k + 2))) (.var 0))) (.mul (.const (mq (2 * (B + 1))))
          (.var 1))) fun v => by qr2)) (R.le_trans (R.add_le_add (R.add_le_add
            (R.mul_le_mul_ofQ (invSucc_nonneg _) hhn) (R.mul_le_mul_ofQ (invSucc_nonneg _) hhn)) hd)
            (R.le_of_eqv (RE.eqv []
              (e1 := .add (.add (.mul (.const (invSucc (3 * k + 2))) (.const (invSucc n)))
                (.mul (.const (invSucc (3 * k + 2))) (.const (invSucc n))))
                (.const (invSucc n * invSucc (3 * k + 2))))
              (e2 := .const (invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2) +
                invSucc n * invSucc (3 * k + 2))) fun v => by qr2))))
  refine R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (n + 1))) (.mul (.const (invSucc n)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) m2) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (n + 1))) (.const (invSucc n * invSucc (3 * k + 2) +
        invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2))))
      (e2 := .const (invSucc k)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))))

end Cx

end TDLean.Constructive
