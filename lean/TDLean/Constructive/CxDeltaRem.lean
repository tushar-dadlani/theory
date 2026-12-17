/-
  TDLean.Constructive.CxDeltaRem -- **the differences `Δₙ(s) = (n+1)^{−s} − (n+2)^{−s}` to second order**.

  `Δₙ = a·b` with `a = (n+1)^{−s}` and `b = 1 − e^{−sℓ}`, `ℓ = log((n+2)/(n+1)) ≤ 1/(n+1)` (`Cx.delT_ab`).
  The derivative is `Δₙ' = a'b + ab'` (`Cx.delD`, `a' = −log(n+1)·a`, `b' = ℓe^{−sℓ}`), and the product rule's
  remainder `(a₁ − a − a'h)b₁ + a(b₁ − b − b'h) + a'h(b₁ − b)` is bounded piece by piece, keeping `Re s` explicit:
  * `Cx.bg_le`, `Cx.bg_rem`, `Cx.bg_diff`: `‖b‖ ≤ K/(n+1)`, `‖b₁ − b − b'h‖ ≤ K‖h‖²/(n+1)`, `‖b₁ − b‖ ≤ K‖h‖/(n+1)`;
  * `Cx.delT_rem`: `‖Δₙ(s+h) − Δₙ(s) − Δₙ'(s)h‖ ≤ K‖h‖²·(n+1)^{−Re s}·(n+1)^{1/(2j+1)}·1/(n+1)`;
  * `Cx.delD_bound`: `‖Δₙ'(s)‖ ≤ K·(n+1)^{−Re s}·(n+1)^{1/(2j+1)}·1/(n+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `E(s) = e^{−sℓ}`. -/
abbrev Eg (s : Cx) (n : Nat) : Cx := exp (-wgapU s n)
/-- `b(s) = 1 − e^{−sℓ}`. -/
abbrev bg (s : Cx) (n : Nat) : Cx := ofR (R.ofQ 1) + -Eg s n
/-- `b'(s) = ℓe^{−sℓ}`. -/
abbrev bgD (s : Cx) (n : Nat) : Cx := ofR (lgap n) * Eg s n

/-- `Δₙ'(s) = a'b + ab'`. -/
def delD (s : Cx) (n : Nat) : Cx := gterm s n * bg s n + npow s n * bgD s n

theorem delT_ab (s : Cx) (n : Nat) : Eqv (delT s n) (npow s n * bg s n) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (npow_step s n)))) (I1_alg _ _)

theorem wgapU_le {S : Nat} {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq S))) (n : Nat) : R.Le (norm (wgapU u n)) (R.ofQ (mq S)) :=
  R.le_trans (norm_wgap u n) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one n)) (norm_nonneg u))
    (R.le_trans (R.le_of_eqv (RE.eqv [norm u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)) hu))

theorem Eg_le {S : Nat} {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq S))) (n : Nat) : R.Le (norm (Eg u n)) (R.ofQ (mq (2 * eB S))) :=
  norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (wgapU_le hu n))

theorem egshift_alg (l s h : Cx) : Eqv (-(l * (s + h))) (-(l * s) + -(l * h)) :=
  ⟨RE.eqv [l.re, l.im, s.re, s.im, h.re, h.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var
      3) (.var 5)))))))
    (e2 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg
      (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    fun v => by qringc,
  RE.eqv [l.re, l.im, s.re, s.im, h.re, h.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2)
      (.var 4))))))
    (e2 := (.add (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul
      (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
    fun v => by qringc⟩

theorem Eg_shift (s h : Cx) (n : Nat) : Eqv (Eg (s + h) n) (Eg s n * exp (-(ofR (lgap n) * h))) :=
  eqv_trans (exp_respects (egshift_alg _ _ _)) (exp_add _ _)

theorem brem_alg (E X l h : Cx) :
    Eqv (ofR (R.ofQ 1) + -(E * X) + -(ofR (R.ofQ 1) + -E) + -((l * E) * h)) (-(E * (X + -(ofR (R.ofQ 1) + -(l * h))))) :=
  ⟨RE.eqv [E.re, E.im, X.re, X.im, l.re, l.im, h.re, h.im]
    (e1 := (.add (.add (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))))) (.neg (.add (.const 1) (.neg (.var 0))))) (.neg (.add (.mul (.add (.mul (.var
      4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 6)) (.neg (.mul (.add (.mul (.var 4)
      (.var 1)) (.mul (.var 5) (.var 0))) (.var 7)))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 2) (.neg (.add (.const 1) (.neg (.add (.mul
      (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))) (.neg (.mul (.var 1) (.add (.var 3)
      (.neg (.add (.const 0) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var
      6))))))))))))
    fun v => by qringc,
  RE.eqv [E.re, E.im, X.re, X.im, l.re, l.im, h.re, h.im]
    (e1 := (.add (.add (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var
      2))))) (.neg (.add (.const 0) (.neg (.var 1))))) (.neg (.add (.mul (.add (.mul (.var 4)
      (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 7)) (.mul (.add (.mul (.var 4) (.var 1))
      (.mul (.var 5) (.var 0))) (.var 6))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 3) (.neg (.add (.const 0) (.neg (.add (.mul
      (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) (.mul (.var 1) (.add (.var 2) (.neg (.add
      (.const 1) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))))
    fun v => by qringc⟩

theorem bgdiff_alg (E X : Cx) : Eqv (ofR (R.ofQ 1) + -(E * X) + -(ofR (R.ofQ 1) + -E)) (E * (ofR (R.ofQ 1) + -X)) :=
  ⟨RE.eqv [E.re, E.im, X.re, X.im]
    (e1 := (.add (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3)))))) (.neg (.add (.const 1) (.neg (.var 0))))))
    (e2 := (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var 1) (.add
      (.const 0) (.neg (.var 3)))))))
    fun v => by qringc,
  RE.eqv [E.re, E.im, X.re, X.im]
    (e1 := (.add (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
      (.neg (.add (.const 0) (.neg (.var 1))))))
    (e2 := (.add (.mul (.var 0) (.add (.const 0) (.neg (.var 3)))) (.mul (.var 1) (.add (.const 1)
      (.neg (.var 2))))))
    fun v => by qringc⟩

/-- `‖b(u)‖ ≤ K_S/(n+1)`. -/
theorem bg_le {S : Nat} {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (bg u n)) (R.ofQ (mq (S * ((Cbd S + 2) * S + 1))) * R.ofQ (invSucc n)) := by
  have e : Eqv (bg u n) (wgapU u n * phi (wgapU u n)) := eqv_symm (phi_identity _)
  have h1 := R.le_trans (norm_mul_le (wgapU u n) (phi (wgapU u n))) (rmul_le2 (R.le_trans (norm_wgap u n)
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg n)) hu)) (norm_phi_le (wgapU_le hu n))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg n)) (R.ofQ_le (ofInt_nonneg S))) (norm_nonneg _))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans h1 (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (invSucc n)) (.const (mq S))) (.const (mq ((Cbd S + 2) * S + 1))))
    (e2 := .mul (.const (mq (S * ((Cbd S + 2) * S + 1)))) (.const (invSucc n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

theorem kgap_le' (h : Cx) (n : Nat) : R.Le (norm (ofR (lgap n) * h)) (R.ofQ (invSucc n) * norm h) :=
  R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (lgap_nonneg n)))
    (R.lnat_gap_up n)) (norm_nonneg h))

/-- `‖b(s+h) − b(s) − b'(s)h‖ ≤ K‖h‖²/(n+1)` for `‖h‖ ≤ 1`. -/
theorem bg_rem {S : Nat} {s h : Cx} (hs : R.Le (norm s) (R.ofQ (mq S))) (hh : R.Le (norm h) (R.ofQ 1)) (n : Nat) :
    R.Le (norm (bg (s + h) n + -bg s n + -(bgD s n * h))) (R.ofQ (mq (2 * eB S * eN1)) * ((norm h * norm h) * R.ofQ (invSucc n))) := by
  have e : Eqv (bg (s + h) n + -bg s n + -(bgD s n * h))
      (-(Eg s n * (exp (-(ofR (lgap n) * h)) + -(ofR (R.ofQ 1) + -(ofR (lgap n) * h))))) :=
    eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) (neg_respects (Eg_shift s h n))) (eqv_refl _)) (eqv_refl _))
      (brem_alg _ _ _ _)
  have hw : R.Le (norm (-(ofR (lgap n) * h))) (R.ofQ (invSucc n) * norm h) := R.le_of_eqv_of_le (norm_neg _) (kgap_le' h n)
  have hw1 : R.Le (norm (-(ofR (lgap n) * h))) (R.ofQ 1) :=
    R.le_trans hw (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one n)) (norm_nonneg h)) (R.le_trans
      (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)) hh))
  have hr := exp_rem_sharp (-(ofR (lgap n) * h))
  have hex : R.Le (R.exp (norm (-(ofR (lgap n) * h)))) (R.ofQ (mq eN1)) := R.le_trans (R.exp_mono hw1) e_le
  have hI : R.Le (R.ofQ (invSucc n) * R.ofQ (invSucc n)) (R.ofQ (invSucc n)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one n)) (R.ofQ_le (invSucc_nonneg n)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc n))) (e2 := .const (invSucc n)) fun v => by
        show Q.Eqv (1 * invSucc n) (invSucc n); unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring))
  have hww : R.Le (norm (-(ofR (lgap n) * h)) * norm (-(ofR (lgap n) * h))) ((norm h * norm h) * R.ofQ (invSucc n)) :=
    R.le_trans (rmul_le2 hw hw (R.mul_nonneg (R.ofQ_le (invSucc_nonneg n)) (norm_nonneg h)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm h, R.ofQ (invSucc n)] (e1 := .mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0)))
        (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qringc))
        (R.mul_le_mul_left' (R.mul_self_nonneg _) hI))
  have hr2 := R.le_trans hr (rmul_le2 hww hex (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (invSucc_nonneg n))) (R.exp_nonneg _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects e) (norm_neg _))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (Eg_le hs n) hr2 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h * norm h * R.ofQ (invSucc n)] (e1 := .mul (.const (mq (2 * eB S))) (.mul (.var 0) (.const (mq eN1))))
    (e2 := .mul (.const (mq (2 * eB S * eN1))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- `‖b(s+h) − b(s)‖ ≤ K‖h‖/(n+1)` for `‖h‖ ≤ 1`. -/
theorem bg_diff {S : Nat} {s h : Cx} (hs : R.Le (norm s) (R.ofQ (mq S))) (hh : R.Le (norm h) (R.ofQ 1)) (n : Nat) :
    R.Le (norm (bg (s + h) n + -bg s n)) (R.ofQ (mq (2 * eB S * ((Cbd 1 + 2) * 1 + 1))) * (norm h * R.ofQ (invSucc n))) := by
  have e : Eqv (bg (s + h) n + -bg s n) (Eg s n * ((ofR (lgap n) * h) * phi (ofR (lgap n) * h))) :=
    eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects (Eg_shift s h n))) (eqv_refl _))
      (eqv_trans (bgdiff_alg _ _) (mul_respects (eqv_refl _) (eqv_symm (phi_identity _))))
  have hw : R.Le (norm (ofR (lgap n) * h)) (R.ofQ (invSucc n) * norm h) := kgap_le' h n
  have hw1 : R.Le (norm (ofR (lgap n) * h)) (R.ofQ (mq 1)) :=
    R.le_trans hw (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one n)) (norm_nonneg h)) (R.le_trans
      (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
      (R.le_trans hh (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))))
  have h1 := R.le_trans (norm_mul_le (ofR (lgap n) * h) (phi (ofR (lgap n) * h))) (rmul_le2 hw (norm_phi_le hw1)
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg n)) (norm_nonneg h)) (norm_nonneg _))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (Eg_le hs n) h1
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h] (e1 := .mul (.const (mq (2 * eB S))) (.mul (.mul (.const (invSucc n)) (.var 0)) (.const (mq ((Cbd 1 + 2) * 1 + 1)))))
    (e2 := .mul (.const (mq (2 * eB S * ((Cbd 1 + 2) * 1 + 1)))) (.mul (.var 0) (.const (invSucc n)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-! ## The remainder of `Δₙ` -/

theorem prodrem_alg (a a1 g b b1 bd h : Cx) :
    Eqv (a1 * b1 + -(a * b) + -((g * b + a * bd) * h))
      ((a1 + -a + -(g * h)) * b1 + (a * (b1 + -b + -(bd * h)) + (g * h) * (b1 + -b))) :=
  ⟨RE.eqv [a.re, a.im, a1.re, a1.im, g.re, g.im, b.re, b.im, b1.re, b1.im, bd.re, bd.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))) (.neg (.add
      (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))) (.neg (.add (.mul (.add (.add
      (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.add (.mul (.var 0) (.var 10))
      (.neg (.mul (.var 1) (.var 11))))) (.var 12)) (.neg (.mul (.add (.add (.mul (.var 4) (.var
      7)) (.mul (.var 5) (.var 6))) (.add (.mul (.var 0) (.var 11)) (.mul (.var 1) (.var 10))))
      (.var 13)))))))
    (e2 := (.add (.add (.mul (.add (.add (.var 2) (.neg (.var 0))) (.neg (.add (.mul (.var 4)
      (.var 12)) (.neg (.mul (.var 5) (.var 13)))))) (.var 8)) (.neg (.mul (.add (.add (.var 3)
      (.neg (.var 1))) (.neg (.add (.mul (.var 4) (.var 13)) (.mul (.var 5) (.var 12))))) (.var
      9)))) (.add (.add (.mul (.var 0) (.add (.add (.var 8) (.neg (.var 6))) (.neg (.add (.mul
      (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))) (.neg (.mul (.var 1) (.add (.add
      (.var 9) (.neg (.var 7))) (.neg (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var
      12)))))))) (.add (.mul (.add (.mul (.var 4) (.var 12)) (.neg (.mul (.var 5) (.var 13))))
      (.add (.var 8) (.neg (.var 6)))) (.neg (.mul (.add (.mul (.var 4) (.var 13)) (.mul (.var 5)
      (.var 12))) (.add (.var 9) (.neg (.var 7)))))))))
    fun v => by qringc,
  RE.eqv [a.re, a.im, a1.re, a1.im, g.re, g.im, b.re, b.im, b1.re, b1.im, bd.re, bd.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))) (.neg (.add (.mul
      (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))) (.neg (.add (.mul (.add (.add (.mul (.var 4)
      (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.add (.mul (.var 0) (.var 10)) (.neg (.mul (.var
      1) (.var 11))))) (.var 13)) (.mul (.add (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var
      6))) (.add (.mul (.var 0) (.var 11)) (.mul (.var 1) (.var 10)))) (.var 12))))))
    (e2 := (.add (.add (.mul (.add (.add (.var 2) (.neg (.var 0))) (.neg (.add (.mul (.var 4)
      (.var 12)) (.neg (.mul (.var 5) (.var 13)))))) (.var 9)) (.mul (.add (.add (.var 3) (.neg
      (.var 1))) (.neg (.add (.mul (.var 4) (.var 13)) (.mul (.var 5) (.var 12))))) (.var 8)))
      (.add (.add (.mul (.var 0) (.add (.add (.var 9) (.neg (.var 7))) (.neg (.add (.mul (.var 10)
      (.var 13)) (.mul (.var 11) (.var 12)))))) (.mul (.var 1) (.add (.add (.var 8) (.neg (.var
      6))) (.neg (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))))))) (.add
      (.mul (.add (.mul (.var 4) (.var 12)) (.neg (.mul (.var 5) (.var 13)))) (.add (.var 9) (.neg
      (.var 7)))) (.mul (.add (.mul (.var 4) (.var 13)) (.mul (.var 5) (.var 12))) (.add (.var 8)
      (.neg (.var 6))))))))
    fun v => by qringc⟩

theorem le_mulX {t X : R} (ht : R.Le (R.ofQ 0) t) (hX : R.Le (R.ofQ 1) X) : R.Le t (t * X) :=
  R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)) (R.mul_le_mul_left' ht hX)

abbrev KS (S : Nat) : Nat := S * ((Cbd S + 2) * S + 1)
abbrev KE (S : Nat) : Nat := 2 * eB S * eN1
abbrev KD (S : Nat) : Nat := 2 * eB S * ((Cbd 1 + 2) * 1 + 1)
/-- The constant of `Cx.delT_rem`. -/
abbrev dRK (j S : Nat) : Nat := zC0 j * KS S + 2 * KE S + 2 * (8 * j + 8) * KD S

/-- **The second-order remainder of `Δₙ`**, with `Re s` explicit. -/
theorem delT_rem {j S : Nat} {s h : Cx} (hs : R.Le (norm s) (R.ofQ (mq S))) (hsh : R.Le (norm (s + h)) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) (n : Nat) :
    R.Le (norm (delT (s + h) n + -delT s n + -(delD s n * h)))
      (R.ofQ (mq (dRK j S)) * ((norm h * norm h) * (R.exp (-(s.re * R.lnat n)) *
        R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n)))) := by
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
  have hP0 := R.exp_nonneg (-(s.re * R.lnat n))
  have hX1 : R.Le (R.ofQ 1) (R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n)) :=
    R.one_le_exp (R.ofQ_mul_nonneg (invSucc_nonneg _) (R.lnat_nonneg n))
  have hX8 : R.Le (R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)) (R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n)) :=
    R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_anti (by omega))) (R.lnat_nonneg n))
  have hI0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (invSucc_nonneg n)
  have hn0 := norm_nonneg h
  generalize hPd : R.exp (-(s.re * R.lnat n)) = P at hP0
  generalize hXd : R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) = X at hX1 hX8
  generalize hX8d : R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n) = X8 at hX8
  have hX80 : R.Le (R.ofQ 0) X8 := hX8d ▸ R.exp_nonneg _
  -- the pieces
  have hz := zterm_rem_gen (s := s) hh n
  have ha : R.Le (norm (npow s n)) (R.ofQ (mq 2) * P) := hPd ▸ norm_npow_le s n
  have hg : R.Le (norm (gterm s n)) ((R.ofQ (mq (8 * j + 8)) * X8) * (R.ofQ (mq 2) * P)) := hPd ▸ hX8d ▸ gterm_le' j s n
  rw [hPd, hXd] at hz
  have t1 := R.le_trans (norm_mul_le _ _) (rmul_le2 hz (bg_le hsh n) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.mul_self_nonneg _)) (R.mul_nonneg hP0 (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hX1))) (norm_nonneg _))
  have t2 := R.le_trans (norm_mul_le _ _) (rmul_le2 ha (bg_rem hs hh1 n) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hP0) (norm_nonneg _))
  have hgh := R.le_trans (norm_mul_le (gterm s n) h) (R.mul_le_mul_nonneg hg hn0)
  have t3 := R.le_trans (norm_mul_le _ _) (rmul_le2 hgh (bg_diff hs hh1 n) (R.mul_nonneg (R.mul_nonneg
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hX80) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hP0)) hn0) (norm_nonneg _))
  -- each piece to `K (‖h‖² P X I)`
  have u1 : R.Le (R.ofQ (mq (zC0 j)) * (norm h * norm h) * (P * X) * (R.ofQ (mq (KS S)) * R.ofQ (invSucc n)))
      (R.ofQ (mq (zC0 j * KS S)) * ((norm h * norm h) * (P * X * R.ofQ (invSucc n)))) :=
    R.le_of_eqv (RE.eqv [norm h, P, X, R.ofQ (invSucc n)]
      (e1 := .mul (.mul (.mul (.const (mq (zC0 j))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 2))) (.mul (.const (mq (KS S))) (.var 3)))
      (e2 := .mul (.const (mq (zC0 j * KS S))) (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.var 3)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)
  have u2 : R.Le (R.ofQ (mq 2) * P * (R.ofQ (mq (KE S)) * ((norm h * norm h) * R.ofQ (invSucc n))))
      (R.ofQ (mq (2 * KE S)) * ((norm h * norm h) * (P * X * R.ofQ (invSucc n)))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm h, P, R.ofQ (invSucc n)]
      (e1 := .mul (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq (KE S))) (.mul (.mul (.var 0) (.var 0)) (.var 2))))
      (e2 := .mul (.const (mq (2 * KE S))) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)) ?_
    refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.mul_self_nonneg _) ?_)
    refine R.le_trans (le_mulX (R.mul_nonneg hP0 hI0) hX1) (R.le_of_eqv (RE.eqv [P, X, R.ofQ (invSucc n)]
      (e1 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc))
  have u3 : R.Le (R.ofQ (mq (8 * j + 8)) * X8 * (R.ofQ (mq 2) * P) * norm h * (R.ofQ (mq (KD S)) * (norm h * R.ofQ (invSucc n))))
      (R.ofQ (mq (2 * (8 * j + 8) * KD S)) * ((norm h * norm h) * (P * X * R.ofQ (invSucc n)))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm h, P, X8, R.ofQ (invSucc n)]
      (e1 := .mul (.mul (.mul (.mul (.const (mq (8 * j + 8))) (.var 2)) (.mul (.const (mq 2)) (.var 1))) (.var 0))
        (.mul (.const (mq (KD S))) (.mul (.var 0) (.var 3))))
      (e2 := .mul (.const (mq (2 * (8 * j + 8) * KD S))) (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.var 3))))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)) ?_
    exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.mul_self_nonneg _)
      (R.mul_le_mul_nonneg (R.mul_le_mul_left' hP0 hX8) hI0))
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects (add_respects (delT_ab _ _)
    (neg_respects (delT_ab _ _))) (eqv_refl _)) (prodrem_alg _ _ _ _ _ _ _)))) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans t1 u1) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans t2 u2) (R.le_trans t3 u3)))) (R.le_of_eqv ?_))
  exact RE.eqv [(norm h * norm h) * (P * X * R.ofQ (invSucc n))]
    (e1 := .add (.mul (.const (mq (zC0 j * KS S))) (.var 0)) (.add (.mul (.const (mq (2 * KE S))) (.var 0))
      (.mul (.const (mq (2 * (8 * j + 8) * KD S))) (.var 0))))
    (e2 := .mul (.const (mq (dRK j S))) (.var 0)) fun v => by
      simp only [RE.ev, dRK]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- The constant of `Cx.delD_bound`. -/
abbrev dDK (j S : Nat) : Nat := 2 * (8 * j + 8) * KS S + 2 * (2 * eB S)

/-- **The derivative term** `‖Δₙ'(s)‖ ≤ K (n+1)^{−Re s}(n+1)^{1/(2j+1)}/(n+1)`. -/
theorem delD_bound {j S : Nat} {s : Cx} (hs : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (delD s n)) (R.ofQ (mq (dDK j S)) * (R.exp (-(s.re * R.lnat n)) *
      R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n))) := by
  have hP0 := R.exp_nonneg (-(s.re * R.lnat n))
  have hX1 : R.Le (R.ofQ 1) (R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n)) :=
    R.one_le_exp (R.ofQ_mul_nonneg (invSucc_nonneg _) (R.lnat_nonneg n))
  have hX8 : R.Le (R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)) (R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n)) :=
    R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_anti (by omega))) (R.lnat_nonneg n))
  have hI0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (invSucc_nonneg n)
  generalize hPd : R.exp (-(s.re * R.lnat n)) = P at hP0
  generalize hXd : R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) = X at hX1 hX8
  generalize hX8d : R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n) = X8 at hX8
  have hX80 : R.Le (R.ofQ 0) X8 := hX8d ▸ R.exp_nonneg _
  have ha : R.Le (norm (npow s n)) (R.ofQ (mq 2) * P) := hPd ▸ norm_npow_le s n
  have hg : R.Le (norm (gterm s n)) ((R.ofQ (mq (8 * j + 8)) * X8) * (R.ofQ (mq 2) * P)) := hPd ▸ hX8d ▸ gterm_le' j s n
  have hbd : R.Le (norm (bgD s n)) (R.ofQ (invSucc n) * R.ofQ (mq (2 * eB S))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (lgap_nonneg n)))
      (R.lnat_gap_up n)) (Eg_le hs n) hI0 (norm_nonneg _))
  have t1 := R.le_trans (norm_mul_le _ _) (rmul_le2 hg (bg_le hs n) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hX80)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hP0)) (norm_nonneg _))
  have t2 := R.le_trans (norm_mul_le _ _) (rmul_le2 ha hbd (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hP0) (norm_nonneg _))
  have u1 : R.Le (R.ofQ (mq (8 * j + 8)) * X8 * (R.ofQ (mq 2) * P) * (R.ofQ (mq (KS S)) * R.ofQ (invSucc n)))
      (R.ofQ (mq (2 * (8 * j + 8) * KS S)) * (P * X * R.ofQ (invSucc n))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [P, X8, R.ofQ (invSucc n)]
      (e1 := .mul (.mul (.mul (.const (mq (8 * j + 8))) (.var 1)) (.mul (.const (mq 2)) (.var 0))) (.mul (.const (mq (KS S))) (.var 2)))
      (e2 := .mul (.const (mq (2 * (8 * j + 8) * KS S))) (.mul (.mul (.var 0) (.var 1)) (.var 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)) ?_
    exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg (R.mul_le_mul_left' hP0 hX8) hI0)
  have u2 : R.Le (R.ofQ (mq 2) * P * (R.ofQ (invSucc n) * R.ofQ (mq (2 * eB S))))
      (R.ofQ (mq (2 * (2 * eB S))) * (P * X * R.ofQ (invSucc n))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [P, R.ofQ (invSucc n)]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.const (mq (2 * eB S)))))
      (e2 := .mul (.const (mq (2 * (2 * eB S)))) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)) ?_
    refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (le_mulX (R.mul_nonneg hP0 hI0) hX1) (R.le_of_eqv
      (RE.eqv [P, X, R.ofQ (invSucc n)] (e1 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        fun v => by qringc)))
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans t1 u1) (R.le_trans t2 u2)) (R.le_of_eqv ?_))
  exact RE.eqv [P * X * R.ofQ (invSucc n)]
    (e1 := .add (.mul (.const (mq (2 * (8 * j + 8) * KS S))) (.var 0)) (.mul (.const (mq (2 * (2 * eB S)))) (.var 0)))
    (e2 := .mul (.const (mq (dDK j S))) (.var 0)) fun v => by
      simp only [RE.ev, dDK]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

end Cx

end TDLean.Constructive
