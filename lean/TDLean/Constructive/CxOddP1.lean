/-
  TDLean.Constructive.CxOddP1 -- **W1351: second-order Taylor bounds for the Gaussian under a shift**
  (Dirichlet L-function layer, odd characters, rung L3a).

  UNCONDITIONAL. Toward twisted Poisson summation for `u e^{−πxu²}` by differentiating the twisted Poisson formula
  in the shift.
  * `Cx.rexp_rem`: `|e^z − 1 − z| ≤ z² e^{|z|}` for real `z`;
  * **`Cx.gl_bd`**: `e^{−as²} e^{Bs} ≤ e^{A C²} e^{−s}` for `s ≥ 0`, `1/(J+1) ≤ a ≤ A`, `C = (J+1)(B+1)`;
  * **`Cx.gauss_rem_R`**: with `g(t) = e^{−at²}`, `|g(t+h) − g(t) − h(−2at)g(t)| ≤ h² K e^{−|t|}` for `|h| ≤ 1`;
  * `Cx.gauss_w_R`: `|t g(t)| ≤ K' e^{−|t|}`;
  * `Cx.dLim_rem`: termwise second-order remainders `≤ c (n+1)^{−2}` sum to `≤ 2c`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin7
import TDLean.Constructive.CxTwP3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `qrz` with `invSucc` unfolded. -/
macro "qrv" : tactic => `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try simp only [add_num, add_den, neg_num,
  neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add,
  show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
  show (1 : Q).den = 1 from rfl]); (try push_cast); (try iring)))

namespace Cx

/-- **`|e^z − 1 − z| ≤ z² e^{|z|}`** for real `z`. -/
theorem rexp_rem (z : R) :
    R.Le (R.abs (R.exp z + -(R.ofQ 1 + z))) (R.abs z * R.abs z * R.exp (R.abs z)) := by
  have h := exp_rem_sharp (ofR z)
  have e : Eqv (exp (ofR z) + -(ofR (R.ofQ 1) + ofR z)) (ofR (R.exp z + -(R.ofQ 1 + z))) :=
    eqv_trans (add_respects (exp_ofR z) (eqv_refl _))
      ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.add (.const 0) (.const 0))))
        (e2 := .const 0) fun v => by qrv⟩
  refine R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) (R.le_of_eqv_of_le (norm_respects (eqv_symm e))
    (R.le_trans h (R.le_of_eqv ?_)))
  exact R.mul_respects (R.mul_respects (norm_ofR z) (norm_ofR z)) (R.exp_respects (norm_ofR z))

/-- `x² ≤ 2eˣ` for `x ≥ 0`. -/
theorem sq_le_2exp {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (x * x) (R.ofQ (mq 2) * R.exp x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.var 0) (.var 0))
    (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by qrv))
    (R.le_trans (pw_le_fact_exp hx 2) (R.le_of_eqv (R.mul_respects (RE.eqv []
      (e1 := .const (mq (fact 2))) (e2 := .const (mq 2)) fun v => by
        simp only [RE.ev, show fact 2 = 2 from rfl]; exact Q.eqv_refl _) (R.eqv_refl _))))

/-! ## Gaussian decay against an exponential -/

/-- **`e^{−as²} e^{Bs} ≤ e^{AC²} e^{−s}`** for `s ≥ 0`, `1/(J+1) ≤ a ≤ A`, `C = (J+1)(B+1)`. -/
theorem gl_bd {a s : R} {A J : Nat} (B : Nat) (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le a (R.ofQ (mq A))) (hs : R.Le (R.ofQ 0) s) :
    R.Le (R.exp (-(a * (s * s))) * R.exp (R.ofQ (mq B) * s))
      (R.ofQ (mq (eB (A * (((J + 1) * (B + 1)) * ((J + 1) * (B + 1)))))) * R.exp (-s)) := by
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg _)) ha0
  generalize hC : (J + 1) * (B + 1) = C
  -- `2Cs − C² ≤ s²`
  have h1 : R.Le (R.ofQ (mq (2 * C)) * s + -R.ofQ (mq (C * C))) (s * s) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .add (.mul (.const (mq (2 * C))) (.var 0))
      (.neg (.const (mq (C * C)))))
      (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.add (.var 0) (.neg (.const (mq C))))
        (.add (.var 0) (.neg (.const (mq C))))))) fun v => by qrv)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_self_nonneg _))) (R.le_of_eqv ?_)
    exact RE.eqv [s * s] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrv
  have h2 : R.Le (a * (R.ofQ (mq (2 * C)) * s) + -(a * R.ofQ (mq (C * C)))) (a * (s * s)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [a, s] (e1 := .add (.mul (.var 0) (.mul (.const (mq (2 * C))) (.var 1)))
      (.neg (.mul (.var 0) (.const (mq (C * C))))))
      (e2 := .mul (.var 0) (.add (.mul (.const (mq (2 * C))) (.var 1)) (.neg (.const (mq (C * C))))))
      fun v => by qrv)) (R.mul_le_mul_left' ha0' h1)
  have hCs : R.Le (R.ofQ 0) (R.ofQ (mq (2 * C)) * s) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hs
  have h3 : R.Le (R.ofQ (mq (2 * (B + 1))) * s) (a * (R.ofQ (mq (2 * C)) * s)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .mul (.const (mq (2 * (B + 1)))) (.var 0))
      (e2 := .mul (.const (invSucc J)) (.mul (.const (mq (2 * C))) (.var 0))) fun v => by
        subst hC; qrv)) (R.mul_le_mul_nonneg ha0 hCs)
  have h4 : R.Le (a * R.ofQ (mq (C * C))) (R.ofQ (mq A) * R.ofQ (mq (C * C))) :=
    R.mul_le_mul_nonneg haA (R.ofQ_le (ofInt_nonneg _))
  -- `−as² + Bs ≤ AC² − s`
  have key : R.Le (-(a * (s * s)) + R.ofQ (mq B) * s) (R.ofQ (mq (A * (C * C))) + -s) := by
    have k1 : R.Le (-(a * (s * s))) (-(R.ofQ (mq (2 * (B + 1))) * s) + R.ofQ (mq A) * R.ofQ (mq (C * C))) :=
      R.le_trans (R.neg_le_neg h2) (R.le_trans (R.le_of_eqv (RE.eqv [a * (R.ofQ (mq (2 * C)) * s),
        a * R.ofQ (mq (C * C))] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.neg (.var 0)) (.var 1)) fun v => by qrv)) (R.add_le_add (R.neg_le_neg h3) h4))
    refine R.le_trans (R.add_le_add k1 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [s]
      (e1 := .add (.add (.neg (.mul (.const (mq (2 * (B + 1)))) (.var 0)))
        (.mul (.const (mq A)) (.const (mq (C * C))))) (.mul (.const (mq B)) (.var 0)))
      (e2 := .add (.add (.const (mq (A * (C * C)))) (.neg (.var 0)))
        (.neg (.mul (.const (mq (B + 1))) (.var 0)))) fun v => by qrv)) ?_)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      hs))) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ (mq (A * (C * C))) + -s] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qrv
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono key)
    (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_nonneg (rexp_le_eB' (R.le_refl _))
      (R.exp_nonneg _))))

/-- `e^{−|t|} ≤ 6 (n+1)^{−2}` for `|t| ≥ n`. -/
theorem expabs_r2 {t : R} {n : Nat} (ht : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (R.exp (-R.abs t)) (R.ofQ (mq 6) * r2 n) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 0 * mq n)) (e2 := .const (mq n)) fun v => by qrv)) ht)))
    (R.le_trans (exp_neg_lin_le 0 n) (R.le_of_eqv (R.mul_respects (RE.eqv []
      (e1 := .const (mq (6 * (0 + 1) * (0 + 1)))) (e2 := .const (mq 6)) fun v => by qrv) (R.eqv_refl _))))

/-! ## The real Gaussian -/

/-- `g(u) = e^{−au²}`. -/
abbrev gRl (a u : R) : R := R.exp (-(a * (u * u)))

theorem gHl_ofR (a u : R) : Eqv (gHl a 0 u) (ofR (gRl a u)) := by
  have e : Eqv (-(ofR a * ((⟨u, R.ofQ 0⟩ : Cx) * ⟨u, R.ofQ 0⟩))) (ofR (-(a * (u * u)))) := ⟨RE.eqv [a, u]
      (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))))
      (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by qrv,
    RE.eqv [a, u]
      (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))))
        (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := .const 0) fun v => by qrv⟩
  exact eqv_trans (exp_respects e) (exp_ofR _)

theorem abs_sqE (t : R) : R.Eqv (R.abs t * R.abs t) (t * t) :=
  R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.le_of_eqv_of_le
    (R.eqv_refl _) (R.mul_self_nonneg t)))

theorem gR_abs (a t : R) : R.Eqv (gRl a t) (gRl a (R.abs t)) :=
  R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (abs_sqE t))))

/-- The constant of the weighted bound. -/
abbrev gwK (A J : Nat) : Nat := eB (A * (((J + 1) * (1 + 1)) * ((J + 1) * (1 + 1))))

/-- **`|t e^{−at²}| ≤ K' e^{−|t|}`**. -/
theorem gauss_w_R {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a) (haA : R.Le a (R.ofQ (mq A)))
    (t : R) : R.Le (R.abs (t * gRl a t)) (R.ofQ (mq (gwK A J)) * R.exp (-R.abs t)) := by
  have hs := R.abs_nonneg t
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
    (R.abs_of_nonneg (R.exp_nonneg _))))) ?_
  refine R.le_trans (R.le_trans (R.mul_le_mul_nonneg (R.le_exp_self hs) (R.exp_nonneg _))
    (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.mul_respects (gR_abs a t) (R.exp_respects
      (RE.eqv [R.abs t] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrv))))))
    (gl_bd 1 ha0 haA hs)

/-- The constant of the remainder bound. -/
abbrev grK (A J : Nat) : Nat :=
  (2 * (A * A) + A) * (eB (A + 1) * eB (A * (((J + 1) * (2 * A + 2 + 1)) * ((J + 1) * (2 * A + 2 + 1)))))

theorem exp_ge1 {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.ofQ 1) (R.exp x) := R.one_le_exp hx

/-- **The second-order remainder of the Gaussian under a shift**:
  `|g(t+h) − g(t) − h(−2at)g(t)| ≤ h² K e^{−|t|}` for `|h| ≤ 1`. -/
theorem gauss_rem_R {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a) (haA : R.Le a (R.ofQ (mq A)))
    (t h : R) (hh : R.Le (R.abs h) (R.ofQ 1)) :
    R.Le (R.abs (gRl a (t + h) + -gRl a t + -(h * (-((a + a) * t) * gRl a t))))
      ((h * h) * (R.ofQ (mq (grK A J)) * R.exp (-R.abs t))) := by
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg _)) ha0
  have hs := R.abs_nonneg t
  have hh0 := R.abs_nonneg h
  have hg0 : R.Le (R.ofQ 0) (gRl a t) := R.exp_nonneg _
  generalize hz : -(a * ((t + t) * h + h * h)) = z
  -- `g(t+h) = g(t) e^z`
  have hsplit : R.Eqv (gRl a (t + h)) (gRl a t * R.exp z) := by
    rw [← hz]
    exact R.eqv_trans (R.exp_respects (RE.eqv [a, t, h]
      (e1 := .neg (.mul (.var 0) (.mul (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2)))))
      (e2 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))
        (.neg (.mul (.var 0) (.add (.mul (.add (.var 1) (.var 1)) (.var 2)) (.mul (.var 2) (.var 2))))))
      fun v => by qrv)) (R.exp_add _ _)
  have hrem : R.Eqv (gRl a (t + h) + -gRl a t + -(h * (-((a + a) * t) * gRl a t)))
      (gRl a t * (R.exp z + -(R.ofQ 1 + z)) + gRl a t * (-(a * (h * h)))) := by
    refine R.eqv_trans (R.add_respects (R.add_respects hsplit (R.eqv_refl _)) (R.eqv_refl _)) ?_
    rw [← hz]
    exact RE.eqv [gRl a t, R.exp (-(a * ((t + t) * h + h * h))), a, t, h]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0)))
        (.neg (.mul (.var 4) (.mul (.neg (.mul (.add (.var 2) (.var 2)) (.var 3))) (.var 0)))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.neg (.add (.const 1)
          (.neg (.mul (.var 2) (.add (.mul (.add (.var 3) (.var 3)) (.var 4)) (.mul (.var 4) (.var 4)))))))))
        (.mul (.var 0) (.neg (.mul (.var 2) (.mul (.var 4) (.var 4)))))) fun v => by qrv
  -- `|z| ≤ A(2s+1)|h|`
  have hhh : R.Le (R.abs h * R.abs h) (R.abs h) :=
    R.le_trans (R.mul_le_mul_left' hh0 hh) (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by qrv))
  have hZ : R.Le (R.abs z) (R.ofQ (mq A) * (R.abs t + R.abs t + R.ofQ 1) * R.abs h) := by
    rw [← hz]
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg ha0') (R.eqv_refl _))))) ?_
    have i1 : R.Le (R.abs ((t + t) * h + h * h)) (R.abs t * R.abs h + R.abs t * R.abs h + R.abs h * R.abs h) :=
      R.le_trans (R.abs_add_le _ _) (R.le_of_eqv_of_le (R.add_respects (R.abs_mul_eqv _ _)
        (R.abs_mul_eqv _ _)) (R.add_le_add (R.mul_le_mul_nonneg (R.le_trans (R.abs_add_le _ _)
          (R.le_refl _)) hh0) (R.le_refl _)) |> fun x => R.le_trans x (R.le_of_eqv (RE.eqv
            [R.abs t, R.abs h] (e1 := .add (.mul (.add (.var 0) (.var 0)) (.var 1)) (.mul (.var 1) (.var 1)))
            (e2 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 1)))
            fun v => by qrv)))
    have i2 : R.Le (R.abs t * R.abs h + R.abs t * R.abs h + R.abs h * R.abs h)
        ((R.abs t + R.abs t + R.ofQ 1) * R.abs h) :=
      R.le_trans (R.add_le_add (R.le_refl _) hhh) (R.le_of_eqv (RE.eqv [R.abs t, R.abs h]
        (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 1))
        (e2 := .mul (.add (.add (.var 0) (.var 0)) (.const 1)) (.var 1)) fun v => by qrv))
    refine R.le_trans (R.mul_le_mul_nonneg haA (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.le_trans i1 i2)) (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))))
  have hz0 := R.abs_nonneg z
  have hW0 : R.Le (R.ofQ 0) (R.abs t + R.abs t + R.ofQ 1) :=
    R.add_nonneg' (R.add_nonneg' hs hs) (R.ofQ_le (by unfold Q.Le; decide))
  have hAW0 : R.Le (R.ofQ 0) (R.ofQ (mq A) * (R.abs t + R.abs t + R.ofQ 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hW0
  generalize hW : R.abs t + R.abs t + R.ofQ 1 = W at hZ hW0 hAW0
  -- `e^{|z|} ≤ e^{AW}`
  have hZ1 : R.Le (R.abs z) (R.ofQ (mq A) * W) :=
    R.le_trans hZ (R.le_trans (R.mul_le_mul_left' hAW0 hh) (R.le_of_eqv (RE.eqv [R.ofQ (mq A) * W]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrv)))
  -- `|z|² e^{|z|} ≤ 2A² e^{(A+1)W} h²`
  have c1 : R.Le (R.abs z * R.abs z * R.exp (R.abs z))
      ((R.ofQ (mq (2 * (A * A))) * R.exp (R.ofQ (mq (A + 1)) * W)) * (h * h)) := by
    have zz : R.Le (R.abs z * R.abs z) (R.ofQ (mq (A * A)) * (W * W) * (h * h)) :=
      R.le_trans (rmul_le2 hZ hZ (R.mul_nonneg hAW0 hh0) hz0) (R.le_of_eqv (R.eqv_trans (RE.eqv
        [W, R.abs h] (e1 := .mul (.mul (.mul (.const (mq A)) (.var 0)) (.var 1))
          (.mul (.mul (.const (mq A)) (.var 0)) (.var 1)))
        (e2 := .mul (.mul (.const (mq (A * A))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
        fun v => by qrv) (R.mul_respects (R.eqv_refl _) (abs_sqE h))))
    have ww := sq_le_2exp hW0
    have hhn := R.mul_self_nonneg h
    refine R.le_trans (rmul_le2 zz (R.exp_mono hZ1) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_self_nonneg _)) hhn) (R.exp_nonneg _)) ?_
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) ww) hhn) (R.exp_nonneg _)) (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [R.exp W, R.exp (R.ofQ (mq A) * W), h * h]
      (e1 := .mul (.mul (.mul (.const (mq (A * A))) (.mul (.const (mq 2)) (.var 0))) (.var 2)) (.var 1))
      (e2 := .mul (.mul (.const (mq (2 * (A * A)))) (.mul (.var 0) (.var 1))) (.var 2)) fun v => by qrv)
      (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
        (R.exp_respects (RE.eqv [W] (e1 := .add (.var 0) (.mul (.const (mq A)) (.var 0)))
          (e2 := .mul (.const (mq (A + 1))) (.var 0)) fun v => by qrv)))) (R.eqv_refl _))
  have hP1 : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (A + 1)) * W)) :=
    exp_ge1 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hW0)
  have c2 : R.Le (R.abs (-(a * (h * h)))) ((R.ofQ (mq A) * R.exp (R.ofQ (mq (A + 1)) * W)) * (h * h)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg (R.mul_nonneg ha0'
      (R.mul_self_nonneg h))))) (R.mul_le_mul_nonneg ?_ (R.mul_self_nonneg h))
    exact R.le_trans haA (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq A))
      (e2 := .mul (.const (mq A)) (.const 1)) fun v => by qrv)) (R.mul_le_mul_left' (R.ofQ_le
        (ofInt_nonneg _)) hP1))
  -- assemble
  refine R.le_trans (R.le_of_eqv (R.abs_respects hrem)) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects
    (R.abs_of_nonneg hg0) (R.eqv_refl _)))) (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg hg0) (R.eqv_refl _))))) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' hg0 (R.le_trans (rexp_rem z) c1))
    (R.mul_le_mul_left' hg0 c2)) ?_
  -- `g(t) e^{(A+1)W} = e^{A+1} e^{−as²} e^{(2A+2)s}`
  have hgP : R.Eqv (gRl a t * R.exp (R.ofQ (mq (A + 1)) * W))
      (R.exp (R.ofQ (mq (A + 1))) * (R.exp (-(a * (R.abs t * R.abs t))) *
        R.exp (R.ofQ (mq (2 * A + 2)) * R.abs t))) := by
    rw [← hW]
    refine R.eqv_trans (R.mul_respects (gR_abs a t) (R.eqv_refl _)) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))))
    exact RE.eqv [a, R.abs t] (e1 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))
        (.mul (.const (mq (A + 1))) (.add (.add (.var 1) (.var 1)) (.const 1))))
      (e2 := .add (.const (mq (A + 1))) (.add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))
        (.mul (.const (mq (2 * A + 2))) (.var 1)))) fun v => by qrv
  have hG := gl_bd (2 * A + 2) ha0 haA hs
  have hGP : R.Le (gRl a t * R.exp (R.ofQ (mq (A + 1)) * W))
      (R.ofQ (mq (eB (A + 1))) * (R.ofQ (mq (eB (A * (((J + 1) * (2 * A + 2 + 1)) *
        ((J + 1) * (2 * A + 2 + 1)))))) * R.exp (-R.abs t))) :=
    R.le_trans (R.le_of_eqv hgP) (rmul_le2 (rexp_le_eB' (R.le_refl _)) hG (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)))
  have hEP0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq (A + 1)) * W)) := R.exp_nonneg _
  refine R.le_trans (R.le_of_eqv (RE.eqv [gRl a t, R.exp (R.ofQ (mq (A + 1)) * W), h * h]
    (e1 := .add (.mul (.var 0) (.mul (.mul (.const (mq (2 * (A * A)))) (.var 1)) (.var 2)))
      (.mul (.var 0) (.mul (.mul (.const (mq A)) (.var 1)) (.var 2))))
    (e2 := .mul (.var 2) (.mul (.const (mq (2 * (A * A) + A))) (.mul (.var 0) (.var 1)))) fun v => by qrv))
    (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg h) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      hGP)) (R.le_of_eqv ?_))
  exact RE.eqv [h * h, R.exp (-R.abs t)]
    (e1 := .mul (.var 0) (.mul (.const (mq (2 * (A * A) + A))) (.mul (.const (mq (eB (A + 1))))
      (.mul (.const (mq (eB (A * (((J + 1) * (2 * A + 2 + 1)) * ((J + 1) * (2 * A + 2 + 1))))))) (.var 1)))))
    (e2 := .mul (.var 0) (.mul (.const (mq (grK A J))) (.var 1))) fun v => by
      simp only [RE.ev]; unfold grK; generalize eB (A + 1) = E1
      generalize eB (A * (((J + 1) * (2 * A + 2 + 1)) * ((J + 1) * (2 * A + 2 + 1)))) = E2
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul, Int.natCast_add]
      push_cast; iring

/-! ## Series of second-order remainders -/

theorem rem3s_alg (A B D : Cx) (h : Cx) :
    Eqv (A + -B + -(h * D)) (A + (-B + -(h * D))) :=
  ⟨RE.eqv [A.re, B.re, (h * D).re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.var 2)))) fun v => by qring,
   RE.eqv [A.im, B.im, (h * D).im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.var 2)))) fun v => by qring⟩

/-- **Termwise second-order remainders sum**: `‖Σ f¹ₙ − Σ f⁰ₙ − h Σ dₙ‖ ≤ 2c` when every
  `‖f¹ₙ − f⁰ₙ − h dₙ‖ ≤ c (n+1)^{−2}`. -/
theorem dLim_rem {f1 f0 d : Nat → Cx} {K1 K0 Kd : Nat} (h1 : DBound f1 K1 0) (h0 : DBound f0 K0 0)
    (hd : DBound d Kd 0) (h : Cx) {c : R} (hc : R.Le (R.ofQ 0) c)
    (hpt : ∀ n, R.Le (norm (f1 n + -f0 n + -(h * d n))) (c * r2 n)) :
    R.Le (norm (dLim f1 h1 + -dLim f0 h0 + -(h * dLim d hd))) (c * R.ofQ (mq (0 + 2))) := by
  have hn0 := DBound_neg h0
  have hhd := DBound_cmul h hd
  have hnhd := DBound_neg hhd
  have hs := DBound_add hn0 hnhd
  have hT := DBound_add h1 hs
  have e1 := dLim_add h1 hs hT
  have e2 := dLim_add hn0 hnhd hs
  have e3 := dLim_neg h0 hn0
  have e4 := dLim_neg hhd hnhd
  have e5 := dLim_cmul h hd hhd
  have E : Eqv (dLim f1 h1 + -dLim f0 h0 + -(h * dLim d hd)) (dLim _ hT) :=
    eqv_trans (rem3s_alg _ _ _ _) (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) (eqv_trans e2
      (add_respects e3 (eqv_trans e4 (neg_respects e5)))))))
  refine R.le_of_eqv_of_le (norm_respects E) (dLim_norm_real hT hc fun n => ?_)
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (rem3s_alg _ _ _ _))) (hpt n)

end Cx

end TDLean.Constructive
