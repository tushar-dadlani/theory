/-
  TDLean.Constructive.CxGammaHolo -- **`Γ` is holomorphic**.

  Each unit piece `∫_n^{n+1} e^{su − e^u} du` has derivative `∫ u e^{su − e^u} du`, with the
  second-order remainder `‖e^{(s+h)u} − e^{su} − hu e^{su}‖ ≤ ‖h‖² u² e^{‖h‖|u|} |e^{su}|`.
  On the right `e^{−e^u}` absorbs everything; on the left a margin `‖h‖ ≤ 1/(2j+2)` keeps
  `e^{(Re s − ‖h‖) u}` decaying. Term-by-term differentiation (`Cx.series_hasDeriv`) concludes.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGammaRec
import TDLean.Constructive.CxTermwise
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real estimates -/

/-- **Right decay**: `e^{(σ+p)u − e^u} ≤ (S+4)! (n+1)^{−2}` for `σ ≤ S`, `p ≤ 2`, `u ≥ n`. -/
theorem rexp_right {S n p : Nat} (hp : p ≤ 2) {σ u : R} (hσ : R.Le σ (R.ofQ (mq S)))
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp ((σ + R.ofQ (mq p)) * u + -R.exp u))
      (R.ofQ (mq (fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hq : Q.Le (mq S + mq p + -mq (S + 4)) (-mq 2) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
  have hσ' : R.Le ((σ + R.ofQ (mq p)) + -R.ofQ (mq (S + 4))) (-R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add (R.add_le_add hσ (R.le_refl _)) (R.le_refl _)) (R.le_trans
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (mq S)) (.const (mq p)))
        (.neg (.const (mq (S + 4))))) (e2 := .const (mq S + mq p + -mq (S + 4)))
        fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (RE.eqv []
          (e1 := .const (-mq 2)) (e2 := .neg (.const (mq 2))) fun _ => Q.eqv_refl _))))
  have he : R.Le (((σ + R.ofQ (mq p)) + -R.ofQ (mq (S + 4))) * u) (-(R.ofQ (mq 2) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_nonneg hσ' hu0) (R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .mul (.neg (.const (mq 2))) (.var 0))
      (e2 := .neg (.mul (.const (mq 2)) (.var 0))) fun v => by qring)) (R.neg_le_neg
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.lnat_le_nat n) hu))))
  exact R.le_trans (gexp_bound _ _ (S + 4)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono he) (R.le_of_eqv (two_rpow n))))

/-- The left constant `12 (4j+4)⁴`. -/
abbrev gKL (j : Nat) : Nat := 2 * ((4 * j + 4) * (4 * j + 4)) * (6 * (4 * j + 3 + 1) * (4 * j + 3 + 1))

theorem inv2_eqv (j : Nat) : Q.Eqv (invSucc (2 * j + 1)) (invSucc (4 * j + 3) + invSucc (4 * j + 3)) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

theorem inv4_eqv (j : Nat) : Q.Eqv (mq (4 * j + 4) * invSucc (4 * j + 3)) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **Left decay**: `x² e^{−dx} ≤ 12(4j+4)⁴ (n+1)^{−2}` for `d ≥ 1/(2j+2)`, `x ≥ n`. -/
theorem rexp_left {j n : Nat} {d x : R} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) d)
    (hx : R.Le (R.ofQ (mq n)) x) :
    R.Le (x * x * R.exp (-(d * x)))
      (R.ofQ (mq (gKL j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hx
  have hc0 : Q.Le 0 (invSucc (4 * j + 3)) := invSucc_nonneg _
  generalize hy : R.ofQ (invSucc (4 * j + 3)) * x = y
  have hy0 : R.Le (R.ofQ 0) y := hy ▸ R.mul_nonneg (R.ofQ_le hc0) hx0
  -- `−dx ≤ −(y + y)`
  have h1 : R.Le (-(d * x)) (-(y + y)) := by
    refine R.neg_le_neg (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_nonneg hd hx0))
    rw [← hy]
    exact R.eqv_trans (RE.eqv [x] (e1 := .add (.mul (.const (invSucc (4 * j + 3))) (.var 0))
      (.mul (.const (invSucc (4 * j + 3))) (.var 0)))
      (e2 := .mul (.const (invSucc (4 * j + 3) + invSucc (4 * j + 3))) (.var 0))
      fun v => by qring) (R.mul_respects (R.ofQ_eqv (Q.eqv_symm (inv2_eqv j))) (R.eqv_refl _))
  have hsplit : R.Eqv (R.exp (-(y + y))) (R.exp (-y) * R.exp (-y)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [y] (e1 := .neg (.add (.var 0) (.var 0)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by qring)) (R.exp_add _ _)
  -- `x = (4j+4) y`
  have hxy : R.Eqv x (R.ofQ (mq (4 * j + 4)) * y) := by
    rw [← hy]
    exact R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc) (R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.eqv_symm (inv4_eqv j)))
        (R.eqv_refl _)) (RE.eqv [x] (e1 := .mul (.const (mq (4 * j + 4) * invSucc (4 * j + 3)))
          (.var 0)) (e2 := .mul (.const (mq (4 * j + 4))) (.mul (.const (invSucc (4 * j + 3)))
            (.var 0))) fun v => by qring))
  have he0 := R.exp_nonneg (-y)
  -- `y² e^{−y} ≤ 2`
  have hy2 : R.Le (y * y * R.exp (-y)) (R.ofQ (mq 2)) := by
    have hp := pw_le_fact_exp hy0 2
    refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [y]
      (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by qringc)) hp) he0)
      (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp y, R.exp (-y)]
        (e1 := .mul (.mul (.const (mq (fact 2))) (.var 0)) (.var 1))
        (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by
          simp only [RE.ev]; rw [show fact 2 = 2 from rfl]; generalize v 0 = a; generalize v 1 = b
          unfold Q.Eqv
          simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) (RE.eqv []
          (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by qr2))))
  -- `e^{−y} ≤ e^{−n/(4j+4)}`
  have hyn : R.Le (R.exp (-y)) (R.exp (-R.ofQ (invSucc (4 * j + 3) * mq n))) := by
    refine R.exp_mono (R.neg_le_neg ?_)
    rw [← hy]
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * j + 3) * mq n))
      (e2 := .mul (.const (invSucc (4 * j + 3))) (.const (mq n))) fun _ => Q.eqv_refl _))
      (R.mul_le_mul_left' (R.ofQ_le hc0) hx)
  have hlin := R.le_trans hyn (exp_neg_lin_le (4 * j + 3) n)
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  -- assemble
  refine R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg x) (R.exp_mono h1)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.mul_respects hxy hxy) hsplit)
    (RE.eqv [y, R.exp (-y)] (e1 := .mul (.mul (.mul (.const (mq (4 * j + 4))) (.var 0))
        (.mul (.const (mq (4 * j + 4))) (.var 0))) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.const (mq ((4 * j + 4) * (4 * j + 4))))
        (.mul (.mul (.var 0) (.var 0)) (.var 1))) (.var 1)) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv
          simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hy2)
    he0) (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (ofInt_nonneg _))) hlin) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.mul (.const (mq ((4 * j + 4) * (4 * j + 4)))) (.const (mq 2)))
      (.mul (.const (mq (6 * (4 * j + 3 + 1) * (4 * j + 3 + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (gKL j))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold gKL Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)


/-! ## The pointwise remainder -/

/-- The derivative integrand `u e^{su − e^u}`. -/
abbrev gd (s : Cx) (u : R) : Cx := ofR u * gu s u

theorem shiftH_alg (s h U E : Cx) :
    Eqv ((s + h) * U + -E) ((s * U + -E) + h * U) :=
  ⟨RE.eqv [s.re, s.im, h.re, h.im, U.re, U.im, E.re, E.im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var
      3)) (.var 5)))) (.neg (.var 6))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.var
      6))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
    fun v => by qring,
  RE.eqv [s.re, s.im, h.re, h.im, U.re, U.im, E.re, E.im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3))
      (.var 4))) (.neg (.var 7))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.var 7)))
      (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
    fun v => by qring⟩

theorem remG_alg (G X U h : Cx) :
    Eqv (G * X + -G + -((U * G) * h)) (G * (X + -(ofR (R.ofQ 1) + h * U))) :=
  ⟨RE.eqv [G.re, G.im, X.re, X.im, U.re, U.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var
      0))) (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var
      6)) (.neg (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 7)))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.add (.const 1) (.add (.mul (.var 6) (.var
      4)) (.neg (.mul (.var 7) (.var 5)))))))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.add
      (.const 0) (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4))))))))))
    fun v => by qringc,
  RE.eqv [G.re, G.im, X.re, X.im, U.re, U.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1)))
      (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 7))
      (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 6))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.add (.const 0) (.add (.mul (.var 6) (.var
      5)) (.mul (.var 7) (.var 4))))))) (.mul (.var 1) (.add (.var 2) (.neg (.add (.const 1) (.add
      (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5))))))))))
    fun v => by qringc⟩

theorem rem3_alg (A B C h : Cx) :
    Eqv (A + -B + -(C * h)) ((A + -B) + -(h * C)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, h.re, h.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7)))))))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 6) (.var 4)) (.neg (.mul
      (.var 7) (.var 5)))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, h.re, h.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var
      5) (.var 6))))))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 6) (.var 5)) (.mul (.var
      7) (.var 4))))))
    fun v => by qring⟩

theorem gu_shift (s h : Cx) (u : R) : Eqv (gu (s + h) u) (gu s u * exp (h * ofR u)) :=
  eqv_trans (exp_respects (shiftH_alg _ _ _ _)) (exp_add _ _)

/-- **`‖g_{s+h}(u) − g_s(u) − h u g_s(u)‖ ≤ ‖g_s(u)‖ (‖h‖|u|)² e^{‖h‖|u|}`**. -/
theorem gu_rem_pt (s h : Cx) (u : R) :
    R.Le (norm (gu (s + h) u + -gu s u + -(gd s u * h)))
      ((R.ofQ (mq 2) * R.exp (s.re * u + -R.exp u)) *
        (norm h * R.abs u * (norm h * R.abs u) * R.exp (norm h * R.abs u))) := by
  have hw : R.Le (norm (h * ofR u)) (norm h * R.abs u) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) (R.le_of_eqv (norm_ofR u)))
  have hw0 := norm_nonneg (h * ofR u)
  have hr : R.Le (norm (exp (h * ofR u) + -(ofR (R.ofQ 1) + h * ofR u)))
      (norm h * R.abs u * (norm h * R.abs u) * R.exp (norm h * R.abs u)) :=
    R.le_trans (exp_rem_sharp _) (rmul_le2 (rmul_le2 hw hw (R.le_trans hw0 hw) hw0)
      (R.exp_mono hw) (R.mul_nonneg (R.le_trans hw0 hw) (R.le_trans hw0 hw)) (R.exp_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (gu_shift s h u)
    (eqv_refl _)) (eqv_refl _))) ?_
  refine R.le_of_eqv_of_le (norm_respects (remG_alg _ _ _ _)) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (gu_norm s u) hr (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
      (norm_nonneg _)))

/-- **Right pieces**: the remainder is `≤ 4 (S+4)! ‖h‖² (n+1)^{−2}` for `u ≥ n`, `‖h‖ ≤ 1`. -/
theorem gu_rem_right {S n : Nat} {s h : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ 1)) {u : R} (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (gu (s + h) u + -gu s u + -(gd s u * h)))
      ((norm h * norm h * R.ofQ (mq (4 * fact (S + 4)))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hU0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ha0 := norm_nonneg h
  have hab : R.Eqv (R.abs u) u := R.abs_of_nonneg hU0
  have heU := R.exp_nonneg u
  have hE0 := R.exp_nonneg (s.re * u + -R.exp u)
  have haa := R.mul_self_nonneg (norm h)
  refine R.le_trans (gu_rem_pt s h u) ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects
    (R.mul_respects (R.eqv_refl _) hab) (R.mul_respects (R.eqv_refl _) hab))
    (R.exp_respects (R.mul_respects (R.eqv_refl _) hab)))) ?_
  -- `e^{‖h‖u} ≤ e^u`
  have h2 : R.Le (R.exp (norm h * u)) (R.exp u) :=
    R.exp_mono (R.le_trans (R.mul_le_mul_nonneg hh hU0) (R.le_of_eqv (RE.eqv [u]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)))
  -- `u² ≤ 2 e^u`
  have hUU : R.Le (u * u) (R.ofQ (mq 2) * R.exp u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by qringc))
      (pw_le_fact_exp hU0 2)
  have h3 : R.Le (norm h * u * (norm h * u) * R.exp (norm h * u))
      (norm h * norm h * (R.ofQ (mq 2) * R.exp u) * R.exp u) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (RE.eqv [norm h, u]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring)
      (R.eqv_refl _))) (rmul_le2 (R.mul_le_mul_left' haa hUU) h2 (R.mul_nonneg haa
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) heU)) (R.exp_nonneg _))
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0) h3) ?_
  have e5 : R.Eqv (R.exp u * R.exp u * R.exp (s.re * u + -R.exp u))
      (R.exp ((s.re + R.ofQ (mq 2)) * u + -R.exp u)) :=
    R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [s.re, u, R.exp u]
      (e1 := .add (.mul (.add (.var 0) (.const (mq 2))) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 1) (.var 1)) (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt]
        first | iring | (push_cast; iring))) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _)
          (R.eqv_refl _))))
  have hb := rexp_right (S := S) (n := n) (p := 2) (by omega) (re_le_S hS) hu
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h, R.exp u, R.exp (s.re * u + -R.exp u)]
    (e1 := .mul (.mul (.const (mq 2)) (.var 2)) (.mul (.mul (.mul (.var 0) (.var 0))
      (.mul (.const (mq 2)) (.var 1))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 4)))
      (.mul (.mul (.var 1) (.var 1)) (.var 2))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (R.le_trans (R.le_of_eqv e5) hb)) (R.le_of_eqv ?_)
  exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 4)))
      (.mul (.const (mq (fact (S + 4)))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (4 * fact (S + 4))))) (.var 1))
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize fact (S + 4) = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)


/-- **Left pieces**: the remainder is `≤ 2 K_L ‖h‖² (n+1)^{−2}` for `u ≤ −n`, on
  `Re s ≥ 1/(j+1)` with the margin `‖h‖ ≤ 1/(2j+2)`. -/
theorem gu_rem_left {j n : Nat} {s h : Cx} (hs : ZStrip j s)
    (hh : R.Le (norm h) (R.ofQ (invSucc (2 * j + 1)))) {u : R} (hu : R.Le u (-R.ofQ (mq n))) :
    R.Le (norm (gu (s + h) u + -gu s u + -(gd s u * h)))
      ((norm h * norm h * R.ofQ (mq (2 * gKL j))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx : R.Le (R.ofQ (mq n)) (-u) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq n)) (e2 := .neg (.neg (.const (mq n)))) fun v => by qr2)) (R.neg_le_neg hu)
  have hx0 : R.Le (R.ofQ 0) (-u) := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hx
  have hu0 : R.Le u (R.ofQ 0) := R.le_trans hu (R.le_trans (R.neg_le_neg (R.ofQ_le
    (ofInt_nonneg n))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by qr2)))
  have hab := abs_of_nonpos' hu0
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hσ0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hs
  have hE : R.Le (R.exp (s.re * u + -R.exp u)) (R.exp (-(s.re * -u))) :=
    R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg u)))
      (R.le_of_eqv (RE.eqv [s.re, u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.const 0)))
        (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by qringc)))
  have hd : R.Le (R.ofQ (invSucc (2 * j + 1))) (s.re + -norm h) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
      (e2 := .add (.add (.const (invSucc (2 * j + 1))) (.const (invSucc (2 * j + 1))))
        (.neg (.const (invSucc (2 * j + 1))))) fun v => by qr2))
      (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc (2 * j + 1))) (.const (invSucc (2 * j + 1))))
        (e2 := .const (invSucc j)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast
          iring)) hs) (R.neg_le_neg hh))
  refine R.le_trans (gu_rem_pt s h u) ?_
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects
    (R.mul_respects (R.eqv_refl _) hab) (R.mul_respects (R.eqv_refl _) hab))
    (R.exp_respects (R.mul_respects (R.eqv_refl _) hab)))) ?_
  generalize R.exp (s.re * u + -R.exp u) = E at hE ⊢
  generalize -u = x at hx hx0 hE ⊢
  have hT : R.Le (R.ofQ 0) (norm h * x * (norm h * x) * R.exp (norm h * x)) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_nonneg ha0 hx0) (R.mul_nonneg ha0 hx0)) (R.exp_nonneg _)
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE) hT) ?_
  have ee : R.Eqv (R.exp (-(s.re * x)) * R.exp (norm h * x)) (R.exp (-((s.re + -norm h) * x))) :=
    R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [s.re, norm h, x]
      (e1 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 2))) fun v => by qring))
      (R.exp_add _ _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [norm h, x, R.exp (-(s.re * x)),
      R.exp (norm h * x)]
    (e1 := .mul (.mul (.const (mq 2)) (.var 2)) (.mul (.mul (.mul (.var 0) (.var 1))
      (.mul (.var 0) (.var 1))) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2)))
      (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 3)))) fun v => by qring)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ee)))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (rexp_left hd hx)) (R.le_of_eqv ?_)
  exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2)))
      (.mul (.const (mq (gKL j))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * gKL j)))) (.var 1))
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize gKL j = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)


/-! ## The derivative integrand -/

theorem gd_norm (s : Cx) (u : R) :
    R.Le (norm (gd s u)) (R.abs u * (R.ofQ (mq 2) * R.exp (s.re * u + -R.exp u))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (norm_ofR u))
    (norm_nonneg _)) (R.mul_le_mul_left' (R.abs_nonneg _) (gu_norm s u)))

/-- `‖u e^{su − e^u}‖ ≤ 2 (S+4)! (n+1)^{−2}` for `u ≥ n`. -/
theorem gd_right {S n : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (gd s u)) (R.ofQ (mq (2 * fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hU0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hE0 := R.exp_nonneg (s.re * u + -R.exp u)
  have hue : R.Le u (R.exp u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc)) (R.le_trans (pw_le_fact_exp hU0 1) (R.le_of_eqv (RE.eqv [R.exp u]
        (e1 := .mul (.const (mq (fact 1))) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; rw [show fact 1 = 1 from rfl]; generalize v 0 = a; unfold Q.Eqv
          simp only [mul_num, mul_den, mq, ofInt]; first | iring | (push_cast; iring))))
  refine R.le_trans (gd_norm s u) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg hU0)) hue) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0)) ?_)
  have e5 : R.Eqv (R.exp u * (R.ofQ (mq 2) * R.exp (s.re * u + -R.exp u)))
      (R.ofQ (mq 2) * R.exp ((s.re + R.ofQ (mq 1)) * u + -R.exp u)) :=
    R.eqv_trans (RE.eqv [R.exp u, R.exp (s.re * u + -R.exp u)]
      (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qring)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_respects
        (RE.eqv [s.re, u, R.exp u]
          (e1 := .add (.mul (.add (.var 0) (.const (mq 1))) (.var 1)) (.neg (.var 2)))
          (e2 := .add (.var 1) (.add (.mul (.var 0) (.var 1)) (.neg (.var 2)))) fun v => by
            simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
            unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq,
              ofInt]; first | iring | (push_cast; iring))) (R.exp_add _ _))))
  refine R.le_trans (R.le_of_eqv e5) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (rexp_right (p := 1) (by omega) (re_le_S hS) hu)) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (fact (S + 4)))) (.var 0)))
    (e2 := .mul (.const (mq (2 * fact (S + 4)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize fact (S + 4) = F; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- `x ≤ 1 + x²`. -/
theorem le_one_add_sq (x : R) : R.Le x (R.ofQ 1 + x * x) := by
  have hc : R.Le (R.ofQ 0) ((x + -R.ofQ (invSucc 1)) * (x + -R.ofQ (invSucc 1)) +
      R.ofQ (1 + -(invSucc 1 * invSucc 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by qr2)) (R.add_le_add (R.mul_self_nonneg _) (R.ofQ_le (by
        unfold Q.Le invSucc; decide)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl x) hc) (R.le_of_eqv ?_))
  exact RE.eqv [x] (e1 := .add (.var 0) (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1))))
      (.add (.var 0) (.neg (.const (invSucc 1))))) (.const (1 + -(invSucc 1 * invSucc 1)))))
    (e2 := .add (.const 1) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- The left derivative constant. -/
abbrev gKD (j : Nat) : Nat := 2 * (6 * (j + 1) * (j + 1) + gKL j)

/-- `‖u e^{su − e^u}‖ ≤ K (n+1)^{−2}` for `u ≤ −n` on `Re s ≥ 1/(j+1)`. -/
theorem gd_left {j n : Nat} {s : Cx} (hs : ZStrip j s) {u : R} (hu : R.Le u (-R.ofQ (mq n))) :
    R.Le (norm (gd s u)) (R.ofQ (mq (gKD j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx : R.Le (R.ofQ (mq n)) (-u) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq n)) (e2 := .neg (.neg (.const (mq n)))) fun v => by qr2)) (R.neg_le_neg hu)
  have hx0 : R.Le (R.ofQ 0) (-u) := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hx
  have hu0 : R.Le u (R.ofQ 0) := R.le_trans hu (R.le_trans (R.neg_le_neg (R.ofQ_le
    (ofInt_nonneg n))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by qr2)))
  have hE : R.Le (R.exp (s.re * u + -R.exp u)) (R.exp (-(s.re * -u))) :=
    R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg u)))
      (R.le_of_eqv (RE.eqv [s.re, u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.const 0)))
        (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by qringc)))
  have hd : R.Le (R.ofQ (invSucc (2 * j + 1))) s.re :=
    R.le_trans (R.ofQ_le (invSucc_anti (by omega))) hs
  refine R.le_trans (gd_norm s u) (R.le_of_eqv_of_le (R.mul_respects (abs_of_nonpos' hu0)
    (R.eqv_refl _)) ?_)
  have hE0 := R.exp_nonneg (s.re * u + -R.exp u)
  generalize R.exp (s.re * u + -R.exp u) = E at hE hE0 ⊢
  generalize -u = x at hx hx0 hE ⊢
  have he0 := R.exp_nonneg (-(s.re * x))
  -- `e^{−σx} ≤ e^{−n/(j+1)}`
  have hlin : R.Le (R.exp (-(s.re * x))) (R.ofQ (mq (6 * (j + 1) * (j + 1))) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.le_trans (R.exp_mono (R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc j * mq n)) (e2 := .mul (.const (invSucc j)) (.const (mq n)))
      fun _ => Q.eqv_refl _)) (rmul_le2 hs hx (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hs)
        (R.ofQ_le (ofInt_nonneg _)))))) (exp_neg_lin_le j n)
  have hsq := rexp_left hd hx
  refine R.le_trans (R.mul_le_mul_nonneg (le_one_add_sq x) (R.mul_nonneg
    (R.ofQ_le (ofInt_nonneg _)) hE0)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide))
    (R.mul_self_nonneg x) |> fun h => R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) h)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [x, R.exp (-(s.re * x))]
    (e1 := .mul (.add (.const 1) (.mul (.var 0) (.var 0))) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq 2)) (.add (.var 1) (.mul (.mul (.var 0) (.var 0)) (.var 1))))
    fun v => by qringc)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add hlin
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.exp_respects (R.neg_respects
      (R.eqv_refl _))))) hsq))) (R.le_of_eqv ?_)
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.add (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0))
      (.mul (.const (mq (gKL j))) (.var 0))))
    (e2 := .mul (.const (mq (gKD j))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold gKD; generalize gKL j = F; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul,
        Int.natCast_add]; first | iring | (push_cast; iring)


/-! ## The derivative pieces -/

theorem ofR_uc (a : R) : UC01 (fun τ => ofR (a + R.clampQ 0 1 τ)) (fun k => k) := by
  intro k x y _ _ h
  exact R.le_trans (norm_ofR_sub _ _) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
    [a, R.clampQ 0 1 x, R.clampQ 0 1 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
    (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring))) (R.le_trans
      (R.abs_clampQ_sub _ _ x y) h))

/-- The sup bound of `g_s` on a piece. -/
abbrev gB (s : Cx) (A : Nat) : Nat := 2 * eB (cxM s * A + eB A)

theorem gu_piece_bd (s : Cx) {a : R} {A : Nat}
    (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (mq A))) (τ : R) :
    R.Le (norm (gu s (a + R.clampQ 0 1 τ))) (R.ofQ (mq (gB s A))) :=
  norm_exp_ball (bd_add (bd_mul (norm_le_cxM s) (R.le_of_eqv_of_le (norm_ofR _) (ha τ)))
    (bd_neg (rexp_le_eB (ha τ))))

/-- Uniform continuity of `τ ↦ (a+τ) g_s(a+τ)`. -/
theorem phd_uc (s : Cx) (a : R) {A : Nat}
    (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (mq A))) :
    UCI (fun τ => gd s (a + R.clampQ 0 1 τ)) 1
      (fun k => gB s A * (2 * k + 1 + 1) + Lg (cxM s) A * (A * (2 * k + 1 + 1) + 1)) := by
  have h1 := ofR_uc a
  have h2 : UC01 (fun τ => gu s (a + R.clampQ 0 1 τ)) (fun k => Lg (cxM s) A * (k + 1)) :=
    phi_uc s a ha
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (ofR (a + R.clampQ 0 1 t))) (R.ofQ (mq A)) := fun t _ =>
    R.le_of_eqv_of_le (norm_ofR _) (ha t)
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (gu s (a + R.clampQ 0 1 t))) (R.ofQ (mq (gB s A))) := fun t _ =>
    gu_piece_bd s ha t
  have h := uc_mul h1 h2 b1 b2
  exact h

/-- **`∫_n^{n+1} u e^{su − e^u} du`.** -/
def gRd (s : Cx) (n : Nat) : Cx :=
  intI (fun τ => gd s (R.ofQ (mq n) + R.clampQ 0 1 τ)) (phd_uc s _ (argR_abs n)) q_abs0 q_abs1

/-- **`∫_{−n−1}^{−n} u e^{su − e^u} du`.** -/
def gLd (s : Cx) (n : Nat) : Cx :=
  intI (fun τ => gd s (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ)) (phd_uc s _ (argL_abs n))
    q_abs0 q_abs1

theorem argR_ge (n : Nat) (τ : R) : R.Le (R.ofQ (mq n)) (R.ofQ (mq n) + R.clampQ 0 1 τ) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq n)) (e2 := .add (.const (mq n))
    (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (clamp01_lo τ))

theorem argL_le (n : Nat) (τ : R) :
    R.Le (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ) (-R.ofQ (mq n)) :=
  R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi τ)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.neg (.const (mq (n + 1)))) (.const 1)) (e2 := .neg (.const (mq n)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

theorem two_C_eqv (K : Nat) (x : R) :
    R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq K) * x)) (R.ofQ (mq (2 * K)) * x) :=
  RE.eqv [x] (e1 := .mul (.const (mq 2)) (.mul (.const (mq K)) (.var 0)))
    (e2 := .mul (.const (mq (2 * K))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem gRd_bound {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) :
    DBound (gRd s) (2 * (2 * fact (S + 4))) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (2 * fact (S + 4))) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => gd_right hS (argR_ge n τ))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem gLd_bound {j : Nat} {s : Cx} (hs : ZStrip j s) :
    DBound (gLd s) (2 * gKD j) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (gKD j)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => gd_left hs (argL_le n τ))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

/-! ## The remainder of a piece -/

/-- `‖∫ (g_{s+h} − g_s − h u g_s)‖ ≤ 2C` from the pointwise bound `C`. -/
theorem piece_rem (s h : Cx) (a : R) {A : Nat}
    (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (mq A))) {C : R}
    (hC : R.Le (R.ofQ 0) C)
    (hpt : ∀ τ, R.Le (norm (gu (s + h) (a + R.clampQ 0 1 τ) + -gu s (a + R.clampQ 0 1 τ) +
      -(gd s (a + R.clampQ 0 1 τ) * h))) C) :
    R.Le (norm (intI (fun τ => gu (s + h) (a + R.clampQ 0 1 τ)) (phi_uc (s + h) a ha)
        q_abs0 q_abs1 + -intI (fun τ => gu s (a + R.clampQ 0 1 τ)) (phi_uc s a ha) q_abs0 q_abs1 +
        -(intI (fun τ => gd s (a + R.clampQ 0 1 τ)) (phd_uc s a ha) q_abs0 q_abs1 * h)))
      (R.ofQ (mq 2) * C) := by
  have u1 := phi_uc (s + h) a ha
  have u2 := phi_uc s a ha
  have u3 := phd_uc s a ha
  have n2 := uci_neg u2
  have c3 := uci_cmul h u3
  have n3 := uci_neg c3
  have A12 := uci_add u1 n2
  have T := uci_add A12 n3
  have e1 := intI_add A12 n3 T q_abs0 q_abs1
  have e2 := intI_add u1 n2 A12 q_abs0 q_abs1
  have e3 := intI_neg u2 n2 q_abs0 q_abs1
  have e4 := intI_neg c3 n3 q_abs0 q_abs1
  have e5 := intI_cmul h u3 c3 q_abs0 q_abs1
  have hb := intI_bound_R T q_abs0 q_abs1 hC fun τ _ =>
    R.le_of_eqv_of_le (norm_respects (eqv_symm (rem3_alg _ _ _ _))) (hpt τ)
  refine R.le_of_eqv_of_le (norm_respects (rem3_alg _ _ _ _)) ?_
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2
    (add_respects (eqv_refl _) e3)) (eqv_trans e4 (neg_respects e5)))))) ?_
  exact R.le_trans hb (R.le_of_eqv (R.eqv_trans (q10_eqv _) (R.eqv_refl _)))


/-! ## `Γ` is holomorphic -/

/-- The domain `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`. -/
abbrev GD (j S : Nat) (s : Cx) : Prop := ZStrip j s ∧ R.Le (norm s) (R.ofQ (mq S))

theorem two_C' (K : Nat) (a x : R) :
    R.Eqv (R.ofQ (mq 2) * ((a * a * R.ofQ (mq K)) * x)) ((a * a * R.ofQ (mq (2 * K))) * x) :=
  RE.eqv [a, x] (e1 := .mul (.const (mq 2)) (.mul (.mul (.mul (.var 0) (.var 0))
      (.const (mq K))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * K)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = y; generalize v 1 = z; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem hremR (j S : Nat) : ∀ n s h, GD j S s → GD j S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (gR (s + h) n + -gR s n + -(gRd s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (4 * fact (S + 4))))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := fun n s h hd _ hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (4 * fact (S + 4)))) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  exact R.le_trans (piece_rem s h _ (argR_abs n) hC fun τ => gu_rem_right hd.2
    (R.le_trans hh (R.ofQ_le (invSucc_le_one 0))) (argR_ge n τ)) (R.le_of_eqv (two_C' _ _ _))

theorem hremL (j S : Nat) : ∀ n s h, GD j S s → GD j S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc (2 * j + 1))) →
    R.Le (norm (gL (s + h) n + -gL s n + -(gLd s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * gKL j)))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := fun n s h hd _ hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * gKL j))) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  exact R.le_trans (piece_rem s h _ (argL_abs n) hC fun τ => gu_rem_left hd.1 hh (argL_le n τ))
    (R.le_of_eqv (two_C' _ _ _))

/-- **`Γ'(s) = ∫_ℝ u e^{su − e^u} du`.** -/
def GamD (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  dLim (gRd s) (gRd_bound hS) + dLim (gLd s) (gLd_bound hs)

/-- The derivative modulus of `Γ`. -/
abbrev gω (j S k : Nat) : Nat :=
  2 * (4 * fact (S + 4)) * (0 + 2) * (2 * k + 1 + 1) + 0 +
    (2 * (2 * gKL j) * (0 + 2) * (2 * k + 1 + 1) + (2 * j + 1))

/-- **`Γ` is differentiable** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`, with `Γ' = ∫ u e^{su − e^u} du`
  and an explicit modulus. -/
theorem Gam_hasDeriv (j S : Nat) :
    HasDerivOnD (GD j S) (fun s hs => Gam j S s hs.1 hs.2) (fun s hs => GamD j S s hs.1 hs.2)
      (gω j S) := by
  have hR := series_hasDeriv (D := GD j S) (fun n s => gR s n) (fun n s => gRd s n)
    (fun s hs => gR_bound hs.2) (fun s hs => gRd_bound hs.2) (hremR j S)
  have hL := series_hasDeriv (D := GD j S) (fun n s => gL s n) (fun n s => gLd s n)
    (fun s hs => gL_bound hs.1) (fun s hs => gLd_bound hs.1) (hremL j S)
  have h := addD hR hL
  exact h

theorem dlsub_alg (D L : Cx) : Eqv L (D + -(D + -L)) :=
  ⟨RE.eqv [D.re, L.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      fun v => by qring,
   RE.eqv [D.im, L.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      fun v => by qring⟩

/-- `‖Σ fₙ‖ ≤ K(j+2) + 2`. -/
theorem dLim_bd {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) :
    R.Le (norm (dLim f hf)) (R.ofQ (mq (K * (j + 2) + 2))) := by
  have e := dLim_spec hf 0 (dμ K j 0) (Nat.le_refl _)
  have hs := dsum_le_real' (R.ofQ_le (ofInt_nonneg K)) hf (dμ K j 0)
  refine R.le_of_eqv_of_le (norm_respects (dlsub_alg (dsum f (dμ K j 0)) _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add hs (R.le_of_eqv_of_le (norm_neg _) e))
      (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq K)) (.const (mq (j + 2))))
      (.const (invSucc 0 + invSucc 0))) (e2 := .const (mq (K * (j + 2) + 2))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast
    iring

/-- **`Γ` is holomorphic** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`. -/
theorem Gam_holo (j S : Nat) : HoloOn (GD j S) (fun s hs => Gam j S s hs.1 hs.2) :=
  ⟨_, _, _, _, Gam_hasDeriv j S, fun _ _ => bd_add (dLim_bd _) (dLim_bd _),
    fun _ _ => bd_add (dLim_bd _) (dLim_bd _)⟩

end Cx

end TDLean.Constructive
