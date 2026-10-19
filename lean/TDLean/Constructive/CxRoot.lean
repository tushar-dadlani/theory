/-
  TDLean.Constructive.CxRoot -- **logarithms of all nonzero complex numbers, and exact roots**.

  For `w` apart from `0` (`‖w‖ ≥ 1/(k+1)`), a rational approximation decides a quadrant
  `m = quad w k ∈ {0, 1, 2, 3}` with `Re(i^{−m} w) ≥ 1/(8k+8)` (`Cx.quad_spec`); then
  `glog w = log(i^{−m} w) + i·mπ/2` satisfies `exp (glog w) = w` (`Cx.exp_glog`), and
  `croot w n = exp(glog w / (n+1))` satisfies `croot^(n+1) = w` (`Cx.croot_pow`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.lower_seq (x : R) (N : Nat) : R.Le (R.ofQ (x.seq N) + -R.ofQ (invSucc N)) x := by
  have h := R.abs_sub_seq x N
  have h2 : R.Le (-(x + -R.ofQ (x.seq N))) (R.ofQ (invSucc N)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) h
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h2)) (R.le_of_eqv ?_)
  exact RE.eqv [x, R.ofQ (x.seq N)] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1))))))
    (e2 := .var 0) fun v => by qring

theorem R.upper_seq (x : R) (N : Nat) : R.Le x (R.ofQ (x.seq N) + R.ofQ (invSucc N)) := by
  have h := R.le_trans (R.le_abs_self' _) (R.abs_sub_seq x N)
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) h)
  exact RE.eqv [x, R.ofQ (x.seq N)] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qring

namespace Cx

/-- The quadrant: `0` (`Re w > 0`), `1` (`Im w > 0`), `2` (`Re w < 0`), `3` (`Im w < 0`). -/
def quad (w : Cx) (k : Nat) : Nat :=
  if Q.Le (invSucc (4 * k + 3)) (w.re.seq (8 * k + 7)) then 0
  else if Q.Le (w.re.seq (8 * k + 7)) (-invSucc (4 * k + 3)) then 2
  else if Q.Le (invSucc (4 * k + 3)) (w.im.seq (8 * k + 7)) then 1
  else 3

/-- The rotation `i^{−m}`. -/
def rotC : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | 1 => -I
  | 2 => -ofR (R.ofQ 1)
  | _ => I

/-- The phase `mπ/2`. -/
def phase : Nat → R
  | 0 => R.ofQ 0
  | 1 => R.piHalf
  | 2 => R.pi
  | _ => R.pi + R.piHalf

theorem rot_re0 (w : Cx) : R.Eqv (rotC 0 * w).re w.re :=
  RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun v => by qringc
theorem rot_re1 (w : Cx) : R.Eqv (rotC 1 * w).re w.im :=
  RE.eqv [w.re, w.im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
    (e2 := .var 1) fun v => by qringc
theorem rot_re2 (w : Cx) : R.Eqv (rotC 2 * w).re (-w.re) :=
  RE.eqv [w.re, w.im] (e1 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1))))
    (e2 := .neg (.var 0)) fun v => by qringc
theorem rot_re3 (w : Cx) : R.Eqv (rotC 3 * w).re (-w.im) :=
  RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
    (e2 := .neg (.var 1)) fun v => by qringc

theorem q_e4 (k : Nat) : R.Eqv (R.ofQ (invSucc (4 * k + 3))) (R.ofQ (invSucc (8 * k + 7)) + R.ofQ (invSucc (8 * k + 7))) :=
  RE.eqv [] (e1 := .const (invSucc (4 * k + 3))) (e2 := .add (.const (invSucc (8 * k + 7))) (.const (invSucc (8 * k + 7))))
    fun v => by qrh2

theorem q_e1 (k : Nat) : R.Eqv (R.ofQ (invSucc k)) (R.ofQ (mq 8) * R.ofQ (invSucc (8 * k + 7))) :=
  RE.eqv [] (e1 := .const (invSucc k)) (e2 := .mul (.const (mq 8)) (.const (invSucc (8 * k + 7)))) fun v => by qrh2

theorem e8_pos (k : Nat) (h : R.Le (R.ofQ (invSucc (8 * k + 7))) (R.ofQ 0)) : False := by
  have := R.ofQ_le_reflect h
  unfold Q.Le invSucc at this; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at this
  omega

theorem qnot_le {a b : Q} (h : ¬ Q.Le a b) : Q.Le b a := Int.le_of_lt (Int.not_le.mp h)

/-- **The quadrant is good**: `Re(i^{−m} w) ≥ 1/(8k+8)`. -/
theorem quad_spec {w : Cx} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) (norm w)) :
    R.Le (R.ofQ (invSucc (8 * k + 7))) (rotC (quad w k) * w).re := by
  have hx1 := R.lower_seq w.re (8 * k + 7)
  have hx2 := R.upper_seq w.re (8 * k + 7)
  have hy1 := R.lower_seq w.im (8 * k + 7)
  have hy2 := R.upper_seq w.im (8 * k + 7)
  have h4 := q_e4 k
  have h1 := q_e1 k
  unfold quad
  by_cases hA : Q.Le (invSucc (4 * k + 3)) (w.re.seq (8 * k + 7))
  · rw [if_pos hA]
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re0 w)))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.ofQ_le hA) (R.le_refl _)) hx1)
    refine R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) ?_))
    exact RE.eqv [R.ofQ (invSucc (8 * k + 7))] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 0)))
      (e2 := .var 0) fun v => by qring
  rw [if_neg hA]
  by_cases hB : Q.Le (w.re.seq (8 * k + 7)) (-invSucc (4 * k + 3))
  · rw [if_pos hB]
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re2 w)))
    refine R.le_trans ?_ (R.neg_le_neg (R.le_trans hx2 (R.add_le_add (R.ofQ_le hB) (R.le_refl _))))
    refine R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.neg_respects (R.add_respects (R.ofQ_eqv (Q.eqv_refl _))
      (R.eqv_refl _))) ?_))
    refine R.eqv_trans (R.neg_respects (R.add_respects (RE.eqv [] (e1 := .const (-invSucc (4 * k + 3)))
      (e2 := .neg (.const (invSucc (4 * k + 3)))) fun v => Q.eqv_refl _) (R.eqv_refl _))) ?_
    refine R.eqv_trans (R.neg_respects (R.add_respects (R.neg_respects h4) (R.eqv_refl _))) ?_
    exact RE.eqv [R.ofQ (invSucc (8 * k + 7))] (e1 := .neg (.add (.neg (.add (.var 0) (.var 0))) (.var 0)))
      (e2 := .var 0) fun v => by qring
  rw [if_neg hB]
  by_cases hC : Q.Le (invSucc (4 * k + 3)) (w.im.seq (8 * k + 7))
  · rw [if_pos hC]
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re1 w)))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.ofQ_le hC) (R.le_refl _)) hy1)
    refine R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) ?_))
    exact RE.eqv [R.ofQ (invSucc (8 * k + 7))] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 0)))
      (e2 := .var 0) fun v => by qring
  rw [if_neg hC]
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re3 w)))
  have hqA : R.Le (R.ofQ (w.re.seq (8 * k + 7))) (R.ofQ (invSucc (4 * k + 3))) := R.ofQ_le (qnot_le hA)
  have hqB : R.Le (-R.ofQ (invSucc (4 * k + 3))) (R.ofQ (w.re.seq (8 * k + 7))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc (4 * k + 3))))
      (e2 := .const (-invSucc (4 * k + 3))) fun v => Q.eqv_refl _)) (R.ofQ_le (qnot_le hB))
  have hqC : R.Le (R.ofQ (w.im.seq (8 * k + 7))) (R.ofQ (invSucc (4 * k + 3))) := R.ofQ_le (qnot_le hC)
  have hpos : R.Le (R.ofQ (invSucc (8 * k + 7))) (R.ofQ 0) → False := e8_pos k
  have he0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (8 * k + 7))) := R.ofQ_le (invSucc_nonneg _)
  change R.Le _ (R.abs w.re + R.abs w.im) at hk
  generalize R.ofQ (w.re.seq (8 * k + 7)) = q at hx1 hx2 hqA hqB
  generalize R.ofQ (w.im.seq (8 * k + 7)) = r at hy1 hy2 hqC
  generalize R.ofQ (invSucc (8 * k + 7)) = e at hx1 hx2 hy1 hy2 h4 h1 he0 hpos ⊢
  generalize R.ofQ (invSucc (4 * k + 3)) = E at h4 hqA hqB hqC
  generalize R.ofQ (invSucc k) = ε at hk h1
  generalize w.re = x at hx1 hx2 hk
  generalize w.im = y at hy1 hy2 hk ⊢
  -- `|x| ≤ 3e`, `y ≤ 3e`
  have hx : R.Le (R.abs x) (R.ofQ (mq 3) * e) := by
    refine R.abs_le_of_both (R.le_trans hx2 (R.le_trans (R.add_le_add hqA (R.le_refl _)) (R.le_of_eqv ?_)))
      (R.le_trans (R.neg_le_neg hx1) (R.le_trans (R.le_of_eqv (RE.eqv [q, e]
        (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.neg (.var 0)) (.var 1)) fun v => by qring))
        (R.le_trans (R.add_le_add (R.neg_le_neg hqB) (R.le_refl _)) (R.le_of_eqv ?_))))
    · exact R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) (RE.eqv [e] (e1 := .add (.add (.var 0) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq 3)) (.var 0)) fun v => by qrh2)
    · exact R.eqv_trans (R.add_respects (RE.eqv [E] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring)
        (R.eqv_refl _)) (R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) (RE.eqv [e]
          (e1 := .add (.add (.var 0) (.var 0)) (.var 0)) (e2 := .mul (.const (mq 3)) (.var 0)) fun v => by qrh2))
  have hyu : R.Le y (R.ofQ (mq 3) * e) :=
    R.le_trans hy2 (R.le_trans (R.add_le_add hqC (R.le_refl _)) (R.le_of_eqv (R.eqv_trans (R.add_respects h4
      (R.eqv_refl _)) (RE.eqv [e] (e1 := .add (.add (.var 0) (.var 0)) (.var 0)) (e2 := .mul (.const (mq 3)) (.var 0))
        fun v => by qrh2))))
  have hk' : R.Le (R.ofQ (mq 8) * e) (R.ofQ (mq 3) * e + R.abs y) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm h1)) (R.le_trans hk (R.add_le_add hx (R.le_refl _)))
  refine R.le_cases y (fun hy0 => ?_) (fun hy0 => ?_)
  · have hay : R.Eqv (R.abs y) (-y) := R.eqv_trans (R.eqv_symm (R.abs_neg_eqv y))
      (R.abs_of_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
        (R.neg_le_neg hy0)))
    have h5 : R.Le (R.ofQ (mq 8) * e) (R.ofQ (mq 3) * e + -y) := R.le_trans hk' (R.add_le_add (R.le_refl _) (R.le_of_eqv hay))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add h5 (R.le_refl (-(R.ofQ (mq 3) * e)))) (R.le_of_eqv
      (RE.eqv [e, y] (e1 := .add (.add (.mul (.const (mq 3)) (.var 0)) (.neg (.var 1))) (.neg (.mul (.const (mq 3)) (.var 0))))
        (e2 := .neg (.var 1)) fun v => by qring)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [e] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.le_refl e) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) he0 |> fun h =>
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (mq 4)) (.const 0)) fun v => by qrh2)) h))
        (R.le_of_eqv (RE.eqv [e] (e1 := .add (.var 0) (.mul (.const (mq 4)) (.var 0)))
          (e2 := .add (.mul (.const (mq 8)) (.var 0)) (.neg (.mul (.const (mq 3)) (.var 0)))) fun v => by qrh2)))
  · exfalso
    have hay : R.Eqv (R.abs y) y := R.abs_of_nonneg hy0
    have h6 : R.Le (R.ofQ (mq 8) * e) (R.ofQ (mq 3) * e + R.ofQ (mq 3) * e) :=
      R.le_trans hk' (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv hay) hyu))
    refine hpos (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [e] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc)) (R.add_le_add (R.le_refl e) he0)) (R.le_trans (R.le_of_eqv (RE.eqv [e]
        (e1 := .add (.var 0) (.var 0)) (e2 := .add (.mul (.const (mq 8)) (.var 0)) (.neg (.mul (.const (mq 6)) (.var 0))))
        fun v => by qrh2)) (R.le_trans (R.add_le_add h6 (R.le_refl _)) (R.le_of_eqv (RE.eqv [e]
          (e1 := .add (.add (.mul (.const (mq 3)) (.var 0)) (.mul (.const (mq 3)) (.var 0)))
            (.neg (.mul (.const (mq 6)) (.var 0)))) (e2 := .const 0) fun v => by qrh2)))))

theorem r1_alg : Eqv (I * -I) (ofR (R.ofQ 1)) := ⟨RE.eqv []
      (e1 := (.add (.mul (.const 0) (.neg (.const 0))) (.neg (.mul (.const 1) (.neg (.const 1))))))
      (e2 := (.const 1)) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv []
      (e1 := (.add (.mul (.const 0) (.neg (.const 1))) (.mul (.const 1) (.neg (.const 0)))))
      (e2 := (.const 0)) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩
theorem r0_alg : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1)) (ofR (R.ofQ 1)) := ⟨RE.eqv []
      (e1 := (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := (.const 1)) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv []
      (e1 := (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))))
      (e2 := (.const 0)) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩
theorem rm_alg (E : Cx) : Eqv (E * -ofR (R.ofQ 1)) (ofR (R.ofQ 1) + -(E + ofR (R.ofQ 1))) := ⟨RE.eqv [E.re, E.im]
      (e1 := (.add (.mul (.var 0) (.neg (.const 1))) (.neg (.mul (.var 1) (.neg (.const 0))))))
      (e2 := (.add (.const 1) (.neg (.add (.var 0) (.const 1))))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv [E.re, E.im]
      (e1 := (.add (.mul (.var 0) (.neg (.const 0))) (.mul (.var 1) (.neg (.const 1)))))
      (e2 := (.add (.const 0) (.neg (.add (.var 1) (.const 0))))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩
theorem r10_alg : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 0)) (ofR (R.ofQ 1)) := ⟨RE.eqv []
      (e1 := (.add (.const 1) (.neg (.const 0))))
      (e2 := (.const 1)) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv []
      (e1 := (.add (.const 0) (.neg (.const 0))))
      (e2 := (.const 0)) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩
theorem ri_alg : Eqv (I * I) (-ofR (R.ofQ 1)) := ⟨RE.eqv []
      (e1 := (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 1) (.const 1)))))
      (e2 := (.neg (.const 1))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv []
      (e1 := (.add (.mul (.const 0) (.const 1)) (.mul (.const 1) (.const 0))))
      (e2 := (.neg (.const 0))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩
theorem ra_alg (E F J : Cx) : Eqv ((E * F) * J) (E * (F * J)) := ⟨RE.eqv [E.re, E.im, F.re, F.im, J.re, J.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv [E.re, E.im, F.re, F.im, J.re, J.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩
theorem rw_alg (r w E : Cx) : Eqv ((r * w) * E) (w * (E * r)) := ⟨RE.eqv [r.re, r.im, w.re, w.im, E.re, E.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv [r.re, r.im, w.re, w.im, E.re, E.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩
theorem ph3_alg (a b : R) : Eqv (⟨R.ofQ 0, a + b⟩ : Cx) ((⟨R.ofQ 0, a⟩ : Cx) + ⟨R.ofQ 0, b⟩) := ⟨RE.eqv [a, b]
      (e1 := (.const 0))
      (e2 := (.add (.const 0) (.const 0))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc,
    RE.eqv [a, b]
      (e1 := (.add (.var 0) (.var 1)))
      (e2 := (.add (.var 0) (.var 1))) fun v => by first | exact Q.eqv_refl _ | qr2 | qringc⟩

theorem eI_half : Eqv (exp ⟨R.ofQ 0, R.piHalf⟩) I :=
  eqv_trans (exp_I_mul _) ⟨R.cos_piHalf, R.sin_piHalf⟩

theorem eI_pi_neg1 (h : Eqv (exp ⟨R.ofQ 0, R.pi⟩ + ofR (R.ofQ 1)) (ofR (R.ofQ 0))) :
    Eqv (exp ⟨R.ofQ 0, R.pi⟩ * -ofR (R.ofQ 1)) (ofR (R.ofQ 1)) :=
  eqv_trans (rm_alg _) (eqv_trans (add_respects (eqv_refl _) (neg_respects h)) r10_alg)

/-- **`e^{i mπ/2} · i^{−m} = 1`.** -/
theorem phase_rot : ∀ m : Nat, Eqv (exp ⟨R.ofQ 0, phase m⟩ * rotC m) (ofR (R.ofQ 1))
  | 0 => eqv_trans (mul_respects exp_zero (eqv_refl _)) r0_alg
  | 1 => eqv_trans (mul_respects eI_half (eqv_refl _)) r1_alg
  | 2 => eI_pi_neg1 exp_I_pi_add_one
  | n + 3 => by
    show Eqv (exp ⟨R.ofQ 0, R.pi + R.piHalf⟩ * I) (ofR (R.ofQ 1))
    refine eqv_trans (mul_respects (eqv_trans (exp_respects (ph3_alg _ _)) (exp_add _ _)) (eqv_refl _)) ?_
    refine eqv_trans (ra_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects eI_half
      (eqv_refl _)) ri_alg)) (eI_pi_neg1 exp_I_pi_add_one))

/-- **A logarithm of every `w` apart from `0`.** -/
def glog (w : Cx) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (norm w)) : Cx :=
  Cx.log (rotC (quad w k) * w) (R.posBound_of_ge (8 * k + 7) (quad_spec hk)) + ⟨R.ofQ 0, phase (quad w k)⟩

/-- **`exp (glog w) = w`.** -/
theorem exp_glog (w : Cx) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (norm w)) : Eqv (exp (glog w k hk)) w :=
  eqv_trans (exp_add _ _) (eqv_trans (mul_respects (Cx.exp_log _ _) (eqv_refl _)) (eqv_trans (rw_alg _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (phase_rot _)) (mul_one_eqv _))))

theorem pz_alg (z : Cx) : Eqv (ofR (R.ofQ (mq 0)) * z) (ofR (R.ofQ 0)) := ⟨RE.eqv [z.re, z.im]
      (e1 := (.add (.mul (.const (mq 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.const 0)) fun v => by first | exact Q.eqv_refl _ | qrh2 | qr2,
    RE.eqv [z.re, z.im]
      (e1 := (.add (.mul (.const (mq 0)) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.const 0)) fun v => by first | exact Q.eqv_refl _ | qrh2 | qr2⟩
theorem ps_alg (z : Cx) (m : Nat) : Eqv (ofR (R.ofQ (mq m)) * z + z) (ofR (R.ofQ (mq (m + 1))) * z) := ⟨RE.eqv [z.re, z.im]
      (e1 := (.add (.add (.mul (.const (mq m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)))
      (e2 := (.add (.mul (.const (mq (m + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun v => by first | exact Q.eqv_refl _ | qrh2 | qr2,
    RE.eqv [z.re, z.im]
      (e1 := (.add (.add (.mul (.const (mq m)) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1)))
      (e2 := (.add (.mul (.const (mq (m + 1))) (.var 1)) (.mul (.const 0) (.var 0)))) fun v => by first | exact Q.eqv_refl _ | qrh2 | qr2⟩
theorem pr_alg (g : Cx) (n : Nat) : Eqv (ofR (R.ofQ (mq (n + 1))) * (g * ofR (R.ofQ (invSucc n)))) g := ⟨RE.eqv [g.re, g.im]
      (e1 := (.add (.mul (.const (mq (n + 1))) (.add (.mul (.var 0) (.const (invSucc n))) (.neg (.mul (.var 1) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc n))))))))
      (e2 := (.var 0)) fun v => by first | exact Q.eqv_refl _ | qrh2 | qr2,
    RE.eqv [g.re, g.im]
      (e1 := (.add (.mul (.const (mq (n + 1))) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc n))))) (.mul (.const 0) (.add (.mul (.var 0) (.const (invSucc n))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.var 1)) fun v => by first | exact Q.eqv_refl _ | qrh2 | qr2⟩

/-- **`(e^z)^m = e^{mz}`.** -/
theorem pow_exp (z : Cx) : ∀ m, Eqv (pow (exp z) m) (exp (ofR (R.ofQ (mq m)) * z))
  | 0 => eqv_symm (eqv_trans (exp_respects (pz_alg z)) exp_zero)
  | m + 1 => eqv_trans (mul_respects (pow_exp z m) (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _))
      (exp_respects (ps_alg z m)))

/-- **The `(n+1)`-th root** `exp(glog w/(n+1))`. -/
def croot (w : Cx) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (norm w)) (n : Nat) : Cx :=
  exp (glog w k hk * ofR (R.ofQ (invSucc n)))

/-- **`croot^(n+1) = w`.** -/
theorem croot_pow (w : Cx) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (norm w)) (n : Nat) :
    Eqv (pow (croot w k hk n) (n + 1)) w :=
  eqv_trans (pow_exp _ (n + 1)) (eqv_trans (exp_respects (pr_alg _ n)) (exp_glog w k hk))

/-- `|zᵐ|² = (|z|²)ᵐ`. -/
theorem normSq_pow (z : Cx) : ∀ m, R.Eqv (normSq (pow z m)) (R.pw (normSq z) m)
  | 0 => RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1)
      fun v => by qr2
  | m + 1 => R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_pow z m) (R.eqv_refl _))

end Cx

end TDLean.Constructive
