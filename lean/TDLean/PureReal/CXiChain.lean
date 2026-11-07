/-
  TDLean.PureReal.CXiChain -- **H107: the chain of steps from `s = 3 + it` to the critical line, and exact zeros of
  `ζ` on it, with no axioms at all** (the parts of `TDLean.Constructive.CxXiChain`, `CxZetaLineZero` the RH chain uses):
  * the axis directions `−1` and `i/2` scale norms of powers exactly (`C.axis_dirL`, `C.axis_dirU`);
  * eleven centres `z_j = w(t_c) + (10 − j)/8` (`C.zc`) and the chain of points `C.chPt` from `wR(t_c)` by `C.xi_step`,
    each within `1/4` of its centre with `|ξ|` bounded below (**`C.chain_inv`**);
  * `x² ≤ 0 ⇒ x ≤ 0`, `|z|² = 0 ⇒ z = 0` (`C.le_zero_of_sq`, `C.eqv_zero_of_normSq`), `Ξ(t) = 0 ⇒ ζ(1/2 + it) = 0`
    (`C.zeta_of_xi`), and **an exact zero of `ζ` on the line** from a sign change of `Z` when `−Ξ` is locally
    non-vanishing (**`C.zeta_line_zero'`**, the point `C.zZero'`).

  Guards: `TDLean/Audit/PureRealWave147.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiStep

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Axis directions (`CxXiChain`) -/

theorem norm_pow_scale {w : C} {c : Q} (hw : ∀ z, R.Eqv (n1 (z * w)) (R.ofQ c * n1 z)) :
    ∀ m z, R.Eqv (n1 (z * pow w m)) (R.ofQ (qpw c m) * n1 z)
  | 0, z => R.eqv_trans (n1_respects (mul_one_eqv z)) (RE.eqv [n1 z] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by
        show Q.Eqv (v 0) (1 * v 0)
        generalize v 0 = a; pring)
  | m + 1, z => by
    refine R.eqv_trans (n1_respects (eqv_symm (mul_assoc z (pow w m) w))) (R.eqv_trans (hw _)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (norm_pow_scale hw m z)) ?_))
    exact RE.eqv [n1 z] (e1 := .mul (.const c) (.mul (.const (qpw c m)) (.var 0)))
      (e2 := .mul (.const (qpw c m * c)) (.var 0)) fun v => by
        show Q.Eqv (c * (qpw c m * v 0)) (qpw c m * c * v 0)
        generalize qpw c m = a; generalize v 0 = y; pring

theorem norm_mul_ofR' (z : C) (r : R) : R.Eqv (n1 (z * ofR r)) (R.abs r * n1 z) :=
  R.eqv_trans (n1_respects (mul_comm' _ _)) (n1_ofR_mul_eqv _ _)

/-- `i`. -/
abbrev iU : C := ⟨R.ofQ 0, R.ofQ 1⟩

theorem norm_mul_iU (z : C) : R.Eqv (n1 (z * iU)) (n1 z) := by
  show R.Eqv (R.abs (z.re * R.ofQ 0 + -(z.im * R.ofQ 1)) + R.abs (z.re * R.ofQ 1 + z.im * R.ofQ 0))
    (R.abs z.re + R.abs z.im)
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqv [z.re, z.im]
    (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (e2 := .neg (.var 1)) fun v => by
      show Q.Eqv (v 0 * 0 + -(v 1 * 1)) (-v 1)
      generalize v 0 = a; generalize v 1 = b; pring))
    (R.abs_neg_eqv _)) (R.abs_respects (RE.eqv [z.re, z.im]
      (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (e2 := .var 0) fun v => by
        show Q.Eqv (v 0 * 1 + v 1 * 0) (v 0)
        generalize v 0 = a; generalize v 1 = b; pring)))
    (RE.eqv [R.abs z.im, R.abs z.re] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by
      show Q.Eqv (v 0 + v 1) (v 1 + v 0)
      generalize v 0 = a; generalize v 1 = b; pring)

/-- Leftwards: `−1`. -/
abbrev dirL : C := -ofR (R.ofQ 1)
/-- Up the line: `i/2`. -/
abbrev dirU : C := ofR (R.ofQ (invSucc 1)) * iU

theorem norm_dirL : R.Eqv (n1 dirL) (R.ofQ (invSucc 0)) :=
  R.eqv_trans (n1_neg _) (R.eqv_trans n1_ofR_one (R.ofQ_eqv (show Q.Eqv 1 (invSucc 0) by decide)))

theorem norm_dirU : R.Eqv (n1 dirU) (R.ofQ (invSucc 1)) :=
  R.eqv_trans (n1_ofR_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 1)))
    (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 1))) (e2 := .const 1) fun _ =>
      show Q.Eqv (Q.abs 0 + Q.abs 1) 1 by decide))
    (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 1)) (e2 := .const (invSucc 1)) fun _ =>
      show Q.Eqv (invSucc 1 * 1) (invSucc 1) by decide))

theorem axis_dirL (z : C) (h : Q) (m : Nat) (h0 : Q.Le 0 h) :
    R.Le (n1 z * R.ofQ (qpw (h * invSucc 0) m)) (n1 (z * pow (ofR (R.ofQ h) * dirL) m)) := by
  have hw : ∀ z, R.Eqv (n1 (z * (ofR (R.ofQ h) * dirL))) (R.ofQ (h * invSucc 0) * n1 z) := fun z => by
    have e : Eqv (ofR (R.ofQ h) * dirL) (ofR (-R.ofQ h)) :=
      ⟨RE.eqv [] (e1 := .add (.mul (.const h) (.neg (.const 1))) (.neg (.mul (.const 0) (.neg (.const 0)))))
          (e2 := .neg (.const h)) fun _ => show Q.Eqv (h * -1 + -(0 * -0)) (-h) by pring,
       RE.eqv [] (e1 := .add (.mul (.const h) (.neg (.const 0))) (.mul (.const 0) (.neg (.const 1))))
          (e2 := .const 0) fun _ => show Q.Eqv (h * -0 + 0 * -1) 0 by pring⟩
    refine R.eqv_trans (n1_respects (mul_respects (eqv_refl z) e)) (R.eqv_trans (norm_mul_ofR' _ _)
      (R.mul_respects (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_of_nonneg' (R.ofQ_le h0))
        (R.ofQ_eqv (show Q.Eqv h (h * invSucc 0) by pring)))) (R.eqv_refl _)))
  exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (norm_pow_scale hw m z)))

theorem axis_dirU (z : C) (h : Q) (m : Nat) (h0 : Q.Le 0 h) :
    R.Le (n1 z * R.ofQ (qpw (h * invSucc 1) m)) (n1 (z * pow (ofR (R.ofQ h) * dirU) m)) := by
  have hw : ∀ z, R.Eqv (n1 (z * (ofR (R.ofQ h) * dirU))) (R.ofQ (h * invSucc 1) * n1 z) := fun z => by
    have e0 : Eqv (ofR (R.ofQ h) * ofR (R.ofQ (invSucc 1))) (ofR (R.ofQ (h * invSucc 1))) :=
      ⟨RE.eqv [] (e1 := .add (.mul (.const h) (.const (invSucc 1))) (.neg (.mul (.const 0) (.const 0))))
          (e2 := .const (h * invSucc 1)) fun _ => show Q.Eqv (h * invSucc 1 + -(0 * 0)) (h * invSucc 1) by pring,
        RE.eqv [] (e1 := .add (.mul (.const h) (.const 0)) (.mul (.const 0) (.const (invSucc 1)))) (e2 := .const 0)
          fun _ => show Q.Eqv (h * 0 + 0 * invSucc 1) 0 by pring⟩
    have e : Eqv (ofR (R.ofQ h) * dirU) (ofR (R.ofQ (h * invSucc 1)) * iU) :=
      eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects e0 (eqv_refl _))
    have hq : Q.Le 0 (h * invSucc 1) := Q.mul_nonneg h0 (Q.invSucc_nonneg 1)
    refine R.eqv_trans (n1_respects (mul_respects (eqv_refl z) e)) ?_
    refine R.eqv_trans (n1_respects (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans
      (mul_respects (mul_comm' _ _) (eqv_refl _)) (mul_assoc _ _ _)))) ?_
    exact R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le hq)) (norm_mul_iU z))
  exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (norm_pow_scale hw m z)))

/-! ## The chain -/

/-- The `j`-th centre: `w₀ + (10 − j)/8`, `w₀ = 1/4 + it_c/2`. -/
abbrev zc (tc : Q) (j : Nat) : C := wLine (R.ofQ tc) + ofR (R.ofQ (qn (10 - j) * invSucc 7))

theorem zc_ball {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) (j : Nat) : Ball (T + 3) (zc tc j) := by
  have h1 := wLine_ball hT
  have hq : Q.Le (qn (10 - j) * invSucc 7) (qn 2) :=
    Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of (Nat.sub_le 10 j)) (Q.invSucc_nonneg 7) (Q.le_refl _))
      (show Q.Le (qn 10 * invSucc 7) (qn 2) by decide)
  have h2 : R.Le (n1 (ofR (R.ofQ (qn (10 - j) * invSucc 7)))) (R.ofQ (qn 2)) :=
    R.le_trans (n1_ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))) (R.ofQ_le hq)
  exact R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (mq_addR _ _)))

/-- **The chain**: points and levels. -/
def chPt {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) : Nat → C × Nat
  | 0 => (wR (R.ofQ tc), KRt T)
  | j + 1 => (sPt (T + 3) (zc tc j) (zc_ball hT j) (chPt hT j).2 dirL 0 0,
      sLev (T + 3) (zc tc j) (zc_ball hT j) (chPt hT j).2 0 0)

theorem zc_sub (j : Nat) (hj : j < 10) : 10 - j = (10 - (j + 1)) + 1 := by
  have w := TDLean.Factor.Pure.add_sub_of_le' hj
  generalize 10 - (j + 1) = d at w ⊢
  rw [← w]
  have e : j + 1 + d = j + (d + 1) := by nring
  rw [e, add_sub_cancel_left']

theorem zcs_alg (a b y : Q) : Q.Eqv (y + a + -(y + b)) (a + -b) := by pring

theorem zc_step (tc : Q) {j : Nat} (hj : j < 10) :
    R.Le (n1 (zc tc j + -zc tc (j + 1))) (R.ofQ (invSucc 7)) := by
  have e : Eqv (zc tc j + -zc tc (j + 1)) (ofR (R.ofQ (qn (10 - j) * invSucc 7 + -(qn (10 - (j + 1)) * invSucc 7)))) :=
    ⟨RE.eqv [(wLine (R.ofQ tc)).re] (e1 := .add (.add (.var 0) (.const (qn (10 - j) * invSucc 7)))
        (.neg (.add (.var 0) (.const (qn (10 - (j + 1)) * invSucc 7)))))
        (e2 := .const (qn (10 - j) * invSucc 7 + -(qn (10 - (j + 1)) * invSucc 7))) fun v =>
          zcs_alg (qn (10 - j) * invSucc 7) (qn (10 - (j + 1)) * invSucc 7) (v 0),
     RE.eqv [(wLine (R.ofQ tc)).im] (e1 := .add (.add (.var 0) (.const 0)) (.neg (.add (.var 0) (.const 0))))
        (e2 := .const 0) fun v => by
          show Q.Eqv (v 0 + 0 + -(v 0 + 0)) 0
          generalize v 0 = a; pring⟩
  have hq : Q.Eqv (qn (10 - j) * invSucc 7 + -(qn (10 - (j + 1)) * invSucc 7)) (invSucc 7) := by
    rw [zc_sub j hj]; generalize 10 - (j + 1) = d; pring
  exact R.le_of_eqv (R.eqv_trans (n1_respects e) (R.eqv_trans (n1_ofR _) (R.eqv_trans (R.abs_respects
    (R.ofQ_eqv hq)) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 7))))))

theorem two_eighths : Q.Eqv (invSucc 7 + invSucc 7) (invSucc 3) := by decide

theorem tri_le {a b c : C} {x y : Q} (h1 : R.Le (n1 (a + -b)) (R.ofQ x)) (h2 : R.Le (n1 (b + -c)) (R.ofQ y)) :
    R.Le (n1 (a + -c)) (R.ofQ (x + y)) :=
  R.le_trans (R.le_of_eqv (n1_respects (tri_alg a c b))) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

/-- **The chain invariant**: within `1/4` of the `j`-th centre, `|ξ|` bounded below. -/
theorem chain_inv {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) :
    ∀ j, j ≤ 10 → R.Le (n1 ((chPt hT j).1 + -zc tc j)) (R.ofQ (invSucc 3)) ∧
      R.Le (R.ofQ (invSucc (chPt hT j).2)) (n1 (Xi (chPt hT j).1))
  | 0, _ => by
    refine ⟨?_, xi_right_norm hT⟩
    have e : Eqv (wR (R.ofQ tc) + -zc tc 0) (ofR (R.ofQ 0)) :=
      ⟨RE.eqv [] (e1 := .add (.const (qn 3 * invSucc 1)) (.neg (.add (.const (invSucc 3)) (.const (qn (10 - 0) * invSucc 7)))))
          (e2 := .const 0) fun _ => show Q.Eqv (qn 3 * invSucc 1 + -(invSucc 3 + qn (10 - 0) * invSucc 7)) 0 by decide,
       RE.eqv [R.ofQ tc] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0))
          (.const 0)))) (e2 := .const 0) fun v => by
            show Q.Eqv (invSucc 1 * v 0 + -(invSucc 1 * v 0 + 0)) 0
            generalize v 0 = a; pring⟩
    exact R.le_trans (R.le_of_eqv_of_le (n1_respects e) n1_zero_le') (R.ofQ_le (Q.invSucc_nonneg 3))
  | j + 1, hj => by
    obtain ⟨hp, hK⟩ := chain_inv hT j (Nat.le_of_succ_le hj)
    obtain ⟨_, hd, hv⟩ := xi_step (T + 3) (zc tc j) (zc_ball hT j) hp hK dirL 0 0 norm_dirL axis_dirL
    exact ⟨R.le_trans (tri_le hd (zc_step tc hj)) (R.ofQ_le (Q.le_of_eqv two_eighths)), hv⟩

/-! ## Exact zeros on the line (`CxZetaLineZero`) -/

theorem q_half_inv (k : Nat) : Q.Eqv ((qn 2 * invSucc k) * (qn (k + 1) * invSucc 1)) 1 := by pring

theorem q_sq_half (k : Nat) : Q.Eqv (invSucc k * invSucc k * (qn (k + 1) * invSucc 1)) (invSucc (2 * k + 1)) := by pring

/-- **`x² ≤ 0 ⇒ x ≤ 0`**, via `2εx ≤ x² + ε²`. -/
theorem le_zero_of_sq {x : R} (h : R.Le (x * x) (R.ofQ 0)) : R.Le x (R.ofQ 0) := by
  refine R.le_of_le_add_small (c := 1) fun k => ?_
  have s1 := R.mul_self_nonneg (x + -R.ofQ (invSucc k))
  have A : R.Le (R.ofQ (qn 2 * invSucc k) * x) (x * x + R.ofQ (invSucc k * invSucc k)) :=
    R.le_trans (R.le_of_eqv (add_zero_sid _))
      (R.le_trans (R.add_le_add (R.le_refl _) s1) (R.le_of_eqv (RE.eqv [x]
        (e1 := .add (.mul (.const (qn 2 * invSucc k)) (.var 0))
          (.mul (.add (.var 0) (.neg (.const (invSucc k)))) (.add (.var 0) (.neg (.const (invSucc k))))))
        (e2 := .add (.mul (.var 0) (.var 0)) (.const (invSucc k * invSucc k))) fun v => by
          show Q.Eqv (qn 2 * invSucc k * v 0 + (v 0 + -invSucc k) * (v 0 + -invSucc k)) (v 0 * v 0 + invSucc k * invSucc k)
          generalize v 0 = y; pring)))
  have B : R.Le (R.ofQ (qn 2 * invSucc k) * x) (R.ofQ (invSucc k * invSucc k)) :=
    R.le_trans A (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.const (invSucc k * invSucc k))) (e2 := .const (invSucc k * invSucc k))
      fun _ => show Q.Eqv (0 + invSucc k * invSucc k) (invSucc k * invSucc k) by pring)))
  have Cc := R.mul_le_mul_right_r B (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg (k + 1)) (Q.invSucc_nonneg 1)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans Cc (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) ?_))
  · exact RE.eqv [x] (e1 := .var 0) (e2 := .mul (.mul (.const (qn 2 * invSucc k)) (.var 0)) (.const (qn (k + 1) * invSucc 1)))
      fun v => by
        show Q.Eqv (v 0) (qn 2 * invSucc k * v 0 * (qn (k + 1) * invSucc 1))
        generalize v 0 = y; pring
  · exact R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (q_sq_half k)) (Q.le_trans
      (Q.invSucc_anti (le_dbl1 k)) (one_mul_inv k)))) (R.le_of_eqv (RE.eqv []
        (e1 := .const (qn 1 * invSucc k))
        (e2 := .add (.const 0) (.const (qn 1 * invSucc k))) fun _ => show Q.Eqv (qn 1 * invSucc k) (0 + qn 1 * invSucc k) by pring))

/-- **`|z|² = 0 ⇒ z = 0`.** -/
theorem eqv_zero_of_normSq {z : C} (h : R.Eqv (normSq z) (R.ofQ 0)) : Eqv z (ofR (R.ofQ 0)) := by
  have h1 : R.Le (n1 z * n1 z) (R.ofQ 0) :=
    R.le_trans (norm_sq_le_two z) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg 2) (R.le_of_eqv h))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn 2)) (.const 0)) (e2 := .const 0) fun _ =>
        show Q.Eqv (qn 2 * 0) 0 by decide)))
  refine eqv_of_n1_sub (R.le_of_eqv_of_le (n1_respects ?_) (le_zero_of_sq h1))
  exact ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + -0) (v 0)
      generalize v 0 = a; pring,
    RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + -0) (v 0)
      generalize v 0 = a; pring⟩

/-- `Ξ(t) = 0 ⇒ ζ(1/2 + it) = 0`. -/
theorem zeta_of_xi {t : R} (h : R.Eqv (RXi t) (R.ofQ 0)) : Eqv (zLine t) (ofR (R.ofQ 0)) := by
  have e : R.Eqv (normSq (zLine t)) (RXi t * RXi t * (hzc t * hzc t)) :=
    R.eqv_trans (R.eqv_symm (HZ_sq t)) (RE.eqv [RXi t, hzc t]
      (e1 := .mul (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.var 0)) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by
        show Q.Eqv (-v 0 * v 1 * (-v 0 * v 1)) (v 0 * v 0 * (v 1 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring)
  refine eqv_zero_of_normSq (R.eqv_trans e (R.eqv_trans (R.mul_respects (R.mul_respects h h) (R.eqv_refl _))
    (RE.eqv [hzc t] (e1 := .mul (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 0))) (e2 := .const 0)
      fun v => by
        show Q.Eqv (0 * 0 * (v 0 * v 0)) 0
        generalize v 0 = a; pring)))

theorem zInv' {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0))
    (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) : BInv (fun t => -RXi t) a b (a, b) :=
  ⟨hab, R.le_trans (R.neg_le_neg (RXi_nonneg_of hZa)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)),
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide))
      (R.neg_le_neg (RXi_nonpos_of hZb)), Q.le_refl _, Q.le_refl _⟩

theorem eqv0_of_neg {x : R} (h : R.Eqv (-x) (R.ofQ 0)) : R.Eqv x (R.ofQ 0) :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by
      show Q.Eqv (v 0) (-(-v 0))
      generalize v 0 = a; pring)
    (R.eqv_trans (R.neg_respects h) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ =>
      show Q.Eqv (-0) 0 by decide))

/-- The zero for `Z(a) ≤ 0 ≤ Z(b)`. -/
def zZero' {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0))
    (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) (H : LocNZ (fun t => -RXi t) a b) {L : Nat}
    (hL : Q.Le (b + -a) (qn (L + 1))) : R :=
  exactZ (fun t => -RXi t) H (zInv' hab hZa hZb) hL

/-- **A sign change of Hardy's `Z` (`Z(a) ≤ 0 ≤ Z(b)`) with `−Ξ` locally non-vanishing gives an exact zero of `ζ` on
the critical line.** -/
theorem zeta_line_zero' {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(qn T)) a)
    (hTb : Q.Le b (qn T)) (hL : Q.Le (b + -a) (qn (L + 1)))
    (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0)) (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b)))
    (H : LocNZ (fun t => -RXi t) a b) :
    R.Eqv (RXi (zZero' hab hZa hZb H hL)) (R.ofQ 0) ∧ Eqv (zLine (zZero' hab hZa hZb H hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero' hab hZa hZb H hL) ∧ R.Le (zZero' hab hZa hZb H hL) (R.ofQ b) := by
  have hneg : ∀ u v : R, R.Eqv (R.abs (-u + -(-v))) (R.abs (u + -v)) := fun u v =>
    R.eqv_trans (R.abs_respects (RE.eqv [u, v] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by
        show Q.Eqv (-v 0 + -(-v 1)) (-(v 0 + -v 1))
        generalize v 0 = a; generalize v 1 = b; pring)) (R.abs_neg_eqv _)
  obtain ⟨h1, h2, h3⟩ := exact_ivt (fun t => -RXi t) H (zInv' hab hZa hZb) hL hTa hTb (xiω (T + 1))
    (fun k x y hx hy h => R.le_of_eqv_of_le (hneg _ _) (RXi_uc k hx hy h))
  have h1' : R.Eqv (-RXi (zZero' hab hZa hZb H hL)) (R.ofQ 0) := h1
  have hx := eqv0_of_neg h1'
  exact ⟨hx, zeta_of_xi hx, h2, h3⟩

end C

end TDLean.PureReal
