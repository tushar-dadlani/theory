/-
  TDLean.Constructive.CxXiChain -- **the chain from `Re s = 3` to the critical line**: the two axis
  directions (left, `−1`; up the line, `i/2`) have `|z·ηᵐ| = |η|ᵐ|z|` (`Cx.axis_dirL`, `Cx.axis_dirU`);
  starting from `|ξ(3 + it_c)| ≥ 1/(KRt T + 1)`, ten steps of `Cx.xi_step` to the left carry a lower
  bound to within `1/4` of `w₀ = 1/4 + it_c/2` (`Cx.chPt`, `Cx.chain_inv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiStep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Axis directions -/

theorem norm_pow_scale {w : Cx} {c : Q} (hw : ∀ z, R.Eqv (norm (z * w)) (R.ofQ c * norm z)) :
    ∀ m z, R.Eqv (norm (z * pow w m)) (R.ofQ (qpw c m) * norm z)
  | 0, z => R.eqv_trans (norm_respects (mul_one_eqv z)) (RE.eqv [norm z] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by qr2)
  | m + 1, z => by
    refine R.eqv_trans (norm_respects (eqv_symm (mul_assoc z (pow w m) w))) (R.eqv_trans (hw _)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (norm_pow_scale hw m z)) ?_))
    exact RE.eqv [norm z] (e1 := .mul (.const c) (.mul (.const (qpw c m)) (.var 0)))
      (e2 := .mul (.const (qpw c m * c)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize qpw c m = a; generalize v 0 = y; unfold Q.Eqv
        simp only [mul_num, mul_den]; push_cast; iring

theorem norm_mul_ofR' (z : Cx) (r : R) : R.Eqv (norm (z * ofR r)) (R.abs r * norm z) :=
  R.eqv_trans (norm_respects (mul_comm' _ _)) (norm_ofR_mul _ _)

/-- `i`. -/
abbrev iU : Cx := ⟨R.ofQ 0, R.ofQ 1⟩

theorem norm_mul_iU (z : Cx) : R.Eqv (norm (z * iU)) (norm z) := by
  show R.Eqv (R.abs (z.re * R.ofQ 0 + -(z.im * R.ofQ 1)) + R.abs (z.re * R.ofQ 1 + z.im * R.ofQ 0))
    (R.abs z.re + R.abs z.im)
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqv [z.re, z.im]
    (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (e2 := .neg (.var 1)) fun v => by qringc))
    (R.abs_neg_eqv _)) (R.abs_respects (RE.eqv [z.re, z.im]
      (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (e2 := .var 0) fun v => by qringc)))
    (RE.eqv [R.abs z.im, R.abs z.re] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring)

/-- Leftwards: `−1`. -/
abbrev dirL : Cx := -ofR (R.ofQ 1)
/-- Up the line: `i/2` (one unit of `t` moves `w = 1/4 + it/2` by `i/2`). -/
abbrev dirU : Cx := ofR (R.ofQ (invSucc 1)) * iU

theorem norm_dirL : R.Eqv (norm dirL) (R.ofQ (invSucc 0)) :=
  R.eqv_trans (norm_neg _) (R.eqv_trans norm_ofR_one (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide)))

theorem norm_dirU : R.Eqv (norm dirU) (R.ofQ (invSucc 1)) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.eqv_trans (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))
    (norm_mul_iU (ofR (R.ofQ 1)) |> fun h => R.eqv_trans (norm_respects (eqv_symm (one_mul_eqv iU)))
      (R.eqv_trans (norm_respects (mul_comm' _ _)) (R.eqv_trans h norm_ofR_one))))
    (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 1)) (e2 := .const (invSucc 1)) fun v => by qrh2))

theorem axis_dirL (z : Cx) (h : Q) (m : Nat) (h0 : Q.Le 0 h) :
    R.Le (norm z * R.ofQ (qpw (h * invSucc 0) m)) (norm (z * pow (ofR (R.ofQ h) * dirL) m)) := by
  have hw : ∀ z, R.Eqv (norm (z * (ofR (R.ofQ h) * dirL))) (R.ofQ (h * invSucc 0) * norm z) := fun z => by
    have e : Eqv (ofR (R.ofQ h) * dirL) (ofR (-R.ofQ h)) :=
      ⟨RE.eqv [] (e1 := .add (.mul (.const h) (.neg (.const 1))) (.neg (.mul (.const 0) (.neg (.const 0)))))
          (e2 := .neg (.const h)) fun v => by qr2,
       RE.eqv [] (e1 := .add (.mul (.const h) (.neg (.const 0))) (.mul (.const 0) (.neg (.const 1))))
          (e2 := .const 0) fun v => by qr2⟩
    refine R.eqv_trans (norm_respects (mul_respects (eqv_refl z) e)) (R.eqv_trans (norm_mul_ofR' _ _)
      (R.mul_respects (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_of_nonneg (R.ofQ_le h0))
        (R.ofQ_eqv (by unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring)))) (R.eqv_refl _)))
  exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (norm_pow_scale hw m z)))

theorem axis_dirU (z : Cx) (h : Q) (m : Nat) (h0 : Q.Le 0 h) :
    R.Le (norm z * R.ofQ (qpw (h * invSucc 1) m)) (norm (z * pow (ofR (R.ofQ h) * dirU) m)) := by
  have hw : ∀ z, R.Eqv (norm (z * (ofR (R.ofQ h) * dirU))) (R.ofQ (h * invSucc 1) * norm z) := fun z => by
    have e : Eqv (ofR (R.ofQ h) * dirU) (ofR (R.ofQ (h * invSucc 1)) * iU) :=
      eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (⟨RE.eqv [] (e1 := .add (.mul (.const h) (.const (invSucc 1)))
          (.neg (.mul (.const 0) (.const 0)))) (e2 := .const (h * invSucc 1)) fun v => by qrh2,
        RE.eqv [] (e1 := .add (.mul (.const h) (.const 0)) (.mul (.const 0) (.const (invSucc 1)))) (e2 := .const 0)
          fun v => by qrh2⟩) (eqv_refl _))
    have hq : Q.Le 0 (h * invSucc 1) := Q.mul_nonneg h0 (invSucc_nonneg 1)
    refine R.eqv_trans (norm_respects (mul_respects (eqv_refl z) e)) ?_
    refine R.eqv_trans (norm_respects (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans
      (mul_respects (mul_comm' _ _) (eqv_refl _)) (mul_assoc _ _ _)))) ?_
    exact R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hq)) (norm_mul_iU z))
  exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (norm_pow_scale hw m z)))

/-! ## The chain -/

/-- The `j`-th centre: `w₀ + (10 − j)/8`, `w₀ = 1/4 + it_c/2`. -/
abbrev zc (tc : Q) (j : Nat) : Cx := wLine (R.ofQ tc) + ofR (R.ofQ (mq (10 - j) * invSucc 7))

theorem zc_ball {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) (j : Nat) : Ball (T + 3) (zc tc j) := by
  have h1 := wLine_ball hT
  have h2 : R.Le (norm (ofR (R.ofQ (mq (10 - j) * invSucc 7)))) (R.ofQ (mq 2)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _))))) (R.ofQ_le (by
        unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq (T + 1))) (.const (mq 2))) (e2 := .const (mq (T + 3))) fun v => by qr2)))

/-- **The chain**: points and levels. -/
def chPt {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) : Nat → Cx × Nat
  | 0 => (wR (R.ofQ tc), KRt T)
  | j + 1 => (sPt (T + 3) (zc tc j) (zc_ball hT j) (chPt hT j).2 dirL 0 0,
      sLev (T + 3) (zc tc j) (zc_ball hT j) (chPt hT j).2 0 0)

theorem zc_step (tc : Q) {j : Nat} (hj : j < 10) :
    R.Le (norm (zc tc j + -zc tc (j + 1))) (R.ofQ (invSucc 7)) := by
  have e : Eqv (zc tc j + -zc tc (j + 1)) (ofR (R.ofQ (mq (10 - j) * invSucc 7 + -(mq (10 - (j + 1)) * invSucc 7)))) :=
    ⟨RE.eqv [(wLine (R.ofQ tc)).re] (e1 := .add (.add (.var 0) (.const (mq (10 - j) * invSucc 7)))
        (.neg (.add (.var 0) (.const (mq (10 - (j + 1)) * invSucc 7)))))
        (e2 := .const (mq (10 - j) * invSucc 7 + -(mq (10 - (j + 1)) * invSucc 7))) fun v => by
          simp only [RE.ev]; generalize mq (10 - j) * invSucc 7 = a; generalize mq (10 - (j + 1)) * invSucc 7 = b
          generalize v 0 = y; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring,
     RE.eqv [(wLine (R.ofQ tc)).im] (e1 := .add (.add (.var 0) (.const 0)) (.neg (.add (.var 0) (.const 0))))
        (e2 := .const 0) fun v => by qrh2⟩
  have hq : Q.Eqv (mq (10 - j) * invSucc 7 + -(mq (10 - (j + 1)) * invSucc 7)) (invSucc 7) := by
    have : 10 - j = (10 - (j + 1)) + 1 := by omega
    rw [this]; generalize 10 - (j + 1) = d
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
  exact R.le_of_eqv (R.eqv_trans (norm_respects e) (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_respects
    (R.ofQ_eqv hq)) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 7))))))

theorem two_eighths : Q.Eqv (invSucc 7 + invSucc 7) (invSucc 3) := by unfold Q.Eqv invSucc; decide

theorem tri_le {a b c : Cx} {x y : Q} (h1 : R.Le (norm (a + -b)) (R.ofQ x)) (h2 : R.Le (norm (b + -c)) (R.ofQ y)) :
    R.Le (norm (a + -c)) (R.ofQ (x + y)) :=
  R.le_trans (R.le_of_eqv (norm_respects (tri_alg a c b))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

/-- **The chain invariant**: within `1/4` of the `j`-th centre, `|ξ|` bounded below. -/
theorem chain_inv {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) :
    ∀ j, j ≤ 10 → R.Le (norm ((chPt hT j).1 + -zc tc j)) (R.ofQ (invSucc 3)) ∧
      R.Le (R.ofQ (invSucc (chPt hT j).2)) (norm (Xi (chPt hT j).1))
  | 0, _ => by
    refine ⟨?_, xi_right_norm hT⟩
    have e : Eqv (wR (R.ofQ tc) + -zc tc 0) (ofR (R.ofQ 0)) :=
      ⟨RE.eqv [] (e1 := .add (.const (mq 3 * invSucc 1)) (.neg (.add (.const (invSucc 3)) (.const (mq (10 - 0) * invSucc 7)))))
          (e2 := .const 0) fun v => by qrh2,
       RE.eqv [R.ofQ tc] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0))
          (.const 0)))) (e2 := .const 0) fun v => by qrh2⟩
    exact R.le_trans (R.le_of_eqv_of_le (norm_respects e) norm_zero_le') (R.ofQ_le (invSucc_nonneg 3))
  | j + 1, hj => by
    obtain ⟨hp, hK⟩ := chain_inv hT j (by omega)
    obtain ⟨_, hd, hv⟩ := xi_step (T + 3) (zc tc j) (zc_ball hT j) hp hK dirL 0 0 norm_dirL axis_dirL
    exact ⟨R.le_trans (tri_le hd (zc_step tc (by omega))) (R.ofQ_le (Q.le_of_eqv two_eighths)), hv⟩

end Cx

end TDLean.Constructive
