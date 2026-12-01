/-
  TDLean.Millennium.BSD41ZeroCx2 -- **the fold of the real-axis Eichler integral** (`L(E₄₁, 1) = 0`,
  choice-free, part 2).

  For `P(u) = Σ_{m≥0} c(m+1) e^{−λₘ eᵘ}/λₘ` (`PZ41`, `λₘ = e^{Lb m − L}`):
  * `P` has the derivative `P′(u) = −eᵘ Φ(u − L)` on `|u| ≤ A`, termwise (`Cx.series_hasDeriv` with the
    one-term remainder of `CxThetaCx`, for a general `λ ≥ 0`);
  * under the theta transformation `Φ(−u − L) = e^{2u} Φ(u − L)`, `H(u) = P(−u) + P(u)` has derivative `0`,
    hence **`PZ41_fold`**: `P(−u) + P(u) = 2P(0)`;
  * instances: `E₄₁` (`PZ41_fold41`, `L = log 41`) and `32a2` (`L = 0`), and for `32a2` the link to the
    Eichler integral `R` of `BSD41ZeroCx1` on the positive reals (`RZ41_axis_P`), so
    **`RZ41_axis_fricke`**: `R(e^{−u}/√2) + R(eᵘ/√2) = Φ̂` (`PhZ41`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## One term `exp(−λ eᵘ)` for a general `λ ≥ 0` -/

/-- `exp(−λ eᵘ)`. -/
abbrev tmZ41b (lam : R) (u : Cx) : Cx := exp (-(ofR lam) * exp u)

/-- Its derivative `−λ eᵘ exp(−λ eᵘ)`. -/
abbrev tdZ41b (lam : R) (u : Cx) : Cx := (-(ofR lam) * exp u) * tmZ41b lam u

/-- `y = λκ`. -/
abbrev yZ41b (Kk : Nat) (lam : R) : R := lam * R.ofQ (invSucc Kk)

section TermsZ41b
variable {D : Cx → Prop} {Kk X : Nat} (hk : ∀ u, D u → R.Le (R.ofQ (invSucc Kk)) (exp u).re)
  (hX : ∀ u, D u → R.Le (norm (exp u)) (R.ofQ (mq X)))

include hk in
theorem tm_bdZ41b {lam : R} (hl : R.Le (R.ofQ 0) lam) {u : Cx} (hu : D u) :
    R.Le (norm (tmZ41b lam u)) (R.ofQ (mq 2) * R.exp (-(yZ41b Kk lam))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono (R.le_trans
    (R.le_of_eqv (re_negmul _ _)) (R.neg_le_neg (R.mul_le_mul_left' hl (hk u hu))))))

theorem norm_lam_expZ41b {lam : R} (hl : R.Le (R.ofQ 0) lam) (u : Cx) :
    R.Eqv (norm (-(ofR lam) * exp u)) (lam * norm (exp u)) :=
  R.eqv_trans (norm_respects (show Eqv (-(ofR lam) * exp u) (ofR (-lam) * exp u) from
    mul_respects ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩ (eqv_refl _)))
    (R.eqv_trans (norm_ofR_mulE _ _) (R.mul_respects (R.eqv_trans (Constructive.R.abs_neg_eqv _) (R.abs_of_nonneg hl))
      (R.eqv_refl _)))

include hX in
theorem lamexp_bdZ41b {lam : R} (hl : R.Le (R.ofQ 0) lam) {u : Cx} (hu : D u) :
    R.Le (norm (-(ofR lam) * exp u)) (lam * R.ofQ (mq X)) :=
  R.le_trans (R.le_of_eqv (norm_lam_expZ41b hl u)) (R.mul_le_mul_left' hl (hX u hu))

include hk hX in
/-- **The remainder of one term**: `≤ ‖h‖² e^{−y}(6E₁³a² + E₁a)`, `a = λX`. -/
theorem tm_rem1Z41b {lam : R} (hl : R.Le (R.ofQ 0) lam) {u h : Cx} (hu : D u) (huh : D (u + h))
    (hh : R.Le (norm h) (R.ofQ 1)) :
    R.Le (norm (tmZ41b lam (u + h) + -tmZ41b lam u + -(tdZ41b lam u * h)))
      (norm h * norm h * (R.exp (-yZ41b Kk lam) * (R.ofQ (mq (6 * E1 * E1 * E1)) * ((lam * R.ofQ (mq X)) * (lam * R.ofQ (mq X))) +
        R.ofQ (mq E1) * (lam * R.ofQ (mq X))))) := by
  have hn := norm_nonneg h
  have ha0 : R.Le (R.ofQ 0) (lam * R.ofQ (mq X)) := R.mul_nonneg hl (R.ofQ_le (ofInt_nonneg _))
  have hey := R.exp_nonneg (-yZ41b Kk lam)
  have hE1 := one_le_E1R
  have hE10 : R.Le (R.ofQ 0) (R.ofQ (mq E1)) := R.ofQ_le (ofInt_nonneg _)
  have hA := lamexp_bdZ41b hX hl hu
  have hE := tm_bdZ41b hk hl hu
  have hE' := tm_bdZ41b hk hl huh
  refine R.le_cases (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h + -R.ofQ 1) (fun hc => ?_) (fun hc => ?_)
  · have hc' : R.Le (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h) (R.ofQ 1) := le_of_sub_nonpos' hc
    have eA : Eqv (-(ofR lam) * exp (u + h)) ((-(ofR lam) * exp u) + (-(ofR lam) * exp u) * (exp h + -ofR (R.ofQ 1))) :=
      eqv_trans (mul_respects (eqv_refl _) (exp_add u h)) (eqv_trans (bc_assoc _ _ _) (ah_alg _ _))
    have et : Eqv (tmZ41b lam (u + h)) (tmZ41b lam u * exp ((-(ofR lam) * exp u) * (exp h + -ofR (R.ofQ 1)))) :=
      eqv_trans (exp_respects eA) (exp_add _ _)
    have er := eqv_trans (add_respects (add_respects et (eqv_refl _)) (eqv_refl _))
      (rem_alg (tmZ41b lam u) (exp ((-(ofR lam) * exp u) * (exp h + -ofR (R.ofQ 1)))) (-(ofR lam) * exp u) (exp h) h)
    have nX2 : R.Le (norm (exp h + -(ofR (R.ofQ 1) + h))) (R.ofQ (invSucc 1) * (norm h * norm h * R.ofQ (mq E1))) :=
      R.le_trans (exp_rem1 h) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_left' (R.mul_self_nonneg _)
        (exp_le_E1_of hh)))
    have nH1 : R.Le (norm (exp h + -ofR (R.ofQ 1))) (norm h * R.ofQ (mq E1)) :=
      R.le_trans (exp_rem0 h) (R.mul_le_mul_left' hn (exp_le_E1_of hh))
    have nw : R.Le (norm ((-(ofR lam) * exp u) * (exp h + -ofR (R.ofQ 1)))) (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hA nH1 ha0 (norm_nonneg _)) (R.le_of_eqv (RE.eqv
        [lam * R.ofQ (mq X), norm h] (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq E1))))
        (e2 := .mul (.mul (.var 0) (.const (mq E1))) (.var 1)) fun v => by simp only [RE.ev]; qeq)))
    have hb0 : R.Le (R.ofQ 0) (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h) := R.le_trans (norm_nonneg _) nw
    have nX1 := R.le_trans (exp_rem1 ((-(ofR lam) * exp u) * (exp h + -ofR (R.ofQ 1))))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1))
      (rmul_le2 (rmul_le2 nw nw hb0 (norm_nonneg _)) (exp_le_E1_of (R.le_trans nw hc')) (R.mul_nonneg hb0 hb0) (R.exp_nonneg _)))
    refine R.le_trans (R.le_of_eqv (norm_respects er)) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hE
      (R.le_trans (norm_add_le _ _) (R.add_le_add nX1 (R.le_trans (norm_mul_le _ _) (rmul_le2 hA nX2 ha0 (norm_nonneg _)))))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hey) (norm_nonneg _)) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yZ41b Kk lam), lam * R.ofQ (mq X), norm h]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.add (.mul (.const (invSucc 1)) (.mul (.mul (.mul (.mul (.var 1) (.const (mq E1))) (.var 2))
        (.mul (.mul (.var 1) (.const (mq E1))) (.var 2))) (.const (mq E1)))) (.mul (.var 1) (.mul (.const (invSucc 1))
        (.mul (.mul (.var 2) (.var 2)) (.const (mq E1)))))))
      (e2 := .add (.mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.add (.mul (.const (mq (E1 * E1 * E1))) (.mul (.var 1) (.var 1)))
        (.mul (.const (mq E1)) (.var 1))))) (.const 0)) fun v => by simp only [RE.ev]; qeq)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.mul_le_mul_left' hey (R.add_le_add
      (R.mul_le_mul_nonneg (R.ofQ_le (mq_le_of (Nat.mul_le_mul_right E1 (Nat.mul_le_mul_right E1 (Nat.le_mul_of_pos_left E1 (by decide : 0 < 6)))))) (R.mul_self_nonneg _)) (R.le_refl _)))) (R.le_refl _)) ?_
    exact R.le_of_eqv (RE.eqv [norm h * norm h * (R.exp (-yZ41b Kk lam) * (R.ofQ (mq (6 * E1 * E1 * E1)) * ((lam * R.ofQ (mq X)) *
      (lam * R.ofQ (mq X))) + R.ofQ (mq E1) * (lam * R.ofQ (mq X))))] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
      fun v => by simp only [RE.ev]; qeq)
  · have hx1 : R.Le (R.ofQ 1) (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h) := R.le_of_sub_nonneg hc
    have hxx := sq_ge_self hx1
    have h1xx := R.le_trans hx1 hxx
    have hah : R.Le (lam * R.ofQ (mq X) * norm h) (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [lam * R.ofQ (mq X), norm h] (e1 := .mul (.var 0) (.var 1))
        (e2 := .mul (.mul (.var 0) (.const 1)) (.var 1)) fun v => by simp only [RE.ev]; qeq)) ?_
      exact R.mul_le_mul_nonneg (R.mul_le_mul_left' ha0 hE1) hn
    have hdC : R.Le (norm (tdZ41b lam u * h)) ((lam * R.ofQ (mq X)) * (R.ofQ (mq 2) * R.exp (-yZ41b Kk lam)) * norm h) :=
      R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_trans (norm_mul_le _ _) (rmul_le2 hA hE ha0 (norm_nonneg _))) hn)
    have s1 : R.Le (norm (tmZ41b lam (u + h) + -tmZ41b lam u + -(tdZ41b lam u * h)))
        (R.ofQ (mq 2) * R.exp (-yZ41b Kk lam) + R.ofQ (mq 2) * R.exp (-yZ41b Kk lam) +
          (lam * R.ofQ (mq X)) * (R.ofQ (mq 2) * R.exp (-yZ41b Kk lam)) * norm h) :=
      R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add hE' (R.le_of_eqv_of_le
        (norm_neg _) hE))) (R.le_of_eqv_of_le (norm_neg _) hdC))
    have s2 : R.Le (R.ofQ (mq 2) * R.exp (-yZ41b Kk lam) + R.ofQ (mq 2) * R.exp (-yZ41b Kk lam) +
          (lam * R.ofQ (mq X)) * (R.ofQ (mq 2) * R.exp (-yZ41b Kk lam)) * norm h)
        (R.exp (-yZ41b Kk lam) * (R.ofQ 4 * ((lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h) *
          (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h)) + R.ofQ 2 * ((lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h) *
          (lam * R.ofQ (mq X) * R.ofQ (mq E1) * norm h)))) := by
      have e : R.Eqv (R.ofQ (mq 2) * R.exp (-yZ41b Kk lam) + R.ofQ (mq 2) * R.exp (-yZ41b Kk lam) +
          (lam * R.ofQ (mq X)) * (R.ofQ (mq 2) * R.exp (-yZ41b Kk lam)) * norm h)
          (R.exp (-yZ41b Kk lam) * (R.ofQ 4 * R.ofQ 1 + R.ofQ 2 * (lam * R.ofQ (mq X) * norm h))) :=
        RE.eqv [R.exp (-yZ41b Kk lam), lam * R.ofQ (mq X), norm h]
          (e1 := .add (.add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0))) (.mul (.mul (.var 1) (.mul (.const (mq 2)) (.var 0))) (.var 2)))
          (e2 := .mul (.var 0) (.add (.mul (.const 4) (.const 1)) (.mul (.const 2) (.mul (.var 1) (.var 2))))) fun v => by simp only [RE.ev]; qeq
      refine R.le_trans (R.le_of_eqv e) (R.mul_le_mul_left' hey (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) h1xx)
        (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans hah hxx))))
    refine R.le_trans s1 (R.le_trans s2 (R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yZ41b Kk lam), lam * R.ofQ (mq X), norm h]
      (e1 := .mul (.var 0) (.add (.mul (.const 4) (.mul (.mul (.mul (.var 1) (.const (mq E1))) (.var 2)) (.mul (.mul (.var 1) (.const (mq E1))) (.var 2))))
        (.mul (.const 2) (.mul (.mul (.mul (.var 1) (.const (mq E1))) (.var 2)) (.mul (.mul (.var 1) (.const (mq E1))) (.var 2))))))
      (e2 := .mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.mul (.const (mq (6 * E1 * E1))) (.mul (.var 1) (.var 1)))))
      fun v => by simp only [RE.ev]; qeq)) ?_))
    refine R.mul_le_mul_left' (R.mul_self_nonneg _) (R.mul_le_mul_left' hey ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [(lam * R.ofQ (mq X)) * (lam * R.ofQ (mq X))] (e1 := .mul (.const (mq (6 * E1 * E1))) (.var 0))
      (e2 := .add (.mul (.const (mq (6 * E1 * E1))) (.var 0)) (.const 0)) fun v => by simp only [RE.ev]; qeq)) (R.add_le_add
        (R.mul_le_mul_nonneg (R.ofQ_le (mq_le_of (Nat.le_mul_of_pos_right _ (by unfold E1; omega)))) (R.mul_self_nonneg _))
        (R.mul_nonneg hE10 ha0))

end TermsZ41b

/-! ## Polynomial times `e^{−y}` -/

theorem lam_eqZ41b (Kk : Nat) (lam : R) : R.Eqv lam (yZ41b Kk lam * R.ofQ (mq (Kk + 1))) :=
  RE.eqv [lam] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (invSucc Kk))) (.const (mq (Kk + 1))))
    fun v => by simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      invSucc]; push_cast; ring

theorem yZ41b_nonneg (Kk : Nat) {lam : R} (hl : R.Le (R.ofQ 0) lam) : R.Le (R.ofQ 0) (yZ41b Kk lam) :=
  R.mul_nonneg hl (R.ofQ_le (invSucc_nonneg _))

/-- `e^{−y} y⁴ ≤ 256`. -/
theorem exp_neg_quartZ41b {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.exp (-y) * (y * y * (y * y))) (R.ofQ 256) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * y) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hy
  have h1 := exp_neg_sq hh
  have hE0 := R.exp_nonneg (-(R.ofQ (invSucc 1) * y))
  have e : R.Eqv (R.exp (-y)) (R.exp (-(R.ofQ (invSucc 1) * y)) * R.exp (-(R.ofQ (invSucc 1) * y))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [y] (e1 := .neg (.var 0)) (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0)))
      (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by simp only [RE.ev]; qeq)) (R.exp_add _ _)
  generalize R.exp (-(R.ofQ (invSucc 1) * y)) = E at h1 hE0 e
  have hA : R.Le (R.ofQ 0) (E * (R.ofQ (invSucc 1) * y * (R.ofQ (invSucc 1) * y))) :=
    R.mul_nonneg hE0 (R.mul_self_nonneg _)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects e (R.eqv_refl _)) (RE.eqv [E, y]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))
    (e2 := .mul (.const 16) (.mul (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const (invSucc 1)) (.var 1))))
      (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const (invSucc 1)) (.var 1)))))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc,
        show (16 : Q).num = 16 from rfl, show (16 : Q).den = 1 from rfl]; push_cast; ring)))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (rmul_le2 h1 h1 (R.ofQ_le (by unfold Q.Le; decide)) hA))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 16) (.mul (.const 4) (.const 4))) (e2 := .const 256) fun v => by
        simp only [RE.ev]; decide)))

theorem pe2Z41b (Kk : Nat) {lam : R} (hl : R.Le (R.ofQ 0) lam) :
    R.Le (R.exp (-yZ41b Kk lam) * (lam * lam)) (R.ofQ (mq (4 * ((Kk + 1) * (Kk + 1))))) := by
  have h := exp_neg_sq (yZ41b_nonneg Kk hl)
  generalize hy : yZ41b Kk lam = y at h
  have el : R.Eqv lam (y * R.ofQ (mq (Kk + 1))) := by rw [← hy]; exact lam_eqZ41b Kk lam
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects el el)) (RE.eqv
    [R.exp (-y), y] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.const (mq (Kk + 1)))) (.mul (.var 1) (.const (mq (Kk + 1))))))
    (e2 := .mul (.const (mq ((Kk + 1) * (Kk + 1)))) (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt];
        push_cast; ring))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq ((Kk + 1) * (Kk + 1)))) (.const 4)) (e2 := .const (mq (4 * ((Kk + 1) * (Kk + 1)))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl,
      show (4 : Q).den = 1 from rfl]; push_cast; ring

theorem pe3Z41b (Kk : Nat) {lam : R} (hl : R.Le (R.ofQ 0) lam) :
    R.Le (R.exp (-yZ41b Kk lam) * (lam * lam * lam)) (R.ofQ (mq (27 * ((Kk + 1) * (Kk + 1) * (Kk + 1))))) := by
  have h := exp_neg_cube (yZ41b_nonneg Kk hl)
  generalize hy : yZ41b Kk lam = y at h
  have el : R.Eqv lam (y * R.ofQ (mq (Kk + 1))) := by rw [← hy]; exact lam_eqZ41b Kk lam
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects el el) el)) (RE.eqv
    [R.exp (-y), y] (e1 := .mul (.var 0) (.mul (.mul (.mul (.var 1) (.const (mq (Kk + 1)))) (.mul (.var 1) (.const (mq (Kk + 1)))))
      (.mul (.var 1) (.const (mq (Kk + 1))))))
    (e2 := .mul (.const (mq ((Kk + 1) * (Kk + 1) * (Kk + 1)))) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt];
        push_cast; ring))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq ((Kk + 1) * (Kk + 1) * (Kk + 1)))) (.const 27))
    (e2 := .const (mq (27 * ((Kk + 1) * (Kk + 1) * (Kk + 1)))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (27 : Q).num = 27 from rfl,
      show (27 : Q).den = 1 from rfl]; push_cast; ring

theorem pe4Z41b (Kk : Nat) {lam : R} (hl : R.Le (R.ofQ 0) lam) :
    R.Le (R.exp (-yZ41b Kk lam) * (lam * lam * (lam * lam)))
      (R.ofQ (mq (256 * ((Kk + 1) * (Kk + 1) * ((Kk + 1) * (Kk + 1)))))) := by
  have h := exp_neg_quartZ41b (yZ41b_nonneg Kk hl)
  generalize hy : yZ41b Kk lam = y at h
  have el : R.Eqv lam (y * R.ofQ (mq (Kk + 1))) := by rw [← hy]; exact lam_eqZ41b Kk lam
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects el el)
    (R.mul_respects el el))) (RE.eqv
    [R.exp (-y), y] (e1 := .mul (.var 0) (.mul (.mul (.mul (.var 1) (.const (mq (Kk + 1)))) (.mul (.var 1) (.const (mq (Kk + 1)))))
      (.mul (.mul (.var 1) (.const (mq (Kk + 1)))) (.mul (.var 1) (.const (mq (Kk + 1)))))))
    (e2 := .mul (.const (mq ((Kk + 1) * (Kk + 1) * ((Kk + 1) * (Kk + 1))))) (.mul (.var 0)
      (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt];
        push_cast; ring))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq ((Kk + 1) * (Kk + 1) * ((Kk + 1) * (Kk + 1))))) (.const 256))
    (e2 := .const (mq (256 * ((Kk + 1) * (Kk + 1) * ((Kk + 1) * (Kk + 1))))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (256 : Q).num = 256 from rfl,
      show (256 : Q).den = 1 from rfl]; push_cast; ring

/-! ## The coefficients `c(m+1)/λₘ` -/

/-- `λₘ = e^{Lb m − L}`. -/
abbrev lamPZ41b (L : R) (m : Nat) : R := R.exp (Lb m + -L)

/-- A bound `e^L ≤ N_L`. -/
abbrev NLZ41b (L : R) : Nat := cxM (ofR (R.exp L))

theorem expL_leZ41b (L : R) : R.Le (R.exp L) (R.ofQ (mq (NLZ41b L))) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))))) (norm_le_cxM _)

theorem m1_le_expLbZ41b (m : Nat) : R.Le (R.ofQ (mq (m + 1))) (R.exp (Lb m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1))) (e2 := .mul (.const 1) (.const (mq (m + 1))))
    fun v => by simp only [RE.ev]; qeq)) (R.le_trans (R.mul_le_mul_nonneg (R.one_le_exp lB_nonneg)
      (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (R.eqv_symm (expLb m))))

theorem expLb_splitZ41b (L : R) (m : Nat) : R.Eqv (R.exp (Lb m)) (R.exp L * lamPZ41b L m) :=
  R.eqv_trans (R.exp_respects (RE.eqv [L, Lb m] (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    fun v => by qrc)) (R.exp_add _ _)

/-- `m + 1 ≤ N_L λₘ`. -/
theorem m1_le_lamZ41b (L : R) (m : Nat) : R.Le (R.ofQ (mq (m + 1))) (R.ofQ (mq (NLZ41b L)) * lamPZ41b L m) :=
  R.le_trans (m1_le_expLbZ41b m) (R.le_trans (R.le_of_eqv (expLb_splitZ41b L m))
    (R.mul_le_mul_nonneg (expL_leZ41b L) (R.exp_nonneg _)))

theorem lamP_nonnegZ41b (L : R) (m : Nat) : R.Le (R.ofQ 0) (lamPZ41b L m) := R.exp_nonneg _

/-- `‖w · c(m+1)‖ ≤ B N_L`. -/
theorem coef_bdZ41b {c : Nat → Int} {B : Nat} (hc : CBd c B) (L : R) (m : Nat) :
    R.Le (norm (wPZ41 L m * ofZ (c (m + 1)))) (R.ofQ (mq (B * NLZ41b L))) := by
  have hw : R.Eqv (norm (wPZ41 L m)) (R.exp (L + -Lb m)) := R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))
  have e1 : R.Eqv (R.exp (L + -Lb m) * R.exp (Lb m)) (R.exp L) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [L, Lb m] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (e2 := .var 0) fun v => by qrc))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv hw) (norm_nonneg _)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (norm_ofZ_le hc m)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (L + -Lb m), R.ofQ (mq (m + 1))] (e1 := .mul (.var 0) (.mul (.const (mq B)) (.var 1)))
    (e2 := .mul (.const (mq B)) (.mul (.var 0) (.var 1))) fun v => by qrc)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _)
    (m1_le_expLbZ41b m)) (R.le_trans (R.le_of_eqv e1) (expL_leZ41b L)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq (NLZ41b L)))) (e2 := .const (mq (B * NLZ41b L))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring

/-- `(m+1)² ≤ N_L² λₘ²`. -/
theorem m1sq_leZ41b (L : R) (m : Nat) :
    R.Le (R.ofQ (mq ((m + 1) * (m + 1)))) (R.ofQ (mq (NLZ41b L * NLZ41b L)) * (lamPZ41b L m * lamPZ41b L m)) := by
  have h := m1_le_lamZ41b L m
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq ((m + 1) * (m + 1))))
    (e2 := .mul (.const (mq (m + 1))) (.const (mq (m + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring))
    (R.le_trans (rmul_le2 h h (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (lamP_nonnegZ41b L m)) (R.ofQ_le (ofInt_nonneg _)))
      (R.le_of_eqv ?_))
  exact RE.eqv [lamPZ41b L m] (e1 := .mul (.mul (.const (mq (NLZ41b L))) (.var 0)) (.mul (.const (mq (NLZ41b L))) (.var 0)))
    (e2 := .mul (.const (mq (NLZ41b L * NLZ41b L))) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; ring

/-- Absorb `(m+1)²`: from `E λₘ² ≤ M`, `E ≤ N_L² M (m+1)^{−2}`. -/
theorem sq_absorbZ41b (L : R) (m : Nat) {E : R} (hE : R.Le (R.ofQ 0) E) {M : Nat}
    (h : R.Le (E * (lamPZ41b L m * lamPZ41b L m)) (R.ofQ (mq M))) :
    R.Le E (R.ofQ (mq (NLZ41b L * NLZ41b L * M)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  refine R.le_trans (div_sq m ?_) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 m))))
  refine R.le_trans (R.mul_le_mul_left' hE (m1sq_leZ41b L m)) (R.le_trans (R.le_of_eqv (RE.eqv
    [E, lamPZ41b L m * lamPZ41b L m] (e1 := .mul (.var 0) (.mul (.const (mq (NLZ41b L * NLZ41b L))) (.var 1)))
    (e2 := .mul (.const (mq (NLZ41b L * NLZ41b L))) (.mul (.var 0) (.var 1))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq (NLZ41b L * NLZ41b L))) (.const (mq M)))
    (e2 := .const (mq (NLZ41b L * NLZ41b L * M))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring

/-! ## The real domain and the series -/

/-- Real points `|u| ≤ A`. -/
abbrev DZ41b (A : Nat) (u : Cx) : Prop := R.Le (R.abs u.re) (R.ofQ (mq A)) ∧ R.Eqv u.im (R.ofQ 0)

theorem DZ41b_resp {A : Nat} {u v : Cx} (h : Eqv u v) (hu : DZ41b A u) : DZ41b A v :=
  ⟨R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm h.1))) hu.1, R.eqv_trans (R.eqv_symm h.2) hu.2⟩

theorem re_leAZ41b {A : Nat} {u : Cx} (hu : DZ41b A u) : R.Le u.re (R.ofQ (mq A)) :=
  R.le_trans (R.le_abs_self' _) hu.1

theorem re_geAZ41b {A : Nat} {u : Cx} (hu : DZ41b A u) : R.Le (-(R.ofQ (mq A))) u.re :=
  R.le_trans (R.neg_le_neg hu.1) (R.neg_abs_le_self' _)

theorem hkZ41b (A : Nat) : ∀ u, DZ41b A u → R.Le (R.ofQ (invSucc (E1 ^ A - 1))) (exp u).re := fun u hu => by
  have hc : R.Eqv (R.cos u.im) (R.ofQ 1) := R.eqv_trans (R.cos_respects hu.2) R.cos_zero
  have h1 : R.Le (R.ofQ (invSucc (E1 ^ A - 1))) (R.exp u.re) :=
    R.le_trans (exp_neg_ge A) (R.exp_mono (re_geAZ41b hu))
  refine R.le_trans h1 (R.le_of_eqv ?_)
  show R.Eqv (R.exp u.re) (R.exp u.re * R.cos u.im)
  exact R.eqv_trans (RE.eqv [R.exp u.re] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by simp only [RE.ev]; qeq)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm hc))

theorem hXZ41b (A : Nat) : ∀ u, DZ41b A u → R.Le (norm (exp u)) (R.ofQ (mq (2 * E1 ^ A))) := fun u hu =>
  R.le_trans (norm_exp_le2 u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono (re_leAZ41b hu)) (R.le_trans (exp_le_E1 A) (R.le_of_eqv (R.eqv_symm (mq_pow _ A))))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq (E1 ^ A)))) (e2 := .const (mq (2 * E1 ^ A)))
      fun v => by simp only [RE.ev]; qeq)))

/-- The terms `w c(m+1) exp(−λₘ eᵘ)` at complex `u`. -/
abbrev fZ41b (c : Nat → Int) (L : R) (m : Nat) (u : Cx) : Cx := (wPZ41 L m * ofZ (c (m + 1))) * tmZ41b (lamPZ41b L m) u

/-- Their derivatives. -/
abbrev fdZ41b (c : Nat → Int) (L : R) (m : Nat) (u : Cx) : Cx := (wPZ41 L m * ofZ (c (m + 1))) * tdZ41b (lamPZ41b L m) u

section SerZ41b
variable {c : Nat → Int} {B : Nat} (hc : CBd c B) (L : R) (A : Nat)

/-- The constants (with `Kk = E1^A − 1`, `X = 2E1^A`). -/
abbrev K0Z41b (B : Nat) (L : R) (A : Nat) : Nat :=
  NLZ41b L * NLZ41b L * (2 * (B * NLZ41b L) * (4 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1))))
abbrev K1Z41b (B : Nat) (L : R) (A : Nat) : Nat :=
  NLZ41b L * NLZ41b L * (2 * (B * NLZ41b L) * (2 * E1 ^ A) * (27 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1))))
abbrev K2Z41b (B : Nat) (L : R) (A : Nat) : Nat :=
  NLZ41b L * NLZ41b L * ((B * NLZ41b L) * (6 * E1 * E1 * E1 * ((2 * E1 ^ A) * (2 * E1 ^ A)) *
    (256 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1)))) +
    E1 * (2 * E1 ^ A) * (27 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1)))))

include hc in
theorem f_dboundZ41b {u : Cx} (hu : DZ41b A u) : DBound (fun m => fZ41b c L m u) (K0Z41b B L A) 0 := fun m => by
  have hl := lamP_nonnegZ41b L m
  have hE := tm_bdZ41b (hkZ41b A) hl hu
  have hey := R.exp_nonneg (-yZ41b (E1 ^ A - 1) (lamPZ41b L m))
  have hE0 : R.Le (R.ofQ 0) (R.ofQ (mq (B * NLZ41b L)) * (R.ofQ (mq 2) * R.exp (-yZ41b (E1 ^ A - 1) (lamPZ41b L m)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hey)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (coef_bdZ41b hc L m) hE (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (sq_absorbZ41b L m hE0 ?_))
  have p := pe2Z41b (E1 ^ A - 1) hl
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yZ41b (E1 ^ A - 1) (lamPZ41b L m)), lamPZ41b L m]
    (e1 := .mul (.mul (.const (mq (B * NLZ41b L))) (.mul (.const (mq 2)) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const (mq (2 * (B * NLZ41b L)))) (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt];
        push_cast; ring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) p) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * (B * NLZ41b L)))) (.const (mq (4 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1))))))
    (e2 := .const (mq (2 * (B * NLZ41b L) * (4 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring

include hc in
theorem fd_dboundZ41b {u : Cx} (hu : DZ41b A u) : DBound (fun m => fdZ41b c L m u) (K1Z41b B L A) 0 := fun m => by
  have hl := lamP_nonnegZ41b L m
  have hE := tm_bdZ41b (hkZ41b A) hl hu
  have hA := lamexp_bdZ41b (hXZ41b A) hl hu
  have hey := R.exp_nonneg (-yZ41b (E1 ^ A - 1) (lamPZ41b L m))
  have ha0 : R.Le (R.ofQ 0) (lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A))) := R.mul_nonneg hl (R.ofQ_le (ofInt_nonneg _))
  have hE0 : R.Le (R.ofQ 0) (R.ofQ (mq (B * NLZ41b L)) * ((lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A))) *
      (R.ofQ (mq 2) * R.exp (-yZ41b (E1 ^ A - 1) (lamPZ41b L m))))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg ha0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hey))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (coef_bdZ41b hc L m)
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hA hE ha0 (norm_nonneg _))) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (sq_absorbZ41b L m hE0 ?_))
  have p := pe3Z41b (E1 ^ A - 1) hl
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yZ41b (E1 ^ A - 1) (lamPZ41b L m)), lamPZ41b L m]
    (e1 := .mul (.mul (.const (mq (B * NLZ41b L))) (.mul (.mul (.var 1) (.const (mq (2 * E1 ^ A))))
      (.mul (.const (mq 2)) (.var 0)))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const (mq (2 * (B * NLZ41b L) * (2 * E1 ^ A)))) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt];
        push_cast; ring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) p) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * (B * NLZ41b L) * (2 * E1 ^ A))))
      (.const (mq (27 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1))))))
    (e2 := .const (mq (2 * (B * NLZ41b L) * (2 * E1 ^ A) * (27 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1))))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring

theorem f_rem_algZ41b (W A1 A0 D h : Cx) : Eqv (W * A1 + -(W * A0) + -((W * D) * h)) (W * (A1 + -A0 + -(D * h))) :=
  CE.eqv [W, A1, A0, D, h] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

include hc in
theorem f_remZ41b (m : Nat) (u h : Cx) (hu : DZ41b A u) (huh : DZ41b A (u + h)) (hh : R.Le (norm h) (R.ofQ (invSucc 0))) :
    R.Le (norm (fZ41b c L m (u + h) + -fZ41b c L m u + -(fdZ41b c L m u * h)))
      ((norm h * norm h * R.ofQ (mq (K2Z41b B L A))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (by unfold Q.Le invSucc; decide))
  have hl := lamP_nonnegZ41b L m
  have r := tm_rem1Z41b (hkZ41b A) (hXZ41b A) hl hu huh hh1
  have hey := R.exp_nonneg (-yZ41b (E1 ^ A - 1) (lamPZ41b L m))
  have ha0 : R.Le (R.ofQ 0) (lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A))) := R.mul_nonneg hl (R.ofQ_le (ofInt_nonneg _))
  have hT0 : R.Le (R.ofQ 0) (R.exp (-yZ41b (E1 ^ A - 1) (lamPZ41b L m)) * (R.ofQ (mq (6 * E1 * E1 * E1)) *
      ((lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A))) * (lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A)))) +
      R.ofQ (mq E1) * (lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A))))) :=
    R.mul_nonneg hey (R.add_nn (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_self_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) ha0))
  generalize hT : R.exp (-yZ41b (E1 ^ A - 1) (lamPZ41b L m)) * (R.ofQ (mq (6 * E1 * E1 * E1)) *
      ((lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A))) * (lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A)))) +
      R.ofQ (mq E1) * (lamPZ41b L m * R.ofQ (mq (2 * E1 ^ A)))) = T at r hT0
  have hE0 : R.Le (R.ofQ 0) (R.ofQ (mq (B * NLZ41b L)) * T) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hT0
  have key : R.Le (R.ofQ (mq (B * NLZ41b L)) * T) (R.ofQ (mq (K2Z41b B L A)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
    refine sq_absorbZ41b L m hE0 ?_
    rw [← hT]
    have p3 := pe3Z41b (E1 ^ A - 1) hl
    have p4 := pe4Z41b (E1 ^ A - 1) hl
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yZ41b (E1 ^ A - 1) (lamPZ41b L m)), lamPZ41b L m]
      (e1 := .mul (.mul (.const (mq (B * NLZ41b L))) (.mul (.var 0) (.add (.mul (.const (mq (6 * E1 * E1 * E1)))
        (.mul (.mul (.var 1) (.const (mq (2 * E1 ^ A)))) (.mul (.var 1) (.const (mq (2 * E1 ^ A))))))
        (.mul (.const (mq E1)) (.mul (.var 1) (.const (mq (2 * E1 ^ A)))))))) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.const (mq (B * NLZ41b L))) (.add
        (.mul (.const (mq (6 * E1 * E1 * E1 * ((2 * E1 ^ A) * (2 * E1 ^ A))))) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1)))))
        (.mul (.const (mq (E1 * (2 * E1 ^ A)))) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1))))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, add_num,
          add_den, mq, ofInt]; push_cast; ring))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) p4)
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) p3))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq (B * NLZ41b L))) (.add
        (.mul (.const (mq (6 * E1 * E1 * E1 * ((2 * E1 ^ A) * (2 * E1 ^ A)))))
          (.const (mq (256 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1)))))))
        (.mul (.const (mq (E1 * (2 * E1 ^ A)))) (.const (mq (27 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1))))))))
      (e2 := .const (mq ((B * NLZ41b L) * (6 * E1 * E1 * E1 * ((2 * E1 ^ A) * (2 * E1 ^ A)) *
        (256 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1)))) +
        E1 * (2 * E1 ^ A) * (27 * ((E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1) * (E1 ^ A - 1 + 1)))))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; ring
  have hn := norm_nonneg h
  refine R.le_trans (R.le_of_eqv (norm_respects (f_rem_algZ41b _ _ _ _ _))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (coef_bdZ41b hc L m) r (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h, T] (e1 := .mul (.const (mq (B * NLZ41b L))) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (B * NLZ41b L))) (.var 1))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) key) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (K2Z41b B L A))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (K2Z41b B L A)))) (.var 1)) fun v => by qrc

include hc in
/-- **Termwise differentiation of `P` on real points `|u| ≤ A`.** -/
theorem PC_hasDerivZ41b :
    HasDerivOnD (DZ41b A)
      (fun s hs => sF (fun m s => fZ41b c L m s) (fun s hs => f_dboundZ41b hc L A hs) s hs)
      (fun s hs => sF' (fun m s => fdZ41b c L m s) (fun s hs => fd_dboundZ41b hc L A hs) s hs)
      (fun k => K2Z41b B L A * (0 + 2) * (k + 1) + 0) :=
  series_hasDeriv (fun m s => fZ41b c L m s) (fun m s => fdZ41b c L m s)
    (fun s hs => f_dboundZ41b hc L A hs) (fun s hs => fd_dboundZ41b hc L A hs) (f_remZ41b hc L A)

end SerZ41b

/-! ## Back on the reals -/

theorem negofR_mulZ41b (a b : R) : Eqv (-(ofR a) * ofR b) (-ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc,
   RE.eqv [a, b] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.const 0)) (.var 1)))
      (e2 := .neg (.const 0)) fun v => by qrc⟩

theorem lamx_eqvZ41b (L : R) (m : Nat) (x : R) :
    Eqv (-(ofR (lamPZ41b L m)) * exp (ofR x)) (-ofR (R.exp (Lb m) * R.exp (x + -L))) :=
  eqv_trans (mul_respects (eqv_refl _) (exp_ofR x)) (eqv_trans (negofR_mulZ41b _ _) (neg_respects (ofR_respects'
    (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [Lb m, L, x]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) (e2 := .add (.var 0) (.add (.var 2) (.neg (.var 1))))
      fun v => by qrc)) (R.exp_add _ _))))))

theorem f_realZ41b (c : Nat → Int) (L : R) (m : Nat) (x : R) :
    Eqv (fZ41b c L m (ofR x)) (wPZ41 L m * qB c (x + -L) m) :=
  eqv_trans (mul_respects (eqv_refl _) (exp_respects (lamx_eqvZ41b L m x))) (eqv_symm (bc_assoc _ _ _))

theorem ofR_mul_negofRZ41b (a b : R) : Eqv (ofR a * -ofR b) (-ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.neg (.var 1))) (.neg (.mul (.const 0) (.neg (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc,
    RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.neg (.const 0))) (.mul (.const 0) (.neg (.var 1))))
      (e2 := .neg (.const 0)) fun v => by qrc⟩

theorem wlam_oneZ41b (L : R) (m : Nat) (x : R) :
    Eqv (wPZ41 L m * -ofR (R.exp (Lb m) * R.exp (x + -L))) (-ofR (R.exp x)) := by
  have e : R.Eqv (R.exp (L + -Lb m) * (R.exp (Lb m) * R.exp (x + -L))) (R.exp x) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.exp_respects (RE.eqv [L, Lb m, x] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.add (.var 2) (.neg (.var 0)))))
        (e2 := .var 2) fun v => by qrc)))
  exact eqv_trans (ofR_mul_negofRZ41b _ _) (neg_respects (ofR_respects' e))

theorem fd_realZ41b (c : Nat → Int) (L : R) (m : Nat) (x : R) :
    Eqv (fdZ41b c L m (ofR x)) (-ofR (R.exp x) * qB c (x + -L) m) := by
  have e1 := lamx_eqvZ41b L m x
  have e2 : Eqv (tmZ41b (lamPZ41b L m) (ofR x)) (exp (-ofR (R.exp (Lb m) * R.exp (x + -L)))) := exp_respects e1
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects e1 e2)) ?_
  refine eqv_trans ?_ (mul_respects (wlam_oneZ41b L m x) (eqv_refl _))
  exact CE.eqv [wPZ41 L m, ofZ (c (m + 1)), -ofR (R.exp (Lb m) * R.exp (x + -L)), exp (-ofR (R.exp (Lb m) * R.exp (x + -L)))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (fun v => by cering) (fun v => by cering)

theorem f_respZ41b (c : Nat → Int) (L : R) (m : Nat) {u v : Cx} (h : Eqv u v) : Eqv (fZ41b c L m u) (fZ41b c L m v) :=
  mul_respects (eqv_refl _) (exp_respects (mul_respects (eqv_refl _) (exp_respects h)))

theorem D_ofRZ41b {A : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq A))) : DZ41b A (ofR x) := ⟨hx, R.eqv_refl _⟩

theorem D_addZ41b {A : Nat} {x h : R} (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hh : R.Le (R.abs h) (R.ofQ (mq A))) :
    DZ41b (A + A) (ofR x + ofR h) :=
  ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh) (R.le_of_eqv (mq_add A A))),
    RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

section RealZ41b
variable {c : Nat → Int} {B : Nat} (hc : CBd c B) (L : R)

/-- `g(x) = −eˣ Φ(x − L)`. -/
abbrev gZ41b (c : Nat → Int) {B : Nat} (hc : CBd c B) (L x : R) : Cx := -ofR (R.exp x) * Phi c hc (x + -L)

include hc in
/-- **`P′ = g` on `|x| ≤ M`.** -/
theorem P_derivZ41b (M : Nat) (k : Nat) (x h : R) (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hh : R.Le (R.abs h) (R.ofQ (mq M))) (hs : R.Le (R.abs h) (R.ofQ (invSucc (K2Z41b B L (M + M) * (0 + 2) * (k + 1) + 0)))) :
    R.Le (norm (PZ41 c hc L (x + h) + -PZ41 c hc L x + -(gZ41b c hc L x * ofR h))) (R.ofQ (invSucc k) * R.abs h) := by
  have hx2 : R.Le (R.abs x) (R.ofQ (mq (M + M))) :=
    R.le_trans hx (R.ofQ_le (mq_le_of (Nat.le_add_right _ _)))
  have hz := D_ofRZ41b hx2
  have hzh := D_addZ41b hx hh
  have hnh : R.Eqv (norm (ofR h)) (R.abs h) := norm_ofR h
  have d := PC_hasDerivZ41b hc L (M + M) k (ofR x) (ofR h) hz hzh (R.le_trans (R.le_of_eqv hnh) hs)
  have e1 : Eqv (PZ41 c hc L (x + h)) (dLim (fun m => fZ41b c L m (ofR x + ofR h)) (f_dboundZ41b hc L (M + M) hzh)) :=
    dLim_congr _ _ fun m => eqv_symm (eqv_trans (f_respZ41b c L m (eqv_symm (ofR_add' x h))) (f_realZ41b c L m (x + h)))
  have e0 : Eqv (PZ41 c hc L x) (dLim (fun m => fZ41b c L m (ofR x)) (f_dboundZ41b hc L (M + M) hz)) :=
    dLim_congr _ _ fun m => eqv_symm (f_realZ41b c L m x)
  have ed : Eqv (gZ41b c hc L x) (dLim (fun m => fdZ41b c L m (ofR x)) (fd_dboundZ41b hc L (M + M) hz)) :=
    eqv_trans (eqv_symm (dLim_cmul _ (qB_dbound hc (x + -L)) (DBound_cmul (-ofR (R.exp x)) (qB_dbound hc (x + -L)))))
      (dLim_congr _ _ fun m => eqv_symm (fd_realZ41b c L m x))
  refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (neg_respects (mul_respects ed (eqv_refl _)))))) ?_
  exact R.le_trans d (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hnh))

end RealZ41b

/-! ## The fold -/

section FoldZ41b
variable {c : Nat → Int} {B : Nat} (hc : CBd c B) (L : R)
  (hFE : ∀ u : R, Eqv (Phi c hc (-u + -L)) (exp (ofR (R.ofQ (mq 2) * u)) * Phi c hc (u + -L)))

include hFE in
/-- `g(−x) = g(x)` by the theta transformation. -/
theorem g_symZ41b (x : R) : Eqv (gZ41b c hc L (-x)) (gZ41b c hc L x) := by
  have ee : R.Eqv (R.exp (-x) * R.exp (R.ofQ (mq 2) * x)) (R.exp x) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [x] (e1 := .add (.neg (.var 0)) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .var 0) fun v => by qrc))
  have e2 : Eqv (-ofR (R.exp (-x)) * exp (ofR (R.ofQ (mq 2) * x))) (-ofR (R.exp x)) :=
    eqv_trans (mul_respects (eqv_refl _) (exp_ofR _)) (eqv_trans (negofR_mulZ41b _ _) (neg_respects (ofR_respects' ee)))
  exact eqv_trans (mul_respects (eqv_refl _) (hFE x)) (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects e2 (eqv_refl _)))

theorem H_algZ41b (Pa Pb Pc Pd G1 G2 o1 o2 : Cx) :
    Eqv ((Pa + Pc) + -(Pb + Pd)) (((Pa + -Pb + -(G1 * o1)) + (Pc + -Pd + -(G2 * o2))) + (G1 * o1 + G2 * o2)) :=
  CE.eqv [Pa, Pb, Pc, Pd, G1, G2, o1, o2]
    (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
    (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6))))
      (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 7))))) (.add (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 7))))
    (fun v => by cering) (fun v => by cering)

theorem mul_add_eqvZ41b (G a b : Cx) : Eqv (G * (a + b)) (G * a + G * b) :=
  CE.eqv [G, a, b] (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem g_zero_algZ41b (G : Cx) (h : R) : Eqv (G * ofR (-h) + G * ofR h) (ofR (R.ofQ 0)) := by
  refine eqv_trans (eqv_symm (mul_add_eqvZ41b G _ _)) (eqv_trans (mul_respects (eqv_refl _) ?_) (mul_zero_eqv G))
  exact ⟨RE.eqv [h] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by qrc,
    RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

include hFE in
/-- **`H(x) = P(−x) + P(x)` has derivative `0`**. -/
theorem H_derivZ41b (M k : Nat) (x h : R) (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hh : R.Le (R.abs h) (R.ofQ (mq M)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (K2Z41b B L (M + M) * (0 + 2) * ((2 * k + 1) + 1) + 0)))) :
    R.Le (norm ((PZ41 c hc L (-(x + h)) + PZ41 c hc L (x + h)) + -(PZ41 c hc L (-x) + PZ41 c hc L x)))
      (R.ofQ (invSucc k) * R.abs h) := by
  have ahn : R.Eqv (R.abs (-h)) (R.abs h) := Constructive.R.abs_neg_eqv h
  have axn : R.Eqv (R.abs (-x)) (R.abs x) := Constructive.R.abs_neg_eqv x
  have d1 := P_derivZ41b hc L M (2 * k + 1) x h hx hh hs
  have d2 := P_derivZ41b hc L M (2 * k + 1) (-x) (-h) (R.le_trans (R.le_of_eqv axn) hx) (R.le_trans (R.le_of_eqv ahn) hh)
    (R.le_trans (R.le_of_eqv ahn) hs)
  have ep : Eqv (PZ41 c hc L (-(x + h))) (PZ41 c hc L (-x + -h)) :=
    PZ41_respects c hc L (RE.eqv [x, h] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
      fun v => by qrc)
  have e3 : Eqv (gZ41b c hc L (-x) * ofR (-h) + gZ41b c hc L x * ofR h) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (mul_respects (g_symZ41b hc L hFE x) (eqv_refl _)) (eqv_refl _)) (g_zero_algZ41b _ h)
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects (add_respects ep (eqv_refl _)) (eqv_refl _))
    (eqv_trans (H_algZ41b _ _ _ _ _ _ _ _) (eqv_trans (add_respects (eqv_refl _) e3) (eqv_symm (add_zero' _))))))) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add d2 d1) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) ahn) (R.eqv_refl _)) ?_
  exact RE.eqv [R.abs h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0)) (.mul (.const (invSucc (2 * k + 1))) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc]
      push_cast; ring

/-- `H(y) = P(−y) + P(y)`. -/
abbrev HZ41b (c : Nat → Int) {B : Nat} (hc : CBd c B) (L y : R) : Cx := PZ41 c hc L (-y) + PZ41 c hc L y

theorem H_respZ41b {u v : R} (h : R.Eqv u v) : Eqv (HZ41b c hc L u) (HZ41b c hc L v) :=
  add_respects (PZ41_respects c hc L (R.neg_respects h)) (PZ41_respects c hc L h)

include hFE in
theorem Hre_derivZ41b (M : Nat) :
    R.HasDerivOnR (fun y => (HZ41b c hc L y).re) (fun _ => R.ofQ 0) M
      (fun k => K2Z41b B L (M + M) * (0 + 2) * ((2 * k + 1) + 1) + 0) := by
  intro k x h hx hh hs
  have d : R.Le (norm (HZ41b c hc L (x + h) + -HZ41b c hc L x)) (R.ofQ (invSucc k) * R.abs h) :=
    H_derivZ41b hc L hFE M k x h hx hh hs
  show R.Le (R.abs ((HZ41b c hc L (x + h)).re + -(HZ41b c hc L x).re + -(R.ofQ 0 * h))) _
  generalize HZ41b c hc L (x + h) = P at d ⊢
  generalize HZ41b c hc L x = Q at d ⊢
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [P.re, Q.re, h]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc))) (R.le_trans (abs_re_le (P + -Q)) d)

include hFE in
theorem Him_derivZ41b (M : Nat) :
    R.HasDerivOnR (fun y => (HZ41b c hc L y).im) (fun _ => R.ofQ 0) M
      (fun k => K2Z41b B L (M + M) * (0 + 2) * ((2 * k + 1) + 1) + 0) := by
  intro k x h hx hh hs
  have d : R.Le (norm (HZ41b c hc L (x + h) + -HZ41b c hc L x)) (R.ofQ (invSucc k) * R.abs h) :=
    H_derivZ41b hc L hFE M k x h hx hh hs
  show R.Le (R.abs ((HZ41b c hc L (x + h)).im + -(HZ41b c hc L x).im + -(R.ofQ 0 * h))) _
  generalize HZ41b c hc L (x + h) = P at d ⊢
  generalize HZ41b c hc L x = Q at d ⊢
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [P.im, Q.im, h]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc))) (R.le_trans (abs_im_le (P + -Q)) d)

include hFE in
/-- **The fold**: `P(−u) + P(u) = 2P(0)` under the theta transformation. -/
theorem PZ41_fold (u : R) :
    Eqv (PZ41 c hc L (-u) + PZ41 c hc L u) (PZ41 c hc L (R.ofQ 0) + PZ41 c hc L (R.ofQ 0)) := by
  have hM : 1 ≤ R.bound u + 1 := Nat.le_add_left _ _
  have h0 := R.abs_zero_le (R.bound u + 1)
  have hu := R.abs_le_bound1 u
  have er := R.const_of_deriv_zero (Hre_derivZ41b hc L hFE (R.bound u + 1))
    (fun h => (H_respZ41b hc L h).1) hM h0 hu
  have ei := R.const_of_deriv_zero (Him_derivZ41b hc L hFE (R.bound u + 1))
    (fun h => (H_respZ41b hc L h).2) hM h0 hu
  have e0 : Eqv (HZ41b c hc L (R.ofQ 0)) (PZ41 c hc L (R.ofQ 0) + PZ41 c hc L (R.ofQ 0)) :=
    add_respects (PZ41_respects c hc L (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide)) (eqv_refl _)
  exact eqv_trans ⟨er, ei⟩ e0

end FoldZ41b

/-- **The fold for `y² = x³ − 1681x`** (`L = log 41`). -/
theorem PZ41_fold41 (u : R) :
    Eqv (PZ41 c41 c41_bd (R.lnat 40) (-u) + PZ41 c41 c41_bd (R.lnat 40) u)
      (PZ41 c41 c41_bd (R.lnat 40) (R.ofQ 0) + PZ41 c41 c41_bd (R.lnat 40) (R.ofQ 0)) :=
  PZ41_fold c41_bd (R.lnat 40) Phi41_feq u

theorem PhiE_feq0Z41b (u : R) :
    Eqv (Phi (CF.aN CF.W32) aN_W32_bd (-u + -R.ofQ 0))
      (exp (ofR (R.ofQ (mq 2) * u)) * Phi (CF.aN CF.W32) aN_W32_bd (u + -R.ofQ 0)) := by
  have e : ∀ y : R, R.Eqv (y + -R.ofQ 0) y := fun y =>
    RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc
  exact eqv_trans (Phi_respects _ _ (e (-u))) (eqv_trans (PhiE_feq u)
    (mul_respects (eqv_refl _) (Phi_respects _ _ (R.eqv_symm (e u)))))

/-- **The fold for `y² = x³ − x`** (`L = 0`). -/
theorem PZ41_fold32 (u : R) :
    Eqv (PZ41 (CF.aN CF.W32) aN_W32_bd (R.ofQ 0) (-u) + PZ41 (CF.aN CF.W32) aN_W32_bd (R.ofQ 0) u)
      (PZ41 (CF.aN CF.W32) aN_W32_bd (R.ofQ 0) (R.ofQ 0) + PZ41 (CF.aN CF.W32) aN_W32_bd (R.ofQ 0) (R.ofQ 0)) :=
  PZ41_fold aN_W32_bd (R.ofQ 0) PhiE_feq0Z41b u

/-! ## The link to the Eichler integral `R` on the positive reals -/

/-- `c₀ = log √2`. -/
abbrev c0Z41b : R := R.ofQ (invSucc 1) * R.lnat 1

/-- `Λₘ e^{u − c₀} = e^{Lb m} e^{u − 0}`: `π(m+1)/2 · 2^{−1/2} = β(m+1)`. -/
theorem lam_linkZ41b (m : Nat) (u : R) :
    R.Eqv (LamZ41 m * R.exp (u + -c0Z41b)) (R.exp (Lb m) * R.exp (u + -R.ofQ 0)) := by
  have e1 : R.Eqv (R.exp (Lb m) * R.exp (u + -R.ofQ 0))
      (R.exp R.lpi * R.exp (-R.lnat 1) * R.exp (u + -c0Z41b) * R.exp (R.lnat m)) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_)
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _)
        (R.eqv_refl _))) (R.eqv_refl _))))
    exact RE.eqv [R.lpi, R.lnat 1, R.lnat m, u]
      (e1 := .add (.add (.add (.var 0) (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 1)))) (.var 2)) (.add (.var 3) (.neg (.const 0))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 3) (.neg (.mul (.const (invSucc 1)) (.var 1))))) (.var 2))
      fun v => by qrc
  refine R.eqv_symm (R.eqv_trans e1 (R.eqv_trans (R.mul_respects (R.mul_respects (R.mul_respects R.exp_lpi (R.exp_neg_lnat 1))
    (R.eqv_refl _)) (R.exp_lnat m)) ?_))
  exact RE.eqv [R.pi, R.exp (u + -c0Z41b)]
    (e1 := .mul (.mul (.mul (.var 0) (.const (invSucc 1))) (.var 1)) (.const (mq (m + 1))))
    (e2 := .mul (.mul (.var 0) (.const (mq (m + 1) * invSucc 1))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc]; push_cast; ring

/-- `1/(m+1) = e^{lB} e^{0 − Lb m}`. -/
theorem coef_linkZ41b (m : Nat) : R.Eqv (R.ofQ (invSucc m)) (R.exp lB * R.exp (R.ofQ 0 + -Lb m)) :=
  R.eqv_symm (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat m]
    (e1 := .add (.var 0) (.add (.const 0) (.neg (.add (.var 0) (.var 1))))) (e2 := .neg (.var 1)) fun v => by qrc))
    (R.exp_neg_lnat m)))

theorem rt_linkZ41b (a : Nat → Int) (m : Nat) (u : R) :
    Eqv (rtZ41 a m (ofR (R.exp (u + -c0Z41b)))) (ofR (R.exp lB) * (wPZ41 (R.ofQ 0) m * qB a (u + -R.ofQ 0) m)) := by
  have ee : Eqv (exp (-(ofR (LamZ41 m)) * ofR (R.exp (u + -c0Z41b)))) (exp (-ofR (R.exp (Lb m) * R.exp (u + -R.ofQ 0)))) :=
    exp_respects (eqv_trans (negofR_mulZ41b _ _) (neg_respects (ofR_respects' (lam_linkZ41b m u))))
  have ec : Eqv (ofR (R.ofQ (invSucc m))) (ofR (R.exp lB) * wPZ41 (R.ofQ 0) m) :=
    eqv_trans (ofR_respects' (coef_linkZ41b m)) (ofR_mul' _ _)
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) ec) ee) ?_
  exact CE.eqv [ofZ (a (m + 1)), ofR (R.exp lB), wPZ41 (R.ofQ 0) m, exp (-ofR (R.exp (Lb m) * R.exp (u + -R.ofQ 0)))]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
    (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (fun v => by cering) (fun v => by cering)

/-- **`R(eᵘ/√2) = β P(u)`** for `32a2`-type data (`L = 0`). -/
theorem RZ41_axis_P {a : Nat → Int} {B : Nat} (hc : CBd a B) (u : R) (k : Nat)
    (hk : R.Le (R.ofQ (invSucc k)) (R.exp (u + -c0Z41b))) :
    Eqv (RZ41 a hc k (ofR (R.exp (u + -c0Z41b)))) (ofR (R.exp lB) * PZ41 a hc (R.ofQ 0) u) :=
  eqv_trans (RZ41_eq hc (w := ofR (R.exp (u + -c0Z41b))) hk) (eqv_trans (dLim_congr _
    (DBound_cmul (ofR (R.exp lB)) (PZ41_dbound hc (R.ofQ 0) u)) fun m => rt_linkZ41b a m u)
    (dLim_cmul _ _ _))

/-- **`Φ̂ = β · 2P(0)`**, the Fricke constant of `32a2`. -/
def PhZ41 : Cx :=
  ofR (R.exp lB) * (PZ41 (CF.aN CF.W32) aN_W32_bd (R.ofQ 0) (R.ofQ 0) + PZ41 (CF.aN CF.W32) aN_W32_bd (R.ofQ 0) (R.ofQ 0))

/-- **The Fricke relation of the Eichler integral on the positive reals**:
  `R(e^{−u}/√2) + R(eᵘ/√2) = Φ̂`. -/
theorem RZ41_axis_fricke (u : R) (k1 k2 : Nat) (h1 : R.Le (R.ofQ (invSucc k1)) (R.exp (-u + -c0Z41b)))
    (h2 : R.Le (R.ofQ (invSucc k2)) (R.exp (u + -c0Z41b))) :
    Eqv (RZ41 (CF.aN CF.W32) aN_W32_bd k1 (ofR (R.exp (-u + -c0Z41b))) +
      RZ41 (CF.aN CF.W32) aN_W32_bd k2 (ofR (R.exp (u + -c0Z41b)))) PhZ41 :=
  eqv_trans (add_respects (RZ41_axis_P aN_W32_bd (-u) k1 h1) (RZ41_axis_P aN_W32_bd u k2 h2))
    (eqv_trans (eqv_symm (mul_add_eqvZ41b _ _ _)) (mul_respects (eqv_refl _) (PZ41_fold32 u)))

end TDLean.Millennium.BSD.MCx
