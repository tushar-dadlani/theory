/-
  TDLean.Constructive.CxDerivIQ -- **derivatives at the rational points of an interval** (W606, Turing's bound TB2, part 1).

  A side of a rectangle is a clamped path, differentiable only between its end points, so the fundamental theorem
  `R.ftc` (a derivative on all of `[−M, M]`) does not apply to it. Its proof, however, uses the derivative only at the
  partition points, which are rational points of `[a, b]`. Here:
  * **`R.HasDerivIQ F f a b ω`**: `|F(t') − F(t) − f(t)(t' − t)| ≤ |t' − t|/(k+1)` for rationals `a ≤ t ≤ t' ≤ b` closer than
    `1/(ω k + 1)` (the real counterpart of `Cx.HasDerivI`);
  * **`R.ftcI`**, **`R.integral_eq_of_derivI`**: `∫ₐᵇ f = F(b) − F(a)` (the telescoping proof of `R.ftc`, replayed);
  * **`R.HasDerivIQ.lin_mul`**: `((x − c) U)' = U + (x − c) U'` -- what integration by parts against `x − c` needs;
  * **`R.comp_core`**, **`R.HasDerivIQ.comp_pos`**: the chain rule through a function differentiable on `[1/(c+1), ∞)`
    (the clamped logarithm), the algebra of `R.HasDerivOnPos.comp_pos` (W600) isolated at one pair of points;
  * **`Cx.normSq_derivIQ`**: `t ↦ |γ(t)|²` has the derivative `2 Re(γ̄ γ')` at the rational points, from `Cx.HasDerivI`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaDeriv
import TDLean.Constructive.CxSubst
import TDLean.Constructive.CxArgPrin
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **A derivative at the rational points of `[a, b]`.** -/
def R.HasDerivIQ (F f : R → R) (a b : Q) (ω : Nat → Nat) : Prop :=
  ∀ k (t t' : Q), Q.Le a t → Q.Le t t' → Q.Le t' b → Q.Le (t' + -t) (invSucc (ω k)) →
    R.Le (R.abs (F (R.ofQ t') + -F (R.ofQ t) + -(f (R.ofQ t) * (R.ofQ t' + -R.ofQ t))))
      (R.ofQ (invSucc k) * R.abs (R.ofQ t' + -R.ofQ t))

theorem q_sub_step (a b : Q) (N i : Nat) : Q.Eqv (R.pt a b N (i + 1) + -R.pt a b N i) (R.step a b N) := by
  refine Q.eqv_trans (Q.add_respects (Q.eqv_symm (pt_succ a b N i)) (Q.eqv_refl _)) ?_
  generalize R.pt a b N i = x
  generalize R.step a b N = s
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- **The fundamental theorem of calculus at rational points.** -/
theorem R.ftcI {F f : R → R} {a b : Q} {ω : Nat → Nat} (hab : Q.Le a b) (hF : R.HasDerivIQ F f a b ω)
    (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y)) :
    R.IsIntegralOn f a b (F (R.ofQ b) + -F (R.ofQ a)) ω := by
  intro k N hmesh
  have hs0 := step_nonneg hab N
  have hD : ∀ i, i ≤ N → R.Le (R.abs (F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
      -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))))
      (R.ofQ (invSucc k * Q.abs (R.step a b N))) := fun i hi => by
    have es := q_sub_step a b N i
    have hle : Q.Le (R.pt a b N i) (R.pt a b N (i + 1)) :=
      Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right hs0) (pt_succ a b N i)
    have hsm : Q.Le (R.pt a b N (i + 1) + -R.pt a b N i) (invSucc (ω k)) :=
      Q.le_of_eqv_of_le (Q.eqv_symm es) (Q.le_trans (le_abs_self _) hmesh)
    have d := hF k _ _ (Cx.R.pt_ge hab N i) hle (Cx.R.pt_le hab (by omega)) hsm
    have eΔ : R.Eqv (R.ofQ (R.pt a b N (i + 1)) + -R.ofQ (R.pt a b N i)) (R.ofQ (R.step a b N)) :=
      R.eqv_trans (RE.eqv [] (e1 := .add (.const (R.pt a b N (i + 1))) (.neg (.const (R.pt a b N i))))
        (e2 := .const (R.pt a b N (i + 1) + -R.pt a b N i)) fun _ => Q.eqv_refl _) (R.ofQ_eqv es)
    refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm eΔ))))) (R.le_of_le_of_eqv d ?_)
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_respects eΔ))
      (RE.eqv [] (e1 := .mul (.const (invSucc k)) (.abs (.const (R.step a b N))))
        (e2 := .const (invSucc k * Q.abs (R.step a b N))) fun _ => Q.eqv_refl _)
  have tele := R.sumR_telescope (fun i => F (R.ofQ (R.pt a b N i)))
    (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N
  have eb := hFe _ _ (R.ofQ_eqv (pt_top a b N))
  have ea := hFe _ _ (R.ofQ_eqv (pt_zero a b N))
  have eG : R.Eqv (F (R.ofQ b) + -F (R.ofQ a) + -R.RS f a b N)
      (R.sumR (fun i => F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
        -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))) N) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.eqv_symm eb) (R.neg_respects (R.eqv_symm ea)))
      (R.eqv_refl _)) (R.eqv_symm tele)
  refine R.le_of_eqv_of_le (R.abs_respects eG) (R.le_trans (R.abs_sumR_le _ N)
    (R.le_trans (R.sumR_le hD) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N)
      (R.ofQ_eqv (total_eqv N k a b))))))

/-- `∫ₐᵇ f = F(b) − F(a)` for `F' = f` at the rational points of `[a, b]`. -/
theorem R.integral_eq_of_derivI {f F : R → R} {M : Nat} {ω ωF : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (hab : Q.Le a b) (hF : R.HasDerivIQ F f a b ωF) (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y))
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Eqv (R.integral hf ha hb) (F (R.ofQ b) + -F (R.ofQ a)) :=
  R.integral_unique (R.integral_spec hf ha hb) (R.ftcI hab hF hFe)

/-! ## Against a linear factor -/

theorem lin_mul_alg (t t' c U1 U0 u : R) :
    R.Eqv ((t' + -c) * U1 + -((t + -c) * U0) + -((U0 + (t + -c) * u) * (t' + -t)))
      ((t + -c) * (U1 + -U0 + -(u * (t' + -t))) + (t' + -t) * (U1 + -U0)) :=
  RE.eqv [t, t', c, U1, U0, u]
    (e1 := .add (.add (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)) (.neg (.mul (.add (.var 0) (.neg (.var 2))) (.var 4))))
      (.neg (.mul (.add (.var 4) (.mul (.add (.var 0) (.neg (.var 2))) (.var 5))) (.add (.var 1) (.neg (.var 0))))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 3) (.neg (.var 4)))
        (.neg (.mul (.var 5) (.add (.var 1) (.neg (.var 0)))))))
      (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 3) (.neg (.var 4))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem q_lin_le (Bc Bu k : Nat) :
    Q.Le (mq Bc * invSucc (Bc * (2 * k + 1 + 1)) + invSucc ((Bu + 1) * (2 * k + 1 + 1)) * (invSucc 0 + mq Bu))
      (invSucc k) := by
  have h1 : Q.Le (mq Bc * invSucc (Bc * (2 * k + 1 + 1))) (invSucc (2 * k + 1)) :=
    ofInt_mul_invSucc_le (S := Bc) (Nat.le_succ _)
  have h2 : Q.Le (invSucc ((Bu + 1) * (2 * k + 1 + 1)) * (invSucc 0 + mq Bu)) (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := Bu + 1) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring
  exact Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv (invSucc_double k))

/-- **`((x − c) U)' = U + (x − c) U'`** at the rational points. -/
theorem R.HasDerivIQ.lin_mul {U u : R → R} {a b c : Q} {ω : Nat → Nat} {Bc Bu : Nat} (hU : R.HasDerivIQ U u a b ω)
    (hc : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t + -R.ofQ c)) (R.ofQ (mq Bc)))
    (hu : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (u (R.ofQ t))) (R.ofQ (mq Bu))) :
    R.HasDerivIQ (fun x => (x + -R.ofQ c) * U x) (fun x => U x + (x + -R.ofQ c) * u x) a b
      (fun k => ω (Bc * (2 * k + 1 + 1)) + ω 0 + (Bu + 1) * (2 * k + 1 + 1)) := by
  intro k t t' ha htt hb hsm
  try dsimp only at hsm
  have hs1 : Q.Le (t' + -t) (invSucc (ω (Bc * (2 * k + 1 + 1)))) := Q.le_trans hsm (invSucc_anti (by omega))
  have hs0 : Q.Le (t' + -t) (invSucc (ω 0)) := Q.le_trans hsm (invSucc_anti (by omega))
  have hs2 : Q.Le (t' + -t) (invSucc ((Bu + 1) * (2 * k + 1 + 1))) := Q.le_trans hsm (invSucc_anti (by omega))
  have E1 := hU _ t t' ha htt hb hs1
  have E0 := hU 0 t t' ha htt hb hs0
  have ht : Q.Le t b := Q.le_trans htt hb
  have hΔ0 : R.Le (R.ofQ 0) (R.ofQ t' + -R.ofQ t) :=
    R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' htt)) (RE.eqv [] (e1 := .const (t' - t))
      (e2 := .add (.const t') (.neg (.const t))) fun _ => Q.eqv_refl _)
  have hΔ : R.Le (R.abs (R.ofQ t' + -R.ofQ t)) (R.ofQ (invSucc ((Bu + 1) * (2 * k + 1 + 1)))) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg hΔ0) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const t') (.neg (.const t)))
      (e2 := .const (t' + -t)) fun _ => Q.eqv_refl _) (R.ofQ_le hs2))
  generalize hD : R.ofQ t' + -R.ofQ t = Δ at E1 E0 hΔ ⊢
  -- `|U' − U| ≤ (1 + Bu)|Δ|`
  have hdU : R.Le (R.abs (U (R.ofQ t') + -U (R.ofQ t))) (R.ofQ (invSucc 0) * R.abs Δ + R.ofQ (mq Bu) * R.abs Δ) := by
    have e : R.Eqv (U (R.ofQ t') + -U (R.ofQ t)) ((U (R.ofQ t') + -U (R.ofQ t) + -(u (R.ofQ t) * Δ)) + u (R.ofQ t) * Δ) :=
      RE.eqv [U (R.ofQ t'), U (R.ofQ t), u (R.ofQ t), Δ] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3)))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv
          simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add E0 (R.abs_mul_le_of (ofInt_nonneg _) (hu t ha ht))))
  have P1 := R.abs_mul_le_of (v := U (R.ofQ t') + -U (R.ofQ t) + -(u (R.ofQ t) * Δ)) (ofInt_nonneg _) (hc t ha ht)
  have P2 := R.abs_mul_le_of (v := U (R.ofQ t') + -U (R.ofQ t)) (invSucc_nonneg _) hΔ
  have eid := lin_mul_alg (R.ofQ t) (R.ofQ t') (R.ofQ c) (U (R.ofQ t')) (U (R.ofQ t)) (u (R.ofQ t))
  rw [hD] at eid
  refine R.le_of_eqv_of_le (R.abs_respects eid) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans P1 (R.mul_le_mul_ofQ (ofInt_nonneg _) E1)) (R.le_trans P2 (R.mul_le_mul_ofQ (invSucc_nonneg _) hdU))) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs Δ]
    (e1 := .add (.mul (.const (mq Bc)) (.mul (.const (invSucc (Bc * (2 * k + 1 + 1)))) (.var 0)))
      (.mul (.const (invSucc ((Bu + 1) * (2 * k + 1 + 1)))) (.add (.mul (.const (invSucc 0)) (.var 0))
        (.mul (.const (mq Bu)) (.var 0)))))
    (e2 := .mul (.const (mq Bc * invSucc (Bc * (2 * k + 1 + 1)) + invSucc ((Bu + 1) * (2 * k + 1 + 1)) *
      (invSucc 0 + mq Bu))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring)) ?_
  exact R.mul_le_mul_nonneg (R.ofQ_le (q_lin_le Bc Bu k)) (R.abs_nonneg _)


/-- `0 ≤ t' − t ≤ 1/(w+1)` as a real bound on `|t' − t|`. -/
theorem absΔ_le {t t' : Q} {w : Nat} (htt : Q.Le t t') (h : Q.Le (t' + -t) (invSucc w)) :
    R.Le (R.abs (R.ofQ t' + -R.ofQ t)) (R.ofQ (invSucc w)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' htt)) (RE.eqv [] (e1 := .const (t' - t))
      (e2 := .add (.const t') (.neg (.const t))) fun _ => Q.eqv_refl _)))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const t') (.neg (.const t))) (e2 := .const (t' + -t)) fun _ => Q.eqv_refl _)
      (R.ofQ_le h))

/-! ## The chain rule through a function on the positives -/

/-- **The chain rule at one pair of points**: the algebra of `R.HasDerivOnPos.comp_pos`, for `y₀ = K(x)`, `y₁ = K(x')`. -/
theorem R.comp_core {F G : R → R} {c MF B : Nat} {ωF : Nat → Nat} (hF : R.HasDerivOnPos F G c MF ωF)
    (hFe : ∀ a b, R.Eqv a b → R.Eqv (F a) (F b))
    (hGb : ∀ y, R.Le (R.abs y) (R.ofQ (mq MF)) → R.Le (R.abs (G y)) (R.ofQ (mq B))) (hMF : 1 ≤ MF)
    {k : Nat} {y0 y1 g Δ : R}
    (DK : R.Le (R.abs (y1 + -y0 + -(g * Δ))) (R.ofQ (invSucc (B * (2 * k + 1 + 1))) * R.abs Δ))
    (hg : R.Le (R.abs g) (R.ofQ (mq B)))
    (hw : R.Le (R.abs Δ) (R.ofQ (invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))))
    (hlo0 : R.Le (R.ofQ (invSucc c)) y0) (hlo1 : R.Le (R.ofQ (invSucc c)) y1) (hy : R.Le (R.abs y0) (R.ofQ (mq MF))) :
    R.Le (R.abs (F y1 + -F y0 + -((G y0 * g) * Δ))) (R.ofQ (invSucc k) * R.abs Δ) := by
  have hB := ofInt_nonneg B
  have dK : R.Eqv (y1 + -y0) ((y1 + -y0 + -(g * Δ)) + g * Δ) :=
    RE.eqv [y1, y0, g, Δ] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring
  have hη1 := R.le_of_eqv_of_le (R.abs_respects dK) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add DK (R.abs_mul_le_of hB hg)))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + mq B) := add_nonneg (invSucc_nonneg _) hB
  have hη2 : R.Le (R.abs (y1 + -y0))
      (R.ofQ ((invSucc (B * (2 * k + 1 + 1)) + mq B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) := by
    refine R.le_trans (R.le_of_le_of_eqv hη1 ?_) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ cnn hw) ?_)
    · exact RE.eqv [Δ] (e1 := .add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (mq B)) (.abs (.var 0))))
        (e2 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B)) (.abs (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring
    · exact RE.eqv [] (e1 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B))
          (.const (invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))))
        (e2 := .const ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
          invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) fun _ => Q.eqv_refl _
  have cη : Q.Le ((invSucc (B * (2 * k + 1 + 1)) + mq B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))
      (invSucc (ωF ((B + 1) * (2 * k + 1 + 1)))) := by
    refine Q.le_trans (Q.mul_le_mul cnn (Q.add_le_add (invSucc_le_one _) (Q.le_refl _)) (invSucc_nonneg _) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := B + 1) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    push_cast; iring
  have hηs := R.le_trans hη2 (R.ofQ_le cη)
  have hηM := R.le_trans hηs (R.ofQ_le (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 hMF))))
  have hlo2 : R.Le (R.ofQ (invSucc c)) (y0 + (y1 + -y0)) :=
    R.le_of_le_of_eqv hlo1 (RE.eqv [y1, y0] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) y0 (y1 + -y0) hlo0 hlo2 hy hηM hηs
  have eK : R.Eqv y1 (y0 + (y1 + -y0)) :=
    RE.eqv [y1, y0] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  have e1 := R.add_respects (R.add_respects (hFe _ _ eK) (R.eqv_refl (-F y0))) (R.eqv_refl (-((G y0 * g) * Δ)))
  have e2 : R.Eqv (F (y0 + (y1 + -y0)) + -F y0 + -((G y0 * g) * Δ))
      ((F (y0 + (y1 + -y0)) + -F y0 + -(G y0 * (y1 + -y0))) + G y0 * (y1 + -y0 + -(g * Δ))) :=
    RE.eqv [F (y0 + (y1 + -y0)), F y0, G y0, y1, y0, g, Δ]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 5)) (.var 6))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.add (.var 3) (.neg (.var 4))))))
        (.mul (.var 2) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring
  have P1 := R.le_trans DF (R.mul_le_mul_ofQ (invSucc_nonneg _) hη1)
  have P2 := R.le_trans (R.abs_mul_le_of hB (hGb _ hy)) (R.mul_le_mul_ofQ hB DK)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans e1 e2))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le Δ (comp_K_le B k))
  exact RE.eqv [Δ]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (mq B)) (.abs (.var 0)))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) +
      mq B) + mq B * invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- **The chain rule at the rational points of `[a, b]`.** -/
theorem R.HasDerivIQ.comp_pos {F G K GK : R → R} {c MF B : Nat} {a b : Q} {ωF ωK : Nat → Nat}
    (hF : R.HasDerivOnPos F G c MF ωF) (hK : R.HasDerivIQ K GK a b ωK)
    (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y))
    (hKlo : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.ofQ (invSucc c)) (K (R.ofQ t)))
    (hKb : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (K (R.ofQ t))) (R.ofQ (mq MF)))
    (hGb : ∀ y, R.Le (R.abs y) (R.ofQ (mq MF)) → R.Le (R.abs (G y)) (R.ofQ (mq B)))
    (hGK : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (GK (R.ofQ t))) (R.ofQ (mq B))) (hMF : 1 ≤ MF) :
    R.HasDerivIQ (fun x => F (K x)) (fun x => G (K x) * GK x) a b
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k t t' ha htt hb hsm
  try dsimp only at hsm
  have ht : Q.Le t b := Q.le_trans htt hb
  have DK := hK (B * (2 * k + 1 + 1)) t t' ha htt hb (Q.le_trans hsm (invSucc_anti (Nat.le_add_right _ _)))
  have hw := absΔ_le htt (Q.le_trans hsm (invSucc_anti (Nat.le_add_left _ _)))
  exact R.comp_core hF hFe hGb hMF DK (hGK t ha ht) hw (hKlo t ha ht) (hKlo t' (Q.le_trans ha htt) hb) (hKb t ha ht)


namespace Cx

theorem nsq_step_alg (ur ui ar ai gr gi d : R) :
    R.Eqv (ur * ur + ui * ui + -(ar * ar + ai * ai) + -(R.ofQ 2 * (ar * gr + ai * gi) * d))
      (R.ofQ 2 * (ar * (ur + -ar + -(gr * d + -(gi * R.ofQ 0))) + ai * (ui + -ai + -(gr * R.ofQ 0 + gi * d))) +
        ((ur + -ar) * (ur + -ar) + (ui + -ai) * (ui + -ai))) :=
  RE.eqv [ur, ui, ar, ai, gr, gi, d]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
      (.neg (.mul (.mul (.const 2) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) (.var 6))))
    (e2 := .add (.mul (.const 2) (.add
        (.mul (.var 2) (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.const 0)))))))
        (.mul (.var 3) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 6))))))))
      (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2))))
        (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3)))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring

theorem nsq_step (U A g : Cx) (Δ : R) :
    R.Eqv (normSq U + -normSq A + -(R.ofQ 2 * (A.re * g.re + A.im * g.im) * Δ))
      (R.ofQ 2 * (A.re * (U + -A + -(g * ofR Δ)).re + A.im * (U + -A + -(g * ofR Δ)).im) + normSq (U + -A)) :=
  nsq_step_alg U.re U.im A.re A.im g.re g.im Δ

/-- `|⟨a, e⟩| ≤ B ‖e‖` for `‖a‖ ≤ B`. -/
theorem dot_le_B {a e : Cx} {B : Nat} (ha : R.Le (norm a) (R.ofQ (mq B))) :
    R.Le (R.abs (a.re * e.re + a.im * e.im)) (R.ofQ (mq B) * norm e) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.abs_mul_le_of (ofInt_nonneg B) (R.le_trans (abs_re_le a) ha))
    (R.abs_mul_le_of (ofInt_nonneg B) (R.le_trans (abs_im_le a) ha)))
    (R.le_of_eqv (RE.eqv [R.abs e.re, R.abs e.im] (e1 := .add (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq B)) (.var 1)))
      (e2 := .mul (.const (mq B)) (.add (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring)))

theorem q_nsq_le (B B' k : Nat) :
    Q.Le (mq 2 * (mq B * invSucc (2 * B * (2 * k + 1 + 1))) +
        (invSucc 0 + mq B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)) * (invSucc 0 + mq B')) (invSucc k) := by
  have h1 : Q.Le (mq 2 * (mq B * invSucc (2 * B * (2 * k + 1 + 1)))) (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 2 * B) (Nat.le_succ _))
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring
  have h2 : Q.Le ((invSucc 0 + mq B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)) * (invSucc 0 + mq B'))
      (invSucc (2 * k + 1)) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := (B' + 1) * (B' + 1)) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring
  exact Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv (invSucc_double k))

/-- **`|γ|²` has the derivative `2 Re(γ̄ γ')` at the rational points.** -/
theorem normSq_derivIQ {γ γ' : R → Cx} {a b : Q} {ω : Nat → Nat} {B B' : Nat} (hd : HasDerivI γ γ' a b ω)
    (hB : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (norm (γ (R.ofQ t))) (R.ofQ (mq B)))
    (hB' : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (norm (γ' (R.ofQ t))) (R.ofQ (mq B'))) :
    R.HasDerivIQ (fun x => normSq (γ x)) (fun x => R.ofQ 2 * ((γ x).re * (γ' x).re + (γ x).im * (γ' x).im)) a b
      (fun k => ω (2 * B * (2 * k + 1 + 1)) + ω 0 + (B' + 1) * (B' + 1) * (2 * k + 1 + 1)) := by
  intro k t t' ha htt hb hsm
  try dsimp only at hsm ⊢
  have ht : Q.Le t b := Q.le_trans htt hb
  have E1 := hd _ t t' ha htt hb (Q.le_trans hsm (invSucc_anti (by omega : ω (2 * B * (2 * k + 1 + 1)) ≤ _)))
  have E0 := hd 0 t t' ha htt hb (Q.le_trans hsm (invSucc_anti (by omega : ω 0 ≤ _)))
  have hΔ := absΔ_le htt (Q.le_trans hsm (invSucc_anti (by omega :
    (B' + 1) * (B' + 1) * (2 * k + 1 + 1) ≤ ω (2 * B * (2 * k + 1 + 1)) + ω 0 + (B' + 1) * (B' + 1) * (2 * k + 1 + 1))))
  have hAB := hB t ha ht
  have hgB := hB' t ha ht
  generalize γ (R.ofQ t') = U at E1 E0 ⊢
  generalize γ (R.ofQ t) = A at E1 E0 hAB ⊢
  generalize γ' (R.ofQ t) = g at E1 E0 hgB ⊢
  generalize R.ofQ t' + -R.ofQ t = Δ at E1 E0 hΔ ⊢
  -- `‖U − A‖ ≤ (1 + B') |Δ|`
  have hD : R.Le (norm (U + -A)) (R.ofQ (invSucc 0) * R.abs Δ + R.ofQ (mq B') * R.abs Δ) := by
    have e : Eqv (U + -A) ((U + -A + -(g * ofR Δ)) + g * ofR Δ) :=
      CE.eqv [U, A, g, ofR Δ] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3)))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.add_le_add E0 ?_))
    exact R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hgB (norm_nonneg _))
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR Δ))))
  have h02 : Q.Le 0 (2 : Q) := by unfold Q.Le; decide
  have hc1 : Q.Le 0 (invSucc 0 + mq B') := add_nonneg (invSucc_nonneg 0) (ofInt_nonneg B')
  have hY1 : R.Le (norm (U + -A)) (R.ofQ ((invSucc 0 + mq B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)))) := by
    refine R.le_trans hD (R.le_trans (R.le_of_eqv (RE.eqv [R.abs Δ]
      (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (mq B')) (.var 0)))
      (e2 := .mul (.const (invSucc 0 + mq B')) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring))
      (R.le_trans (R.mul_le_mul_ofQ hc1 hΔ) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
  have P1 : R.Le (R.abs (R.ofQ 2 * (A.re * (U + -A + -(g * ofR Δ)).re + A.im * (U + -A + -(g * ofR Δ)).im)))
      (R.ofQ 2 * (R.ofQ (mq B) * (R.ofQ (invSucc (2 * B * (2 * k + 1 + 1))) * R.abs Δ))) :=
    R.le_trans (R.abs_mul_le_of h02 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le h02))))
      (R.mul_le_mul_ofQ h02 (R.le_trans (dot_le_B hAB) (R.mul_le_mul_ofQ (ofInt_nonneg B) E1)))
  have P2 : R.Le (R.abs (normSq (U + -A)))
      (R.ofQ ((invSucc 0 + mq B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1))) *
        (R.ofQ (invSucc 0) * R.abs Δ + R.ofQ (mq B') * R.abs Δ)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (normSq_nn _))) (R.le_trans (normSq_le_norm_sq _)
      (rmul_le2 hY1 hD (R.ofQ_le (Q.mul_nonneg hc1 (invSucc_nonneg _))) (norm_nonneg _)))
  refine R.le_of_eqv_of_le (R.abs_respects (nsq_step U A g Δ))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs Δ]
    (e1 := .add (.mul (.const 2) (.mul (.const (mq B)) (.mul (.const (invSucc (2 * B * (2 * k + 1 + 1)))) (.var 0))))
      (.mul (.const ((invSucc 0 + mq B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (mq B')) (.var 0)))))
    (e2 := .mul (.const (mq 2 * (mq B * invSucc (2 * B * (2 * k + 1 + 1))) +
      (invSucc 0 + mq B') * invSucc ((B' + 1) * (B' + 1) * (2 * k + 1 + 1)) * (invSucc 0 + mq B'))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; iring)) ?_
  exact R.mul_le_mul_nonneg (R.ofQ_le (q_nsq_le B B' k)) (R.abs_nonneg _)

end Cx

end TDLean.Constructive
