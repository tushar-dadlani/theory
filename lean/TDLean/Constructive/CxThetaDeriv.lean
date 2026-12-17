/-
  TDLean.Constructive.CxThetaDeriv -- **the derivative of the elementary part `θ₀` of the Riemann–Siegel theta** (W600, Turing's
  bound TB3d).

  `θ(t) = θ₀(t) + Im ρ(w)` (`CxThetaRS.thetaRS_closed`) with the elementary
  `θ₀(t) = (t/4) log(1/16 + t²/4) − (t/2) log π − t/2 − ¼ arctan(2t)` (for `t > 0`, `π/2 − arctan(1/(2t)) = arctan(2t)`).
  Here `θ₀` is a function on all of `ℝ` through the clamped logarithm (`Cx.theta0R`), its derivative is assembled from the
  derivative rules -- the chain rule for a derivative on positives composed with a map into the positive region
  (`R.HasDerivOnPos.comp_pos`, the `CxLogDeriv` analogue of `R.HasDerivOnR.comp`), the product rule, `R.arctan_hasDeriv` --
  (`Cx.theta0R_hasDeriv`): `θ₀′(t) = ¼ log(1/16 + t²/4) + 2t²/(1 + 4t²) − ½ log π − ½ − ½/(1 + 4t²)`, i.e.
  `½ log(t/2π) + O(1/t²)`. Its monotonicity and the trapezoid bound for `θ₀` follow in the next module.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaRS
import TDLean.Constructive.DerivRules
import TDLean.Constructive.Arctan
import TDLean.Constructive.LogDeriv
import TDLean.Constructive.FTCPos
import TDLean.Constructive.CxTrapezoid
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- A ring identity on rational readings, with a fallback for identities that `simp` closes. -/
macro "qrng" : tactic =>
  `(tactic| first
    | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; iring)
    | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]))

namespace Cx

/-! ## The chain rule for a derivative on positives -/

/-- **`F ∘ K` for `F` differentiable on `[1/(c+1), ∞)` and `K` mapping into it**: the chain rule `R.HasDerivOnR.comp` with
  the two positivity side conditions supplied (`K` is bounded below by `1/(c+1)` on `|x| ≤ 2M`). -/
theorem R.HasDerivOnPos.comp_pos {F G K GK : R → R} {c M MF B : Nat} {ωF ωK : Nat → Nat}
    (hF : R.HasDerivOnPos F G c MF ωF) (hK : R.HasDerivOnR K GK M ωK)
    (hFe : ∀ a b, R.Eqv a b → R.Eqv (F a) (F b))
    (hKlo : ∀ x, R.Le (R.abs x) (R.ofQ (mq (2 * M))) → R.Le (R.ofQ (invSucc c)) (K x))
    (hKb : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (K x)) (R.ofQ (mq MF)))
    (hGb : ∀ y, R.Le (R.abs y) (R.ofQ (mq MF)) → R.Le (R.abs (G y)) (R.ofQ (mq B)))
    (hGK : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (GK x)) (R.ofQ (mq B)))
    (hMF : 1 ≤ MF) :
    R.HasDerivOnR (fun x => F (K x)) (fun x => G (K x) * GK x) M
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k x h hx hh hsm
  have hB := ofInt_nonneg B
  have DK := hK _ x h hx hh (R.small_mono hsm (Nat.le_add_right _ _))
  have hw := R.small_mono hsm (Nat.le_add_left ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) _)
  have dK : R.Eqv (K (x + h) + -K x) ((K (x + h) + -K x + -(GK x * h)) + GK x * h) :=
    RE.eqv [K (x + h), K x, GK x, h] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))
        (.mul (.var 2) (.var 3))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have hη1 := R.le_of_eqv_of_le (R.abs_respects dK) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add DK (R.abs_mul_le_of hB (hGK x hx))))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + mq B) := add_nonneg (invSucc_nonneg _) hB
  have hη2 : R.Le (R.abs (K (x + h) + -K x))
      (R.ofQ ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
        invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) := by
    refine R.le_trans (R.le_of_le_of_eqv hη1 ?_) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ cnn hw) ?_)
    · exact RE.eqv [h] (e1 := .add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (mq B)) (.abs (.var 0))))
        (e2 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B)) (.abs (.var 0))) fun v => by
        simp only [RE.ev]
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring
    · exact RE.eqv [] (e1 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + mq B))
          (.const (invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))))
        (e2 := .const ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
          invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) fun _ => Q.eqv_refl _
  have cη : Q.Le ((invSucc (B * (2 * k + 1 + 1)) + mq B) *
      invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))
      (invSucc (ωF ((B + 1) * (2 * k + 1 + 1)))) := by
    refine Q.le_trans (Q.mul_le_mul cnn (Q.add_le_add (invSucc_le_one _) (Q.le_refl _))
      (invSucc_nonneg _) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := B + 1) (Nat.le_succ _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    push_cast; iring
  have hηs := R.le_trans hη2 (R.ofQ_le cη)
  have hηM := R.le_trans hηs (R.ofQ_le (Q.le_trans (invSucc_le_one _)
    (ofInt_le (Int.ofNat_le.2 hMF))))
  have hy := hKb x hx
  -- positivity of `K x` and of `K (x + h) = K x + η`
  have hx2 : R.Le (R.abs x) (R.ofQ (mq (2 * M))) :=
    R.le_trans hx (R.ofQ_le (by unfold Q.Le; simp only [mq, ofInt]; push_cast; omega))
  have hxh2 : R.Le (R.abs (x + h)) (R.ofQ (mq (2 * M))) :=
    R.le_trans (R.abs_add_le x h) (R.le_of_le_of_eqv (R.add_le_add hx hh) (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]; push_cast; iring))))
  have hlo1 := hKlo x hx2
  have hlo2 : R.Le (R.ofQ (invSucc c)) (K x + (K (x + h) + -K x)) :=
    R.le_of_le_of_eqv (hKlo (x + h) hxh2) (RE.eqv [K (x + h), K x] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) (K x) (K (x + h) + -K x) hlo1 hlo2 hy hηM hηs
  have eK : R.Eqv (K (x + h)) (K x + (K (x + h) + -K x)) :=
    RE.eqv [K (x + h), K x] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  have e1 := R.add_respects (R.add_respects (hFe _ _ eK) (R.eqv_refl (-F (K x))))
    (R.eqv_refl (-((G (K x) * GK x) * h)))
  have e2 : R.Eqv (F (K x + (K (x + h) + -K x)) + -F (K x) + -((G (K x) * GK x) * h))
      ((F (K x + (K (x + h) + -K x)) + -F (K x) + -(G (K x) * (K (x + h) + -K x))) +
        G (K x) * (K (x + h) + -K x + -(GK x * h))) :=
    RE.eqv [F (K x + (K (x + h) + -K x)), F (K x), G (K x), K (x + h), K x, GK x, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 5)) (.var 6))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1)))
          (.neg (.mul (.var 2) (.add (.var 3) (.neg (.var 4))))))
        (.mul (.var 2) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6))))))
      fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have P1 := R.le_trans DF (R.mul_le_mul_ofQ (invSucc_nonneg _) hη1)
  have P2 := R.le_trans (R.abs_mul_le_of hB (hGb _ hy)) (R.mul_le_mul_ofQ hB DK)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans e1 e2))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le h (comp_K_le B k))
  exact RE.eqv [h]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))
          (.mul (.const (mq B)) (.abs (.var 0)))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0)))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) +
      mq B) + mq B * invSucc (B * (2 * k + 1 + 1)))) (.abs (.var 0))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-! ## `θ₀` and its derivative -/

/-- `v(t) = 1/16 + t²/4 = |w|²`. -/
def vq (t : R) : R := R.ofQ (invSucc 15) + R.ofQ (invSucc 3) * (t * t)

/-- **`θ₀` on all of `ℝ`**: `(t/4) log v(t) − (t/2) log π − t/2 − ¼ arctan(2t)`, with the logarithm clamped at `1/16`. -/
def theta0R (t : R) : R :=
  R.ofQ (invSucc 3) * (t * R.logC 15 (vq t)) + -(R.ofQ qhalf * R.lpi * t) + -(R.ofQ qhalf * t) +
    -(R.ofQ (invSucc 3) * R.arctan (R.ofQ 2 * t))

/-- The derivative, as the rules produce it. -/
def theta0R' (t : R) : R :=
  R.ofQ (invSucc 3) * (R.ofQ 1 * R.logC 15 (vq t) +
      t * (R.invC 15 (vq t) * (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * t + t * R.ofQ 1)))) +
    -(R.ofQ qhalf * R.lpi * R.ofQ 1) + -(R.ofQ qhalf * R.ofQ 1) +
    -(R.ofQ (invSucc 3) * (R.atanF (R.ofQ 2 * t) * (R.ofQ 2 * R.ofQ 1)))

theorem vq_nonneg (t : R) : R.Le (R.ofQ 0) (vq t) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.ofQ_le (invSucc_nonneg _)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg t)))

theorem vq_ge (t : R) : R.Le (R.ofQ (invSucc 15)) (vq t) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 15)) (e2 := .add (.const (invSucc 15)) (.const 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg t)))

/-- `|v(t)| ≤ M² + 1` for `|t| ≤ M`. -/
theorem vq_bound {M : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) : R.Le (R.abs (vq t)) (R.ofQ (mq (M * M + 1))) := by
  have hsq : R.Le (t * t) (R.ofQ (mq M) * R.ofQ (mq M)) :=
    R.le_of_eqv_of_le (R.eqv_symm (st_abs_sq t)) (rmul_le2 ht ht (R.le_trans (R.abs_nonneg t) ht) (R.abs_nonneg t))
  have h1 : R.Le (vq t) (R.ofQ (invSucc 15) + R.ofQ (invSucc 3) * (R.ofQ (mq M) * R.ofQ (mq M))) :=
    R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hsq)
  have h2 : Q.Le (invSucc 15 + invSucc 3 * (mq M * mq M)) (mq (M * M + 1)) := by
    unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast
    have hA : (0 : Int) ≤ (M : Int) * (M : Int) := Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg M)
    generalize ((M : Int) * (M : Int)) = A at hA ⊢
    omega
  refine R.le_of_eqv_of_le (R.abs_of_nonneg (vq_nonneg t)) (R.le_trans h1 ?_)
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mul2 _ _))))
    (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mul2 _ _))) R.ofQ_add))) (R.ofQ_le h2)

/-- `|½ t| ≤ 16 + M` for `|t| ≤ M` (the derivative of `v`). -/
theorem vq'_bound {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * x + x * R.ofQ 1))) (R.ofQ (mq (16 + M))) := by
  have e : R.Eqv (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * x + x * R.ofQ 1)) (R.ofQ qhalf * x) :=
    RE.eqv [x] (e1 := .add (.const 0) (.mul (.const (invSucc 3)) (.add (.mul (.const 1) (.var 0)) (.mul (.var 0) (.const 1)))))
      (e2 := .mul (.const qhalf) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, qhalf,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        Int.natCast_mul]; push_cast; iring
  have hq : Q.Le (qhalf * mq M) (mq (16 + M)) := by
    unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, qhalf]; push_cast; omega
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_ofQ_mul_le (by unfold qhalf Q.Le; decide) hx)
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le hq)))

/-- `|1/v · v′| ≤ 16 (16 + M)`. -/
theorem logv'_bound {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.invC 15 (vq x) * (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * x + x * R.ofQ 1))))
      (R.ofQ (mq (16 * (16 + M)))) :=
  R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2 (R.invC_bound 15 (vq x)) (vq'_bound hx)
    (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
      (R.ofQ_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring)))))

theorem mq_le_mq_q {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le; simp only [mq, ofInt]; push_cast; omega

/-- **`θ₀` has the derivative `θ₀′` on `|t| ≤ M`.** -/
theorem theta0R_hasDeriv {M : Nat} (hM : 1 ≤ M) : ∃ ω, R.HasDerivOnR theta0R theta0R' M ω := by
  have hid := R.HasDerivOnR.id M fun k => k
  obtain ⟨ωs, hsq⟩ := R.sq_hasDeriv hM
  have hv := R.HasDerivOnR.add (R.HasDerivOnR.const (R.ofQ (invSucc 15)) M fun k => k)
    (R.HasDerivOnR.const_mul (R.ofQ (invSucc 3)) hsq)
  have hlog := R.HasDerivOnPos.comp_pos (c := 15) (MF := M * M + 1) (B := 16 + M) (R.log_hasDeriv 15 (M * M + 1)) hv
    (fun _ _ e => R.logC_respects 15 e) (fun x _ => vq_ge x) (fun x hx => vq_bound hx)
    (fun y _ => R.le_trans (R.invC_bound 15 y) (R.ofQ_le (mq_le_mq_q (by omega)))) (fun x hx => vq'_bound hx) (by omega)
  have hF1 : ∀ x h : R, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs h) (R.ofQ (mq M)) →
      R.Le (R.abs (x + h)) (R.ofQ (mq (lgA (M * M + 1 + 5) 15 + 16 * (16 + M) + 2 * M + 1))) := fun x h hx hh => by
    have h2 : R.Le (R.abs (x + h)) (R.ofQ (mq (2 * M))) := R.le_trans (R.abs_add_le x h) (R.le_of_le_of_eqv (R.add_le_add hx hh)
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]; push_cast; iring))))
    exact R.le_trans h2 (R.ofQ_le (mq_le_mq_q (by omega)))
  have hA := R.HasDerivOnR.mul (B := lgA (M * M + 1 + 5) 15 + 16 * (16 + M) + 2 * M + 1) hid hlog hF1
    (fun x hx => R.le_trans (R.logC_bound 15 (M * M + 1) (vq_bound hx)) (R.ofQ_le (mq_le_mq_q (by omega))))
    (fun _ _ => R.le_trans (R.abs_ofQ_le (by decide : Q.Le (Q.abs 1) (mq 1))) (R.ofQ_le (mq_le_mq_q (by omega))))
    (fun x hx => R.le_trans (logv'_bound hx) (R.ofQ_le (mq_le_mq_q (by omega))))
  obtain ⟨ωa, hat⟩ := R.arctan_hasDeriv (M := 2 * M) (by omega)
  have h2M : Q.Le (2 * mq M) (mq (2 * M)) := by
    unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
    push_cast; omega
  have harc := R.HasDerivOnR.comp (MF := 2 * M) (B := 2) hat (R.HasDerivOnR.const_mul (R.ofQ 2) hid)
    (fun _ _ e => R.arctan_respects e)
    (fun x hx => R.le_trans (R.abs_ofQ_mul_le (by decide) hx) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le h2M)))
    (fun y _ => R.le_trans (R.invC_bound 0 _) (R.ofQ_le (mq_le_mq_q (by omega))))
    (fun _ _ => R.abs_ofQ_le (by decide : Q.Le (Q.abs (2 * 1)) (mq 2))) (by omega)
  exact ⟨_, R.HasDerivOnR.add (R.HasDerivOnR.add (R.HasDerivOnR.add (R.HasDerivOnR.const_mul (R.ofQ (invSucc 3)) hA)
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul (R.ofQ qhalf * R.lpi) hid)))
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul (R.ofQ qhalf) hid)))
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul (R.ofQ (invSucc 3)) harc))⟩

/-! ## `θ₀′` is nondecreasing on `t ≥ 0` -/

/-- Cancelling a positive factor: `E·P ≤ E·Q ⇒ P ≤ Q`. -/
theorem R.le_of_mul_le_mul_pos {E P Q : R} (hE : R.PosBound E) (h : R.Le (E * P) (E * Q)) : R.Le P Q := by
  have hi := R.inv_nonneg E hE
  have h1 := R.mul_le_mul_left' hi h
  have e : ∀ X : R, R.Eqv (R.inv E hE * (E * X)) X := fun X =>
    R.eqv_trans (RE.eqv [R.inv E hE, E, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
      fun v => by qrng) (R.eqv_trans (R.mul_respects (R.mul_inv E hE) (R.eqv_refl _))
      (RE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrng))
  exact R.le_of_eqv_of_le (R.eqv_symm (e P)) (R.le_of_le_of_eqv h1 (e Q))

/-- The positivity witness of `v(t)`. -/
def vq_pb (t : R) : R.PosBound (vq t) := R.posBound_of_ge 15 (vq_ge t)

/-- The clamped logarithm of `v` is the logarithm. -/
theorem logC_vq (t : R) : R.Eqv (R.logC 15 (vq t)) (R.log (vq t) (vq_pb t)) :=
  R.log_respects _ _ (R.clamp_eqv (vq_ge t))

/-- The clamped reciprocal of `v` is the reciprocal: `v · invC v = 1`. -/
theorem vq_mul_invC (t : R) : R.Eqv (vq t * R.invC 15 (vq t)) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv (vq_ge t))) (R.eqv_refl _)) (R.mul_inv _ _)

/-- `v` is nondecreasing on `t ≥ 0`. -/
theorem vq_mono {u v : R} (hu : R.Le (R.ofQ 0) u) (huv : R.Le u v) : R.Le (vq u) (vq v) :=
  R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (rmul_le2 huv huv (R.le_trans hu huv) hu))

/-- `x² · (1/v(x))` is nondecreasing on `x ≥ 0` (`v(x) = 1/16 + x²/4`). -/
theorem sq_invv_mono {u v : R} (hu : R.Le (R.ofQ 0) u) (huv : R.Le u v) :
    R.Le (u * u * R.invC 15 (vq u)) (v * v * R.invC 15 (vq v)) := by
  have hv0 : R.Le (R.ofQ 0) v := R.le_trans hu huv
  have hsq : R.Le (u * u) (v * v) := rmul_le2 huv huv hv0 hu
  have pbE : R.PosBound (vq u * vq v) := R.PosBound.mul (vq_pb u) (vq_pb v)
  refine R.le_of_mul_le_mul_pos pbE ?_
  -- `(vu vv)(u² iu) = u² vv`, `(vu vv)(v² iv) = v² vu`
  have e1 : R.Eqv (vq u * vq v * (u * u * R.invC 15 (vq u))) (u * u * vq v) :=
    R.eqv_trans (RE.eqv [vq u, vq v, u, R.invC 15 (vq u)] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 3)))
      (e2 := .mul (.mul (.mul (.var 2) (.var 2)) (.var 1)) (.mul (.var 0) (.var 3))) fun w => by qrng)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (vq_mul_invC u)) (RE.eqv [u * u * vq v] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun w => by qrng))
  have e2 : R.Eqv (vq u * vq v * (v * v * R.invC 15 (vq v))) (v * v * vq u) :=
    R.eqv_trans (RE.eqv [vq u, vq v, v, R.invC 15 (vq v)] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 3)))
      (e2 := .mul (.mul (.mul (.var 2) (.var 2)) (.var 0)) (.mul (.var 1) (.var 3))) fun w => by qrng)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (vq_mul_invC v)) (RE.eqv [v * v * vq u] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun w => by qrng))
  -- `u² v(v) ≤ v² v(u)`: the difference is `(v² − u²)/16`
  have key : R.Le (u * u * vq v) (v * v * vq u) := by
    have h16 : R.Le (R.ofQ (invSucc 15) * (u * u)) (R.ofQ (invSucc 15) * (v * v)) :=
      R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hsq
    refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv (R.add_le_add h16 (R.le_refl (R.ofQ (invSucc 3) * (u * u * (v * v))))) ?_)
    · exact RE.eqv [u, v] (e1 := .mul (.mul (.var 0) (.var 0)) (.add (.const (invSucc 15)) (.mul (.const (invSucc 3)) (.mul (.var 1) (.var 1)))))
        (e2 := .add (.mul (.const (invSucc 15)) (.mul (.var 0) (.var 0))) (.mul (.const (invSucc 3)) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))
        fun w => by qrng
    · exact RE.eqv [u, v] (e1 := .add (.mul (.const (invSucc 15)) (.mul (.var 1) (.var 1))) (.mul (.const (invSucc 3)) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))
        (e2 := .mul (.mul (.var 1) (.var 1)) (.add (.const (invSucc 15)) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0)))))
        fun w => by qrng
  exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv key (R.eqv_symm e2))

/-- `1 + (2t)²` and its positivity. -/
def dq (t : R) : R := R.ofQ 1 + R.ofQ 2 * t * (R.ofQ 2 * t)

theorem dq_ge (t : R) : R.Le (R.ofQ (invSucc 0)) (dq t) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 1) (.const 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

def dq_pb (t : R) : R.PosBound (dq t) := R.posBound_of_ge 0 (dq_ge t)

theorem dq_mul_invC (t : R) : R.Eqv (dq t * R.invC 0 (dq t)) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv (dq_ge t))) (R.eqv_refl _)) (R.mul_inv _ _)

/-- `arctan′(2t) = 1/(1 + 4t²)` is nonincreasing on `t ≥ 0`. -/
theorem atanF_anti {u v : R} (hu : R.Le (R.ofQ 0) u) (huv : R.Le u v) :
    R.Le (R.atanF (R.ofQ 2 * v)) (R.atanF (R.ofQ 2 * u)) := by
  have hv0 : R.Le (R.ofQ 0) v := R.le_trans hu huv
  have hsq : R.Le (u * u) (v * v) := rmul_le2 huv huv hv0 hu
  have hd : R.Le (dq u) (dq v) := by
    refine R.add_le_add (R.le_refl _) ?_
    refine R.le_of_eqv_of_le (RE.eqv [u] (e1 := .mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))) (e2 := .mul (.const 4) (.mul (.var 0) (.var 0)))
      fun w => by qrng) (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (by decide)) hsq)
      (RE.eqv [v] (e1 := .mul (.const 4) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))) fun w => by qrng))
  have pbE : R.PosBound (dq u * dq v) := R.PosBound.mul (dq_pb u) (dq_pb v)
  show R.Le (R.invC 0 (dq v)) (R.invC 0 (dq u))
  refine R.le_of_mul_le_mul_pos pbE ?_
  have e1 : R.Eqv (dq u * dq v * R.invC 0 (dq v)) (dq u) :=
    R.eqv_trans (RE.eqv [dq u, dq v, R.invC 0 (dq v)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      fun w => by qrng) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (dq_mul_invC v)) (RE.eqv [dq u] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun w => by qrng))
  have e2 : R.Eqv (dq u * dq v * R.invC 0 (dq u)) (dq v) :=
    R.eqv_trans (RE.eqv [dq u, dq v, R.invC 0 (dq u)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun w => by qrng) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (dq_mul_invC u)) (RE.eqv [dq v] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun w => by qrng))
  exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv hd (R.eqv_symm e2))

/-- **`θ₀′` is nondecreasing on `t ≥ 0`.** -/
theorem theta0R'_mono {u v : R} (hu : R.Le (R.ofQ 0) u) (huv : R.Le u v) : R.Le (theta0R' u) (theta0R' v) := by
  have hL : R.Le (R.logC 15 (vq u)) (R.logC 15 (vq v)) :=
    R.le_of_eqv_of_le (logC_vq u) (R.le_of_le_of_eqv (R.log_mono (vq_pb v) (vq_pb u) (vq_mono hu huv)) (R.eqv_symm (logC_vq v)))
  have hT : R.Le (u * (R.invC 15 (vq u) * (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * u + u * R.ofQ 1))))
      (v * (R.invC 15 (vq v) * (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * v + v * R.ofQ 1)))) := by
    have e : ∀ x : R, R.Eqv (x * (R.invC 15 (vq x) * (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * x + x * R.ofQ 1))))
        (R.ofQ qhalf * (x * x * R.invC 15 (vq x))) := fun x =>
      RE.eqv [x, R.invC 15 (vq x)] (e1 := .mul (.var 0) (.mul (.var 1) (.add (.const 0) (.mul (.const (invSucc 3)) (.add (.mul (.const 1) (.var 0)) (.mul (.var 0) (.const 1)))))))
        (e2 := .mul (.const qhalf) (.mul (.mul (.var 0) (.var 0)) (.var 1))) fun w => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, qhalf, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring
    exact R.le_of_eqv_of_le (e u) (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (by unfold qhalf Q.Le; decide)) (sq_invv_mono hu huv))
      (R.eqv_symm (e v)))
  have hA := atanF_anti hu huv
  unfold theta0R'
  refine R.add_le_add (R.add_le_add (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
    (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hL) hT)) (R.le_refl _)) (R.le_refl _)) ?_
  exact R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.mul_le_mul_nonneg hA
    (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (2 * 1))) (R.le_of_eqv (ofQ_mul2 _ _)))))

/-! ## `θ₀` is Lipschitz, hence uniformly continuous -/

/-- `log π ≤ 2`, from the exponential enclosure. -/
theorem lpi_le_two : R.Le R.lpi (R.ofQ 2) := lpi_hi (K := kE 2) (by decide +kernel) (by decide +kernel)

/-- `|log π| ≤ 2`. -/
theorem abs_lpi_le_two : R.Le (R.abs R.lpi) (R.ofQ 2) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg R.lpi_nonneg) lpi_le_two

theorem abs_ofQ_nn {q : Q} (h : Q.Le 0 q) : R.Le (R.abs (R.ofQ q)) (R.ofQ q) :=
  R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg h))

/-- The Lipschitz constant of `θ₀` on `|t| ≤ M`. -/
abbrev thB (M : Nat) : Nat := lgA (M * M + 1 + 5) 15 + M * (16 * (16 + M)) + 4

/-- **`|θ₀′| ≤ thB M` on `|t| ≤ M`.** -/
theorem theta0R'_bound {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs (theta0R' x)) (R.ofQ (mq (thB M))) := by
  have hq4 : Q.Le 0 (invSucc 3) := invSucc_nonneg 3
  have hqh : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have hL : R.Le (R.abs (R.ofQ 1 * R.logC 15 (vq x))) (R.ofQ (mq (lgA (M * M + 1 + 5) 15))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.logC 15 (vq x)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun w => by qrng))
      (R.logC_bound 15 (M * M + 1) (vq_bound hx))
  have hT : R.Le (R.abs (x * (R.invC 15 (vq x) * (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * x + x * R.ofQ 1)))))
      (R.ofQ (mq (M * (16 * (16 + M))))) :=
    R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2 hx (logv'_bound hx) (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring)))))
  have h21 : R.Le (R.abs (R.ofQ 2 * R.ofQ 1)) (R.ofQ 2) :=
    R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (ofQ_mul2 2 1)))
      (R.le_trans (abs_ofQ_nn (q := 2 * 1) (by decide)) (R.ofQ_le (by decide)))
  have hA : R.Le (R.abs (R.atanF (R.ofQ 2 * x) * (R.ofQ 2 * R.ofQ 1))) (R.ofQ 2) :=
    R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2 (R.invC_bound 0 _) h21 (R.ofQ_le (by decide)) (R.abs_nonneg _))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by unfold Q.Eqv; decide)))))
  -- the four pieces
  have p1 : R.Le (R.abs (R.ofQ (invSucc 3) * (R.ofQ 1 * R.logC 15 (vq x) +
      x * (R.invC 15 (vq x) * (R.ofQ 0 + R.ofQ (invSucc 3) * (R.ofQ 1 * x + x * R.ofQ 1))))))
      (R.ofQ (invSucc 3 * (mq (lgA (M * M + 1 + 5) 15) + mq (M * (16 * (16 + M)))))) :=
    R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2 (abs_ofQ_nn hq4) (R.le_trans (R.abs_add_le _ _) (R.add_le_add hL hT))
      (R.ofQ_le hq4) (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.ofQ_add) (R.eqv_symm (ofQ_mul2 _ _)))))
  have p2 : R.Le (R.abs (-(R.ofQ qhalf * R.lpi * R.ofQ 1))) (R.ofQ 1) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _)) ?_
    refine R.le_trans (rmul_le2 (R.le_of_eqv (R.abs_mul_eqv _ _)) (abs_ofQ_nn (q := 1) (by decide))
      (R.mul_nonneg (R.abs_nonneg _) (R.abs_nonneg _)) (R.abs_nonneg _)) ?_
    refine R.le_trans (rmul_le2 (rmul_le2 (abs_ofQ_nn hqh) abs_lpi_le_two (R.ofQ_le hqh) (R.abs_nonneg _)) (R.le_refl _)
      (R.mul_nonneg (R.ofQ_le hqh) (R.ofQ_le (by decide))) (R.ofQ_le (by decide))) ?_
    exact R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_refl _)) (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
      (R.ofQ_eqv (by unfold qhalf Q.Eqv; decide))))
  have p3 : R.Le (R.abs (-(R.ofQ qhalf * R.ofQ 1))) (R.ofQ qhalf) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_respects (R.eqv_symm (ofQ_mul2 _ _))))
      (R.le_trans (abs_ofQ_nn (q := qhalf * 1) (Q.mul_nonneg hqh (by decide))) (R.ofQ_le (by unfold qhalf Q.Le; decide)))
  have p4 : R.Le (R.abs (-(R.ofQ (invSucc 3) * (R.atanF (R.ofQ 2 * x) * (R.ofQ 2 * R.ofQ 1))))) (R.ofQ qhalf) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _)) ?_
    refine R.le_trans (rmul_le2 (abs_ofQ_nn hq4) hA (R.ofQ_le hq4) (R.abs_nonneg _)) ?_
    exact R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by unfold qhalf Q.Eqv; decide)))
  have hsum : Q.Le (invSucc 3 * (mq (lgA (M * M + 1 + 5) 15) + mq (M * (16 * (16 + M)))) + 1 + qhalf + qhalf) (mq (thB M)) := by
    unfold thB qhalf Q.Le
    simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]
    push_cast
    have hA : (0 : Int) ≤ (lgA (M * M + 1 + 5) 15 : Int) := Int.natCast_nonneg _
    have hB : (0 : Int) ≤ (M : Int) * (16 * (16 + (M : Int))) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    generalize (lgA (M * M + 1 + 5) 15 : Int) = A at hA ⊢
    generalize (M : Int) * (16 * (16 + (M : Int))) = B at hB ⊢
    omega
  unfold theta0R'
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add p1 p2)) p3)) p4) ?_)
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_refl _))
    (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add))) (R.ofQ_le hsum)

/-! ## Uniform continuity and the trapezoid bound for `θ₀` -/

theorem vq_respects {u v : R} (e : R.Eqv u v) : R.Eqv (vq u) (vq v) :=
  R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects e e))

theorem theta0R_respects {u v : R} (e : R.Eqv u v) : R.Eqv (theta0R u) (theta0R v) :=
  R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects e (R.logC_respects 15 (vq_respects e))))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) e))) (R.neg_respects (R.mul_respects (R.eqv_refl _) e)))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.arctan_respects (R.mul_respects (R.eqv_refl _) e))))

/-- **`θ₀` is Lipschitz with constant `thB M` on `|t| ≤ M`.** -/
theorem theta0R_lip {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (theta0R y + -theta0R x)) (R.ofQ (mq (thB M)) * R.abs (y + -x)) := by
  obtain ⟨ω, hD⟩ := theta0R_hasDeriv hM
  exact R.mean_value_le hD (fun e => theta0R_respects e) (fun z hz => theta0R'_bound hz) (ofInt_nonneg _) hM hx hy

/-- A Lipschitz function is uniformly continuous, with the modulus `k ↦ B (k + 1)`. -/
theorem R.ucOn_of_lip {F : R → R} {M B : Nat}
    (hlip : ∀ x y, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs y) (R.ofQ (mq M)) →
      R.Le (R.abs (F x + -F y)) (R.ofQ (mq B) * R.abs (x + -y))) :
    R.UCOn F M (fun k => B * (k + 1)) := fun k x y hx hy hxy => by
  have hq : Q.Le (mq B * invSucc (B * (k + 1))) (invSucc k) := by
    unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast
    simp only [Int.mul_one, Int.one_mul]
    generalize (B : Int) * ((k : Int) + 1) = C
    omega
  exact R.le_trans (hlip x y hx hy) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hxy)
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le hq)))

/-- `θ₀` is uniformly continuous on `|t| ≤ M`. -/
theorem theta0R_ucOn {M : Nat} (hM : 1 ≤ M) : R.UCOn theta0R M (fun k => thB M * (k + 1)) :=
  R.ucOn_of_lip fun x y hx hy => theta0R_lip hM hy hx

/-- `c · θ₀` is Lipschitz with constant `⌈|c|⌉ · thB M`. -/
theorem theta0R_scaled_ucOn {M : Nat} (hM : 1 ≤ M) (c : Q) :
    R.UCOn (fun t => R.ofQ c * theta0R t) M (fun k => ceilQ (Q.abs c) * thB M * (k + 1)) :=
  R.ucOn_of_lip fun x y hx hy => by
    have h := theta0R_lip hM hy hx
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ c, theta0R x, theta0R y]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
      fun w => by qrng)) (R.abs_mul_eqv _ _)) ?_
    refine R.le_trans (rmul_le2 (R.abs_ofQ_le (Q.le_ceil _)) h (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) ?_
    exact R.le_of_eqv (R.eqv_trans (RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (mq (ceilQ (Q.abs c)))) (.mul (.const (mq (thB M))) (.var 0)))
      (e2 := .mul (.mul (.const (mq (ceilQ (Q.abs c)))) (.const (mq (thB M)))) (.var 0)) fun w => by qrng)
      (R.mul_respects (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring))) (R.eqv_refl _)))

/-- `θ₀(0) = 0`. -/
theorem theta0R_zero : R.Eqv (theta0R (R.ofQ 0)) (R.ofQ 0) := by
  unfold theta0R
  have ha : R.Eqv (R.arctan (R.ofQ 2 * R.ofQ 0)) (R.ofQ 0) :=
    R.eqv_trans (R.arctan_respects (RE.eqv [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) fun w => by
      simp only [RE.ev]; unfold Q.Eqv; decide)) R.arctan_zero
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) ha))) ?_
  exact RE.eqv [R.logC 15 (vq (R.ofQ 0)), R.lpi] (e1 := .add (.add (.add (.mul (.const (invSucc 3)) (.mul (.const 0) (.var 0)))
      (.neg (.mul (.mul (.const qhalf) (.var 1)) (.const 0)))) (.neg (.mul (.const qhalf) (.const 0)))) (.neg (.mul (.const (invSucc 3)) (.const 0))))
    (e2 := .const 0) fun w => by qrng

/-- `|θ₀ t| ≤ thB M · M` on `|t| ≤ M`. -/
theorem theta0R_bound {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (theta0R x)) (R.ofQ (mq (thB M * M))) := by
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq M)) := R.le_trans (abs_ofQ_nn (q := 0) (Q.le_refl 0)) (R.ofQ_le (ofInt_nonneg M))
  have h := theta0R_lip hM h0 hx
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects theta0R_zero))
    (RE.eqv [theta0R x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun w => by qrng)))) (R.le_trans h ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) fun w => by qrng)) hx)) ?_
  exact R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring)))

/-- The chord of `θ₀` over `[a, b]` is Lipschitz, hence uniformly continuous. -/
theorem theta0R_chord_ucOn {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.UCOn (fun t => theta0R (R.ofQ a) * (R.ofQ b + -t) + theta0R (R.ofQ b) * (t + -R.ofQ a)) M
      (fun k => 2 * (thB M * M) * (k + 1)) :=
  R.ucOn_of_lip fun x y _ _ => by
    have hA := theta0R_bound hM (R.abs_ofQ_le ha)
    have hB := theta0R_bound hM (R.abs_ofQ_le hb)
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [theta0R (R.ofQ a), theta0R (R.ofQ b), x, y]
      (e1 := .add (.add (.mul (.var 0) (.add (.const b) (.neg (.var 2)))) (.mul (.var 1) (.add (.var 2) (.neg (.const a)))))
        (.neg (.add (.mul (.var 0) (.add (.const b) (.neg (.var 3)))) (.mul (.var 1) (.add (.var 3) (.neg (.const a)))))))
      (e2 := .mul (.add (.var 1) (.neg (.var 0))) (.add (.var 2) (.neg (.var 3)))) fun w => by qrng)) ?_
    refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.mul_le_mul_nonneg ?_ (R.abs_nonneg _))
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hB (R.le_of_eqv_of_le (R.abs_neg_eqv _) hA)) ?_)
    exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring)))

/-- **The trapezoid bound for `θ₀`** on a rational interval `[a, b] ⊂ [0, M]`:
  `∫ₐᵇ (b − a) θ₀ ≤ ½ (b − a)² (θ₀ a + θ₀ b)`. -/
theorem theta0R_trapezoid {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (h0 : Q.Le 0 a) (hab : Q.Le a b) :
    R.Le (R.integral (theta0R_scaled_ucOn hM (b - a)) ha hb)
      (R.ofQ qhalf * (R.ofQ ((b - a) * (b - a)) * (theta0R (R.ofQ a) + theta0R (R.ofQ b)))) := by
  obtain ⟨ω, hD⟩ := theta0R_hasDeriv hM
  exact R.integral_le_trapezoid hD (fun e => theta0R_respects e) hM ha hb hab
    (fun u v _ _ hau huv _ => theta0R'_mono (R.le_trans (R.ofQ_le h0) hau) huv)
    (theta0R_scaled_ucOn hM (b - a)) (theta0R_chord_ucOn hM ha hb)

end Cx

end TDLean.Constructive
