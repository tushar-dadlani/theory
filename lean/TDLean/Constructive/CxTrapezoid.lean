/-
  TDLean.Constructive.CxTrapezoid -- **the trapezoid bound for a function with a nondecreasing derivative** (W599, Turing's bound
  TB3c): `(b − a) ∫ₐᵇ F ≤ ½ (b − a)² (F a + F b)`.

  The chord inequality of `CxMeanValue2` holds at every point of `[a, b]`, so the Riemann sums compare (`R.integral_mono'`,
  the interval version of `CxIntMono.R.integral_mono`, through the partition points `R.pt a b N i ∈ [a, b]`), and the chord's
  integral is evaluated by the fundamental theorem (`R.integral_eq_of_deriv`) with the antiderivative
  `F a (b t − t²/2) + F b (t²/2 − a t)` (`R.sq_hasDeriv`: `(t²)′ = 2t` from the product rule). The uniform continuity of the two
  integrands is taken as data (for `θ` it comes from an explicit Lipschitz constant).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeanValue2
import TDLean.Constructive.CxIntMono
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Partition points lie in the interval -/

theorem R.pt_ge {a b : Q} (hab : Q.Le a b) (N i : Nat) : Q.Le a (R.pt a b N i) :=
  Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (step_nonneg hab N))

theorem R.pt_le {a b : Q} (hab : Q.Le a b) {N i : Nat} (hi : i ≤ N + 1) : Q.Le (R.pt a b N i) b := by
  have h1 : Q.Le (ofInt (i : Int) * invSucc N) 1 := by
    unfold Q.Le; simp only [mul_num, mul_den, ofInt, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have h2 : Q.Le (ofInt (i : Int) * R.step a b N) (1 * (b - a)) := by
    have e : Q.Eqv (ofInt (i : Int) * R.step a b N) ((ofInt (i : Int) * invSucc N) * (b - a)) := by
      unfold R.step Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    refine Q.le_of_eqv_of_le (Q.eqv_symm e) ?_
    exact Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) h1 (Q.sub_nonneg' hab) (Q.le_refl _)
  refine Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl a) h2) ?_
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, sub_def, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- Riemann sums compare when `f ≤ g` at the rational points of `[a, b]`. -/
theorem R.RS_le_RS' {f g : R → R} {a b : Q} (hab : Q.Le a b) (N : Nat)
    (h : ∀ q, Q.Le a q → Q.Le q b → R.Le (f (R.ofQ q)) (g (R.ofQ q))) : R.Le (R.RS f a b N) (R.RS g a b N) :=
  R.sumR_le fun i hi => R.mul_le_mul_nonneg (h _ (R.pt_ge hab N i) (R.pt_le hab (Nat.le_succ_of_le hi)))
    (R.ofQ_le (step_nonneg hab N))

/-- **`f ≤ g` on `[a, b]` ⇒ `∫ₐᵇ f ≤ ∫ₐᵇ g`.** -/
theorem R.integral_mono' {f g : R → R} {M : Nat} {ωf ωg : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b)
    (h : ∀ q, Q.Le a q → Q.Le q b → R.Le (f (R.ofQ q)) (g (R.ofQ q))) :
    R.Le (R.integral hf ha hb) (R.integral hg ha hb) := by
  have sf := R.integral_spec hf ha hb
  have sg := R.integral_spec hg ha hb
  refine R.le_of_le_add_small (c := 2 * ceilQ (Q.abs (b - a))) fun n => ?_
  have m1 := mesh_le a b (N := ceilQ (Q.abs (b - a)) * (ωf (2 * n + 1) + ωg (2 * n + 1) + 1)) (d := ωf (2 * n + 1)) (by
    have := Nat.mul_le_mul_left (ceilQ (Q.abs (b - a))) (show ωf (2 * n + 1) + 1 ≤ ωf (2 * n + 1) + ωg (2 * n + 1) + 1 by omega)
    omega)
  have m2 := mesh_le a b (N := ceilQ (Q.abs (b - a)) * (ωf (2 * n + 1) + ωg (2 * n + 1) + 1)) (d := ωg (2 * n + 1)) (by
    have := Nat.mul_le_mul_left (ceilQ (Q.abs (b - a))) (show ωg (2 * n + 1) + 1 ≤ ωf (2 * n + 1) + ωg (2 * n + 1) + 1 by omega)
    omega)
  have e1 := sf n _ m1
  have e2 := sg n _ m2
  have hRS := R.RS_le_RS' hab (ceilQ (Q.abs (b - a)) * (ωf (2 * n + 1) + ωg (2 * n + 1) + 1)) h
  have h1 := R.le_of_abs_add e1
  have h2 := R.le_of_abs_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) e2)
  have hee : Q.Le (invSucc n * Q.abs (b - a) + invSucc n * Q.abs (b - a)) (ofInt ((2 * ceilQ (Q.abs (b - a)) : Nat) : Int) * invSucc n) := by
    have hc : Q.Le (invSucc n * Q.abs (b - a)) (invSucc n * mq (ceilQ (Q.abs (b - a)))) :=
      Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _) (abs_nonneg _) (Q.le_ceil _)
    refine Q.le_trans (Q.add_le_add hc hc) (Q.le_of_eqv ?_)
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)
  refine R.le_trans h1 (R.le_trans (R.add_le_add hRS (R.le_refl _)) (R.le_trans (R.add_le_add h2 (R.le_refl _)) ?_))
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.integral hg ha hb, R.ofQ (invSucc n * Q.abs (b - a))]
    (e1 := .add (.add (.var 0) (.var 1)) (.var 1)) (e2 := .add (.var 0) (.add (.var 1) (.var 1))) fun v => by qrng))
    (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hee)))

/-! ## The square and the chord's antiderivative -/

/-- `(t²)′ = 1·t + t·1` on `|t| ≤ M`. -/
theorem R.sq_hasDeriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (fun t => t * t) (fun t => R.ofQ 1 * t + t * R.ofQ 1) M ω := by
  have hM2 : Q.Le (mq M) (mq (2 * M)) := by
    unfold Q.Le; simp only [mq, ofInt]; push_cast; omega
  have h12 : Q.Le (Q.abs 1) (mq (2 * M)) := by
    unfold Q.Le; simp only [mq, ofInt, Q.abs, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hb : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs x) (R.ofQ (mq (2 * M))) := fun x hx =>
    R.le_trans hx (R.ofQ_le hM2)
  have h1 : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq (2 * M))) := fun _ _ =>
    R.abs_ofQ_le h12
  exact ⟨_, R.HasDerivOnR.mul (B := 2 * M) (R.HasDerivOnR.id M fun k => k) (R.HasDerivOnR.id M fun k => k)
    (fun x h hx hh => R.le_trans (R.abs_add_le x h) (R.le_of_le_of_eqv (R.add_le_add hx hh)
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))))
    hb h1 h1⟩

/-- The chord `F a (b − t) + F b (t − a)` as the derivative of `F a (b t − t²/2) + F b (t²/2 − a t)`. -/
theorem R.chord_hasDeriv {M : Nat} (hM : 1 ≤ M) (Fa Fb : R) (a b : Q) :
    ∃ ω, R.HasDerivOnR (fun t => Fa * (R.ofQ b * t + -(R.ofQ qhalf * (t * t))) + Fb * (R.ofQ qhalf * (t * t) + -(R.ofQ a * t)))
      (fun t => Fa * (R.ofQ b + -t) + Fb * (t + -R.ofQ a)) M ω := by
  have hid := R.HasDerivOnR.id M fun k => k
  obtain ⟨ωs, hsq⟩ := R.sq_hasDeriv hM
  have D := R.HasDerivOnR.add (R.HasDerivOnR.const_mul Fa (R.HasDerivOnR.add (R.HasDerivOnR.const_mul (R.ofQ b) hid)
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul (R.ofQ qhalf) hsq))))
    (R.HasDerivOnR.const_mul Fb (R.HasDerivOnR.add (R.HasDerivOnR.const_mul (R.ofQ qhalf) hsq)
      (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul (R.ofQ a) hid))))
  refine ⟨_, R.HasDerivOnR.congr D fun t => ?_⟩
  exact RE.eqv [Fa, Fb, t] (e1 := .add (.mul (.var 0) (.add (.mul (.const b) (.const 1)) (.neg (.mul (.const qhalf) (.add (.mul (.const 1) (.var 2)) (.mul (.var 2) (.const 1)))))))
    (.mul (.var 1) (.add (.mul (.const qhalf) (.add (.mul (.const 1) (.var 2)) (.mul (.var 2) (.const 1)))) (.neg (.mul (.const a) (.const 1))))))
    (e2 := .add (.mul (.var 0) (.add (.const b) (.neg (.var 2)))) (.mul (.var 1) (.add (.var 2) (.neg (.const a))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, qhalf,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The trapezoid bound**: for `F` with a nondecreasing derivative on `[a, b]`,
  `(b − a) ∫ₐᵇ F ≤ ½ (b − a)² (F a + F b)`. The integrands' uniform continuity is supplied. -/
theorem R.integral_le_trapezoid {F F' : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F F' M ω)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b)
    (hmono : ∀ u v, R.Le (R.abs u) (R.ofQ (mq M)) → R.Le (R.abs v) (R.ofQ (mq M)) → R.Le (R.ofQ a) u → R.Le u v →
      R.Le v (R.ofQ b) → R.Le (F' u) (F' v))
    {ω1 ω2 : Nat → Nat} (hU1 : R.UCOn (fun t => R.ofQ (b - a) * F t) M ω1)
    (hU2 : R.UCOn (fun t => F (R.ofQ a) * (R.ofQ b + -t) + F (R.ofQ b) * (t + -R.ofQ a)) M ω2) :
    R.Le (R.integral hU1 ha hb)
      (R.ofQ qhalf * (R.ofQ ((b - a) * (b - a)) * (F (R.ofQ a) + F (R.ofQ b)))) := by
  have hpt : ∀ q, Q.Le a q → Q.Le q b →
      R.Le (R.ofQ (b - a) * F (R.ofQ q)) (F (R.ofQ a) * (R.ofQ b + -R.ofQ q) + F (R.ofQ b) * (R.ofQ q + -R.ofQ a)) := fun q hq1 hq2 => by
    have hc := R.chord_of_deriv_mono hF hFr hM (R.abs_ofQ_le ha) (R.abs_ofQ_le hb) (R.ofQ_le hq1) (R.ofQ_le hq2) hmono
    refine R.le_of_eqv_of_le ?_ hc
    exact RE.eqv [F (R.ofQ q)] (e1 := .mul (.const (b - a)) (.var 0)) (e2 := .mul (.var 0) (.add (.const b) (.neg (.const a))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, sub_def,
        Int.natCast_mul]; first | iring | (push_cast; iring)
  have hmon := R.integral_mono' hU1 hU2 ha hb hab hpt
  obtain ⟨ωL, hL⟩ := R.chord_hasDeriv hM (F (R.ofQ a)) (F (R.ofQ b)) a b
  have hLe : ∀ x y, R.Eqv x y → R.Eqv (F (R.ofQ a) * (R.ofQ b * x + -(R.ofQ qhalf * (x * x))) +
      F (R.ofQ b) * (R.ofQ qhalf * (x * x) + -(R.ofQ a * x)))
      (F (R.ofQ a) * (R.ofQ b * y + -(R.ofQ qhalf * (y * y))) + F (R.ofQ b) * (R.ofQ qhalf * (y * y) + -(R.ofQ a * y))) :=
    fun x y e => R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) e)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects e e)))))
      (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects e e))
        (R.neg_respects (R.mul_respects (R.eqv_refl _) e))))
  have hval := R.integral_eq_of_deriv hU2 hL hLe hM ha hb
  refine R.le_trans hmon (R.le_of_eqv (R.eqv_trans hval ?_))
  exact RE.eqv [F (R.ofQ a), F (R.ofQ b)]
    (e1 := .add (.add (.mul (.var 0) (.add (.mul (.const b) (.const b)) (.neg (.mul (.const qhalf) (.mul (.const b) (.const b))))))
        (.mul (.var 1) (.add (.mul (.const qhalf) (.mul (.const b) (.const b))) (.neg (.mul (.const a) (.const b))))))
      (.neg (.add (.mul (.var 0) (.add (.mul (.const b) (.const a)) (.neg (.mul (.const qhalf) (.mul (.const a) (.const a))))))
        (.mul (.var 1) (.add (.mul (.const qhalf) (.mul (.const a) (.const a))) (.neg (.mul (.const a) (.const a))))))))
    (e2 := .mul (.const qhalf) (.mul (.const ((b - a) * (b - a))) (.add (.var 0) (.var 1)))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, sub_def, qhalf,
      Int.natCast_mul]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
