/-
  TDLean.Constructive.CxIntMono -- **monotonicity of the real integral** (W598, Turing's bound TB3a): `f ≤ g` gives
  `∫ₐᵇ f ≤ ∫ₐᵇ g` for `a ≤ b`. The Riemann sums compare termwise (`R.RS_le_RS`, the step is nonnegative), both integrals
  are within `|b − a|/(k+1)` of the sums on a common fine partition (`R.integral_spec`, the partition of
  `R.integral_unique`), and `R.le_of_le_add_small` removes the slack. Needed for the Gram-interval estimate
  `∫ (θ(t) − jπ) dt ≤ (π/2 + ε) Δ` of Turing's method.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.FTCReal
import TDLean.Constructive.CxSubst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- Riemann sums compare termwise when `f ≤ g` and `a ≤ b`. -/
theorem R.RS_le_RS {f g : R → R} {a b : Q} (hab : Q.Le a b) (N : Nat) (h : ∀ x, R.Le (f x) (g x)) :
    R.Le (R.RS f a b N) (R.RS g a b N) :=
  R.sumR_le fun i _ => R.mul_le_mul_nonneg (h _) (R.ofQ_le (step_nonneg hab N))

/-- **`f ≤ g ⇒ ∫ₐᵇ f ≤ ∫ₐᵇ g`** for `a ≤ b`. -/
theorem R.integral_mono {f g : R → R} {M : Nat} {ωf ωg : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) (h : ∀ x, R.Le (f x) (g x)) :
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
  have hRS := R.RS_le_RS hab (ceilQ (Q.abs (b - a)) * (ωf (2 * n + 1) + ωg (2 * n + 1) + 1)) h
  -- `I_f ≤ RS_f + e ≤ RS_g + e ≤ I_g + e + e`
  have h1 := R.le_of_abs_add e1
  have h2 := R.le_of_abs_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) e2)
  have hee : Q.Le (invSucc n * Q.abs (b - a) + invSucc n * Q.abs (b - a)) (ofInt ((2 * ceilQ (Q.abs (b - a)) : Nat) : Int) * invSucc n) := by
    have hc : Q.Le (invSucc n * Q.abs (b - a)) (invSucc n * mq (ceilQ (Q.abs (b - a)))) :=
      Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _) (abs_nonneg _) (Q.le_ceil _)
    refine Q.le_trans (Q.add_le_add hc hc) (Q.le_of_eqv ?_)
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)
  refine R.le_trans h1 (R.le_trans (R.add_le_add hRS (R.le_refl _)) (R.le_trans (R.add_le_add h2 (R.le_refl _)) ?_))
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.integral hg ha hb, R.ofQ (invSucc n * Q.abs (b - a))]
    (e1 := .add (.add (.var 0) (.var 1)) (.var 1)) (e2 := .add (.var 0) (.add (.var 1) (.var 1))) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hee)))

end Cx

end TDLean.Constructive
