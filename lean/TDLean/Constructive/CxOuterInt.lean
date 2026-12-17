/-
  TDLean.Constructive.CxOuterInt -- **W724: the integral of an outer root's term along a symmetric segment**
  (sharp Turing sides, part 7).

  A model root `a` inside the Poisson circle but away from the segment (`|a| ≥ r₀R`) enters the Poisson–Jensen bound
  through `∫_{−β}^{β} Re[S_K(t/a) − S_K(tā/R²)] dt`. Since `ā/R² = (1/a)·ρ`, `ρ = |a|²/R² ≤ 1`, the `k`-th coefficient is
  `−(1/k)(1 − ρᵏ) Re(a^{−k})`, and on a segment symmetric about the centre only the even moments `2β^{k+1}/(k+1)` survive:
  * `Cx.bernR`: `1 − ρⁿ ≤ n(1 − ρ)` for `0 ≤ ρ ≤ 1` (Bernoulli), which cancels the `1/k`;
  * `Cx.pw_negE`: `(−x)^{2n} = x^{2n}`, `(−x)^{2n+1} = −x^{2n+1}`;
  * `Cx.lc_diff_re`: `Re(c_k(w) − c_k(wρ)) = −(1/k)(1 − ρᵏ) Re wᵏ`;
  * **`Cx.outer_int`**: **`∫_{−β}^{β} Re[S_{2J}(tw) − S_{2J}(twρ)] ≥ −(1 − ρ)(2β/3) G`** for `|w|² ≤ s²`, `y = s²β²` and
    `y ≤ G(1 − y)`, any `J`: the even terms are `≤ (1 − ρ)(2β/3) y^j`, summed by the invariant
    `D_J ≥ −(1 − ρ)(2β/3) G (1 − y^J)`;
  * `Cx.pw_ucOn`, **`Cx.rpP_ucOn`**: real polynomials are uniformly continuous on bounded intervals (the integrands
    of the Poisson bound are polynomials).
  Near the circle `ρ → 1` and the cost vanishes like `1 − ρ ≤ 2 log(R/|a|)`, which the weight `N D` of the samples
  pays for.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSegPt
import TDLean.Constructive.CxLogPolyE
import TDLean.Constructive.CxKnData
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bernoulli and powers of `−x` -/

/-- **`1 − ρⁿ ≤ n(1 − ρ)`** for `0 ≤ ρ ≤ 1`. -/
theorem bernR {ρ : R} (h0 : R.Le (R.ofQ 0) ρ) (h1 : R.Le ρ (R.ofQ 1)) :
    ∀ n, R.Le (R.ofQ 1 + -R.pw ρ n) (R.ofQ (mq n) * (R.ofQ 1 + -ρ))
  | 0 => R.le_of_eqv (RE.eqv [ρ] (e1 := .add (.const 1) (.neg (.const 1)))
      (e2 := .mul (.const (mq 0)) (.add (.const 1) (.neg (.var 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
  | n + 1 => by
    have ih := bernR h0 h1 n
    have hp := R.pw_le_one h0 h1 n
    have hq : R.Le (R.ofQ 0) (R.ofQ 1 + -ρ) := R.sub_nonneg h1
    show R.Le (R.ofQ 1 + -(R.pw ρ n * ρ)) _
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw ρ n, ρ] (e1 := .add (.const 1) (.neg (.mul (.var 0) (.var 1))))
      (e2 := .add (.add (.const 1) (.neg (.var 0))) (.mul (.var 0) (.add (.const 1) (.neg (.var 1))))) fun v => by qringc))
      (R.le_trans (R.add_le_add ih (R.mul_le_mul_nonneg hp hq)) (R.le_of_eqv ?_))
    exact RE.eqv [ρ] (e1 := .add (.mul (.const (mq n)) (.add (.const 1) (.neg (.var 0))))
        (.mul (.const 1) (.add (.const 1) (.neg (.var 0)))))
      (e2 := .mul (.const (mq (n + 1))) (.add (.const 1) (.neg (.var 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **`(−x)^{2n} = x^{2n}` and `(−x)^{2n+1} = −x^{2n+1}`**. -/
theorem pw_negE {x x' : R} (hx : R.Eqv x' (-x)) :
    ∀ n, R.Eqv (R.pw x' (2 * n)) (R.pw x (2 * n)) ∧ R.Eqv (R.pw x' (2 * n + 1)) (-R.pw x (2 * n + 1))
  | 0 => ⟨R.eqv_refl _, R.eqv_trans (R.mul_respects (R.eqv_refl _) hx)
      (RE.eqv [x] (e1 := .mul (.const 1) (.neg (.var 0))) (e2 := .neg (.mul (.const 1) (.var 0))) fun v => by qringc)⟩
  | n + 1 => by
    obtain ⟨_, h1⟩ := pw_negE hx n
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    have e2 : R.Eqv (R.pw x' (2 * n + 1 + 1)) (R.pw x (2 * n + 1 + 1)) :=
      R.eqv_trans (R.mul_respects h1 hx) (RE.eqv [R.pw x (2 * n + 1), x] (e1 := .mul (.neg (.var 0)) (.neg (.var 1)))
        (e2 := .mul (.var 0) (.var 1)) fun v => by qringc)
    refine ⟨e2, ?_⟩
    exact R.eqv_trans (R.mul_respects e2 hx) (RE.eqv [R.pw x (2 * n + 1 + 1), x] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc)

/-- `x^{2n} = (x²)ⁿ`. -/
theorem pw_two_mul (x : R) : ∀ n, R.Eqv (R.pw x (2 * n)) (R.pw (x * x) n)
  | 0 => R.eqv_refl _
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    exact R.eqv_trans (RE.eqv [R.pw x (2 * n), x] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 1))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) fun v => by qringc) (R.mul_respects (pw_two_mul x n) (R.eqv_refl _))

/-! ## The coefficients -/

/-- **`Re(c_k(w) − c_k(wρ)) = −(1/k)(1 − ρᵏ) Re wᵏ`**, `c_k(w) = −wᵏ/k`. -/
theorem lc_diff_re (w : Cx) (ρ : R) (k : Nat) :
    R.Eqv (lc w (k + 1) + -lc (w * ofR ρ) (k + 1)).re
      (-(R.ofQ (invSucc k) * ((R.ofQ 1 + -R.pw ρ (k + 1)) * (pow w (k + 1)).re))) := by
  have e : Eqv (lc (w * ofR ρ) (k + 1)) (-(ofR (R.ofQ (invSucc k)) * (pow w (k + 1) * ofR (R.pw ρ (k + 1))))) :=
    neg_respects (mul_respects (eqv_refl _) (eqv_trans (pow_mul _ _ _) (mul_respects (eqv_refl _) (pow_ofR _ _))))
  refine R.eqv_trans (add_respects (eqv_refl (lc w (k + 1))) (neg_respects e)).1 ?_
  show R.Eqv (-(R.ofQ (invSucc k) * (pow w (k + 1)).re + -(R.ofQ 0 * (pow w (k + 1)).im)) +
    -(-(R.ofQ (invSucc k) * ((pow w (k + 1)).re * R.pw ρ (k + 1) + -((pow w (k + 1)).im * R.ofQ 0)) +
      -(R.ofQ 0 * ((pow w (k + 1)).re * R.ofQ 0 + (pow w (k + 1)).im * R.pw ρ (k + 1)))))) _
  exact RE.eqv [(pow w (k + 1)).re, (pow w (k + 1)).im, R.pw ρ (k + 1)]
    (e1 := .add (.neg (.add (.mul (.const (invSucc k)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (.neg (.neg (.add (.mul (.const (invSucc k)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))))))
    (e2 := .neg (.mul (.const (invSucc k)) (.mul (.add (.const 1) (.neg (.var 2))) (.var 0)))) fun v => by qringc

theorem lc_zero_re (w w' : Cx) : R.Eqv (lc w 0 + -lc w' 0).re (R.ofQ 0) :=
  RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide

/-! ## The integral, by pairs of terms -/

section Outer
variable {w : Cx} {ρ : R} {s β y G : Q}

/-- The coefficient sequence of `Re[S_K(tw) − S_K(twρ)]`. -/
abbrev rD (w : Cx) (ρ : R) (k : Nat) : R := (lc w k + -lc (w * ofR ρ) k).re

/-- `D_n = F_n(β) − F_n(−β)`. -/
abbrev dD (w : Cx) (ρ : R) (β : Q) (n : Nat) : R :=
  rpI (rD w ρ) n (R.ofQ β) + -rpI (rD w ρ) n (R.ofQ (-β))

theorem dD_succ (n : Nat) : R.Eqv (dD w ρ β (n + 1))
    (dD w ρ β n + rD w ρ n * (R.ofQ (invSucc n) * (R.pw (R.ofQ β) (n + 1) + -R.pw (R.ofQ (-β)) (n + 1)))) :=
  RE.eqv [rpI (rD w ρ) n (R.ofQ β), rpI (rD w ρ) n (R.ofQ (-β)), rD w ρ n, R.pw (R.ofQ β) (n + 1),
      R.pw (R.ofQ (-β)) (n + 1)]
    (e1 := .add (.add (.var 0) (.mul (.var 2) (.mul (.const (invSucc n)) (.var 3))))
      (.neg (.add (.var 1) (.mul (.var 2) (.mul (.const (invSucc n)) (.var 4))))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.mul (.const (invSucc n)) (.add (.var 3) (.neg (.var 4))))))
    fun v => by qringc

theorem negb_eqv (β : Q) : R.Eqv (R.ofQ (-β)) (-R.ofQ β) :=
  RE.eqv [] (e1 := .const (-β)) (e2 := .neg (.const β)) fun _ => Q.eqv_refl _

set_option maxHeartbeats 1000000 in
/-- **The even term**: `r_{2J+2} · 2β^{2J+3}/(2J+3) ≥ −(1 − ρ)(2β/3) y^{J+1}`. -/
theorem even_term (hs : 0 < s.num) (hw : R.Le (normSq w) (R.ofQ s * R.ofQ s)) (hρ0 : R.Le (R.ofQ 0) ρ)
    (hρ1 : R.Le ρ (R.ofQ 1)) (hβ : Q.Le 0 β) (hy : Q.Eqv (s * s * (β * β)) y) (J : Nat) :
    R.Le (-((R.ofQ 1 + -ρ) * (R.ofQ ((β + β) * invSucc 2) * R.pw (R.ofQ y) (J + 1))))
      (rD w ρ (2 * J + 2) * (R.ofQ (invSucc (2 * J + 2)) * (R.pw (R.ofQ β) (2 * J + 3) + R.pw (R.ofQ β) (2 * J + 3)))) := by
  have hq : R.Le (R.ofQ 0) (R.ofQ 1 + -ρ) := R.sub_nonneg hρ1
  have hb0 : R.Le (R.ofQ 0) (R.ofQ β) := R.ofQ_le hβ
  have hB := R.pw_nonneg hb0 (2 * J + 3)
  have hS0 := R.pw_nonneg (R.ofQ_le (qle_of_pos hs)) (2 * J + 2)
  -- `r ≥ −(1 − ρ) s^{2J+2}`
  have er := lc_diff_re w ρ (2 * J + 1)
  have hre := re_pow_le hs hw (2 * J + 1 + 1)
  have hbern := bernR hρ0 hρ1 (2 * J + 1 + 1)
  have hP1 : R.Le (R.ofQ 0) (R.ofQ 1 + -R.pw ρ (2 * J + 1 + 1)) := R.sub_nonneg (R.pw_le_one hρ0 hρ1 _)
  have hr : R.Le (-((R.ofQ 1 + -ρ) * R.pw (R.ofQ s) (2 * J + 2))) (rD w ρ (2 * J + 2)) := by
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm er)
    refine R.neg_le_neg ?_
    have m1 := R.mul_le_mul_left' hP1 (R.le_trans (R.le_abs_self' _) hre)
    have m2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (2 * J + 1))) m1
    refine R.le_trans m2 ?_
    have m3 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (2 * J + 1))) (R.mul_le_mul_nonneg hbern hS0)
    refine R.le_trans m3 (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ 1 + -ρ, R.pw (R.ofQ s) (2 * J + 2)]
      (e1 := .mul (.const (invSucc (2 * J + 1))) (.mul (.mul (.const (mq (2 * J + 1 + 1))) (.var 0)) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; iring
  -- the weight
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * J + 2)) * (R.pw (R.ofQ β) (2 * J + 3) + R.pw (R.ofQ β) (2 * J + 3))) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.add_nn hB hB)
  have t1 := R.mul_le_mul_nonneg hr hY0
  refine R.le_trans (R.neg_le_neg ?_) (R.le_trans (R.le_of_eqv (RE.eqv [(R.ofQ 1 + -ρ) * R.pw (R.ofQ s) (2 * J + 2),
    R.ofQ (invSucc (2 * J + 2)) * (R.pw (R.ofQ β) (2 * J + 3) + R.pw (R.ofQ β) (2 * J + 3))]
    (e1 := .neg (.mul (.var 0) (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1)) fun v => by qringc)) t1)
  -- `s^{2J+2} β^{2J+3} = β y^{J+1}`
  have eS : R.Eqv (R.pw (R.ofQ s) (2 * J + 2)) (R.pw (R.ofQ s * R.ofQ s) (J + 1)) := by
    have := pw_two_mul (R.ofQ s) (J + 1); rwa [show 2 * (J + 1) = 2 * J + 2 by omega] at this
  have eB : R.Eqv (R.pw (R.ofQ β) (2 * J + 3)) (R.pw (R.ofQ β * R.ofQ β) (J + 1) * R.ofQ β) := by
    have := pw_two_mul (R.ofQ β) (J + 1); rw [show 2 * (J + 1) = 2 * J + 2 by omega] at this
    exact R.mul_respects this (R.eqv_refl _)
  have eY : R.Eqv (R.pw (R.ofQ s * R.ofQ s) (J + 1) * R.pw (R.ofQ β * R.ofQ β) (J + 1)) (R.pw (R.ofQ y) (J + 1)) :=
    R.eqv_trans (R.eqv_symm (R.pw_mul _ _ _)) (R.pw_respects (RE.eqv [] (e1 := .mul (.mul (.const s) (.const s))
      (.mul (.const β) (.const β))) (e2 := .const y) fun v => by
        simp only [RE.ev]; exact hy) _)
  have hsy := R.pw_nonneg (R.mul_self_nonneg (R.ofQ s)) (J + 1)
  have hby := R.pw_nonneg (R.mul_self_nonneg (R.ofQ β)) (J + 1)
  have hi : R.Le (R.ofQ (invSucc (2 * J + 2))) (R.ofQ (invSucc 2)) := R.ofQ_le (invSucc_anti (by omega))
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hq hS0) (R.mul_le_mul_nonneg hi (R.add_nn hB hB))) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) eS) (R.mul_respects (R.eqv_refl _)
    (R.add_respects eB eB))) ?_
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) eY))
  exact RE.eqv [R.ofQ 1 + -ρ, R.pw (R.ofQ s * R.ofQ s) (J + 1), R.pw (R.ofQ β * R.ofQ β) (J + 1)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 2)) (.add (.mul (.var 2) (.const β)) (.mul (.var 2) (.const β)))))
    (e2 := .mul (.var 0) (.mul (.const ((β + β) * invSucc 2)) (.mul (.var 1) (.var 2)))) fun v => by qringc

set_option maxHeartbeats 1000000 in
/-- **The invariant**: `D_{2J+1} ≥ −(1 − ρ)(2β/3) G (1 − y^J)` when `y ≤ G(1 − y)`. -/
theorem outer_D (hs : 0 < s.num) (hw : R.Le (normSq w) (R.ofQ s * R.ofQ s)) (hρ0 : R.Le (R.ofQ 0) ρ)
    (hρ1 : R.Le ρ (R.ofQ 1)) (hβ : Q.Le 0 β) (hy : Q.Eqv (s * s * (β * β)) y) (hy0 : Q.Le 0 y) (hG0 : Q.Le 0 G)
    (hyG : Q.Le y (G * (1 + -y))) : ∀ J,
    R.Le (-((R.ofQ 1 + -ρ) * (R.ofQ ((β + β) * invSucc 2) * (R.ofQ G * (R.ofQ 1 + -R.pw (R.ofQ y) J)))))
      (dD w ρ β (2 * J + 1))
  | 0 => by
    refine R.le_of_eqv (R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (dD_succ 0) (R.add_respects (R.eqv_refl _)
      (R.mul_respects (lc_zero_re _ _) (R.eqv_refl _))))))
    show R.Eqv _ (R.ofQ 0 + -R.ofQ 0 + R.ofQ 0 * (R.ofQ (invSucc 0) * (R.pw (R.ofQ β) 1 + -R.pw (R.ofQ (-β)) 1)))
    exact RE.eqv [ρ, R.pw (R.ofQ β) 1, R.pw (R.ofQ (-β)) 1]
      (e1 := .neg (.mul (.add (.const 1) (.neg (.var 0))) (.mul (.const ((β + β) * invSucc 2))
        (.mul (.const G) (.add (.const 1) (.neg (.const 1)))))))
      (e2 := .add (.add (.const 0) (.neg (.const 0))) (.mul (.const 0) (.mul (.const (invSucc 0))
        (.add (.var 1) (.neg (.var 2)))))) fun v => by qringc
  | J + 1 => by
    have ih := outer_D hs hw hρ0 hρ1 hβ hy hy0 hG0 hyG J
    have hn := pw_negE (negb_eqv β) (J + 1)
    rw [show 2 * (J + 1) = 2 * J + 2 by omega] at hn
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by omega]
    have e1 := dD_succ (w := w) (ρ := ρ) (β := β) (2 * J + 1 + 1)
    have e2 := dD_succ (w := w) (ρ := ρ) (β := β) (2 * J + 1)
    -- the odd term vanishes, the even one is bounded
    have hT1 : R.Eqv (rD w ρ (2 * J + 1) * (R.ofQ (invSucc (2 * J + 1)) *
        (R.pw (R.ofQ β) (2 * J + 1 + 1) + -R.pw (R.ofQ (-β)) (2 * J + 1 + 1)))) (R.ofQ 0) :=
      R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
        (R.neg_respects hn.1)))) (RE.eqv [rD w ρ (2 * J + 1), R.pw (R.ofQ β) (2 * J + 2)]
          (e1 := .mul (.var 0) (.mul (.const (invSucc (2 * J + 1))) (.add (.var 1) (.neg (.var 1)))))
          (e2 := .const 0) fun v => by qringc)
    have hT2 : R.Eqv (rD w ρ (2 * J + 1 + 1) * (R.ofQ (invSucc (2 * J + 1 + 1)) *
        (R.pw (R.ofQ β) (2 * J + 1 + 1 + 1) + -R.pw (R.ofQ (-β)) (2 * J + 1 + 1 + 1))))
        (rD w ρ (2 * J + 2) * (R.ofQ (invSucc (2 * J + 2)) * (R.pw (R.ofQ β) (2 * J + 3) + R.pw (R.ofQ β) (2 * J + 3)))) :=
      R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
        (R.eqv_trans (R.neg_respects hn.2) (RE.eqv [R.pw (R.ofQ β) (2 * J + 2 + 1)] (e1 := .neg (.neg (.var 0)))
          (e2 := .var 0) fun v => by qringc))))
    have hE := even_term hs hw hρ0 hρ1 hβ hy J
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans e1 (R.add_respects (R.eqv_trans e2 (R.add_respects
      (R.eqv_refl _) hT1)) hT2)))
    refine R.le_trans ?_ (R.add_le_add (R.le_of_le_of_eqv ih (RE.eqv [dD w ρ β (2 * J + 1)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) hE)
    -- `G(1 − Y) + Y y ≤ G(1 − Y y)` from `y ≤ G(1 − y)`, `Y = y^J ≥ 0`
    have hY0 := R.pw_nonneg (R.ofQ_le hy0) J
    have k : R.Le (R.ofQ y) (R.ofQ G * (R.ofQ 1 + -R.ofQ y)) :=
      R.le_trans (R.ofQ_le hyG) (R.le_of_eqv (RE.eqv [] (e1 := .const (G * (1 + -y)))
        (e2 := .mul (.const G) (.add (.const 1) (.neg (.const y)))) fun _ => Q.eqv_refl _))
    have k2 := R.mul_le_mul_left' hY0 k
    have hq0 : R.Le (R.ofQ 0) ((R.ofQ 1 + -ρ) * R.ofQ ((β + β) * invSucc 2)) :=
      R.mul_nonneg (R.sub_nonneg hρ1) (R.ofQ_le (Q.mul_nonneg (Q.add_nonneg hβ hβ) (invSucc_nonneg 2)))
    have k3 := R.mul_le_mul_left' hq0 (R.add_le_add (R.le_refl (R.ofQ G * (R.ofQ 1 + -R.pw (R.ofQ y) J))) k2)
    have A : R.Le (((R.ofQ 1 + -ρ) * R.ofQ ((β + β) * invSucc 2)) *
        (R.ofQ G * (R.ofQ 1 + -R.pw (R.ofQ y) J) + R.pw (R.ofQ y) J * R.ofQ y))
        (((R.ofQ 1 + -ρ) * R.ofQ ((β + β) * invSucc 2)) * (R.ofQ G * (R.ofQ 1 + -(R.pw (R.ofQ y) J * R.ofQ y)))) :=
      R.le_trans k3 (R.le_of_eqv (RE.eqv [ρ, R.pw (R.ofQ y) J]
        (e1 := .mul (.mul (.add (.const 1) (.neg (.var 0))) (.const ((β + β) * invSucc 2)))
          (.add (.mul (.const G) (.add (.const 1) (.neg (.var 1)))) (.mul (.var 1) (.mul (.const G) (.add (.const 1) (.neg (.const y)))))))
        (e2 := .mul (.mul (.add (.const 1) (.neg (.var 0))) (.const ((β + β) * invSucc 2)))
          (.mul (.const G) (.add (.const 1) (.neg (.mul (.var 1) (.const y)))))) fun v => by qringc))
    show R.Le (-((R.ofQ 1 + -ρ) * (R.ofQ ((β + β) * invSucc 2) * (R.ofQ G * (R.ofQ 1 + -(R.pw (R.ofQ y) J * R.ofQ y)))))) _
    refine R.le_of_eqv_of_le (RE.eqv [ρ, R.pw (R.ofQ y) J]
        (e1 := .neg (.mul (.add (.const 1) (.neg (.var 0))) (.mul (.const ((β + β) * invSucc 2))
          (.mul (.const G) (.add (.const 1) (.neg (.mul (.var 1) (.const y))))))))
        (e2 := .neg (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.const ((β + β) * invSucc 2)))
          (.mul (.const G) (.add (.const 1) (.neg (.mul (.var 1) (.const y))))))) fun v => by qringc)
      (R.le_trans (R.neg_le_neg A) (R.le_of_eqv ?_))
    exact RE.eqv [ρ, R.pw (R.ofQ y) J]
        (e1 := .neg (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.const ((β + β) * invSucc 2)))
          (.add (.mul (.const G) (.add (.const 1) (.neg (.var 1)))) (.mul (.var 1) (.const y)))))
        (e2 := .add (.neg (.mul (.add (.const 1) (.neg (.var 0))) (.mul (.const ((β + β) * invSucc 2))
          (.mul (.const G) (.add (.const 1) (.neg (.var 1))))))) (.neg (.mul (.add (.const 1) (.neg (.var 0)))
            (.mul (.const ((β + β) * invSucc 2)) (.mul (.var 1) (.const y)))))) fun v => by qringc

theorem cx_sub4 (F a G b : Cx) : Eqv ((F + a) + -(G + b)) ((F + -G) + (a + -b)) :=
  ⟨RE.eqv [F.re, a.re, G.re, b.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qringc,
    RE.eqv [F.im, a.im, G.im, b.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qringc⟩

theorem esum_subE (f g : Nat → Cx) : ∀ n, Eqv (esum f n + -esum g n) (esum (fun k => f k + -g k) n)
  | 0 => ⟨RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide,
      RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide⟩
  | n + 1 => eqv_trans (cx_sub4 _ _ _ _) (add_respects (esum_subE f g n) (eqv_refl _))

theorem cx_subdist (A B U : Cx) : Eqv (A * U + -(B * U)) ((A + -B) * U) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, U.re, U.im]
      (e1 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
        (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5))))
      fun v => by qringc,
    RE.eqv [A.re, A.im, B.re, B.im, U.re, U.im]
      (e1 := .add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
        (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4)))
      fun v => by qringc⟩

/-- **The outer root's integral**: `∫_{−β}^{β} Re[S_{2J}(tw) − S_{2J}(twρ)] dt ≥ −(1 − ρ)(2β/3) G` for `|w|² ≤ s²`,
  `0 ≤ ρ ≤ 1`, `y = s²β²` and `y ≤ G(1 − y)`. -/
theorem outer_int {J : Nat} (hs : 0 < s.num) (hw : R.Le (normSq w) (R.ofQ s * R.ofQ s)) (hρ0 : R.Le (R.ofQ 0) ρ)
    (hρ1 : R.Le ρ (R.ofQ 1)) (hβ : Q.Le 0 β) (hy : Q.Eqv (s * s * (β * β)) y) (hy0 : Q.Le 0 y) (hG0 : Q.Le 0 G)
    (hyG : Q.Le y (G * (1 + -y))) {h : R → R} {M : Nat} {ω : Nat → Nat} (hh : R.UCOn h M ω)
    (ha : Q.Le (Q.abs (-β)) (mq M)) (hb : Q.Le (Q.abs β) (mq M))
    (hag : ∀ t : Q, Q.Le (-β) t → Q.Le t β →
      R.Eqv (h (R.ofQ t)) (lS (2 * J) (ofR (R.ofQ t) * w) + -lS (2 * J) (ofR (R.ofQ t) * (w * ofR ρ))).re) :
    R.Le (-((R.ofQ 1 + -ρ) * (R.ofQ ((β + β) * invSucc 2) * R.ofQ G))) (R.integral hh ha hb) := by
  have hab : Q.Le (-β) β := Q.le_trans (Q.le_trans (Q.neg_le_neg' hβ) (by decide)) hβ
  have hP : ∀ t : Q, R.Eqv (lS (2 * J) (ofR (R.ofQ t) * w) + -lS (2 * J) (ofR (R.ofQ t) * (w * ofR ρ))).re
      (rpP (rD w ρ) (2 * J + 1) (R.ofQ t)) := fun t =>
    R.eqv_trans (eqv_trans (add_respects (lS_poly _ w _) (neg_respects (lS_poly _ (w * ofR ρ) _)))
      (eqv_trans (esum_subE _ _ _) (esum_respects' fun k _ => cx_subdist _ _ _))).1
      (re_poly_real (fun k => lc w k + -lc (w * ofR ρ) k) _ (2 * J + 1))
  have hI := integral_rpP' hh hab ha hb (rD w ρ) (2 * J + 1) fun t h1 h2 => R.eqv_trans (hag t h1 h2) (hP t)
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm hI)
  refine R.le_trans ?_ (outer_D hs hw hρ0 hρ1 hβ hy hy0 hG0 hyG J)
  have hq0 : R.Le (R.ofQ 0) (R.ofQ 1 + -ρ) := R.sub_nonneg hρ1
  have hc0 : R.Le (R.ofQ 0) (R.ofQ ((β + β) * invSucc 2)) := R.ofQ_le (Q.mul_nonneg (Q.add_nonneg hβ hβ) (invSucc_nonneg 2))
  have hGY : R.Le (R.ofQ G * (R.ofQ 1 + -R.pw (R.ofQ y) J)) (R.ofQ G) := by
    have hm := R.mul_nonneg (R.ofQ_le hG0) (R.pw_nonneg (R.ofQ_le hy0) J)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ y) J] (e1 := .mul (.const G) (.add (.const 1) (.neg (.var 0))))
      (e2 := .add (.const G) (.neg (.mul (.const G) (.var 0)))) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hm)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const G) (.neg (.const 0)))
        (e2 := .const G) fun v => by qringc)))
  exact R.neg_le_neg (R.mul_le_mul_left' hq0 (R.mul_le_mul_left' hc0 hGY))

end Outer

/-! ## The inner roots -/

theorem sumIn_ucOn (c N M : Nat) {ρ' : Q} (Ll : R) (hρ0 : Q.Le 0 ρ') (hρ1 : Q.Le ρ' 1) :
    ∀ L : List Cx, (∀ a, a ∈ L → Q.Le (Q.abs (a.re.seq N)) (mq M)) → ∃ ω, R.UCOn (sumIn c N ρ' Ll L) M ω
  | [], _ => ⟨_, R.ucOn_constR (R.ofQ 0) M⟩
  | a :: L, h => by
    obtain ⟨ω, hω⟩ := sumIn_ucOn c N M Ll hρ0 hρ1 L fun b hb => h b (List.mem_cons_of_mem a hb)
    exact ⟨_, R.ucOn_add (R.ucOn_add (lnAbs_ucOn c M (h a List.mem_cons_self) hρ0 hρ1) (R.ucOn_constR (-Ll) M)) hω⟩

set_option maxHeartbeats 1000000 in
/-- **`∫ sumIn ≥ |L| ((ℓ + 2ρ') log t − 2t − ℓ L_λ)`**, `ℓ = b − a`, from `Cx.int_lnAbs_sharp` for every inner root. -/
theorem int_sumIn_ge {c N M K : Nat} (hK : 1 ≤ K) {ρ' a b t : Q} {Ll : R} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hρ : Q.Le (invSucc c) ρ') (hρ1 : Q.Le ρ' 1) (ht : Q.Le (invSucc c) t)
    (hL : Q.Le (b + -a + 1) (mq K)) :
    ∀ (L : List Cx), (∀ a', a' ∈ L → Q.Le (Q.abs (a'.re.seq N)) (mq M)) → ∀ {ω : Nat → Nat}
      (hU : R.UCOn (sumIn c N ρ' Ll L) M ω),
      R.Le (R.ofQ (mq L.length) * (R.ofQ (b + -a + (ρ' + ρ')) * R.logC c (R.ofQ t) + -R.ofQ (t + t) +
        -(Ll * (R.ofQ b + -R.ofQ a)))) (R.integral hU ha hb)
  | [], _, ω, hU => by
    have e := R.integral_unique (R.integral_spec hU ha hb) (R.integral_spec (R.ucOn_constR (R.ofQ 0) M) ha hb)
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans e (R.integral_constR (R.ofQ 0) hab ha hb)))
    exact R.le_of_eqv (RE.eqv [R.ofQ (b + -a + (ρ' + ρ')) * R.logC c (R.ofQ t) + -R.ofQ (t + t) +
        -(Ll * (R.ofQ b + -R.ofQ a))] (e1 := .mul (.const (mq 0)) (.var 0))
      (e2 := .mul (.const 0) (.add (.const b) (.neg (.const a)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)
  | q :: L, h, ω, hU => by
    have hρ0 : Q.Le 0 ρ' := Q.le_trans (invSucc_nonneg c) hρ
    have hq := h q List.mem_cons_self
    have hqs : ∀ q', q' ∈ L → Q.Le (Q.abs (q'.re.seq N)) (mq M) := fun q' hq' => h q' (List.mem_cons_of_mem q hq')
    obtain ⟨ω', hω'⟩ := sumIn_ucOn c N M Ll hρ0 hρ1 L hqs
    have hl := lnAbs_ucOn c M hq hρ0 hρ1
    have hc := R.ucOn_constR (-Ll) M
    have hlc := R.ucOn_add hl hc
    have e := R.integral_add_fn hlc hω' hU ha hb
    have e2 := R.integral_add_fn hl hc hlc ha hb
    have e3 := R.integral_constR (-Ll) hab ha hb
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans e (R.add_respects (R.eqv_trans e2 (R.add_respects
      (R.eqv_refl _) e3)) (R.eqv_refl _))))
    have hS := int_lnAbs_sharp hK hl hab ha hb hq hρ hρ1 ht hL
    have ih := int_sumIn_ge hK hab ha hb hρ hρ1 ht hL L hqs hω'
    refine R.le_trans ?_ (R.add_le_add (R.add_le_add hS (R.le_refl _)) ih)
    show R.Le (R.ofQ (mq (L.length + 1)) * _) _
    generalize R.ofQ (b + -a + (ρ' + ρ')) * R.logC c (R.ofQ t) + -R.ofQ (t + t) = X at hS ⊢
    exact R.le_of_eqv (RE.eqv [X, Ll] (e1 := .mul (.const (mq (L.length + 1))) (.add (.var 0)
        (.neg (.mul (.var 1) (.add (.const b) (.neg (.const a)))))))
      (e2 := .add (.add (.var 0) (.mul (.neg (.var 1)) (.add (.const b) (.neg (.const a)))))
        (.mul (.const (mq L.length)) (.add (.var 0) (.neg (.mul (.var 1) (.add (.const b) (.neg (.const a))))))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]
        push_cast; iring)

/-! ## Polynomials are uniformly continuous -/

theorem ucOn_id (M : Nat) : R.UCOn (fun x => x) M (fun k => k) := fun _ _ _ _ _ hxy => hxy

theorem pw_ucOn (M : Nat) : ∀ n, ∃ ω, R.UCOn (fun x => R.pw x n) M ω
  | 0 => ⟨_, R.ucOn_constR (R.ofQ 1) M⟩
  | n + 1 => by
    obtain ⟨ω, h⟩ := pw_ucOn M n
    exact ⟨_, R.ucOn_mul h (ucOn_id M) (fun x hx => abs_pw_le hx n) (fun x hx => hx)⟩

/-- **A real polynomial is uniformly continuous on `[−M, M]`**. -/
theorem rpP_ucOn (r : Nat → R) (M C : Nat) : ∀ n, (∀ k, k < n → R.Le (R.abs (r k)) (R.ofQ (mq C))) →
    ∃ ω, R.UCOn (rpP r n) M ω
  | 0, _ => ⟨_, R.ucOn_constR (R.ofQ 0) M⟩
  | n + 1, hC => by
    obtain ⟨ω, h⟩ := rpP_ucOn r M C n fun k hk => hC k (by omega)
    obtain ⟨ωp, hp⟩ := pw_ucOn M n
    exact ⟨_, R.ucOn_add h (R.ucOn_mul (R.ucOn_constR (r n) M) hp (fun _ _ => hC n (by omega))
      (fun x hx => abs_pw_le hx n))⟩

theorem rpP_ucOn' (r : Nat → R) (M n : Nat) : ∃ ω, R.UCOn (rpP r n) M ω := by
  obtain ⟨C, hC⟩ := fin_bound r n
  exact rpP_ucOn r M C n hC

end Cx

end TDLean.Constructive
