/-
  TDLean.Constructive.CxPolyBd -- **bounds for polynomials**: the coefficient sum `S(p) = Σ ‖a_j‖`
  bounds every coefficient (`Cx.pcoef_le_S`) and grows under the Taylor shift by at most
  `(‖c‖+1)^{len p}` (`Cx.S_pshift`); on `‖x‖ ≤ ρ` the values are bounded by `S(p)(ρ+1)^{len p}`
  (`Cx.peval_bound`) and **Lipschitz** with constant `Lp p ρ` (`Cx.peval_lip`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKneser

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The coefficient sum `Σ ‖a_j‖`. -/
def pS : List Cx → R
  | [] => R.ofQ 0
  | a :: p => norm a + pS p

theorem pS_nonneg : ∀ p, R.Le (R.ofQ 0) (pS p)
  | [] => R.le_refl _
  | a :: p => R.add_nn (norm_nonneg a) (pS_nonneg p)

theorem pcoef_le_S : ∀ (p : List Cx) (j : Nat), R.Le (norm (pcoef p j)) (pS p)
  | [], _ => R.le_of_eqv (norm_zero_eqv (eqv_refl _))
  | a :: p, 0 => R.le_trans (R.le_of_eqv (RE.eqv [norm a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (pS_nonneg p))
  | a :: p, j + 1 => R.le_trans (pcoef_le_S p j) (R.le_trans (R.le_of_eqv (RE.eqv [pS p] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qringc)) (R.add_le_add (norm_nonneg a) (R.le_refl _)))

theorem pS_padd : ∀ (p q : List Cx), R.Le (pS (padd p q)) (pS p + pS q)
  | [], q => R.le_of_eqv (RE.eqv [pS q] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc)
  | a :: p, [] => R.le_of_eqv (RE.eqv [pS (a :: p)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
  | a :: p, b :: q => R.le_trans (R.add_le_add (norm_add_le a b) (pS_padd p q)) (R.le_of_eqv (RE.eqv
      [norm a, norm b, pS p, pS q] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring))

theorem pS_pscale (c : Cx) : ∀ (p : List Cx), R.Le (pS (pscale c p)) (norm c * pS p)
  | [] => R.le_of_eqv (RE.eqv [norm c] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) fun v => by qringc)
  | a :: p => R.le_trans (R.add_le_add (norm_mul_le c a) (pS_pscale c p)) (R.le_of_eqv (RE.eqv [norm c, norm a, pS p]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
      fun v => by qring))

theorem pS_pmulLin (c : Cx) (p : List Cx) : R.Le (pS (pmulLin c p)) ((norm c + R.ofQ 1) * pS p) := by
  refine R.le_trans (pS_padd _ _) (R.le_trans (R.add_le_add (pS_pscale c p) (R.le_of_eqv (R.eqv_trans (R.add_respects
    (norm_zero_eqv (eqv_refl _)) (R.eqv_refl _)) (RE.eqv [pS p] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      fun v => by qringc)))) (R.le_of_eqv ?_))
  exact RE.eqv [norm c, pS p] (e1 := .add (.mul (.var 0) (.var 1)) (.var 1)) (e2 := .mul (.add (.var 0) (.const 1)) (.var 1))
    fun v => by qringc

/-- **The Taylor shift grows the coefficient sum by at most `(‖c‖+1)^{len p}`.** -/
theorem pS_pshift (c : Cx) : ∀ (p : List Cx), R.Le (pS (pshift p c)) (pS p * R.pw (norm c + R.ofQ 1) p.length)
  | [] => R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const 0) (.const 1)) fun v => by qr2)
  | a :: p => by
    have hc1 : R.Le (R.ofQ 1) (norm c + R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun v => by qr2)) (R.add_le_add (norm_nonneg c) (R.le_refl _))
    have hc0 : R.Le (R.ofQ 0) (norm c + R.ofQ 1) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hc1
    have ih := pS_pshift c p
    have hP1 := R.pw_ge_one hc1 (p.length + 1)
    refine R.le_trans (pS_padd _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [norm a] (e1 := .add (.var 0) (.const 0))
      (e2 := .var 0) fun v => by qringc)) (R.le_trans (pS_pmulLin c _) (R.mul_le_mul_left' hc0 ih))) ?_)
    show R.Le _ ((norm a + pS p) * (R.pw (norm c + R.ofQ 1) p.length * (norm c + R.ofQ 1)))
    refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [norm a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qringc)) (R.mul_le_mul_left' (norm_nonneg a) hP1)) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [norm a, pS p, R.pw (norm c + R.ofQ 1) p.length, norm c + R.ofQ 1]
      (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.mul (.var 3) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) fun v => by qring

theorem plip_alg (a x y P Q : Cx) : Eqv ((a + x * P) + -(a + y * Q)) (x * (P + -Q) + (x + -y) * Q) := ⟨RE.eqv [a.re, a.im, x.re, x.im, y.re, y.im, P.re, P.im, Q.re, Q.im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.add (.var 0) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 9)))))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 8)) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.var 9)))))) fun v => by qringc,
    RE.eqv [a.re, a.im, x.re, x.im, y.re, y.im, P.re, P.im, Q.re, Q.im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.neg (.add (.var 1) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 8))))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 9)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 8))))) fun v => by qringc⟩

/-- **Values on a ball**: `‖p(x)‖ ≤ S(p)(ρ+1)^{len p}` for `‖x‖ ≤ ρ`. -/
theorem peval_bound {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ (p : List Cx) (x : Cx), R.Le (norm x) ρ →
    R.Le (norm (peval p x)) (pS p * R.pw (ρ + R.ofQ 1) p.length)
  | [], _, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .mul (.const 0) (.const 1)) fun v => by qr2))
  | a :: p, x, hx => by
    have h1 : R.Le (R.ofQ 1) (ρ + R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun v => by qr2)) (R.add_le_add hρ (R.le_refl _))
    have ih := peval_bound hρ p x hx
    have hP1 := R.pw_ge_one h1 (p.length + 1)
    have hB0 := R.mul_nonneg (pS_nonneg p) (R.pw_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) h1) p.length)
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hx ih (R.le_trans (norm_nonneg x) hx) (norm_nonneg _)))) ?_)
    show R.Le _ ((norm a + pS p) * (R.pw (ρ + R.ofQ 1) p.length * (ρ + R.ofQ 1)))
    refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [norm a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qringc)) (R.mul_le_mul_left' (norm_nonneg a) hP1))
      (R.le_trans (R.le_of_eqv (RE.eqv [ρ, pS p * R.pw (ρ + R.ofQ 1) p.length] (e1 := .mul (.var 0) (.var 1))
        (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) hB0))) (R.le_of_eqv ?_)
    exact RE.eqv [norm a, pS p, R.pw (ρ + R.ofQ 1) p.length, ρ]
      (e1 := .add (.mul (.var 0) (.mul (.var 2) (.add (.var 3) (.const 1))))
        (.add (.mul (.var 3) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.add (.var 3) (.const 1)))) fun v => by qringc

/-- The Lipschitz constant on the ball of radius `ρ`. -/
def Lp : List Cx → R → R
  | [], _ => R.ofQ 0
  | _ :: p, ρ => ρ * Lp p ρ + pS p * R.pw (ρ + R.ofQ 1) p.length

theorem Lp_nonneg {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ p, R.Le (R.ofQ 0) (Lp p ρ)
  | [] => R.le_refl _
  | _ :: p => R.add_nn (R.mul_nonneg hρ (Lp_nonneg hρ p)) (R.mul_nonneg (pS_nonneg p) (R.pw_nonneg (R.le_trans
      (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1))
        fun v => by qr2)) (R.add_le_add hρ (R.le_refl _)))) _))

/-- **Polynomials are Lipschitz on balls.** -/
theorem peval_lip {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ (p : List Cx) (x y : Cx), R.Le (norm x) ρ → R.Le (norm y) ρ →
    R.Le (norm (peval p x + -peval p y)) (Lp p ρ * norm (x + -y))
  | [], _, _, _, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.mul_nonneg (R.le_refl _) (norm_nonneg _))
  | a :: p, x, y, hx, hy => by
    have ih := peval_lip hρ p x y hx hy
    have hb := peval_bound hρ p y hy
    refine R.le_of_eqv_of_le (norm_respects (plip_alg _ _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_trans (norm_mul_le _ _) (rmul_le2 hx ih (R.le_trans (norm_nonneg x) hx) (norm_nonneg _)))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hb))) (R.le_of_eqv ?_)))
    exact RE.eqv [ρ, Lp p ρ, norm (x + -y), pS p * R.pw (ρ + R.ofQ 1) p.length]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.add (.mul (.var 0) (.var 1)) (.var 3)) (.var 2)) fun v => by qring

end Cx

end TDLean.Constructive
