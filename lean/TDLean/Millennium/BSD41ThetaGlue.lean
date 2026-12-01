import TDLean.Millennium.BSD41ThetaQ3
import TDLean.Millennium.BSD41Mellin3
import TDLean.Constructive.CxBSD41Ft
import TDLean.Constructive.CxBSD41Q4

/-!
# BSD rank 2: the theta functional equation (sign `+1`) and the entire continuation of `L(y² = x³ − 1681x, s)`,
choice-free

`E₄₁ : y² = x³ − 1681x` (the `χ₄₁`-twist of `32a2`, conductor `N = 53792 = 2⁵·41²`, root number
`χ₄₁(−32) = +1`). Its coefficients are `c41 n = χ₄₁(n mod 41)·aₙ(32a2)` (`BSD41ThetaQ3`), equal to the lattice
coefficient `Cx.c41L n = Σ_{a² + b² = n} T41(a, b)·a` (`c41_eq_L`); `|c41 n| ≤ 6n`, so `c41_bd : CBd c41 6`.

* `Phi_lat41` (`BSD41ThetaQ2`): `Φ(v) = Σ c41(n) e^{−βn eᵛ}` is the two-dimensional lattice sum `Lat41 T41`;
* `Cx.Lat41_transform` (`CxBSD41Ft`: residue-class Poisson summation + the transform `41·χ₄₁(k² + l²)` of
  `χ₄₁(v² + w²)` mod 41, `13448 = 82·164`) and `LatRot41` (the dual lattice is the original one rotated by `1 + i`, `rot41_even`) give
* **`Phi41_feq`**: `Φ(−u − log 41) = e^{2u} Φ(u − log 41)`, i.e. with `Ψ(u) = Φ(u − log 41) = Σ c41(n) e^{−2πn eᵘ/√N}`,
  **`Ψ(−u) = e^{2u} Ψ(u)`** — the theta transformation `F(1/(Ny)) = N y² F(y)` with root number **`+1`**;
* **`L_W41_continuation`**: `Λ(w) = I(w) + I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√N/2π)^w Γ(w) Σ c41(n) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false


/-! ## The lattice sums respect the argument -/

theorem qt_resp41 {t t' : R} (h : R.Eqv t t') (m : Nat) : Eqv (qt t m) (qt t' m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h))))

theorem Lat41_resp (U : Nat → Nat → Int) {t t' : R} (h : R.Eqv t t') : Eqv (Lat41 U t) (Lat41 U t') := by
  have hW : ∀ w hw, Eqv (Psw41 w hw t) (Psw41 w hw t') := fun w hw =>
    dLim_congr _ _ fun m => mul_respects (eqv_refl _) (qt_resp41 h m)
  have hO : ∀ w hw, Eqv (Pso41 w hw t) (Pso41 w hw t') := fun w hw =>
    dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qt_resp41 h m))
  unfold Lat41
  refine esum_respects' fun r _ => esum_respects' fun s _ => mul_respects (eqv_refl _) (mul_respects ?_ ?_)
  · unfold Ocl41; exact add_respects (hO _ _) (neg_respects (hO _ _))
  · unfold Ecl41; exact add_respects (eqv_refl _) (add_respects (hW _ _) (hW _ _))

/-! ## Logarithms -/

theorem lna41 (a b c : Nat) (h : (a + 1) * (b + 1) - 1 = c) : R.Eqv (R.lnat a + R.lnat b) (R.lnat c) := by
  have e := lnat_add a b
  rw [h] at e; exact e

theorem l163_41 : R.Eqv (R.lnat 163) (R.lnat 1 + R.lnat 1 + R.lnat 40) :=
  R.eqv_symm (R.eqv_trans (R.add_respects (lna41 1 1 3 (by decide)) (R.eqv_refl _)) (lna41 3 40 163 (by decide)))

theorem l53791_41 : R.Eqv (R.lnat 53791)
    (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 40 + R.lnat 40) := by
  generalize hL1 : R.lnat 1 = L1
  generalize hL40 : R.lnat 40 = L40
  have h3 : R.Eqv (L1 + L1) (R.lnat 3) := by rw [← hL1]; exact lna41 1 1 3 (by decide)
  have h7 : R.Eqv (R.lnat 3 + L1) (R.lnat 7) := by rw [← hL1]; exact lna41 3 1 7 (by decide)
  have h15 : R.Eqv (R.lnat 7 + L1) (R.lnat 15) := by rw [← hL1]; exact lna41 7 1 15 (by decide)
  have h31 : R.Eqv (R.lnat 15 + L1) (R.lnat 31) := by rw [← hL1]; exact lna41 15 1 31 (by decide)
  have h1311 : R.Eqv (R.lnat 31 + L40) (R.lnat 1311) := by rw [← hL40]; exact lna41 31 40 1311 (by decide)
  have h53791 : R.Eqv (R.lnat 1311 + L40) (R.lnat 53791) := by rw [← hL40]; exact lna41 1311 40 53791 (by decide)
  have s1 : R.Eqv (L1 + L1 + L1) (R.lnat 7) := R.eqv_trans (R.add_respects h3 (R.eqv_refl _)) h7
  have s2 : R.Eqv (L1 + L1 + L1 + L1) (R.lnat 15) := R.eqv_trans (R.add_respects s1 (R.eqv_refl _)) h15
  have s3 : R.Eqv (L1 + L1 + L1 + L1 + L1) (R.lnat 31) := R.eqv_trans (R.add_respects s2 (R.eqv_refl _)) h31
  have s4 : R.Eqv (L1 + L1 + L1 + L1 + L1 + L40) (R.lnat 1311) := R.eqv_trans (R.add_respects s3 (R.eqv_refl _)) h1311
  exact R.eqv_symm (R.eqv_trans (R.add_respects s4 (R.eqv_refl _)) h53791)

/-! ## The functional equation -/

/-- The constant: `e^{(3/2)t} e^{(1/2)t} · 13448 · 4 = e^{2u}` at `t = u − (5/2) log 2 − log 41`. -/
theorem feq_const41 (u : R) (X : Cx) :
    Eqv ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 163))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 163)))) *
        ofR (R.ofQ (mq 13448)) * (ofZ 4 * X))
      (exp (ofR (R.ofQ (mq 2) * u)) * X) := by
  have e1 : R.Eqv (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 163)) *
      R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 163)))
      (R.exp (R.ofQ (mq 2) * u) * R.exp (-R.lnat 53791)) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.neg_respects l163_41))) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects l163_41))))
      (R.eqv_trans ?_ (R.eqv_symm (R.add_respects (R.eqv_refl _) (R.neg_respects l53791_41))))
    exact RE.eqv [u, R.lnat 1, R.lnat 40]
      (e1 := .add (.mul (.const (mq 3 * invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.add (.add (.var 1) (.var 1)) (.var 2)))))
        (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.add (.add (.add (.add (.add (.add (.var 1) (.var 1))
        (.var 1)) (.var 1)) (.var 1)) (.var 2)) (.var 2)))) fun v => by qrc
  have e2 : R.Eqv (R.exp (-R.lnat 53791) * R.ofQ (mq 53792)) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_lnat 53791)))
      (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _))
  refine eqv_trans ?_ (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _))
  refine eqv_trans (mul_respects (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' e1))
    (eqv_refl _)) (eqv_refl _)) ?_
  generalize R.exp (R.ofQ (mq 2) * u) = Y at *
  generalize R.exp (-R.lnat 53791) = Z at *
  have e3 : Eqv ((ofR (Y * Z) * ofR (R.ofQ (mq 13448))) * (ofZ 4 * X)) (ofR Y * (ofR (Z * R.ofQ (mq 53792)) * X)) := by
    refine eqv_trans (mul_respects (mul_respects (ofR_mul' _ _) (eqv_refl _)) (eqv_refl _)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _)))
    exact CE.eqv [ofR Y, ofR Z, X] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 13448))) (.mul (.const (mq 4)) (.var 2)))
      (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.const (mq 53792))) (.var 2))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans e3 (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (mul_respects (ofR_respects' e2) (eqv_refl _)) ?_
  exact CE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **The theta functional equation of `y² = x³ − 1681x`, root number `+1`**:
  `Φ(−u − log 41) = e^{2u} Φ(u − log 41)` for every real `u`, `Φ(v) = Σ c41(n) e^{−βn eᵛ}`. -/
theorem Phi41_feq : ThetaFE41 c41 c41_bd := fun u => by
  have a1 : R.Eqv (tU41 (-u + -R.lnat 40)) (-(u + -(R.ofQ (invSucc 1) * R.lnat 1)) + -R.lnat 163) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm l163_41)))
    exact RE.eqv [u, R.lnat 1, R.lnat 40]
      (e1 := .add (.add (.add (.neg (.var 0)) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      fun v => by qrc
  have a2 : R.Eqv (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 163) (tU41 (u + -R.lnat 1 + -R.lnat 40)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects l163_41)) ?_
    exact RE.eqv [u, R.lnat 1, R.lnat 40]
      (e1 := .add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  have a3 : R.Eqv (tU41 (u + -R.lnat 1 + -R.lnat 40 + R.lnat 1)) (tU41 (u + -R.lnat 40)) :=
    RE.eqv [u, R.lnat 1, R.lnat 40]
      (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 1)) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  refine eqv_trans (Phi_lat41 c41_eq_L c41_bd _) (eqv_trans (Lat41_resp T41 a1) ?_)
  refine eqv_trans (Lat41_transform _) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (Lat41_resp Tq41 a2) (LatRot41 _))) ?_
  refine eqv_trans (feq_const41 u _) (mul_respects (eqv_refl _) ?_)
  exact eqv_trans (Lat41_resp T41 a3) (eqv_symm (Phi_lat41 c41_eq_L c41_bd _))

/-- **The entire continuation and functional equation (sign `+1`) of `L(y² = x³ − 1681x, s)`, choice-free.** -/
theorem L_W41_continuation :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam41 c41 c41_bd w)) ∧
    (∀ w : Cx, Eqv (Lam41 c41 c41_bd (two + -w)) (Lam41 c41 c41_bd w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (Lam41 c41 c41_bd w)
        ((exp (-(w * ofR (lB + -R.lnat 40))) * Gam 1 S w (zstripB hσ) hS) * LB c41 c41_bd hσ) :=
  Lam41_continuation c41 c41_bd Phi41_feq

end TDLean.Millennium.BSD.MCx
