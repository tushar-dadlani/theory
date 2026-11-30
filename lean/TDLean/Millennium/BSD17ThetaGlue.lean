import TDLean.Millennium.BSD17ThetaQ2
import TDLean.Millennium.BSD17Mellin3
import TDLean.Constructive.CxBSD17Ft
import TDLean.Constructive.CxBSD17Q4

/-!
# BSD rank 2: the theta functional equation (sign `+1`) and the entire continuation of `L(y² = x³ − 17x, s)`,
choice-free

`E : y² = x³ − 17x` (conductor `N = 9248 = 2⁵·17²`, CM by `ℤ[i]`, Hecke character `ψ(α) = χ̄(α)α` on primary `α`,
`χ(α) = (17/α)₄`). Its lattice coefficient is `c17 n = Σ_{a² + b² = n} T17(a, b)·a` (`CxBSD17Defs`), i.e.
`Σ_{α primary, Nα = n} Re(χ̄(α)α)`; `|c17 n| ≤ 6n` (`Cx.c17_lin`), so `c17_bd : CBd c17 256`.

* `Phi_lat17` (`BSD17ThetaQ2`): `Φ(v) = Σ c17(n) e^{−βn eᵛ}` is the two-dimensional lattice sum `Lat17 T17`;
* `Cx.Lat17_transform` (`CxBSD17Ft`: residue-class Poisson summation + the Gauss sums of the quartic character,
  `2312 = 34·68`) and `LatRot17` (the dual lattice is the original one rotated by `1 + i`, `rot17_even`) give
* **`Phi17_feq`**: `Φ(−u − log 17) = e^{2u} Φ(u − log 17)`, i.e. with `Ψ(u) = Φ(u − log 17) = Σ c17(n) e^{−2πn eᵘ/√N}`,
  **`Ψ(−u) = e^{2u} Ψ(u)`** — the theta transformation `F(1/(Ny)) = N y² F(y)` with root number **`+1`**;
* **`L_W17_continuation`**: `Λ(w) = I(w) + I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√N/2π)^w Γ(w) Σ c17(n) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- **`|c17 n| ≤ 256 n`.** -/
theorem c17_bd : CBd c17 256 := fun m =>
  Nat.le_trans (c17_lin (m + 1)) (Nat.mul_le_mul_right _ (by decide))

/-! ## The lattice sums respect the argument -/

theorem qt_resp17 {t t' : R} (h : R.Eqv t t') (m : Nat) : Eqv (qt t m) (qt t' m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h))))

theorem Lat17_resp (U : Nat → Nat → Int) {t t' : R} (h : R.Eqv t t') : Eqv (Lat17 U t) (Lat17 U t') := by
  have hW : ∀ w hw, Eqv (Psw17 w hw t) (Psw17 w hw t') := fun w hw =>
    dLim_congr _ _ fun m => mul_respects (eqv_refl _) (qt_resp17 h m)
  have hO : ∀ w hw, Eqv (Pso17 w hw t) (Pso17 w hw t') := fun w hw =>
    dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qt_resp17 h m))
  unfold Lat17
  refine esum_respects' fun r _ => esum_respects' fun s _ => mul_respects (eqv_refl _) (mul_respects ?_ ?_)
  · unfold Ocl17; exact add_respects (hO _ _) (neg_respects (hO _ _))
  · unfold Ecl17; exact add_respects (eqv_refl _) (add_respects (hW _ _) (hW _ _))

/-! ## Logarithms -/

theorem lna17 (a b c : Nat) (h : (a + 1) * (b + 1) - 1 = c) : R.Eqv (R.lnat a + R.lnat b) (R.lnat c) := by
  have e := lnat_add a b
  rw [h] at e; exact e

theorem l67_17 : R.Eqv (R.lnat 67) (R.lnat 1 + R.lnat 1 + R.lnat 16) :=
  R.eqv_symm (R.eqv_trans (R.add_respects (lna17 1 1 3 (by decide)) (R.eqv_refl _)) (lna17 3 16 67 (by decide)))

theorem l9247_17 : R.Eqv (R.lnat 9247)
    (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 16 + R.lnat 16) := by
  generalize hL1 : R.lnat 1 = L1
  generalize hL16 : R.lnat 16 = L16
  have h3 : R.Eqv (L1 + L1) (R.lnat 3) := by rw [← hL1]; exact lna17 1 1 3 (by decide)
  have h7 : R.Eqv (R.lnat 3 + L1) (R.lnat 7) := by rw [← hL1]; exact lna17 3 1 7 (by decide)
  have h15 : R.Eqv (R.lnat 7 + L1) (R.lnat 15) := by rw [← hL1]; exact lna17 7 1 15 (by decide)
  have h31 : R.Eqv (R.lnat 15 + L1) (R.lnat 31) := by rw [← hL1]; exact lna17 15 1 31 (by decide)
  have h543 : R.Eqv (R.lnat 31 + L16) (R.lnat 543) := by rw [← hL16]; exact lna17 31 16 543 (by decide)
  have h9247 : R.Eqv (R.lnat 543 + L16) (R.lnat 9247) := by rw [← hL16]; exact lna17 543 16 9247 (by decide)
  have s1 : R.Eqv (L1 + L1 + L1) (R.lnat 7) := R.eqv_trans (R.add_respects h3 (R.eqv_refl _)) h7
  have s2 : R.Eqv (L1 + L1 + L1 + L1) (R.lnat 15) := R.eqv_trans (R.add_respects s1 (R.eqv_refl _)) h15
  have s3 : R.Eqv (L1 + L1 + L1 + L1 + L1) (R.lnat 31) := R.eqv_trans (R.add_respects s2 (R.eqv_refl _)) h31
  have s4 : R.Eqv (L1 + L1 + L1 + L1 + L1 + L16) (R.lnat 543) := R.eqv_trans (R.add_respects s3 (R.eqv_refl _)) h543
  exact R.eqv_symm (R.eqv_trans (R.add_respects s4 (R.eqv_refl _)) h9247)

/-! ## The functional equation -/

/-- The constant: `e^{(3/2)t} e^{(1/2)t} · 2312 · 4 = e^{2u}` at `t = u − (5/2) log 2 − log 17`. -/
theorem feq_const17 (u : R) (X : Cx) :
    Eqv ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 67))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 67)))) *
        ofR (R.ofQ (mq 2312)) * (ofZ 4 * X))
      (exp (ofR (R.ofQ (mq 2) * u)) * X) := by
  have e1 : R.Eqv (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 67)) *
      R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 67)))
      (R.exp (R.ofQ (mq 2) * u) * R.exp (-R.lnat 9247)) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.neg_respects l67_17))) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects l67_17))))
      (R.eqv_trans ?_ (R.eqv_symm (R.add_respects (R.eqv_refl _) (R.neg_respects l9247_17))))
    exact RE.eqv [u, R.lnat 1, R.lnat 16]
      (e1 := .add (.mul (.const (mq 3 * invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.add (.add (.var 1) (.var 1)) (.var 2)))))
        (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.add (.add (.add (.add (.add (.add (.var 1) (.var 1))
        (.var 1)) (.var 1)) (.var 1)) (.var 2)) (.var 2)))) fun v => by qrc
  have e2 : R.Eqv (R.exp (-R.lnat 9247) * R.ofQ (mq 9248)) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_lnat 9247)))
      (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _))
  refine eqv_trans ?_ (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _))
  refine eqv_trans (mul_respects (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' e1))
    (eqv_refl _)) (eqv_refl _)) ?_
  generalize R.exp (R.ofQ (mq 2) * u) = Y at *
  generalize R.exp (-R.lnat 9247) = Z at *
  have e3 : Eqv ((ofR (Y * Z) * ofR (R.ofQ (mq 2312))) * (ofZ 4 * X)) (ofR Y * (ofR (Z * R.ofQ (mq 9248)) * X)) := by
    refine eqv_trans (mul_respects (mul_respects (ofR_mul' _ _) (eqv_refl _)) (eqv_refl _)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _)))
    exact CE.eqv [ofR Y, ofR Z, X] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 2312))) (.mul (.const (mq 4)) (.var 2)))
      (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.const (mq 9248))) (.var 2))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans e3 (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (mul_respects (ofR_respects' e2) (eqv_refl _)) ?_
  exact CE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **The theta functional equation of `y² = x³ − 17x`, root number `+1`**:
  `Φ(−u − log 17) = e^{2u} Φ(u − log 17)` for every real `u`, `Φ(v) = Σ c17(n) e^{−βn eᵛ}`. -/
theorem Phi17_feq : ThetaFE17 c17 c17_bd := fun u => by
  have a1 : R.Eqv (tU17 (-u + -R.lnat 16)) (-(u + -(R.ofQ (invSucc 1) * R.lnat 1)) + -R.lnat 67) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm l67_17)))
    exact RE.eqv [u, R.lnat 1, R.lnat 16]
      (e1 := .add (.add (.add (.neg (.var 0)) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      fun v => by qrc
  have a2 : R.Eqv (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat 67) (tU17 (u + -R.lnat 1 + -R.lnat 16)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects l67_17)) ?_
    exact RE.eqv [u, R.lnat 1, R.lnat 16]
      (e1 := .add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  have a3 : R.Eqv (tU17 (u + -R.lnat 1 + -R.lnat 16 + R.lnat 1)) (tU17 (u + -R.lnat 16)) :=
    RE.eqv [u, R.lnat 1, R.lnat 16]
      (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 1)) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  refine eqv_trans (Phi_lat17 c17_bd _) (eqv_trans (Lat17_resp T17 a1) ?_)
  refine eqv_trans (Lat17_transform _) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (Lat17_resp Tq17 a2) (LatRot17 _))) ?_
  refine eqv_trans (feq_const17 u _) (mul_respects (eqv_refl _) ?_)
  exact eqv_trans (Lat17_resp T17 a3) (eqv_symm (Phi_lat17 c17_bd _))

/-- **The entire continuation and functional equation (sign `+1`) of `L(y² = x³ − 17x, s)`, choice-free.** -/
theorem L_W17_continuation :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam17 c17 c17_bd w)) ∧
    (∀ w : Cx, Eqv (Lam17 c17 c17_bd (two + -w)) (Lam17 c17 c17_bd w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (Lam17 c17 c17_bd w)
        ((exp (-(w * ofR (lB + -R.lnat 16))) * Gam 1 S w (zstripB hσ) hS) * LB c17 c17_bd hσ) :=
  Lam17_continuation c17 c17_bd Phi17_feq

end TDLean.Millennium.BSD.MCx
