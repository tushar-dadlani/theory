/-
  TDLean.Constructive.CxWindNonneg -- **the winding number of a holomorphic function is a
  natural number** (W577a, the nonnegativity half of the argument principle).

  Let `F` have a derivative on a rectangle `rB` containing the disc `‖z − z₀‖ ≤ 4L` (`Cx.HoloR`),
  let the rectangle `r` lie in the disc `‖z − z₀‖ ≤ L/4`, and let `|F| ≥ 1/(c+1)` on `∂r`. Then
  **`∮_{∂r} F'/F = 2πi · n` with `n : Nat`** (`Cx.wind_nonneg`). Bishop's proof:
  * rescale, `G(u) = F(z₀ + Lu)` has a derivative on `‖u‖ ≤ 4` with explicit moduli (`Cx.scl_der`);
  * the monic Taylor model of `Cx.poly_approx` on `‖u‖ ≤ 1/4`, written in the variable `z` through
    the dilation `Cx.pdil` (CxPdil) and the shift `Cx.pshift`: `F(z) ≈ κ p(z)`, `p` monic of degree `N`,
    `|κ| ≤ 1`, within `1/(4(c+1))` on `r` (`Cx.scl_approx`), `N = 128B(8c+8) + 1`;
  * Rouché (`Cx.rouche`) between `F` and `κp`, the winding number does not see the scalar `κ`
    (`Cx.windI_smul`, the integrand `F'/F` is scale invariant), and `∮ p'/p = 2πi · #roots`
    (`Cx.poly_count`).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyApprox
import TDLean.Constructive.CxPdil
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## Algebra -/

theorem smul_der_alg (k A B C h : Cx) :
    Eqv ((k * A) + -(k * B) + -((k * C) * h)) (k * (A + -B + -(C * h))) :=
  ⟨RE.eqv [(k).re, (k).im, (A).re, (A).im, (B).re, (B).im, (C).re, (C).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))))) fun v => by qringc,
    RE.eqv [(k).re, (k).im, (A).re, (A).im, (B).re, (B).im, (C).re, (C).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))))) fun v => by qringc⟩

theorem smul_sub_alg (k A B : Cx) :
    Eqv (k * A + -(k * B)) (k * (A + -B)) :=
  ⟨RE.eqv [(k).re, (k).im, (A).re, (A).im, (B).re, (B).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
    RE.eqv [(k).re, (k).im, (A).re, (A).im, (B).re, (B).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩

theorem smul_inv_alg (A k I : Cx) :
    Eqv (A * (k * I)) ((k * A) * I) :=
  ⟨RE.eqv [(A).re, (A).im, (k).re, (k).im, (I).re, (I).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 5))))) fun v => by qringc,
    RE.eqv [(A).re, (A).im, (k).re, (k).im, (I).re, (I).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 4)))) fun v => by qringc⟩

theorem scl_arg_alg (z0 LcW u h : Cx) :
    Eqv (z0 + LcW * (u + h)) ((z0 + LcW * u) + LcW * h) :=
  ⟨RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (u).re, (u).im, (h).re, (h).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.var 6))) (.neg (.mul (.var 3) (.add (.var 5) (.var 7)))))))
      (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) fun v => by qringc,
    RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (u).re, (u).im, (h).re, (h).im]
      (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.var 7))) (.mul (.var 3) (.add (.var 4) (.var 6))))))
      (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))) fun v => by qringc⟩

theorem scl_lin_alg (LcW P h : Cx) :
    Eqv ((LcW * P) * h) (P * (LcW * h)) :=
  ⟨RE.eqv [(LcW).re, (LcW).im, (P).re, (P).im, (h).re, (h).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) fun v => by qringc,
    RE.eqv [(LcW).re, (LcW).im, (P).re, (P).im, (h).re, (h).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) fun v => by qringc⟩

theorem scl_sub_alg (z0 LcW z w : Cx) :
    Eqv ((z0 + LcW * z) + -(z0 + LcW * w)) (LcW * (z + -w)) :=
  ⟨RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))
      (e2 := (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 7))))))) fun v => by qringc,
    RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
      (e2 := (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 6)))))) fun v => by qringc⟩

theorem scl_norm_alg (z0 LcW u : Cx) :
    Eqv ((z0 + LcW * u) + -z0) (LcW * u) :=
  ⟨RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (u).re, (u).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.var 0))))
      (e2 := (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) fun v => by qringc,
    RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (u).re, (u).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg (.var 1))))
      (e2 := (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) fun v => by qringc⟩

theorem subzero_alg (u : Cx) :
    Eqv (u + -ofR (R.ofQ 0)) u :=
  ⟨RE.eqv [(u).re, (u).im]
      (e1 := (.add (.var 0) (.neg (.const 0))))
      (e2 := (.var 0)) fun v => by qringc,
    RE.eqv [(u).re, (u).im]
      (e1 := (.add (.var 1) (.neg (.const 0))))
      (e2 := (.var 1)) fun v => by qringc⟩

theorem sclback_alg (z0 LcW LiW z : Cx) :
    Eqv (z0 + LcW * (LiW * (z + -z0))) (z0 + (LcW * LiW) * (z + -z0)) :=
  ⟨RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (LiW).re, (LiW).im, (z).re, (z).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.var 6) (.neg (.var 0)))) (.neg (.mul (.var 5) (.add (.var 7) (.neg (.var 1))))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.add (.var 7) (.neg (.var 1)))) (.mul (.var 5) (.add (.var 6) (.neg (.var 0))))))))))
      (e2 := (.add (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.var 6) (.neg (.var 0)))) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.var 7) (.neg (.var 1)))))))) fun v => by qringc,
    RE.eqv [(z0).re, (z0).im, (LcW).re, (LcW).im, (LiW).re, (LiW).im, (z).re, (z).im]
      (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.var 7) (.neg (.var 1)))) (.mul (.var 5) (.add (.var 6) (.neg (.var 0)))))) (.mul (.var 3) (.add (.mul (.var 4) (.add (.var 6) (.neg (.var 0)))) (.neg (.mul (.var 5) (.add (.var 7) (.neg (.var 1))))))))))
      (e2 := (.add (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.var 7) (.neg (.var 1)))) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.var 6) (.neg (.var 0))))))) fun v => by qringc⟩

theorem one_sub_alg (z0 z : Cx) :
    Eqv (z0 + ofR (R.ofQ 1) * (z + -z0)) z :=
  ⟨RE.eqv [(z0).re, (z0).im, (z).re, (z).im]
      (e1 := (.add (.var 0) (.add (.mul (.const 1) (.add (.var 2) (.neg (.var 0)))) (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 1))))))))
      (e2 := (.var 2)) fun v => by qringc,
    RE.eqv [(z0).re, (z0).im, (z).re, (z).im]
      (e1 := (.add (.var 1) (.add (.mul (.const 1) (.add (.var 3) (.neg (.var 1)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 0)))))))
      (e2 := (.var 3)) fun v => by qringc⟩

theorem pdil_coef_alg (c P Q : Cx) :
    Eqv (c * (P * Q)) ((P * c) * Q) :=
  ⟨RE.eqv [(c).re, (c).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 5))))) fun v => by qringc,
    RE.eqv [(c).re, (c).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 4)))) fun v => by qringc⟩

theorem pdil_eval_alg (a x c P : Cx) :
    Eqv (a + x * (c * P)) (a + (c * x) * P) :=
  ⟨RE.eqv [(a).re, (a).im, (x).re, (x).im, (c).re, (c).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))
      (e2 := (.add (.var 0) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 7)))))) fun v => by qringc,
    RE.eqv [(a).re, (a).im, (x).re, (x).im, (c).re, (c).im, (P).re, (P).im]
      (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      (e2 := (.add (.var 1) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 6))))) fun v => by qringc⟩

theorem kappa_alg (E Pi Pc Y : Cx) :
    Eqv ((E * Pi) * (Pc * Y)) (E * ((Pi * Pc) * Y)) :=
  ⟨RE.eqv [(E).re, (E).im, (Pi).re, (Pi).im, (Pc).re, (Pc).im, (Y).re, (Y).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6))))))) fun v => by qringc,
    RE.eqv [(E).re, (E).im, (Pi).re, (Pi).im, (Pc).re, (Pc).im, (Y).re, (Y).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7))))))) fun v => by qringc⟩

theorem arg_alg (LiW z0 z : Cx) :
    Eqv (LiW * (-z0 + z)) (LiW * (z + -z0) + -ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(LiW).re, (LiW).im, (z0).re, (z0).im, (z).re, (z).im]
      (e1 := (.add (.mul (.var 0) (.add (.neg (.var 2)) (.var 4))) (.neg (.mul (.var 1) (.add (.neg (.var 3)) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 2)))) (.neg (.mul (.var 1) (.add (.var 5) (.neg (.var 3)))))) (.neg (.const 0)))) fun v => by qringc,
    RE.eqv [(LiW).re, (LiW).im, (z0).re, (z0).im, (z).re, (z).im]
      (e1 := (.add (.mul (.var 0) (.add (.neg (.var 3)) (.var 5))) (.mul (.var 1) (.add (.neg (.var 2)) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 3)))) (.mul (.var 1) (.add (.var 4) (.neg (.var 2))))) (.neg (.const 0)))) fun v => by qringc⟩

theorem lead_alg (Pc Pi : Cx) :
    Eqv (Pc * (Pi * ofR (R.ofQ 1))) (Pc * Pi) :=
  ⟨RE.eqv [(Pc).re, (Pc).im, (Pi).re, (Pi).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))))))
      (e2 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) fun v => by qringc,
    RE.eqv [(Pc).re, (Pc).im, (Pi).re, (Pi).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))) (.mul (.var 1) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) fun v => by qringc⟩

theorem splitw_alg (V P : Cx) :
    Eqv V (P + (V + -P)) :=
  ⟨RE.eqv [(V).re, (V).im, (P).re, (P).im]
      (e1 := (.var 0))
      (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2))))) fun v => by qringc,
    RE.eqv [(V).re, (V).im, (P).re, (P).im]
      (e1 := (.var 1))
      (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3))))) fun v => by qringc⟩

theorem q_L4 (L' : Nat) : Q.Eqv (mq (L' + 1) * (mq 4 * rho 0)) (mq (4 * (L' + 1))) := by
  unfold Q.Eqv rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem q_L3 (L' : Nat) : Q.Eqv (invSucc L' * (mq (L' + 1) * invSucc 3)) (invSucc 3) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- `(P+1)/((c+1)(P+1)) = 1/(c+1)`. -/
theorem q_kg (c P : Nat) : Q.Eqv (mq (P + 1) * invSucc (c * (P + 1) + P)) (invSucc c) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem eps_alg (c : Nat) :
    Q.Eqv (invSucc (4 * c + 3) + invSucc (2 * c + 1) + invSucc (4 * c + 3)) (invSucc c) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

theorem ofQ_mulW (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => by
    simp only [RE.ev]; exact Q.eqv_refl _

theorem one_mul_norm (X : Cx) : R.Eqv (R.ofQ 1 * norm X) (norm X) :=
  RE.eqv [norm X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc

theorem one_mul_one : R.Eqv (R.ofQ 1 * R.ofQ 1) (R.ofQ 1) :=
  RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => by simp only [RE.ev]; decide

theorem zero_add_q (q : Q) : R.Eqv (R.ofQ q) (R.ofQ 0 + R.ofQ q) :=
  RE.eqv [] (e1 := .const q) (e2 := .add (.const 0) (.const q)) fun v => by
    simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv q)

theorem cRw_le (B N : Nat) : Q.Le (cR 0 B N + cR 0 B N) (mq (128 * B) * invSucc N) := by
  have h := qpw_half_le N
  unfold cR
  generalize qpw (invSucc 1) N = p at h
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv _ (mq (128 * B) * p) by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    (Q.mul_le_mul_left' (ofInt_nonneg _) h)

theorem fracW_le {a b c : Nat} (h : a * (c + 1) ≤ b + 1) : Q.Le (mq a * invSucc b) (invSucc c) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have h' : ((a * (c + 1) : Nat) : Int) ≤ ((b + 1 : Nat) : Int) := Int.ofNat_le.2 h
  push_cast at h' ⊢
  calc _ = (a : Int) * (c + 1) := by iring
    _ ≤ b + 1 := h'
    _ = _ := by iring

theorem pow_one_w : ∀ n, Eqv (pow (ofR (R.ofQ 1)) n) (ofR (R.ofQ 1))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_one_w n) (eqv_refl _)) (one_mul_eqv' _)

/-- `‖V‖ ≤ ‖P‖ + ‖V − P‖`. -/
theorem norm_split_w (V P : Cx) : R.Le (norm V) (norm P + norm (V + -P)) :=
  R.le_trans (R.le_of_eqv (norm_respects (splitw_alg V P))) (norm_add_le _ _)

theorem ds_db0 {u : Cx} (h : DS (ofR (R.ofQ 0)) 0 u) : DB (ofR (R.ofQ 0)) 0 u :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))

/-! ## Scalar multiples -/

theorem norm_smul_le {κ : Cx} (hκ : R.Le (norm κ) (R.ofQ 1)) (X : Cx) : R.Le (norm (κ * X)) (norm X) :=
  R.le_trans (norm_mul_le κ X) (R.le_trans (R.mul_le_mul_nonneg hκ (norm_nonneg X)) (R.le_of_eqv (one_mul_norm X)))

/-- `κF` with `|κ| ≤ 1`: the same moduli and bounds. -/
def HoloR.smul {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') (κ : Cx) (hκ : R.Le (norm κ) (R.ofQ 1)) :
    HoloR r (fun z => κ * F z) (fun z => κ * F' z) :=
  ⟨h.ωd, h.ωF, h.ωF', h.B, h.B',
    fun k z hh hz hzh hle => R.le_trans (R.le_of_eqv (norm_respects (smul_der_alg κ _ _ _ _)))
      (R.le_trans (norm_smul_le hκ _) (h.der k z hh hz hzh hle)),
    fun k z w hz hw hle => R.le_trans (R.le_of_eqv (norm_respects (smul_sub_alg κ _ _)))
      (R.le_trans (norm_smul_le hκ _) (h.uF k z w hz hw hle)),
    fun k z w hz hw hle => R.le_trans (R.le_of_eqv (norm_respects (smul_sub_alg κ _ _)))
      (R.le_trans (norm_smul_le hκ _) (h.uF' k z w hz hw hle)),
    fun z hz => R.le_trans (norm_smul_le hκ _) (h.bF z hz),
    fun z hz => R.le_trans (norm_smul_le hκ _) (h.bF' z hz),
    fun e => mul_respects (eqv_refl _) (h.eF e),
    fun e => mul_respects (eqv_refl _) (h.eF' e)⟩

/-- The integrand `F'/F` does not see a scalar factor, where `|F| ≥ 1/(c+1)`. -/
theorem wF_smul {F F' : Cx → Cx} {κ z : Cx} {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hl : R.Le (R.ofQ (invSucc c)) (norm (κ * F z))) (hl' : R.Le (R.ofQ (invSucc c)) (norm (F z))) :
    Eqv (wF (fun z => κ * F z) (fun z => κ * F' z) (E' + 1) z) (wF F F' (E' + 1) z) :=
  have e3 : Eqv (inv (F z) ⟨c, hl'⟩) (κ * inv (κ * F z) ⟨c, hl⟩) :=
    inv_unique (mul_inv _ _) (eqv_trans (smul_inv_alg _ _ _) (mul_inv _ _))
  eqv_trans (mul_respects (eqv_refl _) (kern0_inv hE hl))
    (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (kern0_inv hE hl'))
      (eqv_trans (mul_respects (eqv_refl _) e3) (smul_inv_alg _ _ _))))

theorem bdlow_of_smul {r : Rct} {F : Cx → Cx} {κ : Cx} (hκ : R.Le (norm κ) (R.ofQ 1)) {c : Nat}
    (hlow : BdLowF r (fun z => κ * F z) c) : BdLowF r F c :=
  fun t => ⟨R.le_trans (hlow t).1 (norm_smul_le hκ _), R.le_trans (hlow t).2.1 (norm_smul_le hκ _),
    R.le_trans (hlow t).2.2.1 (norm_smul_le hκ _), R.le_trans (hlow t).2.2.2 (norm_smul_le hκ _)⟩

/-- **The winding number is scale invariant.** -/
theorem windI_smul {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {κ : Cx} (hκ : R.Le (norm κ) (R.ofQ 1))
    {c E' M : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hlow : BdLowF r (fun z => κ * F z) c) :
    Eqv (windI (h.smul κ hκ) (E' + 1) hM) (windI h (E' + 1) hM) :=
  rint_congr_bd ((h.smul κ hκ).ucs (E' + 1)).2 (h.ucs (E' + 1)).2 hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact wF_smul hE (hlow t).1 (R.le_trans (hlow t).1 (norm_smul_le hκ _))
      · exact wF_smul hE (hlow t).2.1 (R.le_trans (hlow t).2.1 (norm_smul_le hκ _)))
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact wF_smul hE (hlow t).2.2.1 (R.le_trans (hlow t).2.2.1 (norm_smul_le hκ _))
      · exact wF_smul hE (hlow t).2.2.2 (R.le_trans (hlow t).2.2.2 (norm_smul_le hκ _)))

/-! ## Rescaling to the unit disc -/

/-- `L = L' + 1` and `1/L` as complex constants. -/
abbrev LcW (L' : Nat) : Cx := ofR (R.ofQ (mq (L' + 1)))
abbrev LiW (L' : Nat) : Cx := ofR (R.ofQ (invSucc L'))

/-- `u ↦ F(z₀ + L u)` and its derivative `L F'(z₀ + L u)`. -/
abbrev sclF (F : Cx → Cx) (z0 : Cx) (L' : Nat) (u : Cx) : Cx := F (z0 + LcW L' * u)
abbrev sclD (F' : Cx → Cx) (z0 : Cx) (L' : Nat) (u : Cx) : Cx := LcW L' * F' (z0 + LcW L' * u)

theorem norm_LcW (L' : Nat) (u : Cx) : R.Eqv (norm (LcW L' * u)) (R.ofQ (mq (L' + 1)) * norm u) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))

theorem norm_LiW (L' : Nat) (u : Cx) : R.Eqv (norm (LiW L' * u)) (R.ofQ (invSucc L') * norm u) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.eqv_refl _))

theorem LiW_LcW (L' : Nat) : Eqv (LiW L' * LcW L') (ofR (R.ofQ 1)) := eta_k L'
theorem LcW_LiW (L' : Nat) : Eqv (LcW L' * LiW L') (ofR (R.ofQ 1)) := eqv_trans (mul_comm' _ _) (eta_k L')

section Scale
variable {rB : Rct} {F F' : Cx → Cx} (hB : HoloR rB F F') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)

include hsub

theorem scl_mem {u : Cx} (hu : DB (ofR (R.ofQ 0)) 0 u) : rB.In (z0 + LcW L' * u) :=
  hsub _ (R.le_trans (R.le_of_eqv (norm_respects (scl_norm_alg z0 _ u))) (R.le_trans (R.le_of_eqv (norm_LcW L' u))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv_of_le (R.eqv_symm (norm_respects (subzero_alg u))) hu))
      (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_L4 L')))))))

include hB

theorem scl_der :
    HasDerivOnD (DB (ofR (R.ofQ 0)) 0) (fun u _ => sclF F z0 L' u) (fun u _ => sclD F' z0 L' u)
      (fun k => hB.ωd (k * (L' + 1) + L') * (L' + 1) + L') := by
  intro k u h hu huh hle
  have hz : rB.In (z0 + LcW L' * u) := scl_mem z0 L' hsub hu
  have hzh : rB.In ((z0 + LcW L' * u) + LcW L' * h) :=
    Rct.In_respects (scl_arg_alg z0 _ u h) (scl_mem z0 L' hsub huh)
  have hle' : R.Le (norm (LcW L' * h)) (R.ofQ (invSucc (hB.ωd (k * (L' + 1) + L')))) :=
    R.le_trans (R.le_of_eqv (norm_LcW L' h)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hle)
      (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_kg _ _)))))
  have d := hB.der (k * (L' + 1) + L') (z0 + LcW L' * u) (LcW L' * h) hz hzh hle'
  refine R.le_trans (R.le_of_eqv (norm_respects ?_)) (R.le_trans d ?_)
  · exact add_respects (add_respects (hB.eF (scl_arg_alg z0 _ u h)) (eqv_refl _)) (neg_respects (scl_lin_alg _ _ h))
  · refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_of_eqv (norm_LcW L' h))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) ?_
    refine R.mul_le_mul_nonneg ?_ (norm_nonneg h)
    exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_kg _ _))))

theorem scl_uc : ∀ k z w, DS (ofR (R.ofQ 0)) 0 z → DS (ofR (R.ofQ 0)) 0 w →
    R.Le (norm (z + -w)) (R.ofQ (invSucc (hB.ωF k * (L' + 1) + L'))) →
    R.Le (norm (sclF F z0 L' z + -sclF F z0 L' w)) (R.ofQ (invSucc k)) :=
  fun k z w hz hw hle => hB.uF k _ _ (scl_mem z0 L' hsub (ds_db0 hz)) (scl_mem z0 L' hsub (ds_db0 hw))
    (R.le_trans (R.le_of_eqv (norm_respects (scl_sub_alg z0 _ z w))) (R.le_trans (R.le_of_eqv (norm_LcW L' _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hle)
        (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_kg _ _)))))))

theorem scl_bd : ∀ w, DB (ofR (R.ofQ 0)) 0 w → R.Le (norm (sclF F z0 L' w)) (R.ofQ (mq hB.B)) :=
  fun _ hw => hB.bF _ (scl_mem z0 L' hsub hw)

theorem scl_bdS : ∀ w, DS (ofR (R.ofQ 0)) 0 w → R.Le (norm (sclF F z0 L' w)) (R.ofQ (mq hB.B)) :=
  fun _ hw => hB.bF _ (scl_mem z0 L' hsub (ds_db0 hw))

theorem sclD_bd : ∀ w, DB (ofR (R.ofQ 0)) 0 w → R.Le (norm (sclD F' z0 L' w)) (R.ofQ (mq ((L' + 1) * hB.B'))) :=
  fun _ hw => R.le_trans (R.le_of_eqv (norm_LcW L' _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (hB.bF' _ (scl_mem z0 L' hsub hw))) (R.le_of_eqv (mq_mul _ _)))

omit hsub in
theorem scl_resp {a b : Cx} (e : Eqv a b) : Eqv (sclF F z0 L' a) (sclF F z0 L' b) :=
  hB.eF (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e))

omit hsub in
theorem sclD_resp {a b : Cx} (e : Eqv a b) : Eqv (sclD F' z0 L' a) (sclD F' z0 L' b) :=
  mul_respects (eqv_refl _) (hB.eF' (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e)))

/-- The Taylor coefficients of the rescaled function at `0`. -/
abbrev sclA : Nat → Cx := tcoef (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub)

/-- **The monic model in the original variable**: `p(z) = Lᴺ q((z − z₀)/L)`, `q` the model of `poly_approx`. -/
abbrev sclP (K N : Nat) : List Cx :=
  pshift (pscale (pow (LcW L') N) (pdil (LiW L') (mpoly (sclA hB z0 L' hsub) K N))) (-z0)

theorem sclP_length (K N : Nat) : (sclP hB z0 L' hsub K N).length = N + 1 := by
  rw [pshift_length, pscale_length, pdil_length, mpoly_length]

theorem sclP_lead (K N : Nat) : Eqv (pcoef (sclP hB z0 L' hsub K N) N) (ofR (R.ofQ 1)) :=
  eqv_trans (pshift_lead _ _ N (by rw [pscale_length, pdil_length, mpoly_length]))
    (eqv_trans (pcoef_pscale _ _ N) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (pcoef_pdil _ _ N)
      (mul_respects (eqv_refl _) (mpoly_lead _ K N))))
      (eqv_trans (lead_alg _ _) (eqv_trans (eqv_symm (pow_mul _ _ N))
        (eqv_trans (pow_respects (LcW_LiW L') N) (pow_one_w N))))))

end Scale

/-- The scalar `κ = η L^{−N}`. -/
abbrev sclK (L' K N : Nat) : Cx := ofR (R.ofQ (invSucc K)) * pow (LiW L') N

theorem norm_LiW_le (L' : Nat) : R.Le (norm (LiW L')) (R.ofQ 1) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg L')))
    (R.ofQ_le (invSucc_le_one L')))

theorem sclK_norm (L' K N : Nat) : R.Le (norm (sclK L' K N)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (rmul_le2
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg K))) (R.ofQ_le (invSucc_le_one K)))
    (R.le_trans (norm_pow_le_pw _ N) (R.pw_le_one (norm_nonneg _) (norm_LiW_le L') N))
    (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _)) (R.le_of_eqv (one_mul_one)))

section Approx
variable {rB : Rct} {F F' : Cx → Cx} (hB : HoloR rB F F') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)

/-- **The model approximates `F`** on `‖z − z₀‖ ≤ L/4`, within `2 c_R(0, B, N) + 1/(K+1)`. -/
theorem scl_approx (K N : Nat) {z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3))) :
    R.Le (norm (F z + -(sclK L' K N * peval (sclP hB z0 L' hsub K N) z)))
      (R.ofQ (cR 0 hB.B N + cR 0 hB.B N) + R.ofQ (invSucc K)) := by
  have hz4 : R.Le (norm (LiW L' * (z + -z0) + -ofR (R.ofQ 0))) (R.ofQ (invSucc (4 * 0 + 3))) :=
    R.le_trans (R.le_of_eqv (norm_respects (subzero_alg _))) (R.le_trans (R.le_of_eqv (norm_LiW L' _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hz)
        (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_L3 L'))))))
  have pa := poly_approx hz4 (scl_der hB z0 L' hsub) (scl_resp hB z0 L') (sclD_resp hB z0 L') (scl_bd hB z0 L' hsub)
    (sclD_bd hB z0 L' hsub) (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) K N
  refine R.le_trans (R.le_of_eqv (norm_respects (add_respects ?_ (neg_respects ?_)))) pa
  · exact hB.eF (eqv_symm (eqv_trans (sclback_alg z0 _ _ z) (eqv_trans (add_respects (eqv_refl _)
      (mul_respects (LcW_LiW L') (eqv_refl _))) (one_sub_alg z0 z))))
  · exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (peval_pshift _ _ z) (eqv_trans (peval_pscale _ _ _)
      (mul_respects (eqv_refl _) (eqv_trans (peval_pdil _ _ _) (peval_respects_arg _ (arg_alg _ z0 z)))))))
      (eqv_trans (kappa_alg _ _ _ _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_trans
        (eqv_symm (pow_mul _ _ N)) (eqv_trans (pow_respects (LiW_LcW L') N) (pow_one_w N))) (eqv_refl _))
        (one_mul_eqv' _))))

end Approx

/-! ## The winding number is a natural number -/

/-- **Nonnegativity of the winding number**: `F` with a derivative on a rectangle `rB` containing the
  disc `‖z − z₀‖ ≤ 4L`, the rectangle `r` inside the disc `‖z − z₀‖ ≤ L/4`, `|F| ≥ 1/(c+1)` on `∂r`;
  then `∮_{∂r} F'/F = 2πi · n` with `n : Nat`. -/
theorem wind_nonneg {r rB : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') (hB : HoloR rB F F') {z0 : Cx} {L' : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
    (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
    {c E' M : Nat} (hE : 2 * (2 * (2 * c + 1) + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hlow : BdLowF r F c) :
    ∃ n : Nat, Eqv (windI hF (E' + 1) hM) (c2pi * ofR (R.ofQ (mq n))) := by
  have hκ := sclK_norm L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)
  have hN : 128 * hB.B * (2 * (4 * c + 3) + 1 + 1) ≤ 128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1 + 1 :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  have herr : ∀ z, r.In z → R.Le (norm (F z + -(sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z)))
      (R.ofQ (invSucc (4 * c + 3))) := fun z hz =>
    R.le_trans (scl_approx hB z0 L' hsub _ _ (hin z hz)) (R.le_trans (R.add_le_add
      (R.ofQ_le (Q.le_trans (cRw_le _ _) (fracW_le hN))) (R.le_refl _))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double (4 * c + 3))))))
  have hbd : ∀ z, r.In z → R.Le (R.ofQ (invSucc c)) (norm (F z)) →
      R.Le (norm (F z + -(sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
        peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z)) + R.ofQ (invSucc (2 * c + 1)))
        (norm (sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
          peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z)) := fun z hz hl => by
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * c + 3))) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (herr z hz) (R.le_refl _)) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)
      (R.ofQ_eqv (eps_alg c)))) ?_
    exact R.le_trans hl (R.le_trans (norm_split_w _ _) (R.add_le_add (R.le_refl _) (herr z hz)))
  have hR : BdRou r F (fun z => sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z) (2 * c + 1) := fun t =>
    ⟨hbd _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (hlow t).1,
     hbd _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (hlow t).2.1,
     hbd _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (hlow t).2.2.1,
     hbd _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩
  have hlowG : BdLowF r (fun z => sclK L' (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) z) (2 * c + 1) := fun t =>
    ⟨R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.2.2⟩
  have e1 := rouche hF ((polyHolo (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) hM).smul _ hκ)
    hE hM hM1 hR
  have e2 := windI_smul (polyHolo (sclP hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) hM) hκ hE hM hlowG
  have e3 := poly_count hM hM1 (sclP_length hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1))
    (sclP_lead hB z0 L' hsub (2 * (4 * c + 3) + 1) (128 * hB.B * (2 * (4 * c + 3) + 1 + 1) + 1)) (bdlow_of_smul hκ hlowG) hE
  exact ⟨_, eqv_trans e1 (eqv_trans e2 e3)⟩

end Cx

end TDLean.Constructive
