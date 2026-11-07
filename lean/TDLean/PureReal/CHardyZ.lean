/-
  TDLean.PureReal.CHardyZ -- **H98: Hardy's `Z`, with no axioms at all** (the parts of `TDLean.Constructive.CxHardyZ`
  the RH chain uses): on the critical line `w = 1/4 + it/2` (`C.wFD`), `Ξ(t) = −(1/8 + t²/2)·π^{−w}Γ(w)·ζ_C(1/2 + it)`
  (`C.Xi_zGam`); the factor `P(t) = (1/8 + t²/2)·π^{−w}Γ(w)` has `|P(t)|² ≥ 1/(K+1)` with `K` explicit (`C.lowP`), so
  **`Z(t) = −Ξ(t)/|P(t)|`** (`C.HZ`) is a real function with **`Z(t)² = |ζ(1/2 + it)|²`** (`C.HZ_sq`).

  Guards: `TDLean/Audit/PureRealWave138.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamLow

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `w = 1/4 + it/2` is in the strip domain. -/
theorem wFD (t : R) : FD 3 (cxM (wLine t)) 3 (wLine t) := by
  refine ⟨R.le_refl _, n1_le_cxM _, ?_⟩
  show R.Le (R.ofQ (invSucc 3)) (R.abs (R.ofQ (invSucc 3) + -R.ofQ (invSucc 1)) + R.abs (R.ofQ (invSucc 1) * t + -R.ofQ 0))
  have h1 : R.Le (R.ofQ (invSucc 3)) (R.abs (R.ofQ (invSucc 3) + -R.ofQ (invSucc 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
      (e2 := .neg (.add (.const (invSucc 3)) (.neg (.const (invSucc 1))))) fun _ =>
        show Q.Eqv (invSucc 3) (-(invSucc 3 + -invSucc 1)) by pring))
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
  exact R.le_trans (R.le_of_eqv (add_zero_sid (R.ofQ (invSucc 3)))) (R.add_le_add h1 (R.abs_nonneg _))

/-- `π^{−w}Γ(w)` on the line. -/
def zGam (t : R) : C :=
  cexp (-(wLine t * ofR R.lpi)) * Gam 3 (cxM (wLine t)) (wLine t) (FD_gd (wFD t)).1 (FD_gd (wFD t)).2

/-- **`ζ_C(1/2 + it)`** (evaluated at `2w`). -/
def zLine (t : R) : C :=
  zetaC 3 (cxM (wLine t) + cxM (wLine t)) (wLine t + wLine t) (FD_cdom (wFD t)).1.1
    (FD_cdom (wFD t)).1.2 ⟨3, (FD_cdom (wFD t)).2⟩

/-- `1/8 + t²/2`. -/
abbrev pT (t : R) : R := R.ofQ (invSucc 7) + R.ofQ (invSucc 1) * (t * t)

/-- `2w(w − 1/2) = −(1/8 + t²/2)` on the line. -/
theorem xi_poly_line (t : R) : Eqv (ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) (ofR (-pT t)) :=
  ⟨RE.eqv [t]
    (e1 := .add (.mul (.const 2) (.add (.mul (.const (invSucc 3)) (.add (.const (invSucc 3))
      (.neg (.const (invSucc 1))))) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0))
        (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0)))))))
      (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 3)) (.add (.mul (.const (invSucc 1)) (.var 0))
        (.neg (.const 0)))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.const (invSucc 3))
          (.neg (.const (invSucc 1)))))))))
    (e2 := .neg (.add (.const (invSucc 7)) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0)))))
    fun v => by
      show Q.Eqv (2 * (invSucc 3 * (invSucc 3 + -invSucc 1) + -(invSucc 1 * v 0 * (invSucc 1 * v 0 + -0))) +
          -(0 * (invSucc 3 * (invSucc 1 * v 0 + -0) + invSucc 1 * v 0 * (invSucc 3 + -invSucc 1))))
        (-(invSucc 7 + invSucc 1 * (v 0 * v 0)))
      generalize v 0 = a; pring,
   RE.eqv [t]
    (e1 := .add (.mul (.const 2) (.add (.mul (.const (invSucc 3)) (.add (.mul (.const (invSucc 1)) (.var 0))
      (.neg (.const 0)))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.const (invSucc 3))
        (.neg (.const (invSucc 1)))))))
      (.mul (.const 0) (.add (.mul (.const (invSucc 3)) (.add (.const (invSucc 3)) (.neg (.const (invSucc 1)))))
        (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.mul (.const (invSucc 1)) (.var 0))
          (.neg (.const 0))))))))
    (e2 := .const 0) fun v => by
      show Q.Eqv (2 * (invSucc 3 * (invSucc 1 * v 0 + -0) + invSucc 1 * v 0 * (invSucc 3 + -invSucc 1)) +
          0 * (invSucc 3 * (invSucc 3 + -invSucc 1) + -(invSucc 1 * v 0 * (invSucc 1 * v 0 + -0)))) 0
      generalize v 0 = a; pring⟩

/-- **`Ξ(t) = −(1/8 + t²/2)·π^{−w}Γ(w)·ζ_C(1/2 + it)`.** -/
theorem Xi_zGam (t : R) : Eqv (Xi (wLine t)) (ofR (-pT t) * (zGam t * zLine t)) :=
  eqv_trans (Xi_strip (wFD t)) (mul_respects (xi_poly_line t) (eqv_refl _))

/-! ## The factor is bounded away from `0` -/

theorem lowmul {a b : Q} {x y : R} (ha : R.Le (R.ofQ a) x) (hb : R.Le (R.ofQ b) y) (ha0 : Q.Le 0 a)
    (hb0 : Q.Le 0 b) : R.Le (R.ofQ (a * b)) (x * y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b))
    fun _ => Q.eqv_refl' _)) (R.le_trans (R.mul_le_mul_right_r ha (R.ofQ_le hb0))
      (R.mul_le_mul_left (R.le_trans (R.ofQ_le ha0) ha) hb))

theorem q_prod (A B : Nat) :
    Q.Eqv (invSucc (64 * (A * B + A + B) + 63)) ((invSucc 7 * invSucc 7) * (invSucc A * invSucc B)) := by pring

theorem pT_ge (t : R) : R.Le (R.ofQ (invSucc 7)) (pT t) :=
  R.le_trans (R.le_of_eqv (add_zero_sid (R.ofQ (invSucc 7)))) (R.add_le_add (R.le_refl _)
    (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_self_nonneg t)))

/-- `P(t) = (1/8 + t²/2)·π^{−w}Γ(w)`. -/
def zPf (t : R) : C := ofR (pT t) * zGam t

/-- **`|P(t)|² ≥ 1/(K+1)`** with `K` explicit in `n1 w`. -/
theorem lowP (t : R) :
    R.Le (R.ofQ (invSucc (64 * ((E1 ^ (8 * 1) - 1) * KG 1 (cxM (wLine t)) + (E1 ^ (8 * 1) - 1) +
      KG 1 (cxM (wLine t))) + 63))) (normSq (zPf t)) := by
  have hE := exp_lpi_low (K := 1) (w := wLine t) (R.ofQ_le (Q.invSucc_nonneg 3))
    (R.ofQ_le (show Q.Le (invSucc 3) (qn 1) by decide))
  have hΓ := gam_shift_low (j := 1) (w := wLine t) (R.le_refl _) (n1_le_cxM _)
  have hG : R.Le (R.ofQ (invSucc (E1 ^ (8 * 1) - 1) * invSucc (KG 1 (cxM (wLine t))))) (normSq (zGam t)) :=
    R.le_of_le_of_eqv (lowmul hE hΓ (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (R.eqv_symm (normSq_mul _ _))
  have hp := lowmul (pT_ge t) (pT_ge t) (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)
  have h := lowmul hp hG (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
    (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
  exact R.le_trans (R.ofQ_le (Q.le_of_eqv (q_prod (E1 ^ (8 * 1) - 1) (KG 1 (cxM (wLine t))))))
    (R.le_of_le_of_eqv h (R.eqv_symm (normSq_ofR_mul _ _)))

def pbP (t : R) : R.PosBound (normSq (zPf t)) := R.posBound_of_ge _ (lowP t)

/-! ## Hardy's `Z` -/

/-- `1/|P(t)|`. -/
def hzc (t : R) : R := R.inv (R.sqrtP (normSq (zPf t)) (pbP t)) (R.sqrtP_pos _ _)

/-- **Hardy's `Z(t) = −Ξ(t)/|P(t)|`**, a real function of `t`. -/
def HZ (t : R) : R := -(RXi t) * hzc t

theorem hz_key (X i s nP p g z : R) (hX : R.Eqv (X * X) ((-p) * (-p) * (g * z))) (hs : R.Eqv (s * s) nP)
    (hP : R.Eqv nP (p * p * g)) (hi : R.Eqv (s * i) (R.ofQ 1)) : R.Eqv (-X * i * (-X * i)) z := by
  refine R.eqv_trans (RE.eqv [X, i] (e1 := .mul (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by
      show Q.Eqv (-v 0 * v 1 * (-v 0 * v 1)) (v 0 * v 0 * (v 1 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring) ?_
  refine R.eqv_trans (R.mul_respects hX (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [p, g, z, i]
    (e1 := .mul (.mul (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 3)))
    (e2 := .mul (.var 2) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.var 3) (.var 3))))
      fun v => by
        show Q.Eqv (-v 0 * -v 0 * (v 1 * v 2) * (v 3 * v 3)) (v 2 * (v 0 * v 0 * v 1 * (v 3 * v 3)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_trans (R.eqv_symm hP)
    (R.eqv_symm hs)) (R.eqv_refl _))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (RE.eqv [s, i]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by
      show Q.Eqv (v 0 * v 0 * (v 1 * v 1)) (v 0 * v 1 * (v 0 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring)) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hi hi)) ?_
  exact RE.eqv [z] (e1 := .mul (.var 0) (.mul (.const 1) (.const 1))) (e2 := .var 0) fun v => by
    show Q.Eqv (v 0 * (1 * 1)) (v 0)
    generalize v 0 = a; pring

/-- **`Z(t)² = |ζ(1/2 + it)|²`.** -/
theorem HZ_sq (t : R) : R.Eqv (HZ t * HZ t) (normSq (zLine t)) := by
  have hX : R.Eqv (RXi t * RXi t) ((-pT t) * (-pT t) * (normSq (zGam t) * normSq (zLine t))) :=
    R.eqv_trans (R.eqv_symm (normSq_ofR _)) (R.eqv_trans (normSq_respects (eqv_symm (Xi_line t)))
      (R.eqv_trans (normSq_respects (Xi_zGam t)) (R.eqv_trans (normSq_ofR_mul _ _)
        (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)))))
  have hs := R.sqrtP_sq (normSq (zPf t)) (pbP t)
  have hP : R.Eqv (normSq (zPf t)) (pT t * pT t * normSq (zGam t)) := normSq_ofR_mul _ _
  have hi : R.Eqv (R.sqrtP (normSq (zPf t)) (pbP t) * hzc t) (R.ofQ 1) := R.mul_inv _ _
  show R.Eqv (-(RXi t) * hzc t * (-(RXi t) * hzc t)) (normSq (zLine t))
  exact hz_key _ _ _ _ _ _ _ hX hs hP hi

end C

end TDLean.PureReal
