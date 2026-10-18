/-
  TDLean.Constructive.CxTruncHolo -- **the truncated integral is entire**.

  `Cx.tsum s n = Σ_{m=2}^{n+1} ∫₀¹ (θ(m+1) − u) u^{−s−1} dτ` (`u = m + 1 + τ`), i.e.
  `∫₃^{n+3} (θ(u) − u) u^{−s−1} du`, as a total function of `s`; it is holomorphic on every
  disk `‖s‖ ≤ B` (`Cx.holo_tsum`), by differentiation under the integral sign.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIntHolo

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Explicit moduli of continuity in `τ` -/

/-- The modulus of `τ ↦ (n + τ)^{−w}`. -/
abbrev upω (w : Cx) (m : Nat) : Nat → Nat := fun k =>
  lgω m (cxM w * (2 * eB (gamB w m) * (2 * k + 1 + 1) + 1)) +
    (cxM w + 1) * (expC (gamB w m) * ((cxM w + 1) * (2 * k + 1 + 1) + 1) + 1)

theorem upow_hasDerivR' (w : Cx) {m : Nat} (hm : 2 ≤ m) :
    HasDerivR (upow w m) (fun τ => upow w m τ * gam' w m τ) (upω w m) := by
  have h := chainR (D := fun z => R.Le (norm z) (R.ofQ (mq (gamB w m))))
    (fun h ha => R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha) (exp_hasDerivOnD _)
    (fun h => exp_respects h) (gam_hasDerivR w hm) (fun t => gam_bd w m t)
    (fun t _ => gam'_bd w m t) (fun t => norm_exp_ball (gam_bd w m t))
  exact h

/-- The modulus of the step integrand `τ ↦ (θ(n) − u) u^{−s−1}`. -/
abbrev tω (s : Cx) (m : Nat) : Nat → Nat := fun k =>
  (0 + (2 * (2 * eB (gamB (s + ofR (R.ofQ 1)) m) * (2 * k + 1 + 1)) + 1)) +
    (upω (s + ofR (R.ofQ 1)) m 0 + (2 * eB (gamB (s + ofR (R.ofQ 1)) m) *
      cxM (s + ofR (R.ofQ 1)) + 1) * ((4 * (m + 1) + (m + 3)) * (2 * k + 1 + 1) + 1))

theorem tint_ucω (s : Cx) {m : Nat} (hm : 2 ≤ m) : UCI (tint s m) 1 (tω s m) := by
  have h := uc_mul (uc_add (uc_const (thn m)) (uc_neg (uc_uarg m)))
    (uc_of_hasDerivR (upow_hasDerivR' (s + ofR (R.ofQ 1)) hm) (fun x y e => upow_respects _ m e)
      (B := 2 * eB (gamB (s + ofR (R.ofQ 1)) m) * cxM (s + ofR (R.ofQ 1))) fun t _ =>
        bd_mul (upow_bd _ m t) (gam'_bd _ m t))
    (fun t _ => bd_add (thn_bd m) (bd_neg (R.le_of_eqv_of_le (norm_ofR _) (uarg_abs m t))))
    (fun t _ => upow_bd _ m t)
  exact h

/-! ## The derivative in `s` -/

theorem aff_alg (z h a : Cx) :
    Eqv (-((z + h + ofR (R.ofQ 1)) * a) + -(-((z + ofR (R.ofQ 1)) * a)) +
      -(-(ofR (R.ofQ 1) * a) * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [z.re, z.im, h.re, h.im, a.re, a.im]
    (e1 := (.add (.add (.neg (.add (.mul (.add (.add (.var 0) (.var 2)) (.const 1)) (.var 4))
      (.neg (.mul (.add (.add (.var 1) (.var 3)) (.const 0)) (.var 5))))) (.neg (.neg (.add (.mul
      (.add (.var 0) (.const 1)) (.var 4)) (.neg (.mul (.add (.var 1) (.const 0)) (.var 5)))))))
      (.neg (.add (.mul (.neg (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))
      (.var 2)) (.neg (.mul (.neg (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))))
      (.var 3)))))))
    (e2 := (.const 0))
    fun v => by qringc,
  RE.eqv [z.re, z.im, h.re, h.im, a.re, a.im]
    (e1 := (.add (.add (.neg (.add (.mul (.add (.add (.var 0) (.var 2)) (.const 1)) (.var 5))
      (.mul (.add (.add (.var 1) (.var 3)) (.const 0)) (.var 4)))) (.neg (.neg (.add (.mul (.add
      (.var 0) (.const 1)) (.var 5)) (.mul (.add (.var 1) (.const 0)) (.var 4)))))) (.neg (.add
      (.mul (.neg (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.var 3))
      (.mul (.neg (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))) (.var 2))))))
    (e2 := (.const 0))
    fun v => by qringc⟩

theorem asc_alg (c E g : Cx) : Eqv (c * (E * g)) ((c * E) * g) :=
  ⟨RE.eqv [c.re, c.im, E.re, E.im, g.re, g.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    fun v => by qring,
  RE.eqv [c.re, c.im, E.re, E.im, g.re, g.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul
      (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    fun v => by qring⟩

/-- `s ↦ −(s + 1) log(n + τ)` has the derivative `−log(n + τ)`. -/
theorem affD {D : Cx → Prop} (m : Nat) (τ : R) :
    HasDerivOnD D (fun s _ => gam (s + ofR (R.ofQ 1)) m τ) (fun _ _ => gam (ofR (R.ofQ 1)) m τ)
      (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (aff_alg z h (ofR (lg m τ)))))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

/-- The disk `‖s‖ ≤ B`. -/
abbrev Ball (B : Nat) (s : Cx) : Prop := R.Le (norm s) (R.ofQ (mq B))

/-- The bound of `‖log(n + τ)‖`. -/
abbrev lgB (m : Nat) : Nat := lgA (m + 3 + 5) 0

theorem gam_ball {B : Nat} {s : Cx} (hs : Ball B s) (m : Nat) (τ : R) :
    R.Le (norm (gam (s + ofR (R.ofQ 1)) m τ)) (R.ofQ (mq ((B + 1) * lgB m))) :=
  R.le_of_eqv_of_le (norm_neg _) (bd_mul (bd_add hs one_le_mq1)
    (R.le_of_eqv_of_le (norm_ofR _) (R.logC_bound 0 (m + 3) (uarg_abs m τ))))

/-- The bound of the coefficient `θ(n) − u`. -/
abbrev tcB (m : Nat) : Nat := 4 * (m + 1) + (m + 3)

theorem tc_bd (m : Nat) (τ : R) :
    R.Le (norm (thn m + -ofR (uarg m τ))) (R.ofQ (mq (tcB m))) :=
  bd_add (thn_bd m) (bd_neg (R.le_of_eqv_of_le (norm_ofR _) (uarg_abs m τ)))

/-- The bound of the step integrand on the disk. -/
abbrev tB (B m : Nat) : Nat := tcB m * (2 * eB ((B + 1) * lgB m))

theorem tint_ball {B : Nat} {s : Cx} (hs : Ball B s) (m : Nat) (τ : R) :
    R.Le (norm (tint s m τ)) (R.ofQ (mq (tB B m))) :=
  bd_mul (tc_bd m τ) (norm_exp_ball (gam_ball hs m τ))

theorem gam_respects (w : Cx) (m : Nat) {x y : R} (h : R.Eqv x y) :
    Eqv (gam w m x) (gam w m y) :=
  neg_respects (mul_respects (eqv_refl w) (ofR_respects' (R.logC_respects 0
    (R.add_respects (R.eqv_refl _) (R.clampQ_respects _ _ h)))))

/-- **The step integrand is holomorphic in `s`, uniformly in `τ`.** -/
theorem tint_holoI (B : Nat) {m : Nat} (hm : 2 ≤ m) : HoloI (Ball B) (fun s τ => tint s m τ) := by
  have hd : ∀ τ : R, HasDerivOnD (Ball B) (fun s _ => tint s m τ)
      (fun s _ => tint s m τ * gam (ofR (R.ofQ 1)) m τ) _ := fun τ =>
    hasDerivOnD_congrG (cmulD (compD (E := Ball ((B + 1) * lgB m))
      (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD _)
      (fun e => exp_respects e) (affD m τ) (fun s hs => gam_ball hs m τ)
      (B := 2 * eB ((B + 1) * lgB m) + gamB (ofR (R.ofQ 1)) m)
      (fun s hs => R.le_mq_up (norm_exp_ball (gam_ball hs m τ)) (Nat.le_add_right _ _))
      (fun _ _ => R.le_mq_up (gam_bd _ m τ) (Nat.le_add_left _ _)))
      (thn m + -ofR (uarg m τ)) (tc_bd m τ)) (fun s _ => asc_alg _ _ _)
  exact ⟨fun s _ τ => tint s m τ * gam (ofR (R.ofQ 1)) m τ, _, _, tB B m,
    tB B m * gamB (ofR (R.ofQ 1)) m, fun τ _ => hd τ, fun s hs τ _ => tint_ball hs m τ,
    fun s hs τ _ => bd_mul (tint_ball hs m τ) (gam_bd _ m τ),
    fun s hs => uc_mul (tint_ucω s hm) (uc_of_hasDerivR (gam_hasDerivR (ofR (R.ofQ 1)) hm)
      (fun x y e => gam_respects _ m e) (B := cxM (ofR (R.ofQ 1)))
      fun t _ => gam'_bd _ m t) (fun t _ => tint_ball hs m t) (fun t _ => gam_bd _ m t)⟩

/-! ## The truncated integral -/

/-- `∫_{m+3}^{m+4} (θ(u) − u) u^{−s−1} du`. -/
def tI (s : Cx) (m : Nat) : Cx :=
  intI (tint s (m + 2)) (tint_ucω s (m := m + 2) (by omega)) q_abs0 q_abs1

/-- **The truncated integral** `∫₃^{n+3} (θ(u) − u) u^{−s−1} du`. -/
def tsum (s : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | n + 1 => tsum s n + tI s n

theorem tint_sresp {s s' : Cx} (h : Eqv s s') (m : Nat) (τ : R) :
    Eqv (tint s m τ) (tint s' m τ) :=
  mul_respects (eqv_refl _) (upow_wrespects (add_respects h (eqv_refl _)) m τ)

theorem tI_respects {s s' : Cx} (h : Eqv s s') (m : Nat) : Eqv (tI s m) (tI s' m) :=
  intI_congr _ _ _ _ _ _ fun τ => tint_sresp h (m + 2) τ

theorem tsum_respects {s s' : Cx} (h : Eqv s s') : ∀ n, Eqv (tsum s n) (tsum s' n)
  | 0 => eqv_refl _
  | n + 1 => add_respects (tsum_respects h n) (tI_respects h n)

/-- **The truncated integral is holomorphic on every disk.** -/
theorem holo_tsum (B : Nat) : ∀ n, HoloOn (Ball B) (fun s _ => tsum s n)
  | 0 => holo_const _ zero_le_mq0
  | n + 1 => holo_add (holo_tsum B n)
      (holo_intI (fun s => tint_ucω s (m := n + 2) (by omega)) (tint_holoI B (m := n + 2)
        (by omega)))

theorem tel_alg (A B C : Cx) : Eqv ((A + -B) + (C + -A)) (C + -B) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 4) (.neg (.var 0)))))
    (e2 := (.add (.var 4) (.neg (.var 2))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 5) (.neg (.var 1)))))
    (e2 := (.add (.var 5) (.neg (.var 3))))
    fun v => by qring⟩

/-- **The truncated integral in closed form**: `tsum s n = F_{n+1}(s) − F_1(s)`. -/
theorem tsum_eq (s : Cx) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) :
    ∀ n, Eqv (tsum s n) (Fk s a b (n + 1) + -Fk s a b 1)
  | 0 => eqv_symm (sub_self_zero _)
  | n + 1 => eqv_trans (add_respects (tsum_eq s a b n) (eqv_trans
      (tint_ftc s (m := n + 2) (by omega) a b _) (eqv_symm (tcl_step s a b (n + 1)))))
      (tel_alg _ _ _)

end Cx

end TDLean.Constructive
