/-
  TDLean.Constructive.CxXiConj -- **Riemann's `Ξ(t) = ξ(1/2 + it)` is real and even**:
  conjugation passes through the theta integral (`Cx.cj_HInt`, `Cx.cj_Iw`), so
  `ξ(s̄) = conj ξ(s)` (`Cx.cj_Xi`), and on the critical line `s̄ = 1 − s`, so
  `ξ(1 − s) = ξ(s)` makes `ξ(s)` its own conjugate (`Cx.Xi_line`). This is the starting point
  for Hardy's `Z(t)`: real zeros of `Ξ` are exactly the zeros of `ζ` on `Re s = 1/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXi
import TDLean.Constructive.CxZetaConj

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem cj_mul (z w : Cx) : Eqv (conj (z * w)) (conj z * conj w) :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.neg (.var 3))))) fun v => by qringc,
   RE.eqv [z.re, z.im, w.re, w.im] (e1 := .neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (e2 := .add (.mul (.var 0) (.neg (.var 3))) (.mul (.neg (.var 1)) (.var 2))) fun v => by qringc⟩

/-! ## Conjugation through integrals -/

/-- `conj ∫ₙ^{n+1} f = ∫ₙ^{n+1} g` when `g = conj ∘ f`. -/
theorem cj_hpiece {f g : R → Cx} {ω ω' : Nat → Nat → Nat} (hU : LocUC f ω) (hU' : LocUC g ω')
    (hfg : ∀ u, Eqv (conj (f u)) (g u)) (n : Nat) : Eqv (conj (hpiece f hU n)) (hpiece g hU' n) :=
  eqv_symm (intI_of_spec (pc_uc hU' (argR_abs n)) q_abs0 q_abs1
    (R.IsIntegralOn_congr (fun _ => (hfg _).1)
      (R.integral_spec (reUCI (pc_uc hU (argR_abs n))) q_abs0 q_abs1))
    (R.IsIntegralOn_congr (fun _ => (hfg _).2)
      (R.IsIntegralOn_neg (R.integral_spec (imUCI (pc_uc hU (argR_abs n))) q_abs0 q_abs1))))

/-- **`conj ∫₀^∞ f = ∫₀^∞ conj f`.** -/
theorem cj_HInt {f g : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC g ω') (hD' : RDecay g K') (hfg : ∀ u, Eqv (conj (f u)) (g u)) :
    Eqv (conj (HInt f hU hD)) (HInt g hU' hD') :=
  cj_dLim (cj_hpiece hU hU' hfg) _ _

/-! ## The theta integrand and `ξ` -/

theorem cj_thT (v : Cx) (m : Nat) (u : R) : Eqv (conj (thT v m u)) (thT (conj v) m u) :=
  eqv_trans (eqv_symm (exp_conj _)) (exp_respects (eqv_trans (cj_add _ _)
    (add_respects (cj_mulR _ _) (eqv_trans (cj_neg _) (neg_respects (cj_ofR _))))))

theorem cj_Gv (v : Cx) {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (conj v)) (R.ofQ (mq S'))) (u : R) : Eqv (conj (Gv v hS u)) (Gv (conj v) hS' u) :=
  cj_dLim (fun m => cj_thT v m (R.rpos u)) _ _

theorem cj_Iw (v : Cx) : Eqv (conj (Iw v)) (Iw (conj v)) :=
  cj_HInt _ _ _ _ fun u => cj_Gv v _ _ u

theorem cj_hfw (w : Cx) : Eqv (conj (hf + -w)) (hf + -conj w) :=
  eqv_trans (cj_sub _ _) (add_respects (cj_ofR _) (eqv_refl _))

theorem cj_Lz (w : Cx) : Eqv (conj (Lz w)) (Lz (conj w)) :=
  eqv_trans (cj_add _ _) (add_respects (cj_Iw w) (eqv_trans (cj_Iw _) (Iw_respects (cj_hfw w))))

/-- **`ξ(s̄) = conj ξ(s)`.** -/
theorem cj_Xi (w : Cx) : Eqv (conj (Xi w)) (Xi (conj w)) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_mul _ _) (mul_respects
    (eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_mul _ _)
      (mul_respects (eqv_refl _) (eqv_trans (cj_sub _ _) (add_respects (eqv_refl _) (neg_respects
        (cj_ofR _)))))))) (cj_Lz w))) (cj_ofR _))

theorem eqv_zero_of_neg {x : R} (h : R.Eqv x (-x)) : R.Eqv x (R.ofQ 0) :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    fun v => by qrh2) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) h))
      (RE.eqv [x] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
        fun v => by qrh2))

/-- **`ξ` is real where `s̄ = 1 − s`**, i.e. on the critical line. -/
theorem Xi_im_zero {w : Cx} (hw : Eqv (conj w) (hf + -w)) : R.Eqv (Xi w).im (R.ofQ 0) :=
  eqv_zero_of_neg (R.eqv_symm (eqv_trans (cj_Xi w) (eqv_trans (Xi_respects hw) (Xi_symm w))).2)

/-- The critical-line point `w = 1/4 + it/2`, i.e. `s = 2w = 1/2 + it`. -/
abbrev wLine (t : R) : Cx := ⟨R.ofQ (invSucc 3), R.ofQ (invSucc 1) * t⟩

theorem wLine_conj (t : R) : Eqv (conj (wLine t)) (hf + -wLine t) :=
  ⟨RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
      fun v => by qrh2,
   RE.eqv [t] (e1 := .neg (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .add (.const 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by qrh2⟩

/-- **Riemann's `Ξ(t) = ξ(1/2 + it)`**, as a real number. -/
def RXi (t : R) : R := (Xi (wLine t)).re

/-- **`ξ(1/2 + it) = Ξ(t)` is real.** -/
theorem Xi_line (t : R) : Eqv (Xi (wLine t)) (ofR (RXi t)) :=
  ⟨R.eqv_refl _, Xi_im_zero (wLine_conj t)⟩

/-- **`Ξ` is even**: `Ξ(−t) = Ξ(t)`. -/
theorem RXi_even (t : R) : R.Eqv (RXi (-t)) (RXi t) := by
  have e : Eqv (wLine (-t)) (conj (wLine t)) :=
    ⟨R.eqv_refl _, RE.eqv [t] (e1 := .mul (.const (invSucc 1)) (.neg (.var 0)))
      (e2 := .neg (.mul (.const (invSucc 1)) (.var 0))) fun v => by qrh2⟩
  have h1 : R.Eqv (Xi (wLine (-t))).re (Xi (conj (wLine t))).re := (Xi_respects e).1
  have h2 : R.Eqv (conj (Xi (wLine t))).re (Xi (conj (wLine t))).re := (cj_Xi (wLine t)).1
  have h3 : R.Eqv (Xi (wLine t)).re (conj (Xi (wLine t))).re := R.eqv_refl _
  show R.Eqv (Xi (wLine (-t))).re (Xi (wLine t)).re
  exact R.eqv_trans h1 (R.eqv_symm (R.eqv_trans h3 h2))

/-- `Ξ` respects equality. -/
theorem RXi_respects {t t' : R} (h : R.Eqv t t') : R.Eqv (RXi t) (RXi t') := by
  have e : Eqv (wLine t) (wLine t') := ⟨R.eqv_refl _, R.mul_respects (R.eqv_refl _) h⟩
  have h1 : R.Eqv (Xi (wLine t)).re (Xi (wLine t')).re := (Xi_respects e).1
  exact h1

end Cx

end TDLean.Constructive
