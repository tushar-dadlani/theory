/-
  TDLean.PureReal.CGammaRec -- **H31: `Γ(s+1) = s Γ(s)` and `Γ(1) = 1`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxGammaRec` the RH chain uses).

  Integration by parts on each unit interval: `d/du (−e^{su − e^u}) = e^{(s+1)u − e^u} − s e^{su − e^u}`
  (`C.gprim_hasDerivR`), so `∫_n^{n+1} (g_{s+1} − s g_s) = g_s(n) − g_s(n+1)` (`C.gunit_ibp`); the boundary terms
  telescope (`C.gR_tel`, `C.gL_tel`) and vanish at `±∞` (`C.gu_right_bd`, `C.gu_left_bd`): **`C.Gam_succ`**,
  **`C.Gam_one`**. (`C.jargG` is the clamp of `τ` to `[−2, 2]`.)

  Guards: `TDLean/Audit/PureRealWave69.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamma

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def m1_algL : CE := (.mul (.neg (.ofQ 1)) (.var 0))
def m1_algR : CE := (.neg (.var 0))

theorem m1_alg (E : C) : Eqv ((-(ofR (R.ofQ 1))) * E) (-E) := by
  have e : Eqv (m1_algL.toC [E]) (m1_algR.toC [E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def d_algL : CE := (.add (.mul (.var 0) (.ofQ 1)) (.mul (.neg (.ofQ 1)) (.mul (.var 1) (.ofQ 1))))
def d_algR : CE := (.add (.var 0) (.neg (.var 1)))

theorem d_alg (s E : C) : Eqv ((s * (ofR (R.ofQ 1))) + ((-(ofR (R.ofQ 1))) * (E * (ofR (R.ofQ 1))))) (s + (-E)) := by
  have e : Eqv (d_algL.toC [s, E]) (d_algR.toC [s, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def shift1_exp_algL : CE := (.add (.add (.mul (.var 0) (.var 3)) (.neg (.var 2))) (.var 3))
def shift1_exp_algR : CE := (.add (.mul (.add (.var 0) (.ofQ 1)) (.var 3)) (.neg (.var 2)))

theorem shift1_exp_alg (s P E u : C) : Eqv (((s * u) + (-E)) + u) (((s + (ofR (R.ofQ 1))) * u) + (-E)) := by
  have e : Eqv (shift1_exp_algL.toC [s, P, E, u]) (shift1_exp_algR.toC [s, P, E, u]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dprim_algL : CE := (.neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
def dprim_algR : CE := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 0))))

theorem dprim_alg (G s E : C) : Eqv (-((G * (s + (-E))))) ((G * E) + (-((s * G)))) := by
  have e : Eqv (dprim_algL.toC [G, s, E]) (dprim_algR.toC [G, s, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def cmsub_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
def cmsub_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))

theorem cmsub_alg (c x y : C) : Eqv ((c * x) + (-((c * y)))) (c * (x + (-y))) := by
  have e : Eqv (cmsub_algL.toC [c, x, y]) (cmsub_algR.toC [c, x, y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def nn_algL : CE := (.add (.neg (.var 0)) (.neg (.neg (.var 1))))
def nn_algR : CE := (.add (.var 1) (.neg (.var 0)))

theorem nn_alg (x y : C) : Eqv ((-x) + (-((-y)))) (y + (-x)) := by
  have e : Eqv (nn_algL.toC [x, y]) (nn_algR.toC [x, y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gstep_algL : CE := (.add (.add (.var 0) (.var 2)) (.neg (.mul (.var 4) (.add (.var 1) (.var 3)))))
def gstep_algR : CE := (.add (.add (.var 0) (.neg (.mul (.var 4) (.var 1)))) (.add (.var 2) (.neg (.mul (.var 4) (.var 3)))))

theorem gstep_alg (A B x y s : C) : Eqv ((A + x) + (-((s * (B + y))))) ((A + (-((s * B)))) + (x + (-((s * y))))) := by
  have e : Eqv (gstep_algL.toC [A, B, x, y, s]) (gstep_algR.toC [A, B, x, y, s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gtel_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
def gtel_algR : CE := (.add (.var 0) (.neg (.var 2)))

theorem gtel_alg (G U W : C) : Eqv ((G + (-U)) + (U + (-W))) (G + (-W)) := by
  have e : Eqv (gtel_algL.toC [G, U, W]) (gtel_algR.toC [G, U, W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gtelL_algL : CE := (.add (.add (.var 1) (.neg (.var 0))) (.add (.var 2) (.neg (.var 1))))
def gtelL_algR : CE := (.add (.var 2) (.neg (.var 0)))

theorem gtelL_alg (G U W : C) : Eqv ((U + (-G)) + (W + (-U))) (W + (-G)) := by
  have e : Eqv (gtelL_algL.toC [G, U, W]) (gtelL_algR.toC [G, U, W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gbd_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 0))))
def gbd_algR : CE := (.add (.var 2) (.neg (.var 1)))

theorem gbd_alg (G U W : C) : Eqv ((G + (-U)) + (W + (-G))) (W + (-U)) := by
  have e : Eqv (gbd_algL.toC [G, U, W]) (gbd_algR.toC [G, U, W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gfin_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.mul (.var 8) (.add (.var 2) (.var 3)))))
def gfin_algR : CE := (.add (.add (.add (.neg (.add (.var 4) (.neg (.var 0)))) (.neg (.add (.var 5) (.neg (.var 1))))) (.add (.mul (.var 8) (.add (.var 6) (.neg (.var 2)))) (.mul (.var 8) (.add (.var 7) (.neg (.var 3)))))) (.add (.add (.var 4) (.neg (.mul (.var 8) (.var 6)))) (.add (.var 5) (.neg (.mul (.var 8) (.var 7))))))

theorem gfin_alg (L1 L2 L3 L4 D1 D2 D3 D4 s : C) : Eqv ((L1 + L2) + (-((s * (L3 + L4))))) ((((-((D1 + (-L1)))) + (-((D2 + (-L2))))) + ((s * (D3 + (-L3))) + (s * (D4 + (-L4))))) + ((D1 + (-((s * D3)))) + (D2 + (-((s * D4)))))) := by
  have e : Eqv (gfin_algL.toC [L1, L2, L3, L4, D1, D2, D3, D4, s]) (gfin_algR.toC [L1, L2, L3, L4, D1, D2, D3, D4, s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zm_algL : CE := (.var 0)
def zm_algR : CE := (.add (.var 0) (.neg (.mul (.ofQ 0) (.var 1))))

theorem zm_alg (A B : C) : Eqv A (A + (-(((ofR (R.ofQ 0)) * B)))) := by
  have e : Eqv (zm_algL.toC [A, B]) (zm_algR.toC [A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def g1_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 4)))
def g1_algR : CE := (.add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.neg (.add (.var 3) (.neg (.var 1))))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4))))

theorem g1_alg (L1 L2 D1 D2 O : C) : Eqv ((L1 + L2) + (-O)) (((-((D1 + (-L1)))) + (-((D2 + (-L2))))) + ((D1 + D2) + (-O))) := by
  have e : Eqv (g1_algL.toC [L1, L2, D1, D2, O]) (g1_algR.toC [L1, L2, D1, D2, O]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def wu_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
def wu_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 1)))

theorem wu_alg (W U O : C) : Eqv ((W + (-U)) + (-O)) ((W + (-O)) + (-U)) := by
  have e : Eqv (wu_algL.toC [W, U, O]) (wu_algR.toC [W, U, O]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def a0_algCL : CE := (.add (.add (.mul (.ofQ 0) (.var 1)) (.neg (.var 0))) (.neg (.ofQ 0)))
def a0_algCR : CE := (.neg (.var 0))

theorem a0_algC (X Y : C) : Eqv ((((ofR (R.ofQ 0)) * Y) + (-X)) + (-(ofR (R.ofQ 0)))) (-X) := by
  have e : Eqv (a0_algCL.toC [X, Y]) (a0_algCR.toC [X, Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem a0_alg (x y : R) : Eqv (ofR (R.ofQ 0) * ofR (-y) + -ofR x + -ofR (R.ofQ 0)) (-ofR x) := a0_algC (ofR x) (ofR (-y))

theorem zero_one_eqv : Eqv (ofR (R.ofQ 0) + ofR (R.ofQ 1)) (ofR (R.ofQ 1)) := by
  have e : Eqv ((CE.add (.ofQ 0) (.ofQ 1)).toC []) ((CE.ofQ 1).toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem qnR_add (a b : Nat) : R.Eqv (R.ofQ (qn a) + R.ofQ (qn b)) (R.ofQ (qn (a + b))) := R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring))

theorem qn_succ_eqvR (a : Nat) : R.Eqv (R.ofQ (qn (a + 1))) (R.ofQ (qn a) + R.ofQ 1) := R.eqv_trans (R.ofQ_eqv (by pring)) (R.eqv_symm R.ofQ_add)

/-! ### The clamp to `[−2, 2]` -/

/-- `τ` clamped to `[−2, 2]`. -/
abbrev jargG (τ : R) : R := R.clampQ (-qn 2) (qn 2) τ

theorem jargG_abs (τ : R) : R.Le (R.abs (jargG τ)) (R.ofQ (qn 2)) :=
  R.abs_le_of_two (R.clampQ_lo _ _ τ) (R.clampQ_hi (show Q.Le (-qn 2) (qn 2) by decide) τ)

theorem jargG_self {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn 1))) : R.Eqv (jargG x) x := clamp2_eqv (R.le_mq hx (by decide))

theorem jargG_add {x h : R} (hx : R.Le (R.abs x) (R.ofQ (qn 1))) (hh : R.Le (R.abs h) (R.ofQ (qn 1))) : R.Eqv (jargG (x + h)) (x + h) :=
  clamp2_eqv (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh) (R.le_of_eqv (qnR_add 1 1))))

theorem jargG_respects {x y : R} (h : R.Eqv x y) : R.Eqv (jargG x) (jargG y) := R.clampQ_respects _ _ h

/-! ### The primitive -/

/-- `τ ↦ a + τ` (clamped), as a complex number, has derivative `1`. -/
theorem lin_hasDerivR (a : R) : HasDerivR (fun τ => ofR (a + jargG τ)) (fun _ => ofR (R.ofQ 1)) (fun _ => 0) := by
  intro k x h hx hh _
  have e1 := jargG_add hx hh
  have e0 := jargG_self hx
  refine R.le_trans (R.le_of_eqv (n1_zero_eqv ⟨?_, ?_⟩)) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg k)) (R.abs_nonneg _))
  · refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl a) e1)
      (R.neg_respects (R.add_respects (R.eqv_refl a) e0))) (R.eqv_refl _)) ?_
    exact RE.eqv [a, x, h] (e1 := .add (.add (.add (.var 0) (.add (.var 1) (.var 2))) (.neg (.add (.var 0) (.var 1))))
      (.neg (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))) (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 + (v 1 + v 2) + -(v 0 + v 1) + -(1 * v 2 + -(0 * 0))) 0
        generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring
  · exact RE.eqv [h] (e1 := .add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0)))))
      (e2 := .const 0) fun v => by
        show Q.Eqv (0 + -0 + -(1 * 0 + 0 * v 0)) 0
        generalize v 0 = p; pring

theorem lin_bd {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) (τ : R) : R.Le (n1 (ofR (a + jargG τ))) (R.ofQ (qn (A + 2))) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ha (jargG_abs τ)) (R.le_of_eqv (qnR_add A 2))))

theorem ball_respects {B : Nat} {a b : C} (h : Eqv a b) (ha : R.Le (n1 a) (R.ofQ (qn B))) : R.Le (n1 b) (R.ofQ (qn B)) :=
  R.le_of_eqv_of_le (n1_respects (eqv_symm h)) ha

/-- `τ ↦ e^{a + τ}` has derivative `e^{a + τ}`. -/
theorem expl_hasDerivR {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) :
    ∃ ω, HasDerivR (fun τ => cexp (ofR (a + jargG τ))) (fun τ => cexp (ofR (a + jargG τ)) * ofR (R.ofQ 1)) ω :=
  ⟨_, chainPath (D := fun z => R.Le (n1 z) (R.ofQ (qn (A + 2)))) (fun h hz => ball_respects h hz)
    (exp_hasDerivOnD (A + 2)) cexp_respects (lin_hasDerivR a) (fun τ => lin_bd ha τ) (fun _ _ => one_le_mq1)
    (fun τ => norm_exp_ball (lin_bd ha τ))⟩

/-- The exponent `Ψ(τ) = s (a+τ) − e^{a+τ}`. -/
abbrev psiE (s : C) (a : R) (τ : R) : C := s * ofR (a + jargG τ) + -cexp (ofR (a + jargG τ))

/-- Its derivative `s − e^{a+τ}`. -/
abbrev psiE' (s : C) (a : R) (τ : R) : C := s + -cexp (ofR (a + jargG τ))

theorem hasDerivR_congrF {G G' g : R → C} {ω : Nat → Nat} (h : HasDerivR G g ω) (e : ∀ t, Eqv (G t) (G' t)) : HasDerivR G' g ω :=
  fun k x h' hx hh hs => R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (eqv_symm (e _)) (neg_respects (eqv_symm (e _))))
    (eqv_refl _))) (h k x h' hx hh hs)

theorem psiE_hasDerivR (s : C) {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) : ∃ ω, HasDerivR (psiE s a) (psiE' s a) ω := by
  obtain ⟨ω, he⟩ := expl_hasDerivR ha
  have h3 := hasDerivR_add (hasDerivR_cmul s (lin_hasDerivR a)) (hasDerivR_cmul (-ofR (R.ofQ 1)) he)
  exact ⟨_, hasDerivR_congrF (hasDerivR_congr h3 fun _ => d_alg _ _) fun _ => add_respects (eqv_refl _) (m1_alg _)⟩

theorem psiE_bd {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) (τ : R) :
    R.Le (n1 (psiE s a τ)) (R.ofQ (qn (S * (A + 2) + 2 * eB (A + 2)))) :=
  bd_add (bd_mul hS (lin_bd ha τ)) (bd_neg (norm_exp_ball (lin_bd ha τ)))

theorem psiE'_bd {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) (τ : R) :
    R.Le (n1 (psiE' s a τ)) (R.ofQ (qn (S + 2 * eB (A + 2)))) :=
  bd_add hS (bd_neg (norm_exp_ball (lin_bd ha τ)))

/-- **`τ ↦ e^{Ψ(τ)}` has derivative `e^{Ψ} Ψ'`.** -/
theorem gexpE_hasDerivR {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) :
    ∃ ω, HasDerivR (fun τ => cexp (psiE s a τ)) (fun τ => cexp (psiE s a τ) * psiE' s a τ) ω := by
  obtain ⟨ω, hp⟩ := psiE_hasDerivR s ha
  exact ⟨_, chainPath (D := fun z => R.Le (n1 z) (R.ofQ (qn (S * (A + 2) + 2 * eB (A + 2))))) (fun h hz => ball_respects h hz)
    (exp_hasDerivOnD _) cexp_respects hp (fun τ => psiE_bd hS ha τ) (fun τ _ => psiE'_bd hS ha τ)
    (fun τ => norm_exp_ball (psiE_bd hS ha τ))⟩

/-- `e^{Ψ} = g_s(a + τ)`. -/
theorem expPsi_eqv (s : C) (a τ : R) : Eqv (cexp (psiE s a τ)) (gu s (a + jargG τ)) :=
  cexp_respects (add_respects (eqv_refl _) (neg_respects (cexp_ofR _)))

/-- **The primitive**: `−g_s(a+τ)` has derivative `g_{s+1}(a+τ) − s g_s(a+τ)`. -/
theorem gprim_hasDerivR {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) :
    ∃ ω, HasDerivR (fun τ => -gu s (a + jargG τ)) (fun τ => gu (s + ofR (R.ofQ 1)) (a + jargG τ) + -(s * gu s (a + jargG τ))) ω := by
  obtain ⟨ω, h⟩ := gexpE_hasDerivR hS ha
  have h2 := hasDerivR_cmul (-ofR (R.ofQ 1)) h
  refine ⟨_, hasDerivR_congrF (hasDerivR_congr h2 fun τ => ?_) fun τ => eqv_trans (m1_alg _) (neg_respects (expPsi_eqv s a τ))⟩
  refine eqv_trans (m1_alg _) (eqv_trans (dprim_alg _ _ _) (add_respects ?_ (neg_respects (mul_respects (eqv_refl _) (expPsi_eqv s a τ)))))
  exact eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eqv_trans (shift1_exp_alg s s _ _)
    (add_respects (eqv_refl _) (neg_respects (cexp_ofR _)))))

/-! ### Integration by parts on a unit interval -/

theorem uci_cmul (c : C) {f : R → C} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) : UCI (fun t => c * f t) M (fun k => ω (cxM c * (k + 1))) :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (n1_respects (cmsub_alg c (f x) (f y))) (R.le_trans (n1_mul_le_ofQ (n1_le_cxM c))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (hf _ x y hx hy hxy))
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))))

/-- `τ ↦ g_s(a + jarg τ)` is uniformly continuous. -/
theorem phi_ucJ (s : C) (a : R) {A : Nat} (ha : ∀ τ, R.Le (R.abs (a + jargG τ)) (R.ofQ (qn A))) :
    UCI (fun τ => gu s (a + jargG τ)) 1 (fun k => Lg (cxM s) A * (k + 1)) := by
  intro k x y _ _ h
  have hc : R.Le (R.abs ((a + jargG x) + -(a + jargG y))) (R.ofQ (invSucc (Lg (cxM s) A * (k + 1)))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, jargG x, jargG y] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
        generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring))) (R.le_trans (R.clampQ_lip _ _ x y) h)
  have hc1 : R.Le (R.abs ((a + jargG x) + -(a + jargG y))) (R.ofQ (qn 1)) := R.le_trans hc (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  exact R.le_trans (gu_lip (n1_le_cxM s) (ha x) (ha y) hc1) (small_mul hc)

theorem gu_respects (s : C) {u v : R} (e : R.Eqv u v) : Eqv (gu s u) (gu s v) :=
  cexp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' e)) (neg_respects (ofR_respects' (R.exp_respects e))))

theorem q01_abs {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 1) : R.Le (R.abs (R.ofQ q)) (R.ofQ (qn 1)) :=
  R.abs_ofQ_le (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) (Q.le_trans h1 (by decide)))

/-- **Integration by parts on `[a, a+1]`**: `∫ g_{s+1} − s ∫ g_s = g_s(a) − g_s(a+1)`. -/
theorem gunit_ibp {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) {a : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A)))
    (hB : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (qn B))) :
    Eqv (intI (fun τ => gu (s + ofR (R.ofQ 1)) (a + R.clampQ 0 1 τ)) (phi_uc (s + ofR (R.ofQ 1)) a hB) q_abs0 q_abs1 +
        -(s * intI (fun τ => gu s (a + R.clampQ 0 1 τ)) (phi_uc s a hB) q_abs0 q_abs1))
      (gu s a + -gu s (a + R.ofQ 1)) := by
  have hJ : ∀ τ, R.Le (R.abs (a + jargG τ)) (R.ofQ (qn (A + 2))) := fun τ => R.le_of_eqv_of_le (R.eqv_symm (n1_ofR _)) (lin_bd ha τ)
  have uJ := uci_add (phi_ucJ (s + ofR (R.ofQ 1)) a hJ) (uci_neg (uci_cmul s (phi_ucJ s a hJ)))
  have c1 := phi_uc (s + ofR (R.ofQ 1)) a hB
  have c2 := uci_cmul s (phi_uc s a hB)
  have c3 := uci_neg c2
  have uC := uci_add c1 c3
  obtain ⟨ω, hD⟩ := gprim_hasDerivR hS ha
  have hGe : ∀ {x y : R}, R.Eqv x y → Eqv (-gu s (a + jargG x)) (-gu s (a + jargG y)) := fun h =>
    neg_respects (gu_respects s (R.add_respects (R.eqv_refl _) (jargG_respects h)))
  have f := intI_ftc (G := fun τ => -gu s (a + jargG τ)) uJ hD hGe (Nat.le_refl 1) (a := 0) (b := 1) q_abs0 q_abs1
  have g := intI_congr_on uJ uC q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun q h0 h1 => by
    have e : R.Eqv (a + jargG (R.ofQ q)) (a + R.clampQ 0 1 (R.ofQ q)) :=
      R.add_respects (R.eqv_refl _) (R.eqv_trans (jargG_self (q01_abs h0 h1)) (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h0) (R.ofQ_le h1))))
    exact add_respects (gu_respects _ e) (neg_respects (mul_respects (eqv_refl _) (gu_respects _ e)))
  have sp := intI_add c1 c3 uC q_abs0 q_abs1
  have sn := intI_neg c2 c3 q_abs0 q_abs1
  have sc := intI_cmul s (phi_uc s a hB) c2 q_abs0 q_abs1
  have e1 : R.Eqv (a + jargG (R.ofQ 1)) (a + R.ofQ 1) := R.add_respects (R.eqv_refl _) (jargG_self (q01_abs (by decide) (by decide)))
  have e0 : R.Eqv (a + jargG (R.ofQ 0)) a := R.eqv_trans (R.add_respects (R.eqv_refl _) (jargG_self (q01_abs (by decide) (by decide))))
    (add_zero_r a)
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm sc))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm sn)) ?_
  refine eqv_trans (eqv_symm sp) (eqv_trans (eqv_symm g) (eqv_trans f ?_))
  exact eqv_trans (add_respects (neg_respects (gu_respects s e1)) (neg_respects (neg_respects (gu_respects s e0)))) (nn_alg _ _)

/-! ### Telescoping -/

theorem absR_mq (n : Nat) : R.Le (R.abs (R.ofQ (qn n))) (R.ofQ (qn n)) := abs_ofQ_mq n

theorem absR_negmq (n : Nat) : R.Le (R.abs (-R.ofQ (qn n))) (R.ofQ (qn n)) := R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_ofQ_mq n)

theorem negmq_succ_eqv (n : Nat) : R.Eqv (-R.ofQ (qn (n + 1)) + R.ofQ 1) (-R.ofQ (qn n)) :=
  RE.eqv [] (e1 := .add (.neg (.const (qn (n + 1)))) (.const 1)) (e2 := .neg (.const (qn n))) fun _ =>
    show Q.Eqv (-qn (n + 1) + 1) (-qn n) by pring

/-- `∫_n^{n+1} g_{s+1} − s ∫_n^{n+1} g_s = g_s(n) − g_s(n+1)`. -/
theorem gR_rec {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) :
    Eqv (gR (s + ofR (R.ofQ 1)) n + -(s * gR s n)) (gu s (R.ofQ (qn n)) + -gu s (R.ofQ (qn (n + 1)))) :=
  eqv_trans (gunit_ibp hS (absR_mq n) (argR_abs n)) (add_respects (eqv_refl _) (neg_respects (gu_respects s (R.eqv_symm (qn_succ_eqvR n)))))

/-- `∫_{−n−1}^{−n} g_{s+1} − s ∫_{−n−1}^{−n} g_s = g_s(−n−1) − g_s(−n)`. -/
theorem gL_rec {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) :
    Eqv (gL (s + ofR (R.ofQ 1)) n + -(s * gL s n)) (gu s (-R.ofQ (qn (n + 1))) + -gu s (-R.ofQ (qn n))) :=
  eqv_trans (gunit_ibp hS (absR_negmq (n + 1)) (argL_abs n)) (add_respects (eqv_refl _) (neg_respects (gu_respects s (negmq_succ_eqv n))))

theorem gR_tel {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) :
    ∀ N, Eqv (dsum (gR (s + ofR (R.ofQ 1))) N + -(s * dsum (gR s) N)) (gu s (R.ofQ (qn 0)) + -gu s (R.ofQ (qn (N + 1))))
  | 0 => gR_rec hS 0
  | N + 1 => eqv_trans (gstep_alg _ _ _ _ _) (eqv_trans (add_respects (gR_tel hS N) (gR_rec hS (N + 1))) (gtel_alg _ _ _))

theorem gL_tel {s : C} {S : Nat} (hS : R.Le (n1 s) (R.ofQ (qn S))) :
    ∀ N, Eqv (dsum (gL (s + ofR (R.ofQ 1))) N + -(s * dsum (gL s) N)) (gu s (-R.ofQ (qn (N + 1))) + -gu s (-R.ofQ (qn 0)))
  | 0 => gL_rec hS 0
  | N + 1 => eqv_trans (gstep_alg _ _ _ _ _) (eqv_trans (add_respects (gL_tel hS N) (gL_rec hS (N + 1))) (gtelL_alg _ _ _))

/-! ### The boundary terms vanish -/

theorem sq_inv_le {n m : Nat} (h : n ≤ m) : R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) (R.ofQ (invSucc n)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (inv_sq_rpow m))) (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg _) (Q.invSucc_le_one _))
    (Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc m * 1) (invSucc m) by pring)) (Q.invSucc_anti h))))

/-- `n1 (g_s(m)) ≤ 2 (S+2)! (m+1)^{−2}`. -/
theorem gu_right_bd {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (m : Nat) :
    R.Le (n1 (gu s (R.ofQ (qn m)))) (R.ofQ (qn (2 * fact (S + 2))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hu : R.Le (R.ofQ 0) (R.ofQ (qn m)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hσ : R.Le (s.re + -R.ofQ (qn (S + 2))) (-R.ofQ (qn 2)) :=
    R.le_trans (R.add_le_add (re_le_S hS) (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn S)) (.neg (.const (qn (S + 2)))))
      (e2 := .neg (.const (qn 2))) fun _ => show Q.Eqv (qn S + -qn (S + 2)) (-qn 2) by pring))
  have he : R.Le ((s.re + -R.ofQ (qn (S + 2))) * R.ofQ (qn m)) (-(R.ofQ (qn 2) * R.lnat m)) :=
    R.le_trans (R.mul_le_mul_right_r hσ hu) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.neg (.const (qn 2))) (.const (qn m)))
      (e2 := .neg (.mul (.const (qn 2)) (.const (qn m)))) fun _ => show Q.Eqv (-qn 2 * qn m) (-(qn 2 * qn m)) by pring))
      (R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.lnat_le_natG m))))
  exact R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (gexp_bound _ _ (S + 2)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_trans (R.exp_le_exp he) (R.le_of_eqv (two_rpow m)))))) (R.le_of_eqv (qmul_c _ _ _)))

/-- `n1 (g_s(−m)) ≤ 12 (j+1)² (m+1)^{−2}` on `Re s ≥ 1/(j+1)`. -/
theorem gu_left_bd {j : Nat} {s : C} (hs : ZStrip j s) (m : Nat) :
    R.Le (n1 (gu s (-R.ofQ (qn m)))) (R.ofQ (qn (12 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hδ : R.Le (R.ofQ 0) (s.re + -R.ofQ (invSucc j)) := R.sub_nonneg hs
  have hm : R.Le (R.ofQ 0) (R.ofQ (qn m)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hre : R.Le (s.re * (-R.ofQ (qn m)) + -R.exp (-R.ofQ (qn m))) (-R.ofQ (invSucc j * qn m)) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg _))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .add (.mul (.var 0) (.neg (.const (qn m)))) (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc j)) (.neg (.const (qn m)))) (.neg (.mul (.add (.var 0) (.neg (.const (invSucc j)))) (.const (qn m)))))
      fun v => by
        show Q.Eqv (v 0 * -qn m + -0) (invSucc j * -qn m + -((v 0 + -invSucc j) * qn m))
        generalize v 0 = a; generalize invSucc j = i; generalize qn m = b; pring)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg hδ hm))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (qn m)))) (.neg (.const 0))) (e2 := .neg (.const (invSucc j * qn m)))
      fun _ => show Q.Eqv (invSucc j * -qn m + -0) (-(invSucc j * qn m)) by generalize invSucc j = i; generalize qn m = b; pring
  exact R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_le_exp hre) (exp_neg_lin_le j m))) (R.le_of_eqv (R.eqv_trans (qmul_c _ _ _) (R.mul_respects (R.ofQ_eqv (by pring))
      (R.eqv_refl _)))))

/-! ### `Γ(s+1) = s Γ(s)` -/

theorem mq_zero_neg : R.Eqv (R.ofQ (qn 0)) (-R.ofQ (qn 0)) := RE.eqv [] (e1 := .const (qn 0)) (e2 := .neg (.const (qn 0))) fun _ => show Q.Eqv (qn 0) (-qn 0) by decide

theorem le4_1 (a b c d : Nat) : a ≤ a + b + c + d := Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))
theorem le4_2 (a b c d : Nat) : b ≤ a + b + c + d := Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))
theorem le4_3 (a b c d : Nat) : c ≤ a + b + c + d := Nat.le_trans (Nat.le_add_left c (a + b)) (Nat.le_add_right _ d)
theorem le4_4 (a b c d : Nat) : d ≤ a + b + c + d := Nat.le_add_left d _

theorem gsucc_err (S F J n : Nat) :
    Q.Eqv ((invSucc n + invSucc n + (invSucc n + invSucc n)) + (qn S * (invSucc n + invSucc n) + qn S * (invSucc n + invSucc n)) +
      (qn J * invSucc n + qn (2 * F) * invSucc n)) (0 + qn (4 + 4 * S + 2 * F + J) * invSucc n) := by
  generalize invSucc n = i; pring

/-- **The functional relation of `Γ`**: `Γ(s+1) = s Γ(s)`. -/
theorem Gam_succ {j S S' : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (hs1 : ZStrip j (s + ofR (R.ofQ 1)))
    (hS1 : R.Le (n1 (s + ofR (R.ofQ 1))) (R.ofQ (qn S'))) : Eqv (Gam j S' (s + ofR (R.ofQ 1)) hs1 hS1) (s * Gam j S s hs hS) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 4 + 4 * S + 2 * fact (S + 2) + 12 * (j + 1) * (j + 1)) fun n => ?_)
  generalize hN : dμ (4 * fact (S' + 2)) 0 n + dμ (24 * (j + 1) * (j + 1)) 0 n + dμ (4 * fact (S + 2)) 0 n + n = N
  have p1 := dLim_spec (gR_bound hS1) n N (hN ▸ le4_1 _ _ _ _)
  have p2 := dLim_spec (gL_bound hs1) n N (hN ▸ le4_2 _ _ _ _)
  have p3 := dLim_spec (gR_bound hS) n N (hN ▸ le4_3 _ _ _ _)
  have p4 := dLim_spec (gL_bound hs) n N (hN ▸ le4_2 _ _ _ _)
  have hnN : n ≤ N := hN ▸ le4_4 _ _ _ _
  have hb : Eqv ((dsum (gR (s + ofR (R.ofQ 1))) N + -(s * dsum (gR s) N)) + (dsum (gL (s + ofR (R.ofQ 1))) N + -(s * dsum (gL s) N)))
      (gu s (-R.ofQ (qn (N + 1))) + -gu s (R.ofQ (qn (N + 1)))) :=
    eqv_trans (add_respects (gR_tel hS N) (gL_tel hS N)) (eqv_trans (add_respects (add_respects (gu_respects s mq_zero_neg) (eqv_refl _))
      (eqv_refl _)) (gbd_alg _ _ _))
  have hl := R.le_trans (gu_left_bd hs (N + 1)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg (12 * (j + 1) * (j + 1))))
    (sq_inv_le (Nat.le_succ_of_le hnN)))
  have hr := R.le_trans (gu_right_bd hS (N + 1)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg (2 * fact (S + 2))))
    (sq_inv_le (Nat.le_succ_of_le hnN)))
  have hB : R.Le (n1 (gu s (-R.ofQ (qn (N + 1))) + -gu s (R.ofQ (qn (N + 1)))))
      (R.ofQ (qn (12 * (j + 1) * (j + 1))) * R.ofQ (invSucc n) + R.ofQ (qn (2 * fact (S + 2))) * R.ofQ (invSucc n)) :=
    R.le_trans (n1_add_le _ _) (R.add_le_add hl (R.le_of_eqv_of_le (n1_neg _) hr))
  have sB : ∀ z : C, R.Le (n1 z) (R.ofQ (invSucc n + invSucc n)) → R.Le (n1 (s * z)) (R.ofQ (qn S) * R.ofQ (invSucc n + invSucc n)) :=
    fun z hz => R.le_trans (n1_mul_le_ofQ hS) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hz)
  have hE := R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) p1)
    (R.le_of_eqv_of_le (n1_neg _) p2))) (R.le_trans (n1_add_le _ _) (R.add_le_add (sB _ p3) (sB _ p4))))
  refine R.le_of_eqv_of_le (n1_respects (gfin_alg _ _ _ _ _ _ _ _ s)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hE (R.le_of_eqv_of_le (n1_respects hb) hB)) (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.add_respects (R.add_respects R.ofQ_add (R.add_respects (R.ofQ_mulE _ _) (R.ofQ_mulE _ _) |> fun e => R.eqv_trans e R.ofQ_add))
    (R.add_respects (R.ofQ_mulE _ _) (R.ofQ_mulE _ _) |> fun e => R.eqv_trans e R.ofQ_add)) ?_
  refine R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm R.ofQ_add)))
  exact gsucc_err S (fact (S + 2)) (12 * (j + 1) * (j + 1)) n

/-! ### `Γ(1) = 1` -/

theorem gR_s {s s' : C} (e : Eqv s s') (n : Nat) : Eqv (gR s n) (gR s' n) :=
  intI_congr _ _ q_abs0 q_abs1 q_abs0 q_abs1 fun _ => cexp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem gL_s {s s' : C} (e : Eqv s s') (n : Nat) : Eqv (gL s n) (gL s' n) :=
  intI_congr _ _ q_abs0 q_abs1 q_abs0 q_abs1 fun _ => cexp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem gu0_err (E : Nat) (n : R) : R.Eqv (R.ofQ 1 * (R.ofQ (qn (1 + 1 * E)) * n)) (R.ofQ (qn (1 + 1 * E)) * n) :=
  RE.eqv [n] (e1 := .mul (.const 1) (.mul (.const (qn (1 + 1 * E))) (.var 0))) (e2 := .mul (.const (qn (1 + 1 * E))) (.var 0)) fun v => by
    show Q.Eqv (1 * (qn (1 + 1 * E) * v 0)) (qn (1 + 1 * E) * v 0)
    generalize v 0 = y; pring

/-- `n1 (e^{−e^{−m}} − 1) ≤ (1 + eB 1)/(m+1)`. -/
theorem gu0_left (m : Nat) :
    R.Le (n1 (gu (ofR (R.ofQ 0)) (-R.ofQ (qn m)) + -ofR (R.ofQ 1))) (R.ofQ (qn (1 + 1 * eB 1)) * R.ofQ (invSucc m)) := by
  have hx := R.exp_nonneg (-R.ofQ (qn m))
  have hxm : R.Le (R.exp (-R.ofQ (qn m))) (R.ofQ (invSucc m)) :=
    R.le_trans (R.exp_le_exp (R.neg_le_neg (R.lnat_le_natG m))) (R.le_of_eqv (R.exp_neg_lnat m))
  have hn : R.Le (n1 (ofR (R.ofQ 0) * ofR (-R.ofQ (qn m)) + -ofR (R.exp (-R.ofQ (qn m))) + -ofR (R.ofQ 0))) (R.ofQ (invSucc m)) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_respects (a0_alg _ _)) (R.eqv_trans (n1_neg _) (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' hx)))) hxm
  have hw := R.le_trans hn (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (show Q.Le 1 (qn 1) by decide)))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm cexp_zero)))) (R.le_trans (exp_sub_le _ _ hw) ?_)
  refine R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (R.eqv_trans (n1_respects cexp_zero) n1_ofR_one))
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) ?_
  exact R.le_trans (R.le_of_eqv (gu0_err _ _)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hn)

theorem gone_err (E n : Nat) :
    Q.Eqv ((invSucc n + invSucc n + (invSucc n + invSucc n)) + (qn (1 + 1 * E) * invSucc n + qn (2 * 2) * invSucc n))
      (0 + qn (4 + 4 + (1 + 1 * E)) * invSucc n) := by
  generalize invSucc n = i; pring

/-- **`Γ(1) = 1`.** -/
theorem Gam_one {j S : Nat} (hs : ZStrip j (ofR (R.ofQ 1))) (hS : R.Le (n1 (ofR (R.ofQ 1))) (R.ofQ (qn S))) :
    Eqv (Gam j S (ofR (R.ofQ 1)) hs hS) (ofR (R.ofQ 1)) := by
  have hS0 : R.Le (n1 (ofR (R.ofQ 0))) (R.ofQ (qn 0)) := zero_le_mq0
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 4 + 4 + (1 + 1 * eB 1)) fun n => ?_)
  generalize hN : dμ (4 * fact (S + 2)) 0 n + dμ (24 * (j + 1) * (j + 1)) 0 n + n = N
  have p1 := dLim_spec (gR_bound hS) n N (hN ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have p2 := dLim_spec (gL_bound hs) n N (hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have d1 : Eqv (dsum (gR (ofR (R.ofQ 1))) N) (gu (ofR (R.ofQ 0)) (R.ofQ (qn 0)) + -gu (ofR (R.ofQ 0)) (R.ofQ (qn (N + 1)))) :=
    eqv_trans (dsum_respects (fun n => gR_s (eqv_symm zero_one_eqv) n) N) (eqv_trans (zm_alg _ _) (gR_tel hS0 N))
  have d2 : Eqv (dsum (gL (ofR (R.ofQ 1))) N) (gu (ofR (R.ofQ 0)) (-R.ofQ (qn (N + 1))) + -gu (ofR (R.ofQ 0)) (-R.ofQ (qn 0))) :=
    eqv_trans (dsum_respects (fun n => gL_s (eqv_symm zero_one_eqv) n) N) (eqv_trans (zm_alg _ _) (gL_tel hS0 N))
  have hb := eqv_trans (add_respects d1 d2) (eqv_trans (add_respects (add_respects (gu_respects _ mq_zero_neg) (eqv_refl _)) (eqv_refl _))
    (gbd_alg _ _ _))
  have hnN : n ≤ N + 1 := Nat.le_succ_of_le (hN ▸ Nat.le_add_left _ _)
  have hU := R.le_trans (gu_right_bd hS0 (N + 1)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (sq_inv_le hnN))
  have hW := R.le_trans (gu0_left (N + 1)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.invSucc_anti hnN)))
  have hE := R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) p1) (R.le_of_eqv_of_le (n1_neg _) p2))
  have hB := R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects hb (eqv_refl _)) (wu_alg _ _ _))) (R.le_trans (n1_add_le _ _)
    (R.add_le_add hW (R.le_of_eqv_of_le (n1_neg _) hU)))
  refine R.le_of_eqv_of_le (n1_respects (g1_alg _ _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hE hB) (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_trans (R.add_respects (R.ofQ_mulE _ _) (R.ofQ_mulE _ _)) R.ofQ_add)) ?_
  refine R.eqv_trans R.ofQ_add (R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm R.ofQ_add))
  exact gone_err (eB 1) n

end C

end TDLean.PureReal
