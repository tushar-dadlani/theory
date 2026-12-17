/-
  TDLean.Constructive.CxGammaRec -- **`Γ(s+1) = s Γ(s)`**.

  Integration by parts on each unit interval: `d/du (−e^{su − e^u}) = e^{(s+1)u − e^u} − s e^{su − e^u}`
  (`Cx.gprim_hasDerivR`), so `∫_n^{n+1} (g_{s+1} − s g_s) = g_s(n) − g_s(n+1)`; the boundary
  terms telescope and vanish at `±∞`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamma
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `τ ↦ a + τ` (clamped), as a complex number, has derivative `1`. -/
theorem lin_hasDerivR (a : R) :
    HasDerivR (fun τ => ofR (a + jarg τ)) (fun _ => ofR (R.ofQ 1)) (fun _ => 0) := by
  intro k x h hx hh _
  have e1 := jarg_add hx hh
  have e0 := jarg_self hx
  refine R.le_trans (R.le_of_eqv (norm_zero_eqv ⟨?_, ?_⟩))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (R.abs_nonneg _))
  · refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl a) e1)
      (R.neg_respects (R.add_respects (R.eqv_refl a) e0))) (R.eqv_refl _)) ?_
    exact RE.eqv [a, x, h] (e1 := .add (.add (.add (.var 0) (.add (.var 1) (.var 2)))
      (.neg (.add (.var 0) (.var 1)))) (.neg (.add (.mul (.const 1) (.var 2))
        (.neg (.mul (.const 0) (.const 0)))))) (e2 := .const 0) fun v => by qringc
  · exact RE.eqv [h] (e1 := .add (.add (.const 0) (.neg (.const 0)))
      (.neg (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0)))))
      (e2 := .const 0) fun v => by qringc

theorem lin_bd {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (τ : R) :
    R.Le (norm (ofR (a + jarg τ))) (R.ofQ (mq (A + 2))) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ha
    (jarg_abs τ)) (R.le_of_eqv (mq_add A 2))))

theorem ball_respects {B : Nat} {a b : Cx} (h : Eqv a b)
    (ha : R.Le (norm a) (R.ofQ (mq B))) : R.Le (norm b) (R.ofQ (mq B)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha

/-- `τ ↦ e^{a + τ}` has derivative `e^{a + τ}`. -/
theorem expl_hasDerivR {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) :
    ∃ ω, HasDerivR (fun τ => exp (ofR (a + jarg τ)))
      (fun τ => exp (ofR (a + jarg τ)) * ofR (R.ofQ 1)) ω :=
  ⟨_, chainR (D := fun z => R.Le (norm z) (R.ofQ (mq (A + 2)))) (fun h hz => ball_respects h hz)
    (exp_hasDerivOnD (A + 2)) (fun h => exp_respects h) (lin_hasDerivR a) (fun τ => lin_bd ha τ)
    (fun _ _ => one_le_mq1) (fun τ => norm_exp_ball (lin_bd ha τ))⟩

/-- The exponent `Ψ(τ) = s (a+τ) − e^{a+τ}`. -/
abbrev psiE (s : Cx) (a : R) (τ : R) : Cx := s * ofR (a + jarg τ) + -exp (ofR (a + jarg τ))

/-- Its derivative `s − e^{a+τ}`. -/
abbrev psiE' (s : Cx) (a : R) (τ : R) : Cx := s + -exp (ofR (a + jarg τ))

theorem hasDerivR_congrF {G G' g : R → Cx} {ω : Nat → Nat} (h : HasDerivR G g ω)
    (e : ∀ t, Eqv (G t) (G' t)) : HasDerivR G' g ω :=
  fun k x h' hx hh hs => R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (eqv_symm (e _)) (neg_respects (eqv_symm (e _)))) (eqv_refl _))) (h k x h' hx hh hs)

theorem m1_alg (E : Cx) : Eqv (-ofR (R.ofQ 1) * E) (-E) :=
  ⟨RE.eqv [E.re, E.im] (e1 := .add (.mul (.neg (.const 1)) (.var 0))
      (.neg (.mul (.neg (.const 0)) (.var 1)))) (e2 := .neg (.var 0)) fun v => by qringc,
   RE.eqv [E.re, E.im] (e1 := .add (.mul (.neg (.const 1)) (.var 1))
      (.mul (.neg (.const 0)) (.var 0))) (e2 := .neg (.var 1)) fun v => by qringc⟩

theorem d_alg (s E : Cx) :
    Eqv (s * ofR (R.ofQ 1) + -ofR (R.ofQ 1) * (E * ofR (R.ofQ 1))) (s + -E) :=
  ⟨RE.eqv [s.re, s.im, E.re, E.im]
      (e1 := .add (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0))))
        (.add (.mul (.neg (.const 1)) (.add (.mul (.var 2) (.const 1))
          (.neg (.mul (.var 3) (.const 0))))) (.neg (.mul (.neg (.const 0))
            (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))))))
      (e2 := .add (.var 0) (.neg (.var 2))) fun v => by qringc,
   RE.eqv [s.re, s.im, E.re, E.im]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1)))
        (.add (.mul (.neg (.const 1)) (.add (.mul (.var 2) (.const 0))
          (.mul (.var 3) (.const 1)))) (.mul (.neg (.const 0))
            (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0)))))))
      (e2 := .add (.var 1) (.neg (.var 3))) fun v => by qringc⟩

theorem psiE_hasDerivR (s : Cx) {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) :
    ∃ ω, HasDerivR (psiE s a) (psiE' s a) ω := by
  obtain ⟨ω, he⟩ := expl_hasDerivR ha
  have h3 := hasDerivR_add (hasDerivR_cmul s (lin_hasDerivR a))
    (hasDerivR_cmul (-ofR (R.ofQ 1)) he)
  exact ⟨_, hasDerivR_congrF (hasDerivR_congr h3 fun τ => d_alg _ _) fun τ =>
    add_respects (eqv_refl _) (m1_alg _)⟩

theorem psiE_bd {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) {a : R} {A : Nat}
    (ha : R.Le (R.abs a) (R.ofQ (mq A))) (τ : R) :
    R.Le (norm (psiE s a τ)) (R.ofQ (mq (S * (A + 2) + 2 * eB (A + 2)))) :=
  bd_add (bd_mul hS (lin_bd ha τ)) (bd_neg (norm_exp_ball (lin_bd ha τ)))

theorem psiE'_bd {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) {a : R} {A : Nat}
    (ha : R.Le (R.abs a) (R.ofQ (mq A))) (τ : R) :
    R.Le (norm (psiE' s a τ)) (R.ofQ (mq (S + 2 * eB (A + 2)))) :=
  bd_add hS (bd_neg (norm_exp_ball (lin_bd ha τ)))

/-- **`τ ↦ e^{Ψ(τ)}` has derivative `e^{Ψ} Ψ'`.** -/
theorem gexpE_hasDerivR {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) {a : R} {A : Nat}
    (ha : R.Le (R.abs a) (R.ofQ (mq A))) :
    ∃ ω, HasDerivR (fun τ => exp (psiE s a τ)) (fun τ => exp (psiE s a τ) * psiE' s a τ) ω := by
  obtain ⟨ω, hp⟩ := psiE_hasDerivR s ha
  exact ⟨_, chainR (D := fun z => R.Le (norm z) (R.ofQ (mq (S * (A + 2) + 2 * eB (A + 2)))))
    (fun h hz => ball_respects h hz) (exp_hasDerivOnD _) (fun h => exp_respects h) hp
    (fun τ => psiE_bd hS ha τ) (fun τ _ => psiE'_bd hS ha τ)
    (fun τ => norm_exp_ball (psiE_bd hS ha τ))⟩

/-- `e^{Ψ} = g_s(a + τ)`. -/
theorem expPsi_eqv (s : Cx) (a τ : R) : Eqv (exp (psiE s a τ)) (gu s (a + jarg τ)) :=
  exp_respects (add_respects (eqv_refl _) (neg_respects (exp_ofR _)))

theorem shift1_exp_alg (s P E u : Cx) :
    Eqv (s * u + -E + u) ((s + ofR (R.ofQ 1)) * u + -E) :=
  ⟨RE.eqv [s.re, s.im, u.re, u.im, E.re]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.var 4))) (.var 2))
      (e2 := .add (.add (.mul (.add (.var 0) (.const 1)) (.var 2))
        (.neg (.mul (.add (.var 1) (.const 0)) (.var 3)))) (.neg (.var 4))) fun v => by qringc,
   RE.eqv [s.re, s.im, u.re, u.im, E.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.var 4))) (.var 3))
      (e2 := .add (.add (.mul (.add (.var 0) (.const 1)) (.var 3))
        (.mul (.add (.var 1) (.const 0)) (.var 2))) (.neg (.var 4))) fun v => by qringc⟩

theorem dprim_alg (G s E : Cx) : Eqv (-(G * (s + -E))) (G * E + -(s * G)) :=
  ⟨RE.eqv [G.re, G.im, s.re, s.im, E.re, E.im]
      (e1 := .neg (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4))))
        (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))))
      (e2 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
        (.neg (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))) fun v => by qring,
   RE.eqv [G.re, G.im, s.re, s.im, E.re, E.im]
      (e1 := .neg (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5))))
        (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
      (e2 := .add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
        (.neg (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))) fun v => by qring⟩

/-- **The primitive**: `−g_s(a+τ)` has derivative `g_{s+1}(a+τ) − s g_s(a+τ)`. -/
theorem gprim_hasDerivR {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) {a : R} {A : Nat}
    (ha : R.Le (R.abs a) (R.ofQ (mq A))) :
    ∃ ω, HasDerivR (fun τ => -gu s (a + jarg τ))
      (fun τ => gu (s + ofR (R.ofQ 1)) (a + jarg τ) + -(s * gu s (a + jarg τ))) ω := by
  obtain ⟨ω, h⟩ := gexpE_hasDerivR hS ha
  have h2 := hasDerivR_cmul (-ofR (R.ofQ 1)) h
  refine ⟨_, hasDerivR_congrF (hasDerivR_congr h2 fun τ => ?_) fun τ =>
    eqv_trans (m1_alg _) (neg_respects (expPsi_eqv s a τ))⟩
  refine eqv_trans (m1_alg _) (eqv_trans (dprim_alg _ _ _) (add_respects ?_ (neg_respects
    (mul_respects (eqv_refl _) (expPsi_eqv s a τ)))))
  refine eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (shift1_exp_alg s s _ _)
    (add_respects (eqv_refl _) (neg_respects (exp_ofR _)))))

/-! ## Integration by parts on a unit interval -/

theorem cmsub_alg (c x y : Cx) : Eqv (c * x + -(c * y)) (c * (x + -y)) :=
  ⟨RE.eqv [c.re, c.im, x.re, x.im, y.re, y.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 4))))
        (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) fun v => by qring,
   RE.eqv [c.re, c.im, x.re, x.im, y.re, y.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 5))))
        (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) fun v => by qring⟩

theorem uci_cmul (c : Cx) {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) :
    UCI (fun t => c * f t) M (fun k => ω (cxM c * (k + 1))) :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (norm_respects (cmsub_alg c (f x) (f y)))
    (R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf _ x y hx hy hxy))
      (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (cxM c))) (.const (invSucc (cxM c * (k + 1)))))
        (e2 := .const (ofInt ((cxM c : Nat) : Int) * invSucc (cxM c * (k + 1))))
        fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))))

/-- `τ ↦ g_s(a + jarg τ)` is uniformly continuous. -/
theorem phi_ucJ (s : Cx) (a : R) {A : Nat} (ha : ∀ τ, R.Le (R.abs (a + jarg τ)) (R.ofQ (mq A))) :
    UCI (fun τ => gu s (a + jarg τ)) 1 (fun k => Lg (cxM s) A * (k + 1)) := by
  intro k x y _ _ h
  have hc : R.Le (R.abs ((a + jarg x) + -(a + jarg y)))
      (R.ofQ (invSucc (Lg (cxM s) A * (k + 1)))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, jarg x, jarg y]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring)))
      (R.le_trans (R.abs_clampQ_sub _ _ x y) h)
  have hc1 : R.Le (R.abs ((a + jarg x) + -(a + jarg y))) (R.ofQ (mq 1)) :=
    R.le_trans hc (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  refine R.le_trans (gu_lip (norm_le_cxM s) (ha x) (ha y) hc1) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hc) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (Lg (cxM s) A))) (.const (invSucc (Lg (cxM s) A * (k + 1)))))
      (e2 := .const (ofInt ((Lg (cxM s) A : Nat) : Int) * invSucc (Lg (cxM s) A * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem gu_respects (s : Cx) {u v : R} (e : R.Eqv u v) : Eqv (gu s u) (gu s v) :=
  exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' e))
    (neg_respects (ofR_respects' (R.exp_respects e))))

theorem q01_abs {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 1) : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq 1)) :=
  R.abs_le_of_both (R.ofQ_le (Q.le_trans h1 (by unfold Q.Le mq ofInt; decide)))
    (R.le_trans (R.neg_le_neg (R.ofQ_le h0)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)) (R.ofQ_le (ofInt_nonneg _))))

theorem nn_alg (x y : Cx) : Eqv (-x + -(-y)) (y + -x) :=
  ⟨RE.eqv [x.re, y.re] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring,
   RE.eqv [x.im, y.im] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring⟩

/-- **Integration by parts on `[a, a+1]`**:
  `∫ g_{s+1} − s ∫ g_s = g_s(a) − g_s(a+1)`. -/
theorem gunit_ibp {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) {a : R} {A B : Nat}
    (ha : R.Le (R.abs a) (R.ofQ (mq A)))
    (hB : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (mq B))) :
    Eqv (intI (fun τ => gu (s + ofR (R.ofQ 1)) (a + R.clampQ 0 1 τ))
          (phi_uc (s + ofR (R.ofQ 1)) a hB) q_abs0 q_abs1 +
        -(s * intI (fun τ => gu s (a + R.clampQ 0 1 τ)) (phi_uc s a hB) q_abs0 q_abs1))
      (gu s a + -gu s (a + R.ofQ 1)) := by
  have hJ : ∀ τ, R.Le (R.abs (a + jarg τ)) (R.ofQ (mq (A + 2))) := fun τ =>
    R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) (lin_bd ha τ)
  have uJ := uci_add (phi_ucJ (s + ofR (R.ofQ 1)) a hJ) (uci_neg (uci_cmul s (phi_ucJ s a hJ)))
  have c1 := phi_uc (s + ofR (R.ofQ 1)) a hB
  have c2 := uci_cmul s (phi_uc s a hB)
  have c3 := uci_neg c2
  have uC := uci_add c1 c3
  obtain ⟨ω, hD⟩ := gprim_hasDerivR hS ha
  have hGe : ∀ x y, R.Eqv x y → Eqv (-gu s (a + jarg x)) (-gu s (a + jarg y)) := fun x y h =>
    neg_respects (gu_respects s (R.add_respects (R.eqv_refl _) (jarg_respects h)))
  have f := @intI_ftc (fun τ => -gu s (a + jarg τ))
    (fun τ => gu (s + ofR (R.ofQ 1)) (a + jarg τ) + -(s * gu s (a + jarg τ))) 1 _ ω uJ hD hGe
    (Nat.le_refl 1) 0 1 q_abs0 q_abs1
  have g := intI_congr_on uJ uC q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide)
    fun q h0 h1 => by
      have e : R.Eqv (a + jarg (R.ofQ q)) (a + R.clampQ 0 1 (R.ofQ q)) :=
        R.add_respects (R.eqv_refl _) (R.eqv_trans (jarg_self (q01_abs h0 h1))
          (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h0) (R.ofQ_le h1))))
      exact add_respects (gu_respects _ e) (neg_respects (mul_respects (eqv_refl _)
        (gu_respects _ e)))
  have sp := intI_add c1 c3 uC q_abs0 q_abs1
  have sn := intI_neg c2 c3 q_abs0 q_abs1
  have sc := intI_cmul s (phi_uc s a hB) c2 q_abs0 q_abs1
  have e1 : R.Eqv (a + jarg (R.ofQ 1)) (a + R.ofQ 1) :=
    R.add_respects (R.eqv_refl _) (jarg_self (q01_abs (by unfold Q.Le; decide)
      (by unfold Q.Le; decide)))
  have e0 : R.Eqv (a + jarg (R.ofQ 0)) a :=
    R.eqv_trans (R.add_respects (R.eqv_refl _) (jarg_self (q01_abs (by unfold Q.Le; decide)
      (by unfold Q.Le; decide)))) (RE.eqv [a] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
        fun v => by qringc)
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm sc))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm sn)) ?_
  refine eqv_trans (eqv_symm sp) (eqv_trans (eqv_symm g) (eqv_trans f ?_))
  exact eqv_trans (add_respects (neg_respects (gu_respects s e1))
    (neg_respects (neg_respects (gu_respects s e0)))) (nn_alg _ _)

theorem gstep_alg (A B x y s : Cx) :
    Eqv ((A + x) + -(s * (B + y))) ((A + -(s * B)) + (x + -(s * y))) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, x.re, x.im, y.re, y.im, s.re, s.im]
    (e1 := (.add (.add (.var 0) (.var 4)) (.neg (.add (.mul (.var 8) (.add (.var 2) (.var 6)))
      (.neg (.mul (.var 9) (.add (.var 3) (.var 7))))))))
    (e2 := (.add (.add (.var 0) (.neg (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var
      3)))))) (.add (.var 4) (.neg (.add (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var
      7))))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, x.re, x.im, y.re, y.im, s.re, s.im]
    (e1 := (.add (.add (.var 1) (.var 5)) (.neg (.add (.mul (.var 8) (.add (.var 3) (.var 7)))
      (.mul (.var 9) (.add (.var 2) (.var 6)))))))
    (e2 := (.add (.add (.var 1) (.neg (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))))
      (.add (.var 5) (.neg (.add (.mul (.var 8) (.var 7)) (.mul (.var 9) (.var 6)))))))
    fun v => by qring⟩

theorem gtel_alg (G U W : Cx) : Eqv ((G + -U) + (U + -W)) (G + -W) :=
  ⟨RE.eqv [G.re, G.im, U.re, U.im, W.re, W.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 4)))))
    (e2 := (.add (.var 0) (.neg (.var 4))))
    fun v => by qring,
  RE.eqv [G.re, G.im, U.re, U.im, W.re, W.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 3) (.neg (.var 5)))))
    (e2 := (.add (.var 1) (.neg (.var 5))))
    fun v => by qring⟩

theorem gtelL_alg (G U W : Cx) : Eqv ((U + -G) + (W + -U)) (W + -G) :=
  ⟨RE.eqv [G.re, G.im, U.re, U.im, W.re, W.im]
    (e1 := (.add (.add (.var 2) (.neg (.var 0))) (.add (.var 4) (.neg (.var 2)))))
    (e2 := (.add (.var 4) (.neg (.var 0))))
    fun v => by qring,
  RE.eqv [G.re, G.im, U.re, U.im, W.re, W.im]
    (e1 := (.add (.add (.var 3) (.neg (.var 1))) (.add (.var 5) (.neg (.var 3)))))
    (e2 := (.add (.var 5) (.neg (.var 1))))
    fun v => by qring⟩

theorem gbd_alg (G U W : Cx) : Eqv ((G + -U) + (W + -G)) (W + -U) :=
  ⟨RE.eqv [G.re, G.im, U.re, U.im, W.re, W.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 4) (.neg (.var 0)))))
    (e2 := (.add (.var 4) (.neg (.var 2))))
    fun v => by qring,
  RE.eqv [G.re, G.im, U.re, U.im, W.re, W.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 5) (.neg (.var 1)))))
    (e2 := (.add (.var 5) (.neg (.var 3))))
    fun v => by qring⟩

theorem gfin_alg (L1 L2 L3 L4 D1 D2 D3 D4 s : Cx) :
    Eqv ((L1 + L2) + -(s * (L3 + L4))) (((-(D1 + -L1) + -(D2 + -L2)) +
      (s * (D3 + -L3) + s * (D4 + -L4))) + ((D1 + -(s * D3)) + (D2 + -(s * D4)))) :=
  ⟨RE.eqv [L1.re, L1.im, L2.re, L2.im, L3.re, L3.im, L4.re, L4.im, D1.re, D1.im, D2.re, D2.im,
      D3.re, D3.im, D4.re, D4.im, s.re, s.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.mul (.var 16) (.add (.var 4) (.var 6)))
      (.neg (.mul (.var 17) (.add (.var 5) (.var 7))))))))
    (e2 := (.add (.add (.add (.neg (.add (.var 8) (.neg (.var 0)))) (.neg (.add (.var 10) (.neg
      (.var 2))))) (.add (.add (.mul (.var 16) (.add (.var 12) (.neg (.var 4)))) (.neg (.mul (.var
      17) (.add (.var 13) (.neg (.var 5)))))) (.add (.mul (.var 16) (.add (.var 14) (.neg (.var
      6)))) (.neg (.mul (.var 17) (.add (.var 15) (.neg (.var 7)))))))) (.add (.add (.var 8) (.neg
      (.add (.mul (.var 16) (.var 12)) (.neg (.mul (.var 17) (.var 13)))))) (.add (.var 10) (.neg
      (.add (.mul (.var 16) (.var 14)) (.neg (.mul (.var 17) (.var 15)))))))))
    fun v => by qring,
  RE.eqv [L1.re, L1.im, L2.re, L2.im, L3.re, L3.im, L4.re, L4.im, D1.re, D1.im, D2.re, D2.im,
      D3.re, D3.im, D4.re, D4.im, s.re, s.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.mul (.var 16) (.add (.var 5) (.var 7)))
      (.mul (.var 17) (.add (.var 4) (.var 6)))))))
    (e2 := (.add (.add (.add (.neg (.add (.var 9) (.neg (.var 1)))) (.neg (.add (.var 11) (.neg
      (.var 3))))) (.add (.add (.mul (.var 16) (.add (.var 13) (.neg (.var 5)))) (.mul (.var 17)
      (.add (.var 12) (.neg (.var 4))))) (.add (.mul (.var 16) (.add (.var 15) (.neg (.var 7))))
      (.mul (.var 17) (.add (.var 14) (.neg (.var 6))))))) (.add (.add (.var 9) (.neg (.add (.mul
      (.var 16) (.var 13)) (.mul (.var 17) (.var 12))))) (.add (.var 11) (.neg (.add (.mul (.var
      16) (.var 15)) (.mul (.var 17) (.var 14))))))))
    fun v => by qring⟩

/-! ## Telescoping -/

theorem absR_mq (n : Nat) : R.Le (R.abs (R.ofQ (mq n))) (R.ofQ (mq n)) :=
  R.abs_le_of_both (R.le_refl _) (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
      (R.ofQ_le (ofInt_nonneg _))))

theorem absR_negmq (n : Nat) : R.Le (R.abs (-R.ofQ (mq n))) (R.ofQ (mq n)) :=
  R.abs_le_of_both (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
      (R.ofQ_le (ofInt_nonneg _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.neg (.const (mq n)))) (e2 := .const (mq n))
      fun v => by qr2))

theorem negmq_succ_eqv (n : Nat) : R.Eqv (-R.ofQ (mq (n + 1)) + R.ofQ 1) (-R.ofQ (mq n)) :=
  RE.eqv [] (e1 := .add (.neg (.const (mq (n + 1)))) (.const 1)) (e2 := .neg (.const (mq n)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- `∫_n^{n+1} g_{s+1} − s ∫_n^{n+1} g_s = g_s(n) − g_s(n+1)`. -/
theorem gR_rec {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    Eqv (gR (s + ofR (R.ofQ 1)) n + -(s * gR s n))
      (gu s (R.ofQ (mq n)) + -gu s (R.ofQ (mq (n + 1)))) :=
  eqv_trans (gunit_ibp hS (absR_mq n) (argR_abs n))
    (add_respects (eqv_refl _) (neg_respects (gu_respects s (R.eqv_symm (mq_succ_eqv n)))))

/-- `∫_{−n−1}^{−n} g_{s+1} − s ∫_{−n−1}^{−n} g_s = g_s(−n−1) − g_s(−n)`. -/
theorem gL_rec {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    Eqv (gL (s + ofR (R.ofQ 1)) n + -(s * gL s n))
      (gu s (-R.ofQ (mq (n + 1))) + -gu s (-R.ofQ (mq n))) :=
  eqv_trans (gunit_ibp hS (absR_negmq (n + 1)) (argL_abs n))
    (add_respects (eqv_refl _) (neg_respects (gu_respects s (negmq_succ_eqv n))))

theorem gR_tel {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) : ∀ N,
    Eqv (dsum (gR (s + ofR (R.ofQ 1))) N + -(s * dsum (gR s) N))
      (gu s (R.ofQ (mq 0)) + -gu s (R.ofQ (mq (N + 1))))
  | 0 => gR_rec hS 0
  | N + 1 => eqv_trans (gstep_alg _ _ _ _ _) (eqv_trans (add_respects (gR_tel hS N)
      (gR_rec hS (N + 1))) (gtel_alg _ _ _))

theorem gL_tel {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) : ∀ N,
    Eqv (dsum (gL (s + ofR (R.ofQ 1))) N + -(s * dsum (gL s) N))
      (gu s (-R.ofQ (mq (N + 1))) + -gu s (-R.ofQ (mq 0)))
  | 0 => gL_rec hS 0
  | N + 1 => eqv_trans (gstep_alg _ _ _ _ _) (eqv_trans (add_respects (gL_tel hS N)
      (gL_rec hS (N + 1))) (gtelL_alg _ _ _))

/-! ## The boundary terms vanish -/

theorem sq_inv_le {n m : Nat} (h : n ≤ m) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) (R.ofQ (invSucc n)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (inv_sq_rpow m))) (R.ofQ_le (Q.le_trans
    (Q.mul_le_mul_left' (invSucc_nonneg _) (invSucc_le_one _)) (Q.le_trans (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))) (invSucc_anti h))))

/-- `‖g_s(m)‖ ≤ 2 (S+2)! (m+1)^{−2}`. -/
theorem gu_right_bd {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat) :
    R.Le (norm (gu s (R.ofQ (mq m))))
      (R.ofQ (mq (2 * fact (S + 2))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hu : R.Le (R.ofQ 0) (R.ofQ (mq m)) := R.ofQ_le (ofInt_nonneg _)
  have hσ : R.Le (s.re + -R.ofQ (mq (S + 2))) (-R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add (re_le_S hS) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq S)) (.neg (.const (mq (S + 2))))) (e2 := .neg (.const (mq 2)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]
        first | iring | (push_cast; iring)))
  have he : R.Le ((s.re + -R.ofQ (mq (S + 2))) * R.ofQ (mq m)) (-(R.ofQ (mq 2) * R.lnat m)) :=
    R.le_trans (R.mul_le_mul_nonneg hσ hu) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.neg (.const (mq 2))) (.const (mq m)))
      (e2 := .neg (.mul (.const (mq 2)) (.const (mq m)))) fun v => by qr2)) (R.neg_le_neg
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.lnat_le_nat m))))
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (gexp_bound _ _ (S + 2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.exp_mono he) (R.le_of_eqv (two_rpow m)))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (fact (S + 2)))) (.var 0)))
    (e2 := .mul (.const (mq (2 * fact (S + 2)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize fact (S + 2) = F; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- `‖g_s(−m)‖ ≤ 12 (j+1)² (m+1)^{−2}` on `Re s ≥ 1/(j+1)`. -/
theorem gu_left_bd {j : Nat} {s : Cx} (hs : ZStrip j s) (m : Nat) :
    R.Le (norm (gu s (-R.ofQ (mq m))))
      (R.ofQ (mq (12 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hδ : R.Le (R.ofQ 0) (s.re + -R.ofQ (invSucc j)) := R.sub_nonneg hs
  have hm : R.Le (R.ofQ 0) (R.ofQ (mq m)) := R.ofQ_le (ofInt_nonneg _)
  have hre : R.Le (s.re * (-R.ofQ (mq m)) + -R.exp (-R.ofQ (mq m)))
      (-R.ofQ (invSucc j * mq m)) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg _))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re]
      (e1 := .add (.mul (.var 0) (.neg (.const (mq m)))) (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc j)) (.neg (.const (mq m)))) (.neg (.mul (.add (.var 0)
        (.neg (.const (invSucc j)))) (.const (mq m))))) fun v => by qringc)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg hδ hm)))
      (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (mq m))))
      (.neg (.const 0))) (e2 := .neg (.const (invSucc j * mq m))) fun v => by qr2
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono hre) (exp_neg_lin_le j m))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (12 * (j + 1) * (j + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## `Γ(s+1) = s Γ(s)` -/

theorem mq_zero_neg : R.Eqv (R.ofQ (mq 0)) (-R.ofQ (mq 0)) :=
  RE.eqv [] (e1 := .const (mq 0)) (e2 := .neg (.const (mq 0))) fun v => by qr2

/-- **The functional relation of `Γ`**: `Γ(s+1) = s Γ(s)`. -/
theorem Gam_succ {j S S' : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs1 : ZStrip j (s + ofR (R.ofQ 1)))
    (hS1 : R.Le (norm (s + ofR (R.ofQ 1))) (R.ofQ (mq S'))) :
    Eqv (Gam j S' (s + ofR (R.ofQ 1)) hs1 hS1) (s * Gam j S s hs hS) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small
    (c := 4 + 4 * S + 2 * fact (S + 2) + 12 * (j + 1) * (j + 1)) fun n => ?_)
  generalize hN : dμ (4 * fact (S' + 2)) 0 n + dμ (24 * (j + 1) * (j + 1)) 0 n +
    dμ (4 * fact (S + 2)) 0 n + n = N
  have p1 := dLim_spec (gR_bound hS1) n N (by omega)
  have p2 := dLim_spec (gL_bound hs1) n N (by omega)
  have p3 := dLim_spec (gR_bound hS) n N (by omega)
  have p4 := dLim_spec (gL_bound hs) n N (by omega)
  have hb : Eqv ((dsum (gR (s + ofR (R.ofQ 1))) N + -(s * dsum (gR s) N)) +
      (dsum (gL (s + ofR (R.ofQ 1))) N + -(s * dsum (gL s) N)))
      (gu s (-R.ofQ (mq (N + 1))) + -gu s (R.ofQ (mq (N + 1)))) :=
    eqv_trans (add_respects (gR_tel hS N) (gL_tel hS N)) (eqv_trans (add_respects
      (add_respects (gu_respects s mq_zero_neg) (eqv_refl _)) (eqv_refl _)) (gbd_alg _ _ _))
  have hl := R.le_trans (sq_inv_le (Nat.le_succ_of_le (show n ≤ N by omega)) |>
    R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (12 * (j + 1) * (j + 1)))) |>
    R.le_trans (gu_left_bd hs (N + 1))) (R.le_refl _)
  have hr := R.le_trans (gu_right_bd hS (N + 1)) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg (2 * fact (S + 2)))) (sq_inv_le (Nat.le_succ_of_le
      (show n ≤ N by omega))))
  have hB : R.Le (norm (gu s (-R.ofQ (mq (N + 1))) + -gu s (R.ofQ (mq (N + 1)))))
      (R.ofQ (mq (12 * (j + 1) * (j + 1))) * R.ofQ (invSucc n) +
        R.ofQ (mq (2 * fact (S + 2))) * R.ofQ (invSucc n)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add hl (R.le_of_eqv_of_le (norm_neg _) hr))
  have sB : ∀ z : Cx, R.Le (norm z) (R.ofQ (invSucc n + invSucc n)) →
      R.Le (norm (s * z)) (R.ofQ (mq S) * R.ofQ (invSucc n + invSucc n)) := fun z hz =>
    R.le_trans (norm_mul_le_of hS) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hz)
  have hE := R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) p1) (R.le_of_eqv_of_le (norm_neg _) p2)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (sB _ p3) (sB _ p4))))
  refine R.le_of_eqv_of_le (norm_respects (gfin_alg _ _ _ _ _ _ _ _ s)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add hE (R.le_of_eqv_of_le (norm_respects hb) hB))
      (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc n + invSucc n))
      (.const (invSucc n + invSucc n))) (.add (.mul (.const (mq S)) (.const (invSucc n + invSucc n)))
      (.mul (.const (mq S)) (.const (invSucc n + invSucc n)))))
      (.add (.mul (.const (mq (12 * (j + 1) * (j + 1)))) (.const (invSucc n)))
        (.mul (.const (mq (2 * fact (S + 2)))) (.const (invSucc n)))))
    (e2 := .add (.const 0) (.const (ofInt ((4 + 4 * S + 2 * fact (S + 2) +
      12 * (j + 1) * (j + 1) : Nat) : Int) * invSucc n))) fun v => by
      simp only [RE.ev]; generalize fact (S + 2) = F; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; first | iring | (push_cast; iring)

/-! ## `Γ(1) = 1` -/

theorem gR_s {s s' : Cx} (e : Eqv s s') (n : Nat) : Eqv (gR s n) (gR s' n) :=
  intI_congr _ _ q_abs0 q_abs1 q_abs0 q_abs1 fun _ =>
    exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem gL_s {s s' : Cx} (e : Eqv s s') (n : Nat) : Eqv (gL s n) (gL s' n) :=
  intI_congr _ _ q_abs0 q_abs1 q_abs0 q_abs1 fun _ =>
    exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem zm_alg (A B : Cx) : Eqv A (A + -(ofR (R.ofQ 0) * B)) :=
  ⟨RE.eqv [A.re, B.re, B.im] (e1 := .var 0)
      (e2 := .add (.var 0) (.neg (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
      fun v => by qringc,
   RE.eqv [A.im, B.re, B.im] (e1 := .var 0)
      (e2 := .add (.var 0) (.neg (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.var 1)))))
      fun v => by qringc⟩

theorem zero_one_eqv : Eqv (ofR (R.ofQ 0) + ofR (R.ofQ 1)) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1) fun v => by qr2,
   RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qr2⟩

theorem g1_alg (L1 L2 D1 D2 O : Cx) :
    Eqv ((L1 + L2) + -O) ((-(D1 + -L1) + -(D2 + -L2)) + ((D1 + D2) + -O)) :=
  ⟨RE.eqv [L1.re, L2.re, D1.re, D2.re, O.re]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 4)))
      (e2 := .add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.neg (.add (.var 3) (.neg (.var 1)))))
        (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) fun v => by qring,
   RE.eqv [L1.im, L2.im, D1.im, D2.im, O.im]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 4)))
      (e2 := .add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.neg (.add (.var 3) (.neg (.var 1)))))
        (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) fun v => by qring⟩

theorem wu_alg (W U O : Cx) : Eqv ((W + -U) + -O) ((W + -O) + -U) :=
  ⟨RE.eqv [W.re, U.re, O.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.var 1))) fun v => by qring,
   RE.eqv [W.im, U.im, O.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.var 1))) fun v => by qring⟩

theorem a0_alg (x y : R) : Eqv (ofR (R.ofQ 0) * ofR (-y) + -ofR x + -ofR (R.ofQ 0)) (-ofR x) :=
  ⟨RE.eqv [x, y] (e1 := .add (.add (.add (.mul (.const 0) (.neg (.var 1)))
        (.neg (.mul (.const 0) (.const 0)))) (.neg (.var 0))) (.neg (.const 0)))
      (e2 := .neg (.var 0)) fun v => by qringc,
   RE.eqv [x, y] (e1 := .add (.add (.add (.mul (.const 0) (.const 0))
        (.mul (.const 0) (.neg (.var 1)))) (.neg (.const 0))) (.neg (.const 0)))
      (e2 := .neg (.const 0)) fun v => by qringc⟩

/-- `‖e^{−e^{−m}} − 1‖ ≤ (1 + eB 1)/(m+1)`. -/
theorem gu0_left (m : Nat) :
    R.Le (norm (gu (ofR (R.ofQ 0)) (-R.ofQ (mq m)) + -ofR (R.ofQ 1)))
      (R.ofQ (mq (1 + 1 * eB 1)) * R.ofQ (invSucc m)) := by
  have hx := R.exp_nonneg (-R.ofQ (mq m))
  have hxm : R.Le (R.exp (-R.ofQ (mq m))) (R.ofQ (invSucc m)) :=
    R.le_trans (R.exp_mono (R.neg_le_neg (R.lnat_le_nat m))) (R.le_of_eqv (R.exp_neg_lnat m))
  have hn : R.Le (norm (ofR (R.ofQ 0) * ofR (-R.ofQ (mq m)) + -ofR (R.exp (-R.ofQ (mq m))) +
      -ofR (R.ofQ 0))) (R.ofQ (invSucc m)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (a0_alg _ _)) (R.eqv_trans (norm_neg _)
      (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hx)))) hxm
  have hw := R.le_trans hn (R.ofQ_le (Q.le_trans (invSucc_le_one _)
    (show Q.Le 1 (mq 1) by unfold Q.Le mq ofInt; decide)))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (eqv_symm exp_zero)))) (R.le_trans (exp_sub_le _ _ hw) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (norm_respects exp_zero)
    norm_ofR_one)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (1 + 1 * eB 1)) * norm
      (ofR (R.ofQ 0) * ofR (-R.ofQ (mq m)) + -ofR (R.exp (-R.ofQ (mq m))) + -ofR (R.ofQ 0))]
    (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)) ?_
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hn

/-- **`Γ(1) = 1`.** -/
theorem Gam_one {j S : Nat} (hs : ZStrip j (ofR (R.ofQ 1)))
    (hS : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq S))) :
    Eqv (Gam j S (ofR (R.ofQ 1)) hs hS) (ofR (R.ofQ 1)) := by
  have hS0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) R.abs_zero_eqv) (R.ofQ_le (ofInt_nonneg _))
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 + 4 + (1 + 1 * eB 1)) fun n => ?_)
  generalize hN : dμ (4 * fact (S + 2)) 0 n + dμ (24 * (j + 1) * (j + 1)) 0 n + n = N
  have p1 := dLim_spec (gR_bound hS) n N (by omega)
  have p2 := dLim_spec (gL_bound hs) n N (by omega)
  have d1 : Eqv (dsum (gR (ofR (R.ofQ 1))) N)
      (gu (ofR (R.ofQ 0)) (R.ofQ (mq 0)) + -gu (ofR (R.ofQ 0)) (R.ofQ (mq (N + 1)))) :=
    eqv_trans (dsum_respects (fun n => gR_s (eqv_symm zero_one_eqv) n) N)
      (eqv_trans (zm_alg _ _) (gR_tel hS0 N))
  have d2 : Eqv (dsum (gL (ofR (R.ofQ 1))) N)
      (gu (ofR (R.ofQ 0)) (-R.ofQ (mq (N + 1))) + -gu (ofR (R.ofQ 0)) (-R.ofQ (mq 0))) :=
    eqv_trans (dsum_respects (fun n => gL_s (eqv_symm zero_one_eqv) n) N)
      (eqv_trans (zm_alg _ _) (gL_tel hS0 N))
  have hb := eqv_trans (add_respects d1 d2) (eqv_trans (add_respects (add_respects
    (gu_respects _ mq_zero_neg) (eqv_refl _)) (eqv_refl _)) (gbd_alg _ _ _))
  have hnN : n ≤ N + 1 := by omega
  have hU := R.le_trans (gu_right_bd hS0 (N + 1)) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (sq_inv_le hnN))
  have hW := R.le_trans (gu0_left (N + 1)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (invSucc_anti hnN)))
  have hE := R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) p1)
    (R.le_of_eqv_of_le (norm_neg _) p2))
  have hB := R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hb (eqv_refl _))
    (wu_alg _ _ _))) (R.le_trans (norm_add_le _ _) (R.add_le_add hW
      (R.le_of_eqv_of_le (norm_neg _) hU)))
  refine R.le_of_eqv_of_le (norm_respects (g1_alg _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hE hB) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc n + invSucc n))
      (.const (invSucc n + invSucc n)))
      (.add (.mul (.const (mq (1 + 1 * eB 1))) (.const (invSucc n)))
        (.mul (.const (mq (2 * fact (0 + 2)))) (.const (invSucc n)))))
    (e2 := .add (.const 0) (.const (ofInt ((4 + 4 + (1 + 1 * eB 1) : Nat) : Int) * invSucc n)))
    fun v => by
      simp only [RE.ev]; rw [show fact (0 + 2) = 2 from rfl]; generalize eB 1 = E
      unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
