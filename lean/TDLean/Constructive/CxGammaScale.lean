/-
  TDLean.Constructive.CxGammaScale -- **`∫_ℝ e^{su − λe^u} du = λ^{−s} Γ(s)`** for `λ = e^L`.

  `Γ` is the line integral of `g_s(u) = e^{su − e^u}` (the left pieces by the reflection
  `τ ↦ 1 − τ`), every translate `g_s(· + c)`, `0 ≤ c ≤ C`, decays on both sides (a sign case split
  on `u`, choice-free through `R.le_of_not_lt`), and `g_s(u + L) = e^{sL} e^{su − e^L e^u}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineReal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **Sign cases for a closed goal**: `a ≤ b` from `u ≤ 0 → a ≤ b` and `0 ≤ u → a ≤ b`. -/
theorem R.le_cases {a b : R} (u : R) (h1 : R.Le u (R.ofQ 0) → R.Le a b)
    (h2 : R.Le (R.ofQ 0) u → R.Le a b) : R.Le a b :=
  R.le_of_not_lt fun hlt =>
    have n1 : R.Le u (R.ofQ 0) → False := fun h => R.not_lt_of_le (h1 h) hlt
    have n2 : R.Le (R.ofQ 0) u → False := fun h => R.not_lt_of_le (h2 h) hlt
    n1 (R.le_of_not_lt fun h0u => n2 (R.le_of_lt h0u))

namespace Cx

/-- The decay constant of `g_s(· + c)`. -/
abbrev gK (j S C : Nat) : Nat := 2 * eB (S * C) * (fact (S + 4) + 6 * (j + 1) * (j + 1))

/-- `e^{σu − e^u} ≤ ((S+4)! + 6(j+1)²) (n+1)^{−2}` for `|u| ≥ n`, `1/(j+1) ≤ σ ≤ S`. -/
theorem gexp_two_sided {j S n : Nat} {σ u : R} (hδ : R.Le (R.ofQ (invSucc j)) σ)
    (hσ : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (R.exp (σ * u + -R.exp u)) (R.ofQ (mq (fact (S + 4) + 6 * (j + 1) * (j + 1))) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have split : R.Le (R.ofQ (mq (fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n +
      R.ofQ (mq (6 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
      (R.ofQ (mq (fact (S + 4) + 6 * (j + 1) * (j + 1))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .add (.mul (.const (mq (fact (S + 4)))) (.var 0))
        (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0)))
      (e2 := .mul (.const (mq (fact (S + 4) + 6 * (j + 1) * (j + 1)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize fact (S + 4) = F; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add, Int.natCast_mul]
        first | iring | (push_cast; iring))
  have p1 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (fact (S + 4)))) hr
  have p2 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (6 * (j + 1) * (j + 1)))) hr
  refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
  · -- `u ≤ 0`: `σu ≤ u/(j+1) ≤ −n/(j+1)`
    have hab := abs_of_nonpos' hneg
    have hun : R.Le u (-R.ofQ (mq n)) := R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring))
      (R.neg_le_neg (R.le_trans hu (R.le_of_eqv hab)))
    have hδ0 : R.Le (R.ofQ 0) (σ + -R.ofQ (invSucc j)) := R.sub_nonneg hδ
    have hnu : R.Le (R.ofQ 0) (-u) := R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2)) (R.neg_le_neg hneg)
    have hY : R.Le (σ * u + -R.exp u) (-R.ofQ (invSucc j * mq n)) := by
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg _))) ?_
      refine R.le_trans (R.le_of_eqv (RE.eqv [σ, u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.const 0)))
        (e2 := .add (.mul (.const (invSucc j)) (.var 1)) (.neg (.mul (.add (.var 0)
          (.neg (.const (invSucc j)))) (.neg (.var 1))))) fun v => by qringc)) ?_
      refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg j)) hun)
        (R.neg_le_neg (R.mul_nonneg hδ0 hnu))) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (mq n))))
        (.neg (.const 0))) (e2 := .neg (.const (invSucc j * mq n))) fun v => by qr2
    exact R.le_trans (R.exp_mono hY) (R.le_trans (exp_neg_lin_le j n) (R.le_trans
      (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (6 * (j + 1) * (j + 1))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n] (e1 := .var 0)
        (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add p1 (R.le_refl _))) split))
  · -- `u ≥ 0`
    have hun : R.Le (R.ofQ (mq n)) u := R.le_trans hu (R.le_of_eqv (R.abs_of_nonneg hpos))
    have hb := rexp_right (p := 0) (Nat.zero_le 2) hσ hun
    refine R.le_trans (R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [σ, u, R.exp u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.mul (.add (.var 0) (.const (mq 0))) (.var 1)) (.neg (.var 2))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
        first | iring | (push_cast; iring)))) hb) ?_
    exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (fact (S + 4))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) p2)) split

theorem rexp_le_eB' {A : Nat} {y : R} (hy : R.Le y (R.ofQ (mq A))) :
    R.Le (R.exp y) (R.ofQ (mq (eB A))) :=
  R.le_trans (R.exp_mono hy) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))

/-- **Every translate `g_s(· + c)`, `0 ≤ c ≤ C`, decays on both sides.** -/
theorem gu_tdecay {j S C : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    {c : R} (hc0 : R.Le (R.ofQ 0) c) (hcC : R.Le c (R.ofQ (mq C))) :
    TDecay (fun u => gu s (u + c)) (gK j S C) := by
  intro n u hu
  have hσ0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hs
  have hσS := re_le_S hS
  have hX : R.Le (s.re * (u + c) + -R.exp (u + c)) (s.re * c + (s.re * u + -R.exp u)) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_mono
      (show R.Le u (u + c) from R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) hc0)))))
      (R.le_of_eqv ?_)
    exact RE.eqv [s.re, u, c, R.exp u] (e1 := .add (.mul (.var 0) (.add (.var 1) (.var 2)))
        (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.add (.mul (.var 0) (.var 1)) (.neg (.var 3))))
      fun v => by qring
  have hsc : R.Le (s.re * c) (R.ofQ (mq (S * C))) :=
    R.le_trans (rmul_le2 hσS hcC (R.ofQ_le (ofInt_nonneg _)) hc0) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq S)) (.const (mq C))) (e2 := .const (mq (S * C))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
        first | iring | (push_cast; iring)))
  have hE := gexp_two_sided hs hσS hu
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono hX) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (rmul_le2
      (rexp_le_eB' hsc) hE (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB (S * C))))
      (.mul (.const (mq (fact (S + 4) + 6 * (j + 1) * (j + 1)))) (.var 0))))
    (e2 := .mul (.const (mq (gK j S C))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold gK; generalize eB (S * C) = E
      generalize fact (S + 4) + 6 * (j + 1) * (j + 1) = F; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **Local uniform continuity of `g_s(· + c)`**, `|c| ≤ C`. -/
theorem gu_locuc (s : Cx) {c : R} {C : Nat} (hc : R.Le (R.abs c) (R.ofQ (mq C))) :
    LocUC (fun u => gu s (u + c)) (fun A k => Lg (cxM s) (A + C) * (k + 1)) := by
  intro A k x y hx hy h
  have bx : R.Le (R.abs (x + c)) (R.ofQ (mq (A + C))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hc) (R.le_of_eqv (mq_add A C)))
  have by' : R.Le (R.abs (y + c)) (R.ofQ (mq (A + C))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hy hc) (R.le_of_eqv (mq_add A C)))
  have hc' : R.Le (R.abs ((x + c) + -(y + c))) (R.ofQ (invSucc (Lg (cxM s) (A + C) * (k + 1)))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, y, c]
      (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring)) h
  have hc1 : R.Le (R.abs ((x + c) + -(y + c))) (R.ofQ (mq 1)) :=
    R.le_trans hc' (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  refine R.le_trans (gu_lip (norm_le_cxM s) bx by' hc1) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hc') (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (Lg (cxM s) (A + C)))) (.const (invSucc (Lg (cxM s) (A + C) * (k + 1)))))
      (e2 := .const (ofInt ((Lg (cxM s) (A + C) : Nat) : Int) * invSucc (Lg (cxM s) (A + C) * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-- Uniform continuity of the reflected left window `x ↦ g_s(−(n+1) + clamp(1 − x))`. -/
theorem phiR_uc (s : Cx) (n : Nat) :
    UCI (fun x => gu s (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -x))) 1
      (fun k => Lg (cxM s) (n + 1) * (k + 1)) := by
  intro k x y _ _ h
  have hc : R.Le (R.abs ((-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -x)) +
      -(-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -y))))
      (R.ofQ (invSucc (Lg (cxM s) (n + 1) * (k + 1)))) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [-R.ofQ (mq (n + 1)),
      R.clampQ 0 1 (R.ofQ 1 + -x), R.clampQ 0 1 (R.ofQ 1 + -y)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring)))
      (R.le_trans (R.abs_clampQ_sub _ _ _ _) (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects
        (RE.eqv [x, y]
          (e1 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.const 1) (.neg (.var 1)))))
          (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring)) (R.abs_neg_eqv _)) h))
  have hc1 : R.Le (R.abs ((-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -x)) +
      -(-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -y)))) (R.ofQ (mq 1)) :=
    R.le_trans hc (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  refine R.le_trans (gu_lip (norm_le_cxM s) (argL_abs n _) (argL_abs n _) hc1) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hc) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (Lg (cxM s) (n + 1)))) (.const (invSucc (Lg (cxM s) (n + 1) * (k + 1)))))
      (e2 := .const (ofInt ((Lg (cxM s) (n + 1) : Nat) : Int) * invSucc (Lg (cxM s) (n + 1) * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem gL_respects (s : Cx) (n : Nat) : ∀ x y, R.Eqv x y →
    Eqv (gu s (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 x)) (gu s (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 y)) :=
  fun _ _ h => gu_respects s (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 1 h))

/-- **A left piece is a reflected right piece**: `∫_{−n−1}^{−n} g_s = ∫_n^{n+1} g_s(−u) du`. -/
theorem gL_refl {s : Cx} {ω : Nat → Nat → Nat} (hU : LocUC (fun u => gu s u) ω) (n : Nat) :
    Eqv (hpiece (fun u => gu s (-u)) (locuc_neg hU) n) (gL s n) := by
  have h11 : Q.Le (Q.abs (1 - 1)) (mq 1) := by unfold Q.Le; decide
  have h10 : Q.Le (Q.abs (1 - 0)) (mq 1) := by unfold Q.Le; decide
  have r := intI_refl 1 (phi_uc s _ (argL_abs n)) (phiR_uc s n) (gL_respects s n)
    (by unfold Q.Le; decide) q_abs0 q_abs1 h11 h10
  have en := intI_endpoints (phi_uc s _ (argL_abs n)) (phi_uc s _ (argL_abs n)) (gL_respects s n)
    (by unfold Q.Eqv; decide : Q.Eqv (1 - 1) 0) (by unfold Q.Eqv; decide : Q.Eqv (1 - 0) 1)
    h11 h10 q_abs0 q_abs1
  refine eqv_trans ?_ (eqv_trans r en)
  exact intI_congr_on (pc_uc (locuc_neg hU) (argR_abs n)) (phiR_uc s n) q_abs0 q_abs1 q_abs0 q_abs1
    (by unfold Q.Le; decide) fun x hx0 hx1 => gu_respects s (R.eqv_trans (R.neg_respects
      (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1))) (R.eqv_trans (RE.eqv [R.ofQ x]
        (e1 := .neg (.add (.const (mq n)) (.var 0)))
        (e2 := .add (.neg (.const (mq (n + 1)))) (.add (.const 1) (.neg (.var 0)))) fun v => by
          simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
        (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.clampQ_respects 0 1
          (RE.eqv [] (e1 := .add (.const 1) (.neg (.const x))) (e2 := .const (1 + -x))
            fun _ => Q.eqv_refl _)) (R.eqv_trans (clamp_self (Q.sub_nonneg' hx1)
              (Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hx0)) (by unfold Q.Le; decide)))
              (RE.eqv [] (e1 := .const (1 + -x)) (e2 := .add (.const 1) (.neg (.const x)))
                fun _ => Q.eqv_refl _)))))))

/-- **`Γ` is a line integral**: `Γ(s) = ∫_ℝ e^{su − e^u} du`. -/
theorem Gam_eq_LInt {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => gu s u) ω)
    (hD : TDecay (fun u => gu s u) K) :
    Eqv (Gam j S s hs hS) (LInt (fun u => gu s u) hU hD) :=
  add_respects (dLim_congr _ _ fun _ => intI_congr _ _ _ _ _ _ fun _ => eqv_refl _)
    (dLim_congr _ _ fun n => eqv_symm (gL_refl hU n))

theorem locuc_congr {f g : R → Cx} {ω : Nat → Nat → Nat} (h : ∀ u, Eqv (f u) (g u))
    (hU : LocUC f ω) : LocUC g ω := fun A k x y hx hy hxy =>
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (h x)) (neg_respects (eqv_symm (h y)))))
    (hU A k x y hx hy hxy)

/-- **Constants factor out of line integrals.** -/
theorem LInt_cmul (c : Cx) {f : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω)
    (hD : TDecay f K) (hU' : LocUC (fun u => c * f u) ω') (hD' : TDecay (fun u => c * f u) K') :
    Eqv (LInt (fun u => c * f u) hU' hD') (c * LInt f hU hD) := by
  have hUn : LocUC (fun u => c * f (-u)) ω' := fun A k x y hx hy h => locuc_neg hU' A k x y hx hy h
  have hDn : RDecay (fun u => c * f (-u)) K' := fun n u hu => rdecay_neg hD' n u hu
  have e1 := HInt_cmul c hU (rdecay_of hD) hU' (rdecay_of hD')
  have e2 := HInt_cmul c (locuc_neg hU) (rdecay_neg hD) hUn hDn
  unfold LInt
  exact eqv_trans (add_respects e1 (by exact e2)) (cadd_alg _ _ _)

theorem gu_shift_eqv (s : Cx) (L u : R) :
    Eqv (gu s (u + L)) (exp (s * ofR L) * exp (s * ofR u + -ofR (R.exp L * R.exp u))) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  refine eqv_trans (add_respects (mul_respects (eqv_refl s) (ofR_add u L)) (neg_respects
    (ofR_respects' (R.eqv_trans (R.exp_add u L) (RE.eqv [R.exp u, R.exp L]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by qring))))) ?_
  exact ⟨RE.eqv [s.re, s.im, u, L, R.exp L * R.exp u]
      (e1 := .add (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.var 1)
        (.add (.const 0) (.const 0))))) (.neg (.var 4)))
      (e2 := .add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))
        (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 4))))
      fun v => by qringc,
    RE.eqv [s.re, s.im, u, L]
      (e1 := .add (.add (.mul (.var 0) (.add (.const 0) (.const 0))) (.mul (.var 1)
        (.add (.var 2) (.var 3)))) (.neg (.const 0)))
      (e2 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))
        (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) (.neg (.const 0))))
      fun v => by qringc⟩

/-- **The scaling of `Γ`**: `e^{sL} ∫_ℝ e^{su − e^L e^u} du = Γ(s)` for `0 ≤ L ≤ 2^J`, i.e.
  `∫_ℝ e^{su − λ e^u} du = λ^{−s} Γ(s)` with `λ = e^L`. -/
theorem Gam_scale {j S J : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    {L : R} (hL0 : R.Le (R.ofQ 0) L) (hL1 : R.Le L (R.ofQ (mq (2 ^ J)))) {ω : Nat → Nat → Nat}
    {K : Nat} (hU : LocUC (fun u => exp (s * ofR u + -ofR (R.exp L * R.exp u))) ω)
    (hD : TDecay (fun u => exp (s * ofR u + -ofR (R.exp L * R.exp u))) K) :
    Eqv (exp (s * ofR L) * LInt (fun u => exp (s * ofR u + -ofR (R.exp L * R.exp u))) hU hD)
      (Gam j S s hs hS) := by
  have hLa : R.Le (R.abs L) (R.ofQ (mq (2 ^ J))) := R.le_of_eqv_of_le (R.abs_of_nonneg hL0) hL1
  have z0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le (ofInt_nonneg 0))
  have e0 : ∀ u, Eqv (gu s (u + R.ofQ 0)) (gu s u) := fun u =>
    gu_respects s (RE.eqv [u] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc)
  have hU0 := locuc_congr e0 (gu_locuc s z0)
  have hD0 := decay_congr e0 (gu_tdecay (C := 0) hs hS (R.le_refl _) (R.le_refl _))
  have hUF := gu_locuc s hLa
  have hDF := gu_tdecay hs hS hL0 hL1
  have eS := LInt_shift_pow J hU0 hD0 (fun c hc0 hc1 => gu_tdecay hs hS hc0 hc1) hL0 hL1 hUF hDF
  have hUc := locuc_congr (gu_shift_eqv s L) hUF
  have hDc := decay_congr (gu_shift_eqv s L) hDF
  have eC := LInt_congr hUF hDF hUc hDc (gu_shift_eqv s L)
  have eM := LInt_cmul (exp (s * ofR L)) hU hD hUc hDc
  exact eqv_trans (eqv_symm eM) (eqv_trans (eqv_symm eC) (eqv_trans eS
    (eqv_symm (Gam_eq_LInt hs hS hU0 hD0))))

end Cx

end TDLean.Constructive
