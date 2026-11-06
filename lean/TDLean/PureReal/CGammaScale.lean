/-
  TDLean.PureReal.CGammaScale -- **H38: `∫_ℝ e^{su − λe^u} du = λ^{−s} Γ(s)` for `λ = e^L`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxGammaScale` the RH chain uses).

  `Γ` is the line integral of `g_s(u) = e^{su − e^u}` (the left pieces by the reflection `τ ↦ 1 − τ`, `C.gL_refl`;
  `C.Gam_eq_LInt`), every translate `g_s(· + c)`, `0 ≤ c ≤ C`, decays on both sides (a sign case split on `u` through
  `R.le_of_not_lt`, `R.le_cases`; `C.gu_tdecay`), and `g_s(u + L) = e^{sL} e^{su − e^L e^u}`: **`C.Gam_scale`**.

  Guards: `TDLean/Audit/PureRealWave76.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLineReal

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **Sign cases for a closed goal**: `a ≤ b` from `u ≤ 0 → a ≤ b` and `0 ≤ u → a ≤ b`. -/
theorem R.le_cases {a b : R} (u : R) (h1 : R.Le u (R.ofQ 0) → R.Le a b) (h2 : R.Le (R.ofQ 0) u → R.Le a b) : R.Le a b :=
  R.le_of_not_lt fun hlt =>
    have n1 : R.Le u (R.ofQ 0) → False := fun h => R.not_lt_of_le (h1 h) hlt
    have n2 : R.Le (R.ofQ 0) u → False := fun h => R.not_lt_of_le (h2 h) hlt
    n1 (R.le_of_not_lt fun h0u => n2 (R.le_of_lt h0u))

namespace C

def gshift_algL : CE := (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.var 3)))
def gshift_algR : CE := (.add (.mul (.var 0) (.var 2)) (.add (.mul (.var 0) (.var 1)) (.neg (.var 3))))

theorem gshift_alg (s U Lc E : C) : Eqv ((s * (U + Lc)) + (-E)) ((s * Lc) + ((s * U) + (-E))) := by
  have e : Eqv (gshift_algL.toC [s, U, Lc, E]) (gshift_algR.toC [s, U, Lc, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- The decay constant of `g_s(· + c)`. -/
abbrev gK (j S C : Nat) : Nat := 2 * eB (S * C) * (fact (S + 4) + 6 * (j + 1) * (j + 1))

theorem addq_c (F G : Nat) (x : R) : R.Eqv (R.ofQ (qn F) * x + R.ofQ (qn G) * x) (R.ofQ (qn (F + G)) * x) :=
  RE.eqv [x] (e1 := .add (.mul (.const (qn F)) (.var 0)) (.mul (.const (qn G)) (.var 0))) (e2 := .mul (.const (qn (F + G))) (.var 0))
    fun v => by
      show Q.Eqv (qn F * v 0 + qn G * v 0) (qn (F + G) * v 0)
      generalize v 0 = y; pring

theorem mul3_c (E F : Nat) (x : R) :
    R.Eqv (R.ofQ (qn 2) * (R.ofQ (qn E) * (R.ofQ (qn F) * x))) (R.ofQ (qn (2 * E * F)) * x) :=
  RE.eqv [x] (e1 := .mul (.const (qn 2)) (.mul (.const (qn E)) (.mul (.const (qn F)) (.var 0)))) (e2 := .mul (.const (qn (2 * E * F))) (.var 0))
    fun v => by
      show Q.Eqv (qn 2 * (qn E * (qn F * v 0))) (qn (2 * E * F) * v 0)
      generalize v 0 = y; pring

/-- `e^{σu − e^u} ≤ ((S+4)! + 6(j+1)²) (n+1)^{−2}` for `|u| ≥ n`, `1/(j+1) ≤ σ ≤ S`. -/
theorem gexp_two_sided {j S n : Nat} {σ u : R} (hδ : R.Le (R.ofQ (invSucc j)) σ) (hσ : R.Le σ (R.ofQ (qn S)))
    (hu : R.Le (R.ofQ (qn n)) (R.abs u)) :
    R.Le (R.exp (σ * u + -R.exp u)) (R.ofQ (qn (fact (S + 4) + 6 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have split := R.le_of_eqv (addq_c (fact (S + 4)) (6 * (j + 1) * (j + 1)) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n))
  have p1 := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg (fact (S + 4)))) hr
  have p2 := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg (6 * (j + 1) * (j + 1)))) hr
  refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
  · have hab := R.abs_of_nonposG hneg
    have hun : R.Le u (-R.ofQ (qn n)) := R.le_trans (R.le_of_eqv (R.eqv_symm (R.neg_neg_eqv u))) (R.neg_le_neg (R.le_trans hu (R.le_of_eqv hab)))
    have hδ0 : R.Le (R.ofQ 0) (σ + -R.ofQ (invSucc j)) := R.sub_nonneg hδ
    have hnu : R.Le (R.ofQ 0) (-u) := R.le_trans (R.le_of_eqv (R.eqv_symm R.neg_zero_eqv')) (R.neg_le_neg hneg)
    have hY : R.Le (σ * u + -R.exp u) (-R.ofQ (invSucc j * qn n)) := by
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_nonneg _))) ?_
      refine R.le_trans (R.le_of_eqv (RE.eqv [σ, u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.const 0)))
        (e2 := .add (.mul (.const (invSucc j)) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.const (invSucc j)))) (.neg (.var 1))))) fun v => by
          show Q.Eqv (v 0 * v 1 + -0) (invSucc j * v 1 + -((v 0 + -invSucc j) * -v 1))
          generalize v 0 = a; generalize v 1 = b; generalize invSucc j = i; pring)) ?_
      refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg j)) hun) (R.neg_le_neg (R.mul_nonneg hδ0 hnu)))
        (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (qn n)))) (.neg (.const 0))) (e2 := .neg (.const (invSucc j * qn n)))
        fun _ => by
          show Q.Eqv (invSucc j * -qn n + -0) (-(invSucc j * qn n))
          generalize invSucc j = i; generalize qn n = m; pring
    exact R.le_trans (R.exp_mono hY) (R.le_trans (exp_neg_lin_le j n) (R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (zero_add_r _)))
      (R.add_le_add p1 (R.le_refl _))) split))
  · have hun : R.Le (R.ofQ (qn n)) u := R.le_trans hu (R.le_of_eqv (R.abs_of_nonneg' hpos))
    have hb := rexp_right (p := 0) (Nat.zero_le 2) hσ hun
    refine R.le_trans (R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [σ, u, R.exp u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.mul (.add (.var 0) (.const (qn 0))) (.var 1)) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 * v 1 + -v 2) ((v 0 + qn 0) * v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring))) hb) ?_
    exact R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r _))) (R.add_le_add (R.le_refl _) p2)) split

theorem rexp_le_eB' {A : Nat} {y : R} (hy : R.Le y (R.ofQ (qn A))) : R.Le (R.exp y) (R.ofQ (qn (eB A))) :=
  R.le_trans (R.exp_mono hy) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))

/-- **Every translate `g_s(· + c)`, `0 ≤ c ≤ C`, decays on both sides.** -/
theorem gu_tdecay {j S Cn : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) {c : R} (hc0 : R.Le (R.ofQ 0) c)
    (hcC : R.Le c (R.ofQ (qn Cn))) : TDecay (fun u => gu s (u + c)) (gK j S Cn) := by
  intro n u hu
  have hσS := re_le_S hS
  have hX : R.Le (s.re * (u + c) + -R.exp (u + c)) (s.re * c + (s.re * u + -R.exp u)) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.exp_mono
      (show R.Le u (u + c) from R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r u))) (R.add_le_add (R.le_refl _) hc0))))) (R.le_of_eqv ?_)
    exact RE.eqv [s.re, u, c, R.exp u] (e1 := .add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.add (.mul (.var 0) (.var 1)) (.neg (.var 3)))) fun v => by
        show Q.Eqv (v 0 * (v 1 + v 2) + -v 3) (v 0 * v 2 + (v 0 * v 1 + -v 3))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; generalize v 3 = e; pring
  have hsc : R.Le (s.re * c) (R.ofQ (qn (S * Cn))) :=
    R.le_trans (rmul_le2 hσS hcC (R.ofQ_le (Q.ofNat_nonneg _)) hc0) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring))))
  have hE := gexp_two_sided hs hσS hu
  refine R.le_trans (gu_norm s _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_mono hX) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (rmul_le2 (rexp_le_eB' hsc) hE (R.ofQ_le (Q.ofNat_nonneg _))
      (R.exp_nonneg _))))) (R.le_of_eqv (mul3_c _ _ _)))

/-- **Local uniform continuity of `g_s(· + c)`**, `|c| ≤ C`. -/
theorem gu_locuc (s : C) {c : R} {Cn : Nat} (hc : R.Le (R.abs c) (R.ofQ (qn Cn))) :
    LocUC (fun u => gu s (u + c)) (fun A k => Lg (cxM s) (A + Cn) * (k + 1)) := by
  intro A k x y hx hy h
  have bx : R.Le (R.abs (x + c)) (R.ofQ (qn (A + Cn))) := R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hc) (R.le_of_eqv (qnR_add A Cn)))
  have by' : R.Le (R.abs (y + c)) (R.ofQ (qn (A + Cn))) := R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hy hc) (R.le_of_eqv (qnR_add A Cn)))
  have hc' : R.Le (R.abs ((x + c) + -(y + c))) (R.ofQ (invSucc (Lg (cxM s) (A + Cn) * (k + 1)))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, y, c] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 0 + v 2 + -(v 1 + v 2)) (v 0 + -v 1)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)) h
  have hc1 : R.Le (R.abs ((x + c) + -(y + c))) (R.ofQ (qn 1)) := R.le_trans hc' (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  exact R.le_trans (gu_lip (n1_le_cxM s) bx by' hc1) (small_mul hc')

/-- Uniform continuity of the reflected left window `x ↦ g_s(−(n+1) + clamp(1 − x))`. -/
theorem phiR_uc (s : C) (n : Nat) :
    UCI (fun x => gu s (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -x))) 1 (fun k => Lg (cxM s) (n + 1) * (k + 1)) := by
  intro k x y _ _ h
  have hc : R.Le (R.abs ((-R.ofQ (qn (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -x)) + -(-R.ofQ (qn (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -y))))
      (R.ofQ (invSucc (Lg (cxM s) (n + 1) * (k + 1)))) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [-R.ofQ (qn (n + 1)), R.clampQ 0 1 (R.ofQ 1 + -x), R.clampQ 0 1 (R.ofQ 1 + -y)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)))
      (R.le_trans (R.clampQ_lip _ _ _ _) (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
          (e1 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.const 1) (.neg (.var 1))))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
          fun v => by
            show Q.Eqv (1 + -v 0 + -(1 + -v 1)) (-(v 0 + -v 1))
            generalize v 0 = a; generalize v 1 = b; pring)) (R.abs_neg_eqv _)) h))
  have hc1 := R.le_trans hc (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (show Q.Le 1 (qn 1) by decide)))
  exact R.le_trans (gu_lip (n1_le_cxM s) (argL_abs n _) (argL_abs n _) hc1) (small_mul hc)

theorem gL_respects (s : C) (n : Nat) : ∀ x y, R.Eqv x y →
    Eqv (gu s (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 x)) (gu s (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 y)) :=
  fun _ _ h => gu_respects s (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 1 h))

/-- **A left piece is a reflected right piece**: `∫_{−n−1}^{−n} g_s = ∫_n^{n+1} g_s(−u) du`. -/
theorem gL_refl {s : C} {ω : Nat → Nat → Nat} (hU : LocUC (fun u => gu s u) ω) (n : Nat) :
    Eqv (hpiece (fun u => gu s (-u)) (locuc_neg hU) n) (gL s n) := by
  have h11 : Q.Le (Q.abs (1 - 1)) (qn 1) := by decide
  have h10 : Q.Le (Q.abs (1 - 0)) (qn 1) := by decide
  have r := intI_refl 1 (phi_uc s _ (argL_abs n)) (phiR_uc s n) (gL_respects s n) (by decide) q_abs0 q_abs1 h11 h10
  have en := intI_endpoints (phi_uc s _ (argL_abs n)) (phi_uc s _ (argL_abs n)) (gL_respects s n)
    (by decide : Q.Eqv (1 - 1) 0) (by decide : Q.Eqv (1 - 0) 1) h11 h10 q_abs0 q_abs1
  refine eqv_trans ?_ (eqv_trans r en)
  exact intI_congr_on (pc_uc (locuc_neg hU) (argR_abs n)) (phiR_uc s n) q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun x hx0 hx1 =>
    gu_respects s (R.eqv_trans (R.neg_respects (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1))) (R.eqv_trans (RE.eqv [R.ofQ x]
        (e1 := .neg (.add (.const (qn n)) (.var 0))) (e2 := .add (.neg (.const (qn (n + 1)))) (.add (.const 1) (.neg (.var 0)))) fun v => by
          show Q.Eqv (-(qn n + v 0)) (-qn (n + 1) + (1 + -v 0))
          generalize v 0 = a; pring)
      (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.clampQ_respects 0 1
        (RE.eqv [] (e1 := .add (.const 1) (.neg (.const x))) (e2 := .const (1 + -x)) fun _ => Q.eqv_refl' _))
        (R.eqv_trans (clamp_self (Q.sub_nonneg' hx1) (Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hx0)) (by decide : Q.Le (1 + -0) 1)))
          (RE.eqv [] (e1 := .const (1 + -x)) (e2 := .add (.const 1) (.neg (.const x))) fun _ => Q.eqv_refl' _)))))))

/-- **`Γ` is a line integral**: `Γ(s) = ∫_ℝ e^{su − e^u} du`. -/
theorem Gam_eq_LInt {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => gu s u) ω) (hD : TDecay (fun u => gu s u) K) : Eqv (Gam j S s hs hS) (LInt (fun u => gu s u) hU hD) :=
  add_respects (dLim_congr _ _ fun _ => intI_congr _ _ _ _ _ _ fun _ => eqv_refl _) (dLim_congr _ _ fun n => eqv_symm (gL_refl hU n))

theorem locuc_congr {f g : R → C} {ω : Nat → Nat → Nat} (h : ∀ u, Eqv (f u) (g u)) (hU : LocUC f ω) : LocUC g ω := fun A k x y hx hy hxy =>
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (h x)) (neg_respects (eqv_symm (h y))))) (hU A k x y hx hy hxy)

/-- **Constants factor out of line integrals.** -/
theorem LInt_cmul (c : C) {f : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : TDecay f K)
    (hU' : LocUC (fun u => c * f u) ω') (hD' : TDecay (fun u => c * f u) K') : Eqv (LInt (fun u => c * f u) hU' hD') (c * LInt f hU hD) := by
  have hUn : LocUC (fun u => c * f (-u)) ω' := fun A k x y hx hy h => locuc_neg hU' A k x y hx hy h
  have hDn : RDecay (fun u => c * f (-u)) K' := fun n u hu => rdecay_neg hD' n u hu
  have e1 := HInt_cmul c hU (rdecay_of hD) hU' (rdecay_of hD')
  have e2 := HInt_cmul c (locuc_neg hU) (rdecay_neg hD) hUn hDn
  unfold LInt
  exact eqv_trans (add_respects e1 (by exact e2)) (cadd_alg _ _ _)

theorem gu_shift_eqv (s : C) (L u : R) : Eqv (gu s (u + L)) (cexp (s * ofR L) * cexp (s * ofR u + -ofR (R.exp L * R.exp u))) :=
  eqv_trans (cexp_respects (eqv_trans (add_respects (mul_respects (eqv_refl s) (ofR_add u L))
    (neg_respects (ofR_respects' (R.eqv_trans (R.exp_add u L) (R.mul_comm _ _))))) (gshift_alg _ _ _ _))) (cexp_add _ _)

/-- **The scaling of `Γ`**: `e^{sL} ∫_ℝ e^{su − e^L e^u} du = Γ(s)` for `0 ≤ L ≤ 2^J`, i.e. `∫_ℝ e^{su − λ e^u} du = λ^{−s} Γ(s)` with
  `λ = e^L`. -/
theorem Gam_scale {j S J : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) {L : R} (hL0 : R.Le (R.ofQ 0) L)
    (hL1 : R.Le L (R.ofQ (qn (2 ^ J)))) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => cexp (s * ofR u + -ofR (R.exp L * R.exp u))) ω)
    (hD : TDecay (fun u => cexp (s * ofR u + -ofR (R.exp L * R.exp u))) K) :
    Eqv (cexp (s * ofR L) * LInt (fun u => cexp (s * ofR u + -ofR (R.exp L * R.exp u))) hU hD) (Gam j S s hs hS) := by
  have hLa : R.Le (R.abs L) (R.ofQ (qn (2 ^ J))) := R.le_of_eqv_of_le (R.abs_of_nonneg' hL0) hL1
  have z0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn 0)) := R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le (Q.ofNat_nonneg 0))
  have e0 : ∀ u, Eqv (gu s (u + R.ofQ 0)) (gu s u) := fun u => gu_respects s (add_zero_r u)
  have hU0 := locuc_congr e0 (gu_locuc s z0)
  have hD0 := decay_congr e0 (gu_tdecay (Cn := 0) hs hS (R.le_refl _) (R.ofQ_le (Q.ofNat_nonneg 0)))
  have hUF := gu_locuc s hLa
  have hDF := gu_tdecay hs hS hL0 hL1
  have eS := LInt_shift_pow J hU0 hD0 (fun c hc0 hc1 => gu_tdecay hs hS hc0 hc1) hL0 hL1 hUF hDF
  have hUc := locuc_congr (gu_shift_eqv s L) hUF
  have hDc := decay_congr (gu_shift_eqv s L) hDF
  have eC := LInt_congr hUF hDF hUc hDc (gu_shift_eqv s L)
  have eM := LInt_cmul (cexp (s * ofR L)) hU hD hUc hDc
  exact eqv_trans (eqv_symm eM) (eqv_trans (eqv_symm eC) (eqv_trans eS (eqv_symm (Gam_eq_LInt hs hS hU0 hD0))))

end C

end TDLean.PureReal
