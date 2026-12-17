/-
  TDLean.Constructive.CxFE4 -- **`Λ₀` is holomorphic**: the half-line Mellin integral
  `I(w) = ∫_0^∞ e^{wu⁺}ψ(e^{u⁺}) du` is differentiable on every disk, with
  `I'(w) = ∫_0^∞ u e^{wu}ψ(e^u) du`, by term-by-term differentiation of its unit pieces; hence
  `Λ₀(w) = I(w) + I(1/2 − w)` is entire.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFE3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem fe4_sh_alg (v h : Cx) (u : R) : Eqv ((v + h) * ofR u) (h * ofR u + v * ofR u) :=
  ⟨RE.eqv [v.re, v.im, h.re, h.im, u]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3)) (.const 0)))))
      (e2 := (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.const 0)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.const 0)))))) fun v => by qringc,
    RE.eqv [v.re, v.im, h.re, h.im, u]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.const 0)) (.mul (.add (.var 1) (.var 3)) (.var 4))))
      (e2 := (.add (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 4))) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))) fun v => by qringc⟩

theorem fe4_rem_alg (E X h : Cx) (u : R) :
    Eqv (E * X + -X + -((ofR u * X) * h)) (X * (E + -(ofR (R.ofQ 1) + h * ofR u))) :=
  ⟨RE.eqv [E.re, E.im, X.re, X.im, h.re, h.im, u]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 2))) (.neg (.add (.mul (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 6) (.var 3)) (.mul (.const 0) (.var 2))) (.var 5)))))))
      (e2 := (.add (.mul (.var 2) (.add (.var 0) (.neg (.add (.const 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.const 0)))))))) (.neg (.mul (.var 3) (.add (.var 1) (.neg (.add (.const 0) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 6)))))))))) fun v => by qringc,
    RE.eqv [E.re, E.im, X.re, X.im, h.re, h.im, u]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 3))) (.neg (.add (.mul (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 6) (.var 3)) (.mul (.const 0) (.var 2))) (.var 4))))))
      (e2 := (.add (.mul (.var 2) (.add (.var 1) (.neg (.add (.const 0) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 6))))))) (.mul (.var 3) (.add (.var 0) (.neg (.add (.const 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.const 0)))))))))) fun v => by qringc⟩

theorem fe4_rr_alg (c u : R) : Eqv (ofR c * ofR u) (ofR (c * u)) :=
  ⟨RE.eqv [c, u]
      (e1 := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := (.mul (.var 0) (.var 1))) fun v => by qringc,
    RE.eqv [c, u]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))))
      (e2 := (.const 0)) fun v => by qringc⟩

/-- `G_v(u)` does not depend on the bound used to build it. -/
theorem Gv_congr {v v' : Cx} (e : Eqv v v') {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) : Eqv (Gv v hS u) (Gv v' hS' u) :=
  dLim_congr _ _ fun m => thT_respects_w e m _

/-- **`G_{v+h}(u) = e^{hu} G_v(u)`** for `u ≥ 0`. -/
theorem Gv_shift {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Gv (v + h) hS' u) (exp (h * ofR u) * Gv v hS u) := by
  have hq := qt_dbound (R.abs_le_bound1 u)
  refine eqv_trans (Gv_eqv _ hS' hu hq) (eqv_trans (mul_respects (eqv_trans (exp_respects
    (fe4_sh_alg v h u)) (exp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (Gv_eqv v hS hu hq)))))

theorem norm_exp_real (t : R) : R.Eqv (norm (exp (ofR t))) (R.exp t) :=
  R.eqv_trans (norm_respects (exp_ofR t)) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))

theorem norm_ofQ_le (c : Nat) : R.Le (norm (ofR (R.ofQ (mq c)))) (R.ofQ (mq c)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

/-- `e^{cu} ‖G_v(u)‖ = ‖G_{v+c}(u)‖` for `u ≥ 0`. -/
theorem Gv_weight {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (c : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (mq c) * u) * norm (Gv v hS u))
      (norm (Gv (v + ofR (R.ofQ (mq c))) (bd_add hS (norm_ofQ_le c)) u)) :=
  R.eqv_symm (R.eqv_trans (norm_respects (Gv_shift hS _ hu)) (R.eqv_trans (norm_respects
    (mul_respects (exp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (norm_respects
      (mul_respects (exp_ofR _) (eqv_refl _))) (R.eqv_trans (norm_ofR_mul _ _)
        (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `G_{v+c}` for `‖v‖ ≤ S`. -/
abbrev gvK (S c : Nat) : Nat := thKR (S + c) * (0 + 2)

theorem Gv_wdecay {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (c : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq c) * u) * norm (Gv v hS u)) (R.ofQ (mq (gvK S c)) * r2 n) :=
  R.le_of_eqv_of_le (Gv_weight hS c (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu))
    (Gv_rdecay _ _ n u hu)

theorem exp_mq1 (u : R) : R.Eqv (R.exp (R.ofQ (mq 1) * u)) (R.exp u) :=
  R.exp_respects (RE.eqv [u] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qringc)

theorem exp_mq2 (u : R) : R.Eqv (R.exp (R.ofQ (mq 2) * u)) (R.exp u * R.exp u) :=
  R.eqv_trans (R.exp_respects (RE.eqv [u] (e1 := .mul (.const (mq 2)) (.var 0))
    (e2 := .add (.var 0) (.var 0)) fun v => by qringc)) (R.exp_add _ _)

/-- **The derivative integrand**: `‖u G_v(u)‖ ≤ K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem Gv_d_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * Gv v hS u)) (R.ofQ (mq (gvK S 1)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hue : R.Le u (R.exp u) := R.le_exp_self hu0
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans hue (R.le_of_eqv (R.eqv_symm (exp_mq1 u)))))
    (norm_nonneg _)) (Gv_wdecay hS 1 hu))

theorem rem_real {a u E X : R} (haa : R.Le (R.ofQ 0) (a * a)) (hX : R.Le (R.ofQ 0) X)
    (hUU : R.Le (u * u) (R.ofQ (mq 2) * E)) (hE : R.Le (R.ofQ 0) E) :
    R.Le (X * (a * u * (a * u) * E)) (a * a * R.ofQ (mq 2) * (E * E * X)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [X, a, u, E]
    (e1 := .mul (.var 0) (.mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 0)))
    fun v => by qring)) (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' haa hUU)
      (R.mul_nonneg hE hX)) (R.le_of_eqv (RE.eqv [a, E, X]
        (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.const (mq 2)) (.var 1))) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
        fun v => by qring)))

/-- **The second-order remainder**, pointwise. -/
theorem Gv_rem {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (Gv (v + h) hS' u + -Gv v hS u + -((ofR u * Gv v hS u) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * gvK S 2))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hX := norm_nonneg (Gv v hS u)
  have hw : R.Le (norm (h * ofR u)) (norm h * u) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' ha0 (R.le_of_eqv (R.eqv_trans (norm_ofR u)
      (R.abs_of_nonneg hu0))))
  have hw0 := norm_nonneg (h * ofR u)
  have hu1 : R.Le (norm h * u) u := R.le_trans (R.mul_le_mul_nonneg hh hu0) (R.le_of_eqv
    (RE.eqv [u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
  have hr : R.Le (norm (exp (h * ofR u) + -(ofR (R.ofQ 1) + h * ofR u)))
      (norm h * u * (norm h * u) * R.exp u) :=
    R.le_trans (exp_rem_sharp _) (rmul_le2 (rmul_le2 hw hw (R.le_trans hw0 hw) hw0)
      (R.exp_mono (R.le_trans hw hu1)) (R.mul_nonneg (R.le_trans hw0 hw) (R.le_trans hw0 hw))
      (R.exp_nonneg _))
  have hUU : R.Le (u * u) (R.ofQ (mq 2) * R.exp u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by qringc))
      (pw_le_fact_exp hu0 2)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Gv_shift hS hS' hu0)
    (eqv_refl _)) (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (norm (Gv v hS u) * (norm h * u * (norm h * u) * R.exp u))
      (norm h * norm h * R.ofQ (mq 2) * (R.exp (R.ofQ (mq 2) * u) * norm (Gv v hS u))) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  refine R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (Gv_wdecay hS 2 hu)) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, r2 n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq (gvK S 2))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * gvK S 2)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize gvK S 2 = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## The unit pieces -/

/-- `G_v` with the canonical bound `‖v‖ ≤ cxM v`. -/
abbrev GV (v : Cx) (u : R) : Cx := Gv v (norm_le_cxM v) u

theorem GV_bd0 (v : Cx) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (GV v u)) (R.ofQ (mq (gvK (cxM v) 0))) :=
  R.le_trans (Gv_rdecay v (norm_le_cxM v) 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv []
      (e1 := .mul (.const (mq (thKR (cxM v) * (0 + 2)))) (.const 1))
      (e2 := .const (mq (gvK (cxM v) 0))) fun v => by qringc)))

theorem argR_nonneg (n : Nat) (τ : R) : R.Le (R.ofQ 0) (R.ofQ (mq n) + R.clampQ 0 1 τ) :=
  R.le_trans (R.ofQ_le (ofInt_nonneg n)) (argR_ge n τ)

theorem ofR_arg_bd (n : Nat) (t : R) :
    R.Le (norm (ofR (R.ofQ (mq n) + R.clampQ 0 1 t))) (R.ofQ (mq (n + 1))) :=
  R.le_of_eqv_of_le (norm_ofR _) (argR_abs n t)

/-- `∫_n^{n+1} G_v`. -/
def gP (v : Cx) (n : Nat) : Cx := hpiece (GV v) (Gv_locuc v (norm_le_cxM v)) n

/-- `∫_n^{n+1} u G_v(u) du`. -/
def gPd (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * GV v (R.ofQ (mq n) + R.clampQ 0 1 τ))
    (uc_mul (ofR_uc _) (pc_uc (Gv_locuc v (norm_le_cxM v)) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => GV_bd0 v _ (argR_nonneg n t))) q_abs0 q_abs1

theorem gP_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => gP v n) (2 * gvK S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (gvK S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (norm (gP v n)) _
  unfold gP hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (Gv_congr (eqv_refl v) _ hv _)) (Gv_rdecay v hv n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem gPd_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => gPd v n) (2 * gvK S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (gvK S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (Gv_congr (eqv_refl v) _ hv _)))
    (Gv_d_bd hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

/-- `‖∫ (a₁ − a₀ − d h)‖ ≤ 2C` from the pointwise bound `C`. -/
theorem piece_rem_g {a1 a0 d : R → Cx} {ω1 ω2 ω3 : Nat → Nat} (u1 : UCI a1 1 ω1) (u2 : UCI a0 1 ω2)
    (u3 : UCI d 1 ω3) (h : Cx) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hpt : ∀ τ, R.Le (norm (a1 τ + -a0 τ + -(d τ * h))) C) :
    R.Le (norm (intI a1 u1 q_abs0 q_abs1 + -intI a0 u2 q_abs0 q_abs1 +
      -(intI d u3 q_abs0 q_abs1 * h))) (R.ofQ (mq 2) * C) := by
  have n2 := uci_neg u2
  have c3 := uci_cmul h u3
  have n3 := uci_neg c3
  have A12 := uci_add u1 n2
  have T := uci_add A12 n3
  have e1 := intI_add A12 n3 T q_abs0 q_abs1
  have e2 := intI_add u1 n2 A12 q_abs0 q_abs1
  have e3 := intI_neg u2 n2 q_abs0 q_abs1
  have e4 := intI_neg c3 n3 q_abs0 q_abs1
  have e5 := intI_cmul h u3 c3 q_abs0 q_abs1
  have hb := intI_bound_R T q_abs0 q_abs1 hC fun τ _ =>
    R.le_of_eqv_of_le (norm_respects (eqv_symm (rem3_alg _ _ _ _))) (hpt τ)
  refine R.le_of_eqv_of_le (norm_respects (rem3_alg _ _ _ _)) ?_
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2
    (add_respects (eqv_refl _) e3)) (eqv_trans e4 (neg_respects e5)))))) ?_
  exact R.le_trans hb (R.le_of_eqv (R.eqv_trans (q10_eqv _) (R.eqv_refl _)))

theorem gP_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (gP (s + h) n + -gP s n + -(gPd s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * gvK S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * gvK S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold gP gPd hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Gv_congr (eqv_refl _) _ hsh _)
    (neg_respects (Gv_congr (eqv_refl _) _ hs _))) (neg_respects (mul_respects (mul_respects
      (eqv_refl _) (Gv_congr (eqv_refl _) _ hs _)) (eqv_refl _))))) ?_
  exact Gv_rem hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I`. -/
abbrev Iω (S k : Nat) : Nat := 2 * (2 * gvK S 2) * (0 + 2) * (k + 1) + 0

/-- **`I(v) = ∫_0^∞ G_v` is differentiable** on `‖v‖ ≤ S`. -/
theorem I_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => gP v n) (fun _ hv => gP_bound hv) v hv)
      (fun v hv => sF' (fun n v => gPd v n) (fun _ hv => gPd_bound hv) v hv) (Iω S) :=
  series_hasDeriv (D := Ball S) (fun n v => gP v n) (fun n v => gPd v n)
    (fun _ hv => gP_bound hv) (fun _ hv => gPd_bound hv) (gP_rem S)

/-! ## `I` and `Λ₀` are holomorphic -/

/-- **`I(v) = ∫_0^∞ e^{vu⁺}ψ(e^{u⁺}) du`**. -/
def Iw (v : Cx) : Cx := HInt (GV v) (Gv_locuc v (norm_le_cxM v)) (Gv_rdecay v (norm_le_cxM v))

/-- **`I'(v) = ∫_0^∞ u e^{vu}ψ(e^u) du`**. -/
def Iw' (v : Cx) : Cx := dLim (fun n => gPd v n) (gPd_bound (norm_le_cxM v))

theorem Iw_respects {v v' : Cx} (e : Eqv v v') : Eqv (Iw v) (Iw v') :=
  HInt_congr _ _ _ _ fun u => Gv_congr e _ _ u

theorem Iw_hasDeriv (S : Nat) : HasDerivOnD (Ball S) (fun v _ => Iw v) (fun v _ => Iw' v) (Iω S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (I_hasDeriv S) fun v hv => dLim_congr _ _ fun n => eqv_refl _)
    fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IB (S : Nat) : Nat := 2 * gvK S 0 * (0 + 2) + 2
abbrev IB' (S : Nat) : Nat := 2 * gvK S 1 * (0 + 2) + 2

theorem Iw_bd {S : Nat} {v : Cx} (hv : Ball S v) : R.Le (norm (Iw v)) (R.ofQ (mq (IB S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (gP_bound hv) fun n => eqv_refl _)) (dLim_bd _)

theorem Iw'_bd {S : Nat} {v : Cx} (hv : Ball S v) : R.Le (norm (Iw' v)) (R.ofQ (mq (IB' S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (gPd_bound hv) fun n => eqv_refl _)) (dLim_bd _)

/-- **`I` is holomorphic on every disk.** -/
theorem Iw_holo (S : Nat) : HoloOn (Ball S) (fun v _ => Iw v) :=
  ⟨_, _, _, _, Iw_hasDeriv S, fun _ hv => Iw_bd hv, fun _ hv => Iw'_bd hv⟩

theorem hfz_alg (z : Cx) : Eqv (-((z + -hf) * ofR (R.ofQ 1))) (hf + -z) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .neg (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.const 1))
      (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.const 0)))))
      (e2 := .add (.const (invSucc 1)) (.neg (.var 0))) fun v => by qrh,
   RE.eqv [z.re, z.im] (e1 := .neg (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.const 0))
      (.mul (.add (.var 1) (.neg (.const 0))) (.const 1))))
      (e2 := .add (.const 0) (.neg (.var 1))) fun v => by qrh⟩

theorem reflD (S : Nat) :
    HasDerivOnD (Ball S) (fun z _ => hf + -z) (fun _ _ => -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (fun _ => 0) :=
  hasDerivOnD_congr (affcD (-hf) (ofR (R.ofQ 1))) fun z _ => hfz_alg z

theorem norm_m11 : R.Le (norm (-(ofR (R.ofQ 1) * ofR (R.ofQ 1)))) (R.ofQ (mq 1)) :=
  bd_neg (R.le_of_eqv_of_le (norm_respects (mul_one_eqv _)) (R.le_of_eqv_of_le (norm_ofR _)
    (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const 1)) (e2 := .const (mq 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))))

/-- **`v ↦ I(1/2 − v)` is holomorphic on every disk.** -/
theorem Iw_refl_holo (S : Nat) : HoloOn (Ball S) (fun v _ => Iw (hf + -v)) := by
  have h := compD (D := Ball S) (E := Ball (1 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (Iw_hasDeriv (1 + S))
    (fun e => Iw_respects e) (reflD S) (fun z hz => norm_hfw hz) (B := IB' (1 + S) + 1)
    (fun z hz => R.le_mq_up (Iw'_bd (norm_hfw hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, _, IB (1 + S), (IB' (1 + S) + 1) * (IB' (1 + S) + 1), h,
    fun z hz => Iw_bd (norm_hfw hz),
    fun z hz => bd_mul (R.le_mq_up (Iw'_bd (norm_hfw hz)) (Nat.le_succ _))
      (R.le_mq_up norm_m11 (by omega))⟩

theorem Lam0_eq {S : Nat} {w : Cx} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (Lam0 w hS) (Iw w + Iw (hf + -w)) :=
  add_respects (HInt_congr _ _ _ _ fun u => Gv_congr (eqv_refl _) _ _ u)
    (HInt_congr _ _ _ _ fun u => Gv_congr (eqv_refl _) _ _ u)

/-- **`Λ₀` is entire**: holomorphic on every disk `‖w‖ ≤ S`. -/
theorem Lam0_holo (S : Nat) : HoloOn (Ball S) (fun w hw => Lam0 w hw) :=
  holo_congr (holo_add (Iw_holo S) (Iw_refl_holo S)) fun w hw => eqv_symm (Lam0_eq hw)

end Cx

end TDLean.Constructive
