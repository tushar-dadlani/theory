/-
  TDLean.PureReal.CFE4 -- **H77: `Λ₀` is entire, with no axioms at all** (the parts of `TDLean.Constructive.CxFE4` the RH
  chain uses): the half-line Mellin integral `I(w) = ∫_0^∞ e^{wu⁺}ψ(e^{u⁺}) du` (`C.Iw`) is differentiable on every disk
  `n1 w ≤ S`, with `I'(w) = ∫_0^∞ u e^{wu}ψ(e^u) du` (`C.Iw'`), by term-by-term differentiation of its unit pieces
  (`C.I_hasDeriv`, from `G_{v+h}(u) = e^{hu}G_v(u)` (`C.Gv_shift`) and the sharp second-order remainder of `exp`); hence
  `I` is holomorphic (`C.Iw_holo`), so is `w ↦ I(1/2 − w)` (`C.Iw_refl_holo`), and **`Λ₀(w) = I(w) + I(1/2 − w)` is
  holomorphic on every disk** (`C.Lam0_holo`).

  Guards: `TDLean/Audit/PureRealWave117.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFE3

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def fe4sh_bL : CE := (.mul (.add (.var 0) (.var 1)) (.var 2))
def fe4sh_bR : CE := (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 2)))

theorem fe4sh_b (v h U : C) : Eqv ((v + h) * U) ((h * U) + (v * U)) := by
  have e : Eqv (fe4sh_bL.toC [v, h, U]) (fe4sh_bR.toC [v, h, U]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fe4rem_bL : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.var 1))) (.neg (.mul (.mul (.var 3) (.var 1)) (.var 2))))
def fe4rem_bR : CE := (.mul (.var 1) (.add (.var 0) (.neg (.add (.ofQ 1) (.mul (.var 2) (.var 3))))))

theorem fe4rem_b (E X h U : C) : Eqv (((E * X) + (-X)) + (-(((U * X) * h)))) (X * (E + (-(((ofR (R.ofQ 1)) + (h * U)))))) := by
  have e : Eqv (fe4rem_bL.toC [E, X, h, U]) (fe4rem_bR.toC [E, X, h, U]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def hfz_bL : CE := (.neg (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.ofQ 1)))
def hfz_bR : CE := (.add (.ofQ (invSucc 1)) (.neg (.var 0)))

theorem hfz_b (z : C) : Eqv (-(((z + (-(ofR (R.ofQ (invSucc 1))))) * (ofR (R.ofQ 1))))) ((ofR (R.ofQ (invSucc 1))) + (-z)) := by
  have e : Eqv (hfz_bL.toC [z]) (hfz_bR.toC [z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem fe4_sh_alg (v h : C) (u : R) : Eqv ((v + h) * ofR u) (h * ofR u + v * ofR u) := fe4sh_b _ _ _

theorem fe4_rem_alg (E X h : C) (u : R) :
    Eqv (E * X + -X + -((ofR u * X) * h)) (X * (E + -(ofR (R.ofQ 1) + h * ofR u))) := fe4rem_b _ _ _ _

theorem fe4_rr_alg (c u : R) : Eqv (ofR c * ofR u) (ofR (c * u)) := ofR_mul c u

/-- `G_v(u)` does not depend on the bound used to build it. -/
theorem Gv_congr {v v' : C} (e : Eqv v v') {S S' : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hS' : R.Le (n1 v') (R.ofQ (qn S'))) (u : R) : Eqv (Gv v hS u) (Gv v' hS' u) :=
  dLim_congr _ _ fun m => thT_respects_w e m _

/-- **`G_{v+h}(u) = e^{hu} G_v(u)`** for `u ≥ 0`. -/
theorem Gv_shift {v h : C} {S S' : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hS' : R.Le (n1 (v + h)) (R.ofQ (qn S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Gv (v + h) hS' u) (cexp (h * ofR u) * Gv v hS u) := by
  have hq := qt_dbound (R.abs_le_bound1P u)
  refine eqv_trans (Gv_eqv _ hS' hu hq) (eqv_trans (mul_respects (eqv_trans (cexp_respects
    (fe4_sh_alg v h u)) (cexp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (Gv_eqv v hS hu hq)))))

theorem norm_ofQ_le (c : Nat) : R.Le (n1 (ofR (R.ofQ (qn c)))) (R.ofQ (qn c)) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))))

/-- `e^{cu} n1 (G_v(u)) = n1 (G_{v+c}(u))` for `u ≥ 0`. -/
theorem Gv_weight {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) (c : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (qn c) * u) * n1 (Gv v hS u))
      (n1 (Gv (v + ofR (R.ofQ (qn c))) (bd_add hS (norm_ofQ_le c)) u)) :=
  R.eqv_symm (R.eqv_trans (n1_respects (Gv_shift hS _ hu)) (R.eqv_trans (n1_respects
    (mul_respects (cexp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (n1_respects
      (mul_respects (cexp_ofR _) (eqv_refl _))) (R.eqv_trans (n1_ofR_mul_eqv _ _)
        (R.mul_respects (R.abs_of_nonneg' (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `G_{v+c}` for `n1 v ≤ S`. -/
abbrev gvK (S c : Nat) : Nat := thKR (S + c) * (0 + 2)

theorem Gv_wdecay {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) (c : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (R.exp (R.ofQ (qn c) * u) * n1 (Gv v hS u)) (R.ofQ (qn (gvK S c)) * r2 n) :=
  R.le_of_eqv_of_le (Gv_weight hS c (R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu))
    (Gv_rdecay _ _ n u hu)

theorem exp_mq1 (u : R) : R.Eqv (R.exp (R.ofQ (qn 1) * u)) (R.exp u) :=
  R.exp_respects (RE.eqv [u] (e1 := .mul (.const (qn 1)) (.var 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (qn 1 * v 0) (v 0)
    generalize v 0 = x; pring)

theorem exp_mq2 (u : R) : R.Eqv (R.exp (R.ofQ (qn 2) * u)) (R.exp u * R.exp u) :=
  R.eqv_trans (R.exp_respects (RE.eqv [u] (e1 := .mul (.const (qn 2)) (.var 0))
    (e2 := .add (.var 0) (.var 0)) fun v => by
      show Q.Eqv (qn 2 * v 0) (v 0 + v 0)
      generalize v 0 = x; pring)) (R.exp_add _ _)

/-- **The derivative integrand**: `n1 (u G_v(u)) ≤ K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem Gv_d_bd {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (n1 (ofR u * Gv v hS u)) (R.ofQ (qn (gvK S 1)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have hue : R.Le u (R.exp u) := R.le_exp_self hu0
  refine R.le_of_eqv_of_le (n1_ofR_mul_eqv _ _) (R.le_trans (R.mul_le_mul_right_r (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg' hu0)) (R.le_trans hue (R.le_of_eqv (R.eqv_symm (exp_mq1 u)))))
    (n1_nonneg _)) (Gv_wdecay hS 1 hu))

theorem rem_real {a u E X : R} (haa : R.Le (R.ofQ 0) (a * a)) (hX : R.Le (R.ofQ 0) X)
    (hUU : R.Le (u * u) (R.ofQ (qn 2) * E)) (hE : R.Le (R.ofQ 0) E) :
    R.Le (X * (a * u * (a * u) * E)) (a * a * R.ofQ (qn 2) * (E * E * X)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [X, a, u, E]
    (e1 := .mul (.var 0) (.mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 0)))
    fun v => by
      show Q.Eqv (v 0 * (v 1 * v 2 * (v 1 * v 2) * v 3)) (v 1 * v 1 * (v 2 * v 2) * (v 3 * v 0))
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; generalize v 3 = w; pring))
    (R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left' haa hUU)
      (R.mul_nonneg hE hX)) (R.le_of_eqv (RE.eqv [a, E, X]
        (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.const (qn 2)) (.var 1))) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn 2))) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
        fun v => by
          show Q.Eqv (v 0 * v 0 * (qn 2 * v 1) * (v 1 * v 2)) (v 0 * v 0 * qn 2 * (v 1 * v 1 * v 2))
          generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring)))

theorem rem_c (K : Nat) (a b : R) :
    R.Eqv (a * a * R.ofQ (qn 2) * (R.ofQ (qn K) * b)) (a * a * R.ofQ (qn (2 * K)) * b) :=
  RE.eqv [a, b]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn 2))) (.mul (.const (qn K)) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn (2 * K)))) (.var 1)) fun v => by
      show Q.Eqv (v 0 * v 0 * qn 2 * (qn K * v 1)) (v 0 * v 0 * qn (2 * K) * v 1)
      generalize v 0 = x; generalize v 1 = y; pring

theorem one_mul_fe4 (u : R) : R.Eqv (R.ofQ 1 * u) u :=
  RE.eqv [u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (1 * v 0) (v 0)
    generalize v 0 = x; pring

/-- **The second-order remainder**, pointwise. -/
theorem Gv_rem {v h : C} {S S' : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hS' : R.Le (n1 (v + h)) (R.ofQ (qn S'))) (hh : R.Le (n1 h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (n1 (Gv (v + h) hS' u + -Gv v hS u + -((ofR u * Gv v hS u) * h)))
      ((n1 h * n1 h * R.ofQ (qn (2 * gvK S 2))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have ha0 := n1_nonneg h
  have haa := R.sq_nonneg (n1 h)
  have hX := n1_nonneg (Gv v hS u)
  have hw : R.Le (n1 (h * ofR u)) (n1 h * u) := n1_mul_ofR_le h hu0
  have hw0 := n1_nonneg (h * ofR u)
  have hu1 : R.Le (n1 h * u) u := R.le_trans (R.mul_le_mul_right_r hh hu0) (R.le_of_eqv (one_mul_fe4 u))
  have hr : R.Le (n1 (cexp (h * ofR u) + -(ofR (R.ofQ 1) + h * ofR u)))
      (n1 h * u * (n1 h * u) * R.exp u) :=
    R.le_trans (exp_rem_sharp _) (rmul_le2 (rmul_le2 hw hw (R.le_trans hw0 hw) hw0)
      (R.exp_mono (R.le_trans hw hu1)) (R.mul_nonneg (R.le_trans hw0 hw) (R.le_trans hw0 hw))
      (R.exp_nonneg _))
  have hUU : R.Le (u * u) (R.ofQ (qn 2) * R.exp u) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_symm (one_mul_fe4 u)) (R.eqv_refl u)))
      (pw_le_fact_exp hu0 2)
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (Gv_shift hS hS' hu0)
    (eqv_refl _)) (eqv_refl _))) (R.le_of_eqv_of_le (n1_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (n1 (Gv v hS u) * (n1 h * u * (n1 h * u) * R.exp u))
      (n1 h * n1 h * R.ofQ (qn 2) * (R.exp (R.ofQ (qn 2) * u) * n1 (Gv v hS u))) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  exact R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (Q.ofNat_nonneg _)))
    (Gv_wdecay hS 2 hu)) (R.le_of_eqv (rem_c _ _ _)))

/-! ## The unit pieces -/

/-- `G_v` with the canonical bound `n1 v ≤ cxM v`. -/
abbrev GV (v : C) (u : R) : C := Gv v (n1_le_cxM v) u

theorem qK1 (K : Nat) : R.Eqv (R.ofQ (qn K) * R.ofQ 1) (R.ofQ (qn K)) :=
  RE.eqv [] (e1 := .mul (.const (qn K)) (.const 1)) (e2 := .const (qn K)) fun _ => by
    show Q.Eqv (qn K * 1) (qn K)
    generalize qn K = x; pring

theorem GV_bd0 (v : C) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (n1 (GV v u)) (R.ofQ (qn (gvK (cxM v) 0))) :=
  R.le_trans (Gv_rdecay v (n1_le_cxM v) 0 u (R.le_trans (R.ofQ_le (Q.ofNat_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (qK1 _)))

theorem argR_nonneg (n : Nat) (τ : R) : R.Le (R.ofQ 0) (R.ofQ (qn n) + R.clampQ 0 1 τ) :=
  R.le_trans (R.ofQ_le (Q.ofNat_nonneg n)) (argR_ge n τ)

theorem ofR_arg_bd (n : Nat) (t : R) :
    R.Le (n1 (ofR (R.ofQ (qn n) + R.clampQ 0 1 t))) (R.ofQ (qn (n + 1))) :=
  R.le_of_eqv_of_le (n1_ofR _) (argR_abs n t)

/-- `∫_n^{n+1} G_v`. -/
def gP (v : C) (n : Nat) : C := hpiece (GV v) (Gv_locuc v (n1_le_cxM v)) n

/-- `∫_n^{n+1} u G_v(u) du`. -/
def gPd (v : C) (n : Nat) : C :=
  intI (fun τ => ofR (R.ofQ (qn n) + R.clampQ 0 1 τ) * GV v (R.ofQ (qn n) + R.clampQ 0 1 τ))
    (uc_mul (ofR_uc _) (pc_uc (Gv_locuc v (n1_le_cxM v)) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => GV_bd0 v _ (argR_nonneg n t))) q_abs0 q_abs1

theorem gP_bound {S : Nat} {v : C} (hv : R.Le (n1 v) (R.ofQ (qn S))) :
    DBound (fun n => gP v n) (2 * gvK S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn (gvK S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (n1 (gP v n)) _
  unfold gP hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (n1_respects (Gv_congr (eqv_refl v) _ hv _)) (Gv_rdecay v hv n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem gPd_bound {S : Nat} {v : C} (hv : R.Le (n1 v) (R.ofQ (qn S))) :
    DBound (fun n => gPd v n) (2 * gvK S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn (gvK S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (n1_respects (mul_respects (eqv_refl _) (Gv_congr (eqv_refl v) _ hv _)))
    (Gv_d_bd hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

/-- `n1 (∫ (a₁ − a₀ − d h)) ≤ 2C` from the pointwise bound `C`. -/
theorem piece_rem_g {a1 a0 d : R → C} {ω1 ω2 ω3 : Nat → Nat} (u1 : UCI a1 1 ω1) (u2 : UCI a0 1 ω2)
    (u3 : UCI d 1 ω3) (h : C) {Cr : R} (hC : R.Le (R.ofQ 0) Cr)
    (hpt : ∀ τ, R.Le (n1 (a1 τ + -a0 τ + -(d τ * h))) Cr) :
    R.Le (n1 (intI a1 u1 q_abs0 q_abs1 + -intI a0 u2 q_abs0 q_abs1 +
      -(intI d u3 q_abs0 q_abs1 * h))) (R.ofQ (qn 2) * Cr) := by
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
    R.le_of_eqv_of_le (n1_respects (eqv_symm (rem3_alg _ _ _ _))) (hpt τ)
  refine R.le_of_eqv_of_le (n1_respects (rem3_alg _ _ _ _)) ?_
  refine R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2
    (add_respects (eqv_refl _) e3)) (eqv_trans e4 (neg_respects e5)))))) ?_
  exact R.le_trans hb (R.le_of_eqv (R.eqv_trans (q10_eqv _) (R.eqv_refl _)))

theorem gP_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (n1 h) (R.ofQ (invSucc 0)) →
    R.Le (n1 (gP (s + h) n + -gP s n + -(gPd s n * h)))
      ((n1 h * n1 h * R.ofQ (qn (2 * (2 * gvK S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((n1 h * n1 h * R.ofQ (qn (2 * gvK S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.sq_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (n1 h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (Q.invSucc_le_one 0))
  unfold gP gPd hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (Gv_congr (eqv_refl _) _ hsh _)
    (neg_respects (Gv_congr (eqv_refl _) _ hs _))) (neg_respects (mul_respects (mul_respects
      (eqv_refl _) (Gv_congr (eqv_refl _) _ hs _)) (eqv_refl _))))) ?_
  exact Gv_rem hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I`. -/
abbrev Iω (S k : Nat) : Nat := 2 * (2 * gvK S 2) * (0 + 2) * (k + 1) + 0

/-- **`I(v) = ∫_0^∞ G_v` is differentiable** on `n1 v ≤ S`. -/
theorem I_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => gP v n) (fun _ hv => gP_bound hv) v hv)
      (fun v hv => sF' (fun n v => gPd v n) (fun _ hv => gPd_bound hv) v hv) (Iω S) :=
  series_hasDeriv (D := Ball S) (fun n v => gP v n) (fun n v => gPd v n)
    (fun _ hv => gP_bound hv) (fun _ hv => gPd_bound hv) (gP_rem S)

/-! ## `I` and `Λ₀` are holomorphic -/

/-- **`I(v) = ∫_0^∞ e^{vu⁺}ψ(e^{u⁺}) du`**. -/
def Iw (v : C) : C := HInt (GV v) (Gv_locuc v (n1_le_cxM v)) (Gv_rdecay v (n1_le_cxM v))

/-- **`I'(v) = ∫_0^∞ u e^{vu}ψ(e^u) du`**. -/
def Iw' (v : C) : C := dLim (fun n => gPd v n) (gPd_bound (n1_le_cxM v))

theorem Iw_respects {v v' : C} (e : Eqv v v') : Eqv (Iw v) (Iw v') :=
  HInt_congr _ _ _ _ fun u => Gv_congr e _ _ u

theorem Iw_hasDeriv (S : Nat) : HasDerivOnD (Ball S) (fun v _ => Iw v) (fun v _ => Iw' v) (Iω S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (I_hasDeriv S) fun v hv => dLim_congr _ _ fun n => eqv_refl _)
    fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IB (S : Nat) : Nat := 2 * gvK S 0 * (0 + 2) + 2
abbrev IB' (S : Nat) : Nat := 2 * gvK S 1 * (0 + 2) + 2

theorem Iw_bd {S : Nat} {v : C} (hv : Ball S v) : R.Le (n1 (Iw v)) (R.ofQ (qn (IB S))) :=
  R.le_of_eqv_of_le (n1_respects (dLim_congr _ (gP_bound hv) fun n => eqv_refl _)) (dLim_bd _)

theorem Iw'_bd {S : Nat} {v : C} (hv : Ball S v) : R.Le (n1 (Iw' v)) (R.ofQ (qn (IB' S))) :=
  R.le_of_eqv_of_le (n1_respects (dLim_congr _ (gPd_bound hv) fun n => eqv_refl _)) (dLim_bd _)

/-- **`I` is holomorphic on every disk.** -/
theorem Iw_holo (S : Nat) : HoloOn (Ball S) (fun v _ => Iw v) :=
  ⟨_, _, _, _, Iw_hasDeriv S, fun _ hv => Iw_bd hv, fun _ hv => Iw'_bd hv⟩

theorem hfz_alg (z : C) : Eqv (-((z + -hf) * ofR (R.ofQ 1))) (hf + -z) := hfz_b z

theorem reflD (S : Nat) :
    HasDerivOnD (Ball S) (fun z _ => hf + -z) (fun _ _ => -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (fun _ => 0) :=
  hasDerivOnD_congr (affcD (-hf) (ofR (R.ofQ 1))) fun z _ => hfz_alg z

theorem norm_m11 : R.Le (n1 (-(ofR (R.ofQ 1) * ofR (R.ofQ 1)))) (R.ofQ (qn 1)) :=
  bd_neg (R.le_of_eqv_of_le (n1_respects (mul_one_eqv _)) (R.le_of_eqv_of_le (n1_ofR _)
    (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg' (R.ofQ_le (by decide : Q.Le 0 1)))
      (R.ofQ_eqv (by decide : Q.Eqv 1 (qn 1)))))))

/-- **`v ↦ I(1/2 − v)` is holomorphic on every disk.** -/
theorem Iw_refl_holo (S : Nat) : HoloOn (Ball S) (fun v _ => Iw (hf + -v)) := by
  have h := compD (D := Ball S) (E := Ball (1 + S))
    (fun e ha => R.le_of_eqv_of_le (n1_respects (eqv_symm e)) ha) (Iw_hasDeriv (1 + S))
    (fun e => Iw_respects e) (reflD S) (fun z hz => norm_hfw hz) (B := IB' (1 + S) + 1)
    (fun z hz => R.le_mq (Iw'_bd (norm_hfw hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq norm_m11 (Nat.le_add_left 1 _))
  exact ⟨_, _, IB (1 + S), (IB' (1 + S) + 1) * (IB' (1 + S) + 1), h,
    fun z hz => Iw_bd (norm_hfw hz),
    fun z hz => bd_mul (R.le_mq (Iw'_bd (norm_hfw hz)) (Nat.le_succ _))
      (R.le_mq norm_m11 (Nat.le_add_left 1 _))⟩

theorem Lam0_eq {S : Nat} {w : C} (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    Eqv (Lam0 w hS) (Iw w + Iw (hf + -w)) :=
  add_respects (HInt_congr _ _ _ _ fun u => Gv_congr (eqv_refl _) _ _ u)
    (HInt_congr _ _ _ _ fun u => Gv_congr (eqv_refl _) _ _ u)

/-- **`Λ₀` is entire**: holomorphic on every disk `n1 w ≤ S`. -/
theorem Lam0_holo (S : Nat) : HoloOn (Ball S) (fun w hw => Lam0 w hw) :=
  holo_congr (holo_add (Iw_holo S) (Iw_refl_holo S)) fun w hw => eqv_symm (Lam0_eq hw)

end C

end TDLean.PureReal
