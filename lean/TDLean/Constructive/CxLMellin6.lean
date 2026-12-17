/-
  TDLean.Constructive.CxLMellin6 -- **W1349: `Λ(s, χ)` is entire** (Dirichlet L-function layer, rung L2l).

  UNCONDITIONAL. The half-line integral `I_c(v) = ∫_0^∞ e^{vu} Σ_{m≥1} c(m) e^{−πm²e^u/N} du` (`Cx.Iv`,
  `|c| ≤ 1`) is differentiable on every disk, with `I_c'(v) = ∫_0^∞ u e^{vu} Σ c(m)e^{−πm²e^u/N} du`, by
  term-by-term differentiation of its unit pieces, exactly as for `ζ` (`CxFE4`):
  * `Cx.Hv_shift`: `H_{v+h}(u) = e^{hu} H_v(u)` for `u ≥ 0`, giving the weighted decay, the derivative
    integrand bound and the second-order remainder (`Cx.Hv_rem`);
  * **`Cx.IvC_holo`** and **`Cx.IvC_refl_holo`**: `v ↦ I_c(v)` and `v ↦ I_c(1/2 − v)` are holomorphic on every
    disk;
  * **`Cx.LamChi_holo`**: for an even real character, `Λ(w) = I(w) + ε I(1/2 − w)` is holomorphic on every
    disk, so `Λ(s, χ)` (`s = 2w`) is entire.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin5
import TDLean.Constructive.CxFE4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Twist

variable (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (P : Nat)

/-- `H_v(u)` does not depend on the bound used to build it. -/
theorem Hv_congr {v v' : Cx} (e : Eqv v v') {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) : Eqv (Hv c hc v hS P u) (Hv c hc v' hS' P u) :=
  dLim_congr _ _ fun m => mul_respects (exp_respects (mul_respects e (eqv_refl _)))
    (mul_respects (eqv_refl _) (thT_respects_w e m _))

/-- **`H_{v+h}(u) = e^{hu} H_v(u)`** for `u ≥ 0`. -/
theorem Hv_shift {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Hv c hc (v + h) hS' P u) (exp (h * ofR u) * Hv c hc v hS P u) := by
  have hq := dbound_ofZ_mul (z := fun i => c (i + 1)) (fun i => hc (i + 1))
    (qt_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  refine eqv_trans (Hv_split hc _ hS' P hu hq) (eqv_trans (mul_respects (eqv_trans (exp_respects
    (fe4_sh_alg v h u)) (exp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (Hv_split hc v hS P hu hq)))))

/-- `e^{ku} ‖H_v(u)‖ = ‖H_{v+k}(u)‖` for `u ≥ 0`. -/
theorem Hv_weight {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (mq k) * u) * norm (Hv c hc v hS P u))
      (norm (Hv c hc (v + ofR (R.ofQ (mq k))) (bd_add hS (norm_ofQ_le k)) P u)) :=
  R.eqv_symm (R.eqv_trans (norm_respects (Hv_shift c hc P hS _ hu)) (R.eqv_trans (norm_respects
    (mul_respects (exp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (norm_respects
      (mul_respects (exp_ofR _) (eqv_refl _))) (R.eqv_trans (norm_ofR_mul _ _)
        (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `H_{v+k}` for `‖v‖ ≤ S`. -/
abbrev hvK (P S k : Nat) : Nat := hK (S + k) P * (0 + 2)

theorem Hv_wdecay {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (Hv c hc v hS P u)) (R.ofQ (mq (hvK P S k)) * r2 n) :=
  R.le_of_eqv_of_le (Hv_weight c hc P hS k (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu))
    (Hv_rdecay c hc _ _ P n u hu)

/-- **The derivative integrand**: `‖u H_v(u)‖ ≤ K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem Hv_d_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * Hv c hc v hS P u)) (R.ofQ (mq (hvK P S 1)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hue : R.Le u (R.exp u) := R.le_exp_self hu0
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans hue (R.le_of_eqv (R.eqv_symm (exp_mq1 u)))))
    (norm_nonneg _)) (Hv_wdecay c hc P hS 1 hu))

/-- **The second-order remainder**, pointwise. -/
theorem Hv_rem {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (Hv c hc (v + h) hS' P u + -Hv c hc v hS P u + -((ofR u * Hv c hc v hS P u) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvK P S 2))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hX := norm_nonneg (Hv c hc v hS P u)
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
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Hv_shift c hc P hS hS' hu0)
    (eqv_refl _)) (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (norm (Hv c hc v hS P u) * (norm h * u * (norm h * u) * R.exp u))
      (norm h * norm h * R.ofQ (mq 2) * (R.exp (R.ofQ (mq 2) * u) * norm (Hv c hc v hS P u))) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  refine R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (Hv_wdecay c hc P hS 2 hu)) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, r2 n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq (hvK P S 2))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * hvK P S 2)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize hvK P S 2 = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

/-! ## The unit pieces -/

/-- `H_v` with the canonical bound `‖v‖ ≤ cxM v`. -/
abbrev HV (v : Cx) (u : R) : Cx := Hv c hc v (norm_le_cxM v) P u

theorem HV_bd0 (v : Cx) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (HV c hc P v u)) (R.ofQ (mq (hvK P (cxM v) 0))) :=
  R.le_trans (Hv_rdecay c hc v (norm_le_cxM v) P 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv []
      (e1 := .mul (.const (mq (hK (cxM v) P * (0 + 2)))) (.const 1))
      (e2 := .const (mq (hvK P (cxM v) 0))) fun v => by qringc)))

/-- `∫_n^{n+1} H_v`. -/
def hvP (v : Cx) (n : Nat) : Cx := hpiece (HV c hc P v) (Hv_locuc c hc v (norm_le_cxM v) P) n

/-- `∫_n^{n+1} u H_v(u) du`. -/
def hvPd (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HV c hc P v (R.ofQ (mq n) + R.clampQ 0 1 τ))
    (uc_mul (ofR_uc _) (pc_uc (Hv_locuc c hc v (norm_le_cxM v) P) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => HV_bd0 c hc P v _ (argR_nonneg n t))) q_abs0 q_abs1

theorem hvP_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvP c hc P v n) (2 * hvK P S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvK P S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (norm (hvP c hc P v n)) _
  unfold hvP hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (Hv_congr c hc P (eqv_refl v) _ hv _)) (Hv_rdecay c hc v hv P n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPd_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPd c hc P v n) (2 * hvK P S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvK P S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (Hv_congr c hc P (eqv_refl v) _ hv _)))
    (Hv_d_bd c hc P hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvP_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvP c hc P (s + h) n + -hvP c hc P s n + -(hvPd c hc P s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvK P S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvK P S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvP hvPd hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (Hv_congr c hc P (eqv_refl _) _ hsh _) (neg_respects (Hv_congr c hc P (eqv_refl _) _ hs _)))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (Hv_congr c hc P (eqv_refl _) _ hs _))
        (eqv_refl _))))) ?_
  exact Hv_rem c hc P hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I_c`. -/
abbrev Ivω (P S k : Nat) : Nat := 2 * (2 * hvK P S 2) * (0 + 2) * (k + 1) + 0

theorem IvP_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => hvP c hc P v n) (fun _ hv => hvP_bound c hc P hv) v hv)
      (fun v hv => sF' (fun n v => hvPd c hc P v n) (fun _ hv => hvPd_bound c hc P hv) v hv) (Ivω P S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvP c hc P v n) (fun n v => hvPd c hc P v n)
    (fun _ hv => hvP_bound c hc P hv) (fun _ hv => hvPd_bound c hc P hv) (hvP_rem c hc P S)

/-! ## `I_c` is holomorphic -/

/-- `I_c(v)` with the canonical bound. -/
def IvC (v : Cx) : Cx := Iv c hc v (norm_le_cxM v) P

/-- **`I_c'(v) = ∫_0^∞ u e^{vu} Σ c(m) e^{−πm²e^u/N} du`**. -/
def IvC' (v : Cx) : Cx := dLim (fun n => hvPd c hc P v n) (hvPd_bound c hc P (norm_le_cxM v))

theorem IvC_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvC c hc P v) (IvC c hc P v') :=
  Iv_congr c hc e _ _ P

theorem IvC_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvC c hc P v) (fun v _ => IvC' c hc P v) (Ivω P S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvP_hasDeriv c hc P S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IvB (P S : Nat) : Nat := 2 * hvK P S 0 * (0 + 2) + 2
abbrev IvB' (P S : Nat) : Nat := 2 * hvK P S 1 * (0 + 2) + 2

theorem IvC_bd {S : Nat} {v : Cx} (hv : Ball S v) : R.Le (norm (IvC c hc P v)) (R.ofQ (mq (IvB P S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvP_bound c hc P hv) fun n => eqv_refl _)) (dLim_bd _)

theorem IvC'_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvC' c hc P v)) (R.ofQ (mq (IvB' P S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPd_bound c hc P hv) fun n => eqv_refl _)) (dLim_bd _)

/-- **`I_c` is holomorphic on every disk.** -/
theorem IvC_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvC c hc P v) :=
  ⟨_, _, _, _, IvC_hasDeriv c hc P S, fun _ hv => IvC_bd c hc P hv, fun _ hv => IvC'_bd c hc P hv⟩

/-- **`v ↦ I_c(1/2 − v)` is holomorphic on every disk.** -/
theorem IvC_refl_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvC c hc P (hf + -v)) := by
  have h := compD (D := Ball S) (E := Ball (1 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvC_hasDeriv c hc P (1 + S))
    (fun e => IvC_respects c hc P e) (reflD S) (fun z hz => norm_hfw hz) (B := IvB' P (1 + S) + 1)
    (fun z hz => R.le_mq_up (IvC'_bd c hc P (norm_hfw hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, _, IvB P (1 + S), (IvB' P (1 + S) + 1) * (IvB' P (1 + S) + 1), h,
    fun z hz => IvC_bd c hc P (norm_hfw hz),
    fun z hz => bd_mul (R.le_mq_up (IvC'_bd c hc P (norm_hfw hz)) (Nat.le_succ _))
      (R.le_mq_up norm_m11 (by omega))⟩

end Twist

/-! ## `Λ(s, χ)` is entire -/

/-- **`Λ(w) = I(w) + ε I(1/2 − w)` is holomorphic on every disk `‖w‖ ≤ S`**: `Λ(s, χ)` is entire. -/
theorem LamChi_holo (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1) (S : Nat) :
    HoloOn (Ball S) (fun w hw => LamChi P v hb w hw) :=
  holo_congr (holo_add (IvC_holo (vN P v) (vN_bd' P v hb) P S)
    (holo_mul (holo_const (epsT P v) (norm_le_cxM _)) (IvC_refl_holo (vN P v) (vN_bd' P v hb) P S)))
    fun w hw => add_respects (Iv_congr _ _ (eqv_refl _) _ _ P)
      (mul_respects (eqv_refl _) (Iv_congr _ _ (eqv_refl _) _ _ P))

end Cx

end TDLean.Constructive
