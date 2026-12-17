/-
  TDLean.Constructive.CxOddH -- **W1363: `Λ(s, χ)` is entire for an odd real character** (Dirichlet L-function
  layer, odd characters, rung L3m).

  UNCONDITIONAL. The half-line integral `I₁(v) = ∫_0^∞ e^{vu} Σ_{m≥1} c(m) m e^{−πm²e^u/N} du` (`Cx.Ivo`,
  `|c| ≤ 1`) is differentiable on every disk, with `I₁'(v) = ∫_0^∞ u e^{vu} Σ c(m) m e^{−πm²e^u/N} du`, by
  term-by-term differentiation of its unit pieces, as for the even case (`CxLMellin6`):
  * `Cx.Hvo_shift`: `H_{v+h}(u) = e^{hu} H_v(u)` for `u ≥ 0`, giving the weighted decay, the derivative
    integrand bound and the second-order remainder (`Cx.Hvo_rem`);
  * **`Cx.IvoC_holo`** and **`Cx.IvoC_refl_holo`**: `v ↦ I₁(v)` and `v ↦ I₁(3/2 − v)` are holomorphic on every disk;
  * **`Cx.LamO_holo`**: for an odd real character, `Λ(w) = I₁(w) + ε I₁(3/2 − w)` is holomorphic on every disk,
    so `Λ(s, χ)` (`s = 2w − 1`) is entire; instances mod 3 and 4 (`Cx.LamO_holo_chi3`, `Cx.LamO_holo_chi4`).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem hf3z_alg (z : Cx) : Eqv (-((z + -hf3) * ofR (R.ofQ 1))) (hf3 + -z) :=
  CE.eqv [z, hf3] (e1 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.const 1)))
    (e2 := .add (.var 1) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)

theorem reflD3 (S : Nat) :
    HasDerivOnD (Ball S) (fun z _ => hf3 + -z) (fun _ _ => -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (fun _ => 0) :=
  hasDerivOnD_congr (affcD (-hf3) (ofR (R.ofQ 1))) fun z _ => hf3z_alg z

section TwistO

variable (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (P : Nat)

/-- `H_v(u)` does not depend on the bound used to build it. -/
theorem Hvo_congr {v v' : Cx} (e : Eqv v v') {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) : Eqv (Hvo c hc v hS P u) (Hvo c hc v' hS' P u) :=
  dLim_congr _ _ fun m => mul_respects (exp_respects (mul_respects e (eqv_refl _)))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (thT_respects_w e m _)))

/-- **`H_{v+h}(u) = e^{hu} H_v(u)`** for `u ≥ 0`. -/
theorem Hvo_shift {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Hvo c hc (v + h) hS' P u) (exp (h * ofR u) * Hvo c hc v hS P u) := by
  have hq := dbound_ofZ_mul (z := fun i => c (i + 1)) (fun i => hc (i + 1))
    (qto_dbound (R.abs_le_bound1 (u + -R.lnat P)))
  refine eqv_trans (Hvo_split hc _ hS' P hu hq) (eqv_trans (mul_respects (eqv_trans (exp_respects
    (fe4_sh_alg v h u)) (exp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (Hvo_split hc v hS P hu hq)))))

/-- `e^{ku} ‖H_v(u)‖ = ‖H_{v+k}(u)‖` for `u ≥ 0`. -/
theorem Hvo_weight {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (mq k) * u) * norm (Hvo c hc v hS P u))
      (norm (Hvo c hc (v + ofR (R.ofQ (mq k))) (bd_add hS (norm_ofQ_le k)) P u)) :=
  R.eqv_symm (R.eqv_trans (norm_respects (Hvo_shift c hc P hS _ hu)) (R.eqv_trans (norm_respects
    (mul_respects (exp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (norm_respects
      (mul_respects (exp_ofR _) (eqv_refl _))) (R.eqv_trans (norm_ofR_mul _ _)
        (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `H_{v+k}` for `‖v‖ ≤ S`. -/
abbrev hvoK (P S k : Nat) : Nat := hKo (S + k) P * (0 + 2)

theorem Hvo_wdecay {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (Hvo c hc v hS P u)) (R.ofQ (mq (hvoK P S k)) * r2 n) :=
  R.le_of_eqv_of_le (Hvo_weight c hc P hS k (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu))
    (Hvo_rdecay c hc _ _ P n u hu)

/-- **The derivative integrand**: `‖u H_v(u)‖ ≤ K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem Hvo_d_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * Hvo c hc v hS P u)) (R.ofQ (mq (hvoK P S 1)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hue : R.Le u (R.exp u) := R.le_exp_self hu0
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans hue (R.le_of_eqv (R.eqv_symm (exp_mq1 u)))))
    (norm_nonneg _)) (Hvo_wdecay c hc P hS 1 hu))

/-- **The second-order remainder**, pointwise. -/
theorem Hvo_rem {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (Hvo c hc (v + h) hS' P u + -Hvo c hc v hS P u + -((ofR u * Hvo c hc v hS P u) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvoK P S 2))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hX := norm_nonneg (Hvo c hc v hS P u)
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
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Hvo_shift c hc P hS hS' hu0)
    (eqv_refl _)) (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (norm (Hvo c hc v hS P u) * (norm h * u * (norm h * u) * R.exp u))
      (norm h * norm h * R.ofQ (mq 2) * (R.exp (R.ofQ (mq 2) * u) * norm (Hvo c hc v hS P u))) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  refine R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (Hvo_wdecay c hc P hS 2 hu)) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, r2 n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq (hvoK P S 2))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * hvoK P S 2)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize hvoK P S 2 = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

/-! ## The unit pieces -/

/-- `H_v` with the canonical bound `‖v‖ ≤ cxM v`. -/
abbrev HVo (v : Cx) (u : R) : Cx := Hvo c hc v (norm_le_cxM v) P u

theorem HVo_bd0 (v : Cx) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (HVo c hc P v u)) (R.ofQ (mq (hvoK P (cxM v) 0))) :=
  R.le_trans (Hvo_rdecay c hc v (norm_le_cxM v) P 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv []
      (e1 := .mul (.const (mq (hKo (cxM v) P * (0 + 2)))) (.const 1))
      (e2 := .const (mq (hvoK P (cxM v) 0))) fun v => by qringc)))

/-- `∫_n^{n+1} H_v`. -/
def hvoP (v : Cx) (n : Nat) : Cx := hpiece (HVo c hc P v) (Hvo_locuc c hc v (norm_le_cxM v) P) n

/-- `∫_n^{n+1} u H_v(u) du`. -/
def hvoPd (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HVo c hc P v (R.ofQ (mq n) + R.clampQ 0 1 τ))
    (uc_mul (ofR_uc _) (pc_uc (Hvo_locuc c hc v (norm_le_cxM v) P) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => HVo_bd0 c hc P v _ (argR_nonneg n t))) q_abs0 q_abs1

theorem hvoP_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvoP c hc P v n) (2 * hvoK P S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvoK P S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (norm (hvoP c hc P v n)) _
  unfold hvoP hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (Hvo_congr c hc P (eqv_refl v) _ hv _)) (Hvo_rdecay c hc v hv P n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvoPd_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvoPd c hc P v n) (2 * hvoK P S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvoK P S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (Hvo_congr c hc P (eqv_refl v) _ hv _)))
    (Hvo_d_bd c hc P hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvoP_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvoP c hc P (s + h) n + -hvoP c hc P s n + -(hvoPd c hc P s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvoK P S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvoK P S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvoP hvoPd hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (Hvo_congr c hc P (eqv_refl _) _ hsh _) (neg_respects (Hvo_congr c hc P (eqv_refl _) _ hs _)))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (Hvo_congr c hc P (eqv_refl _) _ hs _))
        (eqv_refl _))))) ?_
  exact Hvo_rem c hc P hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I₁`. -/
abbrev Ivoω (P S k : Nat) : Nat := 2 * (2 * hvoK P S 2) * (0 + 2) * (k + 1) + 0

theorem IvoP_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => hvoP c hc P v n) (fun _ hv => hvoP_bound c hc P hv) v hv)
      (fun v hv => sF' (fun n v => hvoPd c hc P v n) (fun _ hv => hvoPd_bound c hc P hv) v hv) (Ivoω P S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvoP c hc P v n) (fun n v => hvoPd c hc P v n)
    (fun _ hv => hvoP_bound c hc P hv) (fun _ hv => hvoPd_bound c hc P hv) (hvoP_rem c hc P S)

/-! ## `I_c` is holomorphic -/

/-- `I₁(v)` with the canonical bound. -/
def IvoC (v : Cx) : Cx := Ivo c hc v (norm_le_cxM v) P

/-- **`I₁'(v) = ∫_0^∞ u e^{vu} Σ c(m) m e^{−πm²e^u/N} du`**. -/
def IvoC' (v : Cx) : Cx := dLim (fun n => hvoPd c hc P v n) (hvoPd_bound c hc P (norm_le_cxM v))

theorem IvoC_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvoC c hc P v) (IvoC c hc P v') :=
  Ivo_congr c hc e _ _ P

theorem IvoC_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvoC c hc P v) (fun v _ => IvoC' c hc P v) (Ivoω P S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvoP_hasDeriv c hc P S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IvoB (P S : Nat) : Nat := 2 * hvoK P S 0 * (0 + 2) + 2
abbrev IvoB' (P S : Nat) : Nat := 2 * hvoK P S 1 * (0 + 2) + 2

theorem IvoC_bd {S : Nat} {v : Cx} (hv : Ball S v) : R.Le (norm (IvoC c hc P v)) (R.ofQ (mq (IvoB P S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvoP_bound c hc P hv) fun n => eqv_refl _)) (dLim_bd _)

theorem IvoC'_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvoC' c hc P v)) (R.ofQ (mq (IvoB' P S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvoPd_bound c hc P hv) fun n => eqv_refl _)) (dLim_bd _)

/-- **`I₁` is holomorphic on every disk.** -/
theorem IvoC_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvoC c hc P v) :=
  ⟨_, _, _, _, IvoC_hasDeriv c hc P S, fun _ hv => IvoC_bd c hc P hv, fun _ hv => IvoC'_bd c hc P hv⟩

/-- **`v ↦ I₁(3/2 − v)` is holomorphic on every disk.** -/
theorem IvoC_refl_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvoC c hc P (hf3 + -v)) := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvoC_hasDeriv c hc P (2 + S))
    (fun e => IvoC_respects c hc P e) (reflD3 S) (fun z hz => norm_hf3w hz) (B := IvoB' P (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvoC'_bd c hc P (norm_hf3w hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, _, IvoB P (2 + S), (IvoB' P (2 + S) + 1) * (IvoB' P (2 + S) + 1), h,
    fun z hz => IvoC_bd c hc P (norm_hf3w hz),
    fun z hz => bd_mul (R.le_mq_up (IvoC'_bd c hc P (norm_hf3w hz)) (Nat.le_succ _))
      (R.le_mq_up norm_m11 (by omega))⟩

end TwistO

/-! ## `Λ(s, χ)` is entire for odd `χ` -/

/-- **`Λ(w) = I₁(w) + ε I₁(3/2 − w)` is holomorphic on every disk `‖w‖ ≤ S`**: the odd `Λ(s, χ)` is entire. -/
theorem LamO_holo (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1) (S : Nat) :
    HoloOn (Ball S) (fun w hw => LamO P v hb w hw) :=
  holo_congr (holo_add (IvoC_holo (vN P v) (vN_bd' P v hb) P S)
    (holo_mul (holo_const (epsO P v) (norm_le_cxM _)) (IvoC_refl_holo (vN P v) (vN_bd' P v hb) P S)))
    fun w hw => add_respects (Ivo_congr _ _ (eqv_refl _) _ _ P)
      (mul_respects (eqv_refl _) (Ivo_congr _ _ (eqv_refl _) _ _ P))

/-- **`Λ(s, χ₃)` is entire.** -/
theorem LamO_holo_chi3 (S : Nat) : HoloOn (Ball S) (fun w hw => LamO 2 chi3v chi3_bd w hw) :=
  LamO_holo 2 chi3v chi3_bd S

/-- **`Λ(s, χ₄)` is entire.** -/
theorem LamO_holo_chi4 (S : Nat) : HoloOn (Ball S) (fun w hw => LamO 3 chi4v chi4_bd w hw) :=
  LamO_holo 3 chi4v chi4_bd S

end Cx

end TDLean.Constructive
