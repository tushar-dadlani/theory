/-
  TDLean.Millennium.BSDeMellin2 -- **`I(v) = ∫_0^∞ e^{vu} Ψ(u) du` is entire, at a general scale**
  (choice-free continuation, part 2): `BSDpMellin2` for `Ψ(u) = Φ(u − ℓ)` with a `ScaleE` `ℓ`
  (`BSDeMellin1`): **`IvCP_holoE`** and **`IvCP_refl_holoE`**: `v ↦ I(v)` and `v ↦ I(2 − v)` are holomorphic
  on every disk.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDeMellin1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section HoloP

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`H_{v+h}(u) = e^{hu} H_v(u)`** for `u ≥ 0`. -/
theorem HvP_shiftE {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (HvPE sc c hc (v + h) hS' u) (exp (h * ofR u) * HvPE sc c hc v hS u) :=
  eqv_trans (HvP_splitE sc hc _ hS' hu) (eqv_trans (mul_respects (eqv_trans (exp_respects
    (fe4_sh_alg v h u)) (exp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (HvP_splitE sc hc v hS hu)))))

/-- `e^{ku} ‖H_v(u)‖ = ‖H_{v+k}(u)‖` for `u ≥ 0`. -/
theorem HvP_weightE {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (mq k) * u) * norm (HvPE sc c hc v hS u))
      (norm (HvPE sc c hc (v + ofR (R.ofQ (mq k))) (bd_add hS (norm_ofQ_le k)) u)) :=
  R.eqv_symm (R.eqv_trans (norm_respects (HvP_shiftE sc c hc hS _ hu)) (R.eqv_trans (norm_respects
    (mul_respects (exp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (norm_respects
      (mul_respects (exp_ofR _) (eqv_refl _))) (R.eqv_trans (norm_ofR_mul _ _)
        (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `H_{v+k}` for `‖v‖ ≤ S`. -/
abbrev hvKPE (B S k : Nat) : Nat := 2 * B * KPE sc (S + k) * (0 + 2)

theorem HvP_wdecayE {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (HvPE sc c hc v hS u)) (R.ofQ (mq (hvKPE sc B S k)) * r2 n) :=
  R.le_of_eqv_of_le (HvP_weightE sc c hc hS k (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu))
    (HvP_rdecayE sc c hc _ _ n u hu)

/-- **The derivative integrand**: `‖u H_v(u)‖ ≤ K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem HvP_d_bdE {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * HvPE sc c hc v hS u)) (R.ofQ (mq (hvKPE sc B S 1)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hue : R.Le u (R.exp u) := R.le_exp_self hu0
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans hue (R.le_of_eqv (R.eqv_symm (exp_mq1 u)))))
    (norm_nonneg _)) (HvP_wdecayE sc c hc hS 1 hu))

/-- **The second-order remainder**, pointwise. -/
theorem HvP_remE {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (HvPE sc c hc (v + h) hS' u + -HvPE sc c hc v hS u + -((ofR u * HvPE sc c hc v hS u) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvKPE sc B S 2))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hX := norm_nonneg (HvPE sc c hc v hS u)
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
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (HvP_shiftE sc c hc hS hS' hu0)
    (eqv_refl _)) (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (norm (HvPE sc c hc v hS u) * (norm h * u * (norm h * u) * R.exp u))
      (norm h * norm h * R.ofQ (mq 2) * (R.exp (R.ofQ (mq 2) * u) * norm (HvPE sc c hc v hS u))) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  refine R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (HvP_wdecayE sc c hc hS 2 hu)) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, r2 n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq (hvKPE sc B S 2))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * hvKPE sc B S 2)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize hvKPE sc B S 2 = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; ring

/-! ## The unit pieces -/

/-- `H_v` with the canonical bound `‖v‖ ≤ cxM v`. -/
abbrev HVPE (v : Cx) (u : R) : Cx := HvPE sc c hc v (norm_le_cxM v) u

theorem HVP_bd0E (v : Cx) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (HVPE sc c hc v u)) (R.ofQ (mq (hvKPE sc B (cxM v) 0))) :=
  R.le_trans (HvP_rdecayE sc c hc v (norm_le_cxM v) 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv []
      (e1 := .mul (.const (mq (2 * B * KPE sc (cxM v) * (0 + 2)))) (.const 1))
      (e2 := .const (mq (hvKPE sc B (cxM v) 0))) fun v => by qringc)))

/-- `∫_n^{n+1} H_v`. -/
def hvPPE (v : Cx) (n : Nat) : Cx := hpiece (HVPE sc c hc v) (HvP_locucE sc c hc v (norm_le_cxM v)) n

/-- `∫_n^{n+1} u H_v(u) du`. -/
def hvPdPE (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HVPE sc c hc v (R.ofQ (mq n) + R.clampQ 0 1 τ))
    (uc_mul (ofR_uc _) (pc_uc (HvP_locucE sc c hc v (norm_le_cxM v)) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => HVP_bd0E sc c hc v _ (argR_nonneg n t))) q_abs0 q_abs1

theorem hvPP_boundE {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPPE sc c hc v n) (2 * hvKPE sc B S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvKPE sc B S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (norm (hvPPE sc c hc v n)) _
  unfold hvPPE hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (HvP_congrE sc c hc (eqv_refl v) _ hv _)) (HvP_rdecayE sc c hc v hv n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPdP_boundE {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPdPE sc c hc v n) (2 * hvKPE sc B S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvKPE sc B S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (HvP_congrE sc c hc (eqv_refl v) _ hv _)))
    (HvP_d_bdE sc c hc hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPP_remE (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvPPE sc c hc (s + h) n + -hvPPE sc c hc s n + -(hvPdPE sc c hc s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvKPE sc B S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvKPE sc B S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvPPE hvPdPE hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (HvP_congrE sc c hc (eqv_refl _) _ hsh _) (neg_respects (HvP_congrE sc c hc (eqv_refl _) _ hs _)))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (HvP_congrE sc c hc (eqv_refl _) _ hs _))
        (eqv_refl _))))) ?_
  exact HvP_remE sc c hc hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I`. -/
abbrev IvPωE (B S k : Nat) : Nat := 2 * (2 * hvKPE sc B S 2) * (0 + 2) * (k + 1) + 0

theorem IvPP_hasDerivE (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => hvPPE sc c hc v n) (fun _ hv => hvPP_boundE sc c hc hv) v hv)
      (fun v hv => sF' (fun n v => hvPdPE sc c hc v n) (fun _ hv => hvPdP_boundE sc c hc hv) v hv) (IvPωE sc B S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvPPE sc c hc v n) (fun n v => hvPdPE sc c hc v n)
    (fun _ hv => hvPP_boundE sc c hc hv) (fun _ hv => hvPdP_boundE sc c hc hv) (hvPP_remE sc c hc S)

/-! ## `I` is holomorphic -/

/-- `I(v)` with the canonical bound. -/
def IvCPE (v : Cx) : Cx := IvPE sc c hc v (norm_le_cxM v)

/-- **`I'(v) = ∫_0^∞ u e^{vu} Φ(u) du`**. -/
def IvCPE' (v : Cx) : Cx := dLim (fun n => hvPdPE sc c hc v n) (hvPdP_boundE sc c hc (norm_le_cxM v))

theorem IvCP_respectsE {v v' : Cx} (e : Eqv v v') : Eqv (IvCPE sc c hc v) (IvCPE sc c hc v') :=
  IvP_congrE sc c hc e _ _

theorem IvCP_hasDerivE (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvCPE sc c hc v) (fun v _ => IvCPE' sc c hc v) (IvPωE sc B S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvPP_hasDerivE sc c hc S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IvBPE (B S : Nat) : Nat := 2 * hvKPE sc B S 0 * (0 + 2) + 2
abbrev IvBPE' (B S : Nat) : Nat := 2 * hvKPE sc B S 1 * (0 + 2) + 2

theorem IvCP_bdE {S : Nat} {v : Cx} (hv : Ball S v) : R.Le (norm (IvCPE sc c hc v)) (R.ofQ (mq (IvBPE sc B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPP_boundE sc c hc hv) fun n => eqv_refl _)) (dLim_bd _)

theorem IvCE'_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvCPE' sc c hc v)) (R.ofQ (mq (IvBPE' sc B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPdP_boundE sc c hc hv) fun n => eqv_refl _)) (dLim_bd _)

/-- **`I(v) = ∫_0^∞ e^{vu} Φ(u) du` is holomorphic on every disk.** -/
theorem IvCP_holoE (S : Nat) : HoloOn (Ball S) (fun v _ => IvCPE sc c hc v) :=
  ⟨_, _, _, _, IvCP_hasDerivE sc c hc S, fun _ hv => IvCP_bdE sc c hc hv, fun _ hv => IvCE'_bd sc c hc hv⟩

/-- **`v ↦ I(2 − v)` is holomorphic on every disk.** -/
theorem IvCP_refl_holoE (S : Nat) : HoloOn (Ball S) (fun v _ => IvCPE sc c hc (two + -v)) := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvCP_hasDerivE sc c hc (2 + S))
    (fun e => IvCP_respectsE sc c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvBPE' sc B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvCE'_bd sc c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, _, IvBPE sc B (2 + S), (IvBPE' sc B (2 + S) + 1) * (IvBPE' sc B (2 + S) + 1), h,
    fun z hz => IvCP_bdE sc c hc (norm_twow hz),
    fun z hz => bd_mul (R.le_mq_up (IvCE'_bd sc c hc (norm_twow hz)) (Nat.le_succ _))
      (R.le_mq_up norm_m11 (by omega))⟩

end HoloP

end TDLean.Millennium.BSD.MCx
