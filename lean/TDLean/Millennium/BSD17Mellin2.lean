/-
  TDLean.Millennium.BSD17Mellin2 -- **BSD, conductor 9248: `I₁₇(v) = ∫_0^∞ e^{vu} Ψ(u) du` is entire**
  (choice-free continuation, part 2).

  The argument of `BSDMellinCx3` (term-by-term differentiation of the unit pieces), for the shifted theta
  function `Ψ(u) = Φ(u − log 17)` (`BSD17Mellin1`), with the decay constant `(S+3)! 17^{S+3}`:
  **`IvC17_holo`** and **`IvC17_refl_holo`**: `v ↦ I₁₇(v)` and `v ↦ I₁₇(2 − v)` are holomorphic on every disk
  (no hypothesis).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD17Mellin1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section Holo17

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`H_{v+h}(u) = e^{hu} H_v(u)`** for `u ≥ 0`. -/
theorem Hv17_shift {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Hv17 c hc (v + h) hS' u) (exp (h * ofR u) * Hv17 c hc v hS u) :=
  eqv_trans (Hv17_split hc _ hS' hu) (eqv_trans (mul_respects (eqv_trans (exp_respects
    (fe4_sh_alg v h u)) (exp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (Hv17_split hc v hS hu)))))

/-- `e^{ku} ‖H_v(u)‖ = ‖H_{v+k}(u)‖` for `u ≥ 0`. -/
theorem Hv17_weight {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (mq k) * u) * norm (Hv17 c hc v hS u))
      (norm (Hv17 c hc (v + ofR (R.ofQ (mq k))) (bd_add hS (norm_ofQ_le k)) u)) :=
  R.eqv_symm (R.eqv_trans (norm_respects (Hv17_shift c hc hS _ hu)) (R.eqv_trans (norm_respects
    (mul_respects (exp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (norm_respects
      (mul_respects (exp_ofR _) (eqv_refl _))) (R.eqv_trans (norm_ofR_mul _ _)
        (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `H_{v+k}` for `‖v‖ ≤ S`. -/
abbrev hvK17 (B S k : Nat) : Nat := 2 * B * K17 (S + k) * (0 + 2)

theorem Hv17_wdecay {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (Hv17 c hc v hS u)) (R.ofQ (mq (hvK17 B S k)) * r2 n) :=
  R.le_of_eqv_of_le (Hv17_weight c hc hS k (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu))
    (Hv17_rdecay c hc _ _ n u hu)

/-- **The derivative integrand**: `‖u H_v(u)‖ ≤ K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem Hv17_d_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * Hv17 c hc v hS u)) (R.ofQ (mq (hvK17 B S 1)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hue : R.Le u (R.exp u) := R.le_exp_self hu0
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans hue (R.le_of_eqv (R.eqv_symm (exp_mq1 u)))))
    (norm_nonneg _)) (Hv17_wdecay c hc hS 1 hu))

/-- **The second-order remainder**, pointwise. -/
theorem Hv17_rem {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (Hv17 c hc (v + h) hS' u + -Hv17 c hc v hS u + -((ofR u * Hv17 c hc v hS u) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvK17 B S 2))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hX := norm_nonneg (Hv17 c hc v hS u)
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
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Hv17_shift c hc hS hS' hu0)
    (eqv_refl _)) (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (norm (Hv17 c hc v hS u) * (norm h * u * (norm h * u) * R.exp u))
      (norm h * norm h * R.ofQ (mq 2) * (R.exp (R.ofQ (mq 2) * u) * norm (Hv17 c hc v hS u))) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  refine R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (Hv17_wdecay c hc hS 2 hu)) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, r2 n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq (hvK17 B S 2))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * hvK17 B S 2)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize hvK17 B S 2 = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; ring

/-! ## The unit pieces -/

/-- `H_v` with the canonical bound `‖v‖ ≤ cxM v`. -/
abbrev HV17 (v : Cx) (u : R) : Cx := Hv17 c hc v (norm_le_cxM v) u

theorem HV17_bd0 (v : Cx) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (HV17 c hc v u)) (R.ofQ (mq (hvK17 B (cxM v) 0))) :=
  R.le_trans (Hv17_rdecay c hc v (norm_le_cxM v) 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv []
      (e1 := .mul (.const (mq (2 * B * K17 (cxM v) * (0 + 2)))) (.const 1))
      (e2 := .const (mq (hvK17 B (cxM v) 0))) fun v => by qringc)))

/-- `∫_n^{n+1} H_v`. -/
def hvP17 (v : Cx) (n : Nat) : Cx := hpiece (HV17 c hc v) (Hv17_locuc c hc v (norm_le_cxM v)) n

/-- `∫_n^{n+1} u H_v(u) du`. -/
def hvPd17 (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HV17 c hc v (R.ofQ (mq n) + R.clampQ 0 1 τ))
    (uc_mul (ofR_uc _) (pc_uc (Hv17_locuc c hc v (norm_le_cxM v)) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => HV17_bd0 c hc v _ (argR_nonneg n t))) q_abs0 q_abs1

theorem hvP17_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvP17 c hc v n) (2 * hvK17 B S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvK17 B S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (norm (hvP17 c hc v n)) _
  unfold hvP17 hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (Hv17_congr c hc (eqv_refl v) _ hv _)) (Hv17_rdecay c hc v hv n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPd17_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPd17 c hc v n) (2 * hvK17 B S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvK17 B S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (Hv17_congr c hc (eqv_refl v) _ hv _)))
    (Hv17_d_bd c hc hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvP17_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvP17 c hc (s + h) n + -hvP17 c hc s n + -(hvPd17 c hc s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvK17 B S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvK17 B S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvP17 hvPd17 hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (Hv17_congr c hc (eqv_refl _) _ hsh _) (neg_respects (Hv17_congr c hc (eqv_refl _) _ hs _)))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (Hv17_congr c hc (eqv_refl _) _ hs _))
        (eqv_refl _))))) ?_
  exact Hv17_rem c hc hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I`. -/
abbrev Iv17ω (B S k : Nat) : Nat := 2 * (2 * hvK17 B S 2) * (0 + 2) * (k + 1) + 0

theorem IvP17_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => hvP17 c hc v n) (fun _ hv => hvP17_bound c hc hv) v hv)
      (fun v hv => sF' (fun n v => hvPd17 c hc v n) (fun _ hv => hvPd17_bound c hc hv) v hv) (Iv17ω B S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvP17 c hc v n) (fun n v => hvPd17 c hc v n)
    (fun _ hv => hvP17_bound c hc hv) (fun _ hv => hvPd17_bound c hc hv) (hvP17_rem c hc S)

/-! ## `I` is holomorphic -/

/-- `I(v)` with the canonical bound. -/
def IvC17 (v : Cx) : Cx := Iv17 c hc v (norm_le_cxM v)

/-- **`I'(v) = ∫_0^∞ u e^{vu} Φ(u) du`**. -/
def IvC17' (v : Cx) : Cx := dLim (fun n => hvPd17 c hc v n) (hvPd17_bound c hc (norm_le_cxM v))

theorem IvC17_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvC17 c hc v) (IvC17 c hc v') :=
  Iv17_congr c hc e _ _

theorem IvC17_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvC17 c hc v) (fun v _ => IvC17' c hc v) (Iv17ω B S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvP17_hasDeriv c hc S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IvB17 (B S : Nat) : Nat := 2 * hvK17 B S 0 * (0 + 2) + 2
abbrev IvB17' (B S : Nat) : Nat := 2 * hvK17 B S 1 * (0 + 2) + 2

theorem IvC17_bd {S : Nat} {v : Cx} (hv : Ball S v) : R.Le (norm (IvC17 c hc v)) (R.ofQ (mq (IvB17 B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvP17_bound c hc hv) fun n => eqv_refl _)) (dLim_bd _)

theorem IvC17'_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvC17' c hc v)) (R.ofQ (mq (IvB17' B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPd17_bound c hc hv) fun n => eqv_refl _)) (dLim_bd _)

/-- **`I(v) = ∫_0^∞ e^{vu} Φ(u) du` is holomorphic on every disk.** -/
theorem IvC17_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvC17 c hc v) :=
  ⟨_, _, _, _, IvC17_hasDeriv c hc S, fun _ hv => IvC17_bd c hc hv, fun _ hv => IvC17'_bd c hc hv⟩

/-- **`v ↦ I(2 − v)` is holomorphic on every disk.** -/
theorem IvC17_refl_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvC17 c hc (two + -v)) := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvC17_hasDeriv c hc (2 + S))
    (fun e => IvC17_respects c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvB17' B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvC17'_bd c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, _, IvB17 B (2 + S), (IvB17' B (2 + S) + 1) * (IvB17' B (2 + S) + 1), h,
    fun z hz => IvC17_bd c hc (norm_twow hz),
    fun z hz => bd_mul (R.le_mq_up (IvC17'_bd c hc (norm_twow hz)) (Nat.le_succ _))
      (R.le_mq_up norm_m11 (by omega))⟩

end Holo17

end TDLean.Millennium.BSD.MCx
