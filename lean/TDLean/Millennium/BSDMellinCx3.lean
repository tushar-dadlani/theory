/-
  TDLean.Millennium.BSDMellinCx3 -- **BSD-3: the completed `L(y² = x³ − x, s)` is entire and symmetric under
  `s ↦ 2 − s`** (choice-free continuation of `L(E, s)`, part 3).

  The half-line integral `I(v) = ∫_0^∞ e^{vu} Φ(u) du` (`Iv`, `Φ(u) = Σ cₙ e^{−βn e^u}`, `|cₙ| ≤ Bn`) is
  differentiable on every disk, with `I'(v) = ∫_0^∞ u e^{vu} Φ(u) du`, by term-by-term differentiation of its
  unit pieces, as for the Dirichlet `L`-functions (`CxLMellin6`, `CxOddH`):
  * `Hv_shift`: `H_{v+h}(u) = e^{hu} H_v(u)` for `u ≥ 0`, giving the weighted decay, the derivative integrand
    bound and the second-order remainder (`Hv_rem`);
  * **`IvC_holo`** and **`IvC_refl_holo`**: `v ↦ I(v)` and `v ↦ I(2 − v)` are holomorphic on every disk
    (no hypothesis);
  * `LamB c w = I(w) + I(2 − w)`: **`LamB_holo`** (entire), **`LamB_symm`** (`Λ(2 − w) = Λ(w)`, from the
    definition), and **`LamB_eq`**: under the theta transformation `Φ(−u) = e^{2u}Φ(u)` (`ThetaFE`),
    `Λ(w) = β^{−w} Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`;
  * for `E: y² = x³ − x`, `LamE = LamB (aN W32)`: **`LamE_holo`**, **`LamE_symm`**, and **`LamE_eq`**:
    `Λ_E(w) = (√32/2π)^w Γ(w) L(E, w)` (`L(E, w) = Lsharp W32 0 0`) on `Re w ≥ 3 + 1/(j+1)`, given `ThetaFE`
    for `Φ_E` — so `L(E, s)` continues to an entire `Λ_E` with `Λ_E(2 − s) = Λ_E(s)`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDMellinCx2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section Holo

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`H_{v+h}(u) = e^{hu} H_v(u)`** for `u ≥ 0`. -/
theorem Hv_shift {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Hv c hc (v + h) hS' u) (exp (h * ofR u) * Hv c hc v hS u) :=
  eqv_trans (Hv_split hc _ hS' hu) (eqv_trans (mul_respects (eqv_trans (exp_respects
    (fe4_sh_alg v h u)) (exp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (Hv_split hc v hS hu)))))

/-- `e^{ku} ‖H_v(u)‖ = ‖H_{v+k}(u)‖` for `u ≥ 0`. -/
theorem Hv_weight {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (mq k) * u) * norm (Hv c hc v hS u))
      (norm (Hv c hc (v + ofR (R.ofQ (mq k))) (bd_add hS (norm_ofQ_le k)) u)) :=
  R.eqv_symm (R.eqv_trans (norm_respects (Hv_shift c hc hS _ hu)) (R.eqv_trans (norm_respects
    (mul_respects (exp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (norm_respects
      (mul_respects (exp_ofR _) (eqv_refl _))) (R.eqv_trans (norm_ofR_mul _ _)
        (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `H_{v+k}` for `‖v‖ ≤ S`. -/
abbrev hvK (B S k : Nat) : Nat := 2 * B * fact (S + k + 3) * (0 + 2)

theorem Hv_wdecay {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (Hv c hc v hS u)) (R.ofQ (mq (hvK B S k)) * r2 n) :=
  R.le_of_eqv_of_le (Hv_weight c hc hS k (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu))
    (Hv_rdecay c hc _ _ n u hu)

/-- **The derivative integrand**: `‖u H_v(u)‖ ≤ K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem Hv_d_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * Hv c hc v hS u)) (R.ofQ (mq (hvK B S 1)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hue : R.Le u (R.exp u) := R.le_exp_self hu0
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans
    (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans hue (R.le_of_eqv (R.eqv_symm (exp_mq1 u)))))
    (norm_nonneg _)) (Hv_wdecay c hc hS 1 hu))

/-- **The second-order remainder**, pointwise. -/
theorem Hv_rem {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (Hv c hc (v + h) hS' u + -Hv c hc v hS u + -((ofR u * Hv c hc v hS u) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvK B S 2))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hX := norm_nonneg (Hv c hc v hS u)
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
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Hv_shift c hc hS hS' hu0)
    (eqv_refl _)) (eqv_refl _))) (R.le_of_eqv_of_le (norm_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (norm (Hv c hc v hS u) * (norm h * u * (norm h * u) * R.exp u))
      (norm h * norm h * R.ofQ (mq 2) * (R.exp (R.ofQ (mq 2) * u) * norm (Hv c hc v hS u))) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  refine R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    (Hv_wdecay c hc hS 2 hu)) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, r2 n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq (hvK B S 2))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * hvK B S 2)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize hvK B S 2 = F
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; ring

/-! ## The unit pieces -/

/-- `H_v` with the canonical bound `‖v‖ ≤ cxM v`. -/
abbrev HV (v : Cx) (u : R) : Cx := Hv c hc v (norm_le_cxM v) u

theorem HV_bd0 (v : Cx) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (HV c hc v u)) (R.ofQ (mq (hvK B (cxM v) 0))) :=
  R.le_trans (Hv_rdecay c hc v (norm_le_cxM v) 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv []
      (e1 := .mul (.const (mq (2 * B * fact (cxM v + 3) * (0 + 2)))) (.const 1))
      (e2 := .const (mq (hvK B (cxM v) 0))) fun v => by qringc)))

/-- `∫_n^{n+1} H_v`. -/
def hvP (v : Cx) (n : Nat) : Cx := hpiece (HV c hc v) (Hv_locuc c hc v (norm_le_cxM v)) n

/-- `∫_n^{n+1} u H_v(u) du`. -/
def hvPd (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HV c hc v (R.ofQ (mq n) + R.clampQ 0 1 τ))
    (uc_mul (ofR_uc _) (pc_uc (Hv_locuc c hc v (norm_le_cxM v)) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => HV_bd0 c hc v _ (argR_nonneg n t))) q_abs0 q_abs1

theorem hvP_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvP c hc v n) (2 * hvK B S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvK B S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (norm (hvP c hc v n)) _
  unfold hvP hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (Hv_congr c hc (eqv_refl v) _ hv _)) (Hv_rdecay c hc v hv n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPd_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPd c hc v n) (2 * hvK B S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvK B S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (Hv_congr c hc (eqv_refl v) _ hv _)))
    (Hv_d_bd c hc hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvP_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvP c hc (s + h) n + -hvP c hc s n + -(hvPd c hc s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvK B S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvK B S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvP hvPd hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (Hv_congr c hc (eqv_refl _) _ hsh _) (neg_respects (Hv_congr c hc (eqv_refl _) _ hs _)))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (Hv_congr c hc (eqv_refl _) _ hs _))
        (eqv_refl _))))) ?_
  exact Hv_rem c hc hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I`. -/
abbrev Ivω (B S k : Nat) : Nat := 2 * (2 * hvK B S 2) * (0 + 2) * (k + 1) + 0

theorem IvP_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => hvP c hc v n) (fun _ hv => hvP_bound c hc hv) v hv)
      (fun v hv => sF' (fun n v => hvPd c hc v n) (fun _ hv => hvPd_bound c hc hv) v hv) (Ivω B S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvP c hc v n) (fun n v => hvPd c hc v n)
    (fun _ hv => hvP_bound c hc hv) (fun _ hv => hvPd_bound c hc hv) (hvP_rem c hc S)

/-! ## `I` is holomorphic -/

/-- `I(v)` with the canonical bound. -/
def IvC (v : Cx) : Cx := Iv c hc v (norm_le_cxM v)

/-- **`I'(v) = ∫_0^∞ u e^{vu} Φ(u) du`**. -/
def IvC' (v : Cx) : Cx := dLim (fun n => hvPd c hc v n) (hvPd_bound c hc (norm_le_cxM v))

theorem IvC_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvC c hc v) (IvC c hc v') :=
  Iv_congr c hc e _ _

theorem IvC_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvC c hc v) (fun v _ => IvC' c hc v) (Ivω B S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvP_hasDeriv c hc S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IvB (B S : Nat) : Nat := 2 * hvK B S 0 * (0 + 2) + 2
abbrev IvB' (B S : Nat) : Nat := 2 * hvK B S 1 * (0 + 2) + 2

theorem IvC_bd {S : Nat} {v : Cx} (hv : Ball S v) : R.Le (norm (IvC c hc v)) (R.ofQ (mq (IvB B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvP_bound c hc hv) fun n => eqv_refl _)) (dLim_bd _)

theorem IvC'_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvC' c hc v)) (R.ofQ (mq (IvB' B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPd_bound c hc hv) fun n => eqv_refl _)) (dLim_bd _)

/-- **`I(v) = ∫_0^∞ e^{vu} Φ(u) du` is holomorphic on every disk.** -/
theorem IvC_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvC c hc v) :=
  ⟨_, _, _, _, IvC_hasDeriv c hc S, fun _ hv => IvC_bd c hc hv, fun _ hv => IvC'_bd c hc hv⟩

theorem two_z_alg (z : Cx) : Eqv (-((z + -two) * ofR (R.ofQ 1))) (two + -z) :=
  CE.eqv [z, two] (e1 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.const 1)))
    (e2 := .add (.var 1) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)

theorem reflD2 (S : Nat) :
    HasDerivOnD (Ball S) (fun z _ => two + -z) (fun _ _ => -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (fun _ => 0) :=
  hasDerivOnD_congr (affcD (-two) (ofR (R.ofQ 1))) fun z _ => two_z_alg z

/-- **`v ↦ I(2 − v)` is holomorphic on every disk.** -/
theorem IvC_refl_holo (S : Nat) : HoloOn (Ball S) (fun v _ => IvC c hc (two + -v)) := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvC_hasDeriv c hc (2 + S))
    (fun e => IvC_respects c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvB' B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvC'_bd c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, _, IvB B (2 + S), (IvB' B (2 + S) + 1) * (IvB' B (2 + S) + 1), h,
    fun z hz => IvC_bd c hc (norm_twow hz),
    fun z hz => bd_mul (R.le_mq_up (IvC'_bd c hc (norm_twow hz)) (Nat.le_succ _))
      (R.le_mq_up norm_m11 (by omega))⟩

/-! ## The completed `L`-function -/

/-- **`Λ(w) = I(w) + I(2 − w)`**, defined for every `w`. -/
def LamB (w : Cx) : Cx := IvC c hc w + IvC c hc (two + -w)

/-- **`Λ` is entire**: holomorphic on every disk `‖w‖ ≤ S`. -/
theorem LamB_holo (S : Nat) : HoloOn (Ball S) (fun w _ => LamB c hc w) :=
  holo_congr (holo_add (IvC_holo c hc S) (IvC_refl_holo c hc S)) fun _ _ => eqv_refl _

theorem two_inv (w : Cx) : Eqv (two + -(two + -w)) w :=
  CE.eqv [w, two] (e1 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- **The functional equation `Λ(2 − w) = Λ(w)`.** -/
theorem LamB_symm (w : Cx) : Eqv (LamB c hc (two + -w)) (LamB c hc w) :=
  eqv_trans (add_respects (eqv_refl _) (IvC_respects c hc (two_inv w))) (add_comm _ _)

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3 + 1/(j+1)`**, given the theta transformation:
  `Λ(w) = β^{−w} Γ(w) Σ_{n≥1} cₙ n^{−w}`. -/
theorem LamB_eq (hΦ : ThetaFE c hc) {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamB c hc w) ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  eqv_trans (eqv_symm (foldB hc hΦ hσ (norm_le_cxM w) (norm_le_cxM (two + -w))))
    (eqv_trans (LInt_congr _ _ _ _ fun u => dLim_congr _ _ fun m => eqv_refl _) (mellinB hc hσ hS))

end Holo

/-! ## The curve `y² = x³ − x` -/

/-- **`Λ_E(w) = I_E(w) + I_E(2 − w)`** for `E: y² = x³ − x`, `I_E(v) = ∫_0^∞ e^{vu} Φ_E(u) du`. -/
def LamE (w : Cx) : Cx := LamB (CF.aN CF.W32) aN_W32_bd w

/-- **`Λ_E` is entire.** -/
theorem LamE_holo (S : Nat) : HoloOn (Ball S) (fun w _ => LamE w) := LamB_holo _ aN_W32_bd S

/-- **`Λ_E(2 − w) = Λ_E(w)`.** -/
theorem LamE_symm (w : Cx) : Eqv (LamE (two + -w)) (LamE w) := LamB_symm _ aN_W32_bd w

/-- **`Λ_E(w) = (√32/2π)^w Γ(w) L(E, w)`** on `Re w ≥ 3 + 1/(j+1)`, given the theta transformation
  `Φ_E(−u) = e^{2u} Φ_E(u)`; `(√32/2π)^w = e^{−w lB}` and `L(E, w)` is the tower's `Lsharp W32 0 0`. -/
theorem LamE_eq (hΦ : ∀ u : R, Eqv (PhiE (-u)) (exp (ofR (R.ofQ (mq 2) * u)) * PhiE u)) {j S : Nat} {w : Cx}
    (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamE w) ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * CF.Lsharp CF.W32 0 0 (zsharp_of hσ)) :=
  eqv_trans (LamB_eq _ aN_W32_bd hΦ hσ hS) (mul_respects (eqv_refl _) (LB_W32 hσ))

end TDLean.Millennium.BSD.MCx
