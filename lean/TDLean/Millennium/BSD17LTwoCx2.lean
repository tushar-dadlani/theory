/-
  TDLean.Millennium.BSD17LTwoCx2 -- **BSD rank 2: `I(v) = ∫_0^∞ e^{vu} Ψ(u) du` has two derivatives, and the
  sign `+1` completed function `Λ(w) = I(w) + I(2 − w)` has `Λ'(1) = 0`** (choice-free, part 2).

  Generic in the shift `a` (`Ψ(u) = Φ(u − log(a+1))`, `BSD17LTwoCx1`) and in `c` with `CBd c B`:
  * `rem17`: the second-order remainder `‖Y − X − u X h‖ ≤ 2K‖h‖²(n+1)^{−2}` for `Y = e^{hu}X`,
    `e^{2u}‖X‖ ≤ K(n+1)^{−2}`, used for `X = H_v(u)` and for `X = u H_v(u)`;
  * **`IvCA_hasDeriv`**: `I' = IvCA'`, `I'(v) = ∫_0^∞ u e^{vu} Ψ(u) du`;
  * **`IvCA'_hasDeriv`**: `I'' = IvCA''`, `I''(v) = ∫_0^∞ u² e^{vu} Ψ(u) du` (term-by-term differentiation of
    the unit pieces `∫_n^{n+1} u H_v(u) du`);
  * **`LamTwo a c w = I(w) + I(2 − w)`** (`Λ(2 − w) = Λ(w)`, `LamTwo_symm`), with
    **`LamTwo_hasDeriv`**: `Λ' = LamTwo' = I'(w) − I'(2 − w)` on every disk, **`LamTwo'_one`**: `Λ'(1) = 0`,
    **`LamTwo'_hasDeriv`**: `Λ'' = LamTwo'' = I''(w) + I''(2 − w)` on every disk, and
    **`LamTwo''_one`**: `Λ''(1) = 2 I''(1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD17LTwoCx1
import TDLean.Millennium.BSD800LOneCx1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The abstract second-order remainder -/

/-- **`‖Y − X − u X h‖ ≤ 2K ‖h‖² (n+1)^{−2}`** for `Y = e^{hu} X`, `‖h‖ ≤ 1`, `e^{2u}‖X‖ ≤ K(n+1)^{−2}`. -/
theorem rem17 {X Y h : Cx} {u : R} {K n : Nat} (hu0 : R.Le (R.ofQ 0) u) (hY : Eqv Y (exp (h * ofR u) * X))
    (hh : R.Le (norm h) (R.ofQ 1))
    (hW : R.Le (R.exp (R.ofQ (mq 2) * u) * norm X) (R.ofQ (mq K) * r2 n)) :
    R.Le (norm (Y + -X + -((ofR u * X) * h))) ((norm h * norm h * R.ofQ (mq (2 * K))) * r2 n) := by
  have ha0 := norm_nonneg h
  have haa := R.mul_self_nonneg (norm h)
  have hX := norm_nonneg X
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
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects hY (eqv_refl _)) (eqv_refl _)))
    (R.le_of_eqv_of_le (norm_respects (fe4_rem_alg _ _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX hr) ?_)))
  have e1 := rem_real haa hX hUU (R.exp_nonneg u)
  have e1' : R.Le (norm X * (norm h * u * (norm h * u) * R.exp u))
      (norm h * norm h * R.ofQ (mq 2) * (R.exp (R.ofQ (mq 2) * u) * norm X)) :=
    R.le_trans e1 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm (exp_mq2 u)) (R.eqv_refl _))))
  refine R.le_trans e1' (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg haa (R.ofQ_le (ofInt_nonneg _)))
    hW) (R.le_of_eqv ?_))
  exact RE.eqv [norm h, r2 n]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq K)) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * K)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; ring

theorem uX_alg (E X : Cx) (u : R) : Eqv (ofR u * (E * X)) (E * (ofR u * X)) :=
  CE.eqv [ofR u, E, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem exp23 (u : R) : R.Eqv (R.exp (R.ofQ (mq 2) * u) * R.exp u) (R.exp (R.ofQ (mq 3) * u)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [u]
    (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq 3)) (.var 0))
    fun v => by qrv))

section HoloA

variable (a : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B)

theorem HvA_shift {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (HvA a c hc (v + h) hS' u) (exp (h * ofR u) * HvA a c hc v hS u) :=
  eqv_trans (HvA_split a hc _ hS' hu) (eqv_trans (mul_respects (eqv_trans (exp_respects
    (fe4_sh_alg v h u)) (exp_add _ _)) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) (eqv_symm (HvA_split a hc v hS hu)))))

theorem HvA_weight {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (R.exp (R.ofQ (mq k) * u) * norm (HvA a c hc v hS u))
      (norm (HvA a c hc (v + ofR (R.ofQ (mq k))) (bd_add hS (norm_ofQ_le k)) u)) :=
  R.eqv_symm (R.eqv_trans (norm_respects (HvA_shift a c hc hS _ hu)) (R.eqv_trans (norm_respects
    (mul_respects (exp_respects (fe4_rr_alg _ _)) (eqv_refl _))) (R.eqv_trans (norm_respects
      (mul_respects (exp_ofR _) (eqv_refl _))) (R.eqv_trans (norm_ofR_mul _ _)
        (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))))

/-- The decay constant of `H_{v+k}` for `‖v‖ ≤ S`. -/
abbrev hvKA (B S k : Nat) : Nat := 2 * B * KA a (S + k) * (0 + 2)

theorem HvA_wdecay {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (HvA a c hc v hS u)) (R.ofQ (mq (hvKA a B S k)) * r2 n) :=
  R.le_of_eqv_of_le (HvA_weight a c hc hS k (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu))
    (HvA_rdecay a c hc _ _ n u hu)

/-- `e^{ku} ‖u H_v(u)‖ ≤ K_{k+1} (n+1)^{−2}`. -/
theorem HvA_wdecay1 {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (ofR u * HvA a c hc v hS u))
      (R.ofQ (mq (hvKA a B S (k + 1))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hX := norm_nonneg (HvA a c hc v hS u)
  have h1 : R.Le (norm (ofR u * HvA a c hc v hS u)) (R.exp u * norm (HvA a c hc v hS u)) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.mul_le_mul_nonneg (R.le_trans
      (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_exp_self hu0)) hX)
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h1) (R.le_trans (R.le_of_eqv ?_)
    (HvA_wdecay a c hc hS (k + 1) hu))
  refine R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_trans
    (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)) (R.eqv_refl _))
  exact RE.eqv [u] (e1 := .add (.mul (.const (mq k)) (.var 0)) (.var 0))
    (e2 := .mul (.const (mq (k + 1))) (.var 0)) fun v => by qrv

/-- `‖u H_v(u)‖ ≤ K₁ (n+1)^{−2}`. -/
theorem HvA_d_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * HvA a c hc v hS u)) (R.ofQ (mq (hvKA a B S 1)) * r2 n) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [norm (ofR u * HvA a c hc v hS u)] (e1 := .var 0)
    (e2 := .mul (.const 1) (.var 0)) fun v => by qrv)) (R.mul_le_mul_nonneg (R.le_of_eqv
      (R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [u] (e1 := .mul (.const (mq 0)) (.var 0))
        (e2 := .const 0) fun v => by qrv)) R.exp_zero))) (norm_nonneg _)))
    (HvA_wdecay1 a c hc hS 0 hu)

/-- `‖u (u H_v(u))‖ ≤ K₂ (n+1)^{−2}`. -/
theorem HvA_dd_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * (ofR u * HvA a c hc v hS u))) (R.ofQ (mq (hvKA a B S 2)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have h1 : R.Le (norm (ofR u * (ofR u * HvA a c hc v hS u)))
      (R.exp (R.ofQ (mq 1) * u) * norm (ofR u * HvA a c hc v hS u)) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.mul_le_mul_nonneg (R.le_trans
      (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans (R.le_exp_self hu0) (R.le_of_eqv
        (R.eqv_symm (exp_mq1 u))))) (norm_nonneg _))
  exact R.le_trans h1 (HvA_wdecay1 a c hc hS 1 hu)

/-- **The first-order remainder of `H`.** -/
theorem HvA_rem {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (HvA a c hc (v + h) hS' u + -HvA a c hc v hS u + -((ofR u * HvA a c hc v hS u) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvKA a B S 2))) * r2 n) :=
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  rem17 hu0 (HvA_shift a c hc hS hS' hu0) hh (HvA_wdecay a c hc hS 2 hu)

/-- **The first-order remainder of `u H`.** -/
theorem HvA_rem1 {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * HvA a c hc (v + h) hS' u + -(ofR u * HvA a c hc v hS u) +
        -((ofR u * (ofR u * HvA a c hc v hS u)) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvKA a B S (2 + 1)))) * r2 n) :=
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  rem17 hu0 (eqv_trans (mul_respects (eqv_refl _) (HvA_shift a c hc hS hS' hu0)) (uX_alg _ _ u)) hh
    (HvA_wdecay1 a c hc hS 2 hu)

/-! ## The unit pieces -/

/-- `H_v` with the canonical bound `‖v‖ ≤ cxM v`. -/
abbrev HVA (v : Cx) (u : R) : Cx := HvA a c hc v (norm_le_cxM v) u

theorem HVA_bd0 (v : Cx) (u : R) (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (HVA a c hc v u)) (R.ofQ (mq (hvKA a B (cxM v) 0))) :=
  R.le_trans (HvA_rdecay a c hc v (norm_le_cxM v) 0 u (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) hu))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv []
      (e1 := .mul (.const (mq (2 * B * KA a (cxM v) * (0 + 2)))) (.const 1))
      (e2 := .const (mq (hvKA a B (cxM v) 0))) fun v => by qringc)))

theorem HVA_bd1 (v : Cx) (n : Nat) (t : R) :
    R.Le (norm (ofR (R.ofQ (mq n) + R.clampQ 0 1 t) * HVA a c hc v (R.ofQ (mq n) + R.clampQ 0 1 t)))
      (R.ofQ (mq ((n + 1) * hvKA a B (cxM v) 0))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (ofR_arg_bd n t) (HVA_bd0 a c hc v _ (argR_nonneg n t))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (n + 1))) (.const (mq (hvKA a B (cxM v) 0))))
      (e2 := .const (mq ((n + 1) * hvKA a B (cxM v) 0))) fun _ => by
        simp only [RE.ev]; generalize hvKA a B (cxM v) 0 = K; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring)))

/-- `∫_n^{n+1} H_v`. -/
def hvPA (v : Cx) (n : Nat) : Cx := hpiece (HVA a c hc v) (HvA_locuc a c hc v (norm_le_cxM v)) n

/-- The modulus of `u H_v(u)` on `[n, n+1]`. -/
abbrev uHA_uc (v : Cx) (n : Nat) :=
  uc_mul (ofR_uc _) (pc_uc (HvA_locuc a c hc v (norm_le_cxM v)) (argR_abs n))
    (fun t _ => ofR_arg_bd n t) (fun t _ => HVA_bd0 a c hc v _ (argR_nonneg n t))

/-- `∫_n^{n+1} u H_v(u) du`. -/
def hvPdA (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HVA a c hc v (R.ofQ (mq n) + R.clampQ 0 1 τ))
    (uHA_uc a c hc v n) q_abs0 q_abs1

/-- `∫_n^{n+1} u² H_v(u) du`. -/
def hvPddA (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) *
      (ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HVA a c hc v (R.ofQ (mq n) + R.clampQ 0 1 τ)))
    (uc_mul (ofR_uc _) (uHA_uc a c hc v n) (fun t _ => ofR_arg_bd n t) (fun t _ => HVA_bd1 a c hc v n t))
    q_abs0 q_abs1

theorem hvPA_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPA a c hc v n) (2 * hvKA a B S 0) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvKA a B S 0)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  show R.Le (norm (hvPA a c hc v n)) _
  unfold hvPA hpiece
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (HvA_congr a c hc (eqv_refl v) _ hv _)) (HvA_rdecay a c hc v hv n _ (argR_ge n τ)))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPdA_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPdA a c hc v n) (2 * hvKA a B S 1) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvKA a B S 1)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (HvA_congr a c hc (eqv_refl v) _ hv _)))
    (HvA_d_bd a c hc hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPddA_bound {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPddA a c hc v n) (2 * hvKA a B S 2) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvKA a B S 2)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (HvA_congr a c hc (eqv_refl v) _ hv _))))
    (HvA_dd_bd a c hc hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPA_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvPA a c hc (s + h) n + -hvPA a c hc s n + -(hvPdA a c hc s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvKA a B S 2)))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvKA a B S 2))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvPA hvPdA hpiece
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (HvA_congr a c hc (eqv_refl _) _ hsh _) (neg_respects (HvA_congr a c hc (eqv_refl _) _ hs _)))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (HvA_congr a c hc (eqv_refl _) _ hs _))
        (eqv_refl _))))) ?_
  exact HvA_rem a c hc hs hsh hh1 (argR_ge n τ)

theorem hvPdA_rem (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvPdA a c hc (s + h) n + -hvPdA a c hc s n + -(hvPddA a c hc s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvKA a B S (2 + 1))))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvKA a B S (2 + 1)))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvPdA hvPddA
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (mul_respects (eqv_refl _) (HvA_congr a c hc (eqv_refl _) _ hsh _))
    (neg_respects (mul_respects (eqv_refl _) (HvA_congr a c hc (eqv_refl _) _ hs _))))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (HvA_congr a c hc (eqv_refl _) _ hs _))) (eqv_refl _))))) ?_
  exact HvA_rem1 a c hc hs hsh hh1 (argR_ge n τ)

abbrev IvAω (B S k : Nat) : Nat := 2 * (2 * hvKA a B S 2) * (0 + 2) * (k + 1) + 0
abbrev IvAω' (B S k : Nat) : Nat := 2 * (2 * hvKA a B S (2 + 1)) * (0 + 2) * (k + 1) + 0

theorem IvPA_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => hvPA a c hc v n) (fun _ hv => hvPA_bound a c hc hv) v hv)
      (fun v hv => sF' (fun n v => hvPdA a c hc v n) (fun _ hv => hvPdA_bound a c hc hv) v hv)
      (IvAω a B S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvPA a c hc v n) (fun n v => hvPdA a c hc v n)
    (fun _ hv => hvPA_bound a c hc hv) (fun _ hv => hvPdA_bound a c hc hv) (hvPA_rem a c hc S)

theorem IvPdA_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v hv => sF (fun n v => hvPdA a c hc v n) (fun _ hv => hvPdA_bound a c hc hv) v hv)
      (fun v hv => sF' (fun n v => hvPddA a c hc v n) (fun _ hv => hvPddA_bound a c hc hv) v hv)
      (IvAω' a B S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvPdA a c hc v n) (fun n v => hvPddA a c hc v n)
    (fun _ hv => hvPdA_bound a c hc hv) (fun _ hv => hvPddA_bound a c hc hv) (hvPdA_rem a c hc S)

/-! ## `I`, `I'`, `I''` -/

/-- `I(v)` with the canonical bound. -/
def IvCA (v : Cx) : Cx := IvA a c hc v (norm_le_cxM v)

/-- **`I'(v) = ∫_0^∞ u e^{vu} Ψ(u) du`**. -/
def IvCA' (v : Cx) : Cx := dLim (fun n => hvPdA a c hc v n) (hvPdA_bound a c hc (norm_le_cxM v))

/-- **`I''(v) = ∫_0^∞ u² e^{vu} Ψ(u) du`**. -/
def IvCA'' (v : Cx) : Cx := dLim (fun n => hvPddA a c hc v n) (hvPddA_bound a c hc (norm_le_cxM v))

theorem IvCA_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvCA a c hc v) (IvCA a c hc v') :=
  IvA_congr a c hc e _ _

theorem IvCA'_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvCA' a c hc v) (IvCA' a c hc v') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun _ =>
    mul_respects (eqv_refl _) (HvA_congr a c hc e _ _ _)

theorem IvCA''_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvCA'' a c hc v) (IvCA'' a c hc v') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun _ =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (HvA_congr a c hc e _ _ _))

theorem IvCA_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvCA a c hc v) (fun v _ => IvCA' a c hc v) (IvAω a B S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvPA_hasDeriv a c hc S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

theorem IvCA'_hasDeriv (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvCA' a c hc v) (fun v _ => IvCA'' a c hc v) (IvAω' a B S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvPdA_hasDeriv a c hc S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IvAB' (B S : Nat) : Nat := 2 * hvKA a B S 1 * (0 + 2) + 2
abbrev IvAB'' (B S : Nat) : Nat := 2 * hvKA a B S 2 * (0 + 2) + 2

theorem IvCA'_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvCA' a c hc v)) (R.ofQ (mq (IvAB' a B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPdA_bound a c hc hv) fun n => eqv_refl _)) (dLim_bd _)

theorem IvCA''_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvCA'' a c hc v)) (R.ofQ (mq (IvAB'' a B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPddA_bound a c hc hv) fun n => eqv_refl _)) (dLim_bd _)

/-! ## The completed function of sign `+1` and its derivatives -/

/-- **`Λ(w) = I(w) + I(2 − w)`** (root number `+1`). -/
def LamTwo (w : Cx) : Cx := IvCA a c hc w + IvCA a c hc (two + -w)

/-- **`Λ'(w) = I'(w) − I'(2 − w)`**. -/
def LamTwo' (w : Cx) : Cx := IvCA' a c hc w + -IvCA' a c hc (two + -w)

/-- **`Λ''(w) = I''(w) + I''(2 − w)`**. -/
def LamTwo'' (w : Cx) : Cx := IvCA'' a c hc w + IvCA'' a c hc (two + -w)

/-- **`Λ(2 − w) = Λ(w)`.** -/
theorem LamTwo_symm (w : Cx) : Eqv (LamTwo a c hc (two + -w)) (LamTwo a c hc w) :=
  eqv_trans (add_respects (eqv_refl _) (IvCA_respects a c hc (two_inv w)))
    (CE.eqv [IvCA a c hc w, IvCA a c hc (two + -w)] (e1 := .add (.var 1) (.var 0))
      (e2 := .add (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering))

theorem lamTd_alg (x y : Cx) : Eqv (x + y * -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (x + -y) :=
  CE.eqv [x, y] (e1 := .add (.var 0) (.mul (.var 1) (.neg (.mul (.const 1) (.const 1)))))
    (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)

/-- **`Λ' = I'(w) − I'(2 − w)` is the derivative of `Λ`** on every disk. -/
theorem LamTwo_hasDeriv (S : Nat) :
    ∃ ω : Nat → Nat, HasDerivOnD (Ball S) (fun w _ => LamTwo a c hc w) (fun w _ => LamTwo' a c hc w) ω := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvCA_hasDeriv a c hc (2 + S))
    (fun e => IvCA_respects a c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvAB' a B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvCA'_bd a c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, hasDerivOnD_congr (hasDerivOnD_congrG (addD (IvCA_hasDeriv a c hc S) h)
    fun z _ => lamTd_alg _ _) fun _ _ => eqv_refl _⟩

/-- **`Λ'' = I''(w) + I''(2 − w)` is the derivative of `Λ'`** on every disk. -/
theorem LamTwo'_hasDeriv (S : Nat) :
    ∃ ω : Nat → Nat, HasDerivOnD (Ball S) (fun w _ => LamTwo' a c hc w) (fun w _ => LamTwo'' a c hc w) ω := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvCA'_hasDeriv a c hc (2 + S))
    (fun e => IvCA'_respects a c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvAB'' a B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvCA''_bd a c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, hasDerivOnD_congr (hasDerivOnD_congrG (addD (IvCA'_hasDeriv a c hc S) (negD h))
    fun z _ => lam8d_alg _ _) fun _ _ => eqv_refl _⟩

/-- **`Λ'(1) = 0`** (`Λ(2 − w) = Λ(w)` makes `Λ'` odd about `1`). -/
theorem LamTwo'_one : Eqv (LamTwo' a c hc oneB) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (IvCA'_respects a c hc two_one_B)))
    (CE.eqv [IvCA' a c hc oneB] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      (fun v => by cering) (fun v => by cering))

/-- **`Λ''(1) = 2 I''(1)`.** -/
theorem LamTwo''_one : Eqv (LamTwo'' a c hc oneB) (IvCA'' a c hc oneB + IvCA'' a c hc oneB) :=
  add_respects (eqv_refl _) (IvCA''_respects a c hc two_one_B)

end HoloA

end TDLean.Millennium.BSD.MCx
