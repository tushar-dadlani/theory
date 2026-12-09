/-
  TDLean.Millennium.BSDCubeDer2nd1 -- **the second derivative `Λ''` at an arbitrary scale `sc : ScaleE`, and
  `I''(1)` termwise** (choice-free `L''(E, 1)` for the cube sums `x³ + y³ = p`, `p ≡ 1 (mod 9)`, part 1).

  The rank-2 pipeline `BSD17LTwoCx2`/`BSD17LTwoCx3` (shift scale `log(a+1)`) ported to an arbitrary `sc : ScaleE`
  (`BSDeMellin1–3`, `BSDCubeDer1`), for `Λ(w) = I(w) + ε I(2 − w)` (`LamPE sc ε c hc`):
  * `IvCPE'' sc c hc v = ∫_0^∞ u² e^{vu} Ψ(u) du`, and **`IvCPE'_hasDerivE`**: `I'` has the derivative `I''` on
    every disk (term-by-term differentiation of the unit pieces `∫_n^{n+1} u H_v(u) du`);
  * **`LamPEDD`**: `Λ''(w) = I''(w) + ε I''(2 − w)`, and **`LamPED_hasDerivD`**: `Λ' = LamPED` has the
    derivative `Λ''` on every disk;
  * **`LamPED_one_plus`**: for `ε = +1`, `Λ'(1) = 0`; **`LamPEDD_one`**: for `ε = +1`, `Λ''(1) = 2 I''(1)`;
  * `gD2PE sc c m u = |u|² c(m+1) e^{|u| − λₘ e^{|u|}}`: product bound, local uniform continuity, and
    **`IvCPE''_tsum`**: `I''(1) = Σₘ ∫_0^∞ gD2PE sc c m`; `gD2PE_real`: the integrand is real.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDer1
import TDLean.Millennium.BSD17LTwoCx3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

section HoloP2

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- `e^{ku} ‖u H_v(u)‖ ≤ K_{k+1} (n+1)^{−2}`. -/
theorem HvP_wdecay1E {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (k : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (R.ofQ (mq k) * u) * norm (ofR u * HvPE sc c hc v hS u))
      (R.ofQ (mq (hvKPE sc B S (k + 1))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hX := norm_nonneg (HvPE sc c hc v hS u)
  have h1 : R.Le (norm (ofR u * HvPE sc c hc v hS u)) (R.exp u * norm (HvPE sc c hc v hS u)) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.mul_le_mul_nonneg (R.le_trans
      (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_exp_self hu0)) hX)
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h1) (R.le_trans (R.le_of_eqv ?_)
    (HvP_wdecayE sc c hc hS (k + 1) hu))
  refine R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_trans
    (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)) (R.eqv_refl _))
  exact RE.eqv [u] (e1 := .add (.mul (.const (mq k)) (.var 0)) (.var 0))
    (e2 := .mul (.const (mq (k + 1))) (.var 0)) fun v => by qrv

/-- `‖u (u H_v(u))‖ ≤ K₂ (n+1)^{−2}`. -/
theorem HvP_dd_bdE {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * (ofR u * HvPE sc c hc v hS u))) (R.ofQ (mq (hvKPE sc B S 2)) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have h1 : R.Le (norm (ofR u * (ofR u * HvPE sc c hc v hS u)))
      (R.exp (R.ofQ (mq 1) * u) * norm (ofR u * HvPE sc c hc v hS u)) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.mul_le_mul_nonneg (R.le_trans
      (R.le_of_eqv (R.abs_of_nonneg hu0)) (R.le_trans (R.le_exp_self hu0) (R.le_of_eqv
        (R.eqv_symm (exp_mq1 u))))) (norm_nonneg _))
  exact R.le_trans h1 (HvP_wdecay1E sc c hc hS 1 hu)

/-- **The first-order remainder of `u H`.** -/
theorem HvP_rem1E {v h : Cx} {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm (v + h)) (R.ofQ (mq S'))) (hh : R.Le (norm h) (R.ofQ 1)) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (ofR u * HvPE sc c hc (v + h) hS' u + -(ofR u * HvPE sc c hc v hS u) +
        -((ofR u * (ofR u * HvPE sc c hc v hS u)) * h)))
      ((norm h * norm h * R.ofQ (mq (2 * hvKPE sc B S (2 + 1)))) * r2 n) :=
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  rem17 hu0 (eqv_trans (mul_respects (eqv_refl _) (HvP_shiftE sc c hc hS hS' hu0)) (uX_alg _ _ u)) hh
    (HvP_wdecay1E sc c hc hS 2 hu)

theorem HVP_bd1E (v : Cx) (n : Nat) (t : R) :
    R.Le (norm (ofR (R.ofQ (mq n) + R.clampQ 0 1 t) * HVPE sc c hc v (R.ofQ (mq n) + R.clampQ 0 1 t)))
      (R.ofQ (mq ((n + 1) * hvKPE sc B (cxM v) 0))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (ofR_arg_bd n t) (HVP_bd0E sc c hc v _ (argR_nonneg n t))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (n + 1))) (.const (mq (hvKPE sc B (cxM v) 0))))
      (e2 := .const (mq ((n + 1) * hvKPE sc B (cxM v) 0))) fun _ => by
        simp only [RE.ev]; generalize hvKPE sc B (cxM v) 0 = K; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring)))

/-- `∫_n^{n+1} u² H_v(u) du`. -/
def hvPddPE (v : Cx) (n : Nat) : Cx :=
  intI (fun τ => ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) *
      (ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * HVPE sc c hc v (R.ofQ (mq n) + R.clampQ 0 1 τ)))
    (uc_mul (ofR_uc _) (uc_mul (ofR_uc _) (pc_uc (HvP_locucE sc c hc v (norm_le_cxM v)) (argR_abs n))
      (fun t _ => ofR_arg_bd n t) (fun t _ => HVP_bd0E sc c hc v _ (argR_nonneg n t)))
      (fun t _ => ofR_arg_bd n t) (fun t _ => HVP_bd1E sc c hc v n t))
    q_abs0 q_abs1

theorem hvPddP_boundE {S : Nat} {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq S))) :
    DBound (fun n => hvPddPE sc c hc v n) (2 * hvKPE sc B S 2) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (hvKPE sc B S 2)) * r2 n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => R.le_of_eqv_of_le
    (norm_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (HvP_congrE sc c hc (eqv_refl v) _ hv _))))
    (HvP_dd_bdE sc c hc hv (argR_ge n τ))) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

theorem hvPdP_remE (S : Nat) : ∀ n s h, Ball S s → Ball S (s + h) →
    R.Le (norm h) (R.ofQ (invSucc 0)) →
    R.Le (norm (hvPdPE sc c hc (s + h) n + -hvPdPE sc c hc s n + -(hvPddPE sc c hc s n * h)))
      ((norm h * norm h * R.ofQ (mq (2 * (2 * hvKPE sc B S (2 + 1))))) * r2 n) := fun n s h hs hsh hh => by
  have hC : R.Le (R.ofQ 0) ((norm h * norm h * R.ofQ (mq (2 * hvKPE sc B S (2 + 1)))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
      (R.rpow_nonneg _ n)
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
  unfold hvPdPE hvPddPE
  refine R.le_trans (piece_rem_g _ _ _ h hC fun τ => ?_) (R.le_of_eqv (two_C' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (mul_respects (eqv_refl _) (HvP_congrE sc c hc (eqv_refl _) _ hsh _))
    (neg_respects (mul_respects (eqv_refl _) (HvP_congrE sc c hc (eqv_refl _) _ hs _))))
      (neg_respects (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (HvP_congrE sc c hc (eqv_refl _) _ hs _))) (eqv_refl _))))) ?_
  exact HvP_rem1E sc c hc hs hsh hh1 (argR_ge n τ)

/-- The derivative modulus of `I'`. -/
abbrev IvPωE2 (B S k : Nat) : Nat := 2 * (2 * hvKPE sc B S (2 + 1)) * (0 + 2) * (k + 1) + 0

theorem IvPdP_hasDerivE (S : Nat) :
    HasDerivOnD (Ball S)
      (fun v hv => sF (fun n v => hvPdPE sc c hc v n) (fun _ hv => hvPdP_boundE sc c hc hv) v hv)
      (fun v hv => sF' (fun n v => hvPddPE sc c hc v n) (fun _ hv => hvPddP_boundE sc c hc hv) v hv)
      (IvPωE2 sc B S) :=
  series_hasDeriv (D := Ball S) (fun n v => hvPdPE sc c hc v n) (fun n v => hvPddPE sc c hc v n)
    (fun _ hv => hvPdP_boundE sc c hc hv) (fun _ hv => hvPddP_boundE sc c hc hv) (hvPdP_remE sc c hc S)

/-- **`I''(v) = ∫_0^∞ u² e^{vu} Ψ(u) du`**. -/
def IvCPE'' (v : Cx) : Cx := dLim (fun n => hvPddPE sc c hc v n) (hvPddP_boundE sc c hc (norm_le_cxM v))

theorem IvCPE'_respectsE {v v' : Cx} (e : Eqv v v') : Eqv (IvCPE' sc c hc v) (IvCPE' sc c hc v') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun _ =>
    mul_respects (eqv_refl _) (HvP_congrE sc c hc e _ _ _)

theorem IvCPE''_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvCPE'' sc c hc v) (IvCPE'' sc c hc v') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun _ =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (HvP_congrE sc c hc e _ _ _))

/-- **`I'` has the derivative `I''`** on every disk. -/
theorem IvCPE'_hasDerivE (S : Nat) :
    HasDerivOnD (Ball S) (fun v _ => IvCPE' sc c hc v) (fun v _ => IvCPE'' sc c hc v) (IvPωE2 sc B S) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (IvPdP_hasDerivE sc c hc S) fun v hv =>
    dLim_congr _ _ fun n => eqv_refl _) fun v hv => dLim_congr _ _ fun n => eqv_refl _

abbrev IvBPE'' (B S : Nat) : Nat := 2 * hvKPE sc B S 2 * (0 + 2) + 2

theorem IvCE''_bd {S : Nat} {v : Cx} (hv : Ball S v) :
    R.Le (norm (IvCPE'' sc c hc v)) (R.ofQ (mq (IvBPE'' sc B S))) :=
  R.le_of_eqv_of_le (norm_respects (dLim_congr _ (hvPddP_boundE sc c hc hv) fun n => eqv_refl _)) (dLim_bd _)

end HoloP2

/-! ## `Λ''` -/

section DDPE

variable (sc : ScaleE) (ε : Int) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`Λ''(w) = I''(w) + ε I''(2 − w)`** at the scale `sc`. -/
def LamPEDD (w : Cx) : Cx := IvCPE'' sc c hc w + ofZ ε * IvCPE'' sc c hc (two + -w)

theorem lamPdd_alg (a b e : Cx) : Eqv (a + -(e * (b * -(ofR (R.ofQ 1) * ofR (R.ofQ 1))))) (a + e * b) :=
  CE.eqv [a, b, e] (e1 := .add (.var 0) (.neg (.mul (.var 2) (.mul (.var 1) (.neg (.mul (.const 1) (.const 1)))))))
    (e2 := .add (.var 0) (.mul (.var 2) (.var 1))) (fun v => by cering) (fun v => by cering)

/-- **`Λ' = LamPED` has the derivative `Λ''`** on every disk `‖w‖ ≤ S`, with an explicit modulus. -/
theorem LamPED_hasDerivD (S : Nat) :
    ∃ ω : Nat → Nat, HasDerivOnD (Ball S) (fun w _ => LamPED sc ε c hc w) (fun w _ => LamPEDD sc ε c hc w) ω := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvCPE'_hasDerivE sc c hc (2 + S))
    (fun e => IvCPE'_respectsE sc c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvBPE'' sc B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvCE''_bd sc c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, hasDerivOnD_congr (hasDerivOnD_congrG (addD (IvCPE'_hasDerivE sc c hc S)
    (negD (cmulD h (ofZ ε) (norm_le_cxM _)))) fun z _ => lamPdd_alg _ _ _) fun _ _ => eqv_refl _⟩

/-- **`Λ'(1) = 0`** for the root number `ε = +1`. -/
theorem LamPED_one_plus : Eqv (LamPED sc 1 c hc oneB) (ofR (R.ofQ 0)) := by
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects ofZ_one
    (IvCPE'_respectsE sc c hc two_one_B)))) ?_
  exact CE.eqv [IvCPE' sc c hc oneB] (e1 := .add (.var 0) (.neg (.mul (.const 1) (.var 0)))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-- **`Λ''(1) = 2 I''(1)`** for the root number `ε = +1`. -/
theorem LamPEDD_one : Eqv (LamPEDD sc 1 c hc oneB) (IvCPE'' sc c hc oneB + IvCPE'' sc c hc oneB) := by
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects ofZ_one (IvCPE''_respects sc c hc two_one_B))) ?_
  exact CE.eqv [IvCPE'' sc c hc oneB] (e1 := .add (.var 0) (.mul (.const 1) (.var 0)))
    (e2 := .add (.var 0) (.var 0)) (fun v => by cering) (fun v => by cering)

end DDPE

/-! ## `I''(1)` termwise -/

section G2PE

variable (sc : ScaleE)

/-- `|u|² c(m+1) e^{|u| − λₘ e^{|u|}}`. -/
abbrev gD2PE (c : Nat → Int) (m : Nat) (u : R) : Cx := ofR (R.abs u) * gDPE sc c m u

theorem gD2PE_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gD2PE sc c m u)) (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) *
      R.exp (R.ofQ (mq 3) * R.abs u + -(R.exp (LbPE sc m) * R.exp (R.abs u))))) := by
  show R.Le (norm (ofR (R.abs u) * gDPE sc c m u)) _
  have ht : R.Le (R.ofQ 0) (R.abs u) := R.abs_nonneg u
  have hn := gDPE_norm sc hc m u
  generalize gDPE sc c m u = G at hn ⊢
  generalize R.abs u = t at ht hn ⊢
  generalize R.exp (LbPE sc m) * R.exp t = Y at hn ⊢
  exact R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
    (R.le_of_eqv (R.abs_of_nonneg ht)) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' ht hn)
      (tmulE ht B m 2 Y)))

theorem gD2PE_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) : TPB (gD2PE sc c) (2 * B * KPE sc 3) 0 :=
  fun m n u hu => R.le_trans (gD2PE_norm sc hc m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBP_rightE sc (S := 3) (R.le_refl _) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem gDPE_bd {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gDPE sc c m u)) (R.ofQ (mq (2 * B * KPE sc 2))) := by
  refine R.le_trans (gDPE_norm sc hc m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (thBP_rightE sc (S := 2) (n := 0) (R.le_refl _) (R.le_trans (R.ofQ_le (ofInt_nonneg 0))
      (R.abs_nonneg u))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rr_le1 m)))) (R.le_of_eqv ?_))
  exact mulK_one _ _

abbrev gD2PωE (c : Nat → Int) (B : Nat) (m : Nat) : Nat → Nat → Nat := fun A k =>
  (fun _ j => j) A ((2 * B * KPE sc 2) * (2 * k + 1 + 1)) + gDPωE sc c B m A (A * (2 * k + 1 + 1))

theorem gD2PE_locuc {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) :
    LocUC (gD2PE sc c m) (gD2PωE sc c B m) :=
  by have h := locuc_mulA ofR_abs_locuc (gDPE_locuc sc hc m) ofR_abs_bd (gDPE_bd sc hc m)
     exact h

section T2PE

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`Σₘ gD2PE sc c m (u) = u (u H₁(u))`** for `u ≥ 0`. -/
theorem gD2PE_tsum {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (tsumF (gD2PE sc c) (gD2PE_tpb sc hc) u) (ofR u * (ofR u * HVPE sc c hc oneB u)) := by
  unfold HVPE HvPE tsumR tsumF
  refine eqv_trans (dLim_congr _ (DBound_cmul (ofR u) (DBound_cmul (ofR u)
    (rpb_dbound (hBP_rpbE sc hc (norm_le_cxM oneB)) u))) fun m => ?_)
    (eqv_trans (dLim_cmul _ (DBound_cmul (ofR u) (rpb_dbound (hBP_rpbE sc hc (norm_le_cxM oneB)) u)) _)
      (mul_respects (eqv_refl _) (dLim_cmul _ _ _)))
  have e := ofR_respects' (R.abs_of_nonneg hu)
  have h := mul_respects e (mul_respects e (locuc_respects (thBcP_locucE sc c oneB m)
    (R.eqv_trans (R.abs_of_nonneg hu) (R.eqv_symm (R.rpos_of_nonneg hu)))))
  exact h

/-- The `m`-th term `∫_0^∞ u² c(m+1) e^{u − λₘ eᵘ} du`. -/
abbrev termD2PE (m : Nat) : Cx := HInt (gD2PE sc c m) (gD2PE_locuc sc hc m) (rdecay_m (gD2PE_tpb sc hc) m)

/-- **`I''(1) = Σₘ ∫_0^∞ u² c(m+1) e^{u − λₘ eᵘ} du`.** -/
theorem IvCPE''_tsum :
    Eqv (IvCPE'' sc c hc oneB) (dLim (termD2PE sc c hc) (hint_dbound (gD2PE_locuc sc hc) (gD2PE_tpb sc hc))) := by
  refine eqv_trans ?_ (HInt_tsum (gD2PE_locuc sc hc) (gD2PE_tpb sc hc))
  unfold IvCPE'' HInt
  exact dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => eqv_symm (gD2PE_tsum sc c hc (argR_nonneg n τ))

end T2PE

theorem ofR_mulD2 (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc,
    RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
      fun v => by qrc⟩

/-- `gD2PE sc c m u = c(m+1) |u|² e^{|u| − λₘ e^{|u|}}` is real. -/
theorem gD2PE_real (c : Nat → Int) (m : Nat) (u : R) :
    Eqv (gD2PE sc c m u) (ofR (R.ofQ (ofInt (c (m + 1))) *
      (R.abs u * (R.abs u * R.exp (R.abs u + -(R.exp (LbPE sc m) * R.exp (R.abs u))))))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (gDPE_real sc c m u)) ?_
  generalize R.abs u * R.exp (R.abs u + -(R.exp (LbPE sc m) * R.exp (R.abs u))) = X
  refine eqv_trans (ofR_mulD2 _ _) (ofR_respects' ?_)
  exact RE.eqv [R.abs u, X] (e1 := .mul (.var 0) (.mul (.const (ofInt (c (m + 1)))) (.var 1)))
    (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.var 1))) fun v => by qrc

end G2PE

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.IvCPE'_hasDerivE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCPE'_hasDerivE

/-- info: 'TDLean.Millennium.BSD.MCx.LamPED_hasDerivD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPED_hasDerivD

/-- info: 'TDLean.Millennium.BSD.MCx.LamPED_one_plus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPED_one_plus

/-- info: 'TDLean.Millennium.BSD.MCx.LamPEDD_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPEDD_one

/-- info: 'TDLean.Millennium.BSD.MCx.IvCPE''_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCPE''_tsum

/-- info: 'TDLean.Millennium.BSD.MCx.gD2PE_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD2PE_real
