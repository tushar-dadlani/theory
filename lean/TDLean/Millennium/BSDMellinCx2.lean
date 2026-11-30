/-
  TDLean.Millennium.BSDMellinCx2 -- **BSD-3: the theta function `Φ` of `y² = x³ − x`, its half-line integrals and
  the fold** (choice-free continuation of `L(E, s)`, part 2).

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`), with `β = 2π/√32 = e^{lB}`:
  * **`Phi c u = Σ_{m≥0} c(m+1) e^{−β(m+1)e^u}`**, i.e. `Φ(u) = Σ_{n≥1} cₙ e^{−βn e^u}`, defined for every real
    `u`; the Mellin integrand splits as `Σ_m c(m+1) e^{wu − β(m+1)e^u} = e^{wu} Φ(u)` (`tsumF_splitB`);
  * `Hv c v u = e^{vu⁺} Φ(u⁺)` and **`Iv c v = ∫_0^∞ e^{vu} Φ(u) du`**, defined for **every** `v` (`hB_rpb`: the
    right product bound holds for any `v`, `‖v‖ ≤ S`);
  * **`foldB`**: if `Φ(−u) = e^{2u} Φ(u)` for every real `u` (the theta transformation, a hypothesis here), then
    for `Re w ≥ 3 + 1/(j+1)`, `∫_ℝ Σ_m c(m+1) e^{wu − β(m+1)e^u} du = I(w) + I(2 − w)`;
  * for `E = W32`: `aN_W32_bd` (`|aₙ| ≤ 256 n`, from the divisor bound `aN_pow_le`), `PhiE = Phi (aN W32)`, and
    **`mellin_W32`**: `∫_ℝ e^{wu} Φ(u) du = (√32/2π)^w Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)`, with `L(E, w)` the
    tower series `Lsharp W32 0 0` (unconditional).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDMellinCx1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The theta function `Φ` -/

/-- `c(m+1) e^{−β(m+1)e^u}`. -/
abbrev qB (c : Nat → Int) (u : R) (m : Nat) : Cx := ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u))

theorem thBc_split (c : Nat → Int) (w : Cx) (m : Nat) (t : R) :
    Eqv (thBc c w m t) (exp (w * ofR t) * qB c t m) :=
  eqv_trans (mul_respects (eqv_refl _) (exp_add _ _))
    (CE.eqv [ofZ (c (m + 1)), exp (w * ofR t), exp (-ofR (R.exp (Lb m) * R.exp t))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering))

/-- The reference exponent `w = 4`. -/
abbrev w4 : Cx := ofR (R.ofQ (mq 4))

theorem sig4 : SigB 0 w4 := R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)

theorem nrm4 : R.Le (norm w4) (R.ofQ (mq 4)) := norm_ofQ_le 4

theorem qB_eqv (c : Nat → Int) (u : R) (m : Nat) :
    Eqv (exp (-(w4 * ofR u)) * thBc c w4 m u) (qB c u m) :=
  eqv_trans (mul_respects (eqv_refl _) (thBc_split c w4 m u)) (expneg_cancel _ _)

theorem qB_dbound {c : Nat → Int} {B : Nat} (hc : CBd c B) (u : R) :
    DBound (qB c u) (cxM (exp (-(w4 * ofR u))) * (2 * B * tbK 0 4)) 0 := fun m =>
  R.le_of_eqv_of_le (norm_respects (eqv_symm (qB_eqv c u m)))
    (DBound_cmul (exp (-(w4 * ofR u))) (tpb_dbound (thBc_tpb hc sig4 nrm4) u) m)

/-- **`Φ(u) = Σ_{n≥1} cₙ e^{−βn e^u}`**, `β = e^{lB} = 2π/√32`, for every real `u`. -/
def Phi (c : Nat → Int) {B : Nat} (hc : CBd c B) (u : R) : Cx := dLim (qB c u) (qB_dbound hc u)

theorem Phi_respects (c : Nat → Int) {B : Nat} (hc : CBd c B) {u u' : R} (h : R.Eqv u u') :
    Eqv (Phi c hc u) (Phi c hc u') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (exp_respects (neg_respects (ofR_respects'
    (R.mul_respects (R.eqv_refl _) (R.exp_respects h)))))

/-- **The Mellin integrand splits**: `Σ_m c(m+1) e^{wt − β(m+1)e^t} = e^{wt} Φ(t)`. -/
theorem tsumF_splitB {c : Nat → Int} {B : Nat} (hc : CBd c B) {w : Cx} {K j : Nat} (hP : TPB (thBc c w) K j)
    (t : R) : Eqv (tsumF (thBc c w) hP t) (exp (w * ofR t) * Phi c hc t) := by
  unfold tsumF Phi
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (w * ofR t)) (qB_dbound hc t)) fun m => thBc_split c w m t)
    (dLim_cmul _ _ _)

/-! ## The half-line integrals -/

/-- `c(m+1) e^{vu⁺ − β(m+1)e^{u⁺}}`. -/
abbrev hB (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBc c v m (R.rpos u)

/-- **The right product bound for every `v`** with `‖v‖ ≤ S`. -/
theorem hB_rpb {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx} (hS : R.Le (norm v) (R.ofQ (mq S))) :
    RPB (hB c v) (2 * B * fact (S + 3)) 0 := fun m n u hu =>
  R.le_trans (thBc_norm hc v m (R.rpos u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thB_right (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem hB_locuc (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (hB c v m) (thBcω c v m) :=
  locuc_rpos (f := thBc c v m) (thBc_locuc c v m)

/-- **`H_v(u) = e^{vu⁺} Φ(u⁺)`** as a series. -/
def Hv (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (u : R) :
    Cx :=
  tsumR (hB c v) (hB_rpb hc hS) u

theorem Hv_locuc (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) :
    LocUC (Hv c hc v hS) (fun A k => ωS (thBcω c v) (dμ (2 * B * fact (S + 3)) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_tsumR (fun m => hB_locuc c v m) (hB_rpb hc hS)

theorem Hv_rdecay (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : RDecay (Hv c hc v hS) (2 * B * fact (S + 3) * (0 + 2)) :=
  rdecay_tsumR (hB_rpb hc hS)

/-- **`I(v) = ∫_0^∞ e^{vu} Φ(u) du`**, defined for every `v`. -/
def Iv (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) : Cx :=
  HInt (Hv c hc v hS) (Hv_locuc c hc v hS) (Hv_rdecay c hc v hS)

theorem thB_respects_w {v v' : Cx} (e : Eqv v v') (m : Nat) (u : R) : Eqv (thB v m u) (thB v' m u) :=
  exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

/-- `H_v(u)` does not depend on the bound used to build it, and respects `v ≈ v'`. -/
theorem Hv_congr (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) :
    Eqv (Hv c hc v hS u) (Hv c hc v' hS' u) :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (thB_respects_w e m _)

/-- `I(v)` does not depend on the bound `S`, and respects `v ≈ v'`. -/
theorem Iv_congr (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) :
    Eqv (Iv c hc v hS) (Iv c hc v' hS') :=
  HInt_congr _ _ _ _ fun u => Hv_congr c hc e hS hS' u

/-- **`H_v(u) = e^{vu} Φ(u)`** for `u ≥ 0`. -/
theorem Hv_split {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    {u : R} (hu : R.Le (R.ofQ 0) u) : Eqv (Hv c hc v hS u) (exp (v * ofR u) * Phi c hc u) := by
  unfold Hv tsumR Phi
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) (qB_dbound hc u)) fun m =>
    eqv_trans (locuc_respects (thBc_locuc c v m) (R.rpos_of_nonneg hu)) (thBc_split c v m u))
    (dLim_cmul _ _ _)

/-! ## The fold -/

/-- `2`. -/
abbrev two : Cx := ofR (R.ofQ (mq 2))

theorem norm_two_le : R.Le (norm two) (R.ofQ (mq 2)) := norm_ofQ_le 2

theorem norm_twow {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (two + -w)) (R.ofQ (mq (2 + S))) :=
  bd_add norm_two_le (bd_neg hS)

theorem fold_alg (w : Cx) (u : R) :
    Eqv (w * ofR (-u) + ofR (R.ofQ (mq 2) * u)) ((two + -w) * ofR u) :=
  ⟨RE.eqv [w.re, w.im, u]
      (e1 := .add (.add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.const 0))))
        (.mul (.const (mq 2)) (.var 2)))
      (e2 := .add (.mul (.add (.const (mq 2)) (.neg (.var 0))) (.var 2))
        (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.const 0)))) fun v => by qrv,
   RE.eqv [w.re, w.im, u]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.neg (.var 2)))) (.const 0))
      (e2 := .add (.mul (.add (.const (mq 2)) (.neg (.var 0))) (.const 0))
        (.mul (.add (.const 0) (.neg (.var 1))) (.var 2))) fun v => by qrv⟩

/-- **The theta transformation** in the Mellin variable, as a hypothesis: `Φ(−u) = e^{2u} Φ(u)`. -/
abbrev ThetaFE (c : Nat → Int) {B : Nat} (hc : CBd c B) : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u)) (exp (ofR (R.ofQ (mq 2) * u)) * Phi c hc u)

/-- **The fold**: under `Φ(−u) = e^{2u}Φ(u)`, for `Re w ≥ 3 + 1/(j+1)`,
  `∫_ℝ Σ_m c(m+1) e^{wu − β(m+1)e^u} du = I(w) + I(2 − w)`. -/
theorem foldB {c : Nat → Int} {B : Nat} (hc : CBd c B) (hΦ : ThetaFE c hc) {j S S' : Nat} {w : Cx}
    (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : R.Le (norm (two + -w)) (R.ofQ (mq S'))) :
    Eqv (LInt (tsumF (thBc c w) (thBc_tpb hc hσ hS))
        (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpb hc hσ hS)) (tdecay_tsum (thBc_tpb hc hσ hS)))
      (Iv c hc w hS + Iv c hc (two + -w) hS') := by
  have hP := thBc_tpb hc hσ hS
  unfold LInt
  refine add_respects (HInt_congr_nonneg _ _ _ _ fun u hu => ?_) (HInt_congr_nonneg _ _ _ _ fun u hu => ?_)
  · exact eqv_trans (tsumF_splitB hc hP u) (eqv_symm (Hv_split hc w hS hu))
  · refine eqv_trans (tsumF_splitB hc hP (-u)) (eqv_trans (mul_respects (eqv_refl _) (hΦ u)) ?_)
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (fold_alg w u))) (eqv_refl _)) ?_)
    exact eqv_symm (Hv_split hc (two + -w) hS' hu)

/-! ## The curve `y² = x³ − x` -/

open TDLean.Millennium.BSD.CF in
theorem Km1 : Km 1 = 65536 := by unfold Km Bm; rfl

open TDLean.Millennium.BSD.CF in
/-- **`|aₙ| ≤ 256 n`** for `y² = x³ − x`, from the divisor bound `aₙ² ≤ K₁ n²`. -/
theorem aN_W32_bd : CBd (CF.aN CF.W32) 256 := by
  intro m
  have h := aN_pow_le W32 1 (Nat.succ_pos m)
  rw [Km1, pow_one] at h
  have e1 : ((aN W32 (m + 1)).natAbs : ℤ) ^ 2 = aN W32 (m + 1) ^ 2 := Int.natAbs_sq _
  rw [← e1] at h
  generalize (aN W32 (m + 1)).natAbs = x at h ⊢
  refine Nat.le_of_not_lt fun hlt => ?_
  have h2 := Nat.mul_le_mul hlt hlt
  have h3 : (((256 * (m + 1) + 1) * (256 * (m + 1) + 1) : Nat) : ℤ) ≤ ((x * x : Nat) : ℤ) := Int.ofNat_le.2 h2
  have e2 : (((256 * (m + 1) + 1) * (256 * (m + 1) + 1) : Nat) : ℤ) =
      65536 * (((m + 1 : Nat) : ℤ) * ((m + 1 : Nat) : ℤ)) + 512 * ((m + 1 : Nat) : ℤ) + 1 := by push_cast; ring
  have e3 : ((x * x : Nat) : ℤ) = (x : ℤ) ^ 2 := by push_cast; ring
  have e4 : (65536 : ℤ) * ((m + 1 : Nat) : ℤ) ^ 2 = 65536 * (((m + 1 : Nat) : ℤ) * ((m + 1 : Nat) : ℤ)) := by ring
  rw [e2, e3] at h3
  rw [e4] at h
  generalize (x : ℤ) ^ 2 = X at h h3
  generalize ((m + 1 : Nat) : ℤ) * ((m + 1 : Nat) : ℤ) = N at h h3
  have : (0 : ℤ) ≤ ((m + 1 : Nat) : ℤ) := Int.natCast_nonneg _
  omega

/-- **`Φ_E(u) = Σ_{n≥1} aₙ e^{−2πn e^u/√32}`** for `E: y² = x³ − x`. -/
def PhiE (u : R) : Cx := Phi (CF.aN CF.W32) aN_W32_bd u

theorem zsharp_of {j : Nat} {w : Cx} (hσ : SigB j w) : CF.ZSharp 0 0 w := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (CF.hq 0)) (.const 1))
    (.const (invSucc 0))) (e2 := .const (CF.hq 0 + 1 + invSucc 0)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.ofQ_le ?_) hσ)
  unfold CF.hq Q.Le invSucc mq ofInt
  simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The Dirichlet series is the tower's `L(E, s)`**: `Σ aₙ n^{−w} = Lsharp W32 0 0` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem LB_W32 {j : Nat} {w : Cx} (hσ : SigB j w) :
    Eqv (LB (CF.aN CF.W32) aN_W32_bd hσ) (CF.Lsharp CF.W32 0 0 (zsharp_of hσ)) :=
  dLim_congr _ _ fun _ => eqv_refl _

theorem PhiE_locuc {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    LocUC (fun u => exp (w * ofR u) * PhiE u)
      (fun A k => ωS (thBcω (CF.aN CF.W32) w) (dμ (2 * 256 * tbK j S) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_congr (tsumF_splitB aN_W32_bd (thBc_tpb aN_W32_bd hσ hS))
    (locuc_tsum (fun m => thBc_locuc _ w m) (thBc_tpb aN_W32_bd hσ hS))

theorem PhiE_tdecay {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    TDecay (fun u => exp (w * ofR u) * PhiE u) (2 * 256 * tbK j S * (0 + 2)) :=
  decay_congr (tsumF_splitB aN_W32_bd (thBc_tpb aN_W32_bd hσ hS)) (tdecay_tsum (thBc_tpb aN_W32_bd hσ hS))

/-- **The Mellin transform of `Φ_E`**: for `Re w ≥ 3 + 1/(j+1)`,
  `∫_ℝ e^{wu} Φ_E(u) du = β^{−w} Γ(w) L(E, w) = (√32/2π)^w Γ(w) L(E, w)`. -/
theorem mellin_W32 {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (fun u => exp (w * ofR u) * PhiE u) (PhiE_locuc hσ hS) (PhiE_tdecay hσ hS))
      ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * CF.Lsharp CF.W32 0 0 (zsharp_of hσ)) :=
  eqv_trans (LInt_congr _ _ _ _ fun u => eqv_symm (tsumF_splitB aN_W32_bd (thBc_tpb aN_W32_bd hσ hS) u))
    (eqv_trans (mellinB aN_W32_bd hσ hS) (mul_respects (eqv_refl _) (LB_W32 hσ)))

end TDLean.Millennium.BSD.MCx
