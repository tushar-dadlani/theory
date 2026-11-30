/-
  TDLean.Millennium.BSDLOneCx1 -- **BSD-3: `I(1) = ∫_0^∞ eᵘ Φ(u) du` termwise** (choice-free `L(E, 1)`,
  part 1).

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`), `Φ(u) = Σ_{n≥1} cₙ e^{−βn eᵘ}`,
  `β = 2π/√32 = e^{lB}`, `λₘ = β(m+1) = e^{Lb m}`:
  * `gAb c v m u = c(m+1) e^{v|u| − λₘ e^{|u|}}` has the two-sided product bound (`gAb_tpb`), and agrees with
    the summands of `H_v` on `u ≥ 0`, so **`IvC_tsumA`**: `I(v) = Σₘ ∫_0^∞ c(m+1) e^{vu − λₘ eᵘ} du`
    (`HInt_tsum`), for every `v`;
  * **`Tint_one`**: `∫_0^∞ e^{u − λeᵘ} du = e^{−λ}/λ` for `λ = λₘ`, from the integration by parts
    `λ T_λ(v) = e^{−λ} + (v − 1) T_λ(v − 1)` (`Tint_rec`) at `v = 1`;
  * **`IvC_one`**: `I(1) = Σ_{m≥0} c(m+1) e^{−β(m+1)}/(β(m+1))`, with `1/(β(m+1)) = e^{−Lb m}` (`rhoB`);
  * for `E: y² = x³ − x`: **`I1_W32`**, the same for `aₙ`, and **`LamE_one`**: `Λ_E(1) = 2 I_E(1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDThetaGlue
import TDLean.Constructive.CxRSGam

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The summands on the whole line -/

theorem locuc_absB {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) :
    LocUC (fun u => f (R.abs u)) ω := fun A k x y hx hy h =>
  hU A k _ _ (R.le_of_eqv_of_le (R.abs_of_nonneg (R.abs_nonneg x)) hx)
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.abs_nonneg y)) hy) (R.le_trans (R.abs_abs_sub x y) h)

/-- `c(m+1) e^{v|u| − β(m+1)e^{|u|}}`. -/
abbrev gAb (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBc c v m (R.abs u)

/-- **The two-sided product bound** for every `v` with `‖v‖ ≤ S`. -/
theorem gAb_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : TPB (gAb c v) (2 * B * fact (S + 3)) 0 := fun m _ u hu =>
  R.le_trans (thBc_norm hc v m (R.abs u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thB_right (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem gAb_locuc (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (gAb c v m) (thBcω c v m) :=
  locuc_absB (thBc_locuc c v m)

theorem Hv_tsumA {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Hv c hc v hS u) (tsumF (gAb c v) (gAb_tpb hc hS) u) := by
  unfold Hv tsumR tsumF
  exact dLim_congr _ _ fun m => locuc_respects (thBc_locuc c v m)
    (R.eqv_trans (R.rpos_of_nonneg hu) (R.eqv_symm (R.abs_of_nonneg hu)))

/-- **`I(v) = Σₘ ∫_0^∞ c(m+1) e^{vu − β(m+1)eᵘ} du`**, for every `v`. -/
theorem IvC_tsumA (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) :
    Eqv (IvC c hc v) (dLim (fun m => HInt (gAb c v m) (gAb_locuc c v m)
      (rdecay_m (gAb_tpb hc (norm_le_cxM v)) m))
      (hint_dbound (gAb_locuc c v) (gAb_tpb hc (norm_le_cxM v)))) := by
  unfold IvC Iv
  exact eqv_trans (HInt_congr_nonneg _ _ (locuc_tsum (gAb_locuc c v) (gAb_tpb hc (norm_le_cxM v)))
    (rdecay_of (tdecay_tsum (gAb_tpb hc (norm_le_cxM v)))) fun u hu => Hv_tsumA hc v _ hu)
    (HInt_tsum _ _)

/-! ## One term at `v = 1` -/

/-- `1`. -/
abbrev oneB : Cx := ofR (R.ofQ (mq 1))

/-- `λₘ = β(m+1) = e^{Lb m}` as a complex number. -/
abbrev lamB (m : Nat) : Cx := ofR (R.exp (Lb m))

theorem lamB_re (m : Nat) : R.Le (R.ofQ (invSucc 0)) (lamB m).re :=
  R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) (R.one_le_exp (Lb_nonneg m))

theorem negofR_B (E X : R) : Eqv (-ofR (E * X)) (-ofR E * ofR X) :=
  ⟨RE.eqv [E, X] (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.const 0)))) fun v => by qrc,
   RE.eqv [E, X] (e1 := .neg (.const 0))
      (e2 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.const 0)) (.var 1))) fun v => by qrc⟩

theorem thB_eE (m : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (thB oneB m (R.abs u)) (eE oneB (-lamB m) u) := by
  refine exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' (R.abs_of_nonneg hu))) ?_)
  refine eqv_trans (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _)
    (R.exp_respects (R.abs_of_nonneg hu))))) (eqv_trans (negofR_B _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm (exp_ofR u))

/-- `∫_0^∞ c(m+1) e^{u − λₘeᵘ} du = c(m+1) T_{λₘ}(1)`. -/
theorem gAb_HInt (c : Nat → Int) (m : Nat) {K : Nat} (hD : RDecay (gAb c oneB m) K) :
    Eqv (HInt (gAb c oneB m) (gAb_locuc c oneB m) hD)
      (ofZ (c (m + 1)) * Tint oneB (lamB m) (norm_ofQ_le 1) (lamB_re m)) := by
  have hU := locuc_cmul (ofZ (c (m + 1))) (eE_locuc oneB (lamB m))
  have hD' := rdecay_cmul' (ofZ (c (m + 1))) (eE_rdecay (norm_ofQ_le 1) (lamB_re m))
  refine eqv_trans (HInt_congr_nonneg _ _ hU hD' fun u hu => mul_respects (eqv_refl _) (thB_eE m hu)) ?_
  exact HInt_cmul _ (eE_locuc oneB (lamB m)) (eE_rdecay (norm_ofQ_le 1) (lamB_re m)) hU hD'

theorem zero_mulB (X : Cx) : Eqv ((oneB + -ofR (R.ofQ 1)) * X) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [X.re, X.im] (e1 := .add (.mul (.add (.const (mq 1)) (.neg (.const 1))) (.var 0))
      (.neg (.mul (.add (.const 0) (.neg (.const 0))) (.var 1)))) (e2 := .const 0) fun v => by qrc,
   RE.eqv [X.re, X.im] (e1 := .add (.mul (.add (.const (mq 1)) (.neg (.const 1))) (.var 1))
      (.mul (.add (.const 0) (.neg (.const 0))) (.var 0))) (e2 := .const 0) fun v => by qrc⟩

theorem ofR_mulB (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc,
   RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0) fun v => by qrc⟩

/-- `ρₘ = e^{−β(m+1)}/(β(m+1)) = e^{−e^{Lb m}} e^{−Lb m}`. -/
abbrev rhoB (m : Nat) : R := R.exp (-R.exp (Lb m)) * R.exp (-Lb m)

/-- **`∫_0^∞ e^{u − λeᵘ} du = e^{−λ}/λ`** for `λ = β(m+1)`. -/
theorem Tint_one (m : Nat) {S1 : Nat} (hS1 : R.Le (norm (oneB + -ofR (R.ofQ 1))) (R.ofQ (mq S1))) :
    Eqv (Tint oneB (lamB m) (norm_ofQ_le 1) (lamB_re m)) (ofR (rhoB m)) := by
  have hr := Tint_rec (norm_ofQ_le 1) hS1 (lamB_re m)
  generalize Tint oneB (lamB m) (norm_ofQ_le 1) (lamB_re m) = T at hr ⊢
  have h1 : Eqv (lamB m * T) (ofR (R.exp (-R.exp (Lb m)))) :=
    eqv_trans hr (eqv_trans (add_respects (eqv_trans (exp_respects (neg_ofR' _)) (exp_ofR _))
      (zero_mulB _)) (eqv_symm (cz_eqv _)))
  have h2 : Eqv T (ofR (R.exp (-Lb m)) * (lamB m * T)) := by
    refine eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (ofR_mulB _ _) (ofR_respects' (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)))) (eqv_refl T)) ?_))
    exact one_mul_eqv' T
  refine eqv_trans h2 (eqv_trans (mul_respects (eqv_refl _) h1) (eqv_trans (ofR_mulB _ _)
    (ofR_respects' (R.mul_comm _ _))))

/-! ## `I(1)` -/

/-- The `m`-th term `c(m+1) e^{−β(m+1)}/(β(m+1))`. -/
abbrev rhoT (c : Nat → Int) (m : Nat) : Cx := ofZ (c (m + 1)) * ofR (rhoB m)

theorem gAb_term (c : Nat → Int) {B : Nat} (hc : CBd c B) (m : Nat) :
    Eqv (HInt (gAb c oneB m) (gAb_locuc c oneB m) (rdecay_m (gAb_tpb hc (norm_le_cxM oneB)) m)) (rhoT c m) :=
  eqv_trans (gAb_HInt c m _) (mul_respects (eqv_refl _) (Tint_one m (norm_le_cxM _)))

theorem rhoT_dbound (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    DBound (rhoT c) (4 * (2 * B * fact (cxM oneB + 3))) 0 := fun m =>
  R.le_of_eqv_of_le (norm_respects (eqv_symm (gAb_term c hc m)))
    (hint_dbound (gAb_locuc c oneB) (gAb_tpb hc (norm_le_cxM oneB)) m)

/-- **`I(1) = ∫_0^∞ eᵘ Φ(u) du = Σ_{m≥0} c(m+1) e^{−β(m+1)}/(β(m+1))`.** -/
theorem IvC_one (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    Eqv (IvC c hc oneB) (dLim (rhoT c) (rhoT_dbound c hc)) :=
  eqv_trans (IvC_tsumA c hc oneB) (dLim_congr _ _ fun m => gAb_term c hc m)

/-! ## The curve `y² = x³ − x` -/

/-- **`I_E(1) = Σ_{n≥1} aₙ e^{−βn}/(βn)`** for `E: y² = x³ − x`, `β = 2π/√32`. -/
theorem I1_W32 :
    Eqv (IvC (CF.aN CF.W32) aN_W32_bd oneB) (dLim (rhoT (CF.aN CF.W32)) (rhoT_dbound _ aN_W32_bd)) :=
  IvC_one _ aN_W32_bd

theorem two_one_B : Eqv (two + -oneB) oneB :=
  ⟨RE.eqv [] (e1 := .add (.const (mq 2)) (.neg (.const (mq 1)))) (e2 := .const (mq 1))
      fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

/-- **`Λ_E(1) = 2 I_E(1)`**. -/
theorem LamE_one :
    Eqv (LamE oneB) (IvC (CF.aN CF.W32) aN_W32_bd oneB + IvC (CF.aN CF.W32) aN_W32_bd oneB) :=
  add_respects (eqv_refl _) (IvC_respects _ _ two_one_B)

end TDLean.Millennium.BSD.MCx
