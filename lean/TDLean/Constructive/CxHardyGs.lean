/-
  TDLean.Constructive.CxHardyGs -- **G7c (Hardy): the Gaussian factor**.

  `G(s) = ∫_{−(N+1)}^{N+1} e^{−t²/(E+1)}e^{its/2} dt` is within `8cG` of `e^{−(E+1)s²/16}·C` (`gauss_window`), and the
  Gaussian integral `C` is bounded by a constant depending only on `E`.  Hence `|G| ≤ C_E + 8cG` everywhere and
  `|G(s)| ≤ C_E e^{−(E+1)ξ²/16} + 8cG` for `ξ ≤ |s| ≤ U+1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyTB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem phx_locuc (x : R) {X : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq X))) :
    LocUC (fun u => phH u x) (fun A' k => ωph (A' + X) k) := by
  intro A' k u v hu hv h
  have mA : ∀ w : R, R.Le (R.abs w) (R.ofQ (mq A')) → R.Le (R.abs w) (R.ofQ (mq (A' + X))) := fun w hw =>
    R.le_trans hw (R.ofQ_le (by unfold Q.Le mq ofInt; simp only []; push_cast; omega))
  have hX : R.Le (R.abs x) (R.ofQ (mq (A' + X))) := R.le_trans hx (R.ofQ_le (by unfold Q.Le mq ofInt; simp only []; push_cast; omega))
  exact uc2_phase (A' + X) k u v x x (mA u hu) (mA v hv) hX hX h
    (R.le_trans (R.le_of_eqv (rabs_self_sub x)) (R.ofQ_le (invSucc_nonneg _)))

theorem gPh_locuc (E : Nat) (x : R) {X : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq X))) : ∃ ω, LocUC (gPh E x) ω := by
  have hz0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))
  exact ⟨_, locuc_mul (gHr_locuc (invE_norm E) hz0) (phx_locuc x hx) (fun u => gEa_norm (R.ofQ_le (invSucc_nonneg _)) u)
    (fun u => phH_norm u x)⟩

theorem gPh_tdecay (E : Nat) (x : R) : TDecay (gPh E x) (2 * gHK 1 0 E) := by
  have hz0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))
  have hD := gHr_tdecay (R.le_refl _) (invE_norm E) hz0
  intro n u hu
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hD n u hu) (phH_norm u x)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n] (e1 := .mul (.mul (.const (mq (gHK 1 0 E))) (.var 0)) (.const (mq 2)))
    (e2 := .mul (.const (mq (2 * gHK 1 0 E))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize gHK 1 0 E = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem tri_norm (a b : Cx) : R.Le (norm a) (norm (a + -b) + norm b) :=
  R.le_of_eqv_of_le (norm_respects (show Eqv a ((a + -b) + b) from
    ⟨RE.eqv [a.re, b.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring,
     RE.eqv [a.im, b.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring⟩))
    (norm_add_le _ _)

/-- The constant bounding `∫_ℝ e^{−t²/(E+1)} dt`. -/
abbrev cE (E : Nat) : R := R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (mq (gHK 1 0 E))

theorem cE_nonneg (E : Nat) : R.Le (R.ofQ 0) (cE E) :=
  R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))

/-- **`|∫_ℝ e^{−t²/(E+1)} dt| ≤ 8 + 8·K_E`**. -/
theorem gCst_bd (E : Nat) :
    R.Le (norm (LInt (gHl (R.ofQ (invSucc E)) 0) (gHl_locuc (invE_norm E) (zero_abs_le 0))
      (gHl_tdecay (R.le_refl _) (invE_norm E) (zero_abs_le 0)))) (cE E) := by
  have hU := gHl_locuc (invE_norm E) (zero_abs_le 0)
  have hD := gHl_tdecay (R.le_refl _) (invE_norm E) (zero_abs_le 0)
  have hK : R.Le (R.ofQ 0) (R.ofQ (mq (gHK 1 0 E))) := R.ofQ_le (ofInt_nonneg _)
  have tl := LInt_tail hU hD 0 hK fun i u hu =>
    R.le_trans (hD (0 + 1 + i) u hu) (R.mul_le_mul_left' hK (r2_anti (by omega)))
  have b0 : R.Le (norm (intI (gHl (R.ofQ (invSucc E)) 0) (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1))))
      (R.ofQ (mq 2) * R.ofQ (Q.abs (mq (0 + 1) - -mq (0 + 1))) + R.ofQ (mq 2) * R.ofQ (Q.abs (mq (0 + 1) - -mq (0 + 1)))) :=
    intI_bound_R _ _ _ (R.ofQ_le (ofInt_nonneg _)) fun y _ => gEa_norm (R.ofQ_le (invSucc_nonneg _)) y
  refine R.le_trans (tri_norm _ _) (R.le_trans (R.add_le_add tl b0) (R.le_of_eqv ?_))
  have e2 : R.Eqv (R.ofQ (Q.abs (mq (0 + 1) - -mq (0 + 1)))) (R.ofQ (mq 2)) :=
    R.ofQ_eqv (by unfold Q.Eqv Q.abs mq ofInt; decide)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) e2)
    (R.mul_respects (R.eqv_refl _) e2))) ?_
  exact RE.eqv [R.ofQ (mq (gHK 1 0 E))]
    (e1 := .add (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (0 + 2)))) (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (0 + 2)))))
      (.add (.mul (.const (mq 2)) (.const (mq 2))) (.mul (.const (mq 2)) (.const (mq 2)))))
    (e2 := .add (.const (mq 8)) (.mul (.const (mq 8)) (.var 0))) fun v => by simp only [RE.ev]; qeq

/-- The window error `8cG`. -/
abbrev gw8 (E N : Nat) : R := (R.ofQ (mq 2) * cG E N) * R.ofQ (mq (0 + 2)) + (R.ofQ (mq 2) * cG E N) * R.ofQ (mq (0 + 2))

theorem gw8_nonneg (E N : Nat) : R.Le (R.ofQ 0) (gw8 E N) := by
  have h := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (cG_nonneg E N)) (R.ofQ_le (ofInt_nonneg (0 + 2)))
  exact R.add_nonneg' h h

/-- The Gaussian integral `C = ∫_ℝ e^{−t²/(E+1)} dt`. -/
abbrev gCst (E : Nat) : Cx :=
  LInt (gHl (R.ofQ (invSucc E)) 0) (gHl_locuc (invE_norm E) (zero_abs_le 0)) (gHl_tdecay (R.le_refl _) (invE_norm E) (zero_abs_le 0))

theorem Gs_eq {E N U M : Nat} (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M)) (hb : Q.Le (Q.abs (mq (N + 1))) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U (N + 1)) M ωG) (s : R) {ω : Nat → Nat → Nat}
    (hU : LocUC (gPh E (clU U (clM M s))) ω) :
    Eqv (GsF E U (N + 1) M hGP ha hb s) (intI (gPh E (clU U (clM M s))) (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) := by
  have hab : Q.Le (-mq (N + 1)) (mq (N + 1)) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  refine intI_congr_on (uc2_t hGP s) (hU (N + 1)) ha hb (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) hab fun q h1 h2 => ?_
  have hq : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (N + 1))) := R.abs_le_of_both (R.ofQ_le h2) (neg_ofQ_le (R.ofQ_le h1))
  show Eqv (gPh E (clU U (clM M s)) (clM (N + 1) (R.ofQ q))) (gPh E (clU U (clM M s)) (R.ofQ q))
  exact uci_eqv (hU (N + 1)) (clM_abs (N + 1) _) hq (clM_fix hq)

theorem gY_bd (E U : Nat) (x : R) (hx : R.Le (R.abs x) (R.ofQ (mq (U + 1)))) :
    R.Le (R.abs (gY E x)) (R.ofQ (mq ((U + 1) * (E + 1)))) := by
  have hk : R.Le (R.ofQ 0) (R.ofQ (mq (E + 1) * invSucc 3)) := R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega)
  have e : R.Eqv (R.abs (gY E x)) (R.abs x * R.ofQ (mq (E + 1) * invSucc 3)) :=
    R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hk)))
  refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_nonneg hx hk) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_)))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have : (0 : Int) ≤ ((U : Int) + 1) * ((E : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_one, Int.mul_one]; omega

theorem Gs_window {E N U M : Nat} (hEN : E ≤ N) (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M)) (hb : Q.Le (Q.abs (mq (N + 1))) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U (N + 1)) M ωG) (s : R) :
    R.Le (norm (GsF E U (N + 1) M hGP ha hb s +
      -(ofR (R.exp (-(R.ofQ (invSucc E) * (gY E (clU U (clM M s)) * gY E (clU U (clM M s)))))) * gCst E))) (gw8 E N) := by
  obtain ⟨ω, hU⟩ := gPh_locuc E (clU U (clM M s)) (clU_abs U _)
  have gw := gauss_window hEN (gY_bd E U _ (clU_abs U _)) hU (gPh_tdecay E _)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (Gs_eq ha hb hGP s hU) (eqv_refl _))) gw

theorem expw_le {e B c : R} (he : R.Le e B) (hB : R.Le (R.ofQ 0) B) (h0 : R.Le (R.ofQ 0) e) {C : Cx} (hC : R.Le (norm C) c) :
    R.Le (norm (ofR e * C)) (B * c) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv_of_le (norm_ofR_nonneg h0) he) hC hB (norm_nonneg _))

/-- **`|G(s)| ≤ C_E + 8cG`**. -/
theorem Gs_all {E N U M : Nat} (hEN : E ≤ N) (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M)) (hb : Q.Le (Q.abs (mq (N + 1))) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U (N + 1)) M ωG) (s : R) :
    R.Le (norm (GsF E U (N + 1) M hGP ha hb s)) (cE E + gw8 E N) := by
  have hY : R.Le (R.ofQ 0) (R.ofQ (invSucc E) * (gY E (clU U (clM M s)) * gY E (clU U (clM M s)))) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)
  have he : R.Le (R.exp (-(R.ofQ (invSucc E) * (gY E (clU U (clM M s)) * gY E (clU U (clM M s)))))) (R.ofQ 1) :=
    R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg hY) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide)))) (R.le_of_eqv R.exp_zero)
  refine R.le_trans (tri_norm _ _) (R.le_trans (R.add_le_add (Gs_window hEN ha hb hGP s)
    (expw_le he (R.ofQ_le (by decide)) (R.exp_nonneg _) (gCst_bd E))) (R.le_of_eqv ?_))
  exact RE.eqv [gw8 E N, cE E] (e1 := .add (.var 0) (.mul (.const 1) (.var 1))) (e2 := .add (.var 1) (.var 0))
    fun v => by simp only [RE.ev]; qeq

/-- The Gaussian exponent at `|s| = ξ`: `(E+1)ξ²/16`. -/
abbrev cXi (E : Nat) (ξ : Q) : Q := invSucc E * ((ξ * ξ) * ((mq (E + 1) * invSucc 3) * (mq (E + 1) * invSucc 3)))

/-- **`|G(s)| ≤ C_E e^{−(E+1)ξ²/16} + 8cG`** for `ξ ≤ |s| ≤ U+1`. -/
theorem Gs_far {E N U M : Nat} (hEN : E ≤ N) (hUM : U + 1 ≤ M) (ha : Q.Le (Q.abs (-(mq (N + 1)))) (mq M))
    (hb : Q.Le (Q.abs (mq (N + 1))) (mq M)) {ωG : Nat → Nat} (hGP : UC2 (GPk E U (N + 1)) M ωG) {ξ : Q} (hξ0 : Q.Le 0 ξ)
    {s : R} (hξ : R.Le (R.ofQ ξ) (R.abs s)) (hsU : R.Le (R.abs s) (R.ofQ (mq (U + 1)))) :
    R.Le (norm (GsF E U (N + 1) M hGP ha hb s)) (R.exp (-R.ofQ (cXi E ξ)) * cE E + gw8 E N) := by
  have l1 : R.Le (R.ofQ (-(mq (U + 1)))) s := R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv _)))
    (R.le_trans (R.neg_le_neg hsU) (Cx.fb_negabs_le _))
  have e := xs_eqv hUM l1 (R.le_trans (R.le_abs_self' s) hsU)
  have hx : R.Le (R.ofQ ξ) (R.abs (clU U (clM M s))) := R.le_of_le_of_eqv hξ (R.abs_respects (R.eqv_symm e))
  have k0 : R.Le (R.ofQ 0) (R.ofQ (mq (E + 1) * invSucc 3)) := R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega)
  have xx : R.Le (R.ofQ ξ * R.ofQ ξ) (clU U (clM M s) * clU U (clM M s)) :=
    R.le_trans (rmul_le2 hx hx (R.le_trans (R.ofQ_le hξ0) hx) (R.ofQ_le hξ0)) (R.le_of_eqv (R.eqv_trans
      (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))))
  have YY : R.Eqv (gY E (clU U (clM M s)) * gY E (clU U (clM M s)))
      ((clU U (clM M s) * clU U (clM M s)) * (R.ofQ (mq (E + 1) * invSucc 3) * R.ofQ (mq (E + 1) * invSucc 3))) :=
    RE.eqv [clU U (clM M s), R.ofQ (mq (E + 1) * invSucc 3)]
      (e1 := .mul (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring
  have cq : R.Eqv (R.ofQ (cXi E ξ)) (R.ofQ (invSucc E) * ((R.ofQ ξ * R.ofQ ξ) *
      (R.ofQ (mq (E + 1) * invSucc 3) * R.ofQ (mq (E + 1) * invSucc 3)))) :=
    RE.eqv [] (e1 := .const (cXi E ξ)) (e2 := .mul (.const (invSucc E)) (.mul (.mul (.const ξ) (.const ξ))
      (.mul (.const (mq (E + 1) * invSucc 3)) (.const (mq (E + 1) * invSucc 3))))) fun _ => Q.eqv_refl _
  have ge : R.Le (R.ofQ (cXi E ξ)) (R.ofQ (invSucc E) * (gY E (clU U (clM M s)) * gY E (clU U (clM M s)))) :=
    R.le_of_eqv_of_le cq (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_of_le_of_eqv
      (R.mul_le_mul_nonneg xx (R.mul_nonneg k0 k0)) (R.eqv_symm YY)))
  have he := R.exp_mono (R.neg_le_neg ge)
  refine R.le_trans (tri_norm _ _) (R.le_trans (R.add_le_add (Gs_window hEN ha hb hGP s)
    (expw_le he (R.exp_nonneg _) (R.exp_nonneg _) (gCst_bd E))) (R.le_of_eqv ?_))
  exact RE.eqv [gw8 E N, R.exp (-R.ofQ (cXi E ξ)) * cE E] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0))
    fun v => by qring

end Cx

end TDLean.Constructive
