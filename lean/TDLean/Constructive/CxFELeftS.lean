/-
  TDLean.Constructive.CxFELeftS -- **W681: the left bound with the Stirling ratio** (practical Turing constants,
  part 30: the Stirling ratio for `K₁`, step 2).

  * `Cx.E_left_core2`: `Cx.E_left_core` with the `Γ`-ratio as a hypothesis: if `|Γ(w′)|² ≤ |Γ(z+3)|²·G` then
    **`|E(2z)|² ≤ B_Q²B_A²·35²·G`** (no more `Γ(a)/Γ(b)`, `Γ_B`, `2e_B(5)+1`).
  * `Cx.fe_gam_ratio`: that hypothesis with **`G = e^{2X}`, `X = δ⁺ + 2ρ_Y − δ⁻·½log(Y+1)²`**, for `w′ = ½ − z`,
    `δ = Re(z+3) − Re w′ ∈ [δ⁻, δ⁺]`, `Im z ≥ Y + 1`: `|Γ(w′)| = |Γ(w̄′)|` (`Cx.gam_hratio` with equal real parts,
    `Cx.gam_conj_le`), then Stirling along the real shift `w̄′ + δ = z + 3` (`Cx.gam_stir_ratio`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFELeftBd
import TDLean.Constructive.CxStirRatio
import TDLean.Constructive.CxSideLog
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`|Γ(u)| ≤ |Γ(v)|` for `Re u = Re v`, `(Im u)² = (Im v)²`**, from `Cx.gam_hratio` and `Γ(Re u) > 0`. -/
theorem gam_conj_le {S : Nat} {u v : Cx} (hdu : R.Le (R.ofQ (invSucc (2 * 0 + 1))) u.re)
    (hdv : R.Le (R.ofQ (invSucc (2 * 0 + 1))) v.re) (hSu : R.Le (norm u) (R.ofQ (mq S)))
    (hSv : R.Le (norm v) (R.ofQ (mq S))) (hSur : R.Le (norm (ofR u.re)) (R.ofQ (mq S)))
    (ere : R.Eqv u.re v.re) (him : R.Eqv (v.im * v.im) (u.im * u.im)) :
    R.Le (normSq (Gam (2 * 0 + 1) S u hdu hSu)) (normSq (Gam (2 * 0 + 1) S v hdv hSv)) := by
  have hSvr : R.Le (norm (ofR v.re)) (R.ofQ (mq S)) :=
    R.le_of_eqv_of_le (norm_respects (show Eqv (ofR v.re) (ofR u.re) from ⟨R.eqv_symm ere, R.eqv_refl _⟩)) hSur
  have hr := gam_hratio (j := 0) (S := S) hdu hdv hdu hdv hSu hSv hSur hSvr (R.le_of_eqv ere) him
  have eG : R.Eqv (normSq (Gam (2 * 0 + 1) S (ofR v.re) hdv hSvr)) (normSq (Gam (2 * 0 + 1) S (ofR u.re) hdu hSur)) :=
    normSq_respects (Gam_resp (s := ofR v.re) (s' := ofR u.re) (show Eqv (ofR v.re) (ofR u.re) from
      ⟨R.eqv_symm ere, R.eqv_refl (R.ofQ 0)⟩) hdv hSvr hdu hSur)
  generalize Gam (2 * 0 + 1) S (ofR v.re) hdv hSvr = Gv at hr eG
  have gr := gam_real_low (j := 2 * 0 + 1) (S := S) (b := u.re) (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hdu) hdu hSur
  have hn : R.Le (R.ofQ (invSucc (2 * eB (eB 1)))) (norm (Gam (2 * 0 + 1) S (ofR u.re) hdu hSur)) :=
    R.le_trans gr (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  have pb := R.posBound_of_ge _ (normSq_low hn)
  generalize Gam (2 * 0 + 1) S (ofR u.re) hdu hSur = Gu at hr eG pb
  exact R.le_of_mul_le_mul_pos pb (R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm eG)))) (R.le_trans hr (R.le_of_eqv (R.mul_comm _ _))))

theorem sqY_ge (Y' : Nat) : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (Y' + 1))) := R.ofQ_le (by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) ?_
  exact rmul_le2 h1 h1 (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (by decide))

/-- `log(Y+1) = ½ log (Y+1)²`. -/
abbrev lgY (Y' : Nat) : R := R.ofQ qhalf * R.log (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) (R.posBound_of_ge 0 (sqY_ge Y'))

/-- The exponent of the Stirling ratio: `X = δ⁺ + 2ρ_Y − δ⁻ log(Y+1)`. -/
abbrev XSt (dlo dhi : Q) (Y' : Nat) : R := R.ofQ (dhi + (rhoBd Y' + rhoBd Y')) + -(R.ofQ dlo * lgY Y')

theorem lgY_nonneg (Y' : Nat) : R.Le (R.ofQ 0) (lgY Y') := by
  refine R.mul_nonneg (R.ofQ_le (by unfold qhalf Q.Le; decide)) ?_
  have h1 : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by unfold Q.Le invSucc; decide))
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.log_one h1))) (R.log_mono _ _ (R.le_trans
    (R.ofQ_le (show Q.Le 1 (invSucc 0) by unfold Q.Le invSucc; decide)) (sqY_ge Y')))

section FE
variable {N0 Sx jg Sg Ss ks js : Nat} (hN : Ss + 2 ≤ N0 + 2)

/-- **`|E(2z)|² ≤ B_Q²B_A²·35²·G`** given `|Γ(w′)|² ≤ |Γ(z+3)|²·G`, `w′ = ½ − z`. -/
theorem E_left_core2 {jf Sf kf BQ BA Sh : Nat} {Ga : R} {z : Cx} (hzE : Ew Sx jg Sg Ss ks js z)
    (hH : Eqv (Hfn hN z hzE) (ofR (R.ofQ 0))) (hF : FD jf Sf kf (hf + -z))
    (hz0 : R.Le z.re (R.ofQ 0)) (hu : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (hf + -z).re)
    (hSv : R.Le (norm (shN 3 z)) (R.ofQ (mq Sh)))
    (hzh : ZHalf 15 ((hf + -z) + (hf + -z))) (hv3 : R.Le (R.ofQ (invSucc 3)) (shN 3 z).re)
    (hBQ : R.Le (norm (((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * (z + ofR (R.ofQ 1)))) (R.ofQ (mq BQ)))
    (hBA : R.Le (norm (ofR (R.ofQ 2) * ((hf + -z) * ((hf + -z) + -hf)))) (R.ofQ (mq BA)))
    (hGa0 : R.Le (R.ofQ 0) Ga)
    (hrat : R.Le (normSq (Gam jf Sf (hf + -z) (FD_gd hF).1 (FD_gd hF).2))
      (normSq (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2) * Ga)) :
    R.Le (normSq (EzE N0 Ss ks js hN (z + z) (ER_close hzE.2.2 (norm_self_sub _))))
      (R.ofQ (mq (BQ * BQ * (BA * BA) * (35 * 35))) * Ga) := by
  have ident := fe_ident hN hzE hH hF
  generalize EzE N0 Ss ks js hN (z + z) (ER_close hzE.2.2 (norm_self_sub _)) = E at ident ⊢
  have hid := R.eqv_trans (R.eqv_symm (nsq_mul3 _ _ _)) (R.eqv_trans (normSq_respects ident) (nsq_mul5 _ _ _ _ _))
  have hG3 : R.Le (R.ofQ (invSucc (GLA Sh))) (normSq (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2)) :=
    R.le_of_le_of_eqv (gam_low_all hv3 hSv) (normSq_respects (Gam_resp (eqv_refl _) _ _ _ _))
  have hL0 := R.lpi_nonneg
  have hP : R.Le (R.ofQ 1) (normSq (exp (-(z * ofR R.lpi)))) := by
    refine R.le_of_le_of_eqv (R.one_le_exp ?_) (R.eqv_symm (nsq_exp_lin z R.lpi))
    have h0 : R.Le (R.ofQ 0) (-(z.re * R.lpi)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.neg_le_neg (R.le_trans (R.mul_le_mul_nonneg hz0 hL0)
        (R.le_of_eqv (RE.eqv [R.lpi] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qringc))))
    exact R.add_nn h0 h0
  have hW : R.Le (normSq (exp (-((hf + -z) * ofR R.lpi)))) (normSq (exp (-(z * ofR R.lpi)))) := by
    refine R.le_of_eqv_of_le (nsq_exp_lin _ _) (R.le_of_le_of_eqv (R.exp_mono ?_) (R.eqv_symm (nsq_exp_lin _ _)))
    have hzu : R.Le z.re (hf + -z).re := R.le_trans hz0 (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hu)
    have := R.neg_le_neg (R.mul_le_mul_nonneg hzu hL0)
    exact R.add_le_add this this
  have core := fe_core_R (nE := normSq E) (Gb := R.ofQ 1) (normSq_nn _) (normSq_nn _) (normSq_nn _) (normSq_nn _)
    (normSq_nn _) (R.ofQ_le (by decide)) hGa0 hid (R.le_of_eqv_of_le (rmul1 _) hrat) hG3 hP hW
  have hZ : R.Le (normSq (zetaC jf (Sf + Sf) ((hf + -z) + (hf + -z)) (FD_cdom hF).1.1 (FD_cdom hF).1.2 ⟨kf, (FD_cdom hF).2⟩))
      (R.ofQ (mq (2 * (15 + 1) + 3)) * R.ofQ (mq (2 * (15 + 1) + 3))) :=
    R.le_of_eqv_of_le (normSq_respects (eqv_symm (zeta_eqv_zetaC hzh _ _ _))) (normSq_le_sqB (zeta_norm_le hzh))
  have hQ := normSq_le_sqB hBQ
  have hA := normSq_le_sqB hBA
  have hq0 : ∀ n : Nat, R.Le (R.ofQ 0) (R.ofQ (mq n) * R.ofQ (mq n)) := fun n => R.mul_self_nonneg _
  have hM := R.mul_le_mul_nonneg (rmul_le2 (rmul_le2 hQ hA (hq0 _) (normSq_nn _)) hZ (R.mul_nonneg (hq0 _) (hq0 _))
    (normSq_nn _)) hGa0
  refine R.le_of_eqv_of_le (R.eqv_symm (rmul1 _)) (R.le_trans core (R.le_trans hM (R.le_of_eqv ?_)))
  exact R.mul_respects (RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq BQ)) (.const (mq BQ)))
    (.mul (.const (mq BA)) (.const (mq BA)))) (.mul (.const (mq (2 * (15 + 1) + 3))) (.const (mq (2 * (15 + 1) + 3)))))
    (e2 := .const (mq (BQ * BQ * (BA * BA) * (35 * 35)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring) (R.eqv_refl _)

/-- **The `Γ`-ratio of the functional equation by Stirling**: `|Γ(w′)|² ≤ |Γ(z+3)|²·e^{2X}`, `w′ = ½ − z`. -/
theorem fe_gam_ratio {jf Sf kf Sh Y' : Nat} {dlo dhi : Q} {z : Cx} (hzE : Ew Sx jg Sg Ss ks js z)
    (hF : FD jf Sf kf (hf + -z)) (hu : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (hf + -z).re)
    (hv : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (shN 3 z).re) (hY : R.Le (R.ofQ (mq (Y' + 1))) z.im)
    (hSu : R.Le (norm (hf + -z)) (R.ofQ (mq Sh))) (hSc : R.Le (norm (⟨(hf + -z).re, z.im⟩ : Cx)) (R.ofQ (mq Sh)))
    (hSur : R.Le (norm (ofR (hf + -z).re)) (R.ofQ (mq Sh))) (hSv : R.Le (norm (shN 3 z)) (R.ofQ (mq Sh)))
    (hδ1 : R.Le (R.ofQ dlo) ((shN 3 z).re + -(hf + -z).re)) (hδ2 : R.Le ((shN 3 z).re + -(hf + -z).re) (R.ofQ dhi))
    (hlo : Q.Le 0 dlo) :
    R.Le (normSq (Gam jf Sf (hf + -z) (FD_gd hF).1 (FD_gd hF).2))
      (normSq (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2) * R.exp (XSt dlo dhi Y' + XSt dlo dhi Y')) := by
  have him : R.Eqv (z.im * z.im) ((hf + -z).im * (hf + -z).im) :=
    RE.eqv [z.im] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.add (.const 0) (.neg (.var 0)))
      (.add (.const 0) (.neg (.var 0)))) fun v => by qrh2
  have c1 := gam_conj_le (S := Sh) (u := hf + -z) (v := ⟨(hf + -z).re, z.im⟩) hu hu hSu hSc hSur (R.eqv_refl _) him
  have e0 : R.Eqv (normSq (Gam jf Sf (hf + -z) (FD_gd hF).1 (FD_gd hF).2)) (normSq (Gam (2 * 0 + 1) Sh (hf + -z) hu hSu)) :=
    normSq_respects (Gam_resp (s := hf + -z) (s' := hf + -z) (eqv_refl _) (FD_gd hF).1 (FD_gd hF).2 hu hSu)
  have euv : Eqv ((⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)) (shN 3 z) :=
    ⟨RE.eqv [(hf + -z).re, (shN 3 z).re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
      fun v => by qrh2, RE.eqv [z.im] (e1 := .add (.var 0) (.const 0)) (e2 := .add (.var 0) (.const 0)) fun v => Q.eqv_refl _⟩
  have hdv' : R.Le (R.ofQ (invSucc (2 * 0 + 1))) ((⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)).re :=
    R.le_trans hv (R.le_of_eqv (R.eqv_symm euv.1))
  have hSv' := R.le_of_eqv_of_le (norm_respects euv) hSv
  have hδ0 : R.Le (R.ofQ 0) ((shN 3 z).re + -(hf + -z).re) := R.le_trans (R.ofQ_le hlo) hδ1
  have st := gam_stir_ratio (S := Sh) (S' := Sh) (Y' := Y') (u := ⟨(hf + -z).re, z.im⟩) hu hdv' hδ0 hY hSc hSv'
  have eG2 : R.Eqv (normSq (Gam (2 * 0 + 1) Sh ((⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)) hdv' hSv'))
      (normSq (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2)) :=
    normSq_respects (Gam_resp (s := (⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)) (s' := shN 3 z)
      euv hdv' hSv' hzE.2.1.1.1 hzE.2.1.1.2)
  -- the exponent
  have hX : R.Le ((shN 3 z).re + -(hf + -z).re + -(((shN 3 z).re + -(hf + -z).re) *
      (lzk ((⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)) hdv' 0).re) + R.ofQ (rhoBd Y' + rhoBd Y'))
      (XSt dlo dhi Y') := by
    have hL : R.Le (lgY Y') (lzk ((⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)) hdv' 0).re := by
      refine R.mul_le_mul_left' (R.ofQ_le (by unfold qhalf Q.Le; decide)) (R.log_mono _ _ ?_)
      have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y' + 1))) := R.ofQ_le (ofInt_nonneg _)
      have hi : R.Le (R.ofQ (mq (Y' + 1))) (wk ((⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)) 0).im :=
        R.le_trans hY (R.le_of_eqv (RE.eqv [z.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.const 0)) (.const 0))
          fun v => by qrh2))
      exact R.le_trans (rmul_le2 hi hi (R.le_trans hy0 hi) hy0) (le_add_l _ (R.mul_self_nonneg _))
    generalize (lzk ((⟨(hf + -z).re, z.im⟩ : Cx) + ofR ((shN 3 z).re + -(hf + -z).re)) hdv' 0).re = L at hL ⊢
    generalize (shN 3 z).re + -(hf + -z).re = δ at hδ0 hδ1 hδ2 ⊢
    have h0 := lgY_nonneg Y'
    have hm : R.Le (R.ofQ dlo * lgY Y') (δ * L) := rmul_le2 hδ1 hL hδ0 h0
    refine R.le_trans (R.add_le_add (R.add_le_add hδ2 (R.neg_le_neg hm)) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ dlo * lgY Y'] (e1 := .add (.add (.const dhi) (.neg (.var 0))) (.const (rhoBd Y' + rhoBd Y')))
      (e2 := .add (.const (dhi + (rhoBd Y' + rhoBd Y'))) (.neg (.var 0))) fun v => by qrh2
  refine R.le_of_eqv_of_le e0 (R.le_trans c1 (R.le_trans st ?_))
  exact R.le_of_eqv_of_le (R.mul_respects eG2 (R.eqv_refl _))
    (R.mul_le_mul_left' (normSq_nn _) (R.exp_mono (R.add_le_add hX hX)))

end FE

end Cx

end TDLean.Constructive
