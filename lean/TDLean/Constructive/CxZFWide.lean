/-
  TDLean.Constructive.CxZFWide -- **W371: the zero-free region for the model's roots, widened to `|Im − T| ≤ 11/10`**.

  The zone of the model at height `T` contains every point within `1/2` of `σ₀ + iy₀` for `|y₀ − T| ≤ 6/5`
  (`Cx.zone_of_w`, the proof of `Cx.zone_of` with wider constants), so Landau's inequality at a root of the model
  (`Cx.point_root_w`) and the zero-free region for the roots (`Cx.zf_model_gen_w`) hold for every root with
  `|Im(c + a) − T| ≤ 11/10`, not only `≤ 11/20`: then every `s` with `|Im s − T| ≤ 11/20` -- every height, rounded --
  sees the roots near it in the zone.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaRegion
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

abbrev qW : Q := ⟨11, 10, by decide⟩
abbrev qZ65 : Q := ⟨6, 5, by decide⟩
abbrev qZ17 : Q := ⟨17, 10, by decide⟩
abbrev q18w : Q := ⟨1, 8, by decide⟩

theorem zone_of_w {T : Nat} (hT : 6 ≤ T) {σ0 y0 : Q} (hσ1 : Q.Le 1 σ0) (hσ2 : Q.Le σ0 qZ32)
    (hy1 : Q.Le (mq T + -qZ65) y0) (hy2 : Q.Le y0 (mq T + qZ65)) {w : Cx}
    (hw : R.Le (norm (w + -ctr σ0 y0)) (R.ofQ (invSucc 1))) : Zone T w := by
  have hre := R.le_trans (abs_re_le (w + -ctr σ0 y0)) hw
  have him := R.le_trans (abs_im_le (w + -ctr σ0 y0)) hw
  have x1 := coord_lo hre
  have x2 := coord_hi hre
  have y1 := coord_lo him
  have y2 := coord_hi him
  have rx1 : R.Le (R.ofQ (invSucc 1)) w.re :=
    R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 1) (1 + -invSucc 1)) (Q.add_le_add hσ1 (Q.le_refl _)))) x1
  have rx2 : R.Le w.re (R.ofQ 2) :=
    R.le_trans x2 (R.ofQ_le (Q.le_trans (Q.add_le_add hσ2 (Q.le_refl _)) (by decide : Q.Le (qZ32 + invSucc 1) 2)))
  have lin1 : Q.Le (mq T + -qZ17) ((mq T + -qZ65) + -invSucc 1) := by
    unfold Q.Le mq ofInt invSucc; simp only [qZ65, qZ17, add_num, add_den, neg_num, neg_den]; push_cast; omega
  have lin2 : Q.Le ((mq T + qZ65) + invSucc 1) (mq T + qZ17) := by
    unfold Q.Le mq ofInt invSucc; simp only [qZ65, qZ17, add_num, add_den, neg_num, neg_den]; push_cast; omega
  have ry1 : R.Le (R.ofQ (mq T + -qZ17)) w.im :=
    R.le_trans (R.ofQ_le (Q.le_trans lin1 (Q.add_le_add hy1 (Q.le_refl _)))) y1
  have ry2 : R.Le w.im (R.ofQ (mq T + qZ17)) :=
    R.le_trans y2 (R.ofQ_le (Q.le_trans (Q.add_le_add hy2 (Q.le_refl _)) lin2))
  refine ⟨?_, ?_, ?_, ?_, rx1⟩
  · have a1 : R.Le (R.abs (w.re + -R.ofQ σc)) (R.ofQ qZ78) :=
      abs_sub_le_Q (R.le_trans (R.ofQ_le (by unfold σc; decide)) rx1) (R.le_trans rx2 (R.ofQ_le (by unfold σc; decide)))
    have a2 : R.Le (R.abs (w.im + -R.ofQ (mq T))) (R.ofQ qZ17) := abs_sub_le_Q ry1 ry2
    exact R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const qZ78) (.const qZ17)) (e2 := .const (qZ78 + qZ17)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (by decide)))
  · have a1 : R.Le (R.abs w.re) (R.ofQ 2) :=
      R.abs_le_of_both rx2 (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (invSucc 1))) rx1))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)
          (R.ofQ_le (by decide))))
    have a2 : R.Le (R.abs w.im) (R.ofQ (mq T + qZ17)) :=
      R.abs_le_of_both ry2 (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by
        unfold Q.Le mq ofInt; simp only [qZ17, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, add_num, add_den, neg_num, neg_den]; push_cast; omega)) ry1))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide)
          (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [qZ17, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, add_num, add_den]; push_cast; omega))))
    exact R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 2) (.const (mq T + qZ17))) (e2 := .const (2 + (mq T + qZ17)))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [qZ17, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, add_num, add_den]; push_cast; omega)))
  · have hk1 : Q.Le (invSucc 0) (mq T + -qZ17) := by
      unfold Q.Le mq ofInt invSucc; simp only [qZ17, add_num, add_den, neg_num, neg_den]; push_cast; omega
    refine R.le_trans (R.le_trans (R.ofQ_le hk1) ry1) (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0)
        (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)) (R.le_trans (R.le_abs_self' _) (abs_im_le _)))
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 15))) (.const (invSucc 15)))
      (e2 := .const (1 + invSucc 15 + invSucc 15)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le
        (by decide : Q.Le (1 + invSucc 15 + invSucc 15) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .const (invSucc 1 + mq 4)) (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _))
          (R.add_le_add rx1 (R.le_refl _))))

theorem read_y0_w {T : Nat} {γ : R} (hγ : R.Le (R.abs (γ + -R.ofQ (mq T))) (R.ofQ qW)) :
    Q.Le (mq T + -qZ65) (γ.seq 999) ∧ Q.Le (γ.seq 999) (mq T + qZ65) ∧
      R.Le (R.abs (γ + -R.ofQ (γ.seq 999))) (R.ofQ (invSucc 999)) := by
  have a := abs_seq_le γ 999
  have a' : R.Le (R.abs (γ + -R.ofQ (γ.seq 999))) (R.ofQ (invSucc 999)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [γ, R.ofQ (γ.seq 999)] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qrc)) (R.abs_neg_eqv _)) a
  have lo := coord_lo hγ
  have hi := coord_hi hγ
  -- `y₀ ∈ [γ − 1/1000, γ + 1/1000] ⊂ [T − 3/5, T + 3/5]`
  refine ⟨R.ofQ_le_reflect ?_, R.ofQ_le_reflect ?_, a'⟩
  · refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((mq T + -qW) + -invSucc 999))
      (e2 := .add (.const (mq T + -qW)) (.neg (.const (invSucc 999)))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add lo (R.le_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg ?_))
        (R.le_of_eqv (RE.eqv [γ, R.ofQ (γ.seq 999)] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
          (e2 := .var 1) fun v => by qrc)))))
    · unfold Q.Le mq ofInt invSucc; simp only [qZ65, qW, add_num, add_den, neg_num, neg_den]; push_cast; omega
    · exact R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [γ, R.ofQ (γ.seq 999)]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)) a')
  · refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [γ, R.ofQ (γ.seq 999)] (e1 := .var 1)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)) (R.add_le_add hi
        (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) a')))) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq T + qW)) (.const (invSucc 999))) (e2 := .const ((mq T + qW) + invSucc 999))
          fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
    unfold Q.Le mq ofInt invSucc; simp only [qZ65, qW, add_num, add_den]; push_cast; omega

theorem zoneM_w {T Mm : Nat} (hT : 6 ≤ T) (hMm : 1 ≤ Mm) {y0 : Q} (hy1 : Q.Le (mq T + -qZ65) y0)
    (hy2 : Q.Le y0 (mq T + qZ65)) {w : Cx} (hw : R.Le (norm (w + -ctr (σQ Mm) y0)) (R.ofQ (invSucc 1))) : Zone T w :=
  zone_of_w hT (Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv 1 (1 + 0))) (Q.add_le_add (Q.le_refl _) (invSucc_nonneg Mm)))
    (by unfold Q.Le invSucc; simp only [qZ32, add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega) hy1 hy2 hw

theorem box_zone_w {T Mm : Nat} (hT : 6 ≤ T) (hMm : 1 ≤ Mm) {y0 : Q} (hy1 : Q.Le (mq T + -qZ65) y0)
    (hy2 : Q.Le y0 (mq T + qZ65)) {s : Cx} (hb : Box (σQ Mm) y0 (invSucc 3) s) : Zone T s :=
  zoneM_w hT hMm hy1 hy2 (R.le_trans (R.add_le_add hb.1 hb.2) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1))
    fun _ => show Q.Eqv (invSucc 3 + invSucc 3) (invSucc 1) by decide)))

set_option maxHeartbeats 4000000 in
/-- **Landau at a root of the model**: for a root `a₀` of the plain model at height `T` inside its box, at the point
`σ + iτ`, `τ = Im(c + a₀)`: `Re(−ζ′/ζ)(σ + iτ) ≤ c₁ − w` with `w(σ − β) = 1`, `β = Re(c + a₀)`. -/
theorem point_root_w (z T Mm KK : Nat) (hT : 6 ≤ T) (hMm : 1 ≤ Mm) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM z T + 3) (zpT z T) (zpT_hlp z T) (zpT_hlead z T)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4))) {τ : R} (hτ : R.Eqv τ (zcT T + a₀).im)
    (hγ : R.Le (R.abs (τ + -R.ofQ (mq T))) (R.ofQ qW)) (hM7 : 7 ≤ Mm)
    (hX : Q.Lt (mq 4 * (eM z T * eM z T)) (ℓx Mm * ℓx Mm))
    (hK : Q.Le (mq (KK + 1) * eM z T) (mq 1))
    (hg : 0 < (gMz Mm).num) (heg : 0 < (gMz Mm * 1).num)
    (hC : Q.Le (mq 2 * ((εd KK + qbF z T Mm * eM z T) * (εd KK + qbF z T Mm * eM z T)))
      ((gMz Mm * 1) * (gMz Mm * 1))) :
    ∃ w : R, R.Eqv (w * (σM Mm + -(zcT T + a₀).re)) (R.ofQ 1) ∧ R.Le (R.ofQ 0) (σM Mm + -(zcT T + a₀).re) ∧
      R.Le (Lam Mm ⟨σM Mm, τ⟩ (R.le_refl _)).re (R.ofQ (c1M z T) + -w) := by
  have he0 : Q.Le 0 (eM z T) := invSucc_nonneg _
  -- A: the plain model at every point of the zone
  have hmod : ∀ a (ha : Zone T a), R.Le (norm ((ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta 1 (T + 6) a ha.hs ha.hS) +
      -(κM z T * peval (zpT z T) (a + -zcT T)))) (R.ofQ (eM z T)) :=
    fun a ha => zm_G z T ha.hu ha.hS ha.hk ha.hσ ha.hs ha.hS
  -- C: the reading of `γ` and the point `s₁ = σ + iγ`
  obtain ⟨hy1, hy2, hy3⟩ := read_y0_w hγ
  have hs1c : R.Le (norm ((⟨σM Mm, τ⟩ : Cx) + -ctr (σQ Mm) (τ.seq 999))) (R.ofQ (invSucc 999)) := by
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
      (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const (1 + invSucc Mm)))) (e2 := .const 0)
      fun v => by qrc)) (R.abs_of_nonneg (R.le_refl _)))) hy3) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 0) (.const (invSucc 999))) (e2 := .const (invSucc 999))
        fun _ => show Q.Eqv (0 + invSucc 999) (invSucc 999) by decide))
  have zs1 : Zone T (⟨σM Mm, τ⟩ : Cx) := zoneM_w hT hMm hy1 hy2 (R.le_trans hs1c (R.ofQ_le (by decide)))
  -- D: the box and `G` on it
  have hw : Q.Le 0 (invSucc 3) := invSucc_nonneg 3
  have hbox : ∀ s, Box (σQ Mm) (τ.seq 999) (invSucc 3) s → EDom 1 (T + 6) s := fun s hb =>
    have hz := box_zone_w hT hMm hy1 hy2 hb
    ⟨hz.hs, hz.hS⟩
  have hDB : Q.Le (mq 4 * rho 15) (invSucc 3) := by decide
  have hS1 : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 7))) :=
    fun s hs => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (box_zone_w hT hMm hy1 hy2 (db_box15 hs)).hS
      (R.le_of_eqv (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide)))))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (T + 6))) (.const 1)) (e2 := .const (mq (T + 7)))
        fun v => by qrc)))
  -- E: `G` on the box, its derivative data, and the model error on the Cauchy disc
  have hGd := (GT_der hw hbox hDB hS1).2
  have clampE : ∀ s (hb : Box (σQ Mm) (τ.seq 999) (invSucc 3) s) (hs : ZStrip 1 s)
      (hS : R.Le (norm s) (R.ofQ (mq (T + 6)))), Eqv (eT hw hbox s) (eta 1 (T + 6) s hs hS) :=
    fun s hb hs hS => eta_eqv _ _ _ _ (clampSq_eqv hb)
  have clampD : ∀ s (hb : Box (σQ Mm) (τ.seq 999) (invSucc 3) s) (hs : ZStrip 1 s)
      (hS : R.Le (norm s) (R.ofQ (mq (T + 6)))), Eqv (eTD hw hbox s) (etaD 1 (T + 6) s hs hS) :=
    fun s hb hs hS => etaD_eqv _ _ _ _ (clampSq_eqv hb)
  have herr : ∀ w, DS (ctr (σQ Mm) (τ.seq 999)) 15 w → R.Le (norm (GT hw hbox w +
      -Hp (zcT T) (κM z T) (zpT z T) w)) (R.ofQ (eM z T)) := fun w hw' =>
    have hb := db_box15 (ds_db15 hw')
    have hz := box_zone_w hT hMm hy1 hy2 hb
    R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (clampE w hb hz.hs hz.hS))) (eqv_refl _))) (hmod w hz)
  -- F: `H` and the bounds
  have hR : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (s + -zcT T)) (R.ofQ (mq 4)) :=
    fun s hs => (box_zone_w hT hMm hy1 hy2 (db_box15 hs)).hu
  have hHd := (Hp_der (zcT T) hR (κM_bd z T) (zpT z T)).2
  have hBH : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (Hp (zcT T) (κM z T) (zpT z T) s))
      (R.ofQ (mq (1 * pcBd (zpT z T) 4))) := fun s hs =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 (κM_bd z T) (polyc_bd (zcT T) hR _ s hs) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
      |> fun h => R.le_trans h (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq (pcBd (zpT z T) 4))))
        (e2 := .const (mq (1 * pcBd (zpT z T) 4))) fun v => by qrc)))
  have hBH' : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (Hp' (zcT T) (κM z T) (zpT z T) s))
      (R.ofQ (mq (1 * pcBd (pder (zpT z T)) 4))) := fun s hs =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 (κM_bd z T) (polyc_bd (zcT T) hR _ s hs) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
      |> fun h => R.le_trans h (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq (pcBd (pder (zpT z T)) 4))))
        (e2 := .const (mq (1 * pcBd (pder (zpT z T)) 4))) fun v => by qrc)))
  -- G: Cauchy's estimate for the derivative error at `s₁`
  have md := model_deriv_err hGd hHd (fun h => GT_resp hw hbox h) (fun h => GTD_resp hw hbox h)
    (fun h => mul_respects (eqv_refl _) (peval_respects_arg _ (add_respects h (eqv_refl _))))
    (fun h => mul_respects (eqv_refl _) (peval_respects_arg _ (add_respects h (eqv_refl _))))
    (GT_bd hw hbox hS1) (GTD_bd hw hbox hS1) hBH hBH' herr hK (r := invSucc 63) (α := invSucc 2) (β := mq 29)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1c (j := 99) (by decide)
  have hGP' : R.Le (norm (GTD hw hbox ⟨σM Mm, τ⟩ + -Hp' (zcT T) (κM z T) (zpT z T) ⟨σM Mm, τ⟩))
      (R.ofQ (εd KK)) := by
    have t := R.mul_le_mul_ofQ (invSucc_nonneg KK) md
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (GTD hw hbox ⟨σM Mm, τ⟩ +
      -Hp' (zcT T) (κM z T) (zpT z T) ⟨σM Mm, τ⟩)] (e1 := .var 0)
      (e2 := .mul (.const (invSucc KK)) (.mul (.const (mq (KK + 1))) (.var 0))) fun v => by qrc)) (R.le_trans t
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc KK)) (.const (mq (2 * (1 * 2)) * mq 29)))
          (e2 := .const (εd KK)) fun v => by qrc)))
  -- H: the log-derivative identity at `s₁`, moved to the clamped `G`
  have hb1 : Box (σQ Mm) (τ.seq 999) (invSucc 3) ⟨σM Mm, τ⟩ := box_of_norm hs1c (by decide)
  have hs1H : ZHalf Mm (⟨σM Mm, τ⟩ : Cx) := R.le_refl _
  have hE1 : EDom 1 (T + 6) (⟨σM Mm, τ⟩ : Cx) := ⟨zs1.hs, zs1.hS⟩
  have lG := lam_G hs1H hE1 zs1.hk
  have eG1 : Eqv (GT hw hbox ⟨σM Mm, τ⟩) (ofR (R.ofQ 1) + ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) *
      eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (clampE _ hb1 hE1.1 hE1.2))
  have eD1 : Eqv (GTD hw hbox ⟨σM Mm, τ⟩) (eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2 +
      ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * etaD 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) :=
    add_respects (clampE _ hb1 hE1.1 hE1.2) (mul_respects (eqv_refl _) (clampD _ hb1 hE1.1 hE1.2))
  have hLG : Eqv ((Lam Mm ⟨σM Mm, τ⟩ hs1H + -inv ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩) *
      GT hw hbox ⟨σM Mm, τ⟩) (-GTD hw hbox ⟨σM Mm, τ⟩) :=
    eqv_trans (mul_respects (eqv_refl _) eG1) (eqv_trans lG (neg_respects (eqv_symm eD1)))
  -- I: `‖G(s₁)‖ ≥ g`
  have hGl : R.Le (R.ofQ (gMz Mm)) (norm (GT hw hbox ⟨σM Mm, τ⟩)) := by
    have hz := zeta_lower_mu hs1H
    have hx : R.Le (R.ofQ 1) (norm ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1))) := R.le_trans (R.ofQ_le (by decide)) zs1.hk
    have lo : R.Le (R.ofQ (gMz Mm)) (norm (((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * zeta Mm ⟨σM Mm, τ⟩ hs1H)) :=
      G_low (by simp only [invSucc]; decide) hx hz
    have z1 : Eqv (zeta Mm ⟨σM Mm, τ⟩ hs1H) (inv ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩ +
        eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) := zeta_eqv_zetaC hs1H hE1.1 hE1.2 ⟨0, zs1.hk⟩
    have z2 : Eqv (((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * zeta Mm ⟨σM Mm, τ⟩ hs1H)
        (ofR (R.ofQ 1) + ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) :=
      eqv_trans (mul_respects (eqv_refl _) z1) (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ _) (eqv_refl _)))
    exact R.le_of_le_of_eqv lo (norm_respects (eqv_trans z2 (eqv_symm eG1)))

  -- J: the roots of the plain model
  have hlp := zpT_hlp z T
  have hlead := zpT_hlead z T
  have hcz : ∀ zr : Cx, Eqv ((zcT T + zr) + -zcT T) zr := fun zr =>
    eqv_trans (add_respects (add_comm' _ _) (eqv_refl _)) (eqv_trans (add_assoc' _ _ _) (eqv_trans
      (add_respects (eqv_refl _) (sub_self_zero _)) (eqv_symm (add_zero' _))))
  have hcn : R.Le (norm (zcT T)) (R.ofQ (mq 2 + mq T)) :=
    R.add_le_add (abs_ofQ_le (M := 2) (by unfold σc Q.abs Q.Le mq ofInt; decide)) (abs_ofQ_mq T)
  have he0 : Q.Le 0 (eM z T) := invSucc_nonneg _
  have hin : ∀ zr, zr ∈ (pfactor (DM z T + 3) (zpT z T) hlp hlead).1 → R.Le (norm zr) (R.ofQ (mq 4)) →
      R.Le (zcT T + zr).re (R.ofQ (1 + invSucc (2 * Mm + 1))) := by
    intro zr hzr hz4
    have hroot := pfactor_root hlp hlead hzr
    have haS : R.Le (norm (zcT T + zr)) (R.ofQ (mq (T + 6))) :=
      R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hcn hz4) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.const (mq 2 + mq T)) (.const (mq 4))) (e2 := .const (mq 2 + mq T + mq 4)) fun _ => Q.eqv_refl _)
        (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
    have hak : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + zr + -ofR (R.ofQ 1))) := by
      have hi : R.Le (R.ofQ (mq T + -mq 4)) (zcT T + zr + -ofR (R.ofQ 1)).im := by
        refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq T + -mq 4)) (e2 := .add (.const (mq T)) (.neg (.const (mq 4))))
          fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_trans
            (R.le_trans (R.le_abs_self' (-zr.im)) (R.le_of_eqv (R.abs_neg_eqv _))) (abs_im_le zr)) hz4)))
            (R.le_of_eqv (RE.eqv [zr.im] (e1 := .add (.const (mq T)) (.neg (.neg (.var 0))))
              (e2 := .add (.add (.const (mq T)) (.var 0)) (.neg (.const 0))) fun v => by qrc)))
      have hT4 : Q.Le (invSucc 0) (mq T + -mq 4) := by
        unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
      exact R.le_trans (R.le_trans (R.ofQ_le hT4) hi) (R.le_trans (R.le_abs_self' _) (abs_im_le _))
    have hG : ∀ hs : ZStrip 1 (zcT T + zr), R.Le (norm (ofR (R.ofQ 1) + (zcT T + zr + -ofR (R.ofQ 1)) *
        eta 1 (T + 6) (zcT T + zr) hs haS)) (R.ofQ (eM z T)) := fun hs => by
      have hu' : R.Le (norm (zcT T + zr + -zcT T)) (R.ofQ (mq 4)) := R.le_of_eqv_of_le (norm_respects (hcz zr)) hz4
      have hσ' : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + zr).re + R.ofQ (mq 4)) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 15))) (.const (invSucc 15)))
          (e2 := .const (1 + invSucc 15 + invSucc 15)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le
            (by decide : Q.Le (1 + invSucc 15 + invSucc 15) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (RE.eqv []
              (e1 := .const (invSucc 1 + mq 4)) (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _))
              (R.add_le_add hs (R.le_refl _))))
      have mz := zm_G z T hu' haS hak hσ' hs haS
      have ep : Eqv (κM z T * peval (zpT z T) (zcT T + zr + -zcT T)) (ofR (R.ofQ 0)) :=
        eqv_trans (mul_respects (eqv_refl _) (eqv_trans (peval_respects_arg _ (hcz zr)) hroot)) (mul_zero_eqv _)
      have e2 : Eqv (ofR (R.ofQ 1) + (zcT T + zr + -ofR (R.ofQ 1)) * eta 1 (T + 6) (zcT T + zr) hs haS)
          ((ofR (R.ofQ 1) + (zcT T + zr + -ofR (R.ofQ 1)) * eta 1 (T + 6) (zcT T + zr) hs haS) +
            -(κM z T * peval (zpT z T) (zcT T + zr + -zcT T))) :=
        eqv_trans (add_zero' _) (add_respects (eqv_refl _) (eqv_trans (eqv_symm neg_zero_eqv) (neg_respects (eqv_symm ep))))
      exact R.le_of_eqv_of_le (norm_respects e2) mz
    have ex := excl_at (j' := 2 * Mm + 1) haS hak hG he0 hX
    exact R.le_trans ex (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc (2 * Mm + 1))))
      (e2 := .const (1 + invSucc (2 * Mm + 1))) fun _ => Q.eqv_refl _))
  have rc : ∀ zr, zr ∈ (pfactor (DM z T + 3) (zpT z T) hlp hlead).1 →
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * Mm + 2) * (2 * Mm + 2))) * dsq 0 0 (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr)) ∧
      (R.Le (R.ofQ 0) (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr).re ∨
        R.Le (R.ofQ qR52) (norm (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr))) := by
    intro zr hzr
    refine root_case (c := zcT T) (Mm := Mm) (hin zr hzr) ?_ ?_
    · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + invSucc Mm)) (e2 := .add (.const 1) (.const (invSucc Mm)))
        fun _ => Q.eqv_refl _)) (R.le_of_eqv (eqv_symm (ca_alg (zcT T) ⟨σM Mm, τ⟩)).1)
    · have a1 : R.Le (R.abs (σM Mm + -R.ofQ σc)) (R.ofQ q18w) := by
        refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const σc)))
          (e2 := .add (.const (σQ Mm)) (.neg (.const σc))) fun _ => Q.eqv_refl _)) (abs_sub_le_Q (R.ofQ_le ?_) (R.ofQ_le ?_))
        · unfold σc σQ Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; omega
        · unfold σc σQ Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; omega
      exact R.le_trans (R.add_le_add a1 hγ) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const q18w) (.const qW)) (e2 := .const (q18w + qW))
        fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide)))
  -- L: the size of the root sum
  have hlen := (pfactor (DM z T + 3) (zpT z T) hlp hlead).2.1
  have hQb : R.Le (norm (wsumL (pfactor (DM z T + 3) (zpT z T) hlp hlead).1 (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)))
      (R.ofQ (qbF z T Mm)) := by
    have i2 := wsum_norm_le (m := 2 * Mm + 2) (by omega) _ (fun zr h => (rc zr h).1)
    rw [hlen] at i2
    exact i2
  -- M: the comparison
  have hs1DS : DS (ctr (σQ Mm) (τ.seq 999)) 15 ⟨σM Mm, τ⟩ := R.le_trans hs1c (R.ofQ_le (by decide))
  have cmp := logd_model (L := Lam Mm ⟨σM Mm, τ⟩ hs1H) (m := 2 * Mm + 2) hlp hlead (fun zr h => (rc zr h).1) hLG
    (herr _ hs1DS) hGP' hQb hGl hg heg hC
  -- N: the chosen root
  have hi : R.Le (inv ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩).re (R.ofQ 2) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (abs_re_le _)) (R.le_trans (norm_invW_le (mul_inv _ ⟨0, zs1.hk⟩)
      (δ := invSucc 0) (by decide) zs1.hk) (R.le_of_eqv (R.ofQ_eqv (by decide))))
  have hβ := hin a₀ ha hza
  have hsep := (rc a₀ ha).1
  have hm := wkn_mul hsep
  have hxim : R.Eqv (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -a₀).im (R.ofQ 0) := by
    change R.Eqv ((τ + -R.ofQ (mq T)) + -a₀.im) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.add_respects hτ (R.eqv_refl _)) (R.eqv_refl _)) ?_
    change R.Eqv ((R.ofQ (mq T) + a₀.im + -R.ofQ (mq T)) + -a₀.im) (R.ofQ 0)
    exact RE.eqv [a₀.im] (e1 := .add (.add (.add (.const (mq T)) (.var 0)) (.neg (.const (mq T)))) (.neg (.var 0)))
      (e2 := .const 0) fun v => by qrc
  have hxre : R.Eqv (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -a₀).re (σM Mm + -(zcT T + a₀).re) := by
    change R.Eqv ((σM Mm + -R.ofQ σc) + -a₀.re) (σM Mm + -(R.ofQ σc + a₀.re))
    exact RE.eqv [σM Mm, a₀.re] (e1 := .add (.add (.var 0) (.neg (.const σc))) (.neg (.var 1)))
      (e2 := .add (.var 0) (.neg (.add (.const σc) (.var 1)))) fun v => by qrc
  have hw : R.Eqv ((wkn a₀ (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)).re * (σM Mm + -(zcT T + a₀).re)) (R.ofQ 1) := by
    refine R.eqv_trans ?_ hm.1
    change R.Eqv _ ((((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -a₀).re * (wkn a₀ (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)).re +
      -((((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -a₀).im * (wkn a₀ (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)).im))
    refine R.eqv_symm (R.eqv_trans (R.add_respects (R.mul_respects hxre (R.eqv_refl _))
      (R.neg_respects (R.mul_respects hxim (R.eqv_refl _)))) ?_)
    exact RE.eqv [(wkn a₀ (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)).re, (wkn a₀ (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)).im,
      σM Mm + -(zcT T + a₀).re] (e1 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.var 0) (.var 2)) fun v => by qrc
  have hd : R.Le (R.ofQ 0) (σM Mm + -(zcT T + a₀).re) := by
    refine R.le_trans ?_ (R.add_le_add (R.le_refl (σM Mm)) (R.neg_le_neg hβ))
    exact R.le_trans (R.ofQ_le (q_mroot Mm)) (R.le_of_eqv (RE.eqv []
      (e1 := .const (1 + invSucc Mm + -(1 + invSucc (2 * Mm + 1))))
      (e2 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const (1 + invSucc (2 * Mm + 1)))))
      fun _ => Q.eqv_refl _))
  obtain ⟨s, t, hst⟩ := List.append_of_mem ha
  have eW : Eqv (wsumL (pfactor (DM z T + 3) (zpT z T) hlp hlead).1 (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T))
      (wkn a₀ (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T) + wsumL (s ++ t) (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)) := by
    rw [hst]; exact wsumL_mid s t a₀ _ _
  have hmem : ∀ zr, zr ∈ s ++ t → zr ∈ (pfactor (DM z T + 3) (zpT z T) hlp hlead).1 := by
    intro zr hzr; rw [hst]; exact mem_mid hzr
  have hlst : (s ++ t).length = DM z T + 2 := by
    have h := hlen; rw [hst] at h; simp only [List.length_append, List.length_cons] at h ⊢; omega
  have hW := wsum_re_lower (m := 2 * Mm + 2) (by omega) (x := (⟨σM Mm, τ⟩ : Cx) + -zcT T) (δ := qR52) (by decide) (s ++ t)
    (fun zr h => (rc zr (hmem zr h)).1) (fun zr h => (rc zr (hmem zr h)).2)
  rw [hlst] at hW
  exact ⟨_, hw, hd, fin_lemma3 cmp hi eW hW⟩

set_option maxHeartbeats 1000000 in
/-- **The core of the zero-free region at a root of the model**: `σ − β ≥ 4/K`. -/
theorem zf_core_root_w (z1 T1 z2 T2 Mm KK1 KK2 : Nat) (hT1 : 6 ≤ T1) (hT2 : 6 ≤ T2) (hMm : 1 ≤ Mm)
    (hB : 2 * etaB 0 2 ≤ Mm + 1) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM z1 T1 + 3) (zpT z1 T1) (zpT_hlp z1 T1) (zpT_hlead z1 T1)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4)))
    (hγ1 : R.Le (R.abs ((zcT T1 + a₀).im + -R.ofQ (mq T1))) (R.ofQ qW)) (hM7 : 7 ≤ Mm)
    (hγ2 : R.Le (R.abs (((zcT T1 + a₀).im + (zcT T1 + a₀).im) + -R.ofQ (mq T2))) (R.ofQ qH))
    (hX1 : Q.Lt (mq 4 * (eM z1 T1 * eM z1 T1)) (ℓx Mm * ℓx Mm))
    (hK1 : Q.Le (mq (KK1 + 1) * eM z1 T1) (mq 1))
    (hC1 : Q.Le (mq 2 * ((εd KK1 + qbF z1 T1 Mm * eM z1 T1) * (εd KK1 + qbF z1 T1 Mm * eM z1 T1)))
      ((gMz Mm * 1) * (gMz Mm * 1)))
    (hX2 : Q.Lt (mq 4 * (eM z2 T2 * eM z2 T2)) (ℓx Mm * ℓx Mm))
    (hK2 : Q.Le (mq (KK2 + 1) * eM z2 T2) (mq 1))
    (hC2 : Q.Le (mq 2 * ((εd KK2 + qbF z2 T2 Mm * eM z2 T2) * (εd KK2 + qbF z2 T2 Mm * eM z2 T2)))
      ((gMz Mm * 1) * (gMz Mm * 1)))
    (hg : 0 < (gMz Mm).num) (heg : 0 < (gMz Mm * 1).num) (hK : 0 < (KZ z1 T1 z2 T2 Mm).num) :
    R.Le (R.ofQ (Q.inv (KZ z1 T1 z2 T2 Mm) hK * 4)) (σM Mm + -(zcT T1 + a₀).re) := by
  obtain ⟨w, hw, hd, h1⟩ := point_root_w z1 T1 Mm KK1 hT1 hMm ha hza (τ := (zcT T1 + a₀).im) (R.eqv_refl _) hγ1 hM7
    hX1 hK1 hg heg hC1
  have h2 := point_free z2 T2 Mm KK2 hT2 hMm hγ2 hX2 hK2 hg heg hC2
  have h0 := lam_pole hB
  have h341 := lam_341 (j := Mm) (σ := σM Mm) (R.le_refl _) (zcT T1 + a₀).im
  exact landau_341 h341 (R.le_trans h0 (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2))))
    (e2 := .const (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2)))) fun _ => Q.eqv_refl _))) h1 h2 hw hd hK

/-- **The size condition holds**: `2(116 + 8(M+1)(D+3))(4M+12) ≤ T₁ + 8`. -/
theorem big_ok_w (a b c : Nat) {T1 T2 : Nat} (h12 : T1 ≤ T2) (h21 : T2 ≤ 2 * T1 + 8)
    (hbig : 2 * blen (4 * CcZ a b c) + 32 ≤ blen (T1 + 8)) :
    2 * (116 + 8 * (MmL a b c (blen (T2 + 8)) + 1) * (DmL a b (blen (T2 + 8)) + 3)) * (4 * MmL a b c (blen (T2 + 8)) + 12)
      ≤ T1 + 8 := by
  have hL1 : blen (T1 + 8) ≤ blen (T2 + 8) := blen_mono (by omega)
  have hL2 : blen (T2 + 8) ≤ blen (T1 + 8) + 1 :=
    Nat.le_trans (blen_mono (show T2 + 8 ≤ 2 * (T1 + 8) by omega)) (blen_two_mul _)
  generalize blen (T2 + 8) = L at *
  have hL : 1 ≤ L := by omega
  have b1 := big_le (D := DmL a b L) (M := MmL a b c L) hL (DmL_le a b hL) (MmL_le a b c hL)
  have b2 := cube_le_pow (4 * CcZ a b c) L (by omega)
  have b3 : 2 ^ L = 4 * 2 ^ (L - 2) := by
    rw [show L = L - 2 + 2 by omega, Nat.pow_add]; simp only [Nat.add_sub_cancel]; iring
  have b4 : 2 ^ (L - 2) ≤ 2 ^ (blen (T1 + 8) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have b5 := pow_blen_pred (show 1 ≤ T1 + 8 by omega)
  have b6 : CcZ a b c * (L * L * L) ≤ 2 ^ (L - 2) := by
    have e : 4 * CcZ a b c * (L * L * L) = 4 * (CcZ a b c * (L * L * L)) := by iring
    rw [e, b3] at b2
    generalize CcZ a b c * (L * L * L) = P at b2 ⊢
    generalize 2 ^ (L - 2) = Q at b2 ⊢
    omega
  exact Nat.le_trans b1 (Nat.le_trans b6 (Nat.le_trans b4 b5))

set_option maxHeartbeats 4000000 in
/-- **The zero-free region for the model's roots**, generic in the degree bound. -/
theorem zf_log_root_gen_w (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 T2 : Nat} (hT1 : 6 ≤ T1)
    (h12 : T1 ≤ T2) (h21 : T2 ≤ 2 * T1 + 8) (hbig : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8)) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4)))
    (hγ1 : R.Le (R.abs ((zcT T1 + a₀).im + -R.ofQ (mq T1))) (R.ofQ qW))
    (hγ2 : R.Le (R.abs (((zcT T1 + a₀).im + (zcT T1 + a₀).im) + -R.ofQ (mq T2))) (R.ofQ qH)) :
    R.Le (zcT T1 + a₀).re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (T2 + 8)) + 6))) := by
  have hbig' := big_ok_w a b C0n h12 h21 hbig
  generalize hL : blen (T2 + 8) = L at hbig' ⊢
  -- the degrees
  have hD1 : DM (T1 + 6 + 2) T1 ≤ DmL a b L := by
    have h := hdeg (T1 + 6)
    have hm : blen (T1 + 6 + 2) ≤ L := hL ▸ blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  have hD2 : DM (T2 + 6 + 2) T2 ≤ DmL a b L := by
    have h := hdeg (T2 + 6)
    have hm : blen (T2 + 6 + 2) ≤ L := hL ▸ blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  -- the precisions
  have hA1 := bpA_ge (T1 + 6 + 2) (T1 + 6)
  have hA2 := bpA_ge (T2 + 6 + 2) (T2 + 6)
  have hMm1 : MmL a b C0n L + 1 = 8 * DmL a b L + 6 * C0n + 48 := by unfold MmL; omega
  generalize MmL a b C0n L = Mm at hbig' hMm1 ⊢
  generalize DmL a b L = Dm at hbig' hD1 hD2 hMm1
  -- the size facts
  have hy : 4 * Mm + 8 ≤ 4 * Mm + 12 := by omega
  have hbX : 2 * 116 * (4 * Mm + 12) ≤ T1 + 8 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right 116 _))) hbig'
  have hq1 : 116 + 2 * (2 * (2 * Mm + 2) + (DM (T1 + 6 + 2) T1 + 2) * (2 * (2 * Mm + 2))) ≤
      116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 2 * (2 * (2 * Mm + 2) + (DM (T1 + 6 + 2) T1 + 2) * (2 * (2 * Mm + 2))) =
        8 * (Mm + 1) * (DM (T1 + 6 + 2) T1 + 3) := by iring
    rw [e]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hq2 : 116 + 1 * ((DM (T2 + 6 + 2) T2 + 3) * (2 * (2 * Mm + 2))) ≤ 116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 1 * ((DM (T2 + 6 + 2) T2 + 3) * (2 * (2 * Mm + 2))) = 4 * (Mm + 1) * (DM (T2 + 6 + 2) T2 + 3) := by iring
    rw [e]
    have := Nat.mul_le_mul_left (4 * (Mm + 1)) (show DM (T2 + 6 + 2) T2 + 3 ≤ Dm + 3 by omega)
    have e2 : 8 * (Mm + 1) * (Dm + 3) = 2 * (4 * (Mm + 1) * (Dm + 3)) := by iring
    omega
  -- the Cauchy scales
  have hKK1 : 2 * (T1 + 7 + 1) ≤ bpA (T1 + 6 + 2) (T1 + 6) ∧ T1 + 8 ≤ T1 + 7 + 1 := ⟨by omega, by omega⟩
  have hA1' : 1 ≤ bpA (T1 + 6 + 2) (T1 + 6) := by omega
  have hA2' : 1 ≤ bpA (T2 + 6 + 2) (T2 + 6) := by omega
  -- the conditions
  have hX1 := condX2 (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA1'
    (by have := xs_cond (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) (by omega) (by omega); omega)
  have hX2 := condX2 (A := bpA (T2 + 6 + 2) (T2 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA2'
    (by have := xs_cond (A := bpA (T2 + 6 + 2) (T2 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) (by omega) (by omega); omega)
  have hK1 := condK2 (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) hA1' (by omega)
  have hK2 := condK2 (KK := bpA (T2 + 6 + 2) (T2 + 6) - 1) hA2' (by omega)
  have hq1' : 116 + 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) ≤ 116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) = 4 * (Mm + 1) * (DM (T1 + 6 + 2) T1 + 3) := by iring
    rw [e]
    have := Nat.mul_le_mul_left (4 * (Mm + 1)) (show DM (T1 + 6 + 2) T1 + 3 ≤ Dm + 3 by omega)
    have e2 : 8 * (Mm + 1) * (Dm + 3) = 2 * (4 * (Mm + 1) * (Dm + 3)) := by iring
    omega
  have hC1 := condC_core (hqb := qbF_eqv (T1 + 6 + 2) T1 Mm) (hε := one_e (bpA (T1 + 6 + 2) (T1 + 6) - 1))
    (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) (hKA := Nat.le_refl _) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq1')) hbig') ?_)
      omega)
  have hC2 := condC_core (hqb := qbF_eqv (T2 + 6 + 2) T2 Mm) (hε := one_e (bpA (T2 + 6 + 2) (T2 + 6) - 1))
    (KK := bpA (T2 + 6 + 2) (T2 + 6) - 1) (hKA := Nat.le_refl _) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq2)) hbig') ?_)
      omega)
  have hg : 0 < (gMz Mm).num := by unfold gMz; simp only [mul_num, invSucc]; decide
  have heg : 0 < (gMz Mm * 1).num := by unfold gMz; simp only [mul_num, invSucc, show (1 : Q).num = 1 from rfl]; decide
  have hB : 2 * etaB 0 2 ≤ Mm + 1 := by unfold C0n at hMm1; omega
  have zfc := zf_core_root_w (T1 + 6 + 2) T1 (T2 + 6 + 2) T2 Mm (bpA (T1 + 6 + 2) (T1 + 6) - 1)
    (bpA (T2 + 6 + 2) (T2 + 6) - 1) hT1 (by omega) (by omega) hB ha hza hγ1 (by omega) hγ2 hX1 hK1 hC1 hX2 hK2 hC2 hg heg kz_pos
  have kb := kz_bound (z1 := T1 + 6 + 2) (T1 := T1) (z2 := T2 + 6 + 2) (T2 := T2) hD1 hD2 hMm1
  exact final_re (R.le_trans (R.ofQ_le (inv_bound kz_pos kb)) zfc)


set_option maxHeartbeats 1000000 in
/-- The zero-free region for the model's roots, generic in the degree bound: a root `a₀` of the model at height `T₁` (precision `T₁ + 8`),
inside its box and with `|Im(c + a₀) − T₁| ≤ 11/20`, `T₁` past the threshold, has
**`Re(c + a₀) ≤ 1 − 1/(7M + 7)`**, `M = 8(aL + b) + 6C₀ + 47`, `L = blen(2T₁ + 10)`. -/
theorem zf_model_gen_w (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 : Nat} (hT1 : 6 ≤ T1)
    (hbig : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8)) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4)))
    (hγ1 : R.Le (R.abs ((zcT T1 + a₀).im + -R.ofQ (mq T1))) (R.ofQ qW)) :
    R.Le (zcT T1 + a₀).re
      (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (2 * T1 + 16)) + 6))) := by
  have g1 : R.Le (R.ofQ (mq T1 + -qW)) (zcT T1 + a₀).im := lo_of_absQ hγ1
  have g2 : R.Le (zcT T1 + a₀).im (R.ofQ (mq T1 + qW)) := hi_of_absQ hγ1
  have q2 : Q.Le (mq T1) ((mq T1 + -qW) + (mq T1 + -qW)) := by
    unfold Q.Le mq ofInt qW; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
  have hγγ : R.Le (R.ofQ (mq T1)) ((zcT T1 + a₀).im + (zcT T1 + a₀).im) :=
    R.le_trans (R.le_trans (R.ofQ_le q2)
      (R.le_of_eqv (RE.eqv [] (e1 := .const ((mq T1 + -qW) + (mq T1 + -qW)))
        (e2 := .add (.const (mq T1 + -qW)) (.const (mq T1 + -qW))) fun _ => Q.eqv_refl _))) (R.add_le_add g1 g1)
  obtain ⟨g3, g4⟩ := round_near (by omega) hγγ
  generalize rnd (((zcT T1 + a₀).im + (zcT T1 + a₀).im).seq 999) = T2 at g3 g4
  have hγ2 := abs_sub_le_Q g3 g4
  have h12 : T1 ≤ T2 := by
    have h := R.ofQ_le_reflect (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const ((mq T1 + -qW) + (mq T1 + -qW))) (e2 := .add (.const (mq T1 + -qW)) (.const (mq T1 + -qW)))
      fun _ => Q.eqv_refl _)) (R.add_le_add g1 g1)) g4)
    unfold Q.Le mq ofInt at h; simp only [qH, qW, add_num, add_den, neg_num, neg_den] at h; push_cast at h; omega
  have h21 : T2 ≤ 2 * T1 + 8 := by
    have h := R.ofQ_le_reflect (R.le_trans g3 (R.le_trans (R.add_le_add g2 g2) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq T1 + qW)) (.const (mq T1 + qW))) (e2 := .const ((mq T1 + qW) + (mq T1 + qW)))
      fun _ => Q.eqv_refl _))))
    unfold Q.Le mq ofInt at h; simp only [qH, qW, add_num, add_den, neg_num, neg_den] at h; push_cast at h; omega
  have res := zf_log_root_gen_w a b hdeg hT1 h12 h21 hbig ha hza hγ1 hγ2
  have hM := MmL_mono a b C0n (blen_mono (show T2 + 8 ≤ 2 * T1 + 16 by omega))
  exact R.le_trans res (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti (by omega)))))

end Cx

end TDLean.Constructive
