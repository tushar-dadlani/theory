/-
  TDLean.Constructive.CxZFPoint -- **W294e: Landau's inequality at a zero of `ζ`, instantiated**.

  For a zero `ρ = β + iγ` of `ζ` (as `G(ρ) = 1 + (ρ − 1)η(ρ) = 0`) with `|γ − T| ≤ 1/2`, `T ≥ 6`, and
  `σ = 1 + 1/(M+1)`: **`Re(−ζ′/ζ)(σ + iγ) ≤ c₁ − w`** with `w(σ − β) = 1`, `σ − β ≥ 0` and
  `c₁ = 3 + (D + 2)·4/5` (`Cx.point_zero`), as soon as the precision `A` of the model satisfies three
  rational conditions (exclusion, the Cauchy scale `K`, the comparison).

  The proof assembles: the model through the zero (`Cx.zm_shift`, `Cx.zm_G`), `G` clamped to a box of
  half-width `1/4` around a rational point next to `σ + iγ` (`Cx.GT`), Cauchy's estimate for the derivative
  error (`Cx.model_deriv_err`, radius `1/64`, `α = 1/3`, `β = 29`), `(L − 1/(s−1))G = −G′` (`Cx.lam_G`),
  `‖G‖ ≥ ℓ/2` (`Cx.G_low`), the roots of the model through the zero (`Cx.pfactor`), each to the left of
  the line or far (`Cx.root_case`, `Cx.excl_at`), and the comparison (`Cx.logd_zero`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFExcl
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The model's data at height `T`. -/
abbrev κM (z T : Nat) : Cx := ofR (R.ofQ (invSucc (bpKη z (T + 6))))
abbrev eM (z T : Nat) : Q := invSucc (bpA z (T + 6) - 1)
abbrev DM (z T : Nat) : Nat := bpD z (T + 6)
/-- `σ = 1 + 1/(M+1)`. -/
abbrev σM (Mm : Nat) : R := R.ofQ 1 + R.ofQ (invSucc Mm)
abbrev σQ (Mm : Nat) : Q := 1 + invSucc Mm
/-- `ℓ` for the exclusion line `1 + 1/(2M+2)`. -/
abbrev ℓx (Mm : Nat) : Q := invSucc (2 * ((2 * Mm + 1) + 2) + 2 - 1)
/-- `g = ℓ/2` with `ℓ = 1/(2M + 5)`. -/
abbrev gMz (Mm : Nat) : Q := invSucc (2 * (Mm + 2) + 2 - 1) * invSucc 1
/-- The derivative error `4·29/(K+1)`. -/
abbrev εd (KK : Nat) : Q := mq (2 * (1 * 2)) * mq 29 * invSucc KK
/-- The bound of `‖1/(s − ρ) + Σ 1/(s − c − z)‖`. -/
abbrev qbM (z T Mm : Nat) : Q := mq 2 * mq (2 * Mm + 2) + mq (DM z T + 2) * (mq 2 * mq (2 * Mm + 2))
/-- `c₁ = 3 + (D + 2)·(2/(5/2))`. -/
abbrev c1M (z T : Nat) : Q := 1 + 2 + mq (DM z T + 2) * (mq 2 * Q.inv qR52 (by decide))

theorem zpT_length (z T : Nat) : (zpT z T).length = DM z T + 2 + 2 := by
  unfold zpT; rw [mon_length, gpoly_length]

theorem zq_length (z T : Nat) (u : Cx) : (pquo (zpT z T) u).length = DM z T + 2 + 1 := by
  rw [pquo_length, zpT_length]; omega

theorem zq_lead (z T : Nat) (u : Cx) : Eqv (pcoef (pquo (zpT z T) u) (DM z T + 2)) (ofR (R.ofQ 1)) := by
  refine eqv_trans (pquo_lead u (zpT z T) (DM z T + 2) (zpT_length z T)) ?_
  have h := mon_lead (bpKη z (T + 6)) (gpoly (zcT T) (bpN0 z (T + 6)) (bpD z (T + 6)))
  rw [gpoly_length] at h
  exact h

abbrev qZ38 : Q := ⟨3, 8, by decide⟩
/-- The height tolerance `11/20`. -/
abbrev qH : Q := ⟨11, 20, by decide⟩

/-- `‖κ‖ ≤ 1`. -/
theorem κM_bd (z T : Nat) : R.Le (norm (κM z T)) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))))
    (R.ofQ_le (Q.le_trans (invSucc_anti (Nat.zero_le _)) (by decide)))

/-- The zone of points near `σ + iy₀`. -/
theorem zoneM {T Mm : Nat} (hT : 6 ≤ T) (hMm : 1 ≤ Mm) {y0 : Q} (hy1 : Q.Le (mq T + -qZ35) y0)
    (hy2 : Q.Le y0 (mq T + qZ35)) {w : Cx} (hw : R.Le (norm (w + -ctr (σQ Mm) y0)) (R.ofQ (invSucc 1))) : Zone T w :=
  zone_of hT (Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv 1 (1 + 0))) (Q.add_le_add (Q.le_refl _) (invSucc_nonneg Mm)))
    (by unfold Q.Le invSucc; simp only [qZ32, add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega) hy1 hy2 hw

/-- The box of half-width `1/4` lies in the zone. -/
theorem box_zone {T Mm : Nat} (hT : 6 ≤ T) (hMm : 1 ≤ Mm) {y0 : Q} (hy1 : Q.Le (mq T + -qZ35) y0)
    (hy2 : Q.Le y0 (mq T + qZ35)) {s : Cx} (hb : Box (σQ Mm) y0 (invSucc 3) s) : Zone T s :=
  zoneM hT hMm hy1 hy2 (R.le_trans (R.add_le_add hb.1 hb.2) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1))
    fun _ => show Q.Eqv (invSucc 3 + invSucc 3) (invSucc 1) by decide)))

theorem box_of_norm {s : Cx} {x0 y0 r w : Q} (h : R.Le (norm (s + -ctr x0 y0)) (R.ofQ r)) (hrw : Q.Le r w) :
    Box x0 y0 w s :=
  ⟨R.le_trans (R.le_trans (abs_re_le (s + -ctr x0 y0)) h) (R.ofQ_le hrw),
    R.le_trans (R.le_trans (abs_im_le (s + -ctr x0 y0)) h) (R.ofQ_le hrw)⟩

theorem db_box15 {σ0 y0 : Q} {s : Cx} (h : DB (ctr σ0 y0) 15 s) : Box σ0 y0 (invSucc 3) s :=
  DB_box (by decide) h

theorem ds_db15 {z0 s : Cx} (h : DS z0 15 s) : DB z0 15 s := ds_db_gen h

theorem db_half {z0 s : Cx} (h : DB z0 15 s) : R.Le (norm (s + -z0)) (R.ofQ (invSucc 1)) :=
  R.le_trans h (R.ofQ_le (by decide))

/-- The reading `y₀` of `γ` is within `3/5` of `T`. -/
theorem read_y0 {T : Nat} {γ : R} (hγ : R.Le (R.abs (γ + -R.ofQ (mq T))) (R.ofQ qH)) :
    Q.Le (mq T + -qZ35) (γ.seq 999) ∧ Q.Le (γ.seq 999) (mq T + qZ35) ∧
      R.Le (R.abs (γ + -R.ofQ (γ.seq 999))) (R.ofQ (invSucc 999)) := by
  have a := abs_seq_le γ 999
  have a' : R.Le (R.abs (γ + -R.ofQ (γ.seq 999))) (R.ofQ (invSucc 999)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [γ, R.ofQ (γ.seq 999)] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qrc)) (R.abs_neg_eqv _)) a
  have lo := coord_lo hγ
  have hi := coord_hi hγ
  -- `y₀ ∈ [γ − 1/1000, γ + 1/1000] ⊂ [T − 3/5, T + 3/5]`
  refine ⟨R.ofQ_le_reflect ?_, R.ofQ_le_reflect ?_, a'⟩
  · refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((mq T + -qH) + -invSucc 999))
      (e2 := .add (.const (mq T + -qH)) (.neg (.const (invSucc 999)))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add lo (R.le_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg ?_))
        (R.le_of_eqv (RE.eqv [γ, R.ofQ (γ.seq 999)] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
          (e2 := .var 1) fun v => by qrc)))))
    · unfold Q.Le mq ofInt invSucc; simp only [qZ35, qH, add_num, add_den, neg_num, neg_den]; push_cast; omega
    · exact R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [γ, R.ofQ (γ.seq 999)]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)) a')
  · refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [γ, R.ofQ (γ.seq 999)] (e1 := .var 1)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)) (R.add_le_add hi
        (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) a')))) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq T + qH)) (.const (invSucc 999))) (e2 := .const ((mq T + qH) + invSucc 999))
          fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
    unfold Q.Le mq ofInt invSucc; simp only [qZ35, qH, add_num, add_den]; push_cast; omega

/-- The last step, for variables (so that the kernel never unfolds the root sum). -/
theorem fin_lemma {L i I W : Cx} {cq : Q} (hcmp : R.Le (L + -i + (I + W)).re (R.ofQ 1)) (hi : R.Le i.re (R.ofQ 2))
    (hW : R.Le (-W.re) (R.ofQ cq)) : R.Le L.re (R.ofQ (1 + 2 + cq) + -I.re) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [L.re, i.re, I.re, W.re] (e1 := .var 0)
      (e2 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.var 3))) (.var 1)) (.neg (.var 3)))
        (.neg (.var 2))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add hcmp hi) hW)
    (R.le_refl (-I.re))) (R.le_of_eqv ?_))
  exact RE.eqv [I.re] (e1 := .add (.add (.add (.const 1) (.const 2)) (.const cq)) (.neg (.var 0)))
    (e2 := .add (.const (1 + 2 + cq)) (.neg (.var 0))) fun v => by qrc

set_option maxHeartbeats 4000000 in
/-- **Landau at a zero, step 1**: the model through the zero, the box, and `G`'s derivative data. -/
theorem point_zero (z T Mm KK : Nat) (hT : 6 ≤ T) (hMm : 1 ≤ Mm) {ρ : Cx} (hρZ : Zone T ρ)
    (hγ : R.Le (R.abs (ρ.im + -R.ofQ (mq T))) (R.ofQ qH))
    (hzero : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 (T + 6) ρ hρZ.hs hρZ.hS) (ofR (R.ofQ 0)))
    (hX : Q.Lt (mq 4 * ((eM z T + eM z T) * (eM z T + eM z T))) (ℓx Mm * ℓx Mm))
    (hK : Q.Le (mq (KK + 1) * (eM z T + eM z T)) (mq 1))
    (hg : 0 < (gMz Mm).num) (heg : 0 < (gMz Mm * 1).num)
    (hC : Q.Le (mq 2 * ((εd KK + qbM z T Mm * (eM z T + eM z T)) * (εd KK + qbM z T Mm * (eM z T + eM z T))))
      ((gMz Mm * 1) * (gMz Mm * 1))) :
    ∃ w : R, R.Eqv (w * (σM Mm + -ρ.re)) (R.ofQ 1) ∧ R.Le (R.ofQ 0) (σM Mm + -ρ.re) ∧
      R.Le (Lam Mm ⟨σM Mm, ρ.im⟩ (R.le_refl _)).re (R.ofQ (c1M z T) + -w) := by
  have he0 : Q.Le 0 (eM z T) := invSucc_nonneg _
  -- A: the model at the zero
  have mρ := zm_G z T hρZ.hu hρZ.hS hρZ.hk hρZ.hσ hρZ.hs hρZ.hS
  -- B: the model through the zero, at every point of the zone
  have hshift : ∀ a (ha : Zone T a), R.Le (norm ((ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta 1 (T + 6) a ha.hs ha.hS) +
      -(κM z T * ((a + -ρ) * peval (pquo (zpT z T) (ρ + -zcT T)) (a + -zcT T))))) (R.ofQ (eM z T + eM z T)) :=
    fun a ha => zm_shift (zpT z T) (zm_G z T ha.hu ha.hS ha.hk ha.hσ ha.hs ha.hS) mρ hzero
  -- C: the reading of `γ` and the point `s₁ = σ + iγ`
  obtain ⟨hy1, hy2, hy3⟩ := read_y0 hγ
  have hs1c : R.Le (norm ((⟨σM Mm, ρ.im⟩ : Cx) + -ctr (σQ Mm) (ρ.im.seq 999))) (R.ofQ (invSucc 999)) := by
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
      (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const (1 + invSucc Mm)))) (e2 := .const 0)
      fun v => by qrc)) (R.abs_of_nonneg (R.le_refl _)))) hy3) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 0) (.const (invSucc 999))) (e2 := .const (invSucc 999))
        fun _ => show Q.Eqv (0 + invSucc 999) (invSucc 999) by decide))
  have zs1 : Zone T (⟨σM Mm, ρ.im⟩ : Cx) := zoneM hT hMm hy1 hy2 (R.le_trans hs1c (R.ofQ_le (by decide)))
  -- D: the box and `G` on it
  have hw : Q.Le 0 (invSucc 3) := invSucc_nonneg 3
  have hbox : ∀ s, Box (σQ Mm) (ρ.im.seq 999) (invSucc 3) s → EDom 1 (T + 6) s := fun s hb =>
    have hz := box_zone hT hMm hy1 hy2 hb
    ⟨hz.hs, hz.hS⟩
  have hDB : Q.Le (mq 4 * rho 15) (invSucc 3) := by decide
  have hS1 : ∀ s, DB (ctr (σQ Mm) (ρ.im.seq 999)) 15 s → R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 7))) :=
    fun s hs => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (box_zone hT hMm hy1 hy2 (db_box15 hs)).hS
      (R.le_of_eqv (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide)))))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (T + 6))) (.const 1)) (e2 := .const (mq (T + 7)))
        fun v => by qrc)))
  -- E: `G` on the box, its derivative data, and the model error on the Cauchy disc
  have hGd := (GT_der hw hbox hDB hS1).2
  have clampE : ∀ s (hb : Box (σQ Mm) (ρ.im.seq 999) (invSucc 3) s) (hs : ZStrip 1 s)
      (hS : R.Le (norm s) (R.ofQ (mq (T + 6)))), Eqv (eT hw hbox s) (eta 1 (T + 6) s hs hS) :=
    fun s hb hs hS => eta_eqv _ _ _ _ (clampSq_eqv hb)
  have clampD : ∀ s (hb : Box (σQ Mm) (ρ.im.seq 999) (invSucc 3) s) (hs : ZStrip 1 s)
      (hS : R.Le (norm s) (R.ofQ (mq (T + 6)))), Eqv (eTD hw hbox s) (etaD 1 (T + 6) s hs hS) :=
    fun s hb hs hS => etaD_eqv _ _ _ _ (clampSq_eqv hb)
  have herr : ∀ w, DS (ctr (σQ Mm) (ρ.im.seq 999)) 15 w → R.Le (norm (GT hw hbox w +
      -Hm (zcT T) (κM z T) ρ (pquo (zpT z T) (ρ + -zcT T)) w)) (R.ofQ (eM z T + eM z T)) := fun w hw' =>
    have hb := db_box15 (ds_db15 hw')
    have hz := box_zone hT hMm hy1 hy2 hb
    R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (clampE w hb hz.hs hz.hS))) (eqv_refl _))) (hshift w hz)
  -- F: `H` and the bounds
  have hR : ∀ s, DB (ctr (σQ Mm) (ρ.im.seq 999)) 15 s → R.Le (norm (s + -zcT T)) (R.ofQ (mq 4)) :=
    fun s hs => (box_zone hT hMm hy1 hy2 (db_box15 hs)).hu
  have hρB : ∀ s, DB (ctr (σQ Mm) (ρ.im.seq 999)) 15 s → R.Le (norm (s + -ρ)) (R.ofQ (mq (2 * T + 12))) :=
    fun s hs => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (box_zone hT hMm hy1 hy2 (db_box15 hs)).hS
      (R.le_of_eqv_of_le (norm_neg _) hρZ.hS)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq (T + 6))) (.const (mq (T + 6)))) (e2 := .const (mq (2 * T + 12))) fun v => by qrc)))
  have hHd := (H_der (zcT T) hR (κM_bd z T) hρB (pquo (zpT z T) (ρ + -zcT T))).2
  have hBH : ∀ s, DB (ctr (σQ Mm) (ρ.im.seq 999)) 15 s → R.Le (norm (Hm (zcT T) (κM z T) ρ (pquo (zpT z T) (ρ + -zcT T)) s))
      (R.ofQ (mq (1 * ((2 * T + 12) * pcBd (pquo (zpT z T) (ρ + -zcT T)) 4)))) := fun s hs =>
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (κM_bd z T) (R.le_trans (norm_mul_le _ _) (rmul_le2 (hρB s hs)
      (polyc_bd (zcT T) hR _ s hs) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.mul (.const (mq (2 * T + 12)))
        (.const (mq (pcBd (pquo (zpT z T) (ρ + -zcT T)) 4)))))
        (e2 := .const (mq (1 * ((2 * T + 12) * pcBd (pquo (zpT z T) (ρ + -zcT T)) 4)))) fun v => by qrc)))
  have hBH' : ∀ s, DB (ctr (σQ Mm) (ρ.im.seq 999)) 15 s → R.Le (norm (Hm' (zcT T) (κM z T) ρ (pquo (zpT z T) (ρ + -zcT T)) s))
      (R.ofQ (mq (1 * (1 * pcBd (pquo (zpT z T) (ρ + -zcT T)) 4 +
        (2 * T + 12) * pcBd (pder (pquo (zpT z T) (ρ + -zcT T))) 4)))) := fun s hs =>
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (κM_bd z T) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_mul_le _ _) (rmul_le2 one_le_mq1 (polyc_bd (zcT T) hR _ s hs) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (R.le_trans (norm_mul_le _ _) (rmul_le2 (hρB s hs) (polyc_bd (zcT T) hR _ s hs) (R.ofQ_le (ofInt_nonneg _))
        (norm_nonneg _))))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.add (.mul (.const (mq 1)) (.const (mq (pcBd (pquo (zpT z T) (ρ + -zcT T)) 4))))
        (.mul (.const (mq (2 * T + 12))) (.const (mq (pcBd (pder (pquo (zpT z T) (ρ + -zcT T))) 4))))))
      (e2 := .const (mq (1 * (1 * pcBd (pquo (zpT z T) (ρ + -zcT T)) 4 +
        (2 * T + 12) * pcBd (pder (pquo (zpT z T) (ρ + -zcT T))) 4)))) fun v => by qrc)))
  -- G: Cauchy's estimate for the derivative error at `s₁`
  have md := model_deriv_err hGd hHd (fun h => GT_resp hw hbox h) (fun h => GTD_resp hw hbox h)
    (fun h => mul_respects (eqv_refl _) (mul_respects (add_respects h (eqv_refl _))
      (peval_respects_arg _ (add_respects h (eqv_refl _)))))
    (fun h => mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (peval_respects_arg _
      (add_respects h (eqv_refl _)))) (mul_respects (add_respects h (eqv_refl _)) (peval_respects_arg _
        (add_respects h (eqv_refl _))))))
    (GT_bd hw hbox hS1) (GTD_bd hw hbox hS1) hBH hBH' herr hK (r := invSucc 63) (α := invSucc 2) (β := mq 29)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1c (j := 99) (by decide)
  have hGP' : R.Le (norm (GTD hw hbox ⟨σM Mm, ρ.im⟩ + -Hm' (zcT T) (κM z T) ρ (pquo (zpT z T) (ρ + -zcT T)) ⟨σM Mm, ρ.im⟩))
      (R.ofQ (εd KK)) := by
    have t := R.mul_le_mul_ofQ (invSucc_nonneg KK) md
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (GTD hw hbox ⟨σM Mm, ρ.im⟩ +
      -Hm' (zcT T) (κM z T) ρ (pquo (zpT z T) (ρ + -zcT T)) ⟨σM Mm, ρ.im⟩)] (e1 := .var 0)
      (e2 := .mul (.const (invSucc KK)) (.mul (.const (mq (KK + 1))) (.var 0))) fun v => by qrc)) (R.le_trans t
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc KK)) (.const (mq (2 * (1 * 2)) * mq 29)))
          (e2 := .const (εd KK)) fun v => by qrc)))
  -- H: the log-derivative identity at `s₁`, moved to the clamped `G`
  have hb1 : Box (σQ Mm) (ρ.im.seq 999) (invSucc 3) ⟨σM Mm, ρ.im⟩ := box_of_norm hs1c (by decide)
  have hs1H : ZHalf Mm (⟨σM Mm, ρ.im⟩ : Cx) := R.le_refl _
  have hE1 : EDom 1 (T + 6) (⟨σM Mm, ρ.im⟩ : Cx) := ⟨zs1.hs, zs1.hS⟩
  have lG := lam_G hs1H hE1 zs1.hk
  have eG1 : Eqv (GT hw hbox ⟨σM Mm, ρ.im⟩) (ofR (R.ofQ 1) + ((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) *
      eta 1 (T + 6) ⟨σM Mm, ρ.im⟩ hE1.1 hE1.2) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (clampE _ hb1 hE1.1 hE1.2))
  have eD1 : Eqv (GTD hw hbox ⟨σM Mm, ρ.im⟩) (eta 1 (T + 6) ⟨σM Mm, ρ.im⟩ hE1.1 hE1.2 +
      ((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) * etaD 1 (T + 6) ⟨σM Mm, ρ.im⟩ hE1.1 hE1.2) :=
    add_respects (clampE _ hb1 hE1.1 hE1.2) (mul_respects (eqv_refl _) (clampD _ hb1 hE1.1 hE1.2))
  have hLG : Eqv ((Lam Mm ⟨σM Mm, ρ.im⟩ hs1H + -inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩) *
      GT hw hbox ⟨σM Mm, ρ.im⟩) (-GTD hw hbox ⟨σM Mm, ρ.im⟩) :=
    eqv_trans (mul_respects (eqv_refl _) eG1) (eqv_trans lG (neg_respects (eqv_symm eD1)))
  -- I: `‖G(s₁)‖ ≥ g`
  have hGl : R.Le (R.ofQ (gMz Mm)) (norm (GT hw hbox ⟨σM Mm, ρ.im⟩)) := by
    have hz := zeta_lower_mu hs1H
    have hx : R.Le (R.ofQ 1) (norm ((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1))) := R.le_trans (R.ofQ_le (by decide)) zs1.hk
    have lo : R.Le (R.ofQ (gMz Mm)) (norm (((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) * zeta Mm ⟨σM Mm, ρ.im⟩ hs1H)) :=
      G_low (by simp only [invSucc]; decide) hx hz
    have z1 : Eqv (zeta Mm ⟨σM Mm, ρ.im⟩ hs1H) (inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩ +
        eta 1 (T + 6) ⟨σM Mm, ρ.im⟩ hE1.1 hE1.2) := zeta_eqv_zetaC hs1H hE1.1 hE1.2 ⟨0, zs1.hk⟩
    have z2 : Eqv (((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) * zeta Mm ⟨σM Mm, ρ.im⟩ hs1H)
        (ofR (R.ofQ 1) + ((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) * eta 1 (T + 6) ⟨σM Mm, ρ.im⟩ hE1.1 hE1.2) :=
      eqv_trans (mul_respects (eqv_refl _) z1) (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ _) (eqv_refl _)))
    exact R.le_of_le_of_eqv lo (norm_respects (eqv_trans z2 (eqv_symm eG1)))

  -- J: the roots of the model through the zero
  have hq := zq_length z T (ρ + -zcT T)
  have hql := zq_lead z T (ρ + -zcT T)
  have hκp : R.Le (norm (κM z T * peval (zpT z T) (ρ + -zcT T))) (R.ofQ (eM z T)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects (eqv_trans (eqv_symm (zero_add' _))
      (add_respects (eqv_symm hzero) (eqv_refl _))))) mρ
  have hcz : ∀ zr : Cx, Eqv ((zcT T + zr) + -zcT T) zr := fun zr =>
    eqv_trans (add_respects (add_comm' _ _) (eqv_refl _)) (eqv_trans (add_assoc' _ _ _) (eqv_trans
      (add_respects (eqv_refl _) (sub_self_zero _)) (eqv_symm (add_zero' _))))
  have hcn : R.Le (norm (zcT T)) (R.ofQ (mq 2 + mq T)) :=
    R.add_le_add (abs_ofQ_le (M := 2) (by unfold σc Q.abs Q.Le mq ofInt; decide)) (abs_ofQ_mq T)
  have rc : ∀ zr, zr ∈ (pfactor (DM z T + 2) (pquo (zpT z T) (ρ + -zcT T)) hq hql).1 →
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * Mm + 2) * (2 * Mm + 2))) * dsq 0 0 (((⟨σM Mm, ρ.im⟩ : Cx) + -zcT T) + -zr)) ∧
      (R.Le (R.ofQ 0) (((⟨σM Mm, ρ.im⟩ : Cx) + -zcT T) + -zr).re ∨
        R.Le (R.ofQ qR52) (norm (((⟨σM Mm, ρ.im⟩ : Cx) + -zcT T) + -zr))) := by
    intro zr hzr
    have hroot := pfactor_root hq hql hzr
    refine root_case (c := zcT T) (Mm := Mm) ?_ ?_ ?_
    · intro hz4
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
          eta 1 (T + 6) (zcT T + zr) hs haS)) (R.ofQ (eM z T + eM z T)) := fun hs => by
        have hu' : R.Le (norm (zcT T + zr + -zcT T)) (R.ofQ (mq 4)) := R.le_of_eqv_of_le (norm_respects (hcz zr)) hz4
        have hσ' : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + zr).re + R.ofQ (mq 4)) :=
          R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 15))) (.const (invSucc 15)))
            (e2 := .const (1 + invSucc 15 + invSucc 15)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le
              (by decide : Q.Le (1 + invSucc 15 + invSucc 15) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (RE.eqv []
                (e1 := .const (invSucc 1 + mq 4)) (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _))
                (R.add_le_add hs (R.le_refl _))))
        have mz := zm_G z T hu' haS hak hσ' hs haS
        have ep : Eqv (κM z T * peval (zpT z T) (zcT T + zr + -zcT T)) (κM z T * peval (zpT z T) (ρ + -zcT T)) :=
          eqv_trans (mul_respects (eqv_refl _) (eqv_trans (peval_respects_arg _ (hcz zr)) (eqv_trans
            (pquo_eval (ρ + -zcT T) zr (zpT z T)) (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
              hroot) (mul_zero_eqv _))) (eqv_symm (add_zero' _)))))) (eqv_refl _)
        exact R.le_trans (norm_split_le _ (κM z T * peval (zpT z T) (zcT T + zr + -zcT T))) (R.le_trans (R.add_le_add
          (R.le_of_eqv_of_le (norm_respects ep) hκp) mz) (R.le_of_eqv (RE.eqv []
            (e1 := .add (.const (eM z T)) (.const (eM z T))) (e2 := .const (eM z T + eM z T)) fun _ => Q.eqv_refl _)))
      have ex := excl_at (j' := 2 * Mm + 1) haS hak hG (Q.add_nonneg he0 he0) hX
      exact R.le_trans ex (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc (2 * Mm + 1))))
        (e2 := .const (1 + invSucc (2 * Mm + 1))) fun _ => Q.eqv_refl _))
    · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + invSucc Mm)) (e2 := .add (.const 1) (.const (invSucc Mm)))
        fun _ => Q.eqv_refl _)) (R.le_of_eqv (eqv_symm (ca_alg (zcT T) ⟨σM Mm, ρ.im⟩)).1)
    · have a1 : R.Le (R.abs (σM Mm + -R.ofQ σc)) (R.ofQ qZ38) := by
        refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const σc)))
          (e2 := .add (.const (σQ Mm)) (.neg (.const σc))) fun _ => Q.eqv_refl _)) (abs_sub_le_Q (R.ofQ_le ?_) (R.ofQ_le ?_))
        · unfold σc σQ Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; omega
        · unfold σc σQ Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; omega
      exact R.le_trans (R.add_le_add a1 hγ) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const qZ38) (.const qH)) (e2 := .const (qZ38 + qH))
        fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide)))
  -- K: the zero itself is left of the line; `1/(s₁ − ρ)` is real, `w (σ − β) = 1`
  have hβ : R.Le ρ.re (R.ofQ 1 + R.ofQ (invSucc (2 * Mm + 1))) :=
    excl_G (j' := 2 * Mm + 1) hρZ.hs hρZ.hS hρZ.hk (R.le_trans (R.le_of_eqv (norm_zero_eqv hzero))
      (R.ofQ_le (Q.add_nonneg he0 he0))) (Q.add_nonneg he0 he0) hX
  have hd0 : R.Le (R.ofQ (invSucc (2 * Mm + 1))) (σM Mm + -ρ.re) := by
    refine R.le_trans ?_ (R.add_le_add (R.le_refl (σM Mm)) (R.neg_le_neg hβ))
    refine R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * Mm + 1)))
      (e2 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.add (.const 1) (.const (invSucc (2 * Mm + 1)))))) fun v => ?_)
    simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hsep : R.Le (R.ofQ (invSucc (2 * Mm + 1))) (norm ((⟨σM Mm, ρ.im⟩ : Cx) + -ρ)) :=
    R.le_trans hd0 (R.le_trans (R.le_abs_self' _) (abs_re_le ((⟨σM Mm, ρ.im⟩ : Cx) + -ρ)))
  have hI := mul_inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ρ) ⟨2 * Mm + 1, hsep⟩
  have hw : R.Eqv ((inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ρ) ⟨2 * Mm + 1, hsep⟩).re * (σM Mm + -ρ.re)) (R.ofQ 1) :=
    R.eqv_trans (RE.eqv [(inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ρ) ⟨2 * Mm + 1, hsep⟩).re, σM Mm + -ρ.re, ρ.im,
        (inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ρ) ⟨2 * Mm + 1, hsep⟩).im]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 1) (.var 0)) (.neg (.mul (.add (.var 2) (.neg (.var 2))) (.var 3))))
      fun v => by qrc) hI.1
  -- L: the size of `Q = 1/(s₁ − ρ) + Σ 1/(s₁ − c − z)`
  have hlen := (pfactor (DM z T + 2) (pquo (zpT z T) (ρ + -zcT T)) hq hql).2.1
  have hδ : 0 < (invSucc (2 * Mm + 1)).num := by simp only [invSucc]; decide
  have hQb : R.Le (norm (inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ρ) ⟨2 * Mm + 1, hsep⟩ +
      wsumL (pfactor (DM z T + 2) (pquo (zpT z T) (ρ + -zcT T)) hq hql).1 (2 * Mm + 2) ((⟨σM Mm, ρ.im⟩ : Cx) + -zcT T)))
      (R.ofQ (qbM z T Mm)) := by
    have i1 := R.le_trans (norm_invW_le hI hδ hsep) (R.le_of_eqv (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _)
      (qinv_invSucc (2 * Mm + 1)))))
    have i2 := wsum_norm_le (m := 2 * Mm + 2) (by omega) _ (fun zr h => (rc zr h).1)
    rw [hlen] at i2
    exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add i1 i2) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 2 * mq (2 * Mm + 1 + 1))) (.const (mq (DM z T + 2) * (mq 2 * mq (2 * Mm + 2)))))
      (e2 := .const (qbM z T Mm)) fun v => by qrc)))
  -- M: the comparison
  have hs1DS : DS (ctr (σQ Mm) (ρ.im.seq 999)) 15 ⟨σM Mm, ρ.im⟩ := R.le_trans hs1c (R.ofQ_le (by decide))
  have cmp := logd_zero (L := Lam Mm ⟨σM Mm, ρ.im⟩ hs1H) (m := 2 * Mm + 2) hq hql (fun zr h => (rc zr h).1) hI hLG
    (herr _ hs1DS) hGP' hQb hGl hg heg hC
  -- N: the final inequality
  have hi : R.Le (inv ((⟨σM Mm, ρ.im⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩).re (R.ofQ 2) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (abs_re_le _)) (R.le_trans (norm_invW_le (mul_inv _ ⟨0, zs1.hk⟩)
      (δ := invSucc 0) (by decide) zs1.hk) (R.le_of_eqv (R.ofQ_eqv (by decide))))
  have hW := wsum_re_lower (m := 2 * Mm + 2) (by omega) (x := (⟨σM Mm, ρ.im⟩ : Cx) + -zcT T) (δ := qR52) (by decide) _
    (fun zr h => (rc zr h).1) (fun zr h => (rc zr h).2)
  rw [hlen] at hW
  refine ⟨_, hw, R.le_trans (R.ofQ_le (invSucc_nonneg _)) hd0, ?_⟩
  exact fin_lemma cmp hi hW

end Cx

end TDLean.Constructive
