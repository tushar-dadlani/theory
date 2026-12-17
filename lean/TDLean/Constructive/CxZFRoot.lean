/-
  TDLean.Constructive.CxZFRoot -- **W365: Landau's inequality at a root of the model**.

  The roots of the polynomial model `κ p(s − c)` of `G = (s−1)ζ` at height `T` are data (`pfactor`). For a root `a₀`
  inside the model's box, at the point `σ + iτ` level with it (`τ = Im(c + a₀)`), the term `1/(σ + iτ − c − a₀)` of the
  model's log-derivative is the real number `w = 1/(σ − β)`, `β = Re(c + a₀)`; every other root is left of the line or
  far (`Cx.root_case`). So **`Re(−ζ′/ζ)(σ + iτ) ≤ c₁ − w`** with the constant of `Cx.point_zero`
  (**`Cx.point_root`**), with no zero of `ζ` needed: the input of a zero-free region for the model's roots.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFCore
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zpT_hlp (z T : Nat) : (zpT z T).length = DM z T + 3 + 1 := by rw [zpT_length]

theorem zpT_hlead (z T : Nat) : Eqv (pcoef (zpT z T) (DM z T + 3)) (ofR (R.ofQ 1)) := by
  have h := mon_lead (bpKη z (T + 6)) (gpoly (zcT T) (bpN0 z (T + 6)) (bpD z (T + 6)))
  rw [gpoly_length] at h
  exact h

theorem wsum_swap_alg (a b c : Cx) : Eqv (a + (b + c)) (b + (a + c)) :=
  eqv_trans (eqv_symm (add_assoc' _ _ _)) (eqv_trans (add_respects (add_comm' _ _) (eqv_refl _)) (add_assoc' _ _ _))

theorem wsumL_mid (s t : List Cx) (a : Cx) (m : Nat) (x : Cx) :
    Eqv (wsumL (s ++ a :: t) m x) (wkn a m x + wsumL (s ++ t) m x) := by
  induction s with
  | nil => exact eqv_refl _
  | cons z s ih => exact eqv_trans (add_respects (eqv_refl _) ih) (wsum_swap_alg _ _ _)

theorem mem_mid {s t : List Cx} {a zr : Cx} (h : zr ∈ s ++ t) : zr ∈ s ++ a :: t := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append.mpr (Or.inl h)
  · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))

theorem q_mroot (Mm : Nat) : Q.Le 0 (1 + invSucc Mm + -(1 + invSucc (2 * Mm + 1))) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
  have h : (0 : Int) ≤ (Mm : Int) * Mm := Int.mul_nonneg (by omega) (by omega)
  revert h; iring_nf; intro h; omega

theorem fin_lemma3 {L i W K Wr : Cx} {cq : Q} (hcmp : R.Le (L + -i + W).re (R.ofQ 1)) (hi : R.Le i.re (R.ofQ 2))
    (hW : Eqv W (K + Wr)) (hWr : R.Le (-Wr.re) (R.ofQ cq)) : R.Le L.re (R.ofQ (1 + 2 + cq) + -K.re) := by
  have h1 : R.Le (L + -i + (K + Wr)).re (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.eqv_symm (add_respects (eqv_refl _) hW).1) hcmp
  refine R.le_trans (R.le_of_eqv (RE.eqv [L.re, i.re, K.re, Wr.re] (e1 := .var 0)
      (e2 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.var 3))) (.var 1)) (.neg (.var 3)))
        (.neg (.var 2))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add h1 hi) hWr) (R.le_refl _)) (R.le_of_eqv (RE.eqv [K.re]
      (e1 := .add (.add (.add (.const 1) (.const 2)) (.const cq)) (.neg (.var 0)))
      (e2 := .add (.const (1 + 2 + cq)) (.neg (.var 0))) fun v => by qrc)))

set_option maxHeartbeats 4000000 in
/-- **Landau at a root of the model**: for a root `a₀` of the plain model at height `T` inside its box, at the point
`σ + iτ`, `τ = Im(c + a₀)`: `Re(−ζ′/ζ)(σ + iτ) ≤ c₁ − w` with `w(σ − β) = 1`, `β = Re(c + a₀)`. -/
theorem point_root (z T Mm KK : Nat) (hT : 6 ≤ T) (hMm : 1 ≤ Mm) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM z T + 3) (zpT z T) (zpT_hlp z T) (zpT_hlead z T)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4))) {τ : R} (hτ : R.Eqv τ (zcT T + a₀).im)
    (hγ : R.Le (R.abs (τ + -R.ofQ (mq T))) (R.ofQ qH))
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
  obtain ⟨hy1, hy2, hy3⟩ := read_y0 hγ
  have hs1c : R.Le (norm ((⟨σM Mm, τ⟩ : Cx) + -ctr (σQ Mm) (τ.seq 999))) (R.ofQ (invSucc 999)) := by
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
      (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const (1 + invSucc Mm)))) (e2 := .const 0)
      fun v => by qrc)) (R.abs_of_nonneg (R.le_refl _)))) hy3) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 0) (.const (invSucc 999))) (e2 := .const (invSucc 999))
        fun _ => show Q.Eqv (0 + invSucc 999) (invSucc 999) by decide))
  have zs1 : Zone T (⟨σM Mm, τ⟩ : Cx) := zoneM hT hMm hy1 hy2 (R.le_trans hs1c (R.ofQ_le (by decide)))
  -- D: the box and `G` on it
  have hw : Q.Le 0 (invSucc 3) := invSucc_nonneg 3
  have hbox : ∀ s, Box (σQ Mm) (τ.seq 999) (invSucc 3) s → EDom 1 (T + 6) s := fun s hb =>
    have hz := box_zone hT hMm hy1 hy2 hb
    ⟨hz.hs, hz.hS⟩
  have hDB : Q.Le (mq 4 * rho 15) (invSucc 3) := by decide
  have hS1 : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 7))) :=
    fun s hs => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (box_zone hT hMm hy1 hy2 (db_box15 hs)).hS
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
    have hz := box_zone hT hMm hy1 hy2 hb
    R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (clampE w hb hz.hs hz.hS))) (eqv_refl _))) (hmod w hz)
  -- F: `H` and the bounds
  have hR : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (s + -zcT T)) (R.ofQ (mq 4)) :=
    fun s hs => (box_zone hT hMm hy1 hy2 (db_box15 hs)).hu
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

end Cx

end TDLean.Constructive
