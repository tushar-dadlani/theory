/-
  TDLean.Constructive.CxStirRatio -- **W680: `|Γ|` along a real shift, by Stirling** (practical Turing constants,
  part 29: the Stirling ratio for `K₁`, step 1).

  For `u = a + iy` with `a ≥ ½`, `y ≥ Y + 1` and a real shift `δ ≥ 0`, `v = u + δ`:
  **`|Γ(u)|² ≤ |Γ(v)|²·e^{2(δ − δ Re log v + 2ρ_Y)}`** (`Cx.gam_stir_ratio`), `ρ_Y = Cx.rhoBd`. From Stirling at both
  points (`Cx.stirling_all`, the constant cancels), `Γ(u) = Γ(v)e^{A(u) − A(v)}` with `A = φ + ρ`, and
  `Re(φ(u) − φ(v)) = (a − ½)(Re log u − Re log v) − y(Im log u − Im log v)·(−1) + δ − δ Re log v`, where both cross terms
  are `≤ 0`: `|u| ≤ |v|` (`Cx.R.log_mono`) and `arctan(y/(a+δ)) ≤ arctan(y/a)` (`R.arctan_mono`, `R.inv_anti`). So
  `|Γ(u)/Γ(v)| ≲ e^{δ}|v|^{−δ}`, where `Cx.gam_hratio` only gave a constant.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirConst
import TDLean.Constructive.LogAgree
import TDLean.Constructive.CxNTLog
import TDLean.Constructive.DirichletTerm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **`arctan` is monotone.** -/
theorem R.arctan_mono {x y : R} (h : R.Le x y) : R.Le (R.arctan x) (R.arctan y) := by
  have hM : 1 ≤ R.bound x + R.bound y + 1 := by omega
  have hx : R.Le (R.abs x) (R.ofQ (mq (R.bound x + R.bound y + 1))) :=
    R.le_trans (R.abs_le_bound1 x) (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  have hy : R.Le (R.abs y) (R.ofQ (mq (R.bound x + R.bound y + 1))) :=
    R.le_trans (R.abs_le_bound1 y) (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv hM
  have c := R.mean_value_cmp (F := R.arctan) (F' := R.atanF) (G := R.arctan) (G' := R.atanF)
    hA hA (fun h => R.arctan_respects h) (fun h => R.arctan_respects h)
    (fun t _ _ => R.le_of_eqv (R.abs_of_nonneg (R.atanF_nonneg t))) hM hx hy h
  exact R.le_of_sub_nonneg (R.le_trans (R.abs_nonneg _) c)

/-- **`1/x` is antitone** on `x > 0`. -/
theorem R.inv_anti {a a' : R} (ha : R.PosBound a) (ha' : R.PosBound a') (h : R.Le a a') :
    R.Le (R.inv a' ha') (R.inv a ha) := by
  have i' := R.inv_nonneg a' ha'
  have i0 := R.inv_nonneg a ha
  have h1 : R.Le (R.inv a' ha' * a) (R.inv a' ha' * a') := R.mul_le_mul_left' i' h
  have h2 : R.Le (R.inv a' ha' * a) (R.ofQ 1) :=
    R.le_trans h1 (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.mul_inv a' ha')))
  have e : R.Eqv (R.inv a' ha') ((R.inv a' ha' * a) * R.inv a ha) :=
    R.eqv_trans (RE.eqv [R.inv a' ha'] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrh2)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.mul_inv a ha)))
        (RE.eqv [R.inv a' ha', a, R.inv a ha] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qrh2))
  refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_nonneg h2 i0) (R.le_of_eqv ?_))
  exact RE.eqv [R.inv a ha] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrh2

namespace Cx

/-- The real part of `φ(u) − φ(u + δ)`, cross terms dropped. -/
theorem phk_shift_re {u : Cx} {δ : R} (hd : R.Le (R.ofQ (invSucc (2 * 0 + 1))) u.re)
    (hdv : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (u + ofR δ).re) (hδ : R.Le (R.ofQ 0) δ)
    (hy : R.Le (R.ofQ 0) u.im) :
    R.Le ((phk u hd 0).re + -(phk (u + ofR δ) hdv 0).re)
      (δ + -(δ * (lzk (u + ofR δ) hdv 0).re)) := by
  have pu := R.posBound_of_ge (2 * 0 + 1) (re_shift hd 0)
  have pv := R.posBound_of_ge (2 * 0 + 1) (re_shift hdv 0)
  -- the coordinates
  have ea : R.Eqv (wk u 0).re (u.re + R.ofQ (mq 0)) := R.eqv_refl _
  have hu0 : R.Le (R.ofQ 0) (wk u 0).re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) (re_shift hd 0)
  have hav : R.Le (wk u 0).re (wk (u + ofR δ) 0).re :=
    R.le_of_eqv_of_le (R.eqv_refl _) (R.le_trans (R.le_of_eqv (RE.eqv [u.re] (e1 := .add (.var 0) (.const (mq 0)))
      (e2 := .add (.add (.var 0) (.const 0)) (.const (mq 0))) fun v => by qrh2))
      (R.add_le_add (R.add_le_add (R.le_refl _) hδ) (R.le_refl _)))
  have ebv : R.Eqv (wk (u + ofR δ) 0).im (wk u 0).im :=
    RE.eqv [u.im] (e1 := .add (.add (.var 0) (.const 0)) (.const 0)) (e2 := .add (.var 0) (.const 0)) fun v => by qrh2
  have hb0 : R.Le (R.ofQ 0) (wk u 0).im := R.le_trans hy (R.le_of_eqv (RE.eqv [u.im] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by qrh2))
  -- `Re log u ≤ Re log v`
  have hr : R.Le (lzk u hd 0).re (lzk (u + ofR δ) hdv 0).re := by
    refine R.mul_le_mul_left' (R.ofQ_le (by unfold qhalf Q.Le; decide)) (R.log_mono _ _ ?_)
    refine R.add_le_add (rmul_le2 hav hav (R.le_trans hu0 hav) hu0) (R.le_of_eqv ?_)
    exact R.mul_respects (R.eqv_symm ebv) (R.eqv_symm ebv)
  -- `Im log v ≤ Im log u`
  have hi : R.Le (lzk (u + ofR δ) hdv 0).im (lzk u hd 0).im := by
    refine R.arctan_mono (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv ebv) (R.inv_nonneg _ _))
      (R.mul_le_mul_left' hb0 (R.inv_anti _ _ hav)))
  -- the algebra
  show R.Le ((((wk u 0).re + -R.ofQ qhalf) * (lzk u hd 0).re + -(((wk u 0).im + -R.ofQ 0) * (lzk u hd 0).im) + -(wk u 0).re) +
      -((((u.re + δ) + R.ofQ (mq 0)) + -R.ofQ qhalf) * (lzk (u + ofR δ) hdv 0).re + -((((u.im + R.ofQ 0) + R.ofQ 0) + -R.ofQ 0) * (lzk (u + ofR δ) hdv 0).im) +
        -((u.re + δ) + R.ofQ (mq 0)))) _
  generalize lzk u hd 0 = Lu at hr hi ⊢
  generalize lzk (u + ofR δ) hdv 0 = Lv at hr hi ⊢
  have ha2 : R.Le (R.ofQ 0) ((wk u 0).re + -R.ofQ qhalf) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.add (.const (invSucc (2 * 0 + 1)))
      (.const (mq 0))) (.neg (.const qhalf))) fun v => by unfold qhalf; qrh2))
      (R.add_le_add (R.add_le_add hd (R.le_refl _)) (R.le_refl _))
  have t1 : R.Le (((wk u 0).re + -R.ofQ qhalf) * Lu.re) (((wk u 0).re + -R.ofQ qhalf) * Lv.re) :=
    R.mul_le_mul_left' ha2 hr
  have t2 : R.Le ((wk u 0).im * Lv.im) ((wk u 0).im * Lu.im) := R.mul_le_mul_left' hb0 hi
  refine R.le_trans (R.le_of_eqv (RE.eqv [u.re, u.im, δ, Lu.re, Lu.im, Lv.re, Lv.im] (e1 := (.add (.add (.add (.mul (.add (.add (.var 0) (.const (mq 0))) (.neg (.const qhalf))) (.var 3)) (.neg (.mul (.add (.add (.var 1) (.const 0)) (.neg (.const 0))) (.var 4)))) (.neg (.add (.var 0) (.const (mq 0))))) (.neg (.add (.add (.mul (.add (.add (.add (.var 0) (.var 2)) (.const (mq 0))) (.neg (.const qhalf))) (.var 5)) (.neg (.mul (.add (.add (.add (.var 1) (.const 0)) (.const 0)) (.neg (.const 0))) (.var 6)))) (.neg (.add (.add (.var 0) (.var 2)) (.const (mq 0))))))))
    (e2 := (.add (.add (.mul (.add (.add (.var 0) (.const (mq 0))) (.neg (.const qhalf))) (.var 3)) (.mul (.add (.var 1) (.const 0)) (.var 6))) (.add (.add (.neg (.mul (.add (.add (.var 0) (.const (mq 0))) (.neg (.const qhalf))) (.var 5))) (.neg (.mul (.add (.var 1) (.const 0)) (.var 4)))) (.add (.var 2) (.neg (.mul (.var 2) (.var 5))))))) fun v => by unfold qhalf; qrh2))
    (R.le_trans (R.add_le_add (R.add_le_add t1 t2) (R.le_refl _)) (R.le_of_eqv (RE.eqv [u.re, u.im, δ, Lu.re, Lu.im, Lv.re, Lv.im]
      (e1 := (.add (.add (.mul (.add (.add (.var 0) (.const (mq 0))) (.neg (.const qhalf))) (.var 5)) (.mul (.add (.var 1) (.const 0)) (.var 4))) (.add (.add (.neg (.mul (.add (.add (.var 0) (.const (mq 0))) (.neg (.const qhalf))) (.var 5))) (.neg (.mul (.add (.var 1) (.const 0)) (.var 4)))) (.add (.var 2) (.neg (.mul (.var 2) (.var 5))))))) (e2 := (.add (.var 2) (.neg (.mul (.var 2) (.var 5))))) fun v => by unfold qhalf; qrh2)))

/-- `Γ(u) = Γ(v)·e^{A − B}` from `Γ(u) = C e^{A}`, `Γ(v) = C e^{B}`. -/
theorem stir_quot {C A B Gu Gv : Cx} (eu : Eqv Gu (C * exp A)) (ev : Eqv Gv (C * exp B)) :
    Eqv Gu (Gv * exp (A + -B)) := by
  have e1 : Eqv (exp A) (exp B * exp (A + -B)) :=
    eqv_trans (exp_respects (z' := B + (A + -B)) ⟨RE.eqv [A.re, B.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by qrh2, RE.eqv [A.im, B.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by qrh2⟩) (exp_add _ _)
  exact eqv_trans eu (eqv_trans (mul_respects (eqv_refl _) e1) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_respects (eqv_symm ev) (eqv_refl _))))

/-- **`|Γ(u)|² ≤ |Γ(u + δ)|²·e^{2(δ − δ Re log(u+δ) + 2ρ_Y)}`** for `Re u ≥ ½`, `Im u ≥ Y + 1`, real `δ ≥ 0`. -/
theorem gam_stir_ratio {S S' Y' : Nat} {u : Cx} {δ : R} (hd : R.Le (R.ofQ (invSucc (2 * 0 + 1))) u.re)
    (hdv : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (u + ofR δ).re) (hδ : R.Le (R.ofQ 0) δ)
    (hY : R.Le (R.ofQ (mq (Y' + 1))) u.im) (hS : R.Le (norm u) (R.ofQ (mq S)))
    (hSv : R.Le (norm (u + ofR δ)) (R.ofQ (mq S'))) :
    R.Le (normSq (Gam (2 * 0 + 1) S u hd hS))
      (normSq (Gam (2 * 0 + 1) S' (u + ofR δ) hdv hSv) *
        R.exp ((δ + -(δ * (lzk (u + ofR δ) hdv 0).re) + R.ofQ (rhoBd Y' + rhoBd Y')) +
          (δ + -(δ * (lzk (u + ofR δ) hdv 0).re) + R.ofQ (rhoBd Y' + rhoBd Y')))) := by
  have hy : R.Le (R.ofQ 0) u.im := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hY
  have hYv : R.Le (R.ofQ (mq (Y' + 1))) (u + ofR δ).im := R.le_trans hY (R.le_of_eqv (RE.eqv [u.im] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by qrh2))
  have key := stir_quot (stirling_all hd hS) (stirling_all hdv hSv)
  have hn := R.eqv_trans (normSq_respects key) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  have hφ := phk_shift_re hd hdv hδ hy
  have r1 := R.le_trans (R.le_abs_self' _) (rhoA_re_bd hd hY)
  have r2 := R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (rhoA_re_bd hdv hYv))
  have hD : R.Le ((phk u hd 0 + rhoA hd) + -(phk (u + ofR δ) hdv 0 + rhoA hdv)).re
      (δ + -(δ * (lzk (u + ofR δ) hdv 0).re) + R.ofQ (rhoBd Y' + rhoBd Y')) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [(phk u hd 0).re, (rhoA hd).re, (phk (u + ofR δ) hdv 0).re, (rhoA hdv).re]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qrh2))
      (R.add_le_add hφ (R.le_trans (R.add_le_add r1 r2) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (rhoBd Y')) (.const (rhoBd Y'))) (e2 := .const (rhoBd Y' + rhoBd Y'))
        fun v => Q.eqv_refl _))))
  exact R.le_of_eqv_of_le hn (R.mul_le_mul_left' (normSq_nn _) (R.exp_mono (R.add_le_add hD hD)))

end Cx

end TDLean.Constructive
