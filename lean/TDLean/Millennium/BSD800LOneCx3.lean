/-
  TDLean.Millennium.BSD800LOneCx3 -- **BSD, conductor 800: bounds for the terms of `I₈'(1)`**
  (choice-free `L'(E, 1)`, part 3).

  Generic in `c` (`CBd c B`), with `λₘ = e^{Lb8 m} ≥ 1/5` (`hlam8`) and the ray integrals
  `T_k = ∫_0^∞ e^{ku − λeᵘ} du` (`TT`):
  * **`termB`**: `Re ∫ gD c m ≥ −|c(m+1)| Re T_{λₘ}(2)` (from `u eᵘ ≤ e^{2u}`, split on the sign of `c(m+1)`);
  * **`term0B`**: if `c(1) = 1`, `Re ∫ gD c 0 ≥ Re T_{λ₀}(1) − Re T_{λ₀}(0)` (from `1 − e^{−u} ≤ u`);
  * from `λ T_k = e^{−λ} + (k−1) T_{k−1}` (`TT_rec`), with `ι = e^{−L}`, `ε = e^{−e^L}`:
    `Re T(2) = ιε + ι(ιε)` (`TT2`), `Re T(1) − Re T(0) = ι Re T(−1)` (`TT10`), `Re T(−1) ≥ 0` (`TTm_nonneg`),
    and `ε ≤ (e^L + 2) Re T(−1)` (`TTm_ge`, from `T(−2) ≤ T(−1)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD800LOneCx2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The terms -/

/-- `λₘ = e^{Lb8 m} ≥ 1/5`. -/
theorem hlam8 (m : Nat) : R.Le (R.ofQ (invSucc 4)) (R.exp (Lb8 m)) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat 4))) (R.exp_mono ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat 4] (e1 := .neg (.var 0))
    (e2 := .add (.add (.const 0) (.neg (.var 0))) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.add_le_add lB_nonneg (R.le_refl _)) (R.lnat_nonneg m))

/-- `Re e^{ku − E eᵘ}` at `u ≥ 0`, in terms of `|u|`. -/
theorem eE_re_abs (k : Int) (E : R) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Eqv (eE (vZ k) (-ofR E) u).re (R.exp (R.ofQ (ofInt k) * R.abs u + -(E * R.exp (R.abs u)))) := by
  have e : R.Eqv u (R.abs u) := R.eqv_symm (R.abs_of_nonneg hu)
  exact R.eqv_trans (eE_real k E u).1 (R.exp_respects (R.add_respects (R.mul_respects (R.eqv_refl _) e)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects e)))))

theorem eE_abs (k : Int) (E : R) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (eE (vZ k) (-ofR E) u) (ofR (R.exp (R.ofQ (ofInt k) * R.abs u + -(E * R.exp (R.abs u))))) :=
  have e : R.Eqv u (R.abs u) := R.eqv_symm (R.abs_of_nonneg hu)
  eqv_trans (eE_real k E u) (ofR_respects' (R.exp_respects (R.add_respects (R.mul_respects (R.eqv_refl _) e)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects e))))))

theorem ofZ_ofR (z : Int) (x : R) : Eqv (ofZ z * ofR x) (ofR (R.ofQ (ofInt z) * x)) := by
  unfold ofZ
  exact ⟨RE.eqv [x] (e1 := .add (.mul (.const (ofInt z)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.const (ofInt z)) (.var 0)) fun v => by qrc,
    RE.eqv [x] (e1 := .add (.mul (.const (ofInt z)) (.const 0)) (.mul (.const 0) (.var 0)))
      (e2 := .const 0) fun v => by qrc⟩

/-- `t e^{t − Y} ≤ e^{2t − Y}`. -/
theorem te_le {t : R} (ht : R.Le (R.ofQ 0) t) (Y : R) :
    R.Le (t * R.exp (t + -Y)) (R.exp (R.ofQ (ofInt 2) * t + -Y)) :=
  R.le_trans (tmul_exp ht _) (R.le_of_eqv (R.exp_respects (RE.eqv [t, Y]
    (e1 := .add (.var 0) (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.mul (.const (ofInt 2)) (.var 0)) (.neg (.var 1)))
    fun v => by qrc)))

section TB

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **The tail terms**: `Re ∫ gD c m ≥ −|c(m+1)| Re T_{λₘ}(2)`. -/
theorem termB (m : Nat) :
    R.Le (-(R.ofQ (mq (c (m + 1)).natAbs) * (TT (Lb8 m) (hlam8 m) 2).re)) (termD c hc m).re := by
  have hT2 : R.Le (R.ofQ 0) (TT (Lb8 m) (hlam8 m) 2).re := by
    have h := HInt_re_nonneg (eE_locuc (vZ 2) (ofR (R.exp (Lb8 m)))) (eE_rdecay (lam := ofR (R.exp (Lb8 m))) (norm_le_cxM (vZ 2)) (hlam8 m))
      fun u _ => R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm (eE_real 2 (R.exp (Lb8 m)) u).1)
    exact h
  have hg := fun u => (gD_real c m u).1
  obtain ⟨z, hz⟩ : ∃ z, c (m + 1) = z := ⟨_, rfl⟩
  rw [hz] at hg
  rw [hz]
  by_cases h0 : 0 ≤ z
  · have hq : Q.Le 0 (ofInt z) := by
      unfold Q.Le ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; omega
    have hr : R.Le (R.ofQ 0) (termD c hc m).re := HInt_re_nonneg _ _ fun u _ =>
      R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le hq) (R.mul_nonneg (R.abs_nonneg u) (R.exp_nonneg _)))
        (R.eqv_symm (hg u))
    refine R.le_trans (R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hT2))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; decide))) hr
  · have hq : Q.Eqv (ofInt z) (-mq z.natAbs) := by
      unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den]
      rcases Int.natAbs_eq z with h | h
      · exfalso; generalize z.natAbs = k at h; subst h; omega
      · generalize z.natAbs = k at h; subst h; rfl
    generalize z.natAbs = kz at hq ⊢
    have hU' := locuc_cmul (ofZ z) (eE_locuc (vZ 2) (ofR (R.exp (Lb8 m))))
    have hD' := rdecay_cmul' (ofZ z) (eE_rdecay (lam := ofR (R.exp (Lb8 m))) (norm_le_cxM (vZ 2)) (hlam8 m))
    have hm := HInt_re_mono hU' hD' (gD_locuc hc m) (rdecay_m (gD_tpb hc) m) fun u hu => by
      refine R.le_of_eqv_of_le (eqv_trans (mul_respects (eqv_refl _) (eE_abs 2 _ hu)) (ofZ_ofR z _)).1
        (R.le_of_le_of_eqv ?_ (R.eqv_symm (hg u)))
      have ht := R.abs_nonneg u
      generalize R.abs u = t at ht ⊢
      generalize R.exp (Lb8 m) * R.exp t = Y
      have hle := te_le ht Y
      generalize t * R.exp (t + -Y) = a at hle ⊢
      generalize R.exp (R.ofQ (ofInt 2) * t + -Y) = b at hle ⊢
      refine R.le_trans (R.le_of_eqv (R.mul_respects (R.ofQ_eqv hq) (R.eqv_refl b))) (R.le_trans ?_
        (R.le_of_eqv (R.mul_respects (R.ofQ_eqv (Q.eqv_symm hq)) (R.eqv_refl a))))
      refine R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .mul (.const (-mq kz)) (.var 0))
        (e2 := .neg (.mul (.const (mq kz)) (.var 0))) fun v => by qrc))
        (R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hle)) (R.le_of_eqv (RE.eqv [a]
          (e1 := .neg (.mul (.const (mq kz)) (.var 0))) (e2 := .mul (.const (-mq kz)) (.var 0))
          fun v => by qrc)))
    have hc' := HInt_cmul (ofZ z) (eE_locuc (vZ 2) (ofR (R.exp (Lb8 m))))
      (eE_rdecay (lam := ofR (R.exp (Lb8 m))) (norm_le_cxM (vZ 2)) (hlam8 m)) hU' hD'
    refine R.le_trans ?_ (R.le_of_eqv_of_le (R.eqv_symm hc'.1) hm)
    show R.Le (-(R.ofQ (mq kz) * (Tint (vZ 2) (ofR (R.exp (Lb8 m))) (norm_le_cxM (vZ 2)) (hlam8 m)).re)) (ofZ z * Tint (vZ 2) (ofR (R.exp (Lb8 m))) (norm_le_cxM (vZ 2)) (hlam8 m)).re
    generalize Tint (vZ 2) (ofR (R.exp (Lb8 m))) (norm_le_cxM (vZ 2)) (hlam8 m) = T
    unfold ofZ
    exact R.le_of_eqv (R.eqv_trans (RE.eqv [T.re] (e1 := .neg (.mul (.const (mq kz)) (.var 0)))
      (e2 := .mul (.const (-mq kz)) (.var 0)) fun v => by qrc) (R.eqv_trans
        (R.mul_respects (R.ofQ_eqv (Q.eqv_symm hq)) (R.eqv_refl _)) (RE.eqv [T.re, T.im]
          (e1 := .mul (.const (ofInt z)) (.var 0))
          (e2 := .add (.mul (.const (ofInt z)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun v => by qrc)))

/-- **The first term**: if `c(1) = 1`, `Re ∫ gD c 0 ≥ Re T_{λ₀}(1) − Re T_{λ₀}(0)`. -/
theorem term0B (h1 : c 1 = 1) :
    R.Le ((TT (Lb8 0) (hlam8 0) 1).re + -(TT (Lb8 0) (hlam8 0) 0).re) (termD c hc 0).re := by
  have hU1 := eE_locuc (vZ 1) (ofR (R.exp (Lb8 0)))
  have hD1 := eE_rdecay (lam := ofR (R.exp (Lb8 0))) (norm_le_cxM (vZ 1)) (hlam8 0)
  have hU0 := eE_locuc (vZ 0) (ofR (R.exp (Lb8 0)))
  have hD0 := eE_rdecay (lam := ofR (R.exp (Lb8 0))) (norm_le_cxM (vZ 0)) (hlam8 0)
  have hUn := locuc_negf hU0
  have hDn := rdecay_negf hD0
  have hUs := locuc_add hU1 hUn
  have hDs := rdecay_add hD1 hDn
  have e := eqv_trans (HInt_add hU1 hD1 hUn hDn hUs hDs) (add_respects (eqv_refl _) (HInt_neg hU0 hD0 hUn hDn))
  have hm := HInt_re_mono hUs hDs (gD_locuc hc 0) (rdecay_m (gD_tpb hc) 0) fun u hu => by
    have hg := (gD_real c 0 u).1
    have h1' : c (0 + 1) = 1 := h1
    rw [h1'] at hg
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm hg)
    refine R.le_of_eqv_of_le (add_respects (eE_abs 1 _ hu) (neg_respects (eE_abs 0 _ hu))).1 ?_
    show R.Le (R.exp (R.ofQ (ofInt 1) * R.abs u + -(R.exp (Lb8 0) * R.exp (R.abs u))) +
      -R.exp (R.ofQ (ofInt 0) * R.abs u + -(R.exp (Lb8 0) * R.exp (R.abs u)))) _
    have ht := R.abs_nonneg u
    generalize R.abs u = t at ht ⊢
    generalize R.exp (Lb8 0) * R.exp t = Y
    have h2 : R.Le (R.ofQ 1 + -R.exp (-t)) t :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.one_sub_le_exp_neg ht))) (R.le_of_eqv (RE.eqv [t]
        (e1 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) (e2 := .var 0) fun v => by qrc))
    have e1 : R.Eqv (R.exp (R.ofQ (ofInt 0) * t + -Y)) (R.exp (-t) * R.exp (t + -Y)) :=
      R.eqv_trans (R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt 0)) (.var 0)) (.neg (.var 1)))
        (e2 := .add (.neg (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc)) (R.exp_add _ _)
    have e2 : R.Eqv (R.exp (R.ofQ (ofInt 1) * t + -Y)) (R.exp (t + -Y)) :=
      R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.var 1)))
        (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
    refine R.le_of_eqv_of_le (R.add_respects e2 (R.neg_respects e1)) ?_
    have hm := R.mul_le_mul_nonneg h2 (R.exp_nonneg (t + -Y))
    generalize R.exp (t + -Y) = X at hm ⊢
    generalize R.exp (-t) = F at hm ⊢
    exact R.le_trans (R.le_of_eqv (RE.eqv [X, F] (e1 := .add (.var 0) (.neg (.mul (.var 1) (.var 0))))
      (e2 := .mul (.add (.const 1) (.neg (.var 1))) (.var 0)) fun v => by qrc)) (R.le_trans hm (R.le_of_eqv
        (RE.eqv [t, X] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.const (ofInt 1)) (.mul (.var 0) (.var 1)))
          fun v => by qrc)))
  exact R.le_of_eqv_of_le (R.eqv_symm e.1) hm

end TB

/-! ## The ray integrals at `k = 2, 1, 0, −1, −2` -/

section TAlg

variable (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L))

theorem cancelE {x y : R} (h : R.Eqv (R.exp L * x) y) : R.Eqv x (R.exp (-L) * y) :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc)
    (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_mul_exp_neg L)) (R.eqv_refl x)) (R.eqv_trans
      (RE.eqv [x, R.exp L, R.exp (-L)] (e1 := .mul (.mul (.var 1) (.var 2)) (.var 0))
        (e2 := .mul (.var 2) (.mul (.var 1) (.var 0))) fun v => by qrc) (R.mul_respects (R.eqv_refl _) h)))

/-- `Re T(1) = e^{−L} e^{−e^L}`. -/
theorem TT1 : R.Eqv (TT L hlam 1).re (R.exp (-L) * R.exp (-R.exp L)) := by
  have h := cancelE L (TT_rec L hlam 1)
  refine R.eqv_trans h (R.mul_respects (R.eqv_refl _) (RE.eqv [R.exp (-R.exp L), (TT L hlam (1 - 1)).re]
    (e1 := .add (.var 0) (.mul (.const (ofInt (1 - 1))) (.var 1))) (e2 := .var 0) fun v => by qrc))

/-- **`Re T(2) = ι ε + ι (ι ε)`**, `ι = e^{−L}`, `ε = e^{−e^L}`. -/
theorem TT2 : R.Eqv (TT L hlam 2).re
    (R.exp (-L) * R.exp (-R.exp L) + R.exp (-L) * (R.exp (-L) * R.exp (-R.exp L))) := by
  have h := cancelE L (TT_rec L hlam 2)
  have e1 : R.Eqv (TT L hlam (2 - 1)).re (R.exp (-L) * R.exp (-R.exp L)) := TT1 L hlam
  refine R.eqv_trans h (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) e1))) ?_)
  exact RE.eqv [R.exp (-L), R.exp (-R.exp L)]
    (e1 := .mul (.var 0) (.add (.var 1) (.mul (.const (ofInt (2 - 1))) (.mul (.var 0) (.var 1)))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.mul (.var 0) (.var 1)))) fun v => by qrc

/-- **`Re T(1) − Re T(0) = ι Re T(−1)`.** -/
theorem TT10 : R.Eqv ((TT L hlam 1).re + -(TT L hlam 0).re) (R.exp (-L) * (TT L hlam (-1)).re) := by
  have h1 := cancelE L (TT_rec L hlam 1)
  have h0 := cancelE L (TT_rec L hlam 0)
  refine R.eqv_trans (R.add_respects h1 (R.neg_respects h0)) ?_
  exact RE.eqv [R.exp (-L), R.exp (-R.exp L), (TT L hlam (1 - 1)).re, (TT L hlam (0 - 1)).re]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.mul (.const (ofInt (1 - 1))) (.var 2))))
      (.neg (.mul (.var 0) (.add (.var 1) (.mul (.const (ofInt (0 - 1))) (.var 3))))))
    (e2 := .mul (.var 0) (.var 3)) fun v => by qrc

theorem TTm_nonneg : R.Le (R.ofQ 0) (TT L hlam (-1)).re := by
  have h := HInt_re_nonneg (eE_locuc (vZ (-1)) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vZ (-1))) hlam)
    fun u _ => R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm (eE_real (-1) (R.exp L) u).1)
  exact h

/-- **`e^{−e^L} ≤ (e^L + 2) Re T(−1)`** (from `T(−2) ≤ T(−1)`). -/
theorem TTm_ge : R.Le (R.exp (-R.exp L)) ((R.exp L + R.ofQ (mq 2)) * (TT L hlam (-1)).re) := by
  have hmono : R.Le (TT L hlam (-2)).re (TT L hlam (-1)).re := by
    have h := HInt_re_mono (eE_locuc (vZ (-2)) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vZ (-2))) hlam)
      (eE_locuc (vZ (-1)) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vZ (-1))) hlam) fun u hu => by
        refine R.le_of_eqv_of_le (eE_real (-2) (R.exp L) u).1 (R.le_of_le_of_eqv (R.exp_mono ?_)
          (R.eqv_symm (eE_real (-1) (R.exp L) u).1))
        refine R.add_le_add ?_ (R.le_refl _)
        refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.const (ofInt (-2))) (.var 0))
          (e2 := .add (.mul (.const (ofInt (-1))) (.var 0)) (.neg (.var 0))) fun v => by qrc))
          (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hu)) (R.le_of_eqv (RE.eqv [u]
            (e1 := .add (.mul (.const (ofInt (-1))) (.var 0)) (.neg (.const 0)))
            (e2 := .mul (.const (ofInt (-1))) (.var 0)) fun v => by qrc)))
    exact h
  have hr := TT_rec L hlam (-1)
  have h2 : R.Eqv (TT L hlam (-1 - 1)).re (TT L hlam (-2)).re := R.eqv_refl _
  generalize (TT L hlam (-1)).re = a at hr hmono ⊢
  generalize (TT L hlam (-1 - 1)).re = b at hr h2
  generalize (TT L hlam (-2)).re = b' at h2 hmono
  have hb : R.Le b a := R.le_of_eqv_of_le h2 hmono
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-R.exp L), b]
    (e1 := .var 0) (e2 := .add (.add (.var 0) (.mul (.const (ofInt (-1 - 1))) (.var 1))) (.mul (.const (mq 2)) (.var 1)))
    fun v => by qrc) (R.add_respects (R.eqv_symm hr) (R.eqv_refl _))))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb)) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp L, a] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.add (.var 0) (.const (mq 2))) (.var 1)) fun v => by qrc

end TAlg

end TDLean.Millennium.BSD.MCx
