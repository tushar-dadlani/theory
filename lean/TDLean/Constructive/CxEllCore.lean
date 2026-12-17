/-
  TDLean.Constructive.CxEllCore -- **an entire `ℤ + ℤi`-periodic function is constant on the
  imaginary axis** (route C, C3-4, third piece: the Fourier–Liouville argument).

  Let `f` be entire (`Cx.Ent f f'`) with `f(z + 1) = f(z)` and `f(z + i) = f(z)`. For `j, l` put
  `κ = j − l`, `c = 2πiκ` and `F(z) = f(z) e^{cz}` (entire, `1`-periodic since `e^c = 1`).
  * `F(z + i) = e^{−2πκ} F(z)`, so `∫₀¹ F(u + iy) du` (constant in `y`, `Cx.el_coef_rel`)
    satisfies `C = e^{−2πκ} C`, hence **`C = 0` for `κ ≠ 0`** (`Cx.el_coefF_zero`).
  * So `∫₀¹ f(u + iy) e(κu) du = 0` for `κ ≠ 0` (`Cx.el_four_zero`), while for `κ = 0` it is
    `c₀ = ∫₀¹ f(u) du`.
  * Fejér uniqueness (`Cx.fejer_unique`) applied to `u ↦ f(u + iy) − c₀` gives
    `f(iy) = c₀` (`Cx.el_axis`), hence **`f(iy) = f(0)`** for rational `y` (`Cx.el_core`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllCoef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `κ = j − l` as a real number. -/
abbrev elKc (j l : Nat) : R := R.ofQ (mq j) + -R.ofQ (mq l)

/-- `c = 2πiκ`. -/
abbrev elCw (j l : Nat) : Cx := c2pi * ofR (elKc j l)

theorem el_absK (j l : Nat) : R.Le (R.abs (elKc j l)) (R.ofQ (mq (j + l))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (abs_mq_R j) (abs_negmq_R l))
    (R.le_of_eqv (mq_add _ _)))

theorem el_normC (j l : Nat) : R.Le (norm (elCw j l)) (R.ofQ (mq (8 * (j + l)))) :=
  bd_mul norm_c2pi_le (R.le_of_eqv_of_le (norm_ofR _) (el_absK j l))

theorem el_expC (j l : Nat) : Eqv (exp (elCw j l)) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (ee_add _ _)) (eqv_trans (mul_respects (ee_nat j) (ee_negnat l))
    (one_mul_eqv _))

/-- `c · i = −2πκ` (a real number). -/
theorem el_cI (κ : R) : Eqv (c2pi * ofR κ * cI) (ofR (-(R.ofQ 2 * R.pi * κ))) :=
  ⟨RE.eqv [R.pi, κ]
    (e1 := .add (.mul (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0))
      (.const 0)))) (.const 0)) (.neg (.mul (.add (.mul (.const 0) (.const 0))
        (.mul (.mul (.const 2) (.var 0)) (.var 1))) (.const 1))))
    (e2 := .neg (.mul (.mul (.const 2) (.var 0)) (.var 1))) fun v => by qringc,
   RE.eqv [R.pi, κ]
    (e1 := .add (.mul (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0))
      (.const 0)))) (.const 1)) (.mul (.add (.mul (.const 0) (.const 0))
        (.mul (.mul (.const 2) (.var 0)) (.var 1))) (.const 0)))
    (e2 := .const 0) fun v => by qringc⟩

section
variable {f f' : Cx → Cx} (E : Ent f f')
  (h1 : ∀ z, Eqv (f (z + ofR (R.ofQ 1))) (f z)) (hi : ∀ z, Eqv (f (z + cI)) (f z))

/-- `F(z) = f(z) e^{cz}`, entire. -/
def elFE (j l : Nat) := E.mul (elExpEnt (elCw j l) (el_normC j l))

theorem el_expadd (c a b : Cx) : Eqv (exp (c * (a + b))) (exp (c * a) * exp (c * b)) :=
  eqv_trans (exp_respects (CE.eqv [c, a, b] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by cering)
    (fun v => by cering))) (exp_add _ _)

include h1 in
theorem el_F1 (j l : Nat) (z : Cx) :
    Eqv (f (z + ofR (R.ofQ 1)) * exp (elCw j l * (z + ofR (R.ofQ 1))))
      (f z * exp (elCw j l * z)) := by
  refine mul_respects (h1 z) (eqv_trans (el_expadd _ _ _) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (exp_respects (mul_one_eqv _)) (el_expC j l))) (mul_one_eqv _)))

include hi in
theorem el_Fi (c z : Cx) :
    Eqv (f (z + cI) * exp (c * (z + cI))) (exp (c * cI) * (f z * exp (c * z))) := by
  refine eqv_trans (mul_respects (hi z) (el_expadd _ _ _)) ?_
  exact CE.eqv [f z, exp (c * z), exp (c * cI)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 2) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

include hi in
theorem el_Fi2 (c z : Cx) :
    Eqv (f z * exp (c * z)) (exp (-(c * cI)) * (f (z + cI) * exp (c * (z + cI)))) := by
  have e0 : Eqv (exp (-(c * cI)) * exp (c * cI)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (CE.eqv [c * cI]
      (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) (fun v => by cering)
      (fun v => by cering))) exp_zero)
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (el_Fi hi c z)) ?_)
  refine eqv_trans (CE.eqv [exp (-(c * cI)), exp (c * cI), f z * exp (c * z)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects e0 (eqv_refl _)) (one_mul_eqv _)

theorem el_two_pi_m (n : Nat) : R.Le (R.ofQ 1) (R.ofQ 2 * R.pi * R.ofQ (mq (n + 1))) := by
  have hp : R.Le (R.ofQ 2 * R.ofQ 2) (R.ofQ 2 * R.pi) :=
    R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi
  have h0 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 4) (e2 := .mul (.const 2) (.const 2)) fun v => by qr2)) hp)
  have hm : R.Le (R.ofQ 1) (R.ofQ (mq (n + 1))) := R.ofQ_le (Q.le_trans
    (by unfold Q.Le mq ofInt; decide) (mqw_mono (Nat.le_add_left 1 n)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .mul (.const 1) (.const 1)) fun v => by qr2)) (R.le_trans (R.mul_le_mul_nonneg
      (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const 4) (e2 := .mul (.const 2) (.const 2)) fun v => by qr2)) hp))
      (R.ofQ_le (by unfold Q.Le; decide))) (R.mul_le_mul_left' h0 hm))

include h1 hi in
/-- **The weighted coefficients vanish**: `∫₀¹ f(u + iy) e^{c(u+iy)} du = 0` for `j ≠ l`. -/
theorem el_coefF_zero {j l : Nat} (hjl : j ≠ l) (y : Q) :
    Eqv (elCoef (elFE E j l) y) (ofR (R.ofQ 0)) := by
  have hrel := el_coef_rel (elFE E j l) (el_F1 h1 j l) y
  have h10 := el_coef_rel (elFE E j l) (el_F1 h1 j l) 1
  refine eqv_trans hrel ?_
  rcases Nat.lt_or_gt_of_ne hjl with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, l = j + (n + 1) := ⟨l - j - 1, by omega⟩
    have v1 := el_vper1 (elFE E j (j + (n + 1))) (fun z => el_Fi hi (elCw j (j + (n + 1))) z)
    have hk : R.Eqv (-(R.ofQ 2 * R.pi * elKc j (j + (n + 1))))
        (R.ofQ 2 * R.pi * R.ofQ (mq (n + 1))) :=
      RE.eqv [R.pi] (e1 := .neg (.mul (.mul (.const 2) (.var 0)) (.add (.const (mq j))
        (.neg (.const (mq (j + (n + 1))))))))
        (e2 := .mul (.mul (.const 2) (.var 0)) (.const (mq (n + 1)))) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
    have hv : Eqv (exp (elCw j (j + (n + 1)) * cI))
        (ofR (R.exp (R.ofQ 2 * R.pi * R.ofQ (mq (n + 1))))) :=
      eqv_trans (exp_respects (eqv_trans (el_cI _) (ofR_respects hk))) (exp_ofR _)
    exact el_fix_zero (eqv_trans (eqv_symm h10) v1) hv (el_two_pi_m n)
  · obtain ⟨n, rfl⟩ : ∃ n, j = l + (n + 1) := ⟨j - l - 1, by omega⟩
    have v2 := el_vper2 (elFE E (l + (n + 1)) l) (fun z => el_Fi2 hi (elCw (l + (n + 1)) l) z)
    have hk : R.Eqv (-(-(R.ofQ 2 * R.pi * elKc (l + (n + 1)) l)))
        (R.ofQ 2 * R.pi * R.ofQ (mq (n + 1))) :=
      RE.eqv [R.pi] (e1 := .neg (.neg (.mul (.mul (.const 2) (.var 0))
        (.add (.const (mq (l + (n + 1)))) (.neg (.const (mq l)))))))
        (e2 := .mul (.mul (.const 2) (.var 0)) (.const (mq (n + 1)))) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
    have hv : Eqv (exp (-(elCw (l + (n + 1)) l * cI)))
        (ofR (R.exp (R.ofQ 2 * R.pi * R.ofQ (mq (n + 1))))) :=
      eqv_trans (exp_respects (eqv_trans (neg_respects (el_cI _)) (ofR_respects hk)))
        (exp_ofR _)
    exact el_fix_zero (eqv_trans v2 (mul_respects (eqv_refl _) h10)) hv (el_two_pi_m n)

/-- The point `iy`. -/
abbrev elP (y : Q) : Cx := ⟨R.ofQ 0, R.ofQ y⟩

theorem el_hpq {y q : Q} (h0 : Q.Le 0 q) (h1' : Q.Le q 1) :
    Eqv (hp y 0 1 (R.ofQ q)) (ofR (R.ofQ q) + elP y) :=
  ⟨R.eqv_trans (clamp_self h0 h1') (RE.eqv [] (e1 := .const q) (e2 := .add (.const q) (.const 0))
    fun v => by qr2),
   RE.eqv [] (e1 := .const y) (e2 := .add (.const 0) (.const y)) fun v => by qr2⟩

theorem el_phi (j l : Nat) (q : Q) :
    Eqv (exp (elCw j l * ofR (R.ofQ q))) (phiJL j l (R.ofQ q)) :=
  eqv_trans (exp_respects (eqv_trans (CE.eqv [c2pi, ofR (elKc j l), ofR (R.ofQ q)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)) (mul_respects (eqv_refl _)
      (eqv_symm (ofR_mul' _ _))))) (eqv_symm (fefc j l (R.ofQ q)))

include E h1 hi in
/-- **The Fourier coefficients of `f(· + iy)` vanish off `0`**: `∫₀¹ f(u + iy) e((j − l)u) du = 0`
  for `j ≠ l`. -/
theorem el_four_zero {j l : Nat} (hjl : j ≠ l) (y : Q) {ω : Nat → Nat}
    (hA : UC01 (fun u => f (hp y 0 1 u) * phiJL j l u) ω) :
    Eqv (int01 _ hA) (ofR (R.ofQ 0)) := by
  have hU := el_hpU (elFE E j l) y
  have hP := uci_cmul (exp (-(elCw j l * elP y))) hU
  have e0 : Eqv (exp (-(elCw j l * elP y)) * exp (elCw j l * elP y)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (CE.eqv [elCw j l * elP y]
      (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) (fun v => by cering)
      (fun v => by cering))) exp_zero)
  have pt : ∀ q, Q.Le 0 q → Q.Le q 1 →
      Eqv (f (hp y 0 1 (R.ofQ q)) * phiJL j l (R.ofQ q))
        (exp (-(elCw j l * elP y)) * (f (hp y 0 1 (R.ofQ q)) *
          exp (elCw j l * hp y 0 1 (R.ofQ q)))) := by
    intro q hq0 hq1
    have ex : Eqv (exp (elCw j l * hp y 0 1 (R.ofQ q)))
        (phiJL j l (R.ofQ q) * exp (elCw j l * elP y)) :=
      eqv_trans (exp_respects (mul_respects (eqv_refl _) (el_hpq hq0 hq1)))
        (eqv_trans (el_expadd _ _ _) (mul_respects (el_phi j l q) (eqv_refl _)))
    refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ex)) ?_)
    refine eqv_trans (CE.eqv [exp (-(elCw j l * elP y)), f (hp y 0 1 (R.ofQ q)),
      phiJL j l (R.ofQ q), exp (elCw j l * elP y)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))
      (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (mul_respects (eqv_refl _) e0) (mul_one_eqv _)
  have c1 : Eqv (int01 _ hA) (int01 _ hP) :=
    intI_congr_on hA hP q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide) pt
  refine eqv_trans c1 (eqv_trans (int01_cmul _ hU hP) ?_)
  exact eqv_trans (mul_respects (eqv_refl _) (el_coefF_zero E h1 hi hjl y)) (mul_zero_eqv _)

/-- `c₀ = ∫₀¹ f(u) du`. -/
abbrev elC0 : Cx := elCoef E 0

theorem el_H_alg (A c φ : Cx) : Eqv ((A + -c) * φ) (A * φ + -(c * φ)) :=
  CE.eqv [A, c, φ] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem el_bdc (c : Cx) : R.Le (norm (-c)) (R.ofQ (mq (cxM c))) :=
  R.le_of_eqv_of_le (norm_neg _) (norm_le_cxM c)

include h1 hi in
/-- **All Fourier coefficients of `u ↦ f(u + iy) − c₀` vanish.** -/
theorem el_four_H (y : Q) (j l : Nat) {ω : Nat → Nat}
    (h : UC01 (fun u => (f (hp y 0 1 u) + -elC0 E) * phiJL j l u) ω) :
    Eqv (int01 _ h) (ofR (R.ofQ 0)) := by
  have bA : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (f (hp y 0 1 t))) (R.ofQ (mq (E.B (elS y)))) :=
    fun t _ => E.bF _ _ (el_hp_ball y t)
  have bφ : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (phiJL j l t)) (R.ofQ (mq (2 * 2))) :=
    fun t _ => phiJL_bd j l t
  have hU := el_hpU E y
  have hAφ := uc_mul hU (fefc_uc j l) bA bφ
  have hcφ := uci_cmul (elC0 E) (fefc_uc j l)
  have hncφ := uc_neg hcφ
  have hsum := uc_add hAφ hncφ
  have e1 : Eqv (int01 _ h) (int01 _ hsum) := int01_congr h hsum fun u => el_H_alg _ _ _
  have e2 := int01_add hAφ hncφ hsum
  have e3 := int01_neg hcφ hncφ
  have e4 := int01_cmul (elC0 E) (fefc_uc j l) hcφ
  have ort := ortho j l (fefc_uc j l)
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (add_respects (eqv_refl _) (eqv_trans e3
    (neg_respects (eqv_trans e4 (mul_respects (eqv_refl _) ort))))) ?_))
  by_cases hjl : j = l
  · subst hjl
    rw [if_pos rfl]
    have one : ∀ u, Eqv (phiJL j j u) (ofR (R.ofQ 1)) := fun u =>
      eqv_trans (fefc j j u) (eqv_trans (ee_respects (RE.eqv [R.ofQ (mq j), u]
        (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.var 1)) (e2 := .const 0)
        fun v => by qringc)) ee_zero)
    have c1 : Eqv (int01 _ hAφ) (elCoef E y) :=
      int01_congr hAφ hU fun u => eqv_trans (mul_respects (eqv_refl _) (one u)) (mul_one_eqv _)
    have c2 := el_coef_rel E h1 y
    refine eqv_trans (add_respects (eqv_trans c1 c2) (neg_respects (mul_one_eqv _))) ?_
    exact sub_self_zero _
  · rw [if_neg hjl]
    refine eqv_trans (add_respects (el_four_zero E h1 hi hjl y hAφ)
      (neg_respects (mul_zero_eqv _))) ?_
    exact eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (eqv_symm (add_zero' _))

include h1 hi in
/-- **`f(iy) = c₀`** for every rational `y`. -/
theorem el_axis (y : Q) : Eqv (f (elP y)) (elC0 E) := by
  have hU := el_hpU E y
  have hH := uc_add hU (uc_const (-elC0 E))
  have hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (f (hp y 0 1 t) + -elC0 E)) (R.ofQ (mq (E.B (elS y) + cxM (elC0 E)))) :=
    fun t _ => bd_add (E.bF _ _ (el_hp_ball y t)) (el_bdc _)
  have q00 : Q.Le (0 : Q) 0 := Q.le_refl _
  have q01 : Q.Le (0 : Q) 1 := by unfold Q.Le; decide
  have q11 : Q.Le (1 : Q) 1 := Q.le_refl _
  have hper : Eqv (f (hp y 0 1 (R.ofQ 1)) + -elC0 E) (f (hp y 0 1 (R.ofQ 0)) + -elC0 E) := by
    refine add_respects (eqv_trans (E.eF ?_) (h1 _)) (eqv_refl _)
    exact ⟨R.eqv_trans (clamp_self q01 q11) (R.eqv_symm (R.eqv_trans (R.add_respects
      (clamp_self q00 q01) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 1))
        (e2 := .const 1) fun v => by qr2))),
      RE.eqv [] (e1 := .const y) (e2 := .add (.const y) (.const 0)) fun v => by qr2⟩
  have u := fejer_unique hH hB (fun j l _ h => el_four_H E h1 hi y j l h) hper
  have hpt : Eqv (f (elP y)) (f (hp y 0 1 (R.ofQ 0))) :=
    E.eF ⟨R.eqv_symm (clamp_self q00 q01), R.eqv_refl _⟩
  refine eqv_trans hpt ?_
  have a : Eqv (f (hp y 0 1 (R.ofQ 0))) ((f (hp y 0 1 (R.ofQ 0)) + -elC0 E) + elC0 E) :=
    CE.eqv [f (hp y 0 1 (R.ofQ 0)), elC0 E] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (fun v => by cering)
      (fun v => by cering)
  exact eqv_trans a (eqv_trans (add_respects u (eqv_refl _)) (zero_add' _))

include E h1 hi in
/-- **The core of the Liouville lemma**: `f(iy) = f(0)` for every rational `y`. -/
theorem el_core (y : Q) : Eqv (f (elP y)) (f (elP 0)) :=
  eqv_trans (el_axis E h1 hi y) (eqv_symm (el_axis E h1 hi 0))

end

end Cx

end TDLean.Constructive
