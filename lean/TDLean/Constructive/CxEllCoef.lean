/-
  TDLean.Constructive.CxEllCoef -- **horizontal Fourier coefficients of an entire function**
  (route C, C3-4, second piece).

  For an entire function `F` (`Cx.Ent F F'`) put `c(y) = ∫₀¹ F(u + iy) du` (`Cx.elCoef`, `y`
  rational).
  * If `F(z + 1) = F(z)`, then **`c(y)` does not depend on `y`** (`Cx.el_coef_rel`): Cauchy's
    theorem on `[0, 1] × [y₁, y₂]` (`Cx.rect_cauchy`), whose vertical sides cancel by periodicity
    (`Cx.el_coef_shift`).
  * If `F(z + i) = w F(z)`, then `c(1) = w c(0)` (`Cx.el_vper1`); if `F(z) = w F(z + i)`, then
    `c(0) = w c(1)` (`Cx.el_vper2`).
  * `C = vC` with `v = e^s`, `s ≥ 1`, forces `C = 0` (`Cx.el_fix_zero`).
  * `z ↦ e^{cz}` is entire with data (`Cx.elExpEnt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllFejU
import TDLean.Constructive.CxTestFn
import TDLean.Constructive.CxRectCauchy

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- An entire function changed pointwise up to equality is entire, with the same data. -/
def Ent.congrEl {F F' G : Cx → Cx} (E : Ent F F') (e : ∀ w, Eqv (F w) (G w)) : Ent G F' where
  ω := E.ω
  B := E.B
  B' := E.B'
  der S := fun k z h hz hzh hh => R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (eqv_symm (e _)) (neg_respects (eqv_symm (e _)))) (eqv_refl _))) (E.der S k z h hz hzh hh)
  bF S w hw := R.le_of_eqv_of_le (norm_respects (eqv_symm (e w))) (E.bF S w hw)
  bF' := E.bF'
  eF h := eqv_trans (eqv_symm (e _)) (eqv_trans (E.eF h) (e _))
  eF' := E.eF'

theorem el_exp_alg (c w : Cx) : Eqv (expS (c * w + ofR (R.ofQ 0))) (exp (c * w)) :=
  eqv_trans (expS_respects (eqv_symm (add_zero' _))) (eqv_symm (exp_eqv_expS _))

/-- **`z ↦ e^{cz}` is entire**, with explicit data. -/
def elExpEnt (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) :=
  ((psumEnt ecoef_exp).affine c (ofR (R.ofQ 0)) hc zero_le_mq0).congrEl (G := fun z => exp (c * z))
    (fun w => el_exp_alg c w)

/-! ## The coefficient `c(y) = ∫₀¹ F(u + iy) du` -/

/-- The radius of a disk containing the horizontal unit segment at height `y`. -/
abbrev elS (y : Q) : Nat := 1 + R.bound (R.ofQ y)

theorem el_hp_ball (y : Q) (t : R) : Ball (elS y) (hp y 0 1 t) := by
  change R.Le (R.abs (R.clampQ 0 1 t) + R.abs (R.ofQ y)) _
  exact R.le_trans (R.add_le_add (clamp01_abs t) (R.abs_le_bound _)) (R.le_of_eqv (mq_add _ _))

theorem el_qabs (y : Q) : Q.Le (Q.abs y) (mq (R.bound (R.ofQ y))) :=
  R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm (R.abs_ofQ_eqv y)) (R.abs_le_bound _))

section
variable {F F' : Cx → Cx} (EF : Ent F F')

theorem el_hpU (y : Q) : UC01 (fun u => F (hp y 0 1 u)) (EF.ωu (elS y)) :=
  fun k x x' _ _ h => EF.uc (elS y) k _ _ (el_hp_ball y x) (el_hp_ball y x')
    (R.le_trans (norm_hp_sub _ _ _ x x') h)

/-- **`c(y) = ∫₀¹ F(u + iy) du`.** -/
def elCoef (y : Q) : Cx := int01 (fun u => F (hp y 0 1 u)) (el_hpU EF y)

theorem el_hcancel {B V T L : Cx} (h : Eqv (B + V + -T + -L) (ofR (R.ofQ 0))) (hv : Eqv V L) :
    Eqv B T := by
  have a1 : Eqv B ((B + V + -T + -L) + T + (L + -V)) :=
    CE.eqv [B, V, T, L] (e1 := .var 0)
      (e2 := .add (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
        (.var 2)) (.add (.var 3) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)
  have a2 : Eqv (ofR (R.ofQ 0) + T + ofR (R.ofQ 0)) T :=
    CE.eqv [T] (e1 := .add (.add (.const 0) (.var 0)) (.const 0)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans a1 (eqv_trans (add_respects (add_respects h (eqv_refl T))
    (eqv_trans (add_respects (eqv_symm hv) (eqv_refl _)) (sub_self_zero V))) a2)

theorem el_vshift (a b : Q) (t : R) :
    Eqv (vp 1 a b t) (vp 0 a b t + ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun v => by qr2,
   RE.eqv [R.clampQ a b t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc⟩

theorem el_q01 : Q.Lt 0 1 := by unfold Q.Lt; decide

theorem el_bd {y1 y2 : Q} : (0 : Q).abs.Le (mq (1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2))) ∧
    (1 : Q).abs.Le (mq (1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2))) ∧
    y1.abs.Le (mq (1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2))) ∧
    y2.abs.Le (mq (1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2))) :=
  ⟨Q.le_trans q_abs0 (mqw_mono (by omega)), Q.le_trans q_abs1 (mqw_mono (by omega)),
    Q.le_trans (el_qabs y1) (mqw_mono (by omega)), Q.le_trans (el_qabs y2) (mqw_mono (by omega))⟩

variable (hper : ∀ z, Eqv (F (z + ofR (R.ofQ 1))) (F z))

include hper in
/-- **`c(y₁) = c(y₂)`** for `y₁ < y₂`: Cauchy on `[0, 1] × [y₁, y₂]`, the vertical sides cancel. -/
theorem el_coef_shift {y1 y2 : Q} (hy : Q.Lt y1 y2) : Eqv (elCoef EF y1) (elCoef EF y2) := by
  let r : Rct := ⟨0, 1, y1, y2, el_q01, hy⟩
  have hb := el_bd (y1 := y1) (y2 := y2)
  have hM : r.Bd (1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2)) :=
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have Hr := EF.holo hM
  have c := rect_cauchy EF.eF Hr.uF Hr.der (M := 1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2))
    (by omega) r (fun _ hz => hz) hM
  have hv : Eqv (intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI)
      (vp_uci Hr.uF (Q.le_of_lt r.hx) (Q.le_refl _) (1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2)))
      hM.y1 hM.y2)
      (intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI)
      (vp_uci Hr.uF (Q.le_refl _) (Q.le_of_lt r.hx) (1 + R.bound (R.ofQ y1) + R.bound (R.ofQ y2)))
      hM.y1 hM.y2) :=
    intI_congr _ _ _ _ _ _ fun t => mul_respects (eqv_trans (EF.eF (el_vshift y1 y2 t))
      (hper _)) (eqv_refl _)
  have e := el_hcancel c hv
  refine eqv_trans ?_ (eqv_trans e ?_)
  · exact intI_congr (el_hpU EF y1) _ q_abs0 q_abs1 _ _ fun _ => eqv_refl _
  · exact intI_congr _ (el_hpU EF y2) _ _ q_abs0 q_abs1 fun _ => eqv_refl _

include hper in
/-- **`c(y) = c(0)`** for every rational `y`. -/
theorem el_coef_rel (y : Q) : Eqv (elCoef EF y) (elCoef EF 0) := by
  rcases Int.lt_trichotomy y.num 0 with h | h | h
  · refine el_coef_shift EF hper ?_
    unfold Q.Lt
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_one,
      Int.mul_one, Int.zero_mul]
    exact h
  · refine int01_congr _ _ fun u => EF.eF ⟨R.eqv_refl _, R.ofQ_eqv ?_⟩
    unfold Q.Eqv
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_one,
      Int.mul_one, Int.zero_mul]
    exact h
  · refine eqv_symm (el_coef_shift EF hper ?_)
    unfold Q.Lt
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_one,
      Int.mul_one, Int.zero_mul]
    exact h

end

section
variable {F F' : Cx → Cx} (EF : Ent F F')

theorem el_hshift (t : R) : Eqv (hp 1 0 1 t) (hp 0 0 1 t + cI) :=
  ⟨RE.eqv [R.clampQ 0 1 t] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc,
   RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun v => by qr2⟩

/-- **`F(z + i) = w F(z)` gives `c(1) = w c(0)`.** -/
theorem el_vper1 {w : Cx} (hw : ∀ z, Eqv (F (z + cI)) (w * F z)) :
    Eqv (elCoef EF 1) (w * elCoef EF 0) :=
  eqv_trans (int01_congr (el_hpU EF 1) (uci_cmul w (el_hpU EF 0)) fun u =>
    eqv_trans (EF.eF (el_hshift u)) (hw _)) (int01_cmul w (el_hpU EF 0) _)

/-- **`F(z) = w F(z + i)` gives `c(0) = w c(1)`.** -/
theorem el_vper2 {w : Cx} (hw : ∀ z, Eqv (F z) (w * F (z + cI))) :
    Eqv (elCoef EF 0) (w * elCoef EF 1) :=
  eqv_trans (int01_congr (el_hpU EF 0) (uci_cmul w (el_hpU EF 1)) fun u =>
    eqv_trans (hw _) (mul_respects (eqv_refl _) (EF.eF (eqv_symm (el_hshift u)))))
    (int01_cmul w (el_hpU EF 1) _)

end

/-- **`C = vC` with `v = e^s`, `s ≥ 1`, forces `C = 0`.** -/
theorem el_fix_zero {C v : Cx} {s : R} (h : Eqv C (v * C)) (hv : Eqv v (ofR (R.exp s)))
    (hs : R.Le (R.ofQ 1) s) : Eqv C (ofR (R.ofQ 0)) := by
  have hs0 : R.Le (R.ofQ 0) s := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hs
  have ha : R.Le (R.ofQ 1) (R.abs (R.exp s + -R.ofQ 1)) := by
    refine R.le_trans hs (R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .var 0)
      (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.one_add_le_exp hs0) (R.le_refl _)) (R.le_abs_self' _)))
  have e1 : Eqv (ofR (R.exp s + -R.ofQ 1) * C) (ofR (R.ofQ 0)) := by
    have a1 : Eqv (ofR (R.exp s + -R.ofQ 1)) (ofR (R.exp s) + -ofR (R.ofQ 1)) :=
      ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0)))
        fun v => by qr2⟩
    have a2 : Eqv ((ofR (R.exp s) + -ofR (R.ofQ 1)) * C) (ofR (R.exp s) * C + -C) :=
      CE.eqv [ofR (R.exp s), C] (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.var 1))
        (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 1))) (fun v => by cering)
        (fun v => by cering)
    exact eqv_trans (mul_respects a1 (eqv_refl _)) (eqv_trans a2 (eqv_trans (add_respects
      (eqv_trans (mul_respects (eqv_symm hv) (eqv_refl _)) (eqv_symm h)) (eqv_refl _))
      (sub_self_zero C)))
  have n1 := R.eqv_trans (R.eqv_symm (norm_ofR_mul _ _)) (norm_zero_eqv e1)
  refine eqv_of_norm_sub (R.le_of_eqv_of_le (norm_respects (neg0_alg C)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm C] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by qringc)) (R.le_trans (R.mul_le_mul_nonneg ha (norm_nonneg C)) (R.le_of_eqv n1))

end Cx

end TDLean.Constructive
