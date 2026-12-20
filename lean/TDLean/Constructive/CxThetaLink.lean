/-
  TDLean.Constructive.CxThetaLink -- **`θ(t) = θ₀(t) + Im ρ(w)` at rational heights `t ≥ 2`** (W601, Turing's bound TB3e).

  `CxThetaRS.thetaRS_closed` writes `θ` with `arctan(1/(2t))` and the logarithm of the rational `v = 1/16 + t²/4 ≥ 1`;
  `CxThetaDeriv.theta0R` uses `arctan(2t)` and the clamped logarithm. The two agree for `t ≥ 2`:
  `arctan(2t) + arctan(1/(2t)) = π/2` (`R.arctan_add_inv`), the clamp is inactive (`logC_vq`), and
  `(¼ − ½)(π/2 − arctan(1/(2t))) = −¼ arctan(2t)`. Hence **`Cx.thetaRS_eq_theta0R`**: `θ(t) ≡ θ₀R(t) + Im ρ(w(t))`, and the
  trapezoid bound `theta0R_trapezoid` transfers to `θ` up to the Stirling remainder `|Im ρ| ≤ rhoBd`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- Rational identities on the numerator/denominator level (local copy of the `CxThetaDeriv` macro). -/
macro "qrl" : tactic =>
  `(tactic| first
    | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; (try push_cast); first | iring | decide)
    | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]))

namespace Cx

/-- The rational `1/(2t)`. -/
abbrev uq (t : Q) : Q := qinvS (mq 2 * t)

/-- The rational `v(t) = 1/16 + t²/4`. -/
abbrev vqQ (t : Q) : Q := invSucc 15 + invSucc 3 * (t * t)

/-! ## The side conditions for `t ≥ 2` -/

theorem two_t_pos {t : Q} (ht : Q.Le (mq 2) t) : 0 < (mq 2 * t).num := by
  unfold Q.Le at ht; simp only [mq, ofInt, mul_num] at ht ⊢
  have hd := t.den_pos
  omega

/-- `2t · u = 1` for `u = 1/(2t)`. -/
theorem two_t_uq {t : Q} (ht : Q.Le (mq 2) t) : Q.Eqv (mq 2 * t * uq t) 1 := qinvS_mul (two_t_pos ht)

/-- `1 ≤ 2t`. -/
theorem one_le_two_t {t : Q} (ht : Q.Le (mq 2) t) : Q.Le (invSucc 0) (mq 2 * t) := by
  unfold Q.Le at ht ⊢; simp only [mul_num, mul_den, mq, ofInt, invSucc] at ht ⊢
  have hd := t.den_pos
  omega

/-- `1 ≤ 1/16 + t²/4` for `t ≥ 2`. -/
theorem one_le_vq {t : Q} (ht : Q.Le (mq 2) t) : Q.Le (invSucc 0) (vqQ t) := by
  unfold Q.Le at ht ⊢
  simp only [vqQ, add_num, add_den, mul_num, mul_den, invSucc, mq, ofInt, Int.natCast_mul] at ht ⊢
  have hd := t.den_pos
  have h1 : 2 * (t.den : Int) ≤ t.num := by omega
  have h2 : 2 * (t.den : Int) * (2 * t.den) ≤ t.num * t.num := Int.mul_le_mul h1 h1 (by omega) (by omega)
  have h3 : 2 * (t.den : Int) * (2 * t.den) = 4 * ((t.den : Int) * t.den) := by iring
  rw [h3] at h2
  have hD : 0 ≤ (t.den : Int) * t.den := Int.mul_nonneg (by omega) (by omega)
  generalize (t.den : Int) * t.den = D at h2 hD ⊢
  generalize t.num * t.num = N at h2 ⊢
  omega

/-- `v(t)` as a real equals the rational `v`. -/
theorem vq_ofQ (t : Q) : R.Eqv (vq (R.ofQ t)) (R.ofQ (vqQ t)) :=
  RE.eqv [] (e1 := .add (.const (invSucc 15)) (.mul (.const (invSucc 3)) (.mul (.const t) (.const t))))
    (e2 := .const (vqQ t)) fun _ => by simp only [RE.ev]; exact Q.eqv_refl _

/-! ## `arctan(2t) = π/2 − arctan(1/(2t))` -/

theorem arctan_two_t_q {t : Q} (ht : Q.Le (mq 2) t) :
    R.Eqv (R.arctan (R.ofQ (mq 2 * t))) (R.piHalf + -R.arctan (R.ofQ (uq t))) := by
  have ha : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by decide))
  have hb : R.PosBound (R.ofQ (mq 2 * t)) := R.posBound_of_ge 0 (R.ofQ_le (one_le_two_t ht))
  have hsum := R.arctan_add_inv ha hb
  have e1 : R.Eqv (R.ofQ (mq 2 * t) * R.inv (R.ofQ 1) ha) (R.ofQ (mq 2 * t)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.inv_unique' (R.mul_inv _ ha)
      (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))
      (RE.eqv [] (e1 := .mul (.const (mq 2 * t)) (.const 1)) (e2 := .const (mq 2 * t)) fun v => by qrl)
  have e2 : R.Eqv (R.ofQ 1 * R.inv (R.ofQ (mq 2 * t)) hb) (R.ofQ (uq t)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.inv_unique' (R.mul_inv _ hb)
      (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (two_t_uq ht)))))
      (RE.eqv [] (e1 := .mul (.const 1) (.const (uq t))) (e2 := .const (uq t)) fun v => by qrl)
  have hsum' : R.Eqv (R.arctan (R.ofQ (mq 2 * t)) + R.arctan (R.ofQ (uq t))) R.piHalf :=
    R.eqv_trans (R.add_respects (R.arctan_respects (R.eqv_symm e1)) (R.arctan_respects (R.eqv_symm e2))) hsum
  exact R.eqv_trans (RE.eqv [R.arctan (R.ofQ (mq 2 * t)), R.arctan (R.ofQ (uq t))] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qrl) (R.add_respects hsum' (R.eqv_refl _))

/-- The same with the real product `2 · t`, as in `theta0R`. -/
theorem arctan_two_t {t : Q} (ht : Q.Le (mq 2) t) :
    R.Eqv (R.arctan (R.ofQ 2 * R.ofQ t)) (R.piHalf + -R.arctan (R.ofQ (uq t))) :=
  R.eqv_trans (R.arctan_respects (RE.eqv [] (e1 := .mul (.const 2) (.const t)) (e2 := .const (mq 2 * t)) fun v => by qrl))
    (arctan_two_t_q ht)

/-! ## The identification -/

/-- The positivity witness of `v(t)` used by `thetaRS_closed`. -/
abbrev vqPB {t : Q} (ht : Q.Le (mq 2) t) : R.PosBound (R.ofQ (vqQ t)) := R.posBound_of_ge 0 (R.ofQ_le (one_le_vq ht))

/-- **`θ₀(t, v, u) = θ₀R(t)`**: the closed form of `CxThetaRS` is the real function of `CxThetaDeriv` at rational `t ≥ 2`. -/
theorem theta0_eq_theta0R {t : Q} (ht : Q.Le (mq 2) t) :
    R.Eqv (theta0 t (vqQ t) (vqPB ht) (uq t)) (theta0R (R.ofQ t)) := by
  have hlog : R.Eqv (R.log (R.ofQ (vqQ t)) (vqPB ht)) (R.logC 15 (vq (R.ofQ t))) :=
    R.eqv_trans (R.log_respects _ _ (R.eqv_symm (vq_ofQ t))) (R.eqv_symm (logC_vq (R.ofQ t)))
  have hat := arctan_two_t ht
  unfold theta0 theta0R
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hlog)) (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _))
    (R.eqv_refl _)) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hat))))
  exact RE.eqv [R.ofQ t, R.logC 15 (vq (R.ofQ t)), R.lpi, R.piHalf, R.arctan (R.ofQ (uq t))]
    (e1 := .add (.add (.add (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const qhalf) (.var 1)))
        (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2)))) (.neg (.mul (.const (invSucc 1)) (.var 0))))
        (.mul (.const (invSucc 3 + -qhalf)) (.var 3))) (.neg (.mul (.const (invSucc 3 + -qhalf)) (.var 4))))
    (e2 := .add (.add (.add (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 1))) (.neg (.mul (.mul (.const qhalf) (.var 2)) (.var 0))))
        (.neg (.mul (.const qhalf) (.var 0)))) (.neg (.mul (.const (invSucc 3)) (.add (.var 3) (.neg (.var 4))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, qhalf, Int.natCast_mul]
      push_cast; iring

/-- **`θ(t) = θ₀R(t) + Im ρ(w)` at rational `t ≥ 2`.** -/
theorem thetaRS_eq_theta0R {t : Q} (ht : Q.Le (mq 2) t) :
    R.Eqv (thetaRS (R.ofQ t)) (theta0R (R.ofQ t) + (rhoA (wLine_hd (R.ofQ t))).im) :=
  R.eqv_trans (thetaRS_closed (two_t_uq ht) (one_le_two_t ht) (Q.eqv_refl (vqQ t)) (one_le_vq ht))
    (R.add_respects (theta0_eq_theta0R ht) (R.eqv_refl _))

/-! ## `θ` and `θ₀R` differ by the Stirling remainder -/

/-- `|θ(t) − θ₀R(t)| ≤ rhoBd Y'` for rational `t ≥ 2` with `Y' + 1 ≤ t/2`. -/
theorem thetaRS_sub_theta0R {t : Q} (ht : Q.Le (mq 2) t) {Y' : Nat} (hY : Q.Le (mq (Y' + 1)) (invSucc 1 * t)) :
    R.Le (R.abs (thetaRS (R.ofQ t) + -theta0R (R.ofQ t))) (R.ofQ (rhoBd Y')) :=
  R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (theta0_eq_theta0R ht)))))
    (thetaRS_rho_bd (two_t_uq ht) (one_le_two_t ht) (Q.eqv_refl (vqQ t)) (one_le_vq ht) hY)

/-- `θ(t) ≤ θ₀R(t) + rhoBd Y'`. -/
theorem thetaRS_le_theta0R {t : Q} (ht : Q.Le (mq 2) t) {Y' : Nat} (hY : Q.Le (mq (Y' + 1)) (invSucc 1 * t)) :
    R.Le (thetaRS (R.ofQ t)) (theta0R (R.ofQ t) + R.ofQ (rhoBd Y')) :=
  R.le_of_abs_add (thetaRS_sub_theta0R ht hY)

/-- `θ₀R(t) ≤ θ(t) + rhoBd Y'`. -/
theorem theta0R_le_thetaRS {t : Q} (ht : Q.Le (mq 2) t) {Y' : Nat} (hY : Q.Le (mq (Y' + 1)) (invSucc 1 * t)) :
    R.Le (theta0R (R.ofQ t)) (thetaRS (R.ofQ t) + R.ofQ (rhoBd Y')) := by
  refine R.le_of_abs_add (R.le_of_eqv_of_le ?_ (thetaRS_sub_theta0R ht hY))
  refine R.eqv_trans (R.abs_respects (RE.eqv [thetaRS (R.ofQ t), theta0R (R.ofQ t)]
    (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrl)) ?_
  exact R.abs_neg_eqv _

/-! ## The Gram-interval estimate -/

/-- `0 ≤ b − a` for `a ≤ b`. -/
theorem sub_nonneg_of_le_q {a b : Q} (hab : Q.Le a b) : Q.Le 0 (b - a) := by
  unfold Q.Le at hab ⊢
  simp only [sub_def, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    Int.neg_mul, Int.zero_mul, Int.mul_one] at hab ⊢
  omega

/-- `0 ≤ (b − a)²`. -/
theorem sq_sub_nonneg_q {a b : Q} (hab : Q.Le a b) : Q.Le 0 ((b - a) * (b - a)) :=
  have hd := sub_nonneg_of_le_q hab
  Q.le_of_eqv_of_le (by unfold Q.Eqv; decide) (Q.mul_le_mul (Q.le_refl 0) hd (Q.le_refl 0) hd)

/-- **The Gram-interval estimate.** For rational `2 ≤ a ≤ b` in `[−M, M]`, with `Y' + 1 ≤ a/2`, and Gram-point certificates
`|θ(a) − jπ| ≤ ε`, `|θ(b) − (j+1)π| ≤ ε'`:
`∫_a^b (b − a) θ₀R ≤ ½ (b − a)² ((2j + 1) π + ε + ε' + 2 rhoBd Y')`.
Dividing by `(b − a)`: the mean of `θ₀R` over the Gram interval is at most `(j + ½)π` up to the certificate and Stirling errors,
i.e. `∫_a^b (θ/π − j) ≤ (b − a)/2 + O(ε)` -- the piece of Turing's bound TB3. -/
theorem theta0R_gram_trapezoid {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (h2 : Q.Le (mq 2) a) (hab : Q.Le a b) {Y' : Nat} (hY : Q.Le (mq (Y' + 1)) (invSucc 1 * a))
    {j : Nat} {ε ε' : Q} (hga : GramNear j a ε) (hgb : GramNear (j + 1) b ε') :
    R.Le (R.integral (theta0R_scaled_ucOn hM (b - a)) ha hb)
      (R.ofQ qhalf * (R.ofQ ((b - a) * (b - a)) *
        (R.ofQ (mq (2 * j + 1)) * R.pi + R.ofQ (ε + ε' + (rhoBd Y' + rhoBd Y'))))) := by
  have h0 : Q.Le 0 a := Q.le_trans (ofInt_nonneg 2) h2
  have h2b : Q.Le (mq 2) b := Q.le_trans h2 hab
  have hYb : Q.Le (mq (Y' + 1)) (invSucc 1 * b) :=
    Q.le_trans hY (Q.mul_le_mul (invSucc_nonneg 1) (Q.le_refl _) h0 hab)
  have hga' : R.Le (R.abs (thetaRS (R.ofQ a) + -(R.ofQ (mq j) * R.pi))) (R.ofQ ε) := hga
  have hgb' : R.Le (R.abs (thetaRS (R.ofQ b) + -(R.ofQ (mq (j + 1)) * R.pi))) (R.ofQ ε') := hgb
  have hA : R.Le (theta0R (R.ofQ a)) (R.ofQ (mq j) * R.pi + R.ofQ ε + R.ofQ (rhoBd Y')) :=
    R.le_trans (theta0R_le_thetaRS h2 hY) (R.add_le_add (R.le_of_abs_add hga') (R.le_refl _))
  have hB : R.Le (theta0R (R.ofQ b)) (R.ofQ (mq (j + 1)) * R.pi + R.ofQ ε' + R.ofQ (rhoBd Y')) :=
    R.le_trans (theta0R_le_thetaRS h2b hYb) (R.add_le_add (R.le_of_abs_add hgb') (R.le_refl _))
  have hsum := R.add_le_add hA hB
  have hre : R.Eqv (R.ofQ (mq j) * R.pi + R.ofQ ε + R.ofQ (rhoBd Y') + (R.ofQ (mq (j + 1)) * R.pi + R.ofQ ε' + R.ofQ (rhoBd Y')))
      (R.ofQ (mq (2 * j + 1)) * R.pi + R.ofQ (ε + ε' + (rhoBd Y' + rhoBd Y'))) :=
    RE.eqv [R.pi] (e1 := .add (.add (.add (.mul (.const (mq j)) (.var 0)) (.const ε)) (.const (rhoBd Y')))
        (.add (.add (.mul (.const (mq (j + 1))) (.var 0)) (.const ε')) (.const (rhoBd Y'))))
      (e2 := .add (.mul (.const (mq (2 * j + 1))) (.var 0)) (.const (ε + ε' + (rhoBd Y' + rhoBd Y')))) fun v => by qrl
  have hhalf : R.Le (R.ofQ 0) (R.ofQ qhalf) := R.ofQ_le (by unfold qhalf Q.Le; decide)
  have hsq : R.Le (R.ofQ 0) (R.ofQ ((b - a) * (b - a))) := R.ofQ_le (sq_sub_nonneg_q hab)
  exact R.le_trans (theta0R_trapezoid hM ha hb h0 hab)
    (R.mul_le_mul_left' hhalf (R.mul_le_mul_left' hsq (R.le_of_le_of_eqv hsum hre)))

end Cx

end TDLean.Constructive
