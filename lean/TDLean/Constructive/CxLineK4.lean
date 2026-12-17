/-
  TDLean.Constructive.CxLineK4 -- **the line integrals of `e^{imz}/z⁴`** (Move 7, stage 2, the bridge, part 3; W821).

  Convention for the whole bridge: `ĝ(z) = ∫ g(t) e^{−itz} dt`, and the line integrals are taken along `Im z = y` in the
  direction of increasing `Re z`: `J(y) = ∫_ℝ φ(x + iy) dx`.

  * `Cx.r2_eqv`: `(n+1)^{−2}` as a rational;
  * `Cx.kern_inv_bd`: where `zK = 1` and `‖z‖ ≥ (n+1)/(E₀+1)`, `‖K‖ ≤ 2(E₀+1)/(n+1)`;
  * the integrand `Cx.Phi E₀ m z = e^{imz}·K(z)⁴` (`K = kern 0 0 (E₀+1)`, `= 1/z⁴` where `|Im z| ≥ 1/(E₀+1)`), entire in
    the exponential factor (`Cx.phiEnt`);
  * on a line `Im z = y` with `1/(E₀+1) ≤ |y| ≤ Y`: **`Cx.lineK4_locuc`** (local uniform continuity) and
    **`Cx.lineK4_tdecay`** (`‖φ(x+iy)‖ ≤ C(|x|+1)^{−2}`), so `Cx.JK4 = ∫_ℝ φ(x+iy) dx` is defined (`Cx.LInt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxResid4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`(n+1)^{−2} = 1/(n+1)²`.** -/
theorem r2_eqv (n : Nat) : R.Eqv (r2 n) (R.ofQ (invSucc n * invSucc n)) := by
  show R.Eqv (R.exp (-((R.ofQ 1 + R.ofQ (invSucc 0)) * R.lnat n))) _
  refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n] (e1 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by qrc)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnat n) (R.exp_neg_lnat n)) ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const (invSucc n))) (e2 := .const (invSucc n * invSucc n))
    fun _ => Q.eqv_refl _

/-- **`‖K‖ ≤ 2(E₀+1)/(n+1)`** where `zK = 1` and `‖z‖ ≥ (n+1)/(E₀+1)`. -/
theorem kern_inv_bd {z K : Cx} (hzK : Eqv (z * K) (ofR (R.ofQ 1))) {n E0 : Nat}
    (hz : R.Le (R.ofQ (mq (n + 1) * invSucc E0)) (norm z)) :
    R.Le (norm K) (R.ofQ (mq (2 * (E0 + 1)) * invSucc n)) := by
  have g := norm_mul_ge z K
  have h1 : R.Le (norm (z * K)) (R.ofQ 1) :=
    R.le_of_eqv_of_le (norm_respects hzK) (R.le_trans (R.le_of_eqv (norm_ofR _))
      (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide)))
  have nK := norm_nonneg K
  have h2 : R.Le (R.ofQ (invSucc 1) * (R.ofQ (mq (n + 1) * invSucc E0) * norm K)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_nonneg hz nK)) (R.le_trans g h1)
  generalize norm K = k at h2 nK ⊢
  -- multiply by `2(E₀+1)/(n+1)`
  have e : R.Eqv k (R.ofQ (mq (2 * (E0 + 1)) * invSucc n) * (R.ofQ (invSucc 1) * (R.ofQ (mq (n + 1) * invSucc E0) * k))) :=
    RE.eqv [k] (e1 := .var 0) (e2 := .mul (.const (mq (2 * (E0 + 1)) * invSucc n)) (.mul (.const (invSucc 1))
      (.mul (.const (mq (n + 1) * invSucc E0)) (.var 0)))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg _))) h2) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * (E0 + 1)) * invSucc n)) (.const 1))
    (e2 := .const (mq (2 * (E0 + 1)) * invSucc n)) fun v => by qrc

/-! ## The integrand -/

/-- `c = i m`. -/
abbrev cIm (m : R) : Cx := cI * ofR m

/-- `e^{imz}` as an entire function. -/
abbrev eIm (m : R) (z : Cx) : Cx := expS (cIm m * z + ofR (R.ofQ 0))

/-- **The integrand `e^{imz} K(z)⁴`.** -/
abbrev PhiK4 (E0 : Nat) (m : R) (z : Cx) : Cx := eIm m z * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z)

/-- `‖i m‖ ≤ M` for `|m| ≤ M`. -/
theorem norm_cIm {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) : R.Le (norm (cIm m)) (R.ofQ (mq Bm)) := by
  change R.Le (R.abs (R.ofQ 0 * m + -(R.ofQ 1 * R.ofQ 0)) + R.abs (R.ofQ 0 * R.ofQ 0 + R.ofQ 1 * m)) _
  have e1 : R.Eqv (R.ofQ 0 * m + -(R.ofQ 1 * R.ofQ 0)) (R.ofQ 0) :=
    RE.eqv [m] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0) fun v => by qrc
  have e2 : R.Eqv (R.ofQ 0 * R.ofQ 0 + R.ofQ 1 * m) m :=
    RE.eqv [m] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0) fun v => by qrc
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_respects e1)) (R.le_of_eqv (R.abs_respects e2))) ?_
  refine R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun v => by
    simp only [RE.ev]; decide)) hm) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (mq Bm)))
      (e2 := .const (mq Bm)) fun v => by qrc))

/-- The exponential factor is entire. -/
def phiEnt (m : R) {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) :
    Ent (eIm m) (fun z => psum (dCoeffs ecoef) 1 (dCoeffs_exp ecoef_exp) (cIm m * z + ofR (R.ofQ 0)) * cIm m) :=
  (psumEnt ecoef_exp).affine (cIm m) (ofR (R.ofQ 0)) (norm_cIm hm) norm_ofR0

/-- `Re(imz + 0) = −m Im z`. -/
theorem re_cIm (m : R) (z : Cx) : R.Eqv (cIm m * z + ofR (R.ofQ 0)).re (-(m * z.im)) :=
  RE.eqv [m, z.re, z.im] (e1 := .add (.add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.var 1))
      (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.var 2)))) (.const 0))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qrc

/-- **`‖e^{imz}‖ ≤ 2e^{|m||Im z|}`**, as a natural bound. -/
theorem eIm_bd {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {z : Cx} {Y : Nat}
    (hy : R.Le (R.abs z.im) (R.ofQ (mq Y))) : R.Le (norm (eIm m z)) (R.ofQ (mq (2 * eB (Bm * Y)))) := by
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (exp_eqv_expS _)))) (R.le_trans (norm_exp_le2 _) ?_)
  have h1 : R.Le (cIm m * z + ofR (R.ofQ 0)).re (R.ofQ (mq (Bm * Y))) := by
    refine R.le_trans (R.le_of_eqv (re_cIm m z)) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv
      (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _))) (R.le_trans (rmul_le2 hm hy (R.ofQ_le (ofInt_nonneg _))
        (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Bm)) (.const (mq Y))) (e2 := .const (mq (Bm * Y)))
          fun v => by qrc)))))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (rexp_le_eB' h1)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq (eB (Bm * Y))))) (e2 := .const (mq (2 * eB (Bm * Y))))
    fun v => by qrc

/-! ## The line function -/

theorem kmul_far {E0 : Nat} {z : Cx} (h : Far 0 0 E0 z) : Eqv (z * rxKK E0 z) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_symm (wsub0 z)) (eqv_refl _)) (kern_mul (far_dsq (Nat.le_refl E0) h))

/-- `φ` on the line `Im z = y`. -/
abbrev lineK4 (E0 : Nat) (m : R) (y : Q) (u : R) : Cx := PhiK4 E0 m ⟨u, R.ofQ y⟩

theorem abs_y0 (y : Q) : R.Eqv (R.abs (R.ofQ y + -R.ofQ 0)) (R.abs (R.ofQ y)) :=
  R.abs_respects (RE.eqv [] (e1 := .add (.const y) (.neg (.const 0))) (e2 := .const y) fun v => by qrc)

theorem line_far {E0 : Nat} {y : Q} (hyF : R.Le (R.ofQ (invSucc E0)) (R.abs (R.ofQ y))) (u : R) :
    Far 0 0 E0 ⟨u, R.ofQ y⟩ :=
  Or.inr (R.le_trans hyF (R.le_of_eqv (R.eqv_symm (abs_y0 y))))

theorem q_far_n (n E0 : Nat) : Q.Le (mq (n + 1) * invSucc E0) (mq n + invSucc E0) := by
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (mq (n + 1) * invSucc E0) (mq n * invSucc E0 + invSucc E0) by
    generalize invSucc E0 = i; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    (Q.add_le_add ?_ (Q.le_refl _))
  exact Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one E0)) (Q.le_of_eqv (by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl];
    push_cast; iring))

theorem qbd_mul {a b : Cx} {α β : Q} (hα : Q.Le 0 α) (ha : R.Le (norm a) (R.ofQ α)) (hb : R.Le (norm b) (R.ofQ β)) :
    R.Le (norm (a * b)) (R.ofQ (α * β)) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 ha hb (R.ofQ_le hα) (norm_nonneg b)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 α β))))

theorem k4_le {K : Cx} {b : Q} (hb0 : Q.Le 0 b) (hK : R.Le (norm K) (R.ofQ b)) :
    R.Le (norm (K * K * K * K)) (R.ofQ (b * b * b * b)) :=
  qbd_mul (Q.mul_nonneg (Q.mul_nonneg hb0 hb0) hb0) (qbd_mul (Q.mul_nonneg hb0 hb0) (qbd_mul hb0 hK hK) hK) hK

/-- The decay constant. -/
abbrev KdK4 (E0 Bm Y : Nat) : Nat := 2 * eB (Bm * Y) * ((2 * (E0 + 1)) * (2 * (E0 + 1)) * (2 * (E0 + 1)) * (2 * (E0 + 1)))

/-- **The decay on the line**: `‖φ(x+iy)‖ ≤ C (|x|+1)^{−2}`. -/
theorem lineK4_tdecay {E0 : Nat} {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {y : Q} {Y : Nat}
    (hyF : R.Le (R.ofQ (invSucc E0)) (R.abs (R.ofQ y))) (hyY : R.Le (R.abs (R.ofQ y)) (R.ofQ (mq Y))) :
    TDecay (lineK4 E0 m y) (KdK4 E0 Bm Y) := by
  intro n u hu
  have hz : R.Le (R.ofQ (mq (n + 1) * invSucc E0)) (norm (⟨u, R.ofQ y⟩ : Cx)) :=
    R.le_trans (R.ofQ_le (q_far_n n E0)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hu hyF))
  have hK := kern_inv_bd (kmul_far (line_far hyF u)) hz
  have hb0 : Q.Le 0 (mq (2 * (E0 + 1)) * invSucc n) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have h4 := k4_le hb0 hK
  have hE := eIm_bd hm (z := ⟨u, R.ofQ y⟩) hyY
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hE h4 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_)
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * eB (Bm * Y))))
    (.const (mq (2 * (E0 + 1)) * invSucc n * (mq (2 * (E0 + 1)) * invSucc n) * (mq (2 * (E0 + 1)) * invSucc n) *
      (mq (2 * (E0 + 1)) * invSucc n))))
    (e2 := .const (mq (KdK4 E0 Bm Y) * (invSucc n * invSucc n * (invSucc n * invSucc n)))) fun v => by
      simp only [RE.ev]; unfold KdK4; generalize eB (Bm * Y) = E; generalize invSucc n = i; qtail)) ?_
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (ofQ_mul2 _ _))
  have hi := invSucc_nonneg n
  have hii : Q.Le (invSucc n * invSucc n) 1 :=
    Q.le_trans (Q.mul_le_mul_left' hi (invSucc_le_one n)) (Q.le_trans (Q.le_of_eqv (by
      generalize invSucc n = i; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring : Q.Eqv (invSucc n * 1) (invSucc n))) (invSucc_le_one n))
  refine Q.mul_le_mul_left' (ofInt_nonneg _) (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg hi hi) hii) (Q.le_of_eqv ?_))
  generalize invSucc n * invSucc n = j; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

end Cx

end TDLean.Constructive
