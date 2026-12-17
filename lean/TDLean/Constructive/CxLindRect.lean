/-
  TDLean.Constructive.CxLindRect -- **W421 → W423: the convexity rectangle for Lindelöf**.

  The weight `W(z) = exp(λ((z−p)² + (z−p)))`, `p = 1/2 + iy₀`, `λ ≥ 0`, has `W(p) = 1` and
  `Re log W = λ(a² + a − b²)` (`a = Re z − 1/2`, `b = Im z − y₀`): at most `−3λ/16` on the left side `Re z = 1/4` and
  on the top and bottom `b = ±1`, and `λ(δ² + δ)` on the right side `Re z = 1/2 + δ`.
  **`Cx.lind_core`**: for `H` holomorphic on `[1/4, 1/2+δ] × [y₀−1, y₀+1]` with `|H| ≤ P` there and `|H| ≤ Q` on the
  right side, `|H(p)| ≤ (2Q e^{λ(δ²+δ)} + 2P e^{−3λ/16})·2(E₀+1)·(width + height)` — the Cauchy estimate
  (`Cx.cauchy_est_holo`) for `H·W`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchyEst
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxStirR
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The exponent of the weight. -/
def lwK (lam : R) (p z : Cx) : Cx := ofR lam * ((z + -p) * (z + -p) + (z + -p))

/-- The weight. -/
def lW (lam : R) (p z : Cx) : Cx := exp (lwK lam p z)

theorem lwK_respects (lam : R) (p : Cx) {a b : Cx} (h : Eqv a b) : Eqv (lwK lam p a) (lwK lam p b) :=
  mul_respects (eqv_refl _) (add_respects (mul_respects (add_respects h (eqv_refl _)) (add_respects h (eqv_refl _)))
    (add_respects h (eqv_refl _)))

theorem lwK_re (lam : R) (p z : Cx) :
    R.Eqv (lwK lam p z).re (lam * (((z.re + -p.re) * (z.re + -p.re) + -((z.im + -p.im) * (z.im + -p.im))) +
      (z.re + -p.re))) := by
  change R.Eqv (lam * (((z.re + -p.re) * (z.re + -p.re) + -((z.im + -p.im) * (z.im + -p.im))) + (z.re + -p.re)) +
    -(R.ofQ 0 * (((z.re + -p.re) * (z.im + -p.im) + (z.im + -p.im) * (z.re + -p.re)) + (z.im + -p.im)))) _
  exact RE.eqv [lam, z.re + -p.re, z.im + -p.im]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))) (.var 1)))
      (.neg (.mul (.const 0) (.add (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1))) (.var 2)))))
    (e2 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))) (.var 1)))
    fun v => by qr2

theorem lwK_self (lam : R) (p : Cx) : Eqv (lwK lam p p) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [lam, p.re, p.im]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.add (.var 1) (.neg (.var 1))) (.add (.var 1) (.neg (.var 1))))
      (.neg (.mul (.add (.var 2) (.neg (.var 2))) (.add (.var 2) (.neg (.var 2)))))) (.add (.var 1) (.neg (.var 1)))))
      (.neg (.mul (.const 0) (.add (.add (.mul (.add (.var 1) (.neg (.var 1))) (.add (.var 2) (.neg (.var 2))))
        (.mul (.add (.var 2) (.neg (.var 2))) (.add (.var 1) (.neg (.var 1))))) (.add (.var 2) (.neg (.var 2)))))))
    (e2 := .const 0) fun v => by qr2,
   RE.eqv [lam, p.re, p.im]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.add (.var 1) (.neg (.var 1))) (.add (.var 2) (.neg (.var 2))))
        (.mul (.add (.var 2) (.neg (.var 2))) (.add (.var 1) (.neg (.var 1))))) (.add (.var 2) (.neg (.var 2)))))
      (.mul (.const 0) (.add (.add (.mul (.add (.var 1) (.neg (.var 1))) (.add (.var 1) (.neg (.var 1))))
      (.neg (.mul (.add (.var 2) (.neg (.var 2))) (.add (.var 2) (.neg (.var 2)))))) (.add (.var 1) (.neg (.var 1))))))
    (e2 := .const 0) fun v => by qr2⟩

/-- `‖W(z)‖ ≤ 2e^{λc}` whenever `a² + a − b² ≤ c`. -/
theorem lW_bd {lam : R} (hl : R.Le (R.ofQ 0) lam) (p z : Cx) {c : Q}
    (h : R.Le (((z.re + -p.re) * (z.re + -p.re) + -((z.im + -p.im) * (z.im + -p.im))) + (z.re + -p.re)) (R.ofQ c)) :
    R.Le (norm (lW lam p z)) (R.ofQ (mq 2) * R.exp (lam * R.ofQ c)) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono
    (R.le_of_eqv_of_le (lwK_re lam p z) (R.mul_le_mul_left' hl h))))

theorem q_y01 (y0 : Q) : Q.Lt (y0 + -1) (y0 + 1) := by
  unfold Q.Lt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  have h := Int.mul_pos (show (0 : Int) < y0.den by have := y0.den_pos; omega)
    (show (0 : Int) < y0.den by have := y0.den_pos; omega)
  iring_nf; iring_nf at h; omega

/-- The rectangle `[1/4, 1/2 + δ] × [y₀ − 1, y₀ + 1]`. -/
def lRct (y0 δ : Q) (hδ : Q.Le 0 δ) : Rct :=
  ⟨invSucc 3, invSucc 1 + δ, y0 + -1, y0 + 1,
    Q.lt_of_lt_of_le (by unfold Q.Lt invSucc; decide) (le_add_of_nonneg_right hδ), q_y01 y0⟩

/-- `a² ≤ 1/16` for `−1/4 ≤ a ≤ 1/4`. -/
theorem sq_quarter {a : R} (h1 : R.Le (R.ofQ (-invSucc 3)) a) (h2 : R.Le a (R.ofQ (invSucc 3))) :
    R.Le (a * a) (R.ofQ (invSucc 3 * invSucc 3)) := by
  have ha : R.Le (R.abs a) (R.ofQ (invSucc 3)) := R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1)
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-invSucc 3))) (e2 := .const (invSucc 3)) fun _ => by qr2)))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (st_abs_sq a))) (R.le_trans (rmul_le2 ha ha
    (R.ofQ_le (invSucc_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (ofQ_mulE _ _)))

/-- `3/16`. -/
abbrev q316 : Q := ⟨3, 16, by decide⟩

theorem q_side {a b : R} {c : Q} (ha : R.Le (a * a + a) (R.ofQ c)) : R.Le ((a * a + -(b * b)) + a) (R.ofQ c) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [a, b] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
    (.var 0)) (e2 := .add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) fun v => by qr2))
    (R.le_trans (R.add_le_add ha (R.neg_le_neg (R.mul_self_nonneg b))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const c) (.neg (.const 0))) (e2 := .const c) fun _ => by qr2)))

/-- The left side: `a = −1/4`, so `a² + a − b² ≤ −3/16`. -/
theorem side_left (y0 : Q) (z : Cx) (hz : R.Eqv z.re (R.ofQ (invSucc 3))) :
    R.Le (((z.re + -(ctr (invSucc 1) y0).re) * (z.re + -(ctr (invSucc 1) y0).re) +
      -((z.im + -(ctr (invSucc 1) y0).im) * (z.im + -(ctr (invSucc 1) y0).im))) + (z.re + -(ctr (invSucc 1) y0).re))
      (R.ofQ (-q316)) := by
  refine q_side (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [z.re, R.ofQ (invSucc 1)] (e1 := .add (.mul (.add (.var 0) (.neg (.var 1)))
    (.add (.var 0) (.neg (.var 1)))) (.add (.var 0) (.neg (.var 1))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))) (.add (.var 0) (.neg (.var 1))))
    fun v => Q.eqv_refl _) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.add_respects hz (R.eqv_refl _)) (R.add_respects hz (R.eqv_refl _)))
    (R.add_respects hz (R.eqv_refl _))) ?_
  exact RE.eqv [] (e1 := .add (.mul (.add (.const (invSucc 3)) (.neg (.const (invSucc 1))))
    (.add (.const (invSucc 3)) (.neg (.const (invSucc 1))))) (.add (.const (invSucc 3)) (.neg (.const (invSucc 1)))))
    (e2 := .const (-q316)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show q316.num = 3 from rfl, show q316.den = 16 from rfl]; decide

/-- The right side: `a = δ`, so `a² + a − b² ≤ δ² + δ`. -/
theorem side_right (y0 δ : Q) (z : Cx) (hz : R.Eqv z.re (R.ofQ (invSucc 1 + δ))) :
    R.Le (((z.re + -(ctr (invSucc 1) y0).re) * (z.re + -(ctr (invSucc 1) y0).re) +
      -((z.im + -(ctr (invSucc 1) y0).im) * (z.im + -(ctr (invSucc 1) y0).im))) + (z.re + -(ctr (invSucc 1) y0).re))
      (R.ofQ (δ * δ + δ)) := by
  refine q_side (R.le_of_eqv ?_)
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.add_respects hz (R.eqv_refl _)) (R.add_respects hz (R.eqv_refl _)))
    (R.add_respects hz (R.eqv_refl _))) ?_
  exact RE.eqv [] (e1 := .add (.mul (.add (.const (invSucc 1 + δ)) (.neg (.const (invSucc 1))))
    (.add (.const (invSucc 1 + δ)) (.neg (.const (invSucc 1))))) (.add (.const (invSucc 1 + δ)) (.neg (.const (invSucc 1)))))
    (e2 := .const (δ * δ + δ)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
      push_cast; iring

/-- Top and bottom: `b = ±1` and `−1/4 ≤ a ≤ 1/4`, so `a² + a − b² ≤ −3/16`. -/
theorem side_tb {a b : R} (h1 : R.Le (R.ofQ (-invSucc 3)) a) (h2 : R.Le a (R.ofQ (invSucc 3)))
    (hb : R.Eqv (b * b) (R.ofQ 1)) : R.Le ((a * a + -(b * b)) + a) (R.ofQ (-q316)) := by
  have hs := sq_quarter h1 h2
  refine R.le_trans (R.add_le_add (R.add_le_add hs (R.le_of_eqv (R.neg_respects hb))) h2) (R.le_trans (R.le_of_eqv
    (RE.eqv [] (e1 := .add (.add (.const (invSucc 3 * invSucc 3)) (.neg (.const 1))) (.const (invSucc 3)))
      (e2 := .const (invSucc 3 * invSucc 3 + -1 + invSucc 3)) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
  unfold Q.Le invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show q316.num = 3 from rfl,
    show q316.den = 16 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide

/-- **The convexity rectangle.** -/
theorem lind_core {H : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b)) {y0 δ : Q} (hδ : Q.Le 0 δ)
    (hδ4 : Q.Le δ (invSucc 3)) {M : Nat} (hM : (lRct y0 δ hδ).Bd M) (hM1 : 1 ≤ M)
    (hH : HoloOn (lRct y0 δ hδ).In (fun z _ => H z)) {E0 : Nat}
    (hpx : Q.Le (Q.abs (invSucc 1)) (mq M)) (hpy : Q.Le (Q.abs y0) (mq M))
    (hx1 : Q.Lt (invSucc 3) (invSucc 1 + -invSucc E0)) (hx2 : Q.Lt (invSucc 1 + invSucc E0) (invSucc 1 + δ))
    (hy1 : Q.Lt (y0 + -1) (y0 + -invSucc E0)) (hy2 : Q.Lt (y0 + invSucc E0) (y0 + 1))
    {P Qr lam : R} (hP0 : R.Le (R.ofQ 0) P) (hQ0 : R.Le (R.ofQ 0) Qr) (hl : R.Le (R.ofQ 0) lam)
    (hP : ∀ z, (lRct y0 δ hδ).In z → R.Le (norm (H z)) P)
    (hQ : ∀ t, R.Le (norm (H (vp (invSucc 1 + δ) (y0 + -1) (y0 + 1) t))) Qr) :
    R.Le (norm (H (ctr (invSucc 1) y0)))
      (((Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ))) + P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) *
        R.ofQ (mq (2 * (E0 + 1)))) * (R.ofQ (Q.abs ((lRct y0 δ hδ).x2 - (lRct y0 δ hδ).x1)) +
          R.ofQ (Q.abs ((lRct y0 δ hδ).y2 - (lRct y0 δ hδ).y1)))) := by
  have hB : ∀ z, (lRct y0 δ hδ).In z → Ball (M + M) z := fun z hz => in_ball hM hz
  have hu : HoloOn (lRct y0 δ hδ).In (fun z _ => z + -ctr (invSucc 1) y0) :=
    holo_add (holo_id hB) (holo_const (-ctr (invSucc 1) y0) (norm_le_cxM _))
  have hK : HoloOn (lRct y0 δ hδ).In (fun z _ => lwK lam (ctr (invSucc 1) y0) z) :=
    holo_mul (holo_const (ofR lam) (norm_le_cxM _)) (holo_add (holo_mul hu hu) hu)
  have hF : HoloOn (lRct y0 δ hδ).In (fun z _ => H z * lW lam (ctr (invSucc 1) y0) z) :=
    holo_mul hH (holo_exp hK)
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (H a * lW lam (ctr (invSucc 1) y0) a) (H b * lW lam (ctr (invSucc 1) y0) b) :=
    fun h => mul_respects (hHe h) (exp_respects (lwK_respects _ _ h))
  have hEr := R.exp_nonneg (lam * R.ofQ (δ * δ + δ))
  have hEl := R.exp_nonneg (lam * R.ofQ (-q316))
  have hA0 : R.Le (R.ofQ 0) (Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ)))) :=
    R.mul_nonneg hQ0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hEr)
  have hB0 : R.Le (R.ofQ 0) (P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) :=
    R.mul_nonneg hP0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hEl)
  have hC0 := R.add_nonneg' hA0 hB0
  -- a `P`-side
  have pside : ∀ z, (lRct y0 δ hδ).In z →
      R.Le (((z.re + -(ctr (invSucc 1) y0).re) * (z.re + -(ctr (invSucc 1) y0).re) +
        -((z.im + -(ctr (invSucc 1) y0).im) * (z.im + -(ctr (invSucc 1) y0).im))) + (z.re + -(ctr (invSucc 1) y0).re))
        (R.ofQ (-q316)) →
      R.Le (norm (H z * lW lam (ctr (invSucc 1) y0) z))
        (Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ))) + P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) :=
    fun z hz hc => R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 (hP z hz) (lW_bd hl _ z hc) hP0 (norm_nonneg _)))
      (R.le_trans (R.le_of_eqv (RE.eqv [P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))] (e1 := .var 0)
        (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add hA0 (R.le_refl _)))
  -- the vertical coordinate on the top and bottom
  have tb : ∀ (y : Q) (t : R), (y = y0 + -1 ∨ y = y0 + 1) →
      R.Le (((( hp y (invSucc 3) (invSucc 1 + δ) t).re + -(ctr (invSucc 1) y0).re) *
        ((hp y (invSucc 3) (invSucc 1 + δ) t).re + -(ctr (invSucc 1) y0).re) +
        -(((hp y (invSucc 3) (invSucc 1 + δ) t).im + -(ctr (invSucc 1) y0).im) *
          ((hp y (invSucc 3) (invSucc 1 + δ) t).im + -(ctr (invSucc 1) y0).im))) +
        ((hp y (invSucc 3) (invSucc 1 + δ) t).re + -(ctr (invSucc 1) y0).re)) (R.ofQ (-q316)) := by
    intro y t hy
    have hlo := R.clampQ_lo (invSucc 3) (invSucc 1 + δ) t
    have hhi := R.clampQ_hi (Q.le_of_lt (lRct y0 δ hδ).hx) t
    refine side_tb (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc 3))
      (e2 := .add (.const (invSucc 3)) (.neg (.const (invSucc 1)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add hlo (R.le_refl _)))
      (R.le_trans (R.add_le_add hhi (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1 + δ)) (.neg (.const (invSucc 1)))) (e2 := .const δ) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
        (R.ofQ_le hδ4))) ?_
    show R.Eqv ((R.ofQ y + -R.ofQ y0) * (R.ofQ y + -R.ofQ y0)) (R.ofQ 1)
    rcases hy with h | h <;> rw [h]
    · exact RE.eqv [] (e1 := .mul (.add (.const (y0 + -1)) (.neg (.const y0))) (.add (.const (y0 + -1)) (.neg (.const y0))))
        (e2 := .const 1) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
    · exact RE.eqv [] (e1 := .mul (.add (.const (y0 + 1)) (.neg (.const y0))) (.add (.const (y0 + 1)) (.neg (.const y0))))
        (e2 := .const 1) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hb : ∀ t, R.Le (norm (H (hp (lRct y0 δ hδ).y1 (lRct y0 δ hδ).x1 (lRct y0 δ hδ).x2 t) *
        lW lam (ctr (invSucc 1) y0) (hp (lRct y0 δ hδ).y1 (lRct y0 δ hδ).x1 (lRct y0 δ hδ).x2 t)))
        (Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ))) + P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) ∧
      R.Le (norm (H (hp (lRct y0 δ hδ).y2 (lRct y0 δ hδ).x1 (lRct y0 δ hδ).x2 t) *
        lW lam (ctr (invSucc 1) y0) (hp (lRct y0 δ hδ).y2 (lRct y0 δ hδ).x1 (lRct y0 δ hδ).x2 t)))
        (Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ))) + P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) ∧
      R.Le (norm (H (vp (lRct y0 δ hδ).x1 (lRct y0 δ hδ).y1 (lRct y0 δ hδ).y2 t) *
        lW lam (ctr (invSucc 1) y0) (vp (lRct y0 δ hδ).x1 (lRct y0 δ hδ).y1 (lRct y0 δ hδ).y2 t)))
        (Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ))) + P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) ∧
      R.Le (norm (H (vp (lRct y0 δ hδ).x2 (lRct y0 δ hδ).y1 (lRct y0 δ hδ).y2 t) *
        lW lam (ctr (invSucc 1) y0) (vp (lRct y0 δ hδ).x2 (lRct y0 δ hδ).y1 (lRct y0 δ hδ).y2 t)))
        (Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ))) + P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) :=
    fun t => ⟨pside _ (hp_in _ (Q.le_refl _) (Q.le_of_lt (lRct y0 δ hδ).hy) t) (tb _ t (Or.inl rfl)),
      pside _ (hp_in _ (Q.le_of_lt (lRct y0 δ hδ).hy) (Q.le_refl _) t) (tb _ t (Or.inr rfl)),
      pside _ (vp_in _ (Q.le_refl _) (Q.le_of_lt (lRct y0 δ hδ).hx) t) (side_left y0 _ (R.eqv_refl _)),
      R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 (hQ t) (lW_bd hl _ _ (side_right y0 δ _ (R.eqv_refl _)))
        hQ0 (norm_nonneg _))) (R.le_trans (R.le_of_eqv (RE.eqv [Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ)))]
          (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) hB0))⟩
  have c := cauchy_est_holo (F := fun z => H z * lW lam (ctr (invSucc 1) y0) z) (r := lRct y0 δ hδ)
    (px := invSucc 1) (py := y0) (E0 := E0) (C := Qr * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (δ * δ + δ))) +
      P * (R.ofQ (mq 2) * R.exp (lam * R.ofQ (-q316)))) hFe hM hM1 hF hpx hpy hx1 hx2 hy1 hy2 hC0 hb
  have e : Eqv (H (ctr (invSucc 1) y0) * lW lam (ctr (invSucc 1) y0) (ctr (invSucc 1) y0)) (H (ctr (invSucc 1) y0)) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (lwK_self lam _)) exp_zero)) (mul_one _)
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm e)) c

end Cx

end TDLean.Constructive
