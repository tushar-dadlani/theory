/-
  TDLean.Constructive.CxWindZeroLow -- **winding number zero ⇒ a uniform lower bound on the whole rectangle** (W604,
  Turing's bound TB1c, unconditional half, part 2).

  Setting of `Cx.wind_nonneg`: `F` holomorphic on `rB ⊇ {‖z − z₀‖ ≤ 4L}`, `r ⊆ {‖z − z₀‖ ≤ L/4}`, `|F| ≥ 1/(c+1)` on `∂r`.
  If **`∮_{∂r} F'/F = 0`** then **`|F| ≥ 1/(K+1)` on all of `r`** (`Cx.wind_zero_low`). The minimum-modulus argument:
  * the monic model `F ≈ κ p` of `Cx.scl_approx`, at a precision `1/(e+1)` fixed after the geometric constants
    (`Cx.herr_e`); Rouché, `windI_smul` and `poly_count` turn winding `0` into **no root of `p` inside `r`**;
  * every root is then outside `r` at positive distance (`Cx.out_low`), so `κ p` is bounded below on `r`
    (`Cx.pscale_low`, `Cx.normSq_sclK`), and **`Cx.poly_minmod`** bounds it below at rational points with margin
    `1/(E₀+1)` by `1/(A+1)`, `A = mmA (2c+1) E₀ M`, independently of the model;
  * a point `z ∈ r` is read through its rational approximant: deep inside, `|F(z)| ≥ 1/(A+1) − ε − (UC error)`
    (`Cx.low_sub2`); near a side, `|F(z)| ≥ |F(side point)| − (UC error)` (`Cx.low_sub1`, `Cx.side_lo`, `Cx.side_hi`).
  With `Cx.wind1_zero` (W602) this gives the exact first moment once the count of listed zeros matches.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMinModPoly
import TDLean.Constructive.CxWindNonneg
import TDLean.Constructive.CxRoucheSc
import TDLean.Constructive.CxDivZero
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real inequalities -/

/-- `1/(A+1) ≤ n + a + b`, `a, b ≤ 1/(4A+4)` give `n ≥ 1/(2A+2)`. -/
theorem low_sub2 {n a b : R} {A : Nat} (h : R.Le (R.ofQ (invSucc A)) (n + a + b))
    (ha : R.Le a (R.ofQ (invSucc (4 * A + 3)))) (hb : R.Le b (R.ofQ (invSucc (4 * A + 3)))) :
    R.Le (R.ofQ (invSucc (2 * A + 1))) n := by
  have e1 : R.Eqv (R.ofQ (invSucc (2 * A + 1)))
      (R.ofQ (invSucc A) + -R.ofQ (invSucc (4 * A + 3)) + -R.ofQ (invSucc (4 * A + 3))) :=
    RE.eqv [] (e1 := .const (invSucc (2 * A + 1)))
      (e2 := .add (.add (.const (invSucc A)) (.neg (.const (invSucc (4 * A + 3))))) (.neg (.const (invSucc (4 * A + 3)))))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add (R.add_le_add h (R.neg_le_neg ha)) (R.neg_le_neg hb)) ?_)
  exact R.le_of_eqv (RE.eqv [n, a, b] (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 1))) (.neg (.var 2)))
    (e2 := .var 0) fun v => by qr2)

/-- `1/(c+1) ≤ n + a`, `a ≤ 1/(2c+2)` give `n ≥ 1/(2c+2)`. -/
theorem low_sub1 {n a : R} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) (n + a)) (ha : R.Le a (R.ofQ (invSucc (2 * c + 1)))) :
    R.Le (R.ofQ (invSucc (2 * c + 1))) n := by
  have e1 : R.Eqv (R.ofQ (invSucc (2 * c + 1))) (R.ofQ (invSucc c) + -R.ofQ (invSucc (2 * c + 1))) :=
    RE.eqv [] (e1 := .const (invSucc (2 * c + 1))) (e2 := .add (.const (invSucc c)) (.neg (.const (invSucc (2 * c + 1)))))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add h (R.neg_le_neg ha)) ?_)
  exact R.le_of_eqv (RE.eqv [n, a] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qr2)

/-- The triangle inequality in the form used below. -/
theorem ntri3 (a b c : Cx) : R.Le (norm c) (norm a + norm (a + -b) + norm (b + -c)) := by
  have e : Eqv c (a + -(a + -b) + -(b + -c)) :=
    CE.eqv [a, b, c] (e1 := .var 2)
      (e2 := .add (.add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) ?_)
  exact R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
    (R.le_of_eqv (norm_neg _))

theorem ntri2 (a b : Cx) : R.Le (norm b) (norm a + norm (a + -b)) := by
  have e : Eqv b (a + -(a + -b)) :=
    CE.eqv [a, b] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      (fun v => by cering) (fun v => by cering)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))

/-! ## Near a side -/

theorem qeq_lo (q ρ ε : Q) : Q.Eqv ((q + ε) + -(q + -ρ)) (ρ + ε) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem qeq_hi (q ρ ε : Q) : Q.Eqv ((q + ρ) + -(q + -ε)) (ρ + ε) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- `q − ρ ≤ a ≤ x ≤ q + ε` gives `|x − a| ≤ ρ + ε`. -/
theorem side_lo {x : R} {q a ρ ε : Q} (hf : Q.Le (q + -ρ) a) (hx : R.Le (R.ofQ a) x) (hu : R.Le x (R.ofQ q + R.ofQ ε))
    (hρ : Q.Le 0 ρ) (hε : Q.Le 0 ε) : R.Le (R.abs (x + -R.ofQ a)) (R.ofQ (ρ + ε)) := by
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add hu (R.neg_le_neg (R.ofQ_le hf))) (R.le_of_eqv ?_)
    exact R.eqv_trans (RE.eqv [] (e1 := .add (.add (.const q) (.const ε)) (.neg (.const (q + -ρ))))
      (e2 := .const ((q + ε) + -(q + -ρ))) fun _ => Q.eqv_refl _) (R.ofQ_eqv (qeq_lo q ρ ε))
  · refine R.le_trans ?_ (R.ofQ_le (Q.add_nonneg hρ hε))
    refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const a))))
      (e2 := .add (.const a) (.neg (.var 0))) fun v => by qr2)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hx)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const a) (.neg (.const a))) (e2 := .const 0) fun v => by qr2))

/-- `x ≤ b ≤ q + ρ` and `q − ε ≤ x` give `|x − b| ≤ ρ + ε`. -/
theorem side_hi {x : R} {q b ρ ε : Q} (hf : Q.Le b (q + ρ)) (hx : R.Le x (R.ofQ b)) (hl : R.Le (R.ofQ q + -R.ofQ ε) x)
    (hρ : Q.Le 0 ρ) (hε : Q.Le 0 ε) : R.Le (R.abs (x + -R.ofQ b)) (R.ofQ (ρ + ε)) := by
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans ?_ (R.ofQ_le (Q.add_nonneg hρ hε))
    refine R.le_trans (R.add_le_add hx (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const b) (.neg (.const b))) (e2 := .const 0) fun v => by qr2))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const b))))
      (e2 := .add (.const b) (.neg (.var 0))) fun v => by qr2)) ?_
    refine R.le_trans (R.add_le_add (R.ofQ_le hf) (R.neg_le_neg hl)) (R.le_of_eqv ?_)
    exact R.eqv_trans (RE.eqv [] (e1 := .add (.const (q + ρ)) (.neg (.add (.const q) (.neg (.const ε)))))
      (e2 := .const ((q + ρ) + -(q + -ε))) fun _ => Q.eqv_refl _) (R.ofQ_eqv (qeq_hi q ρ ε))

/-- `|t − clamp t| = 0` for `t` in range. -/
theorem abs_clamp_zero {a b : Q} {t : R} (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.ofQ b)) :
    R.Le (R.abs (t + -R.clampQ a b t)) (R.ofQ 0) :=
  R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.clampQ_eqv h1 h2)))
    (RE.eqv [t] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qr2)))
    (R.abs_of_nonneg (R.le_refl _)))

/-- `ρ + ε ≤ 1/(D+1)` for `ρ = 1/(2D+2)`, `ε ≤ 1/(2D+2)`. -/
theorem two_halves {D N : Nat} (hN : 2 * D + 1 ≤ N) : Q.Le (invSucc (2 * D + 1) + invSucc N) (invSucc D) :=
  Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti hN)) (Q.le_of_eqv (invSucc_double D))

/-! ## The scale of the model -/

theorem normSq_pow_low {z : Cx} {k : Nat} (h : R.Le (R.ofQ (invSucc k)) (normSq z)) :
    ∀ n, R.Le (R.ofQ (invSucc (kpw k n))) (normSq (pow z n))
  | 0 => R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm (R.eqv_trans (jc_nsofR _) (RE.eqv []
      (e1 := .mul (.const 1) (.const 1)) (e2 := .const (invSucc 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)))
  | n + 1 => by
    have hm := rmul_le2 (normSq_pow_low h n) h (normSq_nn _) (R.ofQ_le (invSucc_nonneg k))
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (invSucc_mul _ _)) (ofQ_mul2 _ _))) ?_
    exact R.le_of_le_of_eqv hm (R.eqv_symm (normSq_mul _ _))

theorem normSq_ofQ_inv (k : Nat) : R.Le (R.ofQ (invSucc (k * k + k + k))) (normSq (ofR (R.ofQ (invSucc k)))) :=
  R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (invSucc_mul k k)) (R.eqv_trans (ofQ_mul2 _ _) (R.eqv_symm (jc_nsofR _))))

/-- **`|κ|² ≥ 1/(k+1)`** for the model scale `κ = (1/(K+1)) (1/(L'+1))ᴺ`. -/
theorem normSq_sclK (L' K N : Nat) : ∃ kk, R.Le (R.ofQ (invSucc kk)) (normSq (sclK L' K N)) := by
  have h1 := normSq_ofQ_inv K
  have h2 := normSq_pow_low (normSq_ofQ_inv L') N
  refine ⟨_, R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (invSucc_mul (K * K + K + K) (kpw (L' * L' + L' + L') N)))
    (ofQ_mul2 _ _))) ?_⟩
  exact R.le_of_le_of_eqv (rmul_le2 h1 h2 (normSq_nn _) (R.ofQ_le (invSucc_nonneg _))) (R.eqv_symm (normSq_mul _ _))

/-! ## The centre of a window lies in `r` -/

theorem ctr_in_r {r : Rct} {px py : Q} {E0 : Nat} (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) : r.In (ctr px py) :=
  ⟨⟨R.ofQ_le (Q.le_trans (Q.le_of_lt hx1) (Q.sub_le_nn (invSucc_nonneg _))),
    R.ofQ_le (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_of_lt hx2))⟩,
   ⟨R.ofQ_le (Q.le_trans (Q.le_of_lt hy1) (Q.sub_le_nn (invSucc_nonneg _))),
    R.ofQ_le (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_of_lt hy2))⟩⟩

theorem ctr_bd {r : Rct} {M : Nat} (hM : r.Bd M) {px py : Q} {E0 : Nat} (hx1 : Q.Lt r.x1 (px + -invSucc E0))
    (hx2 : Q.Lt (px + invSucc E0) r.x2) (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) :
    Q.Le (Q.abs px) (mq M) ∧ Q.Le (Q.abs py) (mq M) :=
  ⟨abs_between (Q.le_trans (Q.le_of_lt hx1) (Q.sub_le_nn (invSucc_nonneg _)))
      (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_of_lt hx2)) hM.x1 hM.x2,
   abs_between (Q.le_trans (Q.le_of_lt hy1) (Q.sub_le_nn (invSucc_nonneg _)))
      (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_of_lt hy2)) hM.y1 hM.y2⟩

/-! ## From a lower bound at the window centres and on `∂r` to all of `r` -/

/-- **The pointwise reading.** Suppose `|F| ≥ 1/(c+1)` on `∂r` and `|P| ≥ 1/(A+1)` at every rational point with margin
  `1/(E₀+1)`, `E₀ = 2 hF.ωF(2c+1) + 1`, for some `P` with `|F − P| ≤ 1/(4A+4)` on `r`. Then `|F| ≥ 1/(2A + 2c + 3)` on `r`. -/
theorem low_of_centres {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {M c A : Nat} (hM : r.Bd M) (hlow : BdLowF r F c)
    {P : Cx → Cx} (hP : ∀ z, r.In z → R.Le (norm (F z + -P z)) (R.ofQ (invSucc (4 * A + 3))))
    (hcen : ∀ px py : Q, Q.Le (Q.abs px) (mq M) → Q.Le (Q.abs py) (mq M) →
      Q.Lt r.x1 (px + -invSucc (2 * hF.ωF (2 * c + 1) + 1)) → Q.Lt (px + invSucc (2 * hF.ωF (2 * c + 1) + 1)) r.x2 →
      Q.Lt r.y1 (py + -invSucc (2 * hF.ωF (2 * c + 1) + 1)) → Q.Lt (py + invSucc (2 * hF.ωF (2 * c + 1) + 1)) r.y2 →
      R.Le (R.ofQ (invSucc A)) (norm (P (ctr px py)))) :
    ∀ z, r.In z → R.Le (R.ofQ (invSucc (2 * A + 1 + (2 * c + 1)))) (norm (F z)) := by
  intro z hz
  -- the scales
  have hiA : Q.Le (invSucc (2 * A + 1 + (2 * c + 1))) (invSucc (2 * A + 1)) := invSucc_anti (Nat.le_add_right _ _)
  have hic : Q.Le (invSucc (2 * A + 1 + (2 * c + 1))) (invSucc (2 * c + 1)) := invSucc_anti (Nat.le_add_left _ _)
  have hN1 : 2 * hF.ωF (2 * c + 1) + 1 ≤ 2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1 := by omega
  have hN2 : 2 * hF.ωF (4 * A + 3) + 1 ≤ 2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1 := by omega
  have hρ := invSucc_nonneg (2 * hF.ωF (2 * c + 1) + 1)
  have hε := invSucc_nonneg (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1)
  -- one side: the boundary bound and uniform continuity
  have side : ∀ b, r.In b → R.Le (R.ofQ (invSucc c)) (norm (F b)) →
      R.Le (norm (z + -b)) (R.ofQ (invSucc (hF.ωF (2 * c + 1)))) →
      R.Le (R.ofQ (invSucc (2 * A + 1 + (2 * c + 1)))) (norm (F z)) := fun b hb hFb hzb =>
    R.le_trans (R.ofQ_le hic) (low_sub1 (R.le_trans hFb (ntri2 (F z) (F b))) (hF.uF _ z b hz hb hzb))
  have sclose : ∀ {u v : R}, R.Le u (R.ofQ (invSucc (2 * hF.ωF (2 * c + 1) + 1) +
      invSucc (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1))) → R.Le v (R.ofQ 0) →
      R.Le (u + v) (R.ofQ (invSucc (hF.ωF (2 * c + 1)))) := fun hu hv =>
    R.le_trans (R.add_le_add hu hv) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const _) (.const 0))
      (e2 := .const (invSucc (2 * hF.ωF (2 * c + 1) + 1) + invSucc (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv
        simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) (R.ofQ_le (two_halves hN1)))
  have sclose' : ∀ {u v : R}, R.Le v (R.ofQ (invSucc (2 * hF.ωF (2 * c + 1) + 1) +
      invSucc (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1))) → R.Le u (R.ofQ 0) →
      R.Le (u + v) (R.ofQ (invSucc (hF.ωF (2 * c + 1)))) := fun {u v} hv hu =>
    R.le_trans (R.le_of_eqv (RE.eqv [u, v] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun w => by qr2))
      (sclose hv hu)
  have hzu := R.upper_seq z.re (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1)
  have hzl := R.lower_seq z.re (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1)
  have hwu := R.upper_seq z.im (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1)
  have hwl := R.lower_seq z.im (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1)
  generalize z.re.seq (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1) = qx at hzu hzl
  generalize z.im.seq (2 * (hF.ωF (4 * A + 3) + hF.ωF (2 * c + 1)) + 1) = qy at hwu hwl
  match (inferInstance : Decidable (Q.Lt r.x1 (qx + -invSucc (2 * hF.ωF (2 * c + 1) + 1)))) with
  | isFalse a1 =>
    exact side _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) z.im) ((hlow z.im).2.2.1)
      (sclose (side_lo (Q.le_of_not_lt' a1) hz.1.1 hzu hρ hε) (abs_clamp_zero hz.2.1 hz.2.2))
  | isTrue a1 =>
  match (inferInstance : Decidable (Q.Lt (qx + invSucc (2 * hF.ωF (2 * c + 1) + 1)) r.x2)) with
  | isFalse a2 =>
    exact side _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) z.im) ((hlow z.im).2.2.2)
      (sclose (side_hi (Q.le_of_not_lt' a2) hz.1.2 hzl hρ hε) (abs_clamp_zero hz.2.1 hz.2.2))
  | isTrue a2 =>
  match (inferInstance : Decidable (Q.Lt r.y1 (qy + -invSucc (2 * hF.ωF (2 * c + 1) + 1)))) with
  | isFalse a3 =>
    exact side _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) z.re) ((hlow z.re).1)
      (sclose' (side_lo (Q.le_of_not_lt' a3) hz.2.1 hwu hρ hε) (abs_clamp_zero hz.1.1 hz.1.2))
  | isTrue a3 =>
  match (inferInstance : Decidable (Q.Lt (qy + invSucc (2 * hF.ωF (2 * c + 1) + 1)) r.y2)) with
  | isFalse a4 =>
    exact side _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) z.re) ((hlow z.re).2.1)
      (sclose' (side_hi (Q.le_of_not_lt' a4) hz.2.2 hwl hρ hε) (abs_clamp_zero hz.1.1 hz.1.2))
  | isTrue a4 =>
    -- deep inside: the window centre
    have hq := ctr_in_r a1 a2 a3 a4
    have hb := ctr_bd hM a1 a2 a3 a4
    have hc0 := hcen qx qy hb.1 hb.2 a1 a2 a3 a4
    have hzq : R.Le (norm (z + -ctr qx qy)) (R.ofQ (invSucc (hF.ωF (4 * A + 3)))) :=
      R.le_trans (R.add_le_add (near_abs hzl hzu) (near_abs hwl hwu)) (R.le_trans (R.le_of_eqv R.ofQ_add)
        (R.ofQ_le (Q.le_trans (Q.add_le_add (invSucc_anti hN2) (invSucc_anti hN2))
          (Q.le_of_eqv (invSucc_double _)))))
    have hU := hF.uF _ z (ctr qx qy) hz hq hzq
    have hT := ntri3 (F z) (F (ctr qx qy)) (P (ctr qx qy))
    exact R.le_trans (R.ofQ_le hiA) (low_sub2 (R.le_trans hc0 hT) hU (hP _ hq))

/-! ## Winding number zero -/

section Main
variable {rB : Rct} {F F' : Cx → Cx} (hB : HoloR rB F F') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)

/-- The model at precision `1/(e+1)`. -/
theorem herr_e (e : Nat) {z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3))) :
    R.Le (norm (F z + -(sclK L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)) z))) (R.ofQ (invSucc e)) := by
  have hN : 128 * hB.B * (2 * e + 1 + 1) ≤ 128 * hB.B * (2 * e + 1 + 1) + 1 + 1 :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  exact R.le_trans (scl_approx hB z0 L' hsub _ _ hz) (R.le_trans (R.add_le_add
    (R.ofQ_le (Q.le_trans (cRw_le _ _) (fracW_le hN))) (R.le_refl _))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double e)))))

include hB hsub in
/-- **Winding number zero ⇒ `|F| ≥ 1/(K+1)` on all of `r`.** -/
theorem wind_zero_low {r : Rct} (hF : HoloR r F F')
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
    {c E' M : Nat} (hE : 2 * (2 * (2 * c + 1) + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hlow : BdLowF r F c) (hw : Eqv (windI hF (E' + 1) hM) (c2pi * ofR (R.ofQ (mq 0)))) :
    ∃ K, ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (norm (F z)) := by
  -- the constants, fixed before the model
  obtain ⟨A, hA⟩ : ∃ A, A = mmA (2 * c + 1) (2 * hF.ωF (2 * c + 1) + 1) M := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 4 * A + 3 + (4 * c + 3) := ⟨_, rfl⟩
  -- the model
  have hκ := sclK_norm L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  have herr := fun z (hz : r.In z) => herr_e hB z0 L' hsub e (hin z hz)
  generalize hKdef : sclK L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) = κ at hκ herr
  have herr4 : ∀ z, r.In z → R.Le (norm (F z + -(κ * peval (sclP hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)) z)))
      (R.ofQ (invSucc (4 * c + 3))) := fun z hz => R.le_trans (herr z hz) (R.ofQ_le (invSucc_anti (by omega)))
  have hlen := sclP_length hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  have hlead := sclP_lead hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  generalize sclP hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) = p at hlen hlead herr herr4
  -- Rouché against the model
  have hbd : ∀ z, r.In z → R.Le (R.ofQ (invSucc c)) (norm (F z)) →
      R.Le (norm (F z + -(κ * peval p z)) + R.ofQ (invSucc (2 * c + 1))) (norm (κ * peval p z)) := fun z hz hl => by
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * c + 3))) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (herr4 z hz) (R.le_refl _)) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)
      (R.ofQ_eqv (eps_alg c)))) ?_
    exact R.le_trans hl (R.le_trans (norm_split_w _ _) (R.add_le_add (R.le_refl _) (herr4 z hz)))
  have hR : BdRou r F (fun z => κ * peval p z) (2 * c + 1) := fun t =>
    ⟨hbd _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (hlow t).1,
     hbd _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (hlow t).2.1,
     hbd _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (hlow t).2.2.1,
     hbd _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩
  have hlowG : BdLowF r (fun z => κ * peval p z) (2 * c + 1) := fun t =>
    ⟨R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.2.1,
     R.le_trans (R.le_of_eqv_of_le (zero_add_q _) (R.add_le_add (norm_nonneg _) (R.le_refl _))) (hR t).2.2.2⟩
  have e1 := rouche hF ((polyHolo p hM).smul _ hκ) hE hM hM1 hR
  have e2 := windI_smul (polyHolo p hM) hκ hE hM hlowG
  have hlowp := bdlow_of_smul hκ hlowG
  have e3 := poly_count hM hM1 hlen hlead hlowp hE
  -- no root inside
  have h0 : (poly_wind_lb hM hM1 hlen hlead hlowp).1.1.length = 0 := by
    have hx := eqv_trans (eqv_symm hw) (eqv_trans e1 (eqv_trans e2 e3))
    have hn : R.Le (norm (c2pi * ofR (R.ofQ (ofInt ((0 : Nat) : Int))) +
        -(c2pi * ofR (R.ofQ (ofInt (((poly_wind_lb hM hM1 hlen hlead hlowp).1.1.length : Nat) : Int)))))) (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects hx (eqv_refl _)) (sub_self_zero _))))
        (R.ofQ_le (by unfold Q.Le; decide))
    have := int_close hn
    omega
  -- every root is outside, at positive distance
  have hs := (poly_wind_lb hM hM1 hlen hlead hlowp).2
  have hout : ∀ w, w ∈ (pfactor _ p hlen hlead).1 → ∃ k, ∀ z, r.In z → R.Le (R.ofQ (invSucc k)) (normSq (z + -w)) :=
    fun w hw => by
      rcases wcount_cover hM hM1 _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlowp) w hw with h1 | h2
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp (List.length_pos_of_mem h1))
      · exact out_low (lb_far hM hlen hlead hlowp w hw) (hs.2.2.1 w h2).1
  obtain ⟨K0, hK0⟩ := out_low_list _ hout
  obtain ⟨kk, hkk⟩ := normSq_sclK L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)
  rw [hKdef] at hkk
  obtain ⟨kI, hkI⟩ := pscale_low hkk (pfactor _ p hlen hlead).2.2 hK0
  -- the minimum modulus at the window centres
  have hbdP : BdLowF r (peval (pscale κ p)) (2 * c + 1) := fun t =>
    ⟨R.le_of_le_of_eqv (hlowG t).1 (norm_respects (eqv_symm (peval_pscale κ p _))),
     R.le_of_le_of_eqv (hlowG t).2.1 (norm_respects (eqv_symm (peval_pscale κ p _))),
     R.le_of_le_of_eqv (hlowG t).2.2.1 (norm_respects (eqv_symm (peval_pscale κ p _))),
     R.le_of_le_of_eqv (hlowG t).2.2.2 (norm_respects (eqv_symm (peval_pscale κ p _)))⟩
  have hlo' : ∀ z, r.In z → R.Le (R.ofQ (invSucc (kI + (2 * c + 1)))) (norm (peval (pscale κ p) z)) := fun z hz =>
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hkI z hz)
  have hP : ∀ z, r.In z → R.Le (norm (F z + -peval (pscale κ p) z)) (R.ofQ (invSucc (4 * A + 3))) := fun z hz =>
    R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects (peval_pscale κ p z)))))
      (R.le_trans (herr z hz) (R.ofQ_le (invSucc_anti (by omega))))
  refine ⟨_, low_of_centres hF hM hlow hP fun px py hpx hpy h1 h2 h3 h4 => ?_⟩
  rw [hA]
  exact poly_minmod hM hM1 (Nat.le_add_left _ _) hlo' hbdP hpx hpy h1 h2 h3 h4

end Main

end Cx

end TDLean.Constructive
