/-
  TDLean.Constructive.CxShiftK4 -- **`∫_{Im z = 1} e^{imz} z^{−4} dx`: the two sign cases** (Move 7, stage 2; W823).

  With `φ_m(z) = e^{imz}K(z)⁴` (`K = 1/z` off a box of side `1/2` around `0`, `E₀ = 1`) and
  `V_m = 2πi·(im)³/6` (`Cx.k4V`, the residue of `Cx.resid4`):
  * **`Cx.k4_shift`**: for `y₁ ≤ −1`, `y₂ ≥ 1`: `∫ φ_m(u + iy₂) du − ∫ φ_m(u + iy₁) du = −V_m` (`Cx.shift_gen` with the
    residue rectangle and the vertical sides `≤ C/(N+1)`);
  * `Cx.k4_far`: on the line `Im z = y`, `|y| = Y'+1`, with `−m·y ≤ 0` (the exponential decays):
    `‖∫ φ_m(u+iy) du‖ ≤ 6144·e^0/(Y'+1)`;
  * **`Cx.J_pos`**: `m ≥ 0 ⇒ ∫ φ_m(u + i) du = 0` (shift up to `+i∞`);
  * **`Cx.J_neg`**: `m ≤ 0 ⇒ ∫ φ_m(u + i) du = −V_m` (shift down to `−i∞` across the pole).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxShiftGen
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


/-- **The residue value** `V_m = 2πi (im)³/6`. -/
abbrev k4V (m : R) : Cx := c2pi * (cIm m * cIm m * cIm m * rsS3c 0)

theorem phi_resp {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {a b : Cx} (h : Eqv a b) :
    Eqv (PhiK4 1 m a) (PhiK4 1 m b) :=
  mul_respects ((phiEnt m hm).eF h) (mul_respects (mul_respects (mul_respects (kern_respects 0 0 _ h)
    (kern_respects 0 0 _ h)) (kern_respects 0 0 _ h)) (kern_respects 0 0 _ h))

theorem in_lkD {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) : lkD (rxBB M) z := by
  have hb := rxin_box hM hz
  have e1 : R.Eqv (R.abs (z.re + -R.ofQ 0)) (R.abs z.re) :=
    R.abs_respects (RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)
  have e2 : R.Eqv (R.abs (z.im + -R.ofQ 0)) (R.abs z.im) :=
    R.abs_respects (RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)
  have h1 : R.Le (R.abs z.re) (R.ofQ (mq M)) := rxabs_bd hz.1.1 hz.1.2 hM.x1 hM.x2
  have h2 : R.Le (R.abs z.im) (R.ofQ (mq M)) := rxabs_bd hz.2.1 hz.2.2 hM.y1 hM.y2
  exact ⟨R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv (mq_add M M)) (R.ofQ_le (mq_le_of (Nat.le_succ _)))), hb⟩
where
  rxabs_bd {x : R} {a b : Q} {M : Nat} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b))
      (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) : R.Le (R.abs x) (R.ofQ (mq M)) :=
    R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (Q.le_trans (le_abs_self _) hb)))
      (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const a)) (e2 := .const (-a))
        fun v => by qrc)) (R.ofQ_le (Q.le_trans (Q.le_trans (le_abs_self _) (Q.le_of_eqv (Q.abs_neg a))) ha))))

theorem qmul1 (a : Q) : Q.Eqv (a * 1) a := by
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

section
variable {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm)))
  {y1 y2 : Q} (hy : Q.Lt y1 y2) {Bb : Nat} (hb1 : Q.Le (Q.abs y1) (mq Bb)) (hb2 : Q.Le (Q.abs y2) (mq Bb))

include hm hb1 hb2 in
theorem k4R_ucs (N : Nat) : UCS (sgR N hy).In (PhiK4 1 m) (phi_ucs 1 hm (rxBB (N + 1 + Bb))).1 :=
  (phi_ucs 1 hm (rxBB (N + 1 + Bb))).2.mono fun _ hz => in_lkD (sgR_bd N hy hb1 hb2) hz

theorem qlt_half_neg {y : Q} (h : Q.Le y (-mq 1)) : Q.Lt y (0 + -invSucc 1) :=
  Q.lt_of_le_of_lt h (by unfold Q.Lt; decide)

theorem qlt_half_pos {y : Q} (h : Q.Le (mq 1) y) : Q.Lt (0 + invSucc 1) y :=
  Q.lt_of_lt_of_le (by unfold Q.Lt; decide) h

include hm hb1 hb2 in
/-- **`∮ φ_m = V_m`** on the rectangles. -/
theorem k4R_rint (N : Nat) (hy1 : Q.Le y1 (-mq 1)) (hy2 : Q.Le (mq 1) y2) :
    Eqv (rint (PhiK4 1 m) (sgR N hy) (k4R_ucs hm hy hb1 hb2 N) (sgR_bd N hy hb1 hb2)) (k4V m) := by
  have hM := sgR_bd N hy hb1 hb2
  have pt : ∀ z, Eqv (PhiK4 1 m z) (exp (cIm m * z) * (rxKK 1 z * rxKK 1 z * rxKK 1 z * rxKK 1 z)) := fun z =>
    mul_respects (eqv_symm (eqv_trans (exp_respects (CE.eqv [cIm m, z] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) (fun v => by cering) (fun v => by cering)))
      (exp_eqv_expS _))) (eqv_refl _)
  have hU' := rxucs_congr (k4R_ucs hm hy hb1 hb2 N) pt
  refine eqv_trans (rint_congr _ hU' hM hM fun z _ => pt z) ?_
  have hx1 : Q.Lt (sgR N hy).x1 (0 + -invSucc 1) :=
    qlt_half_neg (show Q.Le (-mq (N + 1)) (-mq 1) from Q.neg_le_neg' (mq_le_of (Nat.succ_le_succ (Nat.zero_le N))))
  have hx2 : Q.Lt (0 + invSucc 1) (sgR N hy).x2 := qlt_half_pos (mq_le_of (Nat.succ_le_succ (Nat.zero_le N)))
  exact resid4 hM (Nat.le_add_right_of_le (Nat.succ_le_succ (Nat.zero_le N))) hx1 hx2 (qlt_half_neg hy1)
    (qlt_half_pos hy2) (cIm m) (norm_cIm hm) hU'

/-- The constant of the vertical sides. -/
abbrev k4C (Bm Bb : Nat) : Nat := 2 * eB (Bm * Bb) * 256

include hm hy hb1 hb2 in
/-- **A vertical side point**: `‖φ_m(x + it)‖ ≤ C/(N+1)` for `|x| ≥ N+1`, `t ∈ [y₁, y₂]`. -/
theorem k4_vside (N : Nat) {x : Q} (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (norm (PhiK4 1 m (vp x y1 y2 t))) (R.ofQ (mq (k4C Bm Bb) * invSucc N)) := by
  have him : R.Le (R.abs (vp x y1 y2 t).im) (R.ofQ (mq Bb)) := by
    show R.Le (R.abs (R.clampQ y1 y2 t)) _
    exact in_lkD.rxabs_bd (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt hy) t) hb1 hb2
  have hre : R.Le (R.ofQ (mq (N + 1))) (R.abs (vp x y1 y2 t).re) := by
    show R.Le _ (R.abs (R.ofQ x))
    exact R.le_trans (R.ofQ_le hx) (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv x)))
  have hfar : Far 0 0 1 (vp x y1 y2 t) := Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1)
    (mq_le_of (Nat.succ_le_succ (Nat.zero_le N))))) (R.le_trans hre (R.le_of_eqv (R.abs_respects
      (RE.eqv [(vp x y1 y2 t).re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)))))
  have hz : R.Le (R.ofQ (mq (N + 1) * invSucc 1)) (norm (vp x y1 y2 t)) :=
    R.le_trans (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one 1))
      (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))))
      (R.le_trans hre (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (vp x y1 y2 t).re] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _))))
  have hK := kern_inv_bd (kmul_far hfar) hz
  have hb0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc N) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have h4 := k4_le hb0 hK
  have hE := eIm_bd hm him
  refine R.le_trans (qbd_mul (ofInt_nonneg _) hE h4) (R.ofQ_le ?_)
  have hi := invSucc_nonneg N
  have hi1 := invSucc_le_one N
  have e : Q.Eqv (mq (2 * eB (Bm * Bb)) * (mq (2 * (1 + 1)) * invSucc N * (mq (2 * (1 + 1)) * invSucc N) *
      (mq (2 * (1 + 1)) * invSucc N) * (mq (2 * (1 + 1)) * invSucc N)))
      (mq (k4C Bm Bb) * (invSucc N * (invSucc N * (invSucc N * invSucc N)))) := by
    unfold k4C; generalize eB (Bm * Bb) = E; generalize invSucc N = i
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  refine Q.le_trans (Q.le_of_eqv e) (Q.mul_le_mul_left' (ofInt_nonneg _) ?_)
  have h2 : Q.Le (invSucc N * (invSucc N * invSucc N)) 1 :=
    Q.le_trans (Q.mul_le_mul_left' hi (Q.le_trans (Q.mul_le_mul_left' hi hi1) (Q.le_of_eqv (qmul1 _) |> fun h =>
      Q.le_trans h hi1))) (Q.le_trans (Q.le_of_eqv (qmul1 _)) hi1)
  exact Q.le_trans (Q.mul_le_mul_left' hi h2) (Q.le_of_eqv (qmul1 _))

include hm hy hb1 hb2 in
/-- **The shift across the pole**: `J(y₂) − J(y₁) = −V_m` for `y₁ ≤ −1 < 1 ≤ y₂`. -/
theorem k4_shift (hy1 : Q.Le y1 (-mq 1)) (hy2 : Q.Le (mq 1) y2)
    {ωT ωB : Nat → Nat → Nat} {KT KB : Nat} (hUT : LocUC (lineK4 1 m y2) ωT) (hDT : TDecay (lineK4 1 m y2) KT)
    (hUB : LocUC (lineK4 1 m y1) ωB) (hDB : TDecay (lineK4 1 m y1) KB) :
    Eqv (LInt (lineK4 1 m y2) hUT hDT + -LInt (lineK4 1 m y1) hUB hDB) (-k4V m) :=
  shift_gen (fun h => phi_resp hm h) hy hb1 hb2 (fun N => k4R_ucs hm hy hb1 hb2 N)
    (fun N => k4R_rint hm hy hb1 hb2 N hy1 hy2) hUT hDT hUB hDB
    (fun N t => k4_vside hm hy hb1 hb2 N (mq_abs_ge N) t) (fun N t => k4_vside hm hy hb1 hb2 N (negmq_abs_ge N) t)
where
  mq_abs_ge (N : Nat) : Q.Le (mq (N + 1)) (Q.abs (mq (N + 1))) := le_abs_self _
  negmq_abs_ge (N : Nat) : Q.Le (mq (N + 1)) (Q.abs (-mq (N + 1))) :=
    Q.le_trans (le_abs_self _) (Q.le_of_eqv (Q.eqv_symm (Q.abs_neg _)))

end

/-! ## Far lines and the two sign cases -/

theorem expo_le2 {m : R} {y : Q} (hre : R.Le (-(m * R.ofQ y)) (R.ofQ 0)) (u : R) :
    R.Le (norm (eIm m ⟨u, R.ofQ y⟩)) (R.ofQ (mq 2)) := by
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (exp_eqv_expS _)))) (R.le_trans (norm_exp_le2 _) ?_)
  have h1 : R.Le (R.exp (cIm m * ⟨u, R.ofQ y⟩ + ofR (R.ofQ 0)).re) (R.ofQ 1) :=
    R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv (re_cIm m _)) hre)) (R.le_of_eqv R.exp_zero)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h1) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide

theorem k_far_bd {y : Q} {u : R} {n : Nat} (hfar : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y)))
    (hz : R.Le (R.ofQ (mq (n + 1))) (norm (⟨u, R.ofQ y⟩ : Cx))) :
    R.Le (norm (rxKK 1 ⟨u, R.ofQ y⟩)) (R.ofQ (mq (2 * (1 + 1)) * invSucc n)) :=
  kern_inv_bd (kmul_far (line_far hfar u)) (R.le_trans (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _)
    (invSucc_le_one 1)) (Q.le_of_eqv (qmul1 _)))) hz)

theorem k4mix_le {K : Cx} {a b : Q} (ha0 : Q.Le 0 a) (hb0 : Q.Le 0 b) (hKa : R.Le (norm K) (R.ofQ a))
    (hKb : R.Le (norm K) (R.ofQ b)) : R.Le (norm (K * K * K * K)) (R.ofQ (a * a * b * b)) :=
  qbd_mul (Q.mul_nonneg (Q.mul_nonneg ha0 ha0) hb0) (qbd_mul (Q.mul_nonneg ha0 ha0) (qbd_mul ha0 hKa hKa) hKb) hKb

section Far
variable {m : R} {y : Q} {Y' : Nat} (hre : R.Le (-(m * R.ofQ y)) (R.ofQ 0))
  (hlo : R.Le (R.ofQ (mq (Y' + 1))) (R.abs (R.ofQ y)))

include hlo in
theorem far_hfar : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y)) :=
  R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1) (mq_le_of (Nat.succ_le_succ (Nat.zero_le Y'))))) hlo

include hlo in
theorem far_hzim (u : R) : R.Le (R.ofQ (mq (Y' + 1))) (norm (⟨u, R.ofQ y⟩ : Cx)) :=
  R.le_trans hlo (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ y)] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qrc)) (R.add_le_add (R.abs_nonneg u) (R.le_refl _)))

include hre hlo in
theorem far_pt_tail (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (0 + 1 + i))) (R.abs u)) :
    R.Le (norm (lineK4 1 m y u)) (R.ofQ (mq 512 * invSucc Y') * r2 i) := by
  have hzi : R.Le (R.ofQ (mq (i + 1))) (norm (⟨u, R.ofQ y⟩ : Cx)) :=
    R.le_trans (R.ofQ_le (mq_le_of (by omega))) (R.le_trans hu (R.le_trans (R.le_of_eqv (RE.eqv [R.abs u]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _))))
  have ha0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc i) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hb0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc Y') := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have h4 := k4mix_le ha0 hb0 (k_far_bd (far_hfar hlo) hzi) (k_far_bd (far_hfar hlo) (far_hzim hlo u))
  refine R.le_trans (qbd_mul (ofInt_nonneg _) (expo_le2 hre u) h4) (R.le_trans (R.ofQ_le ?_)
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl (R.ofQ (mq 512 * invSucc Y'))) (r2_eqv i))
      (R.eqv_symm (ofQ_mul2 (mq 512 * invSucc Y') (invSucc i * invSucc i)))))))
  have hiY := invSucc_nonneg Y'
  have e : Q.Eqv (mq 2 * (mq (2 * (1 + 1)) * invSucc i * (mq (2 * (1 + 1)) * invSucc i) *
      (mq (2 * (1 + 1)) * invSucc Y') * (mq (2 * (1 + 1)) * invSucc Y')))
      (mq 512 * invSucc Y' * (invSucc i * invSucc i) * invSucc Y') := by
    generalize invSucc i = a; generalize invSucc Y' = b
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  exact Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) hiY)
    (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) (invSucc_le_one Y')) (Q.le_of_eqv (qmul1 _)))

include hre hlo in
theorem far_pt_mid (u : R) : R.Le (norm (lineK4 1 m y u)) (R.ofQ (mq 512 * invSucc Y')) := by
  have hb0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc Y') := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have h4 := k4mix_le hb0 hb0 (k_far_bd (far_hfar hlo) (far_hzim hlo u)) (k_far_bd (far_hfar hlo) (far_hzim hlo u))
  refine R.le_trans (qbd_mul (ofInt_nonneg _) (expo_le2 hre u) h4) (R.ofQ_le ?_)
  have hiY := invSucc_nonneg Y'
  have hiY1 := invSucc_le_one Y'
  have e : Q.Eqv (mq 2 * (mq (2 * (1 + 1)) * invSucc Y' * (mq (2 * (1 + 1)) * invSucc Y') *
      (mq (2 * (1 + 1)) * invSucc Y') * (mq (2 * (1 + 1)) * invSucc Y')))
      (mq 512 * invSucc Y' * (invSucc Y' * (invSucc Y' * invSucc Y'))) := by
    generalize invSucc Y' = b; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  have h2 : Q.Le (invSucc Y' * (invSucc Y' * invSucc Y')) 1 :=
    Q.le_trans (Q.mul_le_mul_left' hiY (Q.le_trans (Q.mul_le_mul_left' hiY hiY1) (Q.le_trans (Q.le_of_eqv (qmul1 _))
      hiY1))) (Q.le_trans (Q.le_of_eqv (qmul1 _)) hiY1)
  exact Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) hiY) h2)
    (Q.le_of_eqv (qmul1 _)))

theorem far_sum_eqv (b : Q) : R.Eqv ((R.ofQ (mq 2) * R.ofQ (mq 512 * b)) * R.ofQ (mq (0 + 2)) +
    (R.ofQ (mq 2) * R.ofQ (mq 512 * b)) * R.ofQ (mq (0 + 2)) +
    (R.ofQ (mq 512 * b) * R.ofQ (mq (1 + 1)) + R.ofQ (mq 512 * b) * R.ofQ (mq (1 + 1)))) (R.ofQ (mq 6144 * b)) :=
  RE.eqv [] (e1 := .add (.add (.mul (.mul (.const (mq 2)) (.const (mq 512 * b))) (.const (mq (0 + 2))))
      (.mul (.mul (.const (mq 2)) (.const (mq 512 * b))) (.const (mq (0 + 2)))))
      (.add (.mul (.const (mq 512 * b)) (.const (mq (1 + 1)))) (.mul (.const (mq 512 * b)) (.const (mq (1 + 1))))))
    (e2 := .const (mq 6144 * b)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

include hre hlo in
/-- **A far line**: `‖∫ φ_m(u + iy) du‖ ≤ 6144/(Y'+1)` for `|y| ≥ Y'+1` when the exponential does not grow. -/
theorem k4_far {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineK4 1 m y) ω) (hD : TDecay (lineK4 1 m y) K) :
    R.Le (norm (LInt (lineK4 1 m y) hU hD)) (R.ofQ (mq 6144 * invSucc Y')) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 512 * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have tail := LInt_tail hU hD 0 hc fun i u hu => far_pt_tail hre hlo i u hu
  have mid := intI_bound_R (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) hc fun u _ => far_pt_mid hre hlo u
  have hab : Q.Le (Q.abs (mq (0 + 1) - -mq (0 + 1))) (mq (1 + 1)) := qabs_sub_le (negmq_abs_le 1) (mq_abs_le 1)
  have mid2 := R.le_trans mid (R.add_le_add (R.mul_le_mul_left' hc (R.ofQ_le hab)) (R.mul_le_mul_left' hc (R.ofQ_le hab)))
  generalize LInt (lineK4 1 m y) hU hD = L at tail ⊢
  generalize intI (lineK4 1 m y) (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) = I at tail mid2
  have e : Eqv L ((L + -I) + I) := CE.eqv [L, I] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add tail mid2)
    (R.le_of_eqv (far_sum_eqv _))))

end Far

theorem absQ_ge_pos (a : Nat) : R.Le (R.ofQ (mq a)) (R.abs (R.ofQ (mq a))) := R.le_abs_self' _

theorem absQ_ge_neg (a : Nat) : R.Le (R.ofQ (mq a)) (R.abs (R.ofQ (-mq a))) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq a)) (e2 := .neg (.const (-mq a))) fun v => by qrc))
    (R.neg_le_abs _)

theorem far_of_ge {q : Q} {a : Nat} (h : R.Le (R.ofQ (mq (a + 1))) (R.abs (R.ofQ q))) :
    R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ q)) :=
  R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1) (mq_le_of (Nat.succ_le_succ (Nat.zero_le a))))) h

theorem lk_alg (A B V : Cx) (h : Eqv (A + -B) (-V)) : Eqv (A + -(-V)) B :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm h)))
    (CE.eqv [A, B] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering))

theorem line_alg2 (A A' B B' V : Cx) (h1 : Eqv (A + -B) (-V)) (h2 : Eqv (A' + -B') (-V)) (hB : Eqv B B') :
    Eqv (A + -A') (ofR (R.ofQ 0)) := by
  have e : Eqv (A + -A') ((A + -B) + -(A' + -B') + (B + -B')) :=
    CE.eqv [A, A', B, B'] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 3)))))
        (.add (.var 2) (.neg (.var 3)))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans e (eqv_trans (add_respects (add_respects h1 (neg_respects h2))
    (eqv_trans (add_respects hB (eqv_refl _)) (add_neg _))) ?_)
  exact CE.eqv [V] (e1 := .add (.add (.neg (.var 0)) (.neg (.neg (.var 0)))) (.const 0)) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-- **`m ≥ 0`: `∫ φ_m(u + i) du = 0`.** -/
theorem J_pos {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (hm0 : R.Le (R.ofQ 0) m)
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineK4 1 m (mq 1)) ω) (hD : TDecay (lineK4 1 m (mq 1)) K) :
    Eqv (LInt (lineK4 1 m (mq 1)) hU hD) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 6144) fun k => ?_)
  have hyA : Q.Lt (-mq 1) (mq (k + 1)) := Q.lt_of_lt_of_le (negmq_lt_mq 0) (mq_le_of (Nat.succ_le_succ (Nat.zero_le k)))
  have b1 : Q.Le (Q.abs (-mq 1)) (mq (k + 1)) := Q.le_trans (negmq_abs_le 1) (mq_le_of (Nat.succ_le_succ (Nat.zero_le k)))
  have b2 : Q.Le (Q.abs (mq (k + 1))) (mq (k + 1)) := mq_abs_le _
  have Y1 : R.Le (R.abs (R.ofQ (-mq 1))) (R.ofQ (mq (k + 1))) := R.abs_ofQ_le b1
  have Y2 : R.Le (R.abs (R.ofQ (mq (k + 1)))) (R.ofQ (mq (k + 1))) := R.abs_ofQ_le b2
  have F1 := far_of_ge (absQ_ge_neg (0 + 1))
  have F2 := far_of_ge (absQ_ge_pos (k + 1))
  have sA := k4_shift hm hyA b1 b2 (Q.le_refl _) (mq_le_of (Nat.succ_le_succ (Nat.zero_le k)))
    (lineK4_loc 1 hm Y2).2 (lineK4_tdecay hm F2 Y2) (lineK4_loc 1 hm Y1).2 (lineK4_tdecay hm F1 Y1)
  have hyB : Q.Lt (-mq 1) (mq 1) := negmq_lt_mq 0
  have c1 : Q.Le (Q.abs (-mq 1)) (mq 1) := negmq_abs_le 1
  have c2 : Q.Le (Q.abs (mq 1)) (mq 1) := mq_abs_le 1
  have Z1 : R.Le (R.abs (R.ofQ (-mq 1))) (R.ofQ (mq 1)) := R.abs_ofQ_le c1
  have sB := k4_shift hm hyB c1 c2 (Q.le_refl _) (Q.le_refl _) hU hD (lineK4_loc 1 hm Z1).2 (lineK4_tdecay hm F1 Z1)
  have cB := LInt_congr (lineK4_loc 1 hm Z1).2 (lineK4_tdecay hm F1 Z1) (lineK4_loc 1 hm Y1).2
    (lineK4_tdecay hm F1 Y1) fun _ => eqv_refl _
  have e := line_alg2 _ _ _ _ _ sB sA cB
  have hre : R.Le (-(m * R.ofQ (mq (k + 1)))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg hm0 (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))
  have far := k4_far (Y' := k) hre (absQ_ge_pos (k + 1)) (lineK4_loc 1 hm Y2).2 (lineK4_tdecay hm F2 Y2)
  have e2 : Eqv (LInt (lineK4 1 m (mq 1)) hU hD + -ofR (R.ofQ 0))
      ((LInt (lineK4 1 m (mq 1)) hU hD + -LInt (lineK4 1 m (mq (k + 1))) (lineK4_loc 1 hm Y2).2 (lineK4_tdecay hm F2 Y2)) +
        LInt (lineK4 1 m (mq (k + 1))) (lineK4_loc 1 hm Y2).2 (lineK4_tdecay hm F2 Y2)) :=
    CE.eqv [LInt (lineK4 1 m (mq 1)) hU hD, LInt (lineK4 1 m (mq (k + 1))) (lineK4_loc 1 hm Y2).2 (lineK4_tdecay hm F2 Y2)]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e2)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv (norm_zero_eqv e)) far) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const 0) (.const (mq 6144 * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((6144 : Nat) : Int) * invSucc k))) fun v => by qrc

/-- **`m ≤ 0`: `∫ φ_m(u + i) du = −V_m`.** -/
theorem J_neg {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (hm0 : R.Le m (R.ofQ 0))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineK4 1 m (mq 1)) ω) (hD : TDecay (lineK4 1 m (mq 1)) K) :
    Eqv (LInt (lineK4 1 m (mq 1)) hU hD) (-k4V m) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 6144) fun k => ?_)
  have hyA : Q.Lt (-mq (k + 1)) (mq 1) :=
    Q.lt_of_le_of_lt (Q.neg_le_neg' (mq_le_of (Nat.succ_le_succ (Nat.zero_le k)))) (negmq_lt_mq 0)
  have b1 : Q.Le (Q.abs (-mq (k + 1))) (mq (k + 1)) := negmq_abs_le _
  have b2 : Q.Le (Q.abs (mq 1)) (mq (k + 1)) := Q.le_trans (mq_abs_le 1) (mq_le_of (Nat.succ_le_succ (Nat.zero_le k)))
  have Y1 : R.Le (R.abs (R.ofQ (-mq (k + 1)))) (R.ofQ (mq (k + 1))) := R.abs_ofQ_le b1
  have F1 := far_of_ge (absQ_ge_neg (k + 1))
  have sA := k4_shift hm hyA b1 b2 (Q.neg_le_neg' (mq_le_of (Nat.succ_le_succ (Nat.zero_le k)))) (Q.le_refl _)
    hU hD (lineK4_loc 1 hm Y1).2 (lineK4_tdecay hm F1 Y1)
  have hre : R.Le (-(m * R.ofQ (-mq (k + 1)))) (R.ofQ 0) := by
    have p : R.Le (R.ofQ 0) (-m * R.ofQ (mq (k + 1))) :=
      R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide))
        (R.neg_le_neg hm0)) (R.ofQ_le (ofInt_nonneg _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [m] (e1 := .neg (.mul (.var 0) (.const (-mq (k + 1)))))
      (e2 := .neg (.mul (.neg (.var 0)) (.const (mq (k + 1))))) fun v => by qrc)) (R.le_trans (R.neg_le_neg p)
        (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
  have far := k4_far (Y' := k) hre (absQ_ge_neg (k + 1)) (lineK4_loc 1 hm Y1).2 (lineK4_tdecay hm F1 Y1)
  refine R.le_trans (R.le_of_eqv (norm_respects (lk_alg _ _ _ sA))) (R.le_trans far (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (mq 6144 * invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((6144 : Nat) : Int) * invSucc k))) fun v => by qrcN

end Cx

end TDLean.Constructive
