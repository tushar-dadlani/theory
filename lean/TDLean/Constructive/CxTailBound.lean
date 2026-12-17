/-
  TDLean.Constructive.CxTailBound -- **the bound of one step**: `‖T_m(s)‖ ≤ 24 (m+1)^{−σ}`,
  uniformly in `s` with `Re s ≥ 0`.

  * `|∫ₚ^q f| ≤ C |q − p|` for a real bound `C` (`R.integral_abs_le_R`, `Cx.intI_bound_R`).
  * A function with a bounded derivative along `[−1, 1]` is uniformly continuous
    (`Cx.uc_of_hasDerivR`), so the step integrand is (`Cx.tint_uc`).
  * The integral over `[0, 1]` only sees `u ∈ [n, n+1]`; there `|θ(n) − u| ≤ 6n` and
    `‖u^{−s−1}‖ ≤ 2 n^{−σ−1}`, so **`‖T_m(s)‖ ≤ 24 n^{−σ}`** (`Cx.tcl_bound`), with no factor
    growing in `σ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTailTerm
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.theta_nonneg : ∀ N, R.Le (R.ofQ 0) (R.theta N)
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
      (R.add_le_add (R.theta_nonneg N) (R.theta_term_nonneg N))

theorem Q.steps_eqv (N : Nat) (p q : Q) :
    Q.Eqv (ofInt ((N + 1 : Nat) : Int) * Q.abs (R.step p q N)) (Q.abs (q - p)) := by
  have e : Q.Eqv (Q.abs (R.step p q N)) (Q.abs (q - p) * invSucc N) :=
    Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (abs_invSucc N))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) e) ?_
  generalize Q.abs (q - p) = A
  unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`|∫ₚ^q f| ≤ C |q − p|`** for `|f| ≤ C`, `C` real. -/
theorem R.integral_abs_le_R {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {C : R}
    (_hC : R.Le (R.ofQ 0) C)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (f y)) C) {p q : Q}
    (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    R.Le (R.abs (R.integral hf hp hq)) (C * R.ofQ (Q.abs (q - p))) :=
  R.le_of_le_add_small (c := 1) fun i => by
    have sp := R.integral_spec hf hp hq (ceilQ (Q.abs (q - p)) * (i + 1))
      (ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1))
      (mesh_le p q (Nat.le_succ _))
    generalize ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N
      at sp
    have hRS : R.Le (R.abs (R.RS f p q N)) (C * R.ofQ (Q.abs (q - p))) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le
        (c := fun _ => C * R.ofQ (Q.abs (R.step p q N))) fun i hi => ?_)
        (R.le_of_eqv (R.eqv_trans (R.sumR_const_mul C _ N) (R.mul_respects (R.eqv_refl _)
          (R.ofQ_eqv (Q.steps_eqv N p q))))))
      exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.mul_le_mul_nonneg
        (hB _ (R.abs_ofQ_le (pt_le hp hq (by omega)))) (R.abs_nonneg _))
    have hc' : Q.Le (Q.abs (q - p)) (ofInt ((ceilQ (Q.abs (q - p)) : Nat) : Int)) := Q.le_ceil _
    have t : Q.Le (invSucc (ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) hc') (Q.le_trans (Q.le_of_eqv
        (Q.mul_comm _ _)) (ofInt_mul_invSucc_le (Nat.le_succ _)))
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [I, S] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans sp (R.ofQ_le t))
        hRS) (R.le_of_eqv ?_)))
    exact RE.eqv [C * R.ofQ (Q.abs (q - p))] (e1 := .add (.const (invSucc i)) (.var 0))
      (e2 := .add (.var 0) (.const (ofInt ((1 : Nat) : Int) * invSucc i))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
          invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

namespace Cx

/-- **`‖∫ₐᵇ g‖ ≤ 2C|b − a|`** for `‖g‖ ≤ C`, `C` real. -/
theorem intI_bound_R {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (g y)) C) :
    R.Le (norm (intI g hg ha hb)) (C * R.ofQ (Q.abs (b - a)) + C * R.ofQ (Q.abs (b - a))) :=
  R.add_le_add (R.integral_abs_le_R (reUCI hg) hC (fun y hy => R.le_trans (abs_re_le _) (hB y hy))
    ha hb) (R.integral_abs_le_R (imUCI hg) hC (fun y hy => R.le_trans (abs_im_le _) (hB y hy))
    ha hb)

/-- **A bounded derivative along `[−1, 1]` gives uniform continuity.** -/
theorem uc_of_hasDerivR {G g : R → Cx} {ω : Nat → Nat} {B : Nat} (hG : HasDerivR G g ω)
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y))
    (hb : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (g t)) (R.ofQ (mq B))) :
    UCI G 1 (fun k => ω 0 + (B + 1) * (k + 1)) := by
  intro k x y hx hy hxy
  have hd : R.Le (R.abs (y + -x)) (R.ofQ (invSucc (ω 0 + (B + 1) * (k + 1)))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
      (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
      fun v => by qring)) (R.abs_neg_eqv _))) hxy
  have h1 : R.Le (R.abs (y + -x)) (R.ofQ (mq 1)) :=
    R.le_trans hd (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  have d := hG 0 x (y + -x) hx h1 (R.le_trans hd (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have dl : R.Le (norm (G (x + (y + -x)) + -G x)) (R.ofQ (mq (B + 1)) * R.abs (y + -x)) :=
    R.le_trans (diff_le_of_rem (hb x hx) (R.le_trans d (R.mul_le_mul_left'
      (R.ofQ_le (invSucc_nonneg 0)) (R.le_of_eqv (R.eqv_symm (norm_ofR (y + -x)))))))
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR _)))
  have ey : R.Eqv (x + (y + -x)) y := RE.eqv [x, y]
    (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qring
  refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_of_eqv_of_le (norm_respects (add_respects
    (hGe _ _ (R.eqv_symm ey)) (eqv_refl _))) (R.le_trans dl (R.le_trans (R.mul_le_mul_ofQ
      (ofInt_nonneg _) (R.le_trans hd (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))) ?_)))
  exact R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (B + 1))) (.const (invSucc ((B + 1) * (k + 1)))))
    (e2 := .const (ofInt ((B + 1 : Nat) : Int) * invSucc ((B + 1) * (k + 1))))
    fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

theorem norm_ofR_sub (a b : R) : R.Le (norm (ofR a + -ofR b)) (R.abs (a + -b)) := by
  change R.Le (R.abs (a + -b) + R.abs (R.ofQ 0 + -R.ofQ 0)) _
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (abs_self_sub 0))) (R.le_of_eqv
    (RE.eqv [R.abs (a + -b)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2))

theorem uc_uarg (m : Nat) : UCI (fun τ => ofR (uarg m τ)) 1 (fun k => k) :=
  fun k x y _ _ h => R.le_trans (norm_ofR_sub _ _) (R.le_trans (R.le_of_eqv (R.abs_respects
    (RE.eqv [R.clampQ (-mq 2) (mq 2) x, R.clampQ (-mq 2) (mq 2) y]
      (e1 := .add (.add (.const (mq (m + 1))) (.var 0)) (.neg (.add (.const (mq (m + 1)))
        (.var 1)))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring)))
    (R.le_trans (R.abs_clampQ_sub _ _ x y) h))

theorem thn_bd (m : Nat) : R.Le (norm (thn m)) (R.ofQ (mq (4 * (m + 1)))) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.theta_nonneg _))
    (R.chebyshev _))

theorem upow_bd (w : Cx) (m : Nat) (τ : R) :
    R.Le (norm (upow w m τ)) (R.ofQ (mq (2 * eB (gamB w m)))) :=
  norm_exp_ball (gam_bd w m τ)

/-- **The step integrand is uniformly continuous.** -/
theorem tint_uc (s : Cx) {m : Nat} (hm : 2 ≤ m) : ∃ ω, UCI (tint s m) 1 ω := by
  obtain ⟨_, h⟩ := upow_hasDerivR (s + ofR (R.ofQ 1)) hm
  have hu := uc_of_hasDerivR h (fun x y e => upow_respects _ m e) (B := 2 * eB (gamB
    (s + ofR (R.ofQ 1)) m) * cxM (s + ofR (R.ofQ 1))) fun t _ =>
      bd_mul (upow_bd _ m t) (gam'_bd _ m t)
  exact ⟨_, uc_mul (uc_add (uc_const (thn m)) (uc_neg (uc_uarg m))) hu
    (fun t _ => bd_add (thn_bd m) (bd_neg (R.le_of_eqv_of_le (norm_ofR _) (uarg_abs m t))))
    (fun t _ => upow_bd _ m t)⟩

theorem lg_ge {m : Nat} (hm : 2 ≤ m) {τ : R} (h0 : R.Le (R.ofQ 0) τ)
    (h2 : R.Le (R.abs τ) (R.ofQ (mq 2))) : R.Le (R.lnat m) (lg m τ) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat m) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq (m + 1))) (e2 := .add (.const (mq (m + 1))) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.le_trans h0 (R.le_of_eqv (R.eqv_symm (clamp2_eqv h2))))))
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_log _ _) (R.clamp_eqv (uarg_ge hm τ)))))))

/-- `‖(n + τ)^{−w}‖ ≤ 2 n^{−Re w}` for `τ ∈ [0, 2]`, `Re w ≥ 0`. -/
theorem upow_bd_re (w : Cx) {m : Nat} (hm : 2 ≤ m) {τ : R} (h0 : R.Le (R.ofQ 0) τ)
    (h2 : R.Le (R.abs τ) (R.ofQ (mq 2))) (hw : R.Le (R.ofQ 0) w.re) :
    R.Le (norm (upow w m τ)) (R.ofQ (mq 2) * R.rpowNeg w.re m) := by
  refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.exp_mono ?_))
  change R.Le (-(w.re * lg m τ + -(w.im * R.ofQ 0))) (-(w.re * R.lnat m))
  refine R.le_trans (R.le_of_eqv (RE.eqv [w.re, w.im, lg m τ]
    (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring)) (R.neg_le_neg (R.mul_le_mul_left' hw
          (lg_ge hm h0 h2)))

theorem rpow_shift (σ : R) (m : Nat) :
    R.Eqv (R.ofQ (mq (m + 1)) * R.rpowNeg (σ + R.ofQ 1) m) (R.rpowNeg σ m) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat m)) (R.eqv_refl _)) (R.eqv_trans
    (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [σ, R.lnat m]
      (e1 := .add (.var 1) (.neg (.mul (.add (.var 0) (.const 1)) (.var 1))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc)))

/-- The step integrand with `τ` clamped to `[0, 1]`. -/
abbrev tint01 (s : Cx) (m : Nat) (τ : R) : Cx := tint s m (R.clampQ 0 1 τ)

theorem clamp01_abs (τ : R) : R.Le (R.abs (R.clampQ 0 1 τ)) (R.ofQ (mq 1)) :=
  R.abs_le_of_both (R.le_trans (R.clampQ_hi (by unfold Q.Le; decide) τ) (R.ofQ_le (by
    unfold Q.Le mq ofInt; decide))) (R.le_trans (R.neg_le_neg (R.clampQ_lo 0 1 τ))
      (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide) (R.ofQ_le (ofInt_nonneg 1))))

theorem tint_respects (s : Cx) (m : Nat) {x y : R} (h : R.Eqv x y) :
    Eqv (tint s m x) (tint s m y) :=
  mul_respects (add_respects (eqv_refl _) (neg_respects (ofR_respects' (R.add_respects
    (R.eqv_refl _) (R.clampQ_respects _ _ h))))) (upow_respects _ m h)

/-- **`‖T_m(s)‖ ≤ 24 (m+1)^{−σ}`** for `Re s ≥ 0`. -/
theorem tcl_bound (s : Cx) {m : Nat} (hm : 2 ≤ m) (a : Apart0 s)
    (b : Apart0 (s + -ofR (R.ofQ 1))) (hs0 : R.Le (R.ofQ 0) s.re) :
    R.Le (norm (tcl s m a b)) (R.ofQ (mq 24) * R.rpowNeg s.re m) := by
  obtain ⟨ω, hu⟩ := tint_uc s hm
  have hu01 : UCI (tint01 s m) 1 ω := fun k x y _ _ h =>
    hu k _ _ (clamp01_abs x) (clamp01_abs y) (R.le_trans (R.abs_clampQ_sub _ _ x y) h)
  have e1 := tint_ftc s hm a b hu
  have e2 := intI_congr_on hu hu01 q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide)
    fun q h0 h1 => tint_respects s m (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h0) (R.ofQ_le h1)))
  have hR0 := R.rpow_nonneg s.re m
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 12) * R.rpowNeg s.re m) := R.ofQ_mul_nonneg
    (ofInt_nonneg _) hR0
  have hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq 1)) →
      R.Le (norm (tint01 s m y)) (R.ofQ (mq 12) * R.rpowNeg s.re m) := fun y _ => by
    have c0 := R.clampQ_lo 0 1 y
    have c2 : R.Le (R.abs (R.clampQ 0 1 y)) (R.ofQ (mq 2)) :=
      R.le_trans (clamp01_abs y) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
    have hp := upow_bd_re (s + ofR (R.ofQ 1)) hm c0 c2 (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add hs0 (R.ofQ_le (by
          unfold Q.Le; decide))))
    have hd : R.Le (norm (thn m + -ofR (uarg m (R.clampQ 0 1 y)))) (R.ofQ (mq (6 * (m + 1)))) :=
      R.le_trans (bd_add (thn_bd m) (bd_neg (R.le_of_eqv_of_le (norm_ofR _) (uarg_abs m _))))
        (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hd hp (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) ?_)
    refine R.le_of_eqv (R.eqv_trans (RE.eqv [R.rpowNeg (s.re + R.ofQ 1) m]
      (e1 := .mul (.const (mq (6 * (m + 1)))) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .mul (.const (mq 12)) (.mul (.const (mq (m + 1))) (.var 0))) fun v => by qr2)
      (R.mul_respects (R.eqv_refl _) (rpow_shift s.re m)))
  have b2 := intI_bound_R hu01 q_abs0 q_abs1 hC hB
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (eqv_symm e2) e1)))
    (R.le_trans b2 (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg s.re m]
    (e1 := .add (.mul (.mul (.const (mq 12)) (.var 0)) (.const (Q.abs (1 - 0))))
      (.mul (.mul (.const (mq 12)) (.var 0)) (.const (Q.abs (1 - 0)))))
    (e2 := .mul (.const (mq 24)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, mq, ofInt, Int.natCast_mul, show (Q.abs (1 - 0)).num = 1 from rfl,
        show (Q.abs (1 - 0)).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
