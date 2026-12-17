/-
  TDLean.Constructive.CxSideZLog -- **`log|ζ|` on the near part of a horizontal side of Turing's rectangle** (W629, Turing's
  bound TB5, part 16).

  On a horizontal side `Im w = y` of the right half (`w = s/2`), the `ζ`-part of the `log|ξ|`-integrand is
  `½ log|ζ(2t + 2iy)|²`. Over `t ∈ [¼, 17/20]` (`σ = 2t ∈ [½, 17/10]`) it is the integrand of `Cx.zeta_logint_logJ` at
  `σ = 2t`, so:
  * `∫ₐᵇ f(2t) dt = ½ ∫_{2a}^{2b} f` (`Cx.R.integral_double`, from `R.integral_scale` and `R.integral_endpoints`), with the
    uniform continuity of `f(2t)` from that of `f` (`Cx.R.ucOn_double`);
  * **`|∫_{¼}^{17/20} h| ≤ ½ · K lg(T + 8) · 6/5`** for any uniformly continuous `h` that agrees at the rational points of
    `[¼, 17/20]` with `log|ζ(2t + i·h_T)|` at the unconditional heights `h_T` of `Cx.zC_line` (`Cx.side_zlow_bd`).
  * on the far part `t ∈ [17/20, x₂]` (`σ ≥ 17/10`), `ζ` along the segment (`Cx.zfar`) is uniformly continuous
    (`Cx.zfar_uc`) with `1/(zK 7 + 1) ≤ |ζ| ≤ 7` at every height (`Cx.zfar_low` from `Cx.zC_right`, `Cx.zfar_up` from
    `Cx.zeta_norm_le`), so **`|∫_{17/20}^{x₂} h| ≤ ½ (lg 49 + lg(c₂(zK 7) + 1)) |2x₂ − 17/10|`** (`Cx.side_zfar_bd`):
    `O(x₂) = O(log T)` for `x₂ ≈ log₂ T`.
  Pitfall: never hide `lg2N (c2i (zK 7) + 1)` behind an abbreviation in a statement — the kernel then evaluates `lg2N`
  of the huge constant (deep recursion); state the bound in the exact form `Cx.logAbsU_int_bd` produces.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxScale
import TDLean.Constructive.CxZetaLogJ
import TDLean.Constructive.CxZSideInst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem qr2_nonneg : R.Le (R.ofQ 0) (R.ofQ (qr 2 0)) := R.ofQ_le (qr_nonneg 2 0)

theorem abs_qr2_mul (z : R) : R.Eqv (R.abs (R.ofQ (qr 2 0) * z)) (R.ofQ (qr 2 0) * R.abs z) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg qr2_nonneg) (R.eqv_refl _))

/-- `f(2x)` is uniformly continuous on `[−M, M]` when `f` is on `[−2M, 2M]`. -/
theorem R.ucOn_double {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f (2 * M) ω) :
    R.UCOn (fun x => f (R.ofQ (qr 2 0) * x)) M (fun k => 2 * ω k + 1) := by
  intro k x y hx hy hxy
  have h2 : ∀ z : R, R.Le (R.abs z) (R.ofQ (mq M)) → R.Le (R.abs (R.ofQ (qr 2 0) * z)) (R.ofQ (mq (2 * M))) := fun z hz =>
    R.le_trans (R.le_of_eqv (abs_qr2_mul z)) (R.le_trans (R.mul_le_mul_left' qr2_nonneg hz)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qr 2 0)) (.const (mq M))) (e2 := .const (mq (2 * M)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv qr mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)))
  refine hf k _ _ (h2 x hx) (h2 y hy) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
    (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const (qr 2 0)) (.var 1))))
    (e2 := .mul (.const (qr 2 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (abs_qr2_mul _)))
    (R.le_trans (R.mul_le_mul_left' qr2_nonneg hxy) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qr 2 0)) (.const (invSucc (2 * ω k + 1)))) (e2 := .const (invSucc (ω k)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv qr mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)))

/-- **`∫ₐᵇ f(2t) dt = ½ ∫_{2a}^{2b} f`.** -/
theorem R.integral_double {f : R → R} {M M' : Nat} {ω ω' ω2 : Nat → Nat} (hf : R.UCOn f M ω)
    (hg : R.UCOn (fun x => f (R.ofQ (qr 2 0) * x)) M' ω') (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hf2 : R.UCOn f M ω2) {a b a2 b2 : Q} (ea : Q.Eqv (qr 2 0 * a) a2) (eb : Q.Eqv (qr 2 0 * b) b2)
    (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M'))
    (ha' : Q.Le (Q.abs (qr 2 0 * a)) (mq M)) (hb' : Q.Le (Q.abs (qr 2 0 * b)) (mq M))
    (ha2 : Q.Le (Q.abs a2) (mq M)) (hb2 : Q.Le (Q.abs b2) (mq M)) :
    R.Eqv (R.integral hg ha hb) (R.ofQ (invSucc 1) * R.integral hf2 ha2 hb2) := by
  have hs := R.integral_scale (by decide) hf hg hfe ha hb ha' hb'
  have he := R.integral_endpoints hf hf2 hfe ea eb ha' hb' ha2 hb2
  generalize R.integral hg ha hb = I at hs ⊢
  refine R.eqv_trans (RE.eqv [I] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.mul (.const (qr 2 0)) (.var 0)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv qr mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring) ?_
  exact R.mul_respects (R.eqv_refl _) (R.eqv_trans hs he)

/-- `side_zlow_bd` at a chosen line `iy` with the `|ζ|` lower bound `hl` supplied, constants explicit (W685); since W735
  `K₁ = 3`, `K₀ = 24` by Poisson–Jensen and the sharp Euler–Maclaurin bound (W738; `8`, `28` in W737, `17`, `44` in W735, `41` in W736) (`Cx.zeta_logint_atPJ`; `75`, `449` by Jensen before). -/
theorem side_zlow_at {T : Nat} (hT : 24 ≤ T) {iy : Nat} (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x))) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)
          (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2))
        (R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T + 8) + 24) * Q.abs (s17 - invSucc 1))) := by
  intro h M ωh hh h1 h2 hagree
  obtain ⟨hU, hI⟩ := zeta_logint_atPJ hT hiy hl
  obtain ⟨ω2, hf2⟩ := hU 2
  obtain ⟨ω4, hf4⟩ := hU (2 * 1)
  have hfe : ∀ x y, R.Eqv x y → R.Eqv (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T) x)
      (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T) y) := fun x y e =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zsp_cdom (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x) (zsp_cdom (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) y)
      ⟨R.clampQ_respects _ _ e, R.eqv_refl _⟩)))
  have hg := R.ucOn_double hf4
  have q1 : Q.Le (Q.abs (invSucc 3)) (mq 1) := by unfold Q.Le Q.abs invSucc mq ofInt; decide
  have q2 : Q.Le (Q.abs (qr 17 19)) (mq 1) := by unfold Q.Le Q.abs qr invSucc mq ofInt; decide
  have hd := R.integral_double hf4 hg hfe hf2 (a := invSucc 3) (b := qr 17 19) (a2 := invSucc 1) (b2 := s17)
    (by unfold Q.Eqv qr mq ofInt invSucc; decide) (by unfold Q.Eqv qr mq ofInt invSucc s17; decide) q1 q2
    (by unfold Q.Le Q.abs qr mq ofInt invSucc; decide) (by unfold Q.Le Q.abs qr mq ofInt invSucc; decide)
    (by unfold Q.Le Q.abs mq ofInt invSucc; decide) (by unfold Q.Le Q.abs mq ofInt s17; decide)
  have hc : R.Eqv (R.integral hh h1 h2) (R.integral hg q1 q2) :=
    R.integral_unique (R.integral_spec hh h1 h2)
      (R.IsIntegralOn_congr_on (f := fun x => logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)
        (R.ofQ (qr 2 0) * x)) (g := h) (by unfold Q.Le qr mq ofInt invSucc; decide)
        (fun q hq1 hq2 => R.eqv_symm (hagree q hq1 hq2)) (R.integral_spec hg q1 q2))
  have hb := hI (by unfold Q.Le Q.abs mq ofInt invSucc; decide) (by unfold Q.Le Q.abs mq ofInt s17; decide) hf2
  generalize R.integral hf2 _ _ = J at hd hb
  generalize R.integral hh h1 h2 = Ih at hc
  generalize R.integral hg q1 q2 = Ig at hc hd
  refine R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans hc hd))) (R.le_trans (R.le_of_eqv (R.eqv_trans
    (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _))))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hb))

/-- **`log|ζ|` on the near part of a horizontal side is `O(log T)`**: for any uniformly continuous `h` agreeing at the
  rational points of `[¼, 17/20]` with `log|ζ(2t + i h_T)|` (the integrand of `Cx.zeta_logint_logJ` at `σ = 2t`; the constant is the Poisson–Jensen one since W735, `3 lg(T + 8) + 24` since W738).
  Also exports the lower bound `|ζ| ≥ 1/(zLB T + 1)` along the segment at that height (`Cx.zC_line`). -/
theorem side_zlow_bd : ∃ K1 K0 : Nat, ∀ (T : Nat) (hT : 24 ≤ T), ∃ iy, ∃ hiy : iy ≤ zKc T,
    (∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x))) ∧
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)
          (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2))
        (R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T + 8) + K0) * Q.abs (s17 - invSucc 1))) :=
  ⟨3, 24, fun T hT => by
    obtain ⟨iy, hiy, hl, -⟩ := zeta_logint T (le24_5 hT)
    exact ⟨iy, hiy, hl, side_zlow_at hT hiy hl⟩⟩

/-! ## The far part: `σ ≥ 17/10` -/

section Far
variable {h b : Q} {H Bb : Nat} (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (mq Bb)) (hhH : Q.Le (Q.abs h) (mq H))

/-- The segment point `σ + ih`, `σ` clamped to `[17/10, b]`. -/
abbrev zfp (h b : Q) (x : R) : Cx := hp h s17 b x

theorem zfp_re (x : R) : R.Le (R.ofQ s17) (zfp h b x).re := R.clampQ_lo _ _ x

theorem zfp_strip (x : R) : ZStrip 1 (zfp h b x) :=
  R.le_trans (R.ofQ_le (by unfold Q.Le invSucc s17; decide)) (zfp_re x)

theorem zfp_ZH (x : R) : ZHalf 7 (zfp h b x) :=
  R.le_trans (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold Q.Le invSucc s17; decide))) (zfp_re x)

theorem zfp_ZH1 (x : R) : ZHalf 1 (zfp h b x) :=
  R.le_trans (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold Q.Le invSucc s17; decide))) (zfp_re x)

include hb hbB hhH in
theorem zfp_norm (x : R) : R.Le (norm (zfp h b x)) (R.ofQ (mq (Bb + H))) := by
  have hc1 := R.clampQ_lo s17 b x
  have hc2 := R.clampQ_hi hb x
  have habs : R.Le (R.abs (R.clampQ s17 b x)) (R.ofQ (mq Bb)) :=
    R.abs_le_of_both (R.le_trans hc2 (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hbB)))
      (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by unfold Q.Le s17; decide : Q.Le 0 s17)) hc1))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; decide)) (R.ofQ_le (ofInt_nonneg _))))
  exact R.le_trans (R.add_le_add habs (R.abs_ofQ_le hhH)) (R.le_of_eqv (mq_addR _ _))

theorem zfp_far (x : R) : R.Le (R.ofQ (invSucc 1)) (norm (zfp h b x + -ofR (R.ofQ 1))) := by
  refine R.le_trans ?_ (abs_re_le _)
  refine R.le_trans ?_ (R.le_abs_self' _)
  exact R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc s17; decide : Q.Le (invSucc 1) (s17 + -1)))
    (R.le_of_eqv (ofQ_sub _ _))) (R.add_le_add (zfp_re x) (R.le_refl _))

/-- **`ζ(σ + ih)` along the far segment**, `σ` clamped to `[17/10, b]`. -/
def zfar (h b : Q) (H Bb : Nat) (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (mq Bb)) (hhH : Q.Le (Q.abs h) (mq H))
    (x : R) : Cx :=
  zetaC 1 (Bb + H) (zfp h b x) (zfp_strip x) (zfp_norm hb hbB hhH x) ⟨1, zfp_far x⟩

include hb hbB hhH in
theorem zfp_cdom (x : R) : CDom 1 (Bb + H) 1 (zfp h b x) := ⟨⟨zfp_strip x, zfp_norm hb hbB hhH x⟩, zfp_far x⟩

include hb hbB hhH in
/-- `|ζ| ≥ 1/(zK 7 + 1)` on the far segment, at every height (`Cx.zC_right`). -/
theorem zfar_low (x : R) : R.Le (R.ofQ (invSucc (zK 7))) (norm (zfar h b H Bb hb hbB hhH x)) :=
  zC_right (zfp_ZH x) _ _ _

include hb hbB hhH in
/-- `|ζ| ≤ 7` on the far segment, at every height (`Cx.zeta_norm_le`). -/
theorem zfar_up (x : R) : R.Le (norm (zfar h b H Bb hb hbB hhH x)) (R.ofQ (mq 7)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (zeta_eqv_zetaC (zfp_ZH1 x) _ _ _))) (zeta_norm_le (zfp_ZH1 x))

include hb hbB hhH in
/-- `|ζ| ≥ 1/8` on the far segment, at every height (`Cx.zeta_lower_mu` on `Re s ≥ 3/2`). -/
theorem zfar_low7 (x : R) : R.Le (R.ofQ (invSucc 7)) (norm (zfar h b H Bb hb hbB hhH x)) :=
  R.le_of_le_of_eqv (zeta_lower_mu (zfp_ZH1 x)) (norm_respects (zeta_eqv_zetaC (zfp_ZH1 x) _ _ _))

include hb hbB hhH in
/-- **`ζ` is uniformly continuous along the far segment.** -/
theorem zfar_uc : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (zLip 1 (Bb + H) 1 * (k + 1) + 7))) →
    R.Le (norm (zfar h b H Bb hb hbB hhH x + -zfar h b H Bb hb hbB hhH y)) (R.ofQ (invSucc k)) := fun k x y hxy => by
  have hs := zfp_cdom hb hbB hhH y
  have e : Eqv (zfp h b y + (zfp h b x + -zfp h b y)) (zfp h b x) :=
    CE.eqv [zfp h b y, zfp h b x] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering)
  have hs' : CDom 1 (Bb + H) 1 (zfp h b y + (zfp h b x + -zfp h b y)) :=
    ⟨⟨R.le_of_le_of_eqv (zfp_strip x) (R.eqv_symm e.1), R.le_of_eqv_of_le (norm_respects e) (zfp_norm hb hbB hhH x)⟩,
     R.le_of_le_of_eqv (zfp_far x) (R.eqv_symm (norm_respects (add_respects e (eqv_refl _))))⟩
  have hd : R.Le (norm (zfp h b x + -zfp h b y)) (R.abs (x + -y)) := norm_hp_sub _ _ _ x y
  have h7 : R.Le (norm (zfp h b x + -zfp h b y)) (R.ofQ (invSucc (4 * 1 + 3))) :=
    R.le_trans hd (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have hL := zetaC_lip hs hs' h7
  have er := zetaC_resp hs' (zfp_cdom hb hbB hhH x) e
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm er) (eqv_refl _))) (R.le_trans hL ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hd hxy)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _))) (R.ofQ_le ?_)
  exact Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (invSucc_nonneg _) (invSucc_anti (Nat.le_add_right _ _)))
    (ofInt_mul_invSucc_le (S := zLip 1 (Bb + H) 1) (Nat.le_succ _))

end Far

theorem qabs_double {a : Q} {M : Nat} (h : Q.Le (Q.abs a) (mq M)) : Q.Le (Q.abs (qr 2 0 * a)) (mq (2 * M)) := by
  refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv _))) ?_)
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [] (e1 := .const (qr 2 0 * a))
    (e2 := .mul (.const (qr 2 0)) (.const a)) fun _ => Q.eqv_refl _))) ?_
  refine R.le_trans (R.le_of_eqv (abs_qr2_mul _)) (R.le_trans (R.mul_le_mul_left' qr2_nonneg
    (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv a)) (R.ofQ_le h))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (qr 2 0)) (.const (mq M))) (e2 := .const (mq (2 * M)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv qr mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem s17_eqv : Q.Eqv (qr 2 0 * qr 17 19) s17 := by unfold Q.Eqv qr mq ofInt invSucc s17; decide


/-- **`log|ζ|` on the far part of a horizontal side**: for any uniformly continuous `h` agreeing at the rational points
  of `[17/20, x₂]` with `log|ζ(2t + ih)|`, `|∫_{17/20}^{x₂} h| ≤ ½ (lg 49 + lg(c₂(zK 7) + 1)) |2x₂ − 17/10|`, at every height. -/
theorem side_zfar_bd {hS x2 : Q} {H Bb : Nat} (hb : Q.Le s17 (qr 2 0 * x2)) (hbB : Q.Le (Q.abs (qr 2 0 * x2)) (mq Bb))
    (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh)
    (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs x2) (mq M)) (hx : Q.Le (qr 17 19) x2)
    (hagree : ∀ q, Q.Le (qr 17 19) q → Q.Le q x2 →
      R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) (zK 7) (R.ofQ (qr 2 0) * R.ofQ q))) :
    R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * x2 - s17))) := by
  have hlow := zfar_low hb hbB hhH
  have hup := zfar_up hb hbB hhH
  have hU := fun N => logAbsU_ucOn hlow hup (zfar_uc hb hbB hhH) N
  have hfe : ∀ x y, R.Eqv x y → R.Eqv (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) (zK 7) x)
      (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) (zK 7) y) := fun x y e =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zfp_cdom hb hbB hhH x)
      (zfp_cdom hb hbB hhH y) ⟨R.clampQ_respects _ _ e, R.eqv_refl _⟩)))
  have hg := R.ucOn_double (hU (2 * M))
  have ha' := qabs_double h1
  have hb' := qabs_double h2
  have ha2 : Q.Le (Q.abs s17) (mq (2 * M)) := Q.le_of_eqv_of_le (Q.abs_respects s17_eqv) ha'
  have hd := R.integral_double (hU (2 * M)) hg hfe (hU (2 * M)) s17_eqv (Q.eqv_refl _) h1 h2 ha' hb' ha2 hb'
  have hc : R.Eqv (R.integral hh h1 h2) (R.integral hg h1 h2) :=
    R.integral_unique (R.integral_spec hh h1 h2)
      (R.IsIntegralOn_congr_on (f := fun x => logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) (zK 7)
        (R.ofQ (qr 2 0) * x)) (g := h) hx (fun q hq1 hq2 => R.eqv_symm (hagree q hq1 hq2)) (R.integral_spec hg h1 h2))
  have hbd := logAbsU_int_bd hlow hup (hU (2 * M)) ha2 hb'
  generalize R.integral (hU (2 * M)) ha2 hb' = J at hd hbd
  generalize R.integral hh h1 h2 = Ih at hc
  generalize R.integral hg h1 h2 = Ig at hc hd
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans hc hd))) (R.le_trans (R.le_of_eqv (R.eqv_trans
    (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _))))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hbd))

/-- **`log|ζ|` on the far part of a horizontal side, at the rate `|ζ| ≥ 1/8`** (`Cx.zfar_low7`): for any uniformly continuous `h` agreeing at the rational points
  of `[17/20, x₂]` with `log|ζ(2t + ih)|`, `|∫_{17/20}^{x₂} h| ≤ ½ (lg 49 + lg(c₂7 + 1)) |2x₂ − 17/10|`, at every height. -/
theorem side_zfar_bd7 {hS x2 : Q} {H Bb : Nat} (hb : Q.Le s17 (qr 2 0 * x2)) (hbB : Q.Le (Q.abs (qr 2 0 * x2)) (mq Bb))
    (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh)
    (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs x2) (mq M)) (hx : Q.Le (qr 17 19) x2)
    (hagree : ∀ q, Q.Le (qr 17 19) q → Q.Le q x2 →
      R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) :
    R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (qr 2 0 * x2 - s17))) := by
  have hlow := zfar_low7 hb hbB hhH
  have hup := zfar_up hb hbB hhH
  have hU := fun N => logAbsU_ucOn hlow hup (zfar_uc hb hbB hhH) N
  have hfe : ∀ x y, R.Eqv x y → R.Eqv (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 x)
      (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 y) := fun x y e =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zfp_cdom hb hbB hhH x)
      (zfp_cdom hb hbB hhH y) ⟨R.clampQ_respects _ _ e, R.eqv_refl _⟩)))
  have hg := R.ucOn_double (hU (2 * M))
  have ha' := qabs_double h1
  have hb' := qabs_double h2
  have ha2 : Q.Le (Q.abs s17) (mq (2 * M)) := Q.le_of_eqv_of_le (Q.abs_respects s17_eqv) ha'
  have hd := R.integral_double (hU (2 * M)) hg hfe (hU (2 * M)) s17_eqv (Q.eqv_refl _) h1 h2 ha' hb' ha2 hb'
  have hc : R.Eqv (R.integral hh h1 h2) (R.integral hg h1 h2) :=
    R.integral_unique (R.integral_spec hh h1 h2)
      (R.IsIntegralOn_congr_on (f := fun x => logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7
        (R.ofQ (qr 2 0) * x)) (g := h) hx (fun q hq1 hq2 => R.eqv_symm (hagree q hq1 hq2)) (R.integral_spec hg h1 h2))
  have hbd := logAbsU_int_bd hlow hup (hU (2 * M)) ha2 hb'
  generalize R.integral (hU (2 * M)) ha2 hb' = J at hd hbd
  generalize R.integral hh h1 h2 = Ih at hc
  generalize R.integral hg h1 h2 = Ig at hc hd
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans hc hd))) (R.le_trans (R.le_of_eqv (R.eqv_trans
    (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _))))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hbd))

end Cx

end TDLean.Constructive
