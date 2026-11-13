/-
  TDLean.Constructive.CxXiFarMono -- **`|ξ|` is nondecreasing to the right in the half-plane `Re w ≥ 4`, with
  exponential rate `1/10`** (unconditional tool).

  In `w`-coordinates (`Cx.Xi w = ξ(2w)`, derivative `Cx.Xid`), at every height `y`: the function
  `N(t) = |Xi (t + iy)|²` has derivative `N′(t) = 2 Re (Xid · conj Xi)(t + iy)`, and `Cx.xi_far_sign` gives
  `N′ ≥ (2/10)·N` for `t ≥ 4`. Hence `N` is nondecreasing on `[4, ∞)`, and `e^{−(2/10)t}·N(t)` is nondecreasing too.

  Real calculus:
  * `R.far_mono_of_deriv`: `F′ ≥ 0` on `[x, y]` gives `F x ≤ F y` (`Cx.R.anti_of_deriv_nonpos2` for `−F`).
  * `R.far_exp_lin`: `t ↦ exp (c t)` has derivative `exp (c t) · c`, for a rational `c` with `|c| ≤ 1`.
  * `R.far_growth`: `q·N ≤ N′` on `[x, y]` (rational `q`, `|q| ≤ 1`) gives `exp (q (y − x)) · N x ≤ N y`
    (the derivative of `exp (−q t) · N t` is `exp (−q t)·(N′ − q N) ≥ 0`).

  Horizontal lines:
  * `Cx.far_line_re`, `Cx.far_line_im`: from a complex derivative on a ball, the derivatives of `Re F (t + iy)` and
    `Im F (t + iy)` in `t` are `Re G (t + iy)` and `Im G (t + iy)`.
  * `Cx.far_normSq_deriv`: `d/dt |F (t + iy)|² = 2 Re (G · conj F)(t + iy)`.

  For `ξ`:
  * **`Cx.xi_far_mono`**: `|Xi (x₁ + iy)|² ≤ |Xi (x₂ + iy)|²` for `4 ≤ x₁ ≤ x₂`.
  * **`Cx.xi_far_mono_strict`**: `exp ((2/10)(x₂ − x₁)) · |Xi (x₁ + iy)|² ≤ |Xi (x₂ + iy)|²` for `4 ≤ x₁ ≤ x₂`.

  Scope: statements about the half-plane `Re w ≥ 4` (`Re s ≥ 8` for `ξ(s)`), where `ξ` has no zeros for an
  elementary reason. They say nothing about the critical strip. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiFarSign
import TDLean.Constructive.CxMeanValue2
import TDLean.Constructive.DerivRules
import TDLean.Constructive.DirichletTerm
import TDLean.Constructive.ArctanTan

namespace TDLean.Constructive
open Q
set_option linter.unusedSimpArgs false

/-! ## Real calculus: monotone functions and exponential growth -/

/-- **`F′ ≥ 0` on `[x, y]` ⇒ `F x ≤ F y`.** -/
theorem R.far_mono_of_deriv {F F' : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F F' M ω)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y)
    (hpos : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (R.ofQ 0) (F' t)) :
    R.Le (F x) (F y) := by
  have h : R.Le (-F y) (-F x) :=
    Cx.R.anti_of_deriv_nonpos2 (R.HasDerivOnR.neg hF) (fun e => R.neg_respects (hFr e)) hM hx hy hxy
      (fun t ht hxt hty => R.le_of_le_of_eqv (R.neg_le_neg (hpos t ht hxt hty))
        (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  exact R.le_of_eqv_of_le (R.eqv_symm (R.neg_neg_eqv _)) (R.le_of_le_of_eqv (R.neg_le_neg h) (R.neg_neg_eqv _))

/-- **`t ↦ exp (c t)` has derivative `exp (c t) · c`**, for a rational `c` with `|c| ≤ 1`. -/
theorem R.far_exp_lin {c : Q} (hc : Q.Le (Q.abs c) (mq 1)) (M : Nat) :
    ∃ ω, R.HasDerivOnR (fun t => R.exp (R.ofQ c * t)) (fun t => R.exp (R.ofQ c * t) * R.ofQ c) M ω := by
  have hK0 := R.HasDerivOnR.const_mul (R.ofQ c) (R.HasDerivOnR.id M fun k => k)
  have hK : R.HasDerivOnR (fun t => R.ofQ c * t) (fun _ => R.ofQ c) M (fun k => R.bound (R.ofQ c) * (k + 1)) :=
    R.HasDerivOnR.congr hK0 fun _ =>
      RE.eqv [] (e1 := .mul (.const c) (.const 1)) (e2 := .const c) fun v => by qringc
  have hE := R.HasDerivOnR.comp (MF := M + 1) (B := Cbd (M + 1 + 2)) (R.exp_hasDerivR (M + 1)) hK
    (fun a b h => R.exp_respects h)
    (fun x hx => R.le_mq_up (R.abs_mul_mq (R.abs_ofQ_le hc) hx) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul M)) (Nat.le_succ M)))
    (fun y hy => R.abs_exp_le hy)
    (fun _ _ => R.le_mq_up (R.abs_ofQ_le hc) (one_le_Cbd _))
    (Nat.succ_le_succ (Nat.zero_le M))
  exact ⟨_, hE⟩

/-- **Exponential growth**: `q·N ≤ N′` on `[x, y]` (a rational `q` with `|q| ≤ 1`) gives
  `exp (q (y − x)) · N x ≤ N y`. The function `exp (−q t) · N t` has the derivative `exp (−q t)·(N′ t − q N t) ≥ 0`. -/
theorem R.far_growth {N N' : R → R} {M B : Nat} {ω : Nat → Nat} (hN : R.HasDerivOnR N N' M ω)
    (hNr : ∀ {u v : R}, R.Eqv u v → R.Eqv (N u) (N v)) (hM : 1 ≤ M)
    (hNb : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (N t)) (R.ofQ (mq B)))
    (hN'b : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (N' t)) (R.ofQ (mq B)))
    {q : Q} (hq : Q.Le (Q.abs (-q)) (mq 1)) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y)
    (hpos : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (R.ofQ q * N t) (N' t)) :
    R.Le (R.exp (R.ofQ q * (y + -x)) * N x) (N y) := by
  obtain ⟨ωE, hE⟩ := R.far_exp_lin hq M
  have hG : R.HasDerivOnR (fun t => R.exp (R.ofQ (-q) * t) * N t)
      (fun t => R.exp (R.ofQ (-q) * t) * R.ofQ (-q) * N t + R.exp (R.ofQ (-q) * t) * N' t) M _ :=
    R.HasDerivOnR.mul (B := Cbd (1 * (M + M) + 2) + Cbd (1 * M + 2) * 1 + B) hE hN
      (fun a h ha hh => R.le_mq_up (R.abs_exp_le (R.abs_mul_mq (R.abs_ofQ_le hq) (R.abs_add_mq ha hh)))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (fun t ht => R.le_mq_up (hNb t ht) (Nat.le_add_left _ _))
      (fun t ht => R.le_mq_up (R.abs_mul_mq (R.abs_exp_le (R.abs_mul_mq (R.abs_ofQ_le hq) ht)) (R.abs_ofQ_le hq))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
      (fun t ht => R.le_mq_up (hN'b t ht) (Nat.le_add_left _ _))
  have hmono : R.Le (R.exp (R.ofQ (-q) * x) * N x) (R.exp (R.ofQ (-q) * y) * N y) :=
    R.far_mono_of_deriv hG
      (fun e => R.mul_respects (R.exp_respects (R.mul_respects (R.eqv_refl _) e)) (hNr e)) hM hx hy hxy
      (fun t ht hxt hty => R.le_of_le_of_eqv
        (R.mul_nonneg (R.exp_nonneg (R.ofQ (-q) * t)) (R.sub_nonneg (hpos t ht hxt hty)))
        (RE.eqv [R.exp (R.ofQ (-q) * t), N t, N' t]
          (e1 := .mul (.var 0) (.add (.var 2) (.neg (.mul (.const q) (.var 1)))))
          (e2 := .add (.mul (.mul (.var 0) (.const (-q))) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qring))
  have e1 : R.Eqv (R.exp (R.ofQ q * y) * R.exp (R.ofQ (-q) * x)) (R.exp (R.ofQ q * (y + -x))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [x, y]
      (e1 := .add (.mul (.const q) (.var 1)) (.mul (.const (-q)) (.var 0)))
      (e2 := .mul (.const q) (.add (.var 1) (.neg (.var 0)))) fun v => by qring))
  have e2 : R.Eqv (R.exp (R.ofQ q * y) * R.exp (R.ofQ (-q) * y)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [y]
      (e1 := .add (.mul (.const q) (.var 0)) (.mul (.const (-q)) (.var 0))) (e2 := .const 0) fun v => by qringc))
      R.exp_zero)
  have h3 : R.Le (R.exp (R.ofQ q * y) * (R.exp (R.ofQ (-q) * x) * N x))
      (R.exp (R.ofQ q * y) * (R.exp (R.ofQ (-q) * y) * N y)) :=
    R.mul_le_mul_left' (R.exp_nonneg _) hmono
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h3 ?_)
  · exact R.eqv_trans (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _)) (R.mul_assoc _ _ _)
  · exact R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.eqv_trans (R.mul_respects e2 (R.eqv_refl _))
      (RE.eqv [N y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))

namespace Cx

/-! ## Horizontal lines -/

/-- A point `a + iy` of the horizontal line at height `y` lies in the ball of radius `A + bound y`, for `|a| ≤ A`. -/
theorem far_line_ball {a y : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) : Ball (A + R.bound y) ⟨a, y⟩ := by
  show R.Le (R.abs a + R.abs y) (R.ofQ (mq (A + R.bound y)))
  exact R.le_of_le_of_eqv (R.add_le_add ha (R.abs_le_bound y)) (RE.eqv []
    (e1 := .add (.const (mq A)) (.const (mq (R.bound y)))) (e2 := .const (mq (A + R.bound y))) fun v => by qringc)

/-- **The remainder along a horizontal line**, from a derivative on a ball. -/
theorem far_line_rem {F G : Cx → Cx} {S : Nat} {ω : Nat → Nat}
    (hD : HasDerivOnD (Ball S) (fun w _ => F w) (fun w _ => G w) ω)
    (hF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (y : R) {M : Nat} (hS : M + M + R.bound y ≤ S)
    (k : Nat) (x h : R) (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hh : R.Le (R.abs h) (R.ofQ (mq M)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (ω k)))) :
    R.Le (norm (F ⟨x + h, y⟩ + -F ⟨x, y⟩ + -(G ⟨x, y⟩ * ofR h))) (R.ofQ (invSucc k) * R.abs h) := by
  have e : Eqv (⟨x + h, y⟩ : Cx) (⟨x, y⟩ + ofR h) := ⟨R.eqv_refl _, R.eqv_symm (R.add_zero0 y)⟩
  have hz : Ball S (⟨x, y⟩ : Cx) :=
    R.le_mq_up (far_line_ball hx) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right M M) _) hS)
  have hzh : Ball S ((⟨x, y⟩ : Cx) + ofR h) :=
    Ball_respects S e (R.le_mq_up (far_line_ball (R.abs_add_mq hx hh)) hS)
  have D := hD k ⟨x, y⟩ (ofR h) hz hzh (R.le_of_eqv_of_le (norm_ofR h) hs)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hF e) (eqv_refl _)) (eqv_refl _)))
    (R.le_of_le_of_eqv D (R.mul_respects (R.eqv_refl _) (norm_ofR h)))

/-- **The real part along a horizontal line**: `d/dt Re F (t + iy) = Re G (t + iy)`. -/
theorem far_line_re {F G : Cx → Cx} {S : Nat} {ω : Nat → Nat}
    (hD : HasDerivOnD (Ball S) (fun w _ => F w) (fun w _ => G w) ω)
    (hF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (y : R) {M : Nat} (hS : M + M + R.bound y ≤ S) :
    R.HasDerivOnR (fun t => (F ⟨t, y⟩).re) (fun t => (G ⟨t, y⟩).re) M ω := by
  intro k x h hx hh hs
  have D := far_line_rem hD hF y hS k x h hx hh hs
  refine R.le_of_eqv_of_le (R.abs_respects ?_) (R.le_trans (abs_re_le _) D)
  change R.Eqv _ ((F ⟨x + h, y⟩).re + -(F ⟨x, y⟩).re + -((G ⟨x, y⟩).re * h + -((G ⟨x, y⟩).im * R.ofQ 0)))
  refine R.add_respects (R.eqv_refl _) (R.neg_respects ?_)
  dsimp only
  generalize (G ⟨x, y⟩).re = a; generalize (G ⟨x, y⟩).im = b
  exact RE.eqv [a, b, h] (e1 := .mul (.var 0) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) fun v => by qringc

/-- **The imaginary part along a horizontal line**: `d/dt Im F (t + iy) = Im G (t + iy)`. -/
theorem far_line_im {F G : Cx → Cx} {S : Nat} {ω : Nat → Nat}
    (hD : HasDerivOnD (Ball S) (fun w _ => F w) (fun w _ => G w) ω)
    (hF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (y : R) {M : Nat} (hS : M + M + R.bound y ≤ S) :
    R.HasDerivOnR (fun t => (F ⟨t, y⟩).im) (fun t => (G ⟨t, y⟩).im) M ω := by
  intro k x h hx hh hs
  have D := far_line_rem hD hF y hS k x h hx hh hs
  refine R.le_of_eqv_of_le (R.abs_respects ?_) (R.le_trans (abs_im_le _) D)
  change R.Eqv _ ((F ⟨x + h, y⟩).im + -(F ⟨x, y⟩).im + -((G ⟨x, y⟩).re * R.ofQ 0 + (G ⟨x, y⟩).im * h))
  refine R.add_respects (R.eqv_refl _) (R.neg_respects ?_)
  dsimp only
  generalize (G ⟨x, y⟩).re = a; generalize (G ⟨x, y⟩).im = b
  exact RE.eqv [a, b, h] (e1 := .mul (.var 1) (.var 2))
    (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) fun v => by qringc

/-- `|F (t + iy)|²` respects equality of `t`. -/
theorem far_normSq_line_resp {F : Cx → Cx} (hF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (y : R) {u v : R}
    (e : R.Eqv u v) : R.Eqv (normSq (F ⟨u, y⟩)) (normSq (F ⟨v, y⟩)) :=
  have e' : Eqv (F ⟨u, y⟩) (F ⟨v, y⟩) := hF ⟨e, R.eqv_refl y⟩
  R.add_respects (R.mul_respects e'.1 e'.1) (R.mul_respects e'.2 e'.2)

/-- `| |z|² | ≤ 2A²` for `‖z‖ ≤ A`. -/
theorem far_normSq_bd {z : Cx} {A : Nat} (hz : R.Le (norm z) (R.ofQ (mq A))) :
    R.Le (R.abs (normSq z)) (R.ofQ (mq (A * A + A * A))) :=
  R.abs_add_mq (R.abs_mul_mq (R.le_trans (abs_re_le z) hz) (R.le_trans (abs_re_le z) hz))
    (R.abs_mul_mq (R.le_trans (abs_im_le z) hz) (R.le_trans (abs_im_le z) hz))

/-- `|2 Re (g · conj z)| ≤ 4CA` for `‖z‖ ≤ A`, `‖g‖ ≤ C`. -/
theorem far_two_re_bd {z g : Cx} {A C : Nat} (hz : R.Le (norm z) (R.ofQ (mq A))) (hg : R.Le (norm g) (R.ofQ (mq C))) :
    R.Le (R.abs (R.ofQ (mq 2) * (g * conj z).re)) (R.ofQ (mq (2 * (C * A + C * A)))) := by
  show R.Le (R.abs (R.ofQ (mq 2) * (g.re * z.re + -(g.im * -z.im)))) _
  exact R.abs_mul_mq (R.abs_ofQ_le (by decide))
    (R.abs_add_mq (R.abs_mul_mq (R.le_trans (abs_re_le g) hg) (R.le_trans (abs_re_le z) hz))
      (R.abs_neg_mq (R.abs_mul_mq (R.le_trans (abs_im_le g) hg) (R.abs_neg_mq (R.le_trans (abs_im_le z) hz)))))

/-- **`d/dt |F (t + iy)|² = 2 Re (G · conj F)(t + iy)`**, from a complex derivative `G` of `F` on a ball. -/
theorem far_normSq_deriv {F G : Cx → Cx} {S A C : Nat} {ω : Nat → Nat}
    (hD : HasDerivOnD (Ball S) (fun w _ => F w) (fun w _ => G w) ω)
    (hF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hFb : ∀ {w : Cx}, Ball S w → R.Le (norm (F w)) (R.ofQ (mq A)))
    (hGb : ∀ {w : Cx}, Ball S w → R.Le (norm (G w)) (R.ofQ (mq C)))
    (y : R) {M : Nat} (hS : M + M + R.bound y ≤ S) :
    ∃ ω', R.HasDerivOnR (fun t => normSq (F ⟨t, y⟩)) (fun t => R.ofQ (mq 2) * (G ⟨t, y⟩ * conj (F ⟨t, y⟩)).re) M ω' := by
  have hu := far_line_re hD hF y hS
  have hv := far_line_im hD hF y hS
  have hb1 : ∀ a, R.Le (R.abs a) (R.ofQ (mq (M + M))) → Ball S (⟨a, y⟩ : Cx) :=
    fun a ha => R.le_mq_up (far_line_ball ha) hS
  have hb : ∀ a, R.Le (R.abs a) (R.ofQ (mq M)) → Ball S (⟨a, y⟩ : Cx) :=
    fun a ha => hb1 a (R.le_mq_up ha (Nat.le_add_right _ _))
  have hUU := R.HasDerivOnR.mul (B := A + C) hu hu
    (fun a h ha hh => R.le_mq_up (R.le_trans (abs_re_le _) (hFb (hb1 _ (R.abs_add_mq ha hh)))) (Nat.le_add_right _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_re_le _) (hFb (hb a ha))) (Nat.le_add_right _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_re_le _) (hGb (hb a ha))) (Nat.le_add_left _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_re_le _) (hGb (hb a ha))) (Nat.le_add_left _ _))
  have hVV := R.HasDerivOnR.mul (B := A + C) hv hv
    (fun a h ha hh => R.le_mq_up (R.le_trans (abs_im_le _) (hFb (hb1 _ (R.abs_add_mq ha hh)))) (Nat.le_add_right _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_im_le _) (hFb (hb a ha))) (Nat.le_add_right _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_im_le _) (hGb (hb a ha))) (Nat.le_add_left _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_im_le _) (hGb (hb a ha))) (Nat.le_add_left _ _))
  have hN0 := R.HasDerivOnR.add hUU hVV
  refine ⟨_, R.HasDerivOnR.congr hN0 (G' := fun t => R.ofQ (mq 2) * (G ⟨t, y⟩ * conj (F ⟨t, y⟩)).re) fun t => ?_⟩
  change R.Eqv _ (R.ofQ (mq 2) * ((G ⟨t, y⟩).re * (F ⟨t, y⟩).re + -((G ⟨t, y⟩).im * -(F ⟨t, y⟩).im)))
  generalize (F ⟨t, y⟩).re = a; generalize (F ⟨t, y⟩).im = b
  generalize (G ⟨t, y⟩).re = c; generalize (G ⟨t, y⟩).im = d
  exact RE.eqv [a, b, c, d]
    (e1 := .add (.add (.mul (.var 2) (.var 0)) (.mul (.var 0) (.var 2)))
      (.add (.mul (.var 3) (.var 1)) (.mul (.var 1) (.var 3))))
    (e2 := .mul (.const (mq 2)) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.neg (.var 1))))))
    fun v => by qringc

/-! ## `ξ` on horizontal lines in `Re w ≥ 4` -/

/-- `2 Re (Xid · conj Xi) ≥ 0` for `Re w ≥ 4`. -/
theorem far_two_re_nonneg {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) :
    R.Le (R.ofQ 0) (R.ofQ (mq 2) * (Xid w * conj (Xi w)).re) :=
  R.mul_nonneg (R.ofQ_le (by decide))
    (R.le_trans (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 9)) (normSq_nonneg _)) (xi_far_sign h4))

/-- `(2/10)·|Xi w|² ≤ 2 Re (Xid · conj Xi)` for `Re w ≥ 4`. -/
theorem far_two_re_ge {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) :
    R.Le (R.ofQ (2 * invSucc 9) * normSq (Xi w)) (R.ofQ (mq 2) * (Xid w * conj (Xi w)).re) :=
  R.le_of_eqv_of_le
    (R.eqv_trans (R.mul_respects (RE.eqv [] (e1 := .const (2 * invSucc 9))
      (e2 := .mul (.const (mq 2)) (.const (invSucc 9))) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)
      (R.eqv_refl _)) (R.mul_assoc _ _ _))
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) (xi_far_sign h4))

/-- **`|Xi|` is nondecreasing to the right in `Re w ≥ 4`**: `|Xi (x₁ + iy)|² ≤ |Xi (x₂ + iy)|²` for
  `4 ≤ x₁ ≤ x₂`, at every height `y`. -/
theorem xi_far_mono {x₁ x₂ y : R} (h4 : R.Le (R.ofQ (mq 4)) x₁) (h : R.Le x₁ x₂) :
    R.Le (normSq (Xi ⟨x₁, y⟩)) (normSq (Xi ⟨x₂, y⟩)) := by
  obtain ⟨ω, hN⟩ := far_normSq_deriv (F := Xi) (G := Xid)
    (S := R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) (Xi_hasDeriv _).2 (fun e => Xi_respects e)
    (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) y (M := R.dom2 x₁ x₂) (Nat.le_refl _)
  exact R.far_mono_of_deriv hN (fun e => far_normSq_line_resp (fun e => Xi_respects e) y e)
    (by unfold R.dom2; omega) (R.dom2_left x₁ x₂) (R.dom2_right x₁ x₂) h
    (fun t _ hxt _ => far_two_re_nonneg (w := ⟨t, y⟩) (R.le_trans h4 hxt))

/-- **`|Xi|` grows to the right in `Re w ≥ 4` at exponential rate `1/10`**:
  `exp ((2/10)(x₂ − x₁)) · |Xi (x₁ + iy)|² ≤ |Xi (x₂ + iy)|²` for `4 ≤ x₁ ≤ x₂`, at every height `y`. -/
theorem xi_far_mono_strict {x₁ x₂ y : R} (h4 : R.Le (R.ofQ (mq 4)) x₁) (h : R.Le x₁ x₂) :
    R.Le (R.exp (R.ofQ (2 * invSucc 9) * (x₂ + -x₁)) * normSq (Xi ⟨x₁, y⟩)) (normSq (Xi ⟨x₂, y⟩)) := by
  obtain ⟨ω, hN⟩ := far_normSq_deriv (F := Xi) (G := Xid)
    (S := R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) (Xi_hasDeriv _).2 (fun e => Xi_respects e)
    (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) y (M := R.dom2 x₁ x₂) (Nat.le_refl _)
  have hb : ∀ t, R.Le (R.abs t) (R.ofQ (mq (R.dom2 x₁ x₂))) →
      Ball (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) (⟨t, y⟩ : Cx) :=
    fun t ht => R.le_mq_up (far_line_ball ht) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  exact R.far_growth
    (B := XB (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) * XB (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y)
      + XB (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) * XB (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y)
      + 2 * (XB' (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) * XB (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y)
        + XB' (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y) * XB (R.dom2 x₁ x₂ + R.dom2 x₁ x₂ + R.bound y)))
    hN (fun e => far_normSq_line_resp (fun e => Xi_respects e) y e) (by unfold R.dom2; omega)
    (fun t ht => R.le_mq_up (far_normSq_bd (Xi_bd (hb t ht))) (Nat.le_add_right _ _))
    (fun t ht => R.le_mq_up (far_two_re_bd (Xi_bd (hb t ht)) (Xid_bd (hb t ht))) (Nat.le_add_left _ _))
    (q := 2 * invSucc 9) (by decide) (R.dom2_left x₁ x₂) (R.dom2_right x₁ x₂) h
    (fun t _ hxt _ => far_two_re_ge (w := ⟨t, y⟩) (R.le_trans h4 hxt))

end Cx
end TDLean.Constructive
