import TDLean.Constructive.CxFubini
import TDLean.Constructive.CxEEmod
import TDLean.Constructive.CxRSGam
import TDLean.Constructive.ExpUC
import TDLean.Constructive.CxGammaScale
import TDLean.Constructive.CxRDeriv
import TDLean.Constructive.CxRectInt
import TDLean.Constructive.CxRules
import TDLean.Constructive.CxCE
import TDLean.Constructive.CxOddP1
import TDLean.Constructive.CxGammaRec

/-!
# Route T, M1, piece (b4), part 1: the rectangle identity behind the `F0` constant, choice-free

For `f(t, x) = x e^{t/2 − πx²eᵗ}` and `g(t, x) = e^{t/2 − πx²eᵗ}` the one function
`H(t, x) = (1 − 2πx²eᵗ) e^{t/2 − πx²eᵗ}` is both `∂ₓ f` and `2 ∂ₜ g`. Fubini on a rectangle
(`Cx.fubini_rect`) and the fundamental theorem of calculus in each variable give, for rationals
`T₁, T₂, x₁, x₂`,

    **`∫_{T₁}^{T₂} (f(t, x₂) − f(t, x₁)) dt = 2 ∫_{x₁}^{x₂} (g(T₂, x) − g(T₁, x)) dx`**   (`rv_rect`).

Summed over the rows `x ∈ [j + b, j + 1 − b]` this is the identity that evaluates the Hurwitz-type
constant `∫_ℝ Σ_{j≥0} (f(t, j + b) − f(t, j + 1 − b)) dt = 1 − 2b` (the `k = 0` Poisson part `F0` of
the class Mellin integral, `docs/rvz_scoping.md` §4.1 row T1a; `BSDRVZ3`).

This file: the real functions `rvq, rvph, rvg, rvf, rvh`, their joint Lipschitz bounds on boxes
(`rvh_lip`, `rvf_lip`, `rvg_lip`), the derivatives in `x` (complex chain rule along the real line) and in
`t` (`eE`), and `rv_rect`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. The functions -/

/-- `q(t, x) = π x² eᵗ`. -/
def rvq (t x : R) : R := R.pi * (x * x) * R.exp t

/-- `φ(t, x) = t/2 − π x² eᵗ`. -/
def rvph (t x : R) : R := R.ofQ (invSucc 1) * t + -rvq t x

/-- `g(t, x) = e^{t/2 − π x² eᵗ}`. -/
def rvg (t x : R) : R := R.exp (rvph t x)

/-- `f(t, x) = x e^{t/2 − π x² eᵗ}`. -/
def rvf (t x : R) : R := x * rvg t x

/-- `H(t, x) = (1 − 2π x² eᵗ) e^{t/2 − π x² eᵗ}`. -/
def rvh (t x : R) : R := (R.ofQ 1 + -(R.ofQ (mq 2) * rvq t x)) * rvg t x

theorem rvq_resp {t t' x x' : R} (ht : R.Eqv t t') (hx : R.Eqv x x') : R.Eqv (rvq t x) (rvq t' x') :=
  R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hx hx)) (R.exp_respects ht)

theorem rvph_resp {t t' x x' : R} (ht : R.Eqv t t') (hx : R.Eqv x x') : R.Eqv (rvph t x) (rvph t' x') :=
  R.add_respects (R.mul_respects (R.eqv_refl _) ht) (R.neg_respects (rvq_resp ht hx))

theorem rvg_resp {t t' x x' : R} (ht : R.Eqv t t') (hx : R.Eqv x x') : R.Eqv (rvg t x) (rvg t' x') :=
  R.exp_respects (rvph_resp ht hx)

theorem rvf_resp {t t' x x' : R} (ht : R.Eqv t t') (hx : R.Eqv x x') : R.Eqv (rvf t x) (rvf t' x') :=
  R.mul_respects hx (rvg_resp ht hx)

theorem rvh_resp {t t' x x' : R} (ht : R.Eqv t t') (hx : R.Eqv x x') : R.Eqv (rvh t x) (rvh t' x') :=
  R.mul_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _)
    (rvq_resp ht hx)))) (rvg_resp ht hx)

/-! ## 2. Bounds on a box -/

/-- `|s| ≤ M`. -/
abbrev InM (M : Nat) (s : R) : Prop := R.Le (R.abs s) (R.ofQ (mq M))

theorem rv_pi_nn : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

theorem rv_mq_nn (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq n)) := R.ofQ_le (ofInt_nonneg _)

theorem rv_mqmul (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a * b))) fun v => by qrv

theorem rv_mqadd (a b : Nat) : R.Eqv (R.ofQ (mq a) + R.ofQ (mq b)) (R.ofQ (mq (a + b))) :=
  RE.eqv [] (e1 := .add (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a + b))) fun v => by qrv

theorem rv_mq_mono {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (mq a)) (R.ofQ (mq b)) :=
  R.ofQ_le (ofInt_le (Int.ofNat_le.2 h))

theorem rv_four_eqv : R.Eqv (R.ofQ 4) (R.ofQ (mq 4)) :=
  R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)

theorem rv_le_of_abs {s : R} {M : Nat} (h : InM M s) : R.Le s (R.ofQ (mq M)) :=
  R.le_trans (R.le_abs_self' s) h

theorem rv_exp_le {t : R} {M : Nat} (h : InM M t) : R.Le (R.exp t) (R.ofQ (mq (eB M))) :=
  rexp_le_eB' (rv_le_of_abs h)

theorem rv_abs_exp (t : R) : R.Eqv (R.abs (R.exp t)) (R.exp t) := R.abs_of_nonneg (R.exp_nonneg t)

theorem rv_abs_exp_le {t : R} {M : Nat} (h : InM M t) : R.Le (R.abs (R.exp t)) (R.ofQ (mq (eB M))) :=
  R.le_of_eqv_of_le (rv_abs_exp t) (rv_exp_le h)

theorem rv_mul_bd {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (hb : R.Le (R.abs b) (R.ofQ (mq B))) :
    R.Le (R.abs (a * b)) (R.ofQ (mq (A * B))) :=
  R.le_of_eqv_of_le (R.abs_mul_eqv a b) (R.le_trans (rmul_le2 ha hb (rv_mq_nn _) (R.abs_nonneg _))
    (R.le_of_eqv (rv_mqmul A B)))

theorem rv_add_bd {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (hb : R.Le (R.abs b) (R.ofQ (mq B))) :
    R.Le (R.abs (a + b)) (R.ofQ (mq (A + B))) :=
  R.le_trans (R.abs_add_le a b) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv (rv_mqadd A B)))

theorem rv_neg_bd {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) : R.Le (R.abs (-a)) (R.ofQ (mq A)) :=
  R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv a) ha

theorem rv_pi_bd : R.Le (R.abs R.pi) (R.ofQ (mq 4)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg rv_pi_nn) (R.le_of_le_of_eqv R.pi_le_four rv_four_eqv)

theorem rv_const_bd (q : Q) (n : Nat) (h : Q.Le (Q.abs q) (mq n)) : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq n)) :=
  R.abs_ofQ_le h

/-- `B_q(M) = 4 M² e^M`. -/
abbrev rvBq (M : Nat) : Nat := 4 * (M * M) * eB M

theorem rvq_bd {t x : R} {M : Nat} (ht : InM M t) (hx : InM M x) : R.Le (R.abs (rvq t x)) (R.ofQ (mq (rvBq M))) :=
  rv_mul_bd (rv_mul_bd rv_pi_bd (rv_mul_bd hx hx)) (rv_abs_exp_le ht)

theorem rv_half_bd {t : R} {M : Nat} (ht : InM M t) : R.Le (R.abs (R.ofQ (invSucc 1) * t)) (R.ofQ (mq M)) :=
  R.le_trans (R.abs_mul_le_of (c := 1) (by unfold Q.Le; decide)
    (R.abs_ofQ_le (by unfold Q.Le Q.abs invSucc; decide))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le
      (by unfold Q.Le; decide)) ht) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq M)))
        (e2 := .const (mq M)) fun v => by qrv)))

/-- `M_φ = M + B_q(M)`. -/
abbrev rvMp (M : Nat) : Nat := M + rvBq M

theorem rvph_bd {t x : R} {M : Nat} (ht : InM M t) (hx : InM M x) : InM (rvMp M) (rvph t x) :=
  rv_add_bd (rv_half_bd ht) (rv_neg_bd (rvq_bd ht hx))

theorem rvg_nn (t x : R) : R.Le (R.ofQ 0) (rvg t x) := R.exp_nonneg _

theorem rvg_bd {t x : R} {M : Nat} (ht : InM M t) (hx : InM M x) : R.Le (R.abs (rvg t x)) (R.ofQ (mq (eB (rvMp M)))) :=
  rv_abs_exp_le (rvph_bd ht hx)

/-! ## 3. Joint Lipschitz bounds -/

/-- `|ab − a'b'| ≤ A Y + B X` for `|a| ≤ A`, `|b'| ≤ B`, `|a − a'| ≤ X`, `|b − b'| ≤ Y`. -/
theorem rv_lip_mul {a a' b b' A B X Y : R} (hA : R.Le (R.abs a) A) (hB : R.Le (R.abs b') B)
    (hX : R.Le (R.abs (a + -a')) X) (hY : R.Le (R.abs (b + -b')) Y) :
    R.Le (R.abs (a * b + -(a' * b'))) (A * Y + B * X) := by
  have e : R.Eqv (a * b + -(a' * b')) (a * (b + -b') + b' * (a + -a')) :=
    RE.eqv [a, a', b, b'] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))) (.mul (.var 3) (.add (.var 0) (.neg (.var 1)))))
      fun v => by qring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.add_le_add ?_ ?_))
  · exact R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (rmul_le2 hA hY (R.le_trans (R.abs_nonneg _) hA) (R.abs_nonneg _))
  · exact R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (rmul_le2 hB hX (R.le_trans (R.abs_nonneg _) hB) (R.abs_nonneg _))

section Lip
variable {t t' x x' : R} {M : Nat}

/-- The distance `D = |t − t'| + |x − x'|`. -/
abbrev rvD (t t' x x' : R) : R := R.abs (t + -t') + R.abs (x + -x')

theorem rvD_nn (t t' x x' : R) : R.Le (R.ofQ 0) (rvD t t' x x') :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qrv))
    (R.add_le_add (R.abs_nonneg _) (R.abs_nonneg _))

theorem rvD_t (t t' x x' : R) : R.Le (R.abs (t + -t')) (rvD t t' x x') :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrv))
    (R.add_le_add (R.le_refl _) (R.abs_nonneg _))

theorem rvD_x (t t' x x' : R) : R.Le (R.abs (x + -x')) (rvD t t' x x') :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.abs (x + -x')] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrv))
    (R.add_le_add (R.abs_nonneg _) (R.le_refl _))

/-- Combine: `A·(cD) + B·(dD) ≤ (Ac + Bd) D`. -/
theorem rv_comb (A B c d : Nat) (D : R) :
    R.Eqv (R.ofQ (mq A) * (R.ofQ (mq c) * D) + R.ofQ (mq B) * (R.ofQ (mq d) * D)) (R.ofQ (mq (A * c + B * d)) * D) :=
  RE.eqv [D] (e1 := .add (.mul (.const (mq A)) (.mul (.const (mq c)) (.var 0))) (.mul (.const (mq B)) (.mul (.const (mq d)) (.var 0))))
    (e2 := .mul (.const (mq (A * c + B * d))) (.var 0)) fun v => by qrv

theorem rv_scale_le {c c' : Nat} (h : c ≤ c') {X D : R} (hD : R.Le (R.ofQ 0) D) (hX : R.Le X (R.ofQ (mq c) * D)) :
    R.Le X (R.ofQ (mq c') * D) :=
  R.le_trans hX (R.mul_le_mul_nonneg (rv_mq_mono h) hD)

/-- `|x² − x'²| ≤ 2M |x − x'|`. -/
theorem rv_sq_lip (hx : InM M x) (hx' : InM M x') :
    R.Le (R.abs (x * x + -(x' * x'))) (R.ofQ (mq (M * 1 + M * 1)) * rvD t t' x x') := by
  have h1 : R.Le (R.abs (x + -x')) (R.ofQ (mq 1) * rvD t t' x x') :=
    R.le_trans (rvD_x t t' x x') (R.le_of_eqv (RE.eqv [rvD t t' x x'] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrv))
  exact R.le_trans (rv_lip_mul hx hx' h1 h1) (R.le_of_eqv (rv_comb M M 1 1 _))

/-- `|eᵗ − e^{t'}| ≤ C |t − t'|`. -/
theorem rv_exp_lip (ht : InM M t) (ht' : InM M t') :
    R.Le (R.abs (R.exp t + -R.exp t')) (R.ofQ (mq (Cbd (M + 2))) * rvD t t' x x') :=
  R.le_trans (R.exp_lip ht ht') (R.mul_le_mul_left' (rv_mq_nn _) (rvD_t t t' x x'))

/-- The Lipschitz constant of `q`. -/
abbrev rvLq (M : Nat) : Nat := 4 * ((M * M) * Cbd (M + 2) + eB M * (M * 1 + M * 1))

theorem rvq_lip (ht : InM M t) (ht' : InM M t') (hx : InM M x) (hx' : InM M x') :
    R.Le (R.abs (rvq t x + -rvq t' x')) (R.ofQ (mq (rvLq M)) * rvD t t' x x') := by
  have h1 := rv_lip_mul (rv_mul_bd hx hx) (rv_abs_exp_le ht') (rv_sq_lip (t := t) (t' := t') hx hx') (rv_exp_lip (x := x) (x' := x') ht ht')
  have h2 : R.Le (R.abs (x * x * R.exp t + -(x' * x' * R.exp t'))) (R.ofQ (mq ((M * M) * Cbd (M + 2) + eB M * (M * 1 + M * 1))) * rvD t t' x x') :=
    R.le_trans h1 (R.le_of_eqv (rv_comb _ _ _ _ _))
  have e : R.Eqv (rvq t x + -rvq t' x') (R.pi * (x * x * R.exp t + -(x' * x' * R.exp t'))) :=
    RE.eqv [R.pi, x, x', R.exp t, R.exp t']
      (e1 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 3)) (.neg (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.var 4))))
      (e2 := .mul (.var 0) (.add (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.neg (.mul (.mul (.var 2) (.var 2)) (.var 4)))))
      fun v => by qring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans
    (rmul_le2 rv_pi_bd h2 (rv_mq_nn _) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [rvD t t' x x'] (e1 := .mul (.const (mq 4)) (.mul (.const (mq ((M * M) * Cbd (M + 2) + eB M * (M * 1 + M * 1)))) (.var 0)))
    (e2 := .mul (.const (mq (rvLq M))) (.var 0)) fun v => by qrv

/-- The Lipschitz constant of `φ`. -/
abbrev rvLp (M : Nat) : Nat := 1 + rvLq M

theorem rvph_lip (ht : InM M t) (ht' : InM M t') (hx : InM M x) (hx' : InM M x') :
    R.Le (R.abs (rvph t x + -rvph t' x')) (R.ofQ (mq (rvLp M)) * rvD t t' x x') := by
  have e : R.Eqv (rvph t x + -rvph t' x') (R.ofQ (invSucc 1) * (t + -t') + -(rvq t x + -rvq t' x')) :=
    RE.eqv [t, t', rvq t x, rvq t' x']
      (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 2))) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.neg (.var 3)))))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1)))) (.neg (.add (.var 2) (.neg (.var 3)))))
      fun v => by qrv
  have h1 : R.Le (R.abs (R.ofQ (invSucc 1) * (t + -t'))) (R.ofQ (mq 1) * rvD t t' x x') :=
    R.le_trans (R.abs_mul_le_of (c := 1) (by unfold Q.Le; decide) (R.abs_ofQ_le (by unfold Q.Le Q.abs invSucc; decide)))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (rvD_t t t' x x'))
        (R.le_of_eqv (RE.eqv [rvD t t' x x'] (e1 := .mul (.const 1) (.var 0)) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrv)))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans
    (R.add_le_add h1 (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) (rvq_lip ht ht' hx hx'))) (R.le_of_eqv ?_)))
  exact RE.eqv [rvD t t' x x'] (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.mul (.const (mq (rvLq M))) (.var 0)))
    (e2 := .mul (.const (mq (rvLp M))) (.var 0)) fun v => by qrv

/-- The Lipschitz constant of `g`. -/
abbrev rvLg (M : Nat) : Nat := Cbd (rvMp M + 2) * rvLp M

theorem rvg_lip (ht : InM M t) (ht' : InM M t') (hx : InM M x) (hx' : InM M x') :
    R.Le (R.abs (rvg t x + -rvg t' x')) (R.ofQ (mq (rvLg M)) * rvD t t' x x') :=
  R.le_trans (R.exp_lip (rvph_bd ht hx) (rvph_bd ht' hx')) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn _)
    (rvph_lip ht ht' hx hx')) (R.le_of_eqv (RE.eqv [rvD t t' x x']
      (e1 := .mul (.const (mq (Cbd (rvMp M + 2)))) (.mul (.const (mq (rvLp M))) (.var 0)))
      (e2 := .mul (.const (mq (rvLg M))) (.var 0)) fun v => by qrv)))

/-- The Lipschitz constant of `f`. -/
abbrev rvLf (M : Nat) : Nat := M * rvLg M + eB (rvMp M) * 1

theorem rvf_lip (ht : InM M t) (ht' : InM M t') (hx : InM M x) (hx' : InM M x') :
    R.Le (R.abs (rvf t x + -rvf t' x')) (R.ofQ (mq (rvLf M)) * rvD t t' x x') := by
  have h1 : R.Le (R.abs (x + -x')) (R.ofQ (mq 1) * rvD t t' x x') :=
    R.le_trans (rvD_x t t' x x') (R.le_of_eqv (RE.eqv [rvD t t' x x'] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrv))
  exact R.le_trans (rv_lip_mul hx (rvg_bd ht' hx') h1 (rvg_lip ht ht' hx hx')) (R.le_of_eqv (rv_comb _ _ _ _ _))

/-- The Lipschitz constant of `H`. -/
abbrev rvLh (M : Nat) : Nat := (1 + 2 * rvBq M) * rvLg M + eB (rvMp M) * (2 * rvLq M)

theorem rvh_lip (ht : InM M t) (ht' : InM M t') (hx : InM M x) (hx' : InM M x') :
    R.Le (R.abs (rvh t x + -rvh t' x')) (R.ofQ (mq (rvLh M)) * rvD t t' x x') := by
  have hA : R.Le (R.abs (R.ofQ 1 + -(R.ofQ (mq 2) * rvq t x))) (R.ofQ (mq (1 + 2 * rvBq M))) :=
    rv_add_bd (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide)) (rv_neg_bd (rv_mul_bd (R.abs_ofQ_le
      (by unfold Q.Le Q.abs mq ofInt; decide)) (rvq_bd ht hx)))
  have e : R.Eqv (R.ofQ 1 + -(R.ofQ (mq 2) * rvq t x) + -(R.ofQ 1 + -(R.ofQ (mq 2) * rvq t' x')))
      (R.ofQ (mq 2) * -(rvq t x + -rvq t' x')) :=
    RE.eqv [rvq t x, rvq t' x']
      (e1 := .add (.add (.const 1) (.neg (.mul (.const (mq 2)) (.var 0)))) (.neg (.add (.const 1) (.neg (.mul (.const (mq 2)) (.var 1))))))
      (e2 := .mul (.const (mq 2)) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrv
  have hX : R.Le (R.abs (R.ofQ 1 + -(R.ofQ (mq 2) * rvq t x) + -(R.ofQ 1 + -(R.ofQ (mq 2) * rvq t' x'))))
      (R.ofQ (mq (2 * rvLq M)) * rvD t t' x x') :=
    R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (R.abs_ofQ_le
      (by unfold Q.Le Q.abs mq ofInt; decide))) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn _)
        (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) (rvq_lip ht ht' hx hx'))) (R.le_of_eqv (RE.eqv [rvD t t' x x']
          (e1 := .mul (.const (mq 2)) (.mul (.const (mq (rvLq M))) (.var 0)))
          (e2 := .mul (.const (mq (2 * rvLq M))) (.var 0)) fun v => by qrv))))
  exact R.le_trans (rv_lip_mul hA (rvg_bd ht' hx') hX (rvg_lip ht ht' hx hx')) (R.le_of_eqv (rv_comb _ _ _ _ _))

end Lip

/-! ## 4. Complex-valued forms, uniform continuity -/

theorem rv_ofR_mul (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) :=
  ⟨RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) fun v => by qrv,
    RE.eqv [x, y] (e1 := .const 0)
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) fun v => by qrv⟩

theorem rv_ofR_neg (x : R) : Eqv (ofR (-x)) (-ofR x) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv⟩

theorem rv_ofR_sub (a b : R) : Eqv (ofR a + -ofR b) (ofR (a + -b)) :=
  eqv_symm (eqv_trans (ofR_add' _ _) (add_respects (eqv_refl _) (rv_ofR_neg _)))

theorem rv_norm_sub (a b : R) : R.Eqv (norm (ofR a + -ofR b)) (R.abs (a + -b)) :=
  R.eqv_trans (norm_respects (rv_ofR_sub a b)) (norm_ofR _)

/-- `L D ≤ 1/(k+1)` for `D ≤ a + b`, `a, b ≤ 1/(2L(k+1) + 1)`. -/
theorem rv_lipq (L k : Nat) {D : R} {a b : R} (hD : R.Le D (a + b))
    (ha : R.Le a (R.ofQ (invSucc ((L + L) * (k + 1))))) (hb : R.Le b (R.ofQ (invSucc ((L + L) * (k + 1))))) :
    R.Le (R.ofQ (mq L) * D) (R.ofQ (invSucc k)) := by
  refine R.le_trans (R.mul_le_mul_left' (rv_mq_nn _) (R.le_trans hD (R.add_le_add ha hb))) (R.le_trans (R.le_of_eqv ?_)
    (R.ofQ_le (ofInt_mul_invSucc_le (S := L + L) (p := (L + L) * (k + 1)) (m := k) (Nat.le_succ _))))
  exact RE.eqv [] (e1 := .mul (.const (mq L)) (.add (.const (invSucc ((L + L) * (k + 1)))) (.const (invSucc ((L + L) * (k + 1))))))
    (e2 := .const (ofInt ((L + L : Nat) : Int) * invSucc ((L + L) * (k + 1)))) fun v => by qrv

/-- `L d ≤ 1/(k+1)` for `d ≤ 1/(L(k+1) + 1)`. -/
theorem rv_lipq1 (L k : Nat) {d : R} (hd : R.Le d (R.ofQ (invSucc (L * (k + 1))))) :
    R.Le (R.ofQ (mq L) * d) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_left' (rv_mq_nn _) hd) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq L)) (.const (invSucc (L * (k + 1)))))
    (e2 := .const (ofInt ((L : Nat) : Int) * invSucc (L * (k + 1)))) fun v => by qrv))
    (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))

/-- `H` as a complex function of `(t, x)`. -/
abbrev rvH (t x : R) : Cx := ofR (rvh t x)

/-- **`H` is jointly uniformly continuous on `[−M, M]²`.** -/
theorem rvH_uc2 (M : Nat) : UC2 rvH M (fun k => (rvLh M + rvLh M) * (k + 1)) := by
  intro k t t' x x' ht ht' hx hx' htt hxx
  exact R.le_of_eqv_of_le (rv_norm_sub _ _) (R.le_trans (rvh_lip ht ht' hx hx') (rv_lipq _ k (R.le_refl _) htt hxx))

/-- **UCI from a Lipschitz bound.** -/
theorem rv_uci_lip {G : R → Cx} {M L : Nat}
    (h : ∀ s s', InM M s → InM M s' → R.Le (norm (G s + -G s')) (R.ofQ (mq L) * R.abs (s + -s'))) :
    UCI G M (fun k => L * (k + 1)) := fun k s s' hs hs' hss =>
  R.le_trans (h s s' hs hs') (rv_lipq1 L k hss)

theorem rv_inM_q {q : Q} {M : Nat} (h : Q.Le (Q.abs q) (mq M)) : InM M (R.ofQ q) := R.abs_ofQ_le h

theorem rv_tri (a b c d : Cx) : Eqv ((a + -b) + -(c + -d)) ((a + -c) + -(b + -d)) :=
  CE.eqv [a, b, c, d] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3)))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 3))))) (fun v => by cering) (fun v => by cering)

theorem rv_two_bd {A B : Cx} {L : Nat} {d : R} (hA : R.Le (norm A) (R.ofQ (mq L) * d)) (hB : R.Le (norm B) (R.ofQ (mq L) * d)) :
    R.Le (norm (A + -B)) (R.ofQ (mq (L + L)) * d) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hA (R.le_of_eqv_of_le (norm_neg _) hB)) (R.le_of_eqv
    (RE.eqv [d] (e1 := .add (.mul (.const (mq L)) (.var 0)) (.mul (.const (mq L)) (.var 0)))
      (e2 := .mul (.const (mq (L + L))) (.var 0)) fun v => by qrv)))

theorem rvD_tt (t t' x : R) : R.Eqv (rvD t t' x x) (R.abs (t + -t')) :=
  R.eqv_trans (R.add_respects (R.eqv_refl _) (rabs_self_sub x))
    (RE.eqv [R.abs (t + -t')] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrv)

theorem rvD_xx (t x x' : R) : R.Eqv (rvD t t x x') (R.abs (x + -x')) :=
  R.eqv_trans (R.add_respects (rabs_self_sub t) (R.eqv_refl _))
    (RE.eqv [R.abs (x + -x')] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrv)

/-- `t ↦ f(t, x)`, Lipschitz. -/
theorem rvf_lip_t {M : Nat} {x t t' : R} (hx : InM M x) (ht : InM M t) (ht' : InM M t') :
    R.Le (norm (ofR (rvf t x) + -ofR (rvf t' x))) (R.ofQ (mq (rvLf M)) * R.abs (t + -t')) :=
  R.le_of_eqv_of_le (rv_norm_sub _ _) (R.le_trans (rvf_lip ht ht' hx hx) (R.le_of_eqv
    (R.mul_respects (R.eqv_refl _) (rvD_tt t t' x))))

/-- `x ↦ g(t, x)`, Lipschitz. -/
theorem rvg_lip_x {M : Nat} {t x x' : R} (ht : InM M t) (hx : InM M x) (hx' : InM M x') :
    R.Le (norm (ofR (rvg t x) + -ofR (rvg t x'))) (R.ofQ (mq (rvLg M)) * R.abs (x + -x')) :=
  R.le_of_eqv_of_le (rv_norm_sub _ _) (R.le_trans (rvg_lip ht ht hx hx') (R.le_of_eqv
    (R.mul_respects (R.eqv_refl _) (rvD_xx t x x'))))

/-- **`t ↦ f(t, x₂) − f(t, x₁)`** is uniformly continuous on `[−M, M]`. -/
theorem rvf_dif_uci {M : Nat} {x1 x2 : R} (h1 : InM M x1) (h2 : InM M x2) :
    UCI (fun t => ofR (rvf t x2) + -ofR (rvf t x1)) M (fun k => (rvLf M + rvLf M) * (k + 1)) :=
  rv_uci_lip fun s s' hs hs' => R.le_of_eqv_of_le (norm_respects (rv_tri _ _ _ _))
    (rv_two_bd (rvf_lip_t h2 hs hs') (rvf_lip_t h1 hs hs'))

/-- **`x ↦ g(T₂, x) − g(T₁, x)`** is uniformly continuous on `[−M, M]`. -/
theorem rvg_dif_uci {M : Nat} {T1 T2 : R} (h1 : InM M T1) (h2 : InM M T2) :
    UCI (fun x => ofR (rvg T2 x) + -ofR (rvg T1 x)) M (fun k => (rvLg M + rvLg M) * (k + 1)) :=
  rv_uci_lip fun s s' hs hs' => R.le_of_eqv_of_le (norm_respects (rv_tri _ _ _ _))
    (rv_two_bd (rvg_lip_x h2 hs hs') (rvg_lip_x h1 hs hs'))

/-! ## 5. The derivatives -/

theorem nb_mul {u v : Cx} {a b : Nat} (hu : R.Le (norm u) (R.ofQ (mq a))) (hv : R.Le (norm v) (R.ofQ (mq b))) :
    R.Le (norm (u * v)) (R.ofQ (mq (a * b))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hu hv (rv_mq_nn _) (norm_nonneg _)) (R.le_of_eqv (rv_mqmul a b)))

theorem nb_add {u v : Cx} {a b : Nat} (hu : R.Le (norm u) (R.ofQ (mq a))) (hv : R.Le (norm v) (R.ofQ (mq b))) :
    R.Le (norm (u + v)) (R.ofQ (mq (a + b))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hu hv) (R.le_of_eqv (rv_mqadd a b)))

theorem nb_one : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le norm_ofR_one (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem nb_zero : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide))

/-- `K(w) = A + B w²`. -/
abbrev rvK (A B w : Cx) : Cx := A + B * (w * w)

/-- `K′(w) = 0 + B (1·w + w·1)`. -/
abbrev rvKd (B w : Cx) : Cx := ofR (R.ofQ 0) + B * (ofR (R.ofQ 1) * w + w * ofR (R.ofQ 1))

/-- `F(z) = z e^{K(z)}`. -/
abbrev rvF (A B z : Cx) : Cx := z * exp (rvK A B z)

/-- `F′(z) = 1·e^{K(z)} + z (e^{K(z)} K′(z))`. -/
abbrev rvG (A B z : Cx) : Cx := ofR (R.ofQ 1) * exp (rvK A B z) + z * (exp (rvK A B z) * rvKd B z)

theorem rvF_hd (A B : Cx) (M : Nat) : ∃ ω, HasDerivOn (rvF A B) (rvG A B) M ω := by
  have hid := HasDerivOn.id M (fun _ => 0)
  have hsq := HasDerivOn.mul (B := M + M + 1) hid hid
    (fun _ _ hz hh => R.le_mq_up (nb_add hz hh) (by omega)) (fun _ hz => R.le_mq_up hz (by omega))
    (fun _ _ => R.le_mq_up nb_one (by omega)) (fun _ _ => R.le_mq_up nb_one (by omega))
  have hK := HasDerivOn.add (HasDerivOn.const A M (fun _ => 0)) (HasDerivOn.const_mul B (norm_le_cxM B) hsq)
  have hKb : ∀ z : Cx, R.Le (norm z) (R.ofQ (mq M)) →
      R.Le (norm (rvK A B z)) (R.ofQ (mq (cxM A + cxM B * (M * M) + 1))) :=
    fun z hz => R.le_mq_up (nb_add (norm_le_cxM A) (nb_mul (norm_le_cxM B) (nb_mul hz hz))) (by omega)
  have hKd : ∀ z : Cx, R.Le (norm z) (R.ofQ (mq M)) →
      R.Le (norm (rvKd B z)) (R.ofQ (mq (0 + cxM B * (1 * M + M * 1)))) :=
    fun z hz => nb_add nb_zero (nb_mul (norm_le_cxM B) (nb_add (nb_mul nb_one hz) (nb_mul hz nb_one)))
  have hC := HasDerivOn.comp (F := exp) (G := exp) (K := rvK A B) (GK := rvKd B)
    (B := cxB (cxM A + cxM B * (M * M) + 1) + (0 + cxM B * (1 * M + M * 1)))
    (Cx.exp_hasDeriv (cxM A + cxM B * (M * M) + 1)) hK (fun h => exp_respects h) hKb
    (fun _ hy => R.le_mq_up (norm_exp_le hy) (by omega)) (fun z hz => R.le_mq_up (hKd z hz) (by omega)) (by omega)
  have hE : ∀ z : Cx, R.Le (norm z) (R.ofQ (mq M)) →
      R.Le (norm (exp (rvK A B z))) (R.ofQ (mq (cxB (cxM A + cxM B * (M * M) + 1)))) :=
    fun z hz => norm_exp_le (hKb z hz)
  have hP := HasDerivOn.mul (B := (M + M) + cxB (cxM A + cxM B * (M * M) + 1) + 1 +
      cxB (cxM A + cxM B * (M * M) + 1) * (0 + cxM B * (1 * M + M * 1))) hid hC
    (fun _ _ hz hh => R.le_mq_up (nb_add hz hh) (by omega)) (fun z hz => R.le_mq_up (hE z hz) (by omega))
    (fun _ _ => R.le_mq_up nb_one (by omega)) (fun z hz => R.le_mq_up (nb_mul (hE z hz) (hKd z hz)) (by omega))
  exact ⟨_, hP⟩

/-- A derivative transported along a pointwise equality of the primitive. -/
theorem hasDerivRM_congrF {G G' g : R → Cx} {M : Nat} {ω : Nat → Nat} (hG : HasDerivRM G g M ω)
    (e : ∀ x, Eqv (G x) (G' x)) : HasDerivRM G' g M ω := fun k x h hx hh hs =>
  R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_symm (e _)) (neg_respects (eqv_symm (e _))))
    (eqv_refl _))) (hG k x h hx hh hs)

/-- `ofR φ(t, x) = ½·t − (π x²) eᵗ` in complex form. -/
theorem rv_ph_push (t x : R) : Eqv (ofR (rvph t x))
    (ofR (R.ofQ (invSucc 1)) * ofR t + -((ofR R.pi * (ofR x * ofR x)) * ofR (R.exp t))) := by
  unfold rvph rvq
  exact eqv_trans (ofR_add' _ _) (add_respects (rv_ofR_mul _ _) (eqv_trans (rv_ofR_neg _) (neg_respects
    (eqv_trans (rv_ofR_mul _ _) (mul_respects (eqv_trans (rv_ofR_mul _ _) (mul_respects (eqv_refl _) (rv_ofR_mul _ _)))
      (eqv_refl _))))))

theorem rv_g_push (t x : R) : Eqv (ofR (rvg t x)) (exp (ofR (rvph t x))) := eqv_symm (exp_ofR _)

/-- The parameters of the `x`-derivative. -/
abbrev rvA (t : R) : Cx := ofR (R.ofQ (invSucc 1)) * ofR t
abbrev rvB (t : R) : Cx := -(ofR R.pi * ofR (R.exp t))

theorem rvK_eqv (t x : R) : Eqv (rvK (rvA t) (rvB t) (ofR x)) (ofR (rvph t x)) :=
  eqv_symm (eqv_trans (rv_ph_push t x) (CE.eqv [ofR t, ofR R.pi, ofR x, ofR (R.exp t)]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.var 1) (.mul (.var 2) (.var 2))) (.var 3))))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.neg (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 2))))
    (fun v => by cering) (fun v => by cering)))

theorem rvE_eqv (t x : R) : Eqv (exp (rvK (rvA t) (rvB t) (ofR x))) (ofR (rvg t x)) :=
  eqv_trans (exp_respects (rvK_eqv t x)) (exp_ofR _)

theorem rvF_eqv (t x : R) : Eqv (rvF (rvA t) (rvB t) (ofR x)) (ofR (rvf t x)) :=
  eqv_symm (eqv_trans (rv_ofR_mul _ _) (mul_respects (eqv_refl _) (eqv_symm (rvE_eqv t x))))

theorem rvh_push (t x : R) : Eqv (ofR (rvh t x))
    ((ofR (R.ofQ 1) + -(ofR (R.ofQ (mq 2)) * ((ofR R.pi * (ofR x * ofR x)) * ofR (R.exp t)))) * ofR (rvg t x)) := by
  unfold rvh rvq
  exact eqv_trans (rv_ofR_mul _ _) (mul_respects (eqv_trans (ofR_add' _ _) (add_respects (eqv_refl _)
    (eqv_trans (rv_ofR_neg _) (neg_respects (eqv_trans (rv_ofR_mul _ _) (mul_respects (eqv_refl _)
      (eqv_trans (rv_ofR_mul _ _) (mul_respects (eqv_trans (rv_ofR_mul _ _) (mul_respects (eqv_refl _) (rv_ofR_mul _ _)))
        (eqv_refl _))))))))) (eqv_refl _))

theorem rvG_eqv (t x : R) : Eqv (rvG (rvA t) (rvB t) (ofR x)) (ofR (rvh t x)) := by
  refine eqv_trans ?_ (eqv_symm (rvh_push t x))
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (rvE_eqv t x)) (mul_respects (eqv_refl _)
    (mul_respects (rvE_eqv t x) (eqv_refl _)))) ?_
  exact CE.eqv [ofR (rvg t x), ofR R.pi, ofR x, ofR (R.exp t)]
    (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.var 2) (.mul (.var 0) (.add (.const 0)
      (.mul (.neg (.mul (.var 1) (.var 3))) (.add (.mul (.const 1) (.var 2)) (.mul (.var 2) (.const 1))))))))
    (e2 := .mul (.add (.const 1) (.neg (.mul (.const (mq 2)) (.mul (.mul (.var 1) (.mul (.var 2) (.var 2))) (.var 3)))))
      (.var 0)) (fun v => by cering) (fun v => by cering)

/-- **`∂ₓ f = H`** along `[−M, M]`, for every real `t`. -/
theorem rvf_derx (t : R) (M : Nat) : ∃ ω, HasDerivRM (fun x => ofR (rvf t x)) (fun x => ofR (rvh t x)) M ω := by
  obtain ⟨ω, hD⟩ := rvF_hd (rvA t) (rvB t) M
  have hFe : ∀ {z w : Cx}, Eqv z w → Eqv (rvF (rvA t) (rvB t) z) (rvF (rvA t) (rvB t) w) := fun e =>
    mul_respects e (exp_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects e e))))
  have hL : HasDerivRM (fun x => rvF (rvA t) (rvB t) (ofR x)) (fun x => rvG (rvA t) (rvB t) (ofR x)) M ω :=
    fun k x h hx hh hs => hD.line hFe ofR_add norm_ofR k x h hx hh hs
  exact ⟨ω, hasDerivRM_congrF (hasDerivRM_congr hL (fun x => rvG_eqv t x)) (fun x => rvF_eqv t x)⟩

/-- The parameters of the `t`-derivative: `g(·, x) = eE(½, −πx²)`. -/
abbrev rvc : Cx := ofR (R.ofQ (invSucc 1))
abbrev rva (x : R) : Cx := -(ofR R.pi * (ofR x * ofR x))

theorem rv_eE_eqv (t x : R) : Eqv (eE rvc (rva x) t) (ofR (rvg t x)) := by
  refine eqv_trans (exp_respects ?_) (eqv_symm (rv_g_push t x))
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR t))) (eqv_symm (eqv_trans (rv_ph_push t x) ?_))
  exact CE.eqv [ofR t, ofR R.pi, ofR x, ofR (R.exp t)]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.var 1) (.mul (.var 2) (.var 2))) (.var 3))))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.neg (.mul (.var 1) (.mul (.var 2) (.var 2)))) (.var 3)))
    (fun v => by cering) (fun v => by cering)

/-- The core identity `g (½·1 + (−u)) = ½ ((1 + −(2u)) g)`. -/
theorem rv_core (g u : Cx) : Eqv (g * (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 1) + -u))
    (ofR (R.ofQ (invSucc 1)) * ((ofR (R.ofQ 1) + -(ofR (R.ofQ (mq 2)) * u)) * g)) :=
  CE.eqv [g, u] (e1 := .mul (.var 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.neg (.var 1))))
    (e2 := .mul (.const (invSucc 1)) (.mul (.add (.const 1) (.neg (.mul (.const (mq 2)) (.var 1)))) (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem rv_negmul (a b c E : Cx) : Eqv (-(a * (b * c)) * E) (-((a * (b * c)) * E)) :=
  CE.eqv [a, b, c, E] (e1 := .mul (.neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.var 3))
    (e2 := .neg (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem rv_eEd_eqv (t x : R) : Eqv (eE rvc (rva x) t * eKdv rvc (rva x) (ofR t))
    (ofR (R.ofQ (invSucc 1)) * ofR (rvh t x)) := by
  refine eqv_trans (mul_respects (rv_eE_eqv t x) (add_respects (eqv_refl _)
    (eqv_trans (mul_respects (eqv_refl _) (exp_ofR t)) (rv_negmul _ _ _ _)))) ?_
  exact eqv_trans (rv_core _ _) (mul_respects (eqv_refl _) (eqv_symm (rvh_push t x)))

theorem rv_two_half (h : Cx) : Eqv (ofR (R.ofQ (mq 2)) * (ofR (R.ofQ (invSucc 1)) * h)) h :=
  CE.eqv [h] (e1 := .mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.var 0))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- **`2 ∂ₜ g = H`** along `[−M, M]`, for every real `x`. -/
theorem rvg_dert (x : R) (M : Nat) :
    ∃ ω, HasDerivRM (fun t => ofR (R.ofQ (mq 2)) * ofR (rvg t x)) (fun t => ofR (rvh t x)) M ω := by
  have hD := hasDerivRM_cmul (ofR (R.ofQ (mq 2))) (eE_hasDerivRM' rvc (rva x) M)
  have hD2 := hasDerivRM_congr hD (fun t => eqv_trans (mul_respects (eqv_refl _) (rv_eEd_eqv t x)) (rv_two_half _))
  exact ⟨_, hasDerivRM_congrF hD2 (fun t => mul_respects (eqv_refl _) (rv_eE_eqv t x))⟩

/-! ## 6. The rectangle identity -/

theorem rv_between {a b q : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (h1 : Q.Le a q) (h2 : Q.Le q b) : Q.Le (Q.abs q) (mq M) :=
  R.ofQ_le_reflect (R.abs_le_of_both (R.le_trans (R.ofQ_le h2) (R.le_trans (R.le_abs_self' _)
    (R.ofQ_le hb))) (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_trans (R.le_abs_self' _)
      (R.le_trans (R.le_of_eqv (TDLean.Constructive.R.abs_neg_eqv _)) (R.ofQ_le ha)))))

theorem rv_sub2 (A B : Cx) : Eqv (ofR (R.ofQ (mq 2)) * A + -(ofR (R.ofQ (mq 2)) * B)) (ofR (R.ofQ (mq 2)) * (A + -B)) :=
  CE.eqv [A, B] (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const (mq 2)) (.var 1))))
    (e2 := .mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)

/-- **The rectangle identity**: for rational `T₁ ≤ T₂`, `x₁ ≤ x₂` in `[−M, M]`,
`∫_{T₁}^{T₂} (f(t, x₂) − f(t, x₁)) dt = 2 ∫_{x₁}^{x₂} (g(T₂, x) − g(T₁, x)) dx`. -/
theorem rv_rect {M : Nat} (hM : 1 ≤ M) {T1 T2 x1 x2 : Q} (hT1 : Q.Le (Q.abs T1) (mq M)) (hT2 : Q.Le (Q.abs T2) (mq M))
    (hx1 : Q.Le (Q.abs x1) (mq M)) (hx2 : Q.Le (Q.abs x2) (mq M)) (hT : Q.Le T1 T2) (hx : Q.Le x1 x2) :
    Eqv (intI (fun t => ofR (rvf t (R.ofQ x2)) + -ofR (rvf t (R.ofQ x1))) (rvf_dif_uci (rv_inM_q hx1) (rv_inM_q hx2)) hT1 hT2)
      (ofR (R.ofQ (mq 2)) * intI (fun x => ofR (rvg (R.ofQ T2) x) + -ofR (rvg (R.ofQ T1) x))
        (rvg_dif_uci (rv_inM_q hT1) (rv_inM_q hT2)) hx1 hx2) := by
  have hF := rvH_uc2 M
  have fub := fubini_rect hF hT1 hT2 hx1 hx2
  have hL : Eqv (intI (fun t => ofR (rvf t (R.ofQ x2)) + -ofR (rvf t (R.ofQ x1))) (rvf_dif_uci (rv_inM_q hx1) (rv_inM_q hx2)) hT1 hT2)
      (intI (PhiF hF hx1 hx2) (PhiF_uci hF hx1 hx2) hT1 hT2) := by
    refine intI_congr_on _ _ _ _ _ _ hT fun q hq1 hq2 => ?_
    obtain ⟨ω, hD⟩ := rvf_derx (clM M (R.ofQ q)) M
    have e := intI_ftc (uc2_v hF (R.ofQ q)) hD (fun x y h => ofR_respects (rvf_resp (R.eqv_refl _) h)) hM hx1 hx2
    have hc := clM_fix (rv_inM_q (rv_between hT1 hT2 hq1 hq2))
    exact eqv_symm (eqv_trans e (add_respects (ofR_respects (rvf_resp hc (R.eqv_refl _)))
        (neg_respects (ofR_respects (rvf_resp hc (R.eqv_refl _))))))
  have hR : Eqv (intI (PsiF hF hT1 hT2) (PsiF_uci hF hT1 hT2) hx1 hx2)
      (intI (fun x => ofR (R.ofQ (mq 2)) * (ofR (rvg (R.ofQ T2) x) + -ofR (rvg (R.ofQ T1) x)))
        (uci_cmul _ (rvg_dif_uci (rv_inM_q hT1) (rv_inM_q hT2))) hx1 hx2) := by
    refine intI_congr_on _ _ _ _ _ _ hx fun q hq1 hq2 => ?_
    obtain ⟨ω, hD⟩ := rvg_dert (clM M (R.ofQ q)) M
    have e := intI_ftc (uc2_t hF (R.ofQ q)) hD
      (fun x y h => mul_respects (eqv_refl _) (ofR_respects (rvg_resp h (R.eqv_refl _)))) hM hT1 hT2
    have hc := clM_fix (rv_inM_q (rv_between hx1 hx2 hq1 hq2))
    exact eqv_trans e (eqv_trans (rv_sub2 _ _) (mul_respects (eqv_refl _) (add_respects
        (ofR_respects (rvg_resp (R.eqv_refl _) hc)) (neg_respects (ofR_respects (rvg_resp (R.eqv_refl _) hc))))))
  exact eqv_trans hL (eqv_trans fub (eqv_trans hR (intI_cmul _ _ _ _ _)))

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvh_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvh_lip

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvH_uc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvH_uc2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvf_derx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvf_derx

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvg_dert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvg_dert

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvf_dif_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvf_dif_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvg_dif_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvg_dif_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_rect
