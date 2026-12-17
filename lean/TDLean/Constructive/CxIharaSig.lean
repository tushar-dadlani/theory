/-
  TDLean.Constructive.CxIharaSig -- **one factor of the Ihara zeta: the σ-ladder** (Move 9, stage 3/4; W841).

  For `q = g + 1` and a rational `ρ` with `0 ≤ ρ` and `qρ ≤ 1` (think `ρ = q^{−2σ}`, `½ ≤ σ ≤ 1`), the zeros of
  `f(u) = 1 − λu + qu²` (`Cx.ihF`) all satisfy `|u|² ≥ ρ` iff `λ²ρ ≤ (1 + qρ)²`. With `ρ = q^{−2σ}` the right side is
  `|λ| ≤ q^σ + q^{1−σ}`; written with the rational `ρ` it is a decidable comparison once `λ` is.

  * **`Cx.ihs_sig_of_ram`**: `λ²ρ ≤ (1+qρ)²` ⇒ every zero has `|u|² ≥ ρ`. A zero with `|u|² < ρ` has
    `x(2qx − λ) = q|u|² − 1 ≤ −ε`, hence `y = 0`, and then `(ρ − x²)(1 − q²x²ρ) ≤ 0` with both factors `≥ ε`.
  * **`Cx.ihs_ram_of_sig`**: conversely. If `λ²ρ > (1+qρ)²` then `λ² > 4q`, the two real zeros `x± = (λ ± d)/(2q)`
    (`d = √(λ² − 4q)`) satisfy `(x₋² − ρ)(x₊² − ρ) = ((1+qρ)² − λ²ρ)/q² < 0`, which contradicts `x±² ≥ ρ`.
  * **`Cx.ihs_iff`**: the equivalence. At `ρ = 1/q` it is `Cx.ih_rh_iff_ram` again (W840).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIharaQuad
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **σ-RH for the factor**: every zero has `|u|² ≥ ρ` (`ρ = q^{−2σ}`). -/
def ihSig (g : Nat) (lam : R) (rho : Q) : Prop :=
  ∀ u : Cx, Eqv (ihF g lam u) (ofR (R.ofQ 0)) → R.Le (R.ofQ rho) (normSq u)

/-- **σ-Ramanujan for the eigenvalue**: `λ²ρ ≤ (1 + qρ)²`, i.e. `|λ| ≤ q^σ + q^{1−σ}` at `ρ = q^{−2σ}`. -/
def ihRamS (g : Nat) (lam : R) (rho : Q) : Prop :=
  R.Le (lam * lam * R.ofQ rho) ((R.ofQ 1 + R.ofQ (mq (g + 1)) * R.ofQ rho) * (R.ofQ 1 + R.ofQ (mq (g + 1)) * R.ofQ rho))

/-- `−xE = (1 − q|u|²) − Re f`. -/
theorem ihs_Ia (q rho lam x y : R) (n : Nat) :
    R.Eqv (-(x * ((q * (x + x)) + (-lam))))
      (((R.ofQ (1)) + (-(q * ((x * x) + (y * y))))) + (-(((R.ofQ (1)) + (-(lam * x))) + (q * ((x * x) + (-(y * y))))))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .neg (.mul (.var 3) (.add (.mul (.var 0) (.add (.var 3) (.var 3))) (.neg (.var 2)))))
    (e2 := .add (.add (.const (1)) (.neg (.mul (.var 0) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))))) (.neg (.add (.add (.const (1)) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 4) (.var 4))))))))
    fun v => by qrc

theorem ihs_Ib (q rho lam x y : R) (n : Nat) :
    R.Eqv ((R.ofQ (1)) + (-(q * ((x * x) + (y * y)))))
      ((R.ofQ (invSucc n)) + (((R.ofQ (1)) + (-(q * rho))) + (((q + (-(R.ofQ (1)))) * (R.ofQ (invSucc n))) + (q * ((rho + (-(R.ofQ (invSucc n)))) + (-((x * x) + (y * y)))))))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .add (.const (1)) (.neg (.mul (.var 0) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))))
    (e2 := .add (.const (invSucc n)) (.add (.add (.const (1)) (.neg (.mul (.var 0) (.var 1)))) (.add (.mul (.add (.var 0) (.neg (.const (1)))) (.const (invSucc n))) (.mul (.var 0) (.add (.add (.var 1) (.neg (.const (invSucc n)))) (.neg (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))))))))
    fun v => by qrc

theorem ihs_Ic (q rho lam x y : R) (n : Nat) :
    R.Eqv ((x * ((q * (x + x)) + (-lam))) * y)
      (x * ((-(lam * y)) + (q * ((x * y) + (y * x))))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .mul (.mul (.var 3) (.add (.mul (.var 0) (.add (.var 3) (.var 3))) (.neg (.var 2)))) (.var 4))
    (e2 := .mul (.var 3) (.add (.neg (.mul (.var 2) (.var 4))) (.mul (.var 0) (.add (.mul (.var 3) (.var 4)) (.mul (.var 4) (.var 3))))))
    fun v => by qrc

theorem ihs_Id (q rho lam x y : R) (n : Nat) :
    R.Eqv (((R.ofQ (1)) + (-(lam * x))) + (q * (x * x)))
      ((((R.ofQ (1)) + (-(lam * x))) + (q * ((x * x) + (-(y * y))))) + (q * (y * y))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .add (.add (.const (1)) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 0) (.mul (.var 3) (.var 3))))
    (e2 := .add (.add (.add (.const (1)) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 4) (.var 4)))))) (.mul (.var 0) (.mul (.var 4) (.var 4))))
    fun v => by qrc

theorem ihs_Ie (q rho lam x y : R) (n : Nat) :
    R.Eqv ((lam * lam) * (x * x))
      ((((R.ofQ (1)) + (q * (x * x))) * ((R.ofQ (1)) + (q * (x * x)))) + ((((R.ofQ (1)) + (-(lam * x))) + (q * (x * x))) * ((((R.ofQ (1)) + (-(lam * x))) + (q * (x * x))) + (-(((R.ofQ (1)) + (q * (x * x))) + ((R.ofQ (1)) + (q * (x * x)))))))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .mul (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
    (e2 := .add (.mul (.add (.const (1)) (.mul (.var 0) (.mul (.var 3) (.var 3)))) (.add (.const (1)) (.mul (.var 0) (.mul (.var 3) (.var 3))))) (.mul (.add (.add (.const (1)) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 0) (.mul (.var 3) (.var 3)))) (.add (.add (.add (.const (1)) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 0) (.mul (.var 3) (.var 3)))) (.neg (.add (.add (.const (1)) (.mul (.var 0) (.mul (.var 3) (.var 3)))) (.add (.const (1)) (.mul (.var 0) (.mul (.var 3) (.var 3)))))))))
    fun v => by qrc

/-- `(1+qρ)²t − λ²ρt = −(ρ−t)(1−q²tρ) + ρ((1+qt)² − λ²t)`. -/
theorem ihs_If (q rho lam x y : R) (n : Nat) :
    R.Eqv (((((R.ofQ (1)) + (q * rho)) * ((R.ofQ (1)) + (q * rho))) * (x * x)) + (-(((lam * lam) * rho) * (x * x))))
      ((-((rho + (-(x * x))) * ((R.ofQ (1)) + (-(((q * q) * (x * x)) * rho))))) + (rho * ((((R.ofQ (1)) + (q * (x * x))) * ((R.ofQ (1)) + (q * (x * x)))) + (-((lam * lam) * (x * x)))))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .add (.mul (.mul (.add (.const (1)) (.mul (.var 0) (.var 1))) (.add (.const (1)) (.mul (.var 0) (.var 1)))) (.mul (.var 3) (.var 3))) (.neg (.mul (.mul (.mul (.var 2) (.var 2)) (.var 1)) (.mul (.var 3) (.var 3)))))
    (e2 := .add (.neg (.mul (.add (.var 1) (.neg (.mul (.var 3) (.var 3)))) (.add (.const (1)) (.neg (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 3) (.var 3))) (.var 1)))))) (.mul (.var 1) (.add (.mul (.add (.const (1)) (.mul (.var 0) (.mul (.var 3) (.var 3)))) (.add (.const (1)) (.mul (.var 0) (.mul (.var 3) (.var 3))))) (.neg (.mul (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))))
    fun v => by qrc

theorem ihs_Ig (q rho lam x y : R) (n : Nat) :
    R.Eqv (rho + (-(x * x)))
      ((R.ofQ (invSucc n)) + (((rho + (-(R.ofQ (invSucc n)))) + (-((x * x) + (y * y)))) + (y * y))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .add (.var 1) (.neg (.mul (.var 3) (.var 3))))
    (e2 := .add (.const (invSucc n)) (.add (.add (.add (.var 1) (.neg (.const (invSucc n)))) (.neg (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))) (.mul (.var 4) (.var 4))))
    fun v => by qrc

theorem ihs_Ig2 (q rho lam x y : R) (n : Nat) :
    R.Eqv (rho + (-(R.ofQ (invSucc n))))
      ((x * x) + (((rho + (-(R.ofQ (invSucc n)))) + (-((x * x) + (y * y)))) + (y * y))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .add (.var 1) (.neg (.const (invSucc n))))
    (e2 := .add (.mul (.var 3) (.var 3)) (.add (.add (.add (.var 1) (.neg (.const (invSucc n)))) (.neg (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))) (.mul (.var 4) (.var 4))))
    fun v => by qrc

theorem ihs_Ih (q rho lam x y : R) (n : Nat) :
    R.Eqv ((R.ofQ (1)) + (-(((q * q) * (x * x)) * rho)))
      ((R.ofQ (invSucc n)) + (((R.ofQ (1)) + (-(q * rho))) + (((q + (-(R.ofQ (1)))) * (R.ofQ (invSucc n))) + ((q * ((rho + (-(R.ofQ (invSucc n)))) + (-(x * x)))) + ((q * (x * x)) * ((R.ofQ (1)) + (-(q * rho)))))))) :=
  RE.eqv [q, rho, lam, x, y] (e1 := .add (.const (1)) (.neg (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 3) (.var 3))) (.var 1))))
    (e2 := .add (.const (invSucc n)) (.add (.add (.const (1)) (.neg (.mul (.var 0) (.var 1)))) (.add (.mul (.add (.var 0) (.neg (.const (1)))) (.const (invSucc n))) (.add (.mul (.var 0) (.add (.add (.var 1) (.neg (.const (invSucc n)))) (.neg (.mul (.var 3) (.var 3))))) (.mul (.mul (.var 0) (.mul (.var 3) (.var 3))) (.add (.const (1)) (.neg (.mul (.var 0) (.var 1)))))))))
    fun v => by qrc

theorem ihs_Iq (q : R) :
    R.Eqv q
      ((R.ofQ (0)) + ((q + (-(R.ofQ (1)))) + (R.ofQ (1)))) :=
  RE.eqv [q] (e1 := .var 0)
    (e2 := .add (.const (0)) (.add (.add (.var 0) (.neg (.const (1)))) (.const (1))))
    fun v => by qrc

theorem ihs_Ii (a b i : R) :
    R.Eqv (a * b)
      ((i * i) + (((a + (-i)) * b) + (i * (b + (-i))))) :=
  RE.eqv [a, b, i] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.var 2) (.var 2)) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 1)) (.mul (.var 2) (.add (.var 1) (.neg (.var 2))))))
    fun v => by qrc

theorem ihs_J0 (g : Nat) (lam rho d : R) :
    R.Eqv (((lam * lam) * rho) + (-(((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho)) * ((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho)))))
      ((((lam * lam) + (-(R.ofQ (mq (4 * (g + 1)))))) * rho) + (-(((R.ofQ (1)) + (-((R.ofQ (mq (g + 1))) * rho))) * ((R.ofQ (1)) + (-((R.ofQ (mq (g + 1))) * rho)))))) :=
  RE.eqv [lam, rho, d] (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.neg (.mul (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1))) (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1))))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.const (mq (4 * (g + 1)))))) (.var 1)) (.neg (.mul (.add (.const (1)) (.neg (.mul (.const (mq (g + 1))) (.var 1)))) (.add (.const (1)) (.neg (.mul (.const (mq (g + 1))) (.var 1)))))))
    fun v => by qrc

theorem ihs_J0d (g : Nat) (lam rho d : R) (n : Nat) :
    R.Eqv (R.ofQ (invSucc (2 * n + 1)))
      (((R.ofQ (invSucc (2 * n + 1))) * rho) + ((R.ofQ (invSucc (2 * n + 1))) * (((R.ofQ (1)) + (-((R.ofQ (mq (g + 1))) * rho))) + ((R.ofQ (mq g)) * rho)))) :=
  RE.eqv [lam, rho, d] (e1 := .const (invSucc (2 * n + 1)))
    (e2 := .add (.mul (.const (invSucc (2 * n + 1))) (.var 1)) (.mul (.const (invSucc (2 * n + 1))) (.add (.add (.const (1)) (.neg (.mul (.const (mq (g + 1))) (.var 1)))) (.mul (.const (mq g)) (.var 1)))))
    fun v => by qrc

/-- `(x₋² − ρ)(x₊² − ρ) = ((1+qρ)² − λ²ρ)/q² + δ·(…)`, `δ = d² − (λ² − 4q)`. -/
theorem ihs_J1 (g : Nat) (lam rho d : R) :
    R.Eqv ((((((lam + (-d)) * (R.ofQ (invSucc (2 * g + 1)))) * ((lam + (-d)) * (R.ofQ (invSucc (2 * g + 1))))) + ((R.ofQ (0)) * (R.ofQ (0)))) + (-rho)) * (((((lam + (-(-d))) * (R.ofQ (invSucc (2 * g + 1)))) * ((lam + (-(-d))) * (R.ofQ (invSucc (2 * g + 1))))) + ((R.ofQ (0)) * (R.ofQ (0)))) + (-rho)))
      (((R.ofQ (invSucc g * invSucc g)) * ((((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho)) * ((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho))) + (-((lam * lam) * rho)))) + (((d * d) + (-((lam * lam) + (-(R.ofQ (mq (4 * (g + 1)))))))) * (((R.ofQ (invSucc (2 * g + 1) * invSucc (2 * g + 1) * invSucc (2 * g + 1) * invSucc (2 * g + 1))) * (((d * d) + (-((lam * lam) + (-(R.ofQ (mq (4 * (g + 1)))))))) + (-(R.ofQ (mq (8 * (g + 1))))))) + (-(rho * (R.ofQ (mq 2 * invSucc (2 * g + 1) * invSucc (2 * g + 1)))))))) :=
  RE.eqv [lam, rho, d] (e1 := .mul (.add (.add (.mul (.mul (.add (.var 0) (.neg (.var 2))) (.const (invSucc (2 * g + 1)))) (.mul (.add (.var 0) (.neg (.var 2))) (.const (invSucc (2 * g + 1))))) (.mul (.const (0)) (.const (0)))) (.neg (.var 1))) (.add (.add (.mul (.mul (.add (.var 0) (.neg (.neg (.var 2)))) (.const (invSucc (2 * g + 1)))) (.mul (.add (.var 0) (.neg (.neg (.var 2)))) (.const (invSucc (2 * g + 1))))) (.mul (.const (0)) (.const (0)))) (.neg (.var 1))))
    (e2 := .add (.mul (.const (invSucc g * invSucc g)) (.add (.mul (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1))) (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1)))) (.neg (.mul (.mul (.var 0) (.var 0)) (.var 1))))) (.mul (.add (.mul (.var 2) (.var 2)) (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.const (mq (4 * (g + 1)))))))) (.add (.mul (.const (invSucc (2 * g + 1) * invSucc (2 * g + 1) * invSucc (2 * g + 1) * invSucc (2 * g + 1))) (.add (.add (.mul (.var 2) (.var 2)) (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.const (mq (4 * (g + 1)))))))) (.neg (.const (mq (8 * (g + 1))))))) (.neg (.mul (.var 1) (.const (mq 2 * invSucc (2 * g + 1) * invSucc (2 * g + 1))))))))
    fun v => by qrc

theorem ihs_J2 (g : Nat) (lam rho d : R) :
    R.Eqv (((R.ofQ (invSucc g * invSucc g)) * ((((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho)) * ((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho))) + (-((lam * lam) * rho)))) + ((R.ofQ (invSucc g * invSucc g)) * (((lam * lam) * rho) + (-(((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho)) * ((R.ofQ (1)) + ((R.ofQ (mq (g + 1))) * rho)))))))
      (R.ofQ (0)) :=
  RE.eqv [lam, rho, d] (e1 := .add (.mul (.const (invSucc g * invSucc g)) (.add (.mul (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1))) (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1)))) (.neg (.mul (.mul (.var 0) (.var 0)) (.var 1))))) (.mul (.const (invSucc g * invSucc g)) (.add (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.neg (.mul (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1))) (.add (.const (1)) (.mul (.const (mq (g + 1))) (.var 1))))))))
    (e2 := .const (0))
    fun v => by qrc

theorem ihs_le_of_eq_add {L M N : R} (h : R.Eqv M (L + N)) (hN : R.Le (R.ofQ 0) N) : R.Le L M :=
  R.le_trans (R.le_of_eqv (RE.eqv [L] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl L) hN) (R.le_of_eqv (R.eqv_symm h)))

theorem ihs_add_neg0 {X B : R} (h : R.Eqv B (R.ofQ 0)) : R.Eqv (X + -B) X :=
  R.eqv_trans (R.add_respects (R.eqv_refl X) (R.neg_respects h))
    (RE.eqv [X] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)

theorem ihs_mul0 {X B : R} (h : R.Eqv B (R.ofQ 0)) : R.Eqv (X * B) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl X) h) (RE.eqv [X] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qrc)

theorem ihs_sub_self {X Y : R} (h : R.Eqv X Y) : R.Eqv (Y + -X) (R.ofQ 0) :=
  R.eqv_trans (R.add_respects (R.eqv_refl Y) (R.neg_respects h))
    (RE.eqv [Y] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)

theorem ihs_add_zmul (X W : R) : R.Eqv (X + R.ofQ 0 * W) X :=
  RE.eqv [X, W] (e1 := .add (.var 0) (.mul (.const 0) (.var 1))) (e2 := .var 0) fun v => by qrc

theorem ihs_nonpos {Z : R} (h : R.Le (R.ofQ 0) (-Z)) : R.Le Z (R.ofQ 0) :=
  ihs_le_of_eq_add (RE.eqv [Z] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc) h

theorem ihs_sub_le {Z W : R} (hW : R.Le (R.ofQ 0) W) : R.Le (Z + -W) Z :=
  ihs_le_of_eq_add (RE.eqv [Z, W] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrc) hW

theorem ihs_eps_sq (n : Nat) (h : R.Le (R.ofQ (invSucc n) * R.ofQ (invSucc n)) (R.ofQ 0)) : False := by
  have h2 := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n * invSucc n))
    (e2 := .mul (.const (invSucc n)) (.const (invSucc n))) fun v => by qrc)) h)
  unfold Q.Le invSucc at h2
  simp only [mul_num, mul_den] at h2
  exact absurd h2 (by show ¬ ((1 : Nat) : Int) ≤ 0 * _; simp)

theorem ihs_inv_lt (n : Nat) (h : R.Le (R.ofQ (invSucc n)) (R.ofQ (invSucc (2 * n + 1)))) : False := by
  have hA : R.Eqv (R.ofQ (invSucc (2 * n + 1)))
      (R.ofQ (invSucc (2 * n + 1)) + R.ofQ (invSucc (2 * n + 1)) + -R.ofQ (invSucc (2 * n + 1))) :=
    RE.eqv [] (e1 := .const (invSucc (2 * n + 1)))
      (e2 := .add (.add (.const (invSucc (2 * n + 1))) (.const (invSucc (2 * n + 1)))) (.neg (.const (invSucc (2 * n + 1)))))
      fun v => by qrc
  have hB : R.Eqv (R.ofQ (invSucc (2 * n + 1)) + R.ofQ (invSucc (2 * n + 1))) (R.ofQ (invSucc n)) :=
    RE.eqv [] (e1 := .add (.const (invSucc (2 * n + 1))) (.const (invSucc (2 * n + 1)))) (e2 := .const (invSucc n))
      fun v => by qrc
  have hC : R.Eqv (R.ofQ (invSucc (2 * n + 1)) + -R.ofQ (invSucc (2 * n + 1))) (R.ofQ 0) :=
    RE.eqv [] (e1 := .add (.const (invSucc (2 * n + 1))) (.neg (.const (invSucc (2 * n + 1))))) (e2 := .const 0)
      fun v => by qrc
  have h1 : R.Le (R.ofQ (invSucc (2 * n + 1))) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv hA) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv hB) h) (R.le_refl _))
      (R.le_of_eqv hC))
  have h2 := R.ofQ_le_reflect h1
  unfold Q.Le invSucc at h2
  exact absurd h2 (by show ¬ ((1 : Nat) : Int) ≤ 0 * _; simp)

theorem ihs_pos_contra (g n : Nat)
    (h : R.Le (R.ofQ (invSucc g * invSucc g) * R.ofQ (invSucc n)) (R.ofQ 0)) : False := by
  have h2 := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc g * invSucc g * invSucc n))
    (e2 := .mul (.const (invSucc g * invSucc g)) (.const (invSucc n))) fun v => by qrc)) h)
  unfold Q.Le invSucc at h2
  simp only [mul_num, mul_den] at h2
  exact absurd h2 (by show ¬ ((1 : Nat) : Int) ≤ 0 * _; simp)

/-- The core of `σ-Ramanujan ⇒ σ-RH`, in real variables. -/
theorem ihs_sigC {q rho lam x y : R} {n : Nat}
    (hq : R.Le (R.ofQ 0) (q + -R.ofQ 1)) (hqr : R.Le (R.ofQ 0) (R.ofQ 1 + -(q * rho)))
    (hB : R.Eqv (R.ofQ 1 + -(lam * x) + q * (x * x + -(y * y))) (R.ofQ 0))
    (hA : R.Eqv (-(lam * y) + q * (x * y + y * x)) (R.ofQ 0))
    (hs : R.Le (x * x + y * y) (rho + -R.ofQ (invSucc n)))
    (hR : R.Le (lam * lam * rho) ((R.ofQ 1 + q * rho) * (R.ofQ 1 + q * rho))) : False := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (invSucc_nonneg n)
  have hq0 : R.Le (R.ofQ 0) q := ihs_le_of_eq_add (ihs_Iq q) (R.add_nonneg' hq (R.ofQ_le (by decide)))
  have hsn : R.Le (R.ofQ 0) ((rho + -R.ofQ (invSucc n)) + -(x * x + y * y)) := R.sub_nonneg hs
  -- `−xE ≥ ε`
  have hS : R.Le (R.ofQ (invSucc n)) (R.ofQ 1 + -(q * (x * x + y * y))) :=
    ihs_le_of_eq_add (ihs_Ib q rho lam x y n)
      (R.add_nonneg' hqr (R.add_nonneg' (R.mul_nonneg hq hi0) (R.mul_nonneg hq0 hsn)))
  have hp : R.Le (R.ofQ (invSucc n)) (R.abs (x * (q * (x + x) + -lam))) :=
    R.le_trans hS (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (ihs_Ia q rho lam x y n) (ihs_add_neg0 hB))))
      (R.neg_le_abs _))
  -- `y = 0`
  have hy : R.Eqv y (R.ofQ 0) := ih_zero_of_mul_apart hp (R.eqv_trans (ihs_Ic q rho lam x y n) (ihs_mul0 hA))
  have hyy : R.Eqv (y * y) (R.ofQ 0) := ihs_mul0 hy
  have hF0 : R.Eqv (R.ofQ 1 + -(lam * x) + q * (x * x)) (R.ofQ 0) := by
    refine R.eqv_trans (ihs_Id q rho lam x y n) (R.eqv_trans (R.add_respects hB (ihs_mul0 hyy)) ?_)
    exact RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide
  have hlt : R.Eqv (lam * lam * (x * x)) ((R.ofQ 1 + q * (x * x)) * (R.ofQ 1 + q * (x * x))) := by
    refine R.eqv_trans (ihs_Ie q rho lam x y n) ?_
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects hF0 (R.eqv_refl _))) (ihs_add_zmul _ _)
  -- `(ρ − t)(1 − q²tρ) ≤ 0`
  have hW := R.sub_nonneg (R.mul_le_mul_nonneg hR (R.mul_self_nonneg x))
  have hab : R.Le ((rho + -(x * x)) * (R.ofQ 1 + -(q * q * (x * x) * rho))) (R.ofQ 0) := by
    refine ihs_nonpos (R.le_trans hW (R.le_of_eqv (R.eqv_trans (ihs_If q rho lam x y n) ?_)))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (ihs_mul0 (ihs_sub_self hlt))) ?_
    generalize (rho + -(x * x)) * (R.ofQ 1 + -(q * q * (x * x) * rho)) = Z
    exact RE.eqv [Z] (e1 := .add (.neg (.var 0)) (.const 0)) (e2 := .neg (.var 0)) fun v => by qrc
  -- both factors are `≥ ε`
  have ha : R.Le (R.ofQ (invSucc n)) (rho + -(x * x)) :=
    ihs_le_of_eq_add (ihs_Ig q rho lam x y n) (R.add_nonneg' hsn (R.mul_self_nonneg y))
  have ht : R.Le (x * x) (rho + -R.ofQ (invSucc n)) :=
    ihs_le_of_eq_add (ihs_Ig2 q rho lam x y n) (R.add_nonneg' hsn (R.mul_self_nonneg y))
  have hb : R.Le (R.ofQ (invSucc n)) (R.ofQ 1 + -(q * q * (x * x) * rho)) :=
    ihs_le_of_eq_add (ihs_Ih q rho lam x y n) (R.add_nonneg' hqr (R.add_nonneg' (R.mul_nonneg hq hi0)
      (R.add_nonneg' (R.mul_nonneg hq0 (R.sub_nonneg ht)) (R.mul_nonneg (R.mul_nonneg hq0 (R.mul_self_nonneg x)) hqr))))
  have hii := ihs_le_of_eq_add (ihs_Ii _ _ _) (R.add_nonneg' (R.mul_nonneg (R.sub_nonneg ha) (R.le_trans hi0 hb))
    (R.mul_nonneg hi0 (R.sub_nonneg hb)))
  exact ihs_eps_sq n (R.le_trans hii hab)

/-- A strict upper bound with a rational gap. -/
theorem ihs_lt_gap' {c : Q} {y : R} (h : R.Lt y (R.ofQ c)) : R.Le y (R.ofQ c + -R.ofQ (invSucc h.n)) := by
  refine R.le_trans (seq_hi' y h.n) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv [] (e1 := .const (c + -invSucc h.n))
    (e2 := .add (.const c) (.neg (.const (invSucc h.n)))) fun v => Q.eqv_refl _)))
  have w := Q.le_of_lt h.witness
  change Q.Le (y.seq h.n + (invSucc h.n + invSucc h.n)) c at w
  generalize y.seq h.n = s at w ⊢
  generalize invSucc h.n = i at w ⊢
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (s + i) ((s + (i + i)) + -i) by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)) (Q.add_le_add w (Q.le_refl _))

/-- **σ-Ramanujan ⇒ σ-RH for the factor.** -/
theorem ihs_sig_of_ram {g : Nat} {lam : R} {rho : Q} (h1 : Q.Le (mq (g + 1) * rho) 1) (h : ihRamS g lam rho) :
    ihSig g lam rho := by
  intro u hu
  refine R.le_of_not_lt fun hlt => ?_
  have hs := ihs_lt_gap' hlt
  generalize hlt.n = n at hs
  have hq : R.Le (R.ofQ 0) (R.ofQ (mq (g + 1)) + -R.ofQ 1) :=
    R.le_trans (R.ofQ_le (ofInt_nonneg g)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq g))
      (e2 := .add (.const (mq (g + 1))) (.neg (.const 1))) fun v => by qrc))
  have hqr : R.Le (R.ofQ 0) (R.ofQ 1 + -(R.ofQ (mq (g + 1)) * R.ofQ rho)) :=
    R.sub_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (g + 1))) (.const rho))
      (e2 := .const (mq (g + 1) * rho)) fun v => by qrc)) (R.ofQ_le h1))
  have hB : R.Eqv (R.ofQ 1 + -(lam * u.re) + R.ofQ (mq (g + 1)) * (u.re * u.re + -(u.im * u.im))) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [lam, u.re, u.im]
      (e1 := .add (.add (.const 1) (.neg (.mul (.var 0) (.var 1)))) (.mul (.const (mq (g + 1)))
        (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2))))))
      (e2 := .add (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
        (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))
          (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1)))))))
      fun v => by qrc) hu.1
  have hA : R.Eqv (-(lam * u.im) + R.ofQ (mq (g + 1)) * (u.re * u.im + u.im * u.re)) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [lam, u.re, u.im]
      (e1 := .add (.neg (.mul (.var 0) (.var 2))) (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 2))
        (.mul (.var 2) (.var 1)))))
      (e2 := .add (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))))
        (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1))))
          (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))))
      fun v => by qrc) hu.2
  exact ihs_sigC hq hqr hB hA hs h

/-- `λ²ρ > (1+qρ)²` forces `λ² − 4q ≥ ε/2`. -/
theorem ihs_P_pos {g n : Nat} {lam : R} {rho : Q} (h0 : Q.Le 0 rho) (h1 : Q.Le (mq (g + 1) * rho) 1)
    (hg : R.Le (R.ofQ (invSucc n)) (lam * lam * R.ofQ rho +
      -((R.ofQ 1 + R.ofQ (mq (g + 1)) * R.ofQ rho) * (R.ofQ 1 + R.ofQ (mq (g + 1)) * R.ofQ rho)))) :
    R.Le (R.ofQ (invSucc (2 * n + 1))) (lam * lam + -R.ofQ (mq (4 * (g + 1)))) := by
  refine R.le_of_not_lt fun hlt => ?_
  have hP := R.le_of_lt hlt
  have hr0 : R.Le (R.ofQ 0) (R.ofQ rho) := R.ofQ_le h0
  have hqr : R.Le (R.ofQ 0) (R.ofQ 1 + -(R.ofQ (mq (g + 1)) * R.ofQ rho)) :=
    R.sub_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (g + 1))) (.const rho))
      (e2 := .const (mq (g + 1) * rho)) fun v => by qrc)) (R.ofQ_le h1))
  have e1 := R.le_trans hg (R.le_of_eqv (ihs_J0 g lam (R.ofQ rho) (R.ofQ 0)))
  have e2 := R.le_trans e1 (ihs_sub_le (R.mul_self_nonneg _))
  have e3 := R.le_trans e2 (R.mul_le_mul_nonneg hP hr0)
  have e4 : R.Le (R.ofQ (invSucc (2 * n + 1)) * R.ofQ rho) (R.ofQ (invSucc (2 * n + 1))) :=
    ihs_le_of_eq_add (ihs_J0d g lam (R.ofQ rho) (R.ofQ 0) n) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
      (R.add_nonneg' hqr (R.mul_nonneg (R.ofQ_le (ofInt_nonneg g)) hr0)))
  exact ihs_inv_lt n (R.le_trans e3 e4)

/-- The contradiction for `σ-RH ⇒ σ-Ramanujan`. -/
theorem ihs_ramC {g n : Nat} {lam d : R} {rho : Q} (h : ihSig g lam rho)
    (hd : R.Eqv (d * d) (lam * lam + -R.ofQ (mq (4 * (g + 1)))))
    (hg : R.Le (R.ofQ (invSucc n)) (lam * lam * R.ofQ rho +
      -((R.ofQ 1 + R.ofQ (mq (g + 1)) * R.ofQ rho) * (R.ofQ 1 + R.ofQ (mq (g + 1)) * R.ofQ rho)))) : False := by
  have hd' : R.Eqv (-d * -d) (lam * lam + -R.ofQ (mq (4 * (g + 1)))) :=
    R.eqv_trans (RE.eqv [d] (e1 := .mul (.neg (.var 0)) (.neg (.var 0))) (e2 := .mul (.var 0) (.var 0)) fun v => by qrc) hd
  have hm : R.Le (R.ofQ rho) ((lam + -d) * R.ofQ (invSucc (2 * g + 1)) * ((lam + -d) * R.ofQ (invSucc (2 * g + 1))) +
      R.ofQ 0 * R.ofQ 0) := h (ofR ((lam + -d) * R.ofQ (invSucc (2 * g + 1)))) (ih_root g lam d hd)
  have hp : R.Le (R.ofQ rho) ((lam + -(-d)) * R.ofQ (invSucc (2 * g + 1)) *
      ((lam + -(-d)) * R.ofQ (invSucc (2 * g + 1))) + R.ofQ 0 * R.ofQ 0) :=
    h (ofR ((lam + -(-d)) * R.ofQ (invSucc (2 * g + 1)))) (ih_root g lam (-d) hd')
  have hprod := R.le_trans (R.mul_nonneg (R.sub_nonneg hm) (R.sub_nonneg hp)) (R.le_of_eqv (ihs_J1 g lam (R.ofQ rho) d))
  have hdel : R.Eqv (d * d + -(lam * lam + -R.ofQ (mq (4 * (g + 1))))) (R.ofQ 0) := ihs_sub_self (R.eqv_symm hd)
  have hz := R.le_trans hprod (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.mul_respects hdel (R.eqv_refl _))) (ihs_add_zmul _ _)))
  have hc := R.mul_le_mul_ofQ (show Q.Le 0 (invSucc g * invSucc g) from Q.mul_nonneg (invSucc_nonneg g) (invSucc_nonneg g)) hg
  have hsum := R.add_le_add hz hc
  refine ihs_pos_contra g n (R.le_trans ?_ (R.le_trans hsum (R.le_of_eqv (ihs_J2 g lam (R.ofQ rho) d))))
  exact R.le_of_eqv (RE.eqv [R.ofQ (invSucc g * invSucc g) * R.ofQ (invSucc n)] (e1 := .var 0)
    (e2 := .add (.const 0) (.var 0)) fun v => by qrc)

/-- **σ-RH for the factor ⇒ σ-Ramanujan.** -/
theorem ihs_ram_of_sig {g : Nat} {lam : R} {rho : Q} (h0 : Q.Le 0 rho) (h1 : Q.Le (mq (g + 1) * rho) 1)
    (h : ihSig g lam rho) : ihRamS g lam rho := by
  refine R.le_trans (R.le_refl _) (R.le_trans ?_ (R.le_of_eqv (RE.eqv []
    (e1 := .const ((1 + mq (g + 1) * rho) * (1 + mq (g + 1) * rho)))
    (e2 := .mul (.add (.const 1) (.mul (.const (mq (g + 1))) (.const rho)))
      (.add (.const 1) (.mul (.const (mq (g + 1))) (.const rho)))) fun v => by qrc)))
  refine R.le_of_not_lt fun hlt => ?_
  have hg0 := ih_pos_gap hlt
  generalize hlt.n = n at hg0
  have hg := R.le_trans hg0 (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.neg_respects (RE.eqv []
    (e1 := .const ((1 + mq (g + 1) * rho) * (1 + mq (g + 1) * rho)))
    (e2 := .mul (.add (.const 1) (.mul (.const (mq (g + 1))) (.const rho)))
      (.add (.const 1) (.mul (.const (mq (g + 1))) (.const rho)))) fun v => by qrc))))
  have hP := ihs_P_pos h0 h1 hg
  have hPB : R.PosBound (lam * lam + -R.ofQ (mq (4 * (g + 1)))) := R.posBound_of_ge _ hP
  exact ihs_ramC h (R.sqrtP_sq _ hPB) hg

/-- **σ-RH ⇔ σ-Ramanujan for one Ihara factor** (`0 ≤ ρ`, `qρ ≤ 1`). -/
theorem ihs_iff {g : Nat} {lam : R} {rho : Q} (h0 : Q.Le 0 rho) (h1 : Q.Le (mq (g + 1) * rho) 1) :
    ihSig g lam rho ↔ ihRamS g lam rho := ⟨ihs_ram_of_sig h0 h1, ihs_sig_of_ram h1⟩

end Cx

end TDLean.Constructive
