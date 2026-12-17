/-
  TDLean.Constructive.CxBeurling -- **W1392: generalized primes satisfy the Euler-product inputs of the explicit
  formula** (move 21, explicit formula, step E7e).

  UNCONDITIONAL. A Beurling system is given by its prime measure: atoms `d` with log-size `ℓ(d) ≥ 0` (the norm is
  `N(d) = e^{ℓ(d)}`, not necessarily an integer) and weight `a(d)` (for ordinary primes: the prime powers `pᵏ`,
  `ℓ = k log p`, `a = 1/k`). Its zeta function is `ζ_P = exp(Σ_d a(d) N(d)^{−w})`, which is the Euler product
  `Π_p (1 − N(p)^{−w})^{−1}` written additively: composites are formal products of atoms, and no integers are used.
  * `Cx.BSys`: the data plus three growth bounds on `Re w ≥ σ` (for the terms, their derivatives and their
    second-order remainders); `BSys.T_rem`: the per-term remainder;
  * **`BSys.L_hasDeriv`**: the prime series `L = Σ a(d) N(d)^{−w}` is differentiable on `Re w ≥ σ` with
    `L' = −Σ a(d) ℓ(d) N(d)^{−w}` (`Cx.series_hasDeriv`); **`BSys.Z_hasDeriv`**: `ζ_P = e^{L}` is differentiable
    with `ζ_P' = ζ_P · L'` (`Cx.compD`);
  * **`BSys.Z_low`**: `|ζ_P(w)| ≥ 1/(2e^{B} + 1)` on the whole half-plane, `B = 2K(j+2)`: the `low` field of
    `Cx.ExplSys`;
  * **`BSys.logd`**: `ζ_P'/ζ_P = −Σ_d a(d) ℓ(d) N(d)^{−w}` for any apartness witness: the `arith` field of
    `Cx.ExplSys` with `Gm = 0`, `κ = 1`, `T = a ℓ N^{−w}` (the generalized von Mangoldt series);
  * **`Cx.ofGrowth`**: every prime measure with `N(d) ≥ d + 1` (at most `x` atoms of norm `≤ x`) and `|a| ≤ 1` is a
    system on `Re w ≥ 1 + 4/(j+1)`, for every `j` (`bgr_pk`: `ℓ e^{−ℓ/(j+1)} ≤ j + 1`); **`Cx.growth_low`**,
    **`Cx.growth_logd`** restate the two inputs for these. Ordinary primes are one example; "every integer `≥ 2` is
    prime" is another, whose composites are multisets of integers rather than integers.
  So the Euler-product half of `Cx.ExplSys` (`low`, `arith`, with entire terms and a uniform tail) holds for
  generalized primes, with no integer structure. What is not here, and cannot be in this generality, is the other
  half: `ζ_P` is defined only on `Re w ≥ σ`; continuation to the plane and a functional equation (the fields `G`,
  `refl`, `refl'`) fail for some Beurling systems, and for those RH can fail (Diamond–Montgomery–Vorhauer 2006; that
  is from the literature, not proved here).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl23
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A generalized prime system** (Beurling), given by its prime measure: atoms `d` of log-size `ℓ d ≥ 0` and
  weight `a d` (for ordinary primes: the prime powers `pᵏ`, `ℓ = k log p`, `a = 1/k`), with the growth bounds that
  make the prime series and its first two derivatives converge on `Re w ≥ σ`. -/
structure BSys where
  a : Nat → R
  ℓ : Nat → R
  hℓ : ∀ d, R.Le (R.ofQ 0) (ℓ d)
  σ : Q
  K : Nat
  j : Nat
  m : Nat
  hA : ∀ d, R.Le (R.abs (a d) * R.exp (-(ℓ d * R.ofQ σ)))
    (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d)
  hB : ∀ d, R.Le (R.abs (a d * ℓ d) * R.exp (-(ℓ d * R.ofQ σ)))
    (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d)
  hC : ∀ d, R.Le (R.abs (a d) * (ℓ d * ℓ d) * R.exp (ℓ d * R.ofQ (invSucc m) + -(ℓ d * R.ofQ σ)))
    (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d)

namespace BSys

variable (P : BSys)

/-- The half-plane `Re w ≥ σ`. -/
abbrev HP (w : Cx) : Prop := R.Le (R.ofQ P.σ) w.re

/-- `N(d)^{−w} = e^{−ℓ(d) w}`. -/
def E (w : Cx) (d : Nat) : Cx := exp (-(ofR (P.ℓ d) * w))

/-- The prime-series term `a(d) N(d)^{−w}`. -/
def T (w : Cx) (d : Nat) : Cx := ofR (P.a d) * P.E w d

/-- The von Mangoldt term `a(d) ℓ(d) N(d)^{−w}`. -/
def V (w : Cx) (d : Nat) : Cx := ofR (P.a d * P.ℓ d) * P.E w d

/-- The derivative of the prime-series term. -/
abbrev T' (w : Cx) (d : Nat) : Cx := -P.V w d

theorem E_re {w : Cx} (hw : P.HP w) (d : Nat) : R.Le (-(ofR (P.ℓ d) * w)).re (-(P.ℓ d * R.ofQ P.σ)) :=
  R.le_of_eqv_of_le (RE.eqv [P.ℓ d, w.re, w.im]
    (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc)
    (R.neg_le_neg (R.mul_le_mul_left' (P.hℓ d) hw))

theorem E_bd {w : Cx} (hw : P.HP w) (d : Nat) :
    R.Le (norm (P.E w d)) (R.ofQ (mq 2) * R.exp (-(P.ℓ d * R.ofQ P.σ))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono (P.E_re hw d)))

end BSys

theorem bscale_bd {x e ρ : R} {Z : Cx} {K : Nat} (hZ : R.Le (norm Z) (R.ofQ (mq 2) * e))
    (h : R.Le (R.abs x * e) (R.ofQ (mq K) * ρ)) : R.Le (norm (ofR x * Z)) (R.ofQ (mq (K * 2)) * ρ) :=
  R.le_of_eqv_of_le (norm_ofR_mul x Z) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg x) hZ)
    (R.le_trans (R.le_of_eqv (RE.eqv [R.abs x, e] (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qringc))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h) (R.le_of_eqv (RE.eqv [ρ]
        (e1 := .mul (.const (mq 2)) (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq (K * 2))) (.var 0))
        fun v => by qringc)))))

theorem bpRem_alg (A L E0 X h : Cx) :
    Eqv (A * (E0 * X) + -(A * E0) + -(-((A * L) * E0) * h)) (A * (E0 * (X + -(ofR (R.ofQ 1) + -(L * h))))) :=
  CE.eqv [A, L, E0, X, h]
    (e1 := .add (.add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.neg (.mul (.var 0) (.var 2))))
      (.neg (.mul (.neg (.mul (.mul (.var 0) (.var 1)) (.var 2))) (.var 4))))
    (e2 := .mul (.var 0) (.mul (.var 2) (.add (.var 3) (.neg (.add (.const 1) (.neg (.mul (.var 1) (.var 4))))))))
    (fun v => by cering) (fun v => by cering)

namespace BSys

variable (P : BSys)

theorem T_bd : ∀ w, P.HP w → DBound (fun d => P.T w d) (P.K * 2) P.j :=
  fun _ hw d => bscale_bd (P.E_bd hw d) (P.hA d)

theorem V_bd : ∀ w, P.HP w → DBound (fun d => P.V w d) (P.K * 2) P.j :=
  fun _ hw d => bscale_bd (P.E_bd hw d) (P.hB d)

theorem T'_bd : ∀ w, P.HP w → DBound (fun d => P.T' w d) (P.K * 2) P.j :=
  fun w hw d => R.le_of_eqv_of_le (norm_neg _) (P.V_bd w hw d)

theorem E_shift (s h : Cx) (d : Nat) : Eqv (P.E (s + h) d) (P.E s d * exp (-(ofR (P.ℓ d) * h))) :=
  eqv_trans (exp_respects (CE.eqv [ofR (P.ℓ d), s, h] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2)))) (fun v => by cering)
    (fun v => by cering))) (exp_add _ _)

/-- **The per-term second-order remainder** of `a(d) e^{−ℓ(d) w}`. -/
theorem T_rem : ∀ d s h, P.HP s → P.HP (s + h) → R.Le (norm h) (R.ofQ (invSucc P.m)) →
    R.Le (norm (P.T (s + h) d + -P.T s d + -(P.T' s d * h)))
      ((norm h * norm h * R.ofQ (mq (P.K * 2))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc P.j)) d) := by
  intro d s h hs _ hh
  have hℓ := P.hℓ d
  have hη := norm_nonneg h
  have e : Eqv (P.T (s + h) d + -P.T s d + -(P.T' s d * h))
      (ofR (P.a d) * (P.E s d * (exp (-(ofR (P.ℓ d) * h)) + -(ofR (R.ofQ 1) + -(ofR (P.ℓ d) * h))))) := by
    refine eqv_trans ?_ (bpRem_alg (ofR (P.a d)) (ofR (P.ℓ d)) (P.E s d) (exp (-(ofR (P.ℓ d) * h))) h)
    exact add_respects (add_respects (mul_respects (eqv_refl _) (P.E_shift s h d)) (eqv_refl _))
      (neg_respects (mul_respects (neg_respects (mul_respects (ofR_mul' _ _) (eqv_refl _))) (eqv_refl _)))
  have nY : R.Eqv (norm (-(ofR (P.ℓ d) * h))) (P.ℓ d * norm h) :=
    R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg hℓ) (R.eqv_refl _)))
  have hY : R.Le (norm (-(ofR (P.ℓ d) * h))) (P.ℓ d * R.ofQ (invSucc P.m)) :=
    R.le_of_eqv_of_le nY (R.mul_le_mul_left' hℓ hh)
  have hLη : R.Le (R.ofQ 0) (P.ℓ d * norm h) := R.mul_nonneg hℓ hη
  have hR := R.le_trans (exp_rem_sharp (-(ofR (P.ℓ d) * h))) (rmul_le2
    (rmul_le2 (R.le_of_eqv nY) (R.le_of_eqv nY) hLη (norm_nonneg _)) (R.exp_mono hY)
    (R.mul_nonneg hLη hLη) (R.exp_nonneg _))
  have hE := P.E_bd hs d
  have h2 := R.le_trans (norm_mul_le _ _) (rmul_le2 hE hR
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)) (norm_nonneg _))
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_ofR_mul _ _))
    (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) h2) ?_)
  have hCd := P.hC d
  generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc P.j)) d = ρ at hCd ⊢
  have ex := R.exp_add (P.ℓ d * R.ofQ (invSucc P.m)) (-(P.ℓ d * R.ofQ P.σ))
  generalize R.exp (P.ℓ d * R.ofQ (invSucc P.m) + -(P.ℓ d * R.ofQ P.σ)) = X at hCd ex ⊢
  generalize R.exp (P.ℓ d * R.ofQ (invSucc P.m)) = e2 at ex ⊢
  generalize R.exp (-(P.ℓ d * R.ofQ P.σ)) = e1 at ex ⊢
  have hq : R.Le (R.ofQ 0) (norm h * norm h * R.ofQ (mq 2)) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg 2))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hq hCd) (R.le_of_eqv ?_))
  · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm ex)))
    exact RE.eqv [R.abs (P.a d), P.ℓ d, norm h, e1, e2]
      (e1 := .mul (.var 0) (.mul (.mul (.const (mq 2)) (.var 3)) (.mul (.mul (.mul (.var 1) (.var 2))
        (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := .mul (.mul (.mul (.var 2) (.var 2)) (.const (mq 2))) (.mul (.mul (.var 0) (.mul (.var 1) (.var 1)))
        (.mul (.var 4) (.var 3)))) fun v => by qringc
  · exact RE.eqv [norm h, ρ] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 2))) (.mul (.const (mq P.K)) (.var 1)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (P.K * 2)))) (.var 1)) fun v => by qringc

end BSys

namespace BSys

variable (P : BSys)

/-- **The prime series** `L(w) = Σ_d a(d) N(d)^{−w}` on `Re w ≥ σ` (Beurling's `log ζ_P`). -/
def L (w : Cx) (hw : P.HP w) : Cx := sF (D := P.HP) (fun d w => P.T w d) P.T_bd w hw

/-- Its termwise derivative `−Σ_d a(d) ℓ(d) N(d)^{−w}`. -/
def L' (w : Cx) (hw : P.HP w) : Cx := sF' (D := P.HP) (fun d w => P.T' w d) P.T'_bd w hw

/-- **`L` is differentiable** on `Re w ≥ σ`, with derivative `L'`. -/
theorem L_hasDeriv : HasDerivOnD P.HP P.L P.L' (fun k => P.K * 2 * (P.j + 2) * (k + 1) + P.m) :=
  series_hasDeriv (D := P.HP) (fun d w => P.T w d) (fun d w => P.T' w d) P.T_bd P.T'_bd
    (fun d s h => P.T_rem d s h)

/-- The bound `K·2·(j+2)` of `L` and `L'`. -/
abbrev LB : Nat := P.K * 2 * (P.j + 2)

theorem mqmul_eqv (A B : Nat) : R.Eqv (R.ofQ (mq A) * R.ofQ (mq B)) (R.ofQ (mq (A * B))) :=
  RE.eqv [] (e1 := .mul (.const (mq A)) (.const (mq B))) (e2 := .const (mq (A * B))) fun v => by qringc

theorem L_bd {w : Cx} (hw : P.HP w) : R.Le (norm (P.L w hw)) (R.ofQ (mq P.LB)) :=
  R.le_of_le_of_eqv (dLim_norm_real (P.T_bd w hw) (R.ofQ_le (ofInt_nonneg _)) (P.T_bd w hw))
    (mqmul_eqv _ _)

theorem L'_bd {w : Cx} (hw : P.HP w) : R.Le (norm (P.L' w hw)) (R.ofQ (mq P.LB)) :=
  R.le_of_le_of_eqv (dLim_norm_real (P.T'_bd w hw) (R.ofQ_le (ofInt_nonneg _)) (P.T'_bd w hw))
    (mqmul_eqv _ _)

/-- **The zeta function of the system**, `ζ_P(w) = exp(Σ_d a(d) N(d)^{−w})`, on `Re w ≥ σ`. -/
def Z (w : Cx) (hw : P.HP w) : Cx := exp (P.L w hw)

/-- Its derivative `ζ_P · L'`. -/
def Z' (w : Cx) (hw : P.HP w) : Cx := exp (P.L w hw) * P.L' w hw

abbrev ZB : Nat := 2 * eB P.LB + P.LB

/-- **`ζ_P` is differentiable** on `Re w ≥ σ`, with derivative `ζ_P · L'` (chain rule). -/
theorem Z_hasDeriv : HasDerivOnD P.HP P.Z P.Z'
    (fun k => (P.K * 2 * (P.j + 2) * (P.ZB * (2 * k + 1 + 1) + 1) + P.m) +
      (P.ZB + 1) * (expC P.LB * ((P.ZB + 1) * (2 * k + 1 + 1) + 1) + 1)) :=
  compD (E := fun z => R.Le (norm z) (R.ofQ (mq P.LB))) (fun e hz => R.le_of_eqv_of_le (R.eqv_symm (norm_respects e)) hz)
    (exp_hasDerivOnD P.LB) (fun e => exp_respects e) P.L_hasDeriv (fun _ hz => P.L_bd hz) (B := P.ZB)
    (fun _ hz => R.le_trans (norm_exp_ball (P.L_bd hz)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))))
    (fun _ hz => R.le_trans (P.L'_bd hz) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))))

/-- **`|ζ_P(w)| ≥ 1/(2e^{LB} + 1)`** on the whole half-plane `Re w ≥ σ`: no zeros, with a uniform rate. -/
theorem Z_low {w : Cx} (hw : P.HP w) : R.Le (R.ofQ (invSucc (2 * eB P.LB))) (norm (P.Z w hw)) := by
  have hn : R.Le (norm (-P.L w hw)) (R.ofQ (mq P.LB)) := R.le_of_eqv_of_le (norm_neg _) (P.L_bd hw)
  have hE : R.Le (norm (exp (-P.L w hw))) (R.ofQ (mq (2 * eB P.LB + 1))) :=
    R.le_trans (norm_exp_ball hn) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))))
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (2 * eB P.LB + 1)) * norm (P.Z w hw)) :=
    R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le
      (norm_respects (eqv_symm (exp_neg_mul (P.L w hw)))) (norm_mul_le_of hE))
  refine div_out1 h1 (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- `ζ_P(w)` is apart from `0` on `Re w ≥ σ`. -/
def Z_apart {w : Cx} (hw : P.HP w) : Apart0 (P.Z w hw) := ⟨_, P.Z_low hw⟩

theorem L'_eq {w : Cx} (hw : P.HP w) : Eqv (P.L' w hw) (-dLim (fun d => P.V w d) (P.V_bd w hw)) :=
  dLim_neg (P.V_bd w hw) (P.T'_bd w hw)

theorem logd_alg (F L I : Cx) (h : Eqv (F * I) (ofR (R.ofQ 1))) : Eqv ((F * L) * I) L :=
  eqv_trans (CE.eqv [F, L, I] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects h (eqv_refl L)) (CE.eqv [L] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)))

/-- **The Euler-product identity of the system**: `ζ_P'/ζ_P = −Σ_d a(d) ℓ(d) N(d)^{−w}` on `Re w ≥ σ`, for any apartness
  witness — the `arith` field of `Cx.ExplSys` with `Gm = 0`, `κ = 1`. -/
theorem logd {w : Cx} (hw : P.HP w) (ap : Apart0 (P.Z w hw)) :
    Eqv (P.Z' w hw * inv (P.Z w hw) ap) (-dLim (fun d => P.V w d) (P.V_bd w hw)) :=
  eqv_trans (logd_alg _ _ _ (mul_inv _ ap)) (P.L'_eq hw)

end BSys

/-! ## Every system with at most `x` atoms of size `≤ x` -/

section Growth

variable {ℓ : R} (j : Nat)

/-- `ℓ e^{−ℓ/(j+1)} ≤ j + 1` for `ℓ ≥ 0`. -/
theorem bgr_pk (hℓ : R.Le (R.ofQ 0) ℓ) : R.Le (ℓ * R.exp (-(ℓ * R.ofQ (invSucc j)))) (R.ofQ (mq (j + 1))) := by
  have h := exp_neg_mul_self (R.mul_nonneg hℓ (R.ofQ_le (invSucc_nonneg j)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (j + 1))) h)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (j + 1))) (.const 1)) (e2 := .const (mq (j + 1)))
      fun v => by qringc)))
  generalize R.exp (-(ℓ * R.ofQ (invSucc j))) = e
  exact RE.eqv [ℓ, e] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.const (mq (j + 1))) (.mul (.var 1) (.mul (.var 0) (.const (invSucc j))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- `e^{−ℓ t} ≤ (d+1)^{−1−1/(j+1)}` for `ℓ ≥ log(d+1)`, `t ≥ 1 + 1/(j+1)`. -/
theorem bgr_tail {d : Nat} (hℓ : R.Le (R.lnat d) ℓ) {t : Q} (ht : Q.Le (1 + invSucc j) t) :
    R.Le (R.exp (-(ℓ * R.ofQ t))) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) := by
  have h0 := R.lnat_nonneg d
  have hc : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
    R.le_of_le_of_eqv (R.ofQ_le (add_nonneg one_nonneg (invSucc_nonneg j))) (RE.eqv [] (e1 := .const (1 + invSucc j)) (e2 := .add (.const 1) (.const (invSucc j)))
      fun v => Q.eqv_refl _)
  refine R.exp_mono (R.neg_le_neg (R.le_trans (R.mul_le_mul_left' hc hℓ) (R.le_trans (R.le_of_eqv ?_)
    (R.mul_le_mul_left' (R.le_trans h0 hℓ) (R.ofQ_le ht)))))
  · exact RE.eqv [ℓ] (e1 := .mul (.add (.const 1) (.const (invSucc j))) (.var 0))
      (e2 := .mul (.var 0) (.const (1 + invSucc j))) fun v => by qringc
end Growth

section Inst

variable {a ℓ : Nat → R} (ha : ∀ d, R.Le (R.abs (a d)) (R.ofQ 1)) (hℓ : ∀ d, R.Le (R.lnat d) (ℓ d)) (j : Nat)

theorem bK_ge (j : Nat) {c : Q} (hc : Q.Le c (mq (j + 1))) {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) :
    R.Le (R.ofQ c * ρ) (R.ofQ (mq ((j + 1) * (j + 1))) * ρ) :=
  R.mul_le_mul_nonneg (R.ofQ_le (Q.le_trans hc
    (ofInt_le (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)))))) hρ

include ha hℓ in
theorem bA_of (d : Nat) : R.Le (R.abs (a d) * R.exp (-(ℓ d * R.ofQ (1 + mq 4 * invSucc j))))
    (R.ofQ (mq ((j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) :=
  R.le_trans (rmul_le2 (ha d) (bgr_tail j (hℓ d) (Q.add_le_add (Q.le_refl _) (by
      unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
    (R.ofQ_le one_nonneg) (R.exp_nonneg _))
    (bK_ge j (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; omega)
      (R.rpow_nonneg _ _))

theorem babs_le {x y : R} (hx : R.Le (R.abs x) (R.ofQ 1)) (hy : R.Le (R.ofQ 0) y) : R.Le (R.abs (x * y)) y :=
  R.le_of_eqv_of_le (R.abs_mul_eqv x y) (R.le_trans (R.mul_le_mul_nonneg hx (R.abs_nonneg y))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hy))
      (RE.eqv [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))))

include ha hℓ in
theorem bB_of (d : Nat) : R.Le (R.abs (a d * ℓ d) * R.exp (-(ℓ d * R.ofQ (1 + mq 4 * invSucc j))))
    (R.ofQ (mq ((j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) := by
  have h0 : R.Le (R.ofQ 0) (ℓ d) := R.le_trans (R.lnat_nonneg d) (hℓ d)
  have ex : R.Eqv (R.exp (-(ℓ d * R.ofQ (1 + mq 4 * invSucc j))))
      (R.exp (-(ℓ d * R.ofQ (invSucc j))) * R.exp (-(ℓ d * R.ofQ (1 + mq 3 * invSucc j)))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [ℓ d] (e1 := .neg (.mul (.var 0) (.const (1 + mq 4 * invSucc j))))
      (e2 := .add (.neg (.mul (.var 0) (.const (invSucc j)))) (.neg (.mul (.var 0) (.const (1 + mq 3 * invSucc j)))))
      fun v => by qringc)) (R.exp_add _ _)
  refine R.le_trans (R.mul_le_mul_nonneg (babs_le (ha d) h0) (R.exp_nonneg _)) (R.le_of_eqv_of_le
    (R.mul_respects (R.eqv_refl _) ex) (R.le_trans (R.le_of_eqv (RE.eqv [ℓ d, R.exp (-(ℓ d * R.ofQ (invSucc j))),
      R.exp (-(ℓ d * R.ofQ (1 + mq 3 * invSucc j)))] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc)) (R.le_trans (rmul_le2 (bgr_pk j h0)
        (bgr_tail j (hℓ d) (Q.add_le_add (Q.le_refl _) (by
          unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
        (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (bK_ge j (Q.le_refl _) (R.rpow_nonneg _ _)))))

include ha hℓ in
theorem bC_of (d : Nat) : R.Le (R.abs (a d) * (ℓ d * ℓ d) *
      R.exp (ℓ d * R.ofQ (invSucc j) + -(ℓ d * R.ofQ (1 + mq 4 * invSucc j))))
    (R.ofQ (mq ((j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) := by
  have h0 : R.Le (R.ofQ 0) (ℓ d) := R.le_trans (R.lnat_nonneg d) (hℓ d)
  have ex : R.Eqv (R.exp (ℓ d * R.ofQ (invSucc j) + -(ℓ d * R.ofQ (1 + mq 4 * invSucc j))))
      (R.exp (-(ℓ d * R.ofQ (invSucc j))) * R.exp (-(ℓ d * R.ofQ (invSucc j))) *
        R.exp (-(ℓ d * R.ofQ (1 + invSucc j)))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [ℓ d]
      (e1 := .add (.mul (.var 0) (.const (invSucc j))) (.neg (.mul (.var 0) (.const (1 + mq 4 * invSucc j)))))
      (e2 := .add (.add (.neg (.mul (.var 0) (.const (invSucc j)))) (.neg (.mul (.var 0) (.const (invSucc j)))))
        (.neg (.mul (.var 0) (.const (1 + invSucc j))))) fun v => by qringc))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))
  have hp := bgr_pk j h0
  have ht := bgr_tail j (hℓ d) (t := 1 + invSucc j) (Q.le_refl _)
  have hl2 : R.Le (R.ofQ 0) (ℓ d * ℓ d) := R.mul_self_nonneg _
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg (ha d) hl2) (R.exp_nonneg _)) (R.le_of_eqv_of_le
    (R.mul_respects (R.eqv_refl _) ex) ?_)
  have hpp : R.Le (R.ofQ 0) (ℓ d * R.exp (-(ℓ d * R.ofQ (invSucc j)))) := R.mul_nonneg h0 (R.exp_nonneg _)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (rmul_le2 (rmul_le2 hp hp (R.ofQ_le (ofInt_nonneg (j + 1))) hpp) ht
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg (j + 1))) (R.ofQ_le (ofInt_nonneg (j + 1))))
    (R.exp_nonneg (-(ℓ d * R.ofQ (1 + invSucc j))))) (R.le_of_eqv ?_))
  · generalize R.exp (-(ℓ d * R.ofQ (invSucc j))) = e1
    generalize R.exp (-(ℓ d * R.ofQ (1 + invSucc j))) = e3
    exact RE.eqv [ℓ d, e1, e3] (e1 := .mul (.mul (.const 1) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 2)) fun v => by qringc
  · exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d]
      (e1 := .mul (.mul (.const (mq (j + 1))) (.const (mq (j + 1)))) (.var 0))
      (e2 := .mul (.const (mq ((j + 1) * (j + 1)))) (.var 0)) fun v => by qringc

/-- **Every prime measure with at most `x` atoms of size `≤ x`** (the `d`-th atom has `N(d) ≥ d + 1`) and weights
  `|a| ≤ 1` is a system on `Re w ≥ 1 + 4/(j+1)`, for every `j`. Ordinary primes are one example (atoms `n`, weight
  `Λ(n)/log n`); so is "every integer `≥ 2` is prime", whose composites are multisets of integers, not integers. -/
def ofGrowth : BSys where
  a := a
  ℓ := ℓ
  hℓ d := R.le_trans (R.lnat_nonneg d) (hℓ d)
  σ := 1 + mq 4 * invSucc j
  K := (j + 1) * (j + 1)
  j := j
  m := j
  hA := bA_of ha hℓ j
  hB := bB_of ha hℓ j
  hC := bC_of ha hℓ j

end Inst

section Growth2

variable {a ℓ : Nat → R} (ha : ∀ d, R.Le (R.abs (a d)) (R.ofQ 1)) (hℓ : ∀ d, R.Le (R.lnat d) (ℓ d)) (j : Nat)

/-- **No zeros right of `1 + 4/(j+1)`** for every system with `N(d) ≥ d + 1`, `|a| ≤ 1`: `|ζ_P(w)| ≥ 1/(2e^{B}+1)` with
  `B = 2(j+1)²(j+2)`, uniformly on `Re w ≥ 1 + 4/(j+1)`. -/
theorem growth_low {w : Cx} (hw : (ofGrowth ha hℓ j).HP w) :
    R.Le (R.ofQ (invSucc (2 * eB ((j + 1) * (j + 1) * 2 * (j + 2))))) (norm ((ofGrowth ha hℓ j).Z w hw)) :=
  (ofGrowth ha hℓ j).Z_low hw

/-- **The Euler-product identity for every such system**: `ζ_P'/ζ_P = −Σ_d a(d) ℓ(d) N(d)^{−w}` on
  `Re w ≥ 1 + 4/(j+1)`. -/
theorem growth_logd {w : Cx} (hw : (ofGrowth ha hℓ j).HP w) (ap : Apart0 ((ofGrowth ha hℓ j).Z w hw)) :
    Eqv ((ofGrowth ha hℓ j).Z' w hw * inv ((ofGrowth ha hℓ j).Z w hw) ap)
      (-dLim (fun d => (ofGrowth ha hℓ j).V w d) ((ofGrowth ha hℓ j).V_bd w hw)) :=
  (ofGrowth ha hℓ j).logd hw ap

end Growth2

end Cx

end TDLean.Constructive
