/-
  TDLean.Constructive.CxRSGam -- **the incomplete-gamma integrals along the ray** (W588, Riemann–Siegel RS4a).

  The ray integral of W587 is, termwise, `T_λ(v) = ∫_0^∞ e^{vx − λeˣ} dx` with `λ = π(n+1)² e^{iφ}`
  (`Cx.Tint`, the integrand `eE v (−λ)` of `CxIBP`), and its companion on the left half-line
  `L_λ(v) = ∫_{−∞}^0 e^{vx − λeˣ} dx = ∫_0^∞ e^{−vu − λe^{−u}} du` (`Cx.Lneg`). Both are evaluated by
  integration by parts:
  * **`λ T_λ(v) = e^{−λ} + (v − 1) T_λ(v − 1)`** (`Cx.Tint_rec`, the asymptotic direction, for every `v`);
  * **`v L_λ(v) = e^{−λ} + λ L_λ(v + 1)`** (`Cx.Lneg_rec`, Kummer's direction, for `Re v > 0`);
  from the fundamental theorem on the half-line **`∫_0^∞ G' = −G(0)`** for a decaying antiderivative
  (`Cx.hint_ftc`: the pieces telescope, `hpiece_dsum` and `intI_ftc`). The remainders are crude:
  `‖T_λ(v)‖ ≤ 48 e^{−Re λ}` for `Re v ≤ −1` (`Cx.Tint_bd`), `‖L_λ(v)‖ ≤ 48` for `Re v ≥ 1` (`Cx.Lneg_bd`).
  Decay of the integrand on the strip: `‖e^{vx − λeˣ}‖ ≤ 2 e^{Sx − κeˣ}` for `‖v‖ ≤ S`, `Re λ ≥ κ`
  (`Cx.eE_norm_le`), absorbed into `(n+1)^{−2}` by `Cx.absorb_kappa` (from `exp_absorb`).

  The identification `λ^{v}(T_λ(v) + L_λ(v)) = Γ(v)` for complex `λ` is `CxRSGamRot`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSVert
import TDLean.Constructive.CxMellin
import TDLean.Constructive.CxGauss
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Absorbing `e^{Sx}` into `e^{−κ eˣ}` -/

/-- **`e^{Sx − κeˣ} ≤ eB((S+1)²(2Kk+2)) e^{−x}`** for `x ≥ 0`, `κ = 1/(Kk+1)`. -/
theorem absorb_kappa (S Kk : Nat) {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (R.exp (R.ofQ (mq S) * x + -(R.ofQ (invSucc Kk) * R.exp x)))
      (R.ofQ (mq (eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))) * R.exp (-x)) := by
  have hA := exp_absorb (S := S) (Kk := 2 * Kk + 1) hx
  have hκ : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk)) := R.ofQ_le (invSucc_nonneg _)
  -- `κ'·2(eˣ − 1) = κ eˣ − κ ≤ κ eˣ`, `κ' = 1/(2Kk+2)`
  have h2 : R.Le (R.ofQ (invSucc (2 * Kk + 1)) * (R.ofQ (mq 2) * (R.exp x + -R.ofQ 1)))
      (R.ofQ (invSucc Kk) * R.exp x) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp x]
      (e1 := .mul (.const (invSucc (2 * Kk + 1))) (.mul (.const (mq 2)) (.add (.var 0) (.neg (.const 1)))))
      (e2 := .add (.mul (.const (invSucc Kk)) (.var 0)) (.neg (.const (invSucc Kk)))) fun v => by
        simp only [RE.ev]; qeq)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hκ)) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ (invSucc Kk) * R.exp x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qringc
  have h1 : R.Le (R.ofQ (mq S) * x + -(R.ofQ (invSucc Kk) * R.exp x))
      (R.ofQ (mq S) * x + -(R.ofQ (invSucc (2 * Kk + 1)) * (R.ofQ (mq 2) * (R.exp x + -R.ofQ 1)))) :=
    R.add_le_add (R.le_refl _) (R.neg_le_neg h2)
  exact R.le_trans (R.exp_mono h1) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) hA)

/-! ## The ray integrand `e^{vx − λ eˣ}` -/

/-- `Re(v x − λ eˣ) = Re v · x − Re λ · eˣ`. -/
theorem eE_re (v lam : Cx) (x : R) :
    R.Eqv (eKf v (-lam) (ofR x)).re (v.re * x + -(lam.re * R.exp x)) := by
  have e := exp_ofR x
  refine R.eqv_trans (RE.eqv [v.re, v.im, lam.re, lam.im, x, (exp (ofR x)).re, (exp (ofR x)).im]
    (e1 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.const 0))))
      (.add (.mul (.neg (.var 2)) (.var 5)) (.neg (.mul (.neg (.var 3)) (.var 6)))))
    (e2 := .add (.mul (.var 0) (.var 4)) (.neg (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.var 6))))))
    fun v => by qringc) ?_
  refine R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) e.1) (R.neg_respects (R.mul_respects (R.eqv_refl _) e.2))) ?_))
  exact RE.eqv [lam.re, lam.im, R.exp x] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
    (e2 := .mul (.var 0) (.var 2)) fun v => by qringc

/-- **`‖e^{vx − λeˣ}‖ ≤ 2 e^{Sx − κeˣ}`** for `‖v‖ ≤ S`, `Re λ ≥ κ`, `x ≥ 0`. -/
theorem eE_norm_le {v lam : Cx} {S Kk : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (norm (eE v (-lam) x))
      (R.ofQ (mq 2) * R.exp (R.ofQ (mq S) * x + -(R.ofQ (invSucc Kk) * R.exp x))) := by
  refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam x))) (R.exp_mono ?_)))
  exact R.add_le_add (R.mul_le_mul_nonneg (re_le_S hS) hx)
    (R.neg_le_neg (R.mul_le_mul_nonneg hlam (R.exp_nonneg _)))

/-- The right decay constant of the ray integrand. -/
abbrev KeE (S Kk : Nat) : Nat := 2 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)) * 6

/-- **Right decay**: `‖e^{vx − λeˣ}‖ ≤ KeE (n+1)^{−2}` for `x ≥ n`. -/
theorem eE_rdecay {v lam : Cx} {S Kk : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : RDecay (eE v (-lam)) (KeE S Kk) := by
  intro n x hx
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hx
  refine R.le_trans (eE_norm_le hS hlam hx0) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (absorb_kappa S Kk hx0) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.exp_mono (R.neg_le_neg hx)) (exp_neg_n_le n))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))))
      (.mul (.const (mq 6)) (.var 0))))
    (e2 := .mul (.const (mq (KeE S Kk))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold KeE; generalize v 0 = a
      generalize eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)) = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- `Re v · x ≤ x/(j+1)` for `x ≤ 0`, `Re v ≥ 1/(j+1)`. -/
theorem re_mul_nonpos {v : Cx} {j : Nat} (hv : ZStrip j v) {x : R} (hx : R.Le x (R.ofQ 0)) :
    R.Le (v.re * x) (R.ofQ (invSucc j) * x) := by
  have hnx : R.Le (R.ofQ 0) (-x) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
      (R.neg_le_neg hx)
  have hp := R.mul_nonneg (R.sub_nonneg hv) hnx
  refine R.le_trans (R.le_of_eqv (RE.eqv [v.re, x] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.const (invSucc j)) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.const (invSucc j))))
      (.neg (.var 1))))) fun v => by qringc)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hp)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (invSucc j) * x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
    fun v => by qringc

/-- **Left decay**: `‖e^{vx − λeˣ}‖ ≤ 12(j+1)² (n+1)^{−2}` for `x ≤ −n`, `Re v ≥ 1/(j+1)`, `Re λ ≥ 0`. -/
theorem eE_ldecay {v lam : Cx} {j : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ 0) lam.re) {n : Nat} {x : R}
    (hx : R.Le x (-R.ofQ (mq n))) :
    R.Le (norm (eE v (-lam) x))
      (R.ofQ (mq (2 * (6 * (j + 1) * (j + 1)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hn0 : R.Le (R.ofQ 0) (R.ofQ (mq n)) := R.ofQ_le (ofInt_nonneg _)
  have hx0 : R.Le x (R.ofQ 0) :=
    R.le_trans hx (R.le_trans (R.neg_le_neg hn0) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const 0) fun v => by qr2)))
  -- the exponent is `≤ −n/(j+1)`
  have hE : R.Le (v.re * x + -(lam.re * R.exp x)) (-R.ofQ (invSucc j * mq n)) := by
    refine R.le_trans (R.add_le_add (re_mul_nonpos hv hx0)
      (R.neg_le_neg (R.mul_nonneg hlam (R.exp_nonneg _)))) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hx) (R.le_refl _))
      (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (mq n)))) (.neg (.const 0)))
      (e2 := .neg (.const (invSucc j * mq n))) fun v => by qr2
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam x))) (R.le_trans (R.exp_mono hE)
      (exp_neg_lin_le j n)))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (2 * (6 * (j + 1) * (j + 1))))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The two-sided decay constant. -/
abbrev KeT (j S Kk : Nat) : Nat := KeE S Kk + 2 * (6 * (j + 1) * (j + 1))

/-- **Two-sided decay** of the ray integrand, `Re v ≥ 1/(j+1)`. -/
theorem eE_tdecay {v lam : Cx} {j S Kk : Nat} (hv : ZStrip j v) (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : TDecay (eE v (-lam)) (KeT j S Kk) := by
  intro n x hx
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hlam0 : R.Le (R.ofQ 0) lam.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hlam
  have split : R.Le (R.ofQ (mq (KeE S Kk)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n +
      R.ofQ (mq (2 * (6 * (j + 1) * (j + 1)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
      (R.ofQ (mq (KeT j S Kk)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .add (.mul (.const (mq (KeE S Kk))) (.var 0)) (.mul (.const (mq (2 * (6 * (j + 1) * (j + 1))))) (.var 0)))
      (e2 := .mul (.const (mq (KeT j S Kk))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold KeT; generalize v 0 = a; generalize KeE S Kk = E
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add, Int.natCast_mul]
        push_cast; iring)
  have p1 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (KeE S Kk))) hr
  have p2 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (2 * (6 * (j + 1) * (j + 1))))) hr
  refine R.le_cases x (fun hneg => ?_) (fun hpos => ?_)
  · have hab := abs_of_nonpos' hneg
    have hxn : R.Le x (-R.ofQ (mq n)) := R.le_trans (R.le_of_eqv (RE.eqv [x]
      (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring))
      (R.neg_le_neg (R.le_trans hx (R.le_of_eqv hab)))
    exact R.le_trans (eE_ldecay hv hlam0 hxn) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ (mq (2 * (6 * (j + 1) * (j + 1)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add p1 (R.le_refl _))) split)
  · have hxn : R.Le (R.ofQ (mq n)) x := R.le_trans hx (R.le_of_eqv (R.abs_of_nonneg hpos))
    exact R.le_trans (eE_rdecay hS hlam n x hxn) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ (mq (KeE S Kk)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) p2)) split)

/-- **Local uniform continuity** of the ray integrand. -/
theorem eE_locuc (v lam : Cx) : LocUC (eE v (-lam)) (fun A k => ωEU v (-lam) (A + 1) k) := by
  intro A k x y hx hy hxy
  have h := eE_uci' v (-lam) (M := A + 1) (Nat.le_add_left 1 A)
  exact h k x y (R.le_trans hx (mq_cast_le (Nat.le_succ A))) (R.le_trans hy (mq_cast_le (Nat.le_succ A))) hxy

/-- The reflected integrand decays on the right. -/
theorem eE_neg_rdecay {v lam : Cx} {j Kk : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    RDecay (fun u => eE v (-lam) (-u)) (2 * (6 * (j + 1) * (j + 1))) := fun _ _ hu =>
  eE_ldecay hv (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hlam) (R.neg_le_neg hu)

/-! ## The two half-line integrals -/

/-- **The ray integral** `T_λ(v) = ∫_0^∞ e^{vx − λeˣ} dx`, `‖v‖ ≤ S`, `Re λ ≥ 1/(Kk+1)`. -/
def Tint (v lam : Cx) {S Kk : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : Cx :=
  HInt (eE v (-lam)) (eE_locuc v lam) (eE_rdecay hS hlam)

/-- **The left integral** `L_λ(v) = ∫_{−∞}^0 e^{vx − λeˣ} dx = ∫_0^∞ e^{−vu − λe^{−u}} du`, `Re v ≥ 1/(j+1)`. -/
def Lneg (v lam : Cx) {j Kk : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : Cx :=
  HInt (fun u => eE v (-lam) (-u)) (locuc_neg (eE_locuc v lam)) (eE_neg_rdecay hv hlam)

/-- **`∫_ℝ e^{vx − λeˣ} dx = T_λ(v) + L_λ(v)`.** -/
theorem LInt_eE {v lam : Cx} {j S Kk : Nat} (hv : ZStrip j v) (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    Eqv (LInt (eE v (-lam)) (eE_locuc v lam) (eE_tdecay hv hS hlam)) (Tint v lam hS hlam + Lneg v lam hv hlam) :=
  add_respects (HInt_congr _ _ _ _ fun _ => eqv_refl _) (HInt_congr _ _ _ _ fun _ => eqv_refl _)

theorem Tint_resp {v v' lam lam' : Cx} (ev : Eqv v v') (elam : Eqv lam lam') {S S' Kk Kk' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S')))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) (hlam' : R.Le (R.ofQ (invSucc Kk')) lam'.re) :
    Eqv (Tint v lam hS hlam) (Tint v' lam' hS' hlam') :=
  HInt_congr _ _ _ _ fun _ => exp_respects (add_respects (mul_respects ev (eqv_refl _))
    (mul_respects (neg_respects elam) (eqv_refl _)))

/-! ## The fundamental theorem on the half-line -/

theorem ftc_tel_alg (A B : Cx) : Eqv ((A + -B) + -(-B)) A :=
  CE.eqv [A, B] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.neg (.var 1)))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- `(N+2)^{−2} ≤ 1/(k+1)` for `k ≤ N + 1`. -/
theorem rpow2_le_inv {k N : Nat} (h : k ≤ N + 1) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) (N + 1)) (R.ofQ (invSucc k)) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ 1 + R.ofQ (invSucc 0)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.rpow_anti h1 (N + 1)) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (invSucc_anti h)))
  exact R.eqv_trans (R.exp_respects (R.neg_respects (one_mulR _))) (R.exp_neg_lnat (N + 1))

/-- **`∫_0^∞ G' = −G(0)`** for a decaying antiderivative `G` with `G' = g` on every `[−M−1, M+1]`. -/
theorem hint_ftc {G g : R → Cx} {ωG : Nat → Nat → Nat} (hG : ∀ M, HasDerivRM G g (M + 1) (ωG M))
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) {ω : Nat → Nat → Nat} (hU : LocUC g ω) {K : Nat}
    (hD : RDecay g K) {K' : Nat} (hDG : RDecay G K') : Eqv (HInt g hU hD) (-G (R.ofQ 0)) := by
  show Eqv (dLim (hpiece g hU) (hpiece_bound hU hD)) _
  refine dLim_eqv_of _ (C := K') (fun k => k) fun k N hN => ?_
  have e1 := hpiece_dsum hU N
  have e2 := intI_ftc (hU (N + 1)) (hG N) hGe (Nat.le_add_left 1 N) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have e3 : Eqv (dsum (hpiece g hU) N + -(-G (R.ofQ 0))) (G (R.ofQ (mq (N + 1)))) :=
    eqv_trans (add_respects (eqv_trans e1 e2) (eqv_refl _)) (ftc_tel_alg _ _)
  have hb := hDG (N + 1) (R.ofQ (mq (N + 1))) (R.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects e3) (R.le_trans hb (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (rpow2_le_inv (Nat.le_succ_of_le hN))) (R.le_of_eqv ?_)))
  exact R.eqv_symm (ofQ_mul2 _ _)

/-! ## Integration by parts: the asymptotic direction -/

theorem eE_shift_alg (v lam X E : Cx) :
    Eqv ((v + -ofR (R.ofQ 1)) * X + (-lam) * E + X) (v * X + (-lam) * E) :=
  CE.eqv [v, lam, X, E]
    (e1 := .add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- `e^{(v−1)x − λeˣ} · eˣ = e^{vx − λeˣ}`. -/
theorem eE_mul_exp (v lam : Cx) (x : R) :
    Eqv (eE (v + -ofR (R.ofQ 1)) (-lam) x * exp (ofR x)) (eE v (-lam) x) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eE_shift_alg v lam (ofR x) (exp (ofR x))))

theorem eE_deriv_alg (F c a E : Cx) : Eqv (F * (c * ofR (R.ofQ 1) + a * E)) (c * F + a * (F * E)) :=
  CE.eqv [F, c, a, E]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.const 1)) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.var 1) (.var 0)) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (fun v => by cering) (fun v => by cering)

/-- **The derivative of `F = e^{(v−1)x − λeˣ}`** is `(v−1) F − λ e^{vx − λeˣ}`. -/
theorem eEm_deriv (v lam : Cx) (M : Nat) :
    HasDerivRM (eE (v + -ofR (R.ofQ 1)) (-lam))
      (fun x => (v + -ofR (R.ofQ 1)) * eE (v + -ofR (R.ofQ 1)) (-lam) x + (-lam) * eE v (-lam) x) M
      (ωEE (v + -ofR (R.ofQ 1)) (-lam) M) :=
  hasDerivRM_congr (eE_hasDerivRM' (v + -ofR (R.ofQ 1)) (-lam) M) fun x =>
    eqv_trans (eE_deriv_alg _ _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eE_mul_exp v lam x)))

theorem eE_zero_alg (c a : Cx) : Eqv (c * ofR (R.ofQ 0) + a * ofR (R.ofQ 1)) a :=
  CE.eqv [c, a] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (e2 := .var 1)
    (fun v => by cering) (fun v => by cering)

/-- `e^{c·0 + a·e⁰} = e^a`. -/
theorem eE_at_zero (c a : Cx) : Eqv (eE c a (R.ofQ 0)) (exp a) :=
  exp_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) exp_zero)) (eE_zero_alg c a))

theorem rec_alg (c lam A B E : Cx) (h : Eqv (c * A + (-lam) * B) (-E)) : Eqv (lam * B) (E + c * A) := by
  have e1 : Eqv (lam * B) (-(c * A + (-lam) * B) + c * A) :=
    CE.eqv [c, lam, A, B] (e1 := .mul (.var 1) (.var 3))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3)))) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering)
  have e2 : Eqv (-(-E) + c * A) (E + c * A) :=
    CE.eqv [c, A, E] (e1 := .add (.neg (.neg (.var 2))) (.mul (.var 0) (.var 1)))
      (e2 := .add (.var 2) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  exact eqv_trans e1 (eqv_trans (add_respects (neg_respects h) (eqv_refl _)) e2)

/-- **`λ T_λ(v) = e^{−λ} + (v − 1) T_λ(v − 1)`.** -/
theorem Tint_rec {v lam : Cx} {S S1 Kk : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS1 : R.Le (norm (v + -ofR (R.ofQ 1))) (R.ofQ (mq S1))) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    Eqv (lam * Tint v lam hS hlam) (exp (-lam) + (v + -ofR (R.ofQ 1)) * Tint (v + -ofR (R.ofQ 1)) lam hS1 hlam) := by
  have hU1 := locuc_cmul (v + -ofR (R.ofQ 1)) (eE_locuc (v + -ofR (R.ofQ 1)) lam)
  have hD1 := rdecay_cmul' (v + -ofR (R.ofQ 1)) (eE_rdecay hS1 hlam)
  have hU2 := locuc_cmul (-lam) (eE_locuc v lam)
  have hD2 := rdecay_cmul' (-lam) (eE_rdecay hS hlam)
  have hUg := locuc_add hU1 hU2
  have hDg := rdecay_add hD1 hD2
  have hF := hint_ftc (fun M => eEm_deriv v lam (M + 1)) (fun x y e => eE_resp _ _ x y e) hUg hDg (eE_rdecay hS1 hlam)
  have hsplit := HInt_add hU1 hD1 hU2 hD2 hUg hDg
  have hc1 := HInt_cmul (v + -ofR (R.ofQ 1)) (eE_locuc (v + -ofR (R.ofQ 1)) lam) (eE_rdecay hS1 hlam) hU1 hD1
  have hc2 := HInt_cmul (-lam) (eE_locuc v lam) (eE_rdecay hS hlam) hU2 hD2
  have h0 := eE_at_zero (v + -ofR (R.ofQ 1)) (-lam)
  refine rec_alg _ _ _ _ _ ?_
  exact eqv_trans (eqv_symm (eqv_trans hsplit (add_respects hc1 hc2))) (eqv_trans hF (neg_respects h0))

/-! ## Integration by parts: Kummer's direction -/

theorem negarg_alg (G : Cx) (h : R) : Eqv (-G * ofR h) (G * ofR (-h)) :=
  ⟨RE.eqv [G.re, G.im, h] (e1 := .add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.const 0))))
      (e2 := .add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.const 0)))) fun v => by qringc,
   RE.eqv [G.re, G.im, h] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.var 1)) (.var 2)))
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.neg (.var 2)))) fun v => by qringc⟩

/-- **The chain rule with `x ↦ −x`.** -/
theorem hasDerivRM_negarg {G g : R → Cx} {M : Nat} {ω : Nat → Nat} (h : HasDerivRM G g M ω)
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) :
    HasDerivRM (fun x => G (-x)) (fun x => -g (-x)) M ω := by
  intro k x hh hx hhM hs
  have e := h k (-x) (-hh) (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx) (R.le_of_eqv_of_le (R.abs_neg_eqv hh) hhM)
    (R.le_of_eqv_of_le (R.abs_neg_eqv hh) hs)
  have en : R.Eqv (-(x + hh)) (-x + -hh) := RE.eqv [x, hh] (e1 := .neg (.add (.var 0) (.var 1)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hGe _ _ en) (eqv_refl _))
    (neg_respects (negarg_alg _ _)))) (R.le_of_le_of_eqv e ?_)
  exact R.mul_respects (R.eqv_refl _) (R.abs_neg_eqv hh)

theorem eE_shift1_alg (v lam X E : Cx) :
    Eqv (v * X + (-lam) * E + X) ((v + ofR (R.ofQ 1)) * X + (-lam) * E) :=
  CE.eqv [v, lam, X, E]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 2))
    (e2 := .add (.mul (.add (.var 0) (.const 1)) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- `e^{vx − λeˣ} · eˣ = e^{(v+1)x − λeˣ}`. -/
theorem eE_mul_exp1 (v lam : Cx) (x : R) :
    Eqv (eE v (-lam) x * exp (ofR x)) (eE (v + ofR (R.ofQ 1)) (-lam) x) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eE_shift1_alg v lam (ofR x) (exp (ofR x))))

theorem negderiv_alg (c F a P : Cx) : Eqv (-(c * F + a * P)) ((-c) * F + (-a) * P) :=
  CE.eqv [c, F, a, P] (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.var 2)) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **The derivative of `u ↦ e^{−vu − λe^{−u}}`** is `−v e^{−vu − λe^{−u}} + λ e^{−(v+1)u − λe^{−u}}`. -/
theorem eEn_deriv (v lam : Cx) (M : Nat) :
    HasDerivRM (fun u => eE v (-lam) (-u))
      (fun u => (-v) * eE v (-lam) (-u) + (-(-lam)) * eE (v + ofR (R.ofQ 1)) (-lam) (-u)) M (ωEE v (-lam) M) :=
  hasDerivRM_congr (hasDerivRM_negarg (eE_hasDerivRM' v (-lam) M) fun x y e => eE_resp _ _ x y e) fun u =>
    eqv_trans (neg_respects (eqv_trans (eE_deriv_alg _ _ _ _)
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eE_mul_exp1 v lam (-u)))))) (negderiv_alg _ _ _ _)

theorem negzero_eqv : R.Eqv (-R.ofQ 0) (R.ofQ 0) :=
  RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2

theorem recL_alg (v lam A B E : Cx) (h : Eqv ((-v) * A + (-(-lam)) * B) (-E)) : Eqv (v * A) (E + lam * B) := by
  have e1 : Eqv (v * A) (-((-v) * A + (-(-lam)) * B) + lam * B) :=
    CE.eqv [v, lam, A, B] (e1 := .mul (.var 0) (.var 2))
      (e2 := .add (.neg (.add (.mul (.neg (.var 0)) (.var 2)) (.mul (.neg (.neg (.var 1))) (.var 3)))) (.mul (.var 1) (.var 3)))
      (fun v => by cering) (fun v => by cering)
  have e2 : Eqv (-(-E) + lam * B) (E + lam * B) :=
    CE.eqv [lam, B, E] (e1 := .add (.neg (.neg (.var 2))) (.mul (.var 0) (.var 1)))
      (e2 := .add (.var 2) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  exact eqv_trans e1 (eqv_trans (add_respects (neg_respects h) (eqv_refl _)) e2)

/-- **`v L_λ(v) = e^{−λ} + λ L_λ(v + 1)`.** -/
theorem Lneg_rec {v lam : Cx} {j Kk : Nat} (hv : ZStrip j v) (hv1 : ZStrip j (v + ofR (R.ofQ 1)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    Eqv (v * Lneg v lam hv hlam) (exp (-lam) + lam * Lneg (v + ofR (R.ofQ 1)) lam hv1 hlam) := by
  have hU1 := locuc_cmul (-v) (locuc_neg (eE_locuc v lam))
  have hD1 := rdecay_cmul' (-v) (eE_neg_rdecay hv hlam)
  have hU2 := locuc_cmul (-(-lam)) (locuc_neg (eE_locuc (v + ofR (R.ofQ 1)) lam))
  have hD2 := rdecay_cmul' (-(-lam)) (eE_neg_rdecay hv1 hlam)
  have hUg := locuc_add hU1 hU2
  have hDg := rdecay_add hD1 hD2
  have hF := hint_ftc (fun M => eEn_deriv v lam (M + 1))
    (fun x y e => eE_resp _ _ (-x) (-y) (R.neg_respects e)) hUg hDg (eE_neg_rdecay hv hlam)
  have hsplit := HInt_add hU1 hD1 hU2 hD2 hUg hDg
  have hc1 := HInt_cmul (-v) (locuc_neg (eE_locuc v lam)) (eE_neg_rdecay hv hlam) hU1 hD1
  have hc2 := HInt_cmul (-(-lam)) (locuc_neg (eE_locuc (v + ofR (R.ofQ 1)) lam)) (eE_neg_rdecay hv1 hlam) hU2 hD2
  have h0 : Eqv (eE v (-lam) (-R.ofQ 0)) (exp (-lam)) :=
    eqv_trans (eE_resp _ _ _ _ negzero_eqv) (eE_at_zero v (-lam))
  refine recL_alg _ _ _ _ _ ?_
  exact eqv_trans (eqv_symm (eqv_trans hsplit (add_respects hc1 hc2))) (eqv_trans hF (neg_respects h0))

/-! ## Crude remainder bounds -/

/-- **`‖T_λ(v)‖ ≤ 48 e^{−Re λ}`** for `Re v ≤ −1`. -/
theorem Tint_bd {v lam : Cx} {S Kk : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) (hv : R.Le v.re (-R.ofQ 1)) :
    R.Le (norm (Tint v lam hS hlam)) (R.ofQ (mq 48) * R.exp (-lam.re)) := by
  have hlam0 : R.Le (R.ofQ 0) lam.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hlam
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 12) * R.exp (-lam.re)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  refine R.le_trans (HInt_le _ _ hc fun n u hu => ?_) (R.le_of_eqv (RE.eqv [R.exp (-lam.re)]
    (e1 := .mul (.mul (.const (mq 12)) (.var 0)) (.const (mq 4))) (e2 := .mul (.const (mq 48)) (.var 0))
    fun v => by simp only [RE.ev]; qeq))
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  -- the exponent: `Re v · u − Re λ · eᵘ ≤ −u − Re λ`
  have hE : R.Le (v.re * u + -(lam.re * R.exp u)) (-u + -lam.re) := by
    refine R.add_le_add (R.le_trans (R.mul_le_mul_nonneg hv hu0) (R.le_of_eqv (RE.eqv [u]
      (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0)) fun v => by qringc))) (R.neg_le_neg ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [lam.re] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qringc)) (R.mul_le_mul_left' hlam0 (exp_ge_one hu0))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam u))) (R.le_trans (R.exp_mono hE)
      (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_nonneg (R.le_trans (R.exp_mono (R.neg_le_neg hu))
        (exp_neg_n_le n)) (R.exp_nonneg _)))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n, R.exp (-lam.re)]
    (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq 6)) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const (mq 12)) (.var 1)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **`‖L_λ(v)‖ ≤ 48`** for `Re v ≥ 1`. -/
theorem Lneg_bd {v lam : Cx} {j Kk : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re)
    (hv1 : R.Le (R.ofQ 1) v.re) : R.Le (norm (Lneg v lam hv hlam)) (R.ofQ (mq 48)) := by
  have hlam0 : R.Le (R.ofQ 0) lam.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hlam
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 12)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (HInt_le _ _ hc fun n u hu => ?_) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq 12)) (.const (mq 4))) (e2 := .const (mq 48)) fun v => by simp only [RE.ev]; decide))
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  -- the exponent: `Re v · (−u) − Re λ · e^{−u} ≤ −u`
  have hE : R.Le (v.re * -u + -(lam.re * R.exp (-u))) (-u) := by
    have h1 : R.Le u (v.re * u) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (one_mulR u))) (R.mul_le_mul_nonneg hv1 hu0)
    refine R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [v.re, u] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qring)) (R.neg_le_neg (R.mul_nonneg hlam0 (R.exp_nonneg _)))) ?_
    refine R.le_trans (R.add_le_add (R.neg_le_neg h1) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [u] (e1 := .add (.neg (.var 0)) (.neg (.const 0))) (e2 := .neg (.var 0)) fun v => by qringc
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam (-u)))) (R.le_trans (R.exp_mono hE)
      (R.le_trans (R.exp_mono (R.neg_le_neg hu)) (exp_neg_n_le n))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq 6)) (.var 0)))
    (e2 := .mul (.const (mq 12)) (.var 0)) fun v => by simp only [RE.ev]; qeq

end Cx

end TDLean.Constructive
