/-
  TDLean.Constructive.CxMonoSign -- **from the monotonicity form to the sign of `Re (ξ′ · conj ξ)`, and the rate form
  implies the plain form** (implications between reformulation-side statements; RH stays open).

  In `w`-coordinates (`Cx.Xi w = ξ(2w)`, critical line `Re w = 1/4`, derivative `Cx.Xid`):
  * `Cx.XiMono` (`TDLean.Constructive.CxMonoDef`): `|ξ(w − γ)| ≤ |ξ(w)|` for every rational `γ > 0` and `Re w ≥ 1/4 + γ/2`;
  * `Cx.XiMonoS`, `Cx.XiSign` (`TDLean.Constructive.CxMonoSDef`): the form with an exponential rate, and
    `Re (ξ′(w) · conj ξ(w)) ≥ 0` on `Re w ≥ 1/4`.

  Statements:
  * `Cx.ms_step`, `Cx.ms_half_step`: `(t + γ + iy) − γ = t + iy`, and `1/4 ≤ t` gives `1/4 + γ/2 ≤ t + γ` (`γ ≥ 0`).
  * **`Cx.mono_sign : XiMono → XiSign`**. At a height `y`, `N(t) = |Xi (t + iy)|²` has the derivative
    `2 Re (Xid · conj Xi)(t + iy)` (`Cx.far_normSq_deriv`); `XiMono` at the point `t + γ + iy` gives
    `N(t) ≤ N(t + γ)` for `t ≥ 1/4`, and nondecreasing forward steps give a nonnegative derivative
    (`R.ms_deriv_nonneg`).
  * **`Cx.monoS_mono : XiMonoS → XiMono`**: the rate `κ = 0` (and `X` a rational bound for `Re w`).

  Neither `XiMono` nor `XiMonoS` is proved: `XiMono` implies the Riemann hypothesis (`Cx.mono_rh`), and these are
  implications between such statements. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoSDef
import TDLean.Constructive.CxMonoSignR

namespace TDLean.Constructive
open Q
set_option linter.unusedSimpArgs false

namespace Cx

/-- One step back along a horizontal line: `(t + γ + iy) − γ = t + iy`. -/
theorem ms_step (t y : R) (γ : Q) : Eqv ((⟨t + R.ofQ γ, y⟩ : Cx) + -ofR (R.ofQ γ)) ⟨t, y⟩ :=
  ⟨RE.eqv [t] (e1 := .add (.add (.var 0) (.const γ)) (.neg (.const γ))) (e2 := .var 0) fun v => by qring,
   RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc⟩

/-- `1/4 ≤ t` gives `1/4 + γ/2 ≤ t + γ`, for a rational `γ ≥ 0`. -/
theorem ms_half_step {t : R} {γ : Q} (hγ : Q.Le 0 γ) (ht : R.Le (R.ofQ (invSucc 3)) t) :
    R.Le (R.ofQ (invSucc 3 + γ * invSucc 1)) (t + R.ofQ γ) := by
  have h1 : R.Le (R.ofQ γ * R.ofQ (invSucc 1)) (R.ofQ γ * R.ofQ 1) :=
    R.mul_le_mul_left' (R.ofQ_le hγ) (R.ofQ_le (invSucc_le_one 1))
  have h2 : R.Le (R.ofQ (invSucc 3) + R.ofQ γ * R.ofQ (invSucc 1)) (t + R.ofQ γ * R.ofQ 1) := R.add_le_add ht h1
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 3 + γ * invSucc 1))
      (e2 := .add (.const (invSucc 3)) (.mul (.const γ) (.const (invSucc 1)))) fun _ => Q.eqv_refl _)
    (R.le_of_le_of_eqv h2 (RE.eqv [t] (e1 := .add (.var 0) (.mul (.const γ) (.const 1)))
      (e2 := .add (.var 0) (.const γ)) fun v => by qringc))

/-- `0 < 1/(n+1)`. -/
theorem ms_invSucc_pos (n : Nat) : Q.Lt 0 (invSucc n) := by
  unfold Q.Lt invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

/-- **The monotonicity form gives the sign of `Re (ξ′ · conj ξ)`**: `XiMono → XiSign`. -/
theorem mono_sign (hM : XiMono) : XiSign := by
  intro w hre
  obtain ⟨ω, hN⟩ := far_normSq_deriv (F := Xi) (G := Xid)
    (S := (R.bound w.re + 1) + (R.bound w.re + 1) + R.bound w.im) (Xi_hasDeriv _).2 (fun e => Xi_respects e)
    (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) w.im (M := R.bound w.re + 1) (Nat.le_refl _)
  have hinc : ∀ n : Nat,
      R.Le (normSq (Xi ⟨w.re, w.im⟩)) (normSq (Xi ⟨w.re + R.ofQ (invSucc n), w.im⟩)) := fun n => by
    have h1 : R.Le (normSq (Xi ((⟨w.re + R.ofQ (invSucc n), w.im⟩ : Cx) + -ofR (R.ofQ (invSucc n)))))
        (normSq (Xi ⟨w.re + R.ofQ (invSucc n), w.im⟩)) :=
      hM (invSucc n) (ms_invSucc_pos n) ⟨w.re + R.ofQ (invSucc n), w.im⟩ (ms_half_step (invSucc_nonneg n) hre)
    exact R.le_of_eqv_of_le (R.eqv_symm (normSq_respects (Xi_respects (ms_step w.re w.im (invSucc n))))) h1
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (Xid ⟨w.re, w.im⟩ * conj (Xi ⟨w.re, w.im⟩)).re) :=
    R.ms_deriv_nonneg hN (Nat.succ_le_succ (Nat.zero_le _)) (R.abs_le_bound1 w.re) hinc
  exact R.ms_half_nonneg h2

/-- **The rate form implies the plain form**: `XiMonoS → XiMono` (rate `κ = 0`). -/
theorem monoS_mono (hS : XiMonoS) : XiMono := by
  intro γ hγ w hre
  have hX : Q.Le (mq 4 + γ) (mq (R.bound w.re + 4) + γ) :=
    Q.add_le_add (ofInt_le (Int.ofNat_le.mpr (Nat.le_add_left 4 _))) (Q.le_refl _)
  have hκ : Q.Le ((0 + 0) * (mq (R.bound w.re + 4) + γ + -(invSucc 3 + γ * invSucc 1))) (invSucc 4 * γ) :=
    Q.le_of_eqv_of_le (Q.eqv_symm (by qeq)) (Q.mul_nonneg (invSucc_nonneg 4) (Q.le_of_lt hγ))
  have hb : Q.Le (mq (R.bound w.re)) (mq (R.bound w.re + 4)) := ofInt_le (Int.ofNat_le.mpr (Nat.le_add_right _ 4))
  have hwX : R.Le w.re (R.ofQ (mq (R.bound w.re + 4) + γ)) :=
    R.le_trans (le_bound_mq w.re) (R.ofQ_le (Q.le_trans hb (Q.le_add_of_nonneg_right (Q.le_of_lt hγ))))
  have h := hS γ (mq (R.bound w.re + 4) + γ) 0 hγ hX hκ w hre hwX
  have e1 : R.Eqv (R.exp (R.ofQ (0 + 0) * (w.re + -R.ofQ (invSucc 3 + γ * invSucc 1)))) (R.ofQ 1) :=
    R.eqv_trans (R.exp_respects (RE.eqv [w.re + -R.ofQ (invSucc 3 + γ * invSucc 1)]
      (e1 := .mul (.const (0 + 0)) (.var 0)) (e2 := .const 0) fun v => by qringc)) R.exp_zero
  have e2 : R.Eqv (normSq (Xi (w + -ofR (R.ofQ γ))))
      (R.exp (R.ofQ (0 + 0) * (w.re + -R.ofQ (invSucc 3 + γ * invSucc 1))) * normSq (Xi (w + -ofR (R.ofQ γ)))) :=
    R.eqv_trans (RE.eqv [normSq (Xi (w + -ofR (R.ofQ γ)))] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc) (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _))
  exact R.le_of_eqv_of_le e2 h

end Cx
end TDLean.Constructive
