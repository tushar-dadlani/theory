/-
  TDLean.Constructive.CxQuasiMono -- **W831: the monotonicity rung of the quasi-RH ladder at every rational `σ ≥ 0`:
  `|ξ|` non-decreasing to the right on `Re s ≥ σ` leaves no zero of `ξ` with `Re s > σ`** (move 8 of
  `docs/rh_status.md`; generalises `Cx.mono_xi_nozero` (W788) from `σ = ½`).

  Coordinate `w = s/2` (the half-plane `Re s ≥ σ` is `Re w ≥ σ/2`).
  * **`Cx.MonoFrom σ`**: for every rational `γ > 0` and every `w` with `Re w ≥ σ/2 + γ` (so that `w` and `w − γ` both lie
    in `Re w ≥ σ/2`), `|ξ(w − γ)| ≤ |ξ(w)|`. At `σ = ½` it is implied by `Cx.XiMono`, whose threshold `1/4 + γ/2` is
    the symmetric (weaker) one (`Cx.monoFrom_half_of_mono`).
  * `Cx.mono_seg_Q`, `Cx.mono_chain_Q`: a zero with `Re w ≥ σ/2 + 1/(n+1)` gives zeros at `w − 1/(j+1)`, `j ≥ n`, then
    (identity theorem, `Cx.xi_ident`) `ξ = 0` on a chain of discs reaching `Re w ≥ 1`, where `ξ ≠ 0` (`Cx.xi_nz_right`).
  * **`Cx.monoFrom_nozero`**: `MonoFrom σ`, `Re w ≥ σ/2 + 1/(m+1)` and `ξ(w) = 0` are contradictory.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoConvIdent
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-- **The monotonicity rung at `σ`**: `|ξ|` is non-decreasing to the right on `Re s ≥ σ` (in `w = s/2`: for `γ > 0` and
  `Re w ≥ σ/2 + γ`, `|ξ(w − γ)| ≤ |ξ(w)|`). -/
def MonoFrom (σ : Q) : Prop :=
  ∀ γ : Q, Q.Lt 0 γ → ∀ w : Cx, R.Le (R.ofQ (σ * invSucc 1 + γ)) w.re →
    R.Le (normSq (Xi (w + -ofR (R.ofQ γ)))) (normSq (Xi w))

theorem qm_half_le {γ : Q} (h : Q.Le 0 γ) : Q.Le (γ * invSucc 1) γ := by
  unfold Q.Le invSucc at *; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  have hd := γ.den_pos
  have h1 : (0 : Int) ≤ γ.num * (γ.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have e1 : γ.num * 1 * (γ.den : Int) = γ.num * (γ.den : Int) := by iring
  have e2 : γ.num * ((γ.den : Int) * 2) = 2 * (γ.num * (γ.den : Int)) := by iring
  rw [e1, e2]; omega

/-- At `σ = ½` the symmetric form `Cx.XiMono` gives `MonoFrom ½`. -/
theorem monoFrom_half_of_mono (hM : XiMono) : MonoFrom (invSucc 1) := fun γ hγ w hw =>
  hM γ hγ w (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_of_eqv (by unfold Q.Eqv invSucc; decide)) (qm_half_le (Q.le_of_lt hγ)))) hw)

/-- A zero moves left under `MonoFrom σ`. -/
theorem mono_zero_left_Q {σ : Q} (hM : MonoFrom σ) {w : Cx} {γ : Q} (hγ : Q.Lt 0 γ)
    (hw : R.Le (R.ofQ (σ * invSucc 1 + γ)) w.re) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    Eqv (Xi (w + -ofR (R.ofQ γ))) (ofR (R.ofQ 0)) := by
  have h1 : R.Le (normSq (Xi (w + -ofR (R.ofQ γ)))) (normSq (Xi w)) := hM γ hγ w hw
  have e0 : R.Eqv (normSq (Xi w)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  exact eqv_zero_of_normSq (R.le_antisymm (R.le_trans h1 (R.le_of_eqv e0)) (normSq_nonneg _))

theorem mono_seg_Q {σ : Q} (hM : MonoFrom σ) {w : Cx} {n : Nat} (hre : R.Le (R.ofQ (σ * invSucc 1 + invSucc n)) w.re)
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {j : Nat} (hj : n ≤ j) : Eqv (Xi (segPt w dNeg j)) (ofR (R.ofQ 0)) := by
  have hq : Q.Le (σ * invSucc 1 + invSucc j) (σ * invSucc 1 + invSucc n) := qadd_l _ (invSucc_anti hj)
  have hz : Eqv (Xi (w + -ofR (R.ofQ (invSucc j)))) (ofR (R.ofQ 0)) :=
    mono_zero_left_Q hM (invSucc_pos' j) (R.le_trans (R.ofQ_le hq) hre) h0
  exact eqv_trans (Xi_respects (eqv_symm (seg_neg w j))) hz

/-- **The chain** at `σ`. -/
theorem mono_chain_Q {σ : Q} (hM : MonoFrom σ) {S n : Nat} {w : Cx} (hS : Ball S w)
    (hre : R.Le (R.ofQ (σ * invSucc 1 + invSucc n)) w.re) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    ∀ k, k ≤ 4 * (n + 3) + 4 → ∀ z, R.Le (norm (z + -mnC w (n + 3) k)) (R.ofQ (invSucc (4 * (n + 3) + 3))) →
      Eqv (Xi z) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have hz' : R.Le (norm (z + -w)) (R.ofQ (invSucc (4 * (n + 3) + 3))) :=
      R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl z) (neg_respects (eqv_symm (mnC_zero w (n + 3)))))) hz
    have hseg : ∀ j, 4 * (n + 3) + 3 ≤ j → Eqv (Xi (segPt w dNeg j)) (ofR (R.ofQ 0)) :=
      fun j hj => mono_seg_Q hM hre h0 (by omega)
    exact xi_ident hS dir_neg norm_dNeg_le hseg hz'
  | succ k ih =>
    intro hk z hz
    have ihk := ih (by omega)
    have hseg : ∀ j, 4 * (n + 3) + 3 ≤ j → Eqv (Xi (segPt (mnC w (n + 3) (k + 1)) dNeg j)) (ofR (R.ofQ 0)) :=
      fun j hj => ihk _ (mnC_shift_norm w hj k)
    exact xi_ident (mnC_ball hS hk) dir_neg norm_dNeg_le hseg hz

/-- **Under `MonoFrom σ` (`σ ≥ 0`), `ξ` has no exact zero with `Re w ≥ σ/2 + 1/(m+1)`.** -/
theorem monoFrom_nozero {σ : Q} (hσ : Q.Le 0 σ) (hM : MonoFrom σ) (w : Cx) (m : Nat)
    (hre : R.Le (R.ofQ (σ * invSucc 1 + invSucc m)) w.re) : Eqv (Xi w) (ofR (R.ofQ 0)) → False := by
  intro h0
  have hS : Ball (R.bound (norm w)) w := le_bound_mq (norm w)
  have hz : Eqv (Xi (mnC w (m + 3) (4 * (m + 3) + 4))) (ofR (R.ofQ 0)) :=
    mono_chain_Q hM hS hre h0 _ (Nat.le_refl _) _
      (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _)))
  have hb : Ball (R.bound (norm w) + 1) (mnC w (m + 3) (4 * (m + 3) + 4)) := mnC_ball hS (Nat.le_refl _)
  have hw0 : R.Le (R.ofQ 0) w.re :=
    R.le_trans (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg hσ (invSucc_nonneg 1)) (invSucc_nonneg m))) hre
  have e : R.Eqv (R.ofQ 1) (R.ofQ 0 + R.ofQ (mq (4 * (m + 3) + 4) * invSucc (4 * (m + 3) + 3))) :=
    RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const (mq (4 * (m + 3) + 4) * invSucc (4 * (m + 3) + 3))))
      fun v => by simp only [RE.ev]; qeq
  have h1 : R.Le (R.ofQ 1) (mnC w (m + 3) (4 * (m + 3) + 4)).re :=
    R.le_of_eqv_of_le e (R.add_le_add hw0 (R.le_refl _))
  exact xi_nz_right h1 hb hz

end Cx

end TDLean.Constructive
