/-
  TDLean.Constructive.CxLineK4UC -- **the line integral `J_m(y) = ∫_ℝ e^{im(x+iy)} (x+iy)^{−4} dx` is defined**
  (Move 7, stage 2, the bridge, part 3 completed; W821).

  * `Cx.lkD B z`: `‖z‖ ≤ B` and `z` in the box `[−B, B]²`; on it `φ(z) = e^{imz}K(z)⁴` is uniformly continuous with
    modulus as data (`Cx.phi_ucs`, a dependent pair: the modulus is read off the proof) and bounded (`Cx.phi_bd`);
  * **`Cx.lineK4_loc`**: local uniform continuity of `u ↦ φ(u + iy)` (`|y| ≤ Y`);
  * **`Cx.JK4 E₀ m y`** `= ∫_ℝ φ(x + iy) dx` (`Cx.LInt`), for `1/(E₀+1) ≤ |y| ≤ Y`, `|m| ≤ Bm`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineK4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The domain on which `φ` is handled: `‖z‖ ≤ B` and `|Re z|, |Im z| ≤ B`. -/
abbrev lkD (B : Nat) (z : Cx) : Prop := Ball B z ∧ PBox 0 0 B z

/-- `K⁴` is uniformly continuous on the box, with its modulus. -/
def k4_ucs (E0 B : Nat) : (ω : Nat → Nat) ×'
    UCS (lkD B) (fun z => rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z) ω :=
  have uK : UCS (lkD B) (rxKK E0) (fun k => kL (E0 + 1) B * (k + 1)) := (kern_ucs 0 0 (E0 + 1) B).mono fun _ hz => hz.2
  have bK : ∀ z, lkD B z → R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 B))) := fun _ hz => rxK_bd hz.2
  have uK2 := ucs_mul uK uK bK bK
  have uK3 := ucs_mul uK2 uK (fun z hz => bd_mul (bK z hz) (bK z hz)) bK
  ⟨_, ucs_mul uK3 uK (fun z hz => bd_mul (bd_mul (bK z hz) (bK z hz)) (bK z hz)) bK⟩

theorem k4_bd {E0 B : Nat} {z : Cx} (hz : lkD B z) :
    R.Le (norm (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z))
      (R.ofQ (mq (rxBK E0 B * rxBK E0 B * rxBK E0 B * rxBK E0 B))) :=
  bd_mul (bd_mul (bd_mul (rxK_bd hz.2) (rxK_bd hz.2)) (rxK_bd hz.2)) (rxK_bd hz.2)

/-- **`φ = e^{imz}K⁴` is uniformly continuous on `lkD B`.** -/
def phi_ucs (E0 : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (B : Nat) :
    (ω : Nat → Nat) ×' UCS (lkD B) (PhiK4 E0 m) ω :=
  have uE : UCS (lkD B) (eIm m) _ := ((phiEnt m hm).uc B).mono fun _ hz => hz.1
  have bE : ∀ z, lkD B z → R.Le (norm (eIm m z)) (R.ofQ (mq ((phiEnt m hm).B B))) := fun z hz => (phiEnt m hm).bF B z hz.1
  ⟨_, ucs_mul uE (k4_ucs E0 B).2 bE fun _ hz => k4_bd hz⟩

theorem phi_bd (E0 : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {B : Nat} {z : Cx} (hz : lkD B z) :
    R.Le (norm (PhiK4 E0 m z)) (R.ofQ (mq ((phiEnt m hm).B B * (rxBK E0 B * rxBK E0 B * rxBK E0 B * rxBK E0 B)))) :=
  bd_mul ((phiEnt m hm).bF B z hz.1) (k4_bd hz)

/-- Points of the line `Im z = y` with `|u| ≤ A` lie in `lkD (A + Y)`. -/
theorem line_in_phiD {y : Q} {Y A : Nat} (hyY : R.Le (R.abs (R.ofQ y)) (R.ofQ (mq Y))) {u : R}
    (hu : R.Le (R.abs u) (R.ofQ (mq A))) : lkD (A + Y) ⟨u, R.ofQ y⟩ := by
  have hAY : ∀ {a : R} {A' : Nat}, R.Le (R.abs a) (R.ofQ (mq A')) → R.Le (R.abs a) (R.ofQ (mq (A' + Y))) :=
    fun h => R.le_trans h (R.ofQ_le (mq_le_of (Nat.le_add_right _ _)))
  refine ⟨R.le_trans (R.add_le_add hu hyY) (R.le_of_eqv (mq_add _ _)), ?_, ?_⟩
  · exact R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qrc))) (R.le_trans hu (R.ofQ_le (mq_le_of (Nat.le_add_right _ _))))
  · exact R.le_trans (R.le_of_eqv (abs_y0 y)) (R.le_trans hyY (R.ofQ_le (mq_le_of (Nat.le_add_left _ _))))

/-- **Local uniform continuity of `u ↦ φ(u + iy)`.** -/
def lineK4_loc (E0 : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {y : Q} {Y : Nat}
    (hyY : R.Le (R.abs (R.ofQ y)) (R.ofQ (mq Y))) :
    (ω : Nat → Nat → Nat) ×' LocUC (lineK4 E0 m y) ω :=
  ⟨fun A => (phi_ucs E0 hm (A + Y)).1, fun A k u v hu hv h =>
    (phi_ucs E0 hm (A + Y)).2 k _ _ (line_in_phiD hyY hu) (line_in_phiD hyY hv)
      (R.le_trans (rxnorm_h_sub u v y) h)⟩

/-- **`J_m(y) = ∫_ℝ e^{im(x+iy)} K(x+iy)⁴ dx`** (`K = 1/z` on the line). -/
def JK4 (E0 : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {y : Q} {Y : Nat}
    (hyF : R.Le (R.ofQ (invSucc E0)) (R.abs (R.ofQ y))) (hyY : R.Le (R.abs (R.ofQ y)) (R.ofQ (mq Y))) : Cx :=
  LInt (lineK4 E0 m y) (lineK4_loc E0 hm hyY).2 (lineK4_tdecay hm hyF hyY)

end Cx

end TDLean.Constructive
