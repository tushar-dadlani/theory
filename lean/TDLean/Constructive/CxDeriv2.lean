/-
  TDLean.Constructive.CxDeriv2 -- **the derivative of a holomorphic function on a rectangle is differentiable on
  every inner rectangle, with a bound** (W602, Turing's bound TB1c, first brick).

  `Cx.holo_deriv` (CxHoloDeriv) gives, around each centre `z₀`, the derivative `S''(z − z₀)` of `F'` on the disc
  `‖z − z₀‖ ≤ 1/(8m+8)` with a modulus that does not depend on the centre. Taking the centre to be the point itself:
  for `G` with `HoloR rB G G'` and a rectangle `r` whose `4/(m+1)`-neighbourhood lies in `rB`,
  * **`Cx.G2r hB hsub z hz`** `:= S''_z(0)` is a second derivative of `G` at `z ∈ r`,
  * **`Cx.deriv2_rect`**: `HasDerivOnD r.In G' G2r` with the uniform modulus of `holo_deriv` (and `‖h‖ ≤ 1/(8m+8)`),
  * **`Cx.G2r_bd`**: `‖G2r‖ ≤ B₂(B, m)` from the power-series bound `Cx.psumRho_norm_le`.
  Cauchy's theorem for rectangles (`Cx.rect_cauchy`) needs only a derivative with a modulus and the product rule
  `Cx.mulD` needs only a bound on it, so this is all that the weighted logarithmic derivative `(z − c₀) G'/G` will need.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoloDeriv
import TDLean.Constructive.CxLogDerivHolo
import TDLean.Constructive.CxWindF
import TDLean.Constructive.CxCE

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The small disc `‖w − z‖ ≤ 3/(m+1)` lies in the Taylor disc `‖w − z‖ ≤ 4/(m+1)`. -/
theorem DS_DB' {z0 : Cx} {m : Nat} {w : Cx} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (Q.mul_le_mul (ofInt_nonneg 3) (ofInt_le (by omega)) (invSucc_nonneg m) (Q.le_refl _)))

/-- A point lies in its own disc `‖z − z‖ ≤ 1/(8m+8)`. -/
theorem D8_self (z : Cx) (m : Nat) : D8 z m z :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _))

section
variable {rB : Rct} {G G' : Cx → Cx} (hB : HoloR rB G G') {m : Nat} {r : Rct}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rB.In w)

include hB hsub

/-- `G` is uniformly continuous on the small disc around `z ∈ r` (restriction of `hB.uF`). -/
theorem d2uc (z : Cx) (hz : r.In z) : ∀ k a b, DS z m a → DS z m b → R.Le (norm (a + -b)) (R.ofQ (invSucc (hB.ωF k))) →
    R.Le (norm (G a + -G b)) (R.ofQ (invSucc k)) :=
  fun k a b ha hb h => hB.uF k a b (hsub z hz a (DS_DB' ha)) (hsub z hz b (DS_DB' hb)) h

/-- `G` is bounded on the small disc around `z ∈ r`. -/
theorem d2bd (z : Cx) (hz : r.In z) : ∀ w, DS z m w → R.Le (norm (G w)) (R.ofQ (mq hB.B)) :=
  fun w hw => hB.bF w (hsub z hz w (DS_DB' hw))

/-- **The second derivative** of `G` at `z ∈ r`: the value at `0` of the twice-differentiated Taylor series centred at `z`. -/
def G2r (z : Cx) (hz : r.In z) : Cx := Sdd (d2uc hB hsub z hz) (d2bd hB hsub z hz) z (D8_self z m)

/-- The modulus of `deriv2_rect`: that of `holo_deriv`, and `‖h‖ ≤ 1/(8m+8)`. -/
abbrev ω2 (B m k : Nat) : Nat := dC (2 * (B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1) + (8 * m + 7)

/-- **`G'` has the derivative `G2r` on `r`**, with a uniform modulus. -/
theorem deriv2_rect : HasDerivOnD r.In (fun z _ => G' z) (G2r hB hsub) (ω2 hB.B m) := by
  intro k z h hz hzh hh
  have hF : HasDerivOnD (DB z m) (fun w _ => G w) (fun w _ => G' w) hB.ωd :=
    fun k a b ha hab hab' => hB.der k a b (hsub z hz a ha) (hsub z hz _ hab) hab'
  have hd : HasDerivOnD (D8 z m) (fun w _ => G' w) (fun w hw => Sdd (d2uc hB hsub z hz) (d2bd hB hsub z hz) w hw)
      (fun k => dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)) :=
    holo_deriv hF hB.eF hB.eF' (fun w hw => hB.bF w (hsub z hz w hw)) (fun w hw => hB.bF' w (hsub z hz w hw))
      (d2uc hB hsub z hz) (d2bd hB hsub z hz)
  have e : Eqv ((z + h) + -z) h :=
    CE.eqv [z, h] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (fun v => by cering) (fun v => by cering)
  have h8 : D8 z m (z + h) :=
    R.le_of_eqv_of_le (norm_respects e) (R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have hh' : R.Le (norm h) (R.ofQ (invSucc (dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)))) :=
    R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have key := hd k z h (D8_self z m) h8 hh'
  exact key

/-- The bound on `G2r`. -/
abbrev B2r (B m : Nat) : Nat :=
  2 * (B * 2) * (m + 1) * (2 * 1 + 2) * (2 * m + 1 + 1) * (2 * (2 * 1) + 2) * (2 * (2 * 1) + 1) + 2

/-- **`‖G2r‖ ≤ B₂`** on `r`. -/
theorem G2r_bd (z : Cx) (hz : r.In z) : R.Le (norm (G2r hB hsub z hz)) (R.ofQ (mq (B2r hB.B m))) :=
  psumRho_norm_le (rho_d_nonneg (rho_d_nonneg (invSucc_nonneg m) 1) (2 * 1))
    (dCoeffs_rho (rho_d_nonneg (invSucc_nonneg m) 1) (hj2 m)
      (dCoeffs_rho (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho (d2uc hB hsub z hz) (d2bd hB hsub z hz)) 1) (2 * 1))
    (disk_d (h8d (D8_self z m)))

end

/-- **Packaged**: the derivative of a `HoloR` function is differentiable and bounded on every inner rectangle. -/
theorem holoR_deriv2 {rB : Rct} {G G' : Cx → Cx} (hB : HoloR rB G G') {m : Nat} {r : Rct}
    (hsub : ∀ z, r.In z → ∀ w, DB z m w → rB.In w) :
    ∃ (G2r : (z : Cx) → r.In z → Cx) (ω : Nat → Nat) (B2r : Nat),
      HasDerivOnD r.In (fun z _ => G' z) G2r ω ∧ ∀ z hz, R.Le (norm (G2r z hz)) (R.ofQ (mq B2r)) :=
  ⟨G2r hB hsub, ω2 hB.B m, B2r hB.B m, deriv2_rect hB hsub, G2r_bd hB hsub⟩

end Cx

end TDLean.Constructive
