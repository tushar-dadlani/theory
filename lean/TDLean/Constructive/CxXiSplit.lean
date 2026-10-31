/-
  TDLean.Constructive.CxXiSplit -- **`ξ = G · ζ(2w)` pointwise, and `log|ξ| = log|G| + log|ζ(2w)|`** (W620, Turing's
  bound TB5, part 7).

  On the strip domain `FD j S k` (`Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, `‖w − ½‖ ≥ 1/(k+1)`) and inside the clamping rectangle `r_C`
  of the `Γ`-factor (W617), `ξ(w) = G(w) · ζ(2w)` with `G = GmT`, the clamped `2w(w − ½)π^{−w}Γ(w)` (`Cx.xi_split_pt`,
  from `Cx.Xi_strip` and `Cx.GFd_resp`). The logarithm of a product of two reals bounded below splits
  (`R.logC_mul_low`, from `R.log_mul` through the clamps), hence **`log|ξ(w)|² = log|G(w)|² + log|ζ(2w)|²`** wherever the
  three are bounded below (`Cx.xi_logsplit`); along a horizontal side of a rectangle `r` in that domain the
  `log|ξ|`-integrand of the first moment is that of `G` plus `½ log|ζ(2w)|²` (`Cx.sideUs_split`). On a horizontal side
  of the right half this splits the `log|ξ|`-integrand of the folded first moment (`Cx.wind1_re_xi_half`) into the
  `G`-part, cancelled by `Cx.wind1_re_G`, and `log|ζ|`, bounded by
  the log-scale estimates of W611–W613.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamMom

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`log(yz) = log y + log z`** for reals bounded below, through the clamps of `R.logC`. -/
theorem R.logC_mul_low {c1 c2 c3 : Nat} {y z : R} (hy : R.Le (R.ofQ (invSucc c1)) y) (hz : R.Le (R.ofQ (invSucc c2)) z)
    (hyz : R.Le (R.ofQ (invSucc c3)) (y * z)) : R.Eqv (R.logC c3 (y * z)) (R.logC c1 y + R.logC c2 z) :=
  R.eqv_trans (R.log_respects _ ((R.clampPB c1 y).mul (R.clampPB c2 z))
      (R.eqv_trans (R.clamp_eqv hyz) (R.eqv_symm (R.mul_respects (R.clamp_eqv hy) (R.clamp_eqv hz)))))
    (R.log_mul _ _)

/-- `ζ(2w)` on the strip domain. -/
abbrev Zw {j S k : Nat} {w : Cx} (hw : FD j S k w) : Cx :=
  zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩

section
variable {j S k : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w)

/-- **`ξ(w) = G(w) · ζ(2w)`** on the strip domain inside `r_C`. -/
theorem xi_split_pt {w : Cx} (hw : FD j S k w) (hwC : rC.In w) : Eqv (Xi w) (GmT hC w * Zw hw) :=
  eqv_trans (Xi_strip hw) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_respects (GFd_resp (FD_gd hw) _ (eqv_symm (clRB_eqv hwC))) (eqv_refl _)))

theorem xi_normSq_split {w : Cx} (hw : FD j S k w) (hwC : rC.In w) :
    R.Eqv (normSq (Xi w)) (normSq (GmT hC w) * normSq (Zw hw)) :=
  R.eqv_trans (normSq_respects (xi_split_pt hC hw hwC)) (normSq_mul _ _)

/-- **`log|ξ(w)|² = log|G(w)|² + log|ζ(2w)|²`** where the three are bounded below. -/
theorem xi_logsplit {w : Cx} (hw : FD j S k w) (hwC : rC.In w) {c1 c2 c3 : Nat}
    (hG : R.Le (R.ofQ (invSucc c1)) (normSq (GmT hC w))) (hZ : R.Le (R.ofQ (invSucc c2)) (normSq (Zw hw)))
    (hX : R.Le (R.ofQ (invSucc c3)) (normSq (Xi w))) :
    R.Eqv (R.logC c3 (normSq (Xi w))) (R.logC c1 (normSq (GmT hC w)) + R.logC c2 (normSq (Zw hw))) :=
  R.eqv_trans (R.logC_respects c3 (xi_normSq_split hC hw hwC))
    (R.logC_mul_low hG hZ (R.le_trans hX (R.le_of_eqv (xi_normSq_split hC hw hwC))))

theorem half_add_alg (a b : R) : R.Eqv (R.ofQ qhalf * (a + b)) (R.ofQ qhalf * a + R.ofQ qhalf * b) :=
  RE.eqv [a, b] (e1 := .mul (.const qhalf) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.const qhalf) (.var 0)) (.mul (.const qhalf) (.var 1))) fun v => by qringc

/-- **Along a horizontal side of `r`, `½ log|ξ|² = ½ log|G|² + ½ log|ζ(2w)|²`**: the `log|ξ|`-integrand of the first
  moment (`Cx.sideUs`) splits into that of `G` and `½ log|ζ(2w)|²`. -/
theorem sideUs_split {r : Rct} (hFD : ∀ w, r.In w → FD j S k w) (hrC : ∀ w, r.In w → rC.In w) {y : Q}
    (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2) {cG cZ cX : Nat}
    (hG : ∀ w, r.In w → R.Le (R.ofQ (invSucc (c2i cG))) (normSq (GmT hC w)))
    (hZ : ∀ w (h : r.In w), R.Le (R.ofQ (invSucc cZ)) (normSq (Zw (hFD w h))))
    (hX : ∀ w, r.In w → R.Le (R.ofQ (invSucc (c2i cX))) (normSq (Xi w))) (t : R) :
    R.Eqv (sideUs Xi r y cX t)
      (sideUs (GmT hC) r y cG t + R.ofQ qhalf * R.logC cZ (normSq (Zw (hFD _ (hp_in r hy1 hy2 t))))) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (xi_logsplit hC (hFD _ (hp_in r hy1 hy2 t)) (hrC _ (hp_in r hy1 hy2 t)) (hG _ (hp_in r hy1 hy2 t))
        (hZ _ (hp_in r hy1 hy2 t)) (hX _ (hp_in r hy1 hy2 t))))
    (half_add_alg _ _)

end

end Cx

end TDLean.Constructive
