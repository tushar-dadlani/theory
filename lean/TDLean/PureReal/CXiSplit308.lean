/-
  TDLean.PureReal.CXiSplit308 -- **H313: `ξ = G · ζ(2w)` pointwise, and `log|ξ| = log|G| + log|ζ(2w)|`, with no axioms at all** (the parts of `TDLean.Constructive.CxXiSplit` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave413.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamMom308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **`log(yz) = log y + log z`** for reals bounded below, through the clamps of `R.logC`. -/
theorem R.logC_mul_low {c1 c2 c3 : Nat} {y z : R} (hy : R.Le (R.ofQ (invSucc c1)) y) (hz : R.Le (R.ofQ (invSucc c2)) z)
    (hyz : R.Le (R.ofQ (invSucc c3)) (y * z)) : R.Eqv (R.logC c3 (y * z)) (R.logC c1 y + R.logC c2 z) := by
  have p1 := R.posBound_of_ge _ hy
  have p2 := R.posBound_of_ge _ hz
  have p3 := R.posBound_of_ge _ hyz
  refine R.eqv_trans (R.logC_eqv p3 hyz) (R.eqv_trans ?_ (R.eqv_symm (R.add_respects (R.logC_eqv p1 hy) (R.logC_eqv p2 hz))))
  refine R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ p3) (R.eqv_symm ?_))
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_log _ p1) (R.exp_log _ p2))

/-- `ζ(2w)` on the strip domain. -/
abbrev Zw {j S k : Nat} {w : C} (hw : FD j S k w) : C :=
  zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩

section
variable {j S k : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w)

/-- **`ξ(w) = G(w) · ζ(2w)`** on the strip domain inside `r_C`. -/
theorem xi_split_pt {w : C} (hw : FD j S k w) (hwC : rC.In w) : Eqv (Xi w) (GmT hC w * Zw hw) :=
  eqv_trans (Xi_strip hw) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_respects (GFd_resp (FD_gd hw) _ (eqv_symm (clRB_eqv hwC))) (eqv_refl _)))

theorem xi_normSq_split {w : C} (hw : FD j S k w) (hwC : rC.In w) :
    R.Eqv (normSq (Xi w)) (normSq (GmT hC w) * normSq (Zw hw)) :=
  R.eqv_trans (normSq_respects (xi_split_pt hC hw hwC)) (normSq_mul _ _)

/-- **`log|ξ(w)|² = log|G(w)|² + log|ζ(2w)|²`** where the three are bounded below. -/
theorem xi_logsplit {w : C} (hw : FD j S k w) (hwC : rC.In w) {c1 c2 c3 : Nat}
    (hG : R.Le (R.ofQ (invSucc c1)) (normSq (GmT hC w))) (hZ : R.Le (R.ofQ (invSucc c2)) (normSq (Zw hw)))
    (hX : R.Le (R.ofQ (invSucc c3)) (normSq (Xi w))) :
    R.Eqv (R.logC c3 (normSq (Xi w))) (R.logC c1 (normSq (GmT hC w)) + R.logC c2 (normSq (Zw hw))) :=
  R.eqv_trans (R.logC_respects c3 (xi_normSq_split hC hw hwC))
    (R.logC_mul_low hG hZ (R.le_trans hX (R.le_of_eqv (xi_normSq_split hC hw hwC))))

theorem half_add_alg (a b : R) : R.Eqv (R.ofQ C.qhalf * (a + b)) (R.ofQ C.qhalf * a + R.ofQ C.qhalf * b) :=
  RE.eqvQ [a, b, R.ofQ C.qhalf]
      (e1 := .mul (.var 2) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))
      (by decide +kernel)

/-- **Along a horizontal side of `r`, `½ log|ξ|² = ½ log|G|² + ½ log|ζ(2w)|²`**: the `log|ξ|`-integrand of the first
  moment (`C.sideUs`) splits into that of `G` and `½ log|ζ(2w)|²`. -/
theorem sideUs_split {r : Rct} (hFD : ∀ w, r.In w → FD j S k w) (hrC : ∀ w, r.In w → rC.In w) {y : Q}
    (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2) {cG cZ cX : Nat}
    (hG : ∀ w, r.In w → R.Le (R.ofQ (invSucc (c2i cG))) (normSq (GmT hC w)))
    (hZ : ∀ w (h : r.In w), R.Le (R.ofQ (invSucc cZ)) (normSq (Zw (hFD w h))))
    (hX : ∀ w, r.In w → R.Le (R.ofQ (invSucc (c2i cX))) (normSq (Xi w))) (t : R) :
    R.Eqv (sideUs Xi r y cX t)
      (sideUs (GmT hC) r y cG t + R.ofQ C.qhalf * R.logC cZ (normSq (Zw (hFD _ (hp_in r hy1 hy2 t))))) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (xi_logsplit hC (hFD _ (hp_in r hy1 hy2 t)) (hrC _ (hp_in r hy1 hy2 t)) (hG _ (hp_in r hy1 hy2 t))
        (hZ _ (hp_in r hy1 hy2 t)) (hX _ (hp_in r hy1 hy2 t))))
    (half_add_alg _ _)

end

end C

end TDLean.PureReal
