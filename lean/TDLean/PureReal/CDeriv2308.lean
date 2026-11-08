/-
  TDLean.PureReal.CDeriv2308 -- **H199: the derivative of a holomorphic function is differentiable on every inner
  rectangle, with a bound, with no axioms at all** (the parts of `TDLean.Constructive.CxDeriv2` the height-308 chain
  uses). For `HoloR rB G G'` and a rectangle `r` whose discs `n1 (w − z) ≤ 4/(m+1)` lie in `rB`, `G'` has the
  derivative `G2r` on `r` with the uniform modulus `ω2` (`C.deriv2_rect`), and `n1 (G2r z) ≤ B2r` (`C.G2r_bd`), both
  read off `C.holo_deriv` with the centre taken at the point itself.

  Guards: `TDLean/Audit/PureRealWave239.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindZeroLow308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The small disc `n1 (w − z) ≤ 3/(m+1)` lies in the Taylor disc `n1 (w − z) ≤ 4/(m+1)`. -/
theorem DS_DB' {z0 : C} {m : Nat} {w : C} (h : DS z0 m w) : DB z0 m w := DS_sub z0 m h

/-- A point lies in its own disc `n1 (z − z) ≤ 1/(8m+8)`. -/
theorem D8_self (z : C) (m : Nat) : D8 z m z :=
  R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.invSucc_nonneg _))

def d2shL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 0))
def d2shR : CE := .var 1

theorem d2sh_alg (z h : C) : Eqv ((z + h) + -z) h := by
  have e : Eqv (d2shL.toC [z, h]) (d2shR.toC [z, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

section
variable {rB : Rct} {G G' : C → C} (hB : HoloR rB G G') {m : Nat} {r : Rct}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rB.In w)

include hB hsub

/-- `G` is uniformly continuous on the small disc around `z ∈ r`. -/
theorem d2uc (z : C) (hz : r.In z) : ∀ k a b, DS z m a → DS z m b → R.Le (n1 (a + -b)) (R.ofQ (invSucc (hB.ωF k))) →
    R.Le (n1 (G a + -G b)) (R.ofQ (invSucc k)) :=
  fun k a b ha hb h => hB.uF k a b (hsub z hz a (DS_DB' ha)) (hsub z hz b (DS_DB' hb)) h

/-- `G` is bounded on the small disc around `z ∈ r`. -/
theorem d2bd (z : C) (hz : r.In z) : ∀ w, DS z m w → R.Le (n1 (G w)) (R.ofQ (qn hB.B)) :=
  fun w hw => hB.bF w (hsub z hz w (DS_DB' hw))

/-- **The second derivative** of `G` at `z ∈ r`. -/
def G2r (z : C) (hz : r.In z) : C := Sdd (d2uc hB hsub z hz) (d2bd hB hsub z hz) z (D8_self z m)

omit hB hsub in
/-- The modulus of `deriv2_rect`. -/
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
  have hhX : R.Le (n1 h) (R.ofQ (invSucc ((dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)) + (8 * m + 7)))) := hh
  have q1 : Q.Le (invSucc ((dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)) + (8 * m + 7))) (invSucc (8 * m + 7)) := Q.invSucc_anti (Nat.le_add_left (8 * m + 7) (dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)))
  have q2 : Q.Le (invSucc ((dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)) + (8 * m + 7))) (invSucc (dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1))) := Q.invSucc_anti (Nat.le_add_right (dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)) (8 * m + 7))
  have h8 : D8 z m (z + h) :=
    R.le_of_eqv_of_le (n1_respects (d2sh_alg z h)) (R.le_trans hhX (R.ofQ_le q1))
  have hh' : R.Le (n1 h) (R.ofQ (invSucc (dC (2 * (hB.B * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)))) := R.le_trans hhX (R.ofQ_le q2)
  exact hd k z h (D8_self z m) h8 hh'

omit hB hsub in
/-- The bound on `G2r`. -/
abbrev B2r (B m : Nat) : Nat :=
  2 * (B * 2) * (m + 1) * (2 * 1 + 2) * (2 * m + 1 + 1) * (2 * (2 * 1) + 2) * (2 * (2 * 1) + 1) + 2

/-- **`n1 (G2r z) ≤ B₂`** on `r`. -/
theorem G2r_bd (z : C) (hz : r.In z) : R.Le (n1 (G2r hB hsub z hz)) (R.ofQ (qn (B2r hB.B m))) :=
  psumRho_norm_le (rho_d_nonneg (rho_d_nonneg (Q.invSucc_nonneg m) 1) (2 * 1))
    (dCoeffs_rho (rho_d_nonneg (Q.invSucc_nonneg m) 1) (hj2 m)
      (dCoeffs_rho (Q.invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho (d2uc hB hsub z hz) (d2bd hB hsub z hz)) 1) (2 * 1))
    (disk_d (h8d (D8_self z m)))

end

end C

end TDLean.PureReal
