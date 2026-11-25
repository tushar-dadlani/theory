/-
  TDLean.Constructive.CxLExpl9 -- **W1372: the kernel integrand on the right edge in arithmetic form** (move 21,
  explicit formula, step E5b, pointwise).

  UNCONDITIONAL. The contour integral `∮ h Λ′/Λ` (`Cx.windh`) uses the integrand `h·Λ′·kern(Λ)`; the kernel is
  `1/Λ` wherever `|Λ| ≥ 1/(c+1)` and the kernel index is at least `2(2c+1)+2` (`Cx.kern0_inv`). So at every point
  `w` with `Re w ≥ 1/2 + 1/(j+1)` (even `χ`) resp. `Re w ≥ 1 + 1/(j+1)` (odd `χ`):
  * **`Cx.wFh_arith`**: `h(w)Λ′(w)kern(Λ(w)) = h(w)·(log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−2w})`;
  * **`Cx.wFh_arithO`**: `h(w)Λ′(w)kern(Λ(w)) = h(w)·(log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−(2w−1)})`;
  instances mod 5 and mod 3. The integral form (the right edge as an integral of the arithmetic integrand) needs the
  continuity and decay of that integrand along the edge, which belongs with the limit along good heights.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl8

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

include h0 hz hev hfib hneg hcm h1 in
/-- **The kernel integrand on the right half-plane**, even `χ`. -/
theorem wFh_arith (h : Cx → Cx) {c m : Nat} (hm : 2 * (2 * c + 1) + 1 ≤ m) {j S : Nat} {w : Cx}
    (hw : LDr j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hX : R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb w))) :
    Eqv (wFh h (LamE P v hb) (LamE' P v hb) (m + 1) w)
      (h w * (-(ofR (R.ofQ 1) * cPN P) + GamD 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ (lamWG hw) +
        -(dLim (lamTa (aN P v) (w + w)) (lamTa_bound (aN_bd P v hb) (zhalf_of hw.1)) * ofR (R.ofQ 2)))) :=
  mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (kern0_inv hm hX)
    (inv_respects (eqv_refl _) _ (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw))))
    (lam_logd_unc P v hb h0 hz hev hfib hneg hcm h1 hw hS))

end Chi

section ChiO

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

include h0 hodd hfib hnegO hcm h1 in
/-- **The kernel integrand on the right half-plane**, odd `χ`. -/
theorem wFh_arithO (h : Cx → Cx) {c m : Nat} (hm : 2 * (2 * c + 1) + 1 ≤ m) {j S : Nat} {w : Cx}
    (hw : LDo j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hX : R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb w))) :
    Eqv (wFh h (LamOE P v hb) (LamOE' P v hb) (m + 1) w)
      (h w * (-(ofR (R.ofQ 1) * cPN P) + GamD 1 (S + 1) w (LDo_gd hw).1 (LDo_gd hw).2 * inv _ (lamWGo hw) +
        -(dLim (lamTa (aN P v) (w + w + m1c)) (lamTa_bound (aN_bd P v hb) (zhalf_odd hw.1)) * ofR (R.ofQ 2)))) :=
  mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (kern0_inv hm hX)
    (inv_respects (eqv_refl _) _ (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw))))
    (lamO_logd_unc P v hb h0 hodd hfib hnegO hcm h1 hw hS))

end ChiO

/-- **The right-edge integrand for `χ` mod 5.** -/
theorem wFh_arith_chi5 (h : Cx → Cx) {c m : Nat} (hm : 2 * (2 * c + 1) + 1 ≤ m) {j S : Nat} {w : Cx}
    (hw : LDr j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hX : R.Le (R.ofQ (invSucc c)) (norm (LamE 4 chi5v chi5_bd w))) :
    Eqv (wFh h (LamE 4 chi5v chi5_bd) (LamE' 4 chi5v chi5_bd) (m + 1) w)
      (h w * (-(ofR (R.ofQ 1) * cPN 4) + GamD 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ (lamWG hw) +
        -(dLim (lamTa (aN 4 chi5v) (w + w)) (lamTa_bound (aN_bd 4 chi5v chi5_bd) (zhalf_of hw.1)) *
          ofR (R.ofQ 2)))) :=
  wFh_arith 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) chi5_char.cm chi5_one h hm
    hw hS hX

/-- **The right-edge integrand for `χ` mod 3.** -/
theorem wFh_arith_chi3 (h : Cx → Cx) {c m : Nat} (hm : 2 * (2 * c + 1) + 1 ≤ m) {j S : Nat} {w : Cx}
    (hw : LDo j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hX : R.Le (R.ofQ (invSucc c)) (norm (LamOE 2 chi3v chi3_bd w))) :
    Eqv (wFh h (LamOE 2 chi3v chi3_bd) (LamOE' 2 chi3v chi3_bd) (m + 1) w)
      (h w * (-(ofR (R.ofQ 1) * cPN 2) + GamD 1 (S + 1) w (LDo_gd hw).1 (LDo_gd hw).2 * inv _ (lamWGo hw) +
        -(dLim (lamTa (aN 2 chi3v) (w + w + m1c)) (lamTa_bound (aN_bd 2 chi3v chi3_bd) (zhalf_odd hw.1)) *
          ofR (R.ofQ 2)))) :=
  wFh_arithO 2 chi3v chi3_bd (by decide) (by decide) chi3_gauss (by decide) chi3_char.cm chi3_one h hm hw hS hX

end Cx

end TDLean.Constructive
