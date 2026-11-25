/-
  TDLean.Constructive.CxLExpl6 -- **W1369: the right-edge formula without apartness hypotheses** (move 21, explicit
  formula, step E4b).

  UNCONDITIONAL. On `Cx.LDr j (S+1)` (`Re w ≥ 1/2 + 1/(j+1)`, `‖w‖ ≤ S + 1`) every factor of
  `P(w) = e^{−w(log π − log N)} Γ(w) L(2w, χ)` is apart from `0`, with explicit bounds:
  * `Cx.apart_of_inv`: `z u = 1` and `‖u‖ ≤ B` give `|z| ≥ 1/(B+1)`;
  * `e^{−wc}` by `Cx.apart_exp`, `Γ(w)` by `Cx.gaJL` (a copy of `Cx.gaJ`), and `L(2w, χ)` by the Euler product (`Cx.lch_lower`,
    `Cx.lz_apart`, needs `χ(1) = 1`);
  * **`Cx.lamE_apart`**: `Λ(w)` itself is apart from `0` there (`Λ = P`, `Cx.PL_inv`);
  * **`Cx.lam_logd_unc`**: `Λ′/Λ(w) = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−2w}` with no hypothesis beyond the
    character data; instance **`Cx.lam_logd_unc_chi5`**.
  So on the right edge of any contour to the right of `Re w = 1/2`, the integrand `h Λ′/Λ` is an explicit
  combination of the digamma function and the twisted von Mangoldt series.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl5
import TDLean.Constructive.CxLogRatio
import TDLean.Constructive.CxGamAll
import TDLean.Constructive.CxEFLeftEdge

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`z u = 1`, `‖u‖ ≤ B` ⇒ `z` apart from `0`.** -/
def apart_of_inv {z u : Cx} {B : Nat} (h : Eqv (z * u) (ofR (R.ofQ 1))) (hu : R.Le (norm u) (R.ofQ (mq B))) :
    Apart0 z :=
  ⟨B, by
    have h1 : R.Le (R.ofQ 1) (norm z * R.ofQ (mq B)) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects h) norm_ofR_one)))
        (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hu))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc B))
      (e2 := .mul (.const (invSucc B)) (.const 1)) fun v => by first | qr2 | qrh2 | qringc)) ?_
    refine R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) h1) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm z]
      (e1 := .mul (.const (invSucc B)) (.mul (.var 0) (.const (mq B))))
      (e2 := .mul (.var 0) (.const (mq B * invSucc B))) fun v => by
        generalize B = n; qringc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.ofQ_le (mq_mul_inv_le _))) (R.le_of_eqv ?_)
    exact RE.eqv [norm z] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by first | qr2 | qrh2 | qringc⟩

section
variable {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a)
  (h1 : Eqv (a 0) (ofR (R.ofQ 1))) (j : Nat)

/-- **`L(s)` is apart from `0`** on `Re s ≥ 1 + 1/(j+1)` (Euler product). -/
def lz_apart {s : Cx} (hs : ZHalf j s) : Apart0 (lchS ha j s hs) :=
  ⟨zKe j, R.le_of_le_of_eqv (lch_lower ha hcm h1 hs) (norm_respects (eqv_symm (lchS_eq ha j hs)))⟩

end

/-- `Γ(w)` is apart from `0` on every strip `Re w ≥ 1/(j+1)` (as `Cx.gaJ`, whose module cannot be imported
alongside the character layer). -/
def gaJL {j S : Nat} {w : Cx} (hs : ZStrip j w) (hS : R.Le (norm w) (R.ofQ (mq S))) : Apart0 (Gam j S w hs hS) :=
  have h3 : ZStrip 3 (shK w 1) := R.le_trans (R.ofQ_le (by decide))
    (shK_re_mq (R.le_trans (R.ofQ_le (invSucc_nonneg j)) hs) 1)
  apart_div (norm_le_cxM (wprodK w 1)) ((gaA h3 (shK_norm hS 1)).congr
    (eqv_trans (Gam_resp (eqv_refl _) h3 (shK_norm hS 1) (R.le_trans hs (shK_re w 1)) (shK_norm hS 1))
      (Gam_shift hs hS 1)))

/-- `e^{−wc}` is apart from `0` on `‖w‖ ≤ S`. -/
def ex_apart (c : Cx) {S : Nat} {w : Cx} (hS : R.Le (norm w) (R.ofQ (mq S))) : Apart0 (exp (-(w * c))) :=
  apart_exp (bd_neg (bd_mul hS (norm_le_cxM c)))

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

/-- The three explicit witnesses on `LDr j (S+1)`. -/
abbrev lamWE {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) : Apart0 (exp (-(w * cPN P))) := ex_apart (cPN P) hw.2

abbrev lamWG {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) : Apart0 (Gam 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2) :=
  gaJL (LDr_gd hw).1 (LDr_gd hw).2

abbrev lamWZ {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) :
    Apart0 (lchS (aN_bd P v hb) j (w + w) (zhalf_of hw.1)) :=
  lz_apart (aN_bd P v hb) hcm h1 j (zhalf_of hw.1)

theorem inv3_bd (A B C : Cx) (aA : Apart0 A) (aB : Apart0 B) (aC : Apart0 C) :
    R.Le (norm (inv _ aA * (inv _ aB * inv _ aC)))
      (R.ofQ (mq (2 * (aA.k + 1) * (2 * (aB.k + 1) * (2 * (aC.k + 1)))))) :=
  bd_mul (norm_inv_le _ _) (bd_mul (norm_inv_le _ _) (norm_inv_le _ _))

include h0 hz hev hfib hneg in
/-- **`Λ(w)` is apart from `0`** on `LDr j (S+1)`. -/
def lamE_apart {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) : Apart0 (LamE P v hb w) :=
  (apart_of_inv (PL_inv (aN_bd P v hb) j (cPN P) (S + 1) hw (lamWE P hw) (lamWG hw) (lamWZ P v hb hcm h1 hw))
    (inv3_bd _ _ _ (lamWE P hw) (lamWG hw) (lamWZ P v hb hcm h1 hw))).congr
    (eqv_symm (lamE_PL P v hb h0 hz hev hfib hneg hw))

include h0 hz hev hfib hneg in
/-- **`Λ′/Λ(w) = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−2w}`** on `Re w ≥ 1/2 + 1/(j+1)`, `‖w‖ ≤ S`, unconditionally. -/
theorem lam_logd_unc {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamE' P v hb w * inv _ (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw))
      (-(ofR (R.ofQ 1) * cPN P) + GamD 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ (lamWG hw) +
        -(dLim (lamTa (aN P v) (w + w)) (lamTa_bound (aN_bd P v hb) (zhalf_of hw.1)) * ofR (R.ofQ 2))) :=
  lam_logd_arith P v hb h0 hz hev hfib hneg hcm hw hS _ (lamWE P hw) (lamWG hw) (lamWZ P v hb hcm h1 hw)

end Chi

theorem chi5_one : Eqv (aN 4 chi5v 0) (ofR (R.ofQ 1)) := ofZ_one

/-- **The right-edge formula for `χ` mod 5, unconditionally.** -/
theorem lam_logd_unc_chi5 {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamE' 4 chi5v chi5_bd w * inv _ (lamE_apart 4 chi5v chi5_bd (by decide) (by decide) (by decide)
        chi5_gauss (by decide) chi5_char.cm chi5_one hw))
      (-(ofR (R.ofQ 1) * cPN 4) + GamD 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ (lamWG hw) +
        -(dLim (lamTa (aN 4 chi5v) (w + w)) (lamTa_bound (aN_bd 4 chi5v chi5_bd) (zhalf_of hw.1)) *
          ofR (R.ofQ 2))) :=
  lam_logd_unc 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) chi5_char.cm chi5_one hw hS

end Cx

end TDLean.Constructive
