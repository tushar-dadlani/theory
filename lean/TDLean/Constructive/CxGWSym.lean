/-
  TDLean.Constructive.CxGWSym -- **W911: the weight in `w` and the contour symmetry for an admissible weight**
  (move 10, family certificates).

  For an admissible weight `A` (`Cx.AdmW`, W909): `adW A w = A.H(−2i·w + i/2)` (so `adW A (1/4 + iγ/2) = A.H(γ)`),
  entire (`Cx.adWEnt`), symmetric about `1/4` (`Cx.adW_refl`), the integrand `adW·ξ′/ξ` odd about `1/4`
  (`Cx.gwFh_odd`), **`Cx.gwindh_sym`** (`∮ = 2·(bottom + right)` on symmetric rectangles) and **`Cx.gwindh_W`** (the
  weighted argument principle with listed zeros). The W817/W860 statements for `tfW`, made generic.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilSym
import TDLean.Constructive.CxSpecDecay

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The weight in `w`**: `adW A w = A.H(−2i w + i/2)`. -/
def adW (A : AdmW) (w : Cx) : Cx := A.H (wC * w + wD)

def adW' (A : AdmW) (w : Cx) : Cx := A.H' (wC * w + wD) * wC

def adWEnt (A : AdmW) : Ent (adW A) (adW' A) := A.ent.affine wC wD norm_wC norm_wD

/-- At `w = 1/4 + iγ/2` the weight is `A.H(γ)`. -/
theorem adW_line (A : AdmW) (t : R) : Eqv (adW A ⟨R.ofQ (invSucc 3), R.ofQ (invSucc 1) * t⟩) (A.H (ofR t)) :=
  A.ent.eF (gam_of_w t)

/-- **`adW(1/2 − w) = adW(w)`.** -/
theorem adW_refl (A : AdmW) (z : Cx) : Eqv (adW A (hf + -z)) (adW A z) :=
  eqv_trans (A.ent.eF (tfW_refl_alg z)) (A.even _)

theorem gwFh_odd (A : AdmW) (m : Nat) (z : Cx) : Eqv (wFh (adW A) Xi Xid m (hf + -z)) (-wFh (adW A) Xi Xid m z) := by
  show Eqv ((adW A) (hf + -z) * (Xid (hf + -z) * kern 0 0 m (Xi (hf + -z)))) (-((adW A) z * (Xid z * kern 0 0 m (Xi z))))
  refine eqv_trans (mul_respects (adW_refl A z) (mul_respects (Xid_symm z) (kern_respects 0 0 m (Xi_symm z)))) ?_
  exact CE.eqv [(adW A) z, Xid z, kern 0 0 m (Xi z)] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **`∮_{∂r} (adW A) ξ′/ξ = 2·(bottom + right)`** on a rectangle symmetric about `Re w = 1/4` and the real axis. -/
theorem gwindh_sym (A : AdmW) {r : Rct} (hxs : Q.Eqv (hfQ - r.x2) r.x1) (hxs' : Q.Eqv (hfQ - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
    (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh ((adWEnt A).holo hM) (xiHolo hM) m hM)
      ((intI (fun t => wFh (adW A) Xi Xid m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh ((adWEnt A).holo hM) (xiHolo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => wFh (adW A) Xi Xid m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh ((adWEnt A).holo hM) (xiHolo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2) +
       (intI (fun t => wFh (adW A) Xi Xid m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh ((adWEnt A).holo hM) (xiHolo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => wFh (adW A) Xi Xid m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh ((adWEnt A).holo hM) (xiHolo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2)) :=
  rint_odd (fun e => mul_respects ((adWEnt A).eF e) (mul_respects (Xid_respects e) (kern_respects 0 0 m (Xi_respects e))))
    (gwFh_odd A m) hxs hxs' hys hys' _ hM

/-- **The weighted argument principle for `ξ` with the test weight**: `∮_{∂r} (adW A) ξ'/ξ = 2πi Σ_{i<n} (adW A)(ρᵢ)`. -/
theorem gwindh_W (A : AdmW) {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r Xi c)
    (hn : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windh ((adWEnt A).holo hM) (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * sumW (adW A) zs n) :=
  windh_exact_xi hM hM1 hin ((adWEnt A).holo hM) n hMB ((adWEnt A).holo hMB) zs h0s hap hlow hn

end Cx

end TDLean.Constructive
