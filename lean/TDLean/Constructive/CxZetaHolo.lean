/-
  TDLean.Constructive.CxZetaHolo -- **`ζ_C'` is differentiable**: `ζ_C''` exists near every point
  of the continuation's domain, with explicit data.

  For a box of half-width `w` around a rational point inside `CDom j S k` (strip, disk, away from
  `s = 1`), the continuation `ζ_C` clamped to the box is total and has the derivative `ζ_C'`
  clamped (`Cx.tot_hasDeriv`, `Cx.zetaC_hasDeriv`); by `Cx.holo_deriv` its derivative has a
  derivative on the disk of radius `1/(8m+8)`, `4/(m+1) ≤ w` (**`Cx.zetaCD_holo`**).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClamp

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem CDom_respects {j S k : Nat} {a b : Cx} (h : Eqv a b) (ha : CDom j S k a) : CDom j S k b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha.1.2⟩,
    R.le_trans ha.2 (R.le_of_eqv (norm_respects (add_respects h (eqv_refl _))))⟩

theorem inv_resp {a b : Cx} (h : Eqv a b) (ha : Apart0 a) (hb : Apart0 b) :
    Eqv (inv a ha) (inv b hb) :=
  inv_unique (mul_inv a ha) (eqv_trans (mul_respects h (eqv_refl _)) (mul_inv b hb))

theorem zetaC_resp {j S k : Nat} {a b : Cx} (ha : CDom j S k a) (hb : CDom j S k b)
    (h : Eqv a b) :
    Eqv (zetaC j S a ha.1.1 ha.1.2 ⟨k, ha.2⟩) (zetaC j S b hb.1.1 hb.1.2 ⟨k, hb.2⟩) :=
  add_respects (inv_resp (add_respects h (eqv_refl _)) _ _) (eta_eqv _ _ _ _ h)

theorem zetaCD_resp {j S k : Nat} {a b : Cx} (ha : CDom j S k a) (hb : CDom j S k b)
    (h : Eqv a b) : Eqv (zetaCD j S k a ha) (zetaCD j S k b hb) :=
  add_respects (neg_respects (mul_respects (inv_resp (add_respects h (eqv_refl _)) _ _)
    (inv_resp (add_respects h (eqv_refl _)) _ _))) (etaD_eqv _ _ _ _ h)

section
variable {j S k : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box x0 y0 w s → CDom j S k s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

/-- `ζ_C` clamped to the box. -/
abbrev zT (s : Cx) : Cx :=
  zetaC j S (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s)).1.1 (hbox _ (clampSq_box hw s)).1.2
    ⟨k, (hbox _ (clampSq_box hw s)).2⟩

/-- `ζ_C'` clamped to the box. -/
abbrev zTD (s : Cx) : Cx := zetaCD j S k (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s))

include hDB in
theorem zT_hasDeriv :
    HasDerivOnD (DB (ctr x0 y0) m) (fun s _ => zT hw hbox s) (fun s _ => zTD hw hbox s)
      (fun n => zpC j S k * (n + 1) + (4 * j + 3)) :=
  tot_hasDeriv (E := CDom j S k) (fun h ha => CDom_respects h ha) (zetaC_hasDeriv j S k)
    (fun _ _ ha hb h => zetaC_resp ha hb h) hw hbox hDB

theorem zT_resp {a b : Cx} (h : Eqv a b) : Eqv (zT hw hbox a) (zT hw hbox b) :=
  zetaC_resp (hbox _ (clampSq_box hw a)) (hbox _ (clampSq_box hw b)) (clampSq_respects x0 y0 w h)

theorem zTD_resp {a b : Cx} (h : Eqv a b) : Eqv (zTD hw hbox a) (zTD hw hbox b) :=
  zetaCD_resp (hbox _ (clampSq_box hw a)) (hbox _ (clampSq_box hw b)) (clampSq_respects x0 y0 w h)

theorem zT_bd (s : Cx) : R.Le (norm (zT hw hbox s)) (R.ofQ (mq (2 * (k + 1) + etaB j S))) :=
  zetaC_norm_le (hbox _ (clampSq_box hw s))

theorem zTD_bd (s : Cx) :
    R.Le (norm (zTD hw hbox s)) (R.ofQ (mq (2 * (k + 1) * (2 * (k + 1)) + etaDB j S))) :=
  zetaCD_norm_le (hbox _ (clampSq_box hw s))

include hDB in
theorem zT_uc : ∀ n z z', DS (ctr x0 y0) m z → DS (ctr x0 y0) m z' →
    R.Le (norm (z + -z')) (R.ofQ (invSucc ((fun n => zpC j S k * (n + 1) + (4 * j + 3)) 0 +
      (2 * (k + 1) * (2 * (k + 1)) + etaDB j S + 1) * (n + 1)))) →
    R.Le (norm (zT hw hbox z + -zT hw hbox z')) (R.ofQ (invSucc n)) := fun n z z' hz hz' h =>
  deriv_ucF (DB_respects (ctr x0 y0) m) (zT_hasDeriv hw hbox hDB) (fun s _ => zTD_bd hw hbox s)
    (fun h => zT_resp hw hbox h) n z z' (DS_sub _ m hz) (DS_sub _ m hz') h

include hDB in
/-- **`ζ_C'` is differentiable**: on `‖s − z₀‖ ≤ 1/(8m+8)` the clamped `ζ_C'` has the derivative
  `S''(s − z₀)` of its Taylor series, with an explicit modulus. -/
theorem zetaCD_holo :
    HasDerivOnD (D8 (ctr x0 y0) m) (fun s _ => zTD hw hbox s)
      (fun s hs => Sdd (zT_uc hw hbox hDB) (fun s _ => zT_bd hw hbox s) s hs)
      (fun n => dC (2 * ((2 * (k + 1) + etaB j S) * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1)
        (2 * 1) * (n + 1)) :=
  holo_deriv (zT_hasDeriv hw hbox hDB) (fun h => zT_resp hw hbox h) (fun h => zTD_resp hw hbox h)
    (fun s _ => zT_bd hw hbox s) (fun s _ => zTD_bd hw hbox s) (zT_uc hw hbox hDB)
    (fun s _ => zT_bd hw hbox s)

end

end Cx

end TDLean.Constructive
