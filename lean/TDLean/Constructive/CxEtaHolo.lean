/-
  TDLean.Constructive.CxEtaHolo -- **`η'` is differentiable**: `η''` exists near every point of the
  strip `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`, including `s = 1`, with explicit data.

  For a box around a rational point inside `EDom j S`, `η` clamped to the box is total with the
  derivative `η'` clamped (`Cx.tot_hasDeriv`, `Cx.eta_hasDeriv`); by `Cx.holo_deriv` its
  derivative has a derivative on the inner disk (**`Cx.etaD_holo`**), and `η''` is bounded there
  (`Cx.eSdd_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogDerivHolo

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem EDom_respects {j S : Nat} {a b : Cx} (h : Eqv a b) (ha : EDom j S a) : EDom j S b :=
  ⟨R.le_trans ha.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha.2⟩

section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box x0 y0 w s → EDom j S s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

/-- `η` clamped to the box. -/
abbrev eT (s : Cx) : Cx :=
  eta j S (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s)).1 (hbox _ (clampSq_box hw s)).2

/-- `η'` clamped to the box. -/
abbrev eTD (s : Cx) : Cx :=
  etaD j S (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s)).1 (hbox _ (clampSq_box hw s)).2

include hDB in
theorem eT_hasDeriv :
    HasDerivOnD (DB (ctr x0 y0) m) (fun s _ => eT hw hbox s) (fun s _ => eTD hw hbox s)
      (fun k => eC j S * (k + 1) + (4 * j + 3)) :=
  tot_hasDeriv (E := EDom j S) (fun h ha => EDom_respects h ha) (eta_hasDeriv j S)
    (fun _ _ ha hb h => eta_eqv ha.1 ha.2 hb.1 hb.2 h) hw hbox hDB

theorem eT_resp {a b : Cx} (h : Eqv a b) : Eqv (eT hw hbox a) (eT hw hbox b) :=
  eta_eqv _ _ _ _ (clampSq_respects x0 y0 w h)

theorem eTD_resp {a b : Cx} (h : Eqv a b) : Eqv (eTD hw hbox a) (eTD hw hbox b) :=
  etaD_eqv _ _ _ _ (clampSq_respects x0 y0 w h)

theorem eT_bd (s : Cx) : R.Le (norm (eT hw hbox s)) (R.ofQ (mq (etaB j S))) :=
  eta_norm_le _ _

theorem eTD_bd (s : Cx) : R.Le (norm (eTD hw hbox s)) (R.ofQ (mq (etaDB j S))) :=
  etaD_norm_le _ _

include hDB in
theorem eT_uc : ∀ n z z', DS (ctr x0 y0) m z → DS (ctr x0 y0) m z' →
    R.Le (norm (z + -z')) (R.ofQ (invSucc ((fun k => eC j S * (k + 1) + (4 * j + 3)) 0 +
      (etaDB j S + 1) * (n + 1)))) →
    R.Le (norm (eT hw hbox z + -eT hw hbox z')) (R.ofQ (invSucc n)) := fun n z z' hz hz' h =>
  deriv_ucF (DB_respects (ctr x0 y0) m) (eT_hasDeriv hw hbox hDB) (fun s _ => eTD_bd hw hbox s)
    (fun h => eT_resp hw hbox h) n z z' (DS_sub _ m hz) (DS_sub _ m hz') h

include hDB in
/-- **`η'` is differentiable** on `‖s − z₀‖ ≤ 1/(8m+8)`, with an explicit modulus. -/
theorem etaD_holo :
    HasDerivOnD (D8 (ctr x0 y0) m) (fun s _ => eTD hw hbox s)
      (fun s hs => Sdd (eT_uc hw hbox hDB) (fun s _ => eT_bd hw hbox s) s hs)
      (fun n => dC (2 * (etaB j S * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (n + 1)) :=
  holo_deriv (eT_hasDeriv hw hbox hDB) (fun h => eT_resp hw hbox h) (fun h => eTD_resp hw hbox h)
    (fun s _ => eT_bd hw hbox s) (fun s _ => eTD_bd hw hbox s) (eT_uc hw hbox hDB)
    (fun s _ => eT_bd hw hbox s)

/-- The bound of `η''`. -/
abbrev eBSdd (j S m : Nat) : Nat :=
  2 * (etaB j S * 2) * (m + 1) * (2 * 1 + 2) * (2 * m + 1 + 1) *
    (2 * (2 * 1) + 2) * (2 * (2 * 1) + 1) + 2

include hDB in
theorem eSdd_bd (s : Cx) (hs : D8 (ctr x0 y0) m s) :
    R.Le (norm (Sdd (eT_uc hw hbox hDB) (fun s _ => eT_bd hw hbox s) s hs))
      (R.ofQ (mq (eBSdd j S m))) := by
  unfold Sdd psumRhoD
  exact psumRho_norm_le _ _ _

end

end Cx

end TDLean.Constructive
