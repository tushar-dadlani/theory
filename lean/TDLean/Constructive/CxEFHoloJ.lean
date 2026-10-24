/-
  TDLean.Constructive.CxEFHoloJ -- **EF7c-c: `G′/G` holomorphic on a zero-free region in a strip `Re s ≥ 1/(j+1)`**.

  The Newman machinery (`Cx.NReg`, `Cx.fam_rQ`) works on regions inside `Re s ≥ 1/2`. Here the same construction on
  any strip: a region `D` where `η` is defined and `G = 1 + (s−1)η` is apart from `0` (`Cx.ZRegJ`); disks of radius
  `8/(m+1)` around rational centres whose box lies in `D`; on all of them, with one modulus,
  **`G′/G = (η + (s−1)η′)/(1 + (s−1)η)` is holomorphic** (`Cx.fam_rLD`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFStackZ

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A zero-free region in the strip `Re s ≥ 1/(j+1)`.** -/
structure ZRegJ where
  D : Cx → Prop
  j : Nat
  S : Nat
  K : Nat
  edom : ∀ s, D s → EDom j S s
  apart : ∀ s (h : D s), R.Le (R.ofQ (invSucc K))
    (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s (edom s h).1 (edom s h).2))

variable (Rg : ZRegJ)

/-- **`G′/G`** on the region. -/
def rLD (s : Cx) (h : Rg.D s) : Cx :=
  (eta Rg.j Rg.S s (Rg.edom s h).1 (Rg.edom s h).2 + (s + -ofR (R.ofQ 1)) * etaD Rg.j Rg.S s (Rg.edom s h).1 (Rg.edom s h).2) *
    inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta Rg.j Rg.S s (Rg.edom s h).1 (Rg.edom s h).2) ⟨Rg.K, Rg.apart s h⟩

theorem rLD_respects {s s' : Cx} (e : Eqv s s') (h : Rg.D s) (h' : Rg.D s') : Eqv (rLD Rg s h) (rLD Rg s' h') :=
  mul_respects (add_respects (eta_eqv _ _ _ _ e) (mul_respects (add_respects e (eqv_refl _)) (etaD_eqv _ _ _ _ e)))
    (inv_resp (add_respects (eqv_refl _) (mul_respects (add_respects e (eqv_refl _)) (eta_eqv _ _ _ _ e))) _ _)

section
variable {w : Q} (hw : Q.Le 0 w) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

/-- Rational centres whose box of half-width `w` lies in the region. -/
abbrev RCtrJ : Type := {c : Q × Q // ∀ s, Box c.1 c.2 w s → Rg.D s}

/-- The disks around them. -/
abbrev RDiskJ (i : RCtrJ Rg (w := w)) (s : Cx) : Prop := D8 (ctr i.1.1 i.1.2) m s

include hDB in
theorem rnd8J (i : RCtrJ Rg (w := w)) {s : Cx} (hs : RDiskJ Rg (m := m) i s) : Rg.D s :=
  i.2 s (DB_box hDB (D8_DB hs))

theorem rbox_edomJ (i : RCtrJ Rg (w := w)) : ∀ s, Box i.1.1 i.1.2 w s → EDom Rg.j Rg.S s :=
  fun s hb => Rg.edom s (i.2 s hb)

include hDB in
theorem fam_sub1J : HoloFam (RDiskJ Rg (w := w) (m := m)) (fun _ s _ => s + -ofR (R.ofQ 1)) :=
  fam_add (fam_id (B := Rg.S) fun i z hz => (Rg.edom z (rnd8J Rg hDB i hz)).2)
    (fam_const _ (bd_neg one_le_mq1))

include hDB in
theorem fam_eTJ : HoloFam (RDiskJ Rg (w := w) (m := m)) (fun i s _ => eT hw (rbox_edomJ Rg i) s) := by
  refine ⟨fun i z _ => eTD hw (rbox_edomJ Rg i) z, fun k => eC Rg.j Rg.S * (k + 1) + (4 * Rg.j + 3),
    etaB Rg.j Rg.S, etaDB Rg.j Rg.S, fun i => ?_⟩
  have h1 := hasDerivOnD_mono (D' := D8 (ctr i.1.1 i.1.2) m) (fun z hz => D8_DB hz)
    (eT_hasDeriv hw (rbox_edomJ Rg i) hDB)
  exact ⟨h1, fun s _ => eT_bd hw (rbox_edomJ Rg i) s, fun s _ => eTD_bd hw (rbox_edomJ Rg i) s⟩

include hDB in
theorem fam_eTDJ : HoloFam (RDiskJ Rg (w := w) (m := m)) (fun i s _ => eTD hw (rbox_edomJ Rg i) s) :=
  ⟨fun i s hs => Sdd (eT_uc hw (rbox_edomJ Rg i) hDB) (fun s _ => eT_bd hw (rbox_edomJ Rg i) s) s hs,
    fun n => dC (2 * (etaB Rg.j Rg.S * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (n + 1),
    etaDB Rg.j Rg.S, eBSdd Rg.j Rg.S m, fun i => ⟨etaD_holo hw (rbox_edomJ Rg i) hDB,
      fun s _ => eTD_bd hw (rbox_edomJ Rg i) s, fun s hs => eSdd_bd hw (rbox_edomJ Rg i) hDB s hs⟩⟩

include hDB in
theorem reT_eqJ (i : RCtrJ Rg (w := w)) {s : Cx} (hs : RDiskJ Rg (m := m) i s) :
    Eqv (eT hw (rbox_edomJ Rg i) s) (eta Rg.j Rg.S s (Rg.edom s (rnd8J Rg hDB i hs)).1 (Rg.edom s (rnd8J Rg hDB i hs)).2) :=
  eta_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem reTD_eqJ (i : RCtrJ Rg (w := w)) {s : Cx} (hs : RDiskJ Rg (m := m) i s) :
    Eqv (eTD hw (rbox_edomJ Rg i) s) (etaD Rg.j Rg.S s (Rg.edom s (rnd8J Rg hDB i hs)).1 (Rg.edom s (rnd8J Rg hDB i hs)).2) :=
  etaD_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem rden_apartJ (i : RCtrJ Rg (w := w)) (s : Cx) (hs : RDiskJ Rg (m := m) i s) :
    R.Le (R.ofQ (invSucc Rg.K))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw (rbox_edomJ Rg i) s)) :=
  R.le_of_le_of_eqv (Rg.apart s (rnd8J Rg hDB i hs)) (norm_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_symm (reT_eqJ Rg hw hDB i hs)))))

include hw hDB in
/-- **`G′/G` is holomorphic on all the disks with one modulus.** -/
theorem fam_rLD : HoloFam (RDiskJ Rg (w := w) (m := m)) (fun i s hs => rLD Rg s (rnd8J Rg hDB i hs)) :=
  fam_congr (fam_mul (fam_add (fam_eTJ Rg hw hDB) (fam_mul (fam_sub1J Rg hDB) (fam_eTDJ Rg hw hDB)))
    (fam_inv (fam_add (fam_const _ one_le_mq1) (fam_mul (fam_sub1J Rg hDB) (fam_eTJ Rg hw hDB)))
      (rden_apartJ Rg hw hDB)))
    fun i _ hs => mul_respects (add_respects (reT_eqJ Rg hw hDB i hs)
      (mul_respects (eqv_refl _) (reTD_eqJ Rg hw hDB i hs))) (inv_resp (add_respects (eqv_refl _)
        (mul_respects (eqv_refl _) (reT_eqJ Rg hw hDB i hs))) _ _)

end

end Cx

end TDLean.Constructive
