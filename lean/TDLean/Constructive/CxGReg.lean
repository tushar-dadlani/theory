/-
  TDLean.Constructive.CxGReg -- **W400a: `Q = −G′/G` on a general zero-free region, one modulus**.

  A `Cx.GReg` is a region where `η` is defined (`EDom 1 S`, so `Re s ≥ 1/2`) and `G = 1 + (s−1)η` is apart from `0`
  with one rate — Newman's `Cx.NReg` without its `Re s > 3/4` and `|s| ≥ 1/2` fields, which only his function needs.
  * `Cx.gQ`: `Q = −G′/G = −ζ′/ζ − 1/(s−1)` on the region;
  * **`Cx.gfam_Q`**: over all rational centres whose box lies in the region, `Q` is holomorphic on the disks with
    one modulus and one bound (as `Cx.fam_rQ`);
  * **`Cx.gQ_Lam`**: `Q + 1/(s−1) = Σ Λ(n) n^{−s}` on `Re s > 1` (from `Cx.lam_G`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanW
import TDLean.Constructive.CxLogDerivG

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A zero-free region for `G = (s−1)ζ`.** -/
structure GReg where
  D : Cx → Prop
  S : Nat
  K : Nat
  edom : ∀ s, D s → EDom 1 S s
  apart : ∀ s (h : D s), R.Le (R.ofQ (invSucc K))
    (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s (edom s h).1 (edom s h).2))

variable (Rg : GReg)

/-- **`Q = −G′/G`** on the region. -/
def gQ (s : Cx) (h : Rg.D s) : Cx :=
  -((eta 1 Rg.S s (Rg.edom s h).1 (Rg.edom s h).2 +
      (s + -ofR (R.ofQ 1)) * etaD 1 Rg.S s (Rg.edom s h).1 (Rg.edom s h).2) *
    inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 Rg.S s (Rg.edom s h).1 (Rg.edom s h).2) ⟨Rg.K, Rg.apart s h⟩)

theorem gQ_respects {s s' : Cx} (e : Eqv s s') (h : Rg.D s) (h' : Rg.D s') : Eqv (gQ Rg s h) (gQ Rg s' h') :=
  neg_respects (mul_respects (add_respects (eta_eqv _ _ _ _ e) (mul_respects
    (add_respects e (eqv_refl _)) (etaD_eqv _ _ _ _ e))) (inv_resp (add_respects (eqv_refl _)
      (mul_respects (add_respects e (eqv_refl _)) (eta_eqv _ _ _ _ e))) _ _))

theorem gq_alg {L P G D I : Cx} (hE : Eqv ((L + -P) * G) (-D)) (hGI : Eqv (G * I) (ofR (R.ofQ 1))) :
    Eqv (-(D * I) + P) L := by
  have h1 : Eqv (L + -P) (-(D * I)) :=
    eqv_trans (eqv_symm (mul_one _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hGI))
      (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects hE (eqv_refl _)) (negmul_alg _ _))))
  exact eqv_trans (add_respects (eqv_symm h1) (eqv_refl _)) (eqv_symm (cx_add_sub' L P))
where
  cx_add_sub' (a X : Cx) : Eqv a ((a + -X) + X) :=
    ⟨RE.eqv [a.re, X.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qr2,
     RE.eqv [a.im, X.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qr2⟩

/-- **`Q + 1/(s−1) = Σ Λ(n) n^{−s}`** on `Re s > 1`. -/
theorem gQ_Lam {j0 : Nat} {s : Cx} (h : Rg.D s) (h0 : ZHalf j0 s) :
    Eqv (gQ Rg s h + pinv j0 s (pdom_of_zhalf h0)) (Lam j0 s h0) :=
  gq_alg (lam_G h0 (Rg.edom s h) (pdom_of_zhalf h0)) (mul_inv _ _)

/-! ## One modulus for all disks -/

section
variable {w : Q} (hw : Q.Le 0 w) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

/-- Rational centres whose box of half-width `w` lies in the region. -/
abbrev GCtr : Type := {c : Q × Q // ∀ s, Box c.1 c.2 w s → Rg.D s}

/-- The disks around them. -/
abbrev GDisk (i : GCtr Rg (w := w)) (s : Cx) : Prop := D8 (ctr i.1.1 i.1.2) m s

include hDB in
theorem gnd8 (i : GCtr Rg (w := w)) {s : Cx} (hs : GDisk Rg (m := m) i s) : Rg.D s :=
  i.2 s (DB_box hDB (D8_DB hs))

theorem gbox_edom (i : GCtr Rg (w := w)) : ∀ s, Box i.1.1 i.1.2 w s → EDom 1 Rg.S s :=
  fun s hb => Rg.edom s (i.2 s hb)

include hDB in
theorem gfam_sub1 : HoloFam (GDisk Rg (w := w) (m := m)) (fun _ s _ => s + -ofR (R.ofQ 1)) :=
  fam_add (fam_id (B := Rg.S) fun i z hz => (Rg.edom z (gnd8 Rg hDB i hz)).2)
    (fam_const _ (bd_neg one_le_mq1))

include hDB in
theorem gfam_eT : HoloFam (GDisk Rg (w := w) (m := m)) (fun i s _ => eT hw (gbox_edom Rg i) s) := by
  refine ⟨fun i z _ => eTD hw (gbox_edom Rg i) z, fun k => eC 1 Rg.S * (k + 1) + (4 * 1 + 3),
    etaB 1 Rg.S, etaDB 1 Rg.S, fun i => ?_⟩
  have h1 := hasDerivOnD_mono (D' := D8 (ctr i.1.1 i.1.2) m) (fun z hz => D8_DB hz)
    (eT_hasDeriv hw (gbox_edom Rg i) hDB)
  exact ⟨h1, fun s _ => eT_bd hw (gbox_edom Rg i) s, fun s _ => eTD_bd hw (gbox_edom Rg i) s⟩

include hDB in
theorem gfam_eTD : HoloFam (GDisk Rg (w := w) (m := m)) (fun i s _ => eTD hw (gbox_edom Rg i) s) :=
  ⟨fun i s hs => Sdd (eT_uc hw (gbox_edom Rg i) hDB) (fun s _ => eT_bd hw (gbox_edom Rg i) s) s hs,
    fun n => dC (2 * (etaB 1 Rg.S * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (n + 1),
    etaDB 1 Rg.S, eBSdd 1 Rg.S m, fun i => ⟨etaD_holo hw (gbox_edom Rg i) hDB,
      fun s _ => eTD_bd hw (gbox_edom Rg i) s, fun s hs => eSdd_bd hw (gbox_edom Rg i) hDB s hs⟩⟩

include hDB in
theorem greT_eq (i : GCtr Rg (w := w)) {s : Cx} (hs : GDisk Rg (m := m) i s) :
    Eqv (eT hw (gbox_edom Rg i) s) (eta 1 Rg.S s (Rg.edom s (gnd8 Rg hDB i hs)).1 (Rg.edom s (gnd8 Rg hDB i hs)).2) :=
  eta_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem greTD_eq (i : GCtr Rg (w := w)) {s : Cx} (hs : GDisk Rg (m := m) i s) :
    Eqv (eTD hw (gbox_edom Rg i) s) (etaD 1 Rg.S s (Rg.edom s (gnd8 Rg hDB i hs)).1 (Rg.edom s (gnd8 Rg hDB i hs)).2) :=
  etaD_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem gqden_apart (i : GCtr Rg (w := w)) (s : Cx) (hs : GDisk Rg (m := m) i s) :
    R.Le (R.ofQ (invSucc Rg.K))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw (gbox_edom Rg i) s)) :=
  R.le_of_le_of_eqv (Rg.apart s (gnd8 Rg hDB i hs)) (norm_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_symm (greT_eq Rg hw hDB i hs)))))

include hw hDB in
/-- **`Q` holomorphic on every disk, one modulus.** -/
theorem gfam_Q : HoloFam (GDisk Rg (w := w) (m := m)) (fun i s hs => gQ Rg s (gnd8 Rg hDB i hs)) :=
  fam_congr (fam_neg (fam_mul (fam_add (gfam_eT Rg hw hDB) (fam_mul (gfam_sub1 Rg hDB)
    (gfam_eTD Rg hw hDB))) (fam_inv (fam_add (fam_const _ one_le_mq1)
      (fam_mul (gfam_sub1 Rg hDB) (gfam_eT Rg hw hDB))) (gqden_apart Rg hw hDB))))
    fun i _ hs => neg_respects (mul_respects (add_respects (greT_eq Rg hw hDB i hs)
      (mul_respects (eqv_refl _) (greTD_eq Rg hw hDB i hs))) (inv_resp (add_respects (eqv_refl _)
        (mul_respects (eqv_refl _) (greT_eq Rg hw hDB i hs))) _ _))

end

end Cx

end TDLean.Constructive
