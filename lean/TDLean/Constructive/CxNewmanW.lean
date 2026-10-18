/-
  TDLean.Constructive.CxNewmanW -- **Newman's function on a general zero-free region, uniformly
  holomorphic**.

  A `Cx.NReg` packages a region with the data the construction needs (`η` defined, `Re s > 3/4`,
  `‖s‖ ≥ 1/2`, and `1 + (s−1)η` apart from `0` with one rate); `Cx.wReg T X` is the wide
  rectangle of `Cx.wden_apart`. On it:
  * `Cx.rgPsi`, `Cx.rgTheta` are Newman's `g(s−1)` in both forms, equal to `Λ(s)/s − 1/(s−1)` and
    `Φ(s)/s − 1/(s−1)` on `Re s > 1` (`Cx.rgPsi_eq`, `Cx.rgTheta_eq`), with explicit bounds;
  * **one modulus for all disks**: over all rational centres whose box lies in the region,
    `g` is holomorphic on the disks with the same modulus and bounds (`Cx.rgTheta_fam`,
    `Cx.rgPsi_fam`, in the sense of `Cx.HoloFam`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoloFam

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A zero-free region for Newman's function.** -/
structure NReg where
  D : Cx → Prop
  S : Nat
  K : Nat
  edom : ∀ s, D s → EDom 1 S s
  rhalf : ∀ s, D s → RHalf 3 s
  half : ∀ s, D s → R.Le (R.ofQ (invSucc 1)) (norm s)
  apart : ∀ s (h : D s), R.Le (R.ofQ (invSucc K))
    (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s (edom s h).1 (edom s h).2))

/-- **The wide rectangle** `1 − δ(T) ≤ σ ≤ X + 1`, `|t| ≤ T` as a region. -/
def wReg (T X : Nat) : NReg :=
  ⟨WRect T X, wS T X, wKr T, fun _ h => wrect_edom h, fun _ h => wrect_rhalf h,
    fun _ h => wrect_half h, fun s h => wden_apart T X s h⟩

variable (Rg : NReg)

/-- `η` on the region. -/
abbrev rEta (s : Cx) (h : Rg.D s) : Cx := eta 1 Rg.S s (Rg.edom s h).1 (Rg.edom s h).2

/-- `η'` on the region. -/
abbrev rEtaD (s : Cx) (h : Rg.D s) : Cx := etaD 1 Rg.S s (Rg.edom s h).1 (Rg.edom s h).2

/-- **`Q = −ζ'/ζ − 1/(s−1)`** on the region. -/
def rQ (s : Cx) (h : Rg.D s) : Cx :=
  -((rEta Rg s h + (s + -ofR (R.ofQ 1)) * rEtaD Rg s h) *
    inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta Rg s h) ⟨Rg.K, Rg.apart s h⟩)

/-- **Newman's function, `ψ`-form**, on the region. -/
def rgPsi (s : Cx) (h : Rg.D s) : Cx := (rQ Rg s h + -ofR (R.ofQ 1)) * inv s ⟨1, Rg.half s h⟩

/-- **Newman's function, `θ`-form**, on the region. -/
def rgTheta (s : Cx) (h : Rg.D s) : Cx :=
  (rQ Rg s h + -Rh 3 s (Rg.rhalf s h) + -ofR (R.ofQ 1)) * inv s ⟨1, Rg.half s h⟩

/-! ## Agreement on `Re s > 1` -/

theorem rgTheta_eq {j0 : Nat} {s : Cx} (h : Rg.D s) (h0 : ZHalf j0 s) :
    Eqv (rgTheta Rg s h)
      (Phi j0 s h0 * inv s ⟨1, Rg.half s h⟩ + -pinv j0 s (pdom_of_zhalf h0)) := by
  have hP := PsiOne_eq h0 (Rg.edom s h) (Rg.rhalf s h) ⟨Rg.K, Rg.apart s h⟩
  have hu := mul_inv s ⟨1, Rg.half s h⟩
  have hv := mul_inv (s + -ofR (R.ofQ 1)) ⟨j0, pdom_of_zhalf h0⟩
  change Eqv ((PsiOne s (Rg.edom s h) (Rg.rhalf s h) ⟨Rg.K, Rg.apart s h⟩ +
    -ofR (R.ofQ 1)) * inv s ⟨1, Rg.half s h⟩) _
  exact eqv_symm (eqv_trans (add_respects (mul_respects (eqv_symm hP) (eqv_refl _))
    (eqv_refl _)) (eqv_trans (agree_alg _ s _ _) (drop_zero (zero_of_inv hv _)
      (zero_of_inv hu _) _)))

theorem rgPsi_eq {j0 : Nat} {s : Cx} (h : Rg.D s) (h0 : ZHalf j0 s) :
    Eqv (rgPsi Rg s h)
      (Lam j0 s h0 * inv s ⟨1, Rg.half s h⟩ + -pinv j0 s (pdom_of_zhalf h0)) := by
  have hP := PsiOne_eq h0 (Rg.edom s h) (Rg.rhalf s h) ⟨Rg.K, Rg.apart s h⟩
  have hu := mul_inv s ⟨1, Rg.half s h⟩
  have hv := mul_inv (s + -ofR (R.ofQ 1)) ⟨j0, pdom_of_zhalf h0⟩
  have hL : Eqv (rQ Rg s h + pinv j0 s (pdom_of_zhalf h0)) (Lam j0 s h0) :=
    eqv_trans (qr_alg _ (Rh 3 s (Rg.rhalf s h)) _) (eqv_trans (add_respects hP (eqv_refl _))
      (eqv_trans (add_respects (eqv_refl _) (eqv_trans (Rh_eqv _ _) (Rh_eq_Rs h0)))
        (Phi_R_eq_L h0)))
  exact eqv_symm (eqv_trans (add_respects (mul_respects (eqv_symm hL) (eqv_refl _))
    (eqv_refl _)) (eqv_trans (agree_alg _ s _ _) (drop_zero (zero_of_inv hv _)
      (zero_of_inv hu _) _)))

/-! ## Bounds -/

theorem reg_sub1 {s : Cx} (h : Rg.D s) :
    R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (Rg.S + 1))) :=
  bd_add (Rg.edom s h).2 (bd_neg one_le_mq1)

/-- The bound of `Q` on the region. -/
abbrev rQB : Nat := (etaB 1 Rg.S + (Rg.S + 1) * etaDB 1 Rg.S) * (2 * (Rg.K + 1))

theorem rQ_bd {s : Cx} (h : Rg.D s) : R.Le (norm (rQ Rg s h)) (R.ofQ (mq (rQB Rg))) :=
  bd_neg (bd_mul (bd_add (eta_norm_le _ _) (bd_mul (reg_sub1 Rg h) (etaD_norm_le _ _)))
    (inv_bdK ⟨Rg.K, Rg.apart s h⟩ rfl))

theorem rgTheta_bd {s : Cx} (h : Rg.D s) :
    R.Le (norm (rgTheta Rg s h)) (R.ofQ (mq ((rQB Rg + nRB + 1) * (2 * (1 + 1))))) :=
  bd_mul (bd_add (bd_add (rQ_bd Rg h) (bd_neg (dlim_norm_le (rTh_bound (Rg.rhalf s h)))))
    (bd_neg one_le_mq1)) (inv_bdK ⟨1, Rg.half s h⟩ rfl)

theorem rgPsi_bd {s : Cx} (h : Rg.D s) :
    R.Le (norm (rgPsi Rg s h)) (R.ofQ (mq ((rQB Rg + 1) * (2 * (1 + 1))))) :=
  bd_mul (bd_add (rQ_bd Rg h) (bd_neg one_le_mq1)) (inv_bdK ⟨1, Rg.half s h⟩ rfl)

/-! ## Respecting equality -/

theorem rTh_respects {s s' : Cx} (e : Eqv s s') (hσ : R.Le (R.ofQ (invSucc 1)) s.re)
    (hσ' : R.Le (R.ofQ (invSucc 1)) s'.re) : ∀ n, Eqv (rTh s hσ n) (rTh s' hσ' n)
  | 0 => eqv_refl _
  | _ + 1 => cond_congr0 _ fun _ => mul_respects (mul_respects (mul_respects (eqv_refl _)
      (npow_respects e _)) (npow_respects e _)) (inv_resp (add_respects (eqv_refl _)
        (neg_respects (npow_respects e _))) _ _)

theorem Rh_respects {j j' : Nat} {s s' : Cx} (e : Eqv s s') (h : RHalf j s) (h' : RHalf j' s') :
    Eqv (Rh j s h) (Rh j' s' h') :=
  CauchySeq.lim_eqv _ _ (dsum_respects (rTh_respects e _ _))

theorem rQ_respects {s s' : Cx} (e : Eqv s s') (h : Rg.D s) (h' : Rg.D s') :
    Eqv (rQ Rg s h) (rQ Rg s' h') :=
  neg_respects (mul_respects (add_respects (eta_eqv _ _ _ _ e) (mul_respects
    (add_respects e (eqv_refl _)) (etaD_eqv _ _ _ _ e))) (inv_resp (add_respects (eqv_refl _)
      (mul_respects (add_respects e (eqv_refl _)) (eta_eqv _ _ _ _ e))) _ _))

theorem rgTheta_respects {s s' : Cx} (e : Eqv s s') (h : Rg.D s) (h' : Rg.D s') :
    Eqv (rgTheta Rg s h) (rgTheta Rg s' h') :=
  mul_respects (add_respects (add_respects (rQ_respects Rg e h h') (neg_respects
    (Rh_respects e _ _))) (eqv_refl _)) (inv_resp e _ _)

theorem rgPsi_respects {s s' : Cx} (e : Eqv s s') (h : Rg.D s) (h' : Rg.D s') :
    Eqv (rgPsi Rg s h) (rgPsi Rg s' h') :=
  mul_respects (add_respects (rQ_respects Rg e h h') (eqv_refl _)) (inv_resp e _ _)

/-! ## One modulus for all disks -/

section
variable {w : Q} (hw : Q.Le 0 w) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

/-- Rational centres whose box of half-width `w` lies in the region. -/
abbrev RCtr : Type := {c : Q × Q // ∀ s, Box c.1 c.2 w s → Rg.D s}

/-- The disks around them. -/
abbrev RDisk (i : RCtr Rg (w := w)) (s : Cx) : Prop := D8 (ctr i.1.1 i.1.2) m s

include hDB in
theorem rnd8 (i : RCtr Rg (w := w)) {s : Cx} (hs : RDisk Rg (m := m) i s) : Rg.D s :=
  i.2 s (DB_box hDB (D8_DB hs))

theorem rbox_edom (i : RCtr Rg (w := w)) : ∀ s, Box i.1.1 i.1.2 w s → EDom 1 Rg.S s :=
  fun s hb => Rg.edom s (i.2 s hb)

include hDB in
theorem fam_sub1 : HoloFam (RDisk Rg (w := w) (m := m)) (fun _ s _ => s + -ofR (R.ofQ 1)) :=
  fam_add (fam_id (B := Rg.S) fun i z hz => (Rg.edom z (rnd8 Rg hDB i hz)).2)
    (fam_const _ (bd_neg one_le_mq1))

include hDB in
theorem fam_eT : HoloFam (RDisk Rg (w := w) (m := m)) (fun i s _ => eT hw (rbox_edom Rg i) s) := by
  refine ⟨fun i z _ => eTD hw (rbox_edom Rg i) z, fun k => eC 1 Rg.S * (k + 1) + (4 * 1 + 3),
    etaB 1 Rg.S, etaDB 1 Rg.S, fun i => ?_⟩
  have h1 := hasDerivOnD_mono (D' := D8 (ctr i.1.1 i.1.2) m) (fun z hz => D8_DB hz)
    (eT_hasDeriv hw (rbox_edom Rg i) hDB)
  exact ⟨h1, fun s _ => eT_bd hw (rbox_edom Rg i) s, fun s _ => eTD_bd hw (rbox_edom Rg i) s⟩

include hDB in
theorem fam_eTD : HoloFam (RDisk Rg (w := w) (m := m)) (fun i s _ => eTD hw (rbox_edom Rg i) s) :=
  ⟨fun i s hs => Sdd (eT_uc hw (rbox_edom Rg i) hDB) (fun s _ => eT_bd hw (rbox_edom Rg i) s) s hs,
    fun n => dC (2 * (etaB 1 Rg.S * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (n + 1),
    etaDB 1 Rg.S, eBSdd 1 Rg.S m, fun i => ⟨etaD_holo hw (rbox_edom Rg i) hDB,
      fun s _ => eTD_bd hw (rbox_edom Rg i) s, fun s hs => eSdd_bd hw (rbox_edom Rg i) hDB s hs⟩⟩

include hDB in
theorem reT_eq (i : RCtr Rg (w := w)) {s : Cx} (hs : RDisk Rg (m := m) i s) :
    Eqv (eT hw (rbox_edom Rg i) s) (rEta Rg s (rnd8 Rg hDB i hs)) :=
  eta_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem reTD_eq (i : RCtr Rg (w := w)) {s : Cx} (hs : RDisk Rg (m := m) i s) :
    Eqv (eTD hw (rbox_edom Rg i) s) (rEtaD Rg s (rnd8 Rg hDB i hs)) :=
  etaD_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem rqden_apart (i : RCtr Rg (w := w)) (s : Cx) (hs : RDisk Rg (m := m) i s) :
    R.Le (R.ofQ (invSucc Rg.K))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw (rbox_edom Rg i) s)) :=
  R.le_of_le_of_eqv (Rg.apart s (rnd8 Rg hDB i hs)) (norm_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_symm (reT_eq Rg hw hDB i hs)))))

include hw hDB in
theorem fam_rQ : HoloFam (RDisk Rg (w := w) (m := m)) (fun i s hs => rQ Rg s (rnd8 Rg hDB i hs)) :=
  fam_congr (fam_neg (fam_mul (fam_add (fam_eT Rg hw hDB) (fam_mul (fam_sub1 Rg hDB)
    (fam_eTD Rg hw hDB))) (fam_inv (fam_add (fam_const _ one_le_mq1)
      (fam_mul (fam_sub1 Rg hDB) (fam_eT Rg hw hDB))) (rqden_apart Rg hw hDB))))
    fun i _ hs => neg_respects (mul_respects (add_respects (reT_eq Rg hw hDB i hs)
      (mul_respects (eqv_refl _) (reTD_eq Rg hw hDB i hs))) (inv_resp (add_respects (eqv_refl _)
        (mul_respects (eqv_refl _) (reT_eq Rg hw hDB i hs))) _ _))

include hDB in
theorem fam_Rh : HoloFam (RDisk Rg (w := w) (m := m))
    (fun i s hs => Rh 3 s (Rg.rhalf s (rnd8 Rg hDB i hs))) :=
  ⟨fun i s hs => RhD 3 s (Rg.rhalf s (rnd8 Rg hDB i hs)),
    fun k => rC 3 * (k + 1) + (4 * (4 * 3 + 3) + 3), nRB,
    rKd 3 + rKd 3 * (2 * 3 + 1 + 1) + 2, fun i =>
      ⟨hasDerivOnD_mono (fun _ hs => Rg.rhalf _ (rnd8 Rg hDB i hs)) (Rh_hasDeriv 3),
        fun s hs => dlim_norm_le (rTh_bound (Rg.rhalf s (rnd8 Rg hDB i hs))),
        fun s hs => dlim_norm_le (rThD_bound (Rg.rhalf s (rnd8 Rg hDB i hs)))⟩⟩

include hDB in
theorem fam_invs : HoloFam (RDisk Rg (w := w) (m := m))
    (fun i s hs => inv s ⟨1, Rg.half s (rnd8 Rg hDB i hs)⟩) :=
  fam_inv (fam_id (B := Rg.S) fun i z hz => (Rg.edom z (rnd8 Rg hDB i hz)).2)
    (fun i s hs => Rg.half s (rnd8 Rg hDB i hs))

include hw hDB in
/-- **`g_θ` is holomorphic on all the disks with one modulus.** -/
theorem rgTheta_fam :
    HoloFam (RDisk Rg (w := w) (m := m)) (fun i s hs => rgTheta Rg s (rnd8 Rg hDB i hs)) :=
  fam_mul (fam_add (fam_add (fam_rQ Rg hw hDB) (fam_neg (fam_Rh Rg hDB)))
    (fam_const _ (bd_neg one_le_mq1))) (fam_invs Rg hDB)

include hw hDB in
/-- **`g_ψ` is holomorphic on all the disks with one modulus.** -/
theorem rgPsi_fam :
    HoloFam (RDisk Rg (w := w) (m := m)) (fun i s hs => rgPsi Rg s (rnd8 Rg hDB i hs)) :=
  fam_mul (fam_add (fam_rQ Rg hw hDB) (fam_const _ (bd_neg one_le_mq1))) (fam_invs Rg hDB)

end

end Cx

end TDLean.Constructive
