/-
  TDLean.Constructive.CxSplitHSym -- **C3-3, part 4: the symmetries of the split series `Hs`**
  (docs/c3_scoping.md §2.1 step 1, B2), by reindexing, choice-free.

  For `z` off the lattice `L = ℤ[i]` (rate `k`, `Cx.LA`), with `Hs = Hs1 − i·Hs2` (`CxSplitH`):
  * **`Cx.Hs_add1`**: `Hs(z+1) = Hs(z)`; **`Cx.Hs_addI`**: `Hs(z+i) = Hs(z)` (`Hs` is `L`-periodic:
    `γ ↦ γ ± 1`, `γ ↦ γ ± i` in the first series, `e(a + 0) = 1` in the dual series);
  * **`Cx.Hs_neg`**: `Hs(−z) = −Hs(z)` (`γ ↦ −γ`, `λ ↦ −λ`);
  * **`Cx.Hs_mulI`**: `Hs(iz) = −i·Hs(z)` (`γ ↦ −iγ`, i.e. `(a, b) ↦ (b, −a)`, which swaps the order of
    summation: `Cx.ls2_rot` via `Cx.bzs_fubini`);
  and the off-lattice condition is transported (`Cx.la_add1`, `Cx.la_addI`, `Cx.la_neg`, `Cx.la_mulI`).
  Consequently `ζ_H = Hs + πz̄` (`CxSplitH3`) is quasi-periodic: `ζ_H(z+1) = ζ_H(z) + π`,
  `ζ_H(z+i) = ζ_H(z) − πi` (`Cx.zH_add1`, `Cx.zH_addI`), odd (`Cx.zH_neg`), and `ζ_H(iz) = −iζ_H(z)`
  (`Cx.zH_mulI`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSplitH3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Reindexing product-dominated lattice sums -/

/-- **Translation** `(a, b) ↦ (a + c, b + d)`. -/
theorem ls2_shift {t t' : Int → Int → Cx} {KA KB KA' KB' : Nat} (ht : LPD t KA KB) (ht' : LPD t' KA' KB')
    (c d : Int) (e : ∀ a b, Eqv (t' a b) (t (a + c) (b + d))) : Eqv (LS2 t' ht') (LS2 t ht) := by
  unfold LS2
  have inner : ∀ a, Eqv (bzs (t' a) (pd_row ht' a)) (bzs (t (a + c)) (pd_row ht (a + c))) := fun a => by
    have h1 : BZD (fun b => t (a + c) (b + d)) _ _ := zd_of_eqv (pd_row ht' a) fun b => eqv_symm (e a b)
    exact eqv_trans (bzs_congr _ h1 (e a)) (bzs_shift (g := t (a + c)) (pd_row ht (a + c)) d h1)
  have h2 : BZD (fun a => (fun a => bzs (t a) (pd_row ht a)) (a + c)) _ _ :=
    zd_of_eqv (pd_R ht') fun a => eqv_symm (inner a)
  exact eqv_trans (bzs_congr _ h2 inner) (bzs_shift (g := fun a => bzs (t a) (pd_row ht a)) (pd_R ht) c h2)

/-- **Reflection** `(a, b) ↦ (−a, −b)`. -/
theorem ls2_negidx {t t' : Int → Int → Cx} {KA KB KA' KB' : Nat} (ht : LPD t KA KB) (ht' : LPD t' KA' KB')
    (e : ∀ a b, Eqv (t' a b) (t (-a) (-b))) : Eqv (LS2 t' ht') (LS2 t ht) := by
  unfold LS2
  have inner : ∀ a, Eqv (bzs (t' a) (pd_row ht' a)) (bzs (t (-a)) (pd_row ht (-a))) := fun a => by
    have h1 : BZD (fun b => t (-a) (-b)) _ _ := zd_of_eqv (pd_row ht' a) fun b => eqv_symm (e a b)
    exact eqv_trans (bzs_congr _ h1 (e a)) (bzs_negate (g := t (-a)) (pd_row ht (-a)) h1)
  have h2 : BZD (fun a => (fun a => bzs (t a) (pd_row ht a)) (-a)) _ _ :=
    zd_of_eqv (pd_R ht') fun a => eqv_symm (inner a)
  exact eqv_trans (bzs_congr _ h2 inner) (bzs_negate (g := fun a => bzs (t a) (pd_row ht a)) (pd_R ht) h2)

/-- **Rotation** `(a, b) ↦ (b, −a)` (an exchange of the order of summation). -/
theorem ls2_rot {t t' : Int → Int → Cx} {KA KB KA' KB' : Nat} (ht : LPD t KA KB) (ht' : LPD t' KA' KB')
    (e : ∀ a b, Eqv (t' a b) (t b (-a))) : Eqv (LS2 t' ht') (LS2 t ht) := by
  have hS : LPD (fun b a => t' a b) KB' KA' := fun b a => R.le_of_le_of_eqv (ht' a b) (R.mul_comm _ _)
  have F := bzs_fubini (t := t') ht' (pd_row ht') (pd_row hS) (pd_R ht') (pd_R hS)
  unfold LS2
  refine eqv_trans F (bzs_congr _ _ fun b => ?_)
  have h1 : BZD (fun a => t b (-a)) _ _ := zd_of_eqv (pd_row hS b) fun a => eqv_symm (e a b)
  exact eqv_trans (bzs_congr _ h1 fun a => e a b) (bzs_negate (g := t b) (pd_row ht b) h1)

/-! ## Inverses and norms -/

theorem shs_inv_uniq (w u : Cx) (a : Apart0 w) (h : Eqv (w * u) (ofR (R.ofQ 1))) : Eqv (inv w a) u := by
  refine eqv_trans (eqv_symm (mul_one_eqv' _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm h)) ?_)
  refine eqv_trans (CE.eqv [inv w a, w, u] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects (mul_inv w a) (eqv_refl _)) (one_mul_eqv' _)

theorem shs_inv_neg (w : Cx) (a : Apart0 w) (a' : Apart0 (-w)) : Eqv (inv (-w) a') (-inv w a) :=
  shs_inv_uniq _ _ a' (eqv_trans (CE.eqv [w, inv w a] (e1 := .mul (.neg (.var 0)) (.neg (.var 1)))
    (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)) (mul_inv w a))

theorem inv_mulI (w : Cx) (a : Apart0 w) (a' : Apart0 (cI * w)) : Eqv (inv (cI * w) a') (-(cI * inv w a)) :=
  shs_inv_uniq _ _ a' (eqv_trans (CE.eqv [w, inv w a] (e1 := .mul (.mul .ci (.var 0)) (.neg (.mul .ci (.var 1))))
    (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)) (mul_inv w a))

theorem norm_mulI (w : Cx) : R.Eqv (norm (cI * w)) (norm w) := by
  have e1 : R.Eqv (R.abs (cI * w).re) (R.abs w.im) :=
    R.eqv_trans (R.abs_respects (RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (e2 := .neg (.var 1)) fun v => by qrell)) (R.abs_neg_eqv _)
  have e2 : R.Eqv (R.abs (cI * w).im) (R.abs w.re) :=
    R.abs_respects (RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))
      (e2 := .var 0) fun v => by qrell)
  exact R.eqv_trans (R.add_respects e1 e2) (R.add_commW _ _)

theorem conj_mulI (w : Cx) : Eqv (conj (cI * w)) (-(cI * conj w)) :=
  ⟨RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.neg (.var 1)))))) fun v => by qrell,
    RE.eqv [w.re, w.im] (e1 := .neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))))
      (e2 := .neg (.add (.mul (.const 0) (.neg (.var 1))) (.mul (.const 1) (.var 0)))) fun v => by qrell⟩

theorem cgs_congr {w w' : Cx} (h : Eqv w w') : Eqv (cgs w) (cgs w') :=
  exp_respects (neg_respects (mul_respects (eqv_refl _) (mul_respects h (sh_conj_resp h))))

theorem cgs_neg (w : Cx) : Eqv (cgs (-w)) (cgs w) :=
  exp_respects (neg_respects (mul_respects (eqv_refl _) (CE.eqv [w, conj w] (e1 := .mul (.neg (.var 0)) (.neg (.var 1)))
    (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering))))

theorem cgs_mulI (w : Cx) : Eqv (cgs (cI * w)) (cgs w) :=
  exp_respects (neg_respects (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (conj_mulI w))
    (CE.eqv [w, conj w] (e1 := .mul (.mul .ci (.var 0)) (.neg (.mul .ci (.var 1)))) (e2 := .mul (.var 0) (.var 1))
      (fun v => by cering) (fun v => by cering)))))

/-! ## Transport of the off-lattice condition -/

theorem shs_add1 (z : Cx) (a b : Int) : Eqv (z + ofR (R.ofQ 1) + lgm a b) (z + lgm (a + 1) b) :=
  ⟨RE.eqv [z.re] (e1 := .add (.add (.var 0) (.const 1)) (.const (ofInt a))) (e2 := .add (.var 0) (.const (ofInt (a + 1))))
      fun v => by qrell,
    RE.eqv [z.im] (e1 := .add (.add (.var 0) (.const 0)) (.const (ofInt b))) (e2 := .add (.var 0) (.const (ofInt b)))
      fun v => by qrell⟩

theorem shs_addI (z : Cx) (a b : Int) : Eqv (z + cI + lgm a b) (z + lgm a (b + 1)) :=
  ⟨RE.eqv [z.re] (e1 := .add (.add (.var 0) (.const 0)) (.const (ofInt a))) (e2 := .add (.var 0) (.const (ofInt a)))
      fun v => by qrell,
    RE.eqv [z.im] (e1 := .add (.add (.var 0) (.const 1)) (.const (ofInt b))) (e2 := .add (.var 0) (.const (ofInt (b + 1))))
      fun v => by qrell⟩

theorem shs_neg (z : Cx) (a b : Int) : Eqv (-z + lgm a b) (-(z + lgm (-a) (-b))) :=
  ⟨RE.eqv [z.re] (e1 := .add (.neg (.var 0)) (.const (ofInt a))) (e2 := .neg (.add (.var 0) (.const (ofInt (-a)))))
      fun v => by qrell,
    RE.eqv [z.im] (e1 := .add (.neg (.var 0)) (.const (ofInt b))) (e2 := .neg (.add (.var 0) (.const (ofInt (-b)))))
      fun v => by qrell⟩

theorem shs_mulI (z : Cx) (a b : Int) : Eqv (cI * z + lgm a b) (cI * (z + lgm b (-a))) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))) (.const (ofInt a)))
      (e2 := .add (.mul (.const 0) (.add (.var 0) (.const (ofInt b)))) (.neg (.mul (.const 1) (.add (.var 1) (.const (ofInt (-a)))))))
      fun v => by qrell,
    RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (.const (ofInt b)))
      (e2 := .add (.mul (.const 0) (.add (.var 1) (.const (ofInt (-a))))) (.mul (.const 1) (.add (.var 0) (.const (ofInt b)))))
      fun v => by qrell⟩

theorem la_add1 {k : Nat} {z : Cx} (hz : LA k z) : LA k (z + ofR (R.ofQ 1)) := fun a b =>
  R.le_of_le_of_eqv (hz (a + 1) b) (R.eqv_symm (norm_respects (shs_add1 z a b)))

theorem la_addI {k : Nat} {z : Cx} (hz : LA k z) : LA k (z + cI) := fun a b =>
  R.le_of_le_of_eqv (hz a (b + 1)) (R.eqv_symm (norm_respects (shs_addI z a b)))

theorem la_neg {k : Nat} {z : Cx} (hz : LA k z) : LA k (-z) := fun a b =>
  R.le_of_le_of_eqv (hz (-a) (-b)) (R.eqv_symm (R.eqv_trans (norm_respects (shs_neg z a b)) (norm_neg _)))

theorem la_mulI {k : Nat} {z : Cx} (hz : LA k z) : LA k (cI * z) := fun a b =>
  R.le_of_le_of_eqv (hz b (-a)) (R.eqv_symm (R.eqv_trans (norm_respects (shs_mulI z a b)) (norm_mulI _)))

/-! ## The first series -/

theorem hsT_congr {w w' : Cx} (h : Eqv w w') (a : Apart0 w) (a' : Apart0 w') :
    Eqv (cgs w * inv w a) (cgs w' * inv w' a') := mul_respects (cgs_congr h) (sh_inv_resp h a a')

theorem Hs1_add1 (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + ofR (R.ofQ 1))) :
    Eqv (Hs1 k (z + ofR (R.ofQ 1)) h1) (Hs1 k z hz) :=
  ls2_shift (hsT_dom k (norm_le_cxM z) hz) (hsT_dom k (norm_le_cxM _) h1) 1 0 fun a b => by
    rw [Int.add_zero]; exact hsT_congr (shs_add1 z a b) _ _

theorem Hs1_addI (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + cI)) : Eqv (Hs1 k (z + cI) h1) (Hs1 k z hz) :=
  ls2_shift (hsT_dom k (norm_le_cxM z) hz) (hsT_dom k (norm_le_cxM _) h1) 0 1 fun a b => by
    rw [Int.add_zero]; exact hsT_congr (shs_addI z a b) _ _

theorem Hs1_neg (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (-z)) : Eqv (Hs1 k (-z) h1) (-Hs1 k z hz) := by
  have hn := lpd_neg (hsT_dom k (norm_le_cxM z) hz)
  refine eqv_trans (ls2_negidx hn (hsT_dom k (norm_le_cxM _) h1) fun a b => ?_) (LS2_neg (hsT_dom k (norm_le_cxM z) hz) hn)
  have e : Eqv (cgs (-z + lgm a b) * inv (-z + lgm a b) ⟨k, h1 a b⟩)
      (-(cgs (z + lgm (-a) (-b)) * inv (z + lgm (-a) (-b)) ⟨k, hz (-a) (-b)⟩)) := by
    refine eqv_trans (mul_respects (eqv_trans (cgs_congr (shs_neg z a b)) (cgs_neg _))
      (eqv_trans (sh_inv_resp (shs_neg z a b) _ ⟨k, R.le_of_le_of_eqv (hz (-a) (-b)) (R.eqv_symm (norm_neg _))⟩)
        (shs_inv_neg _ ⟨k, hz (-a) (-b)⟩ _))) ?_
    exact CE.eqv [cgs (z + lgm (-a) (-b)), inv (z + lgm (-a) (-b)) ⟨k, hz (-a) (-b)⟩]
      (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  exact e

theorem Hs1_mulI (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (cI * z)) :
    Eqv (Hs1 k (cI * z) h1) (-(cI * Hs1 k z hz)) := by
  have hc := lpd_cmul (hsT_dom k (norm_le_cxM z) hz) cI sh3_cI_le
  have hn := lpd_neg hc
  refine eqv_trans (ls2_rot hn (hsT_dom k (norm_le_cxM _) h1) fun a b => ?_)
    (eqv_trans (LS2_neg hc hn) (neg_respects (LS2_cmul cI (hsT_dom k (norm_le_cxM z) hz) hc)))
  have e : Eqv (cgs (cI * z + lgm a b) * inv (cI * z + lgm a b) ⟨k, h1 a b⟩)
      (-(cI * (cgs (z + lgm b (-a)) * inv (z + lgm b (-a)) ⟨k, hz b (-a)⟩))) := by
    refine eqv_trans (mul_respects (eqv_trans (cgs_congr (shs_mulI z a b)) (cgs_mulI _))
      (eqv_trans (sh_inv_resp (shs_mulI z a b) _ ⟨k, R.le_of_le_of_eqv (hz b (-a)) (R.eqv_symm (norm_mulI _))⟩)
        (inv_mulI _ ⟨k, hz b (-a)⟩ _))) ?_
    exact CE.eqv [cgs (z + lgm b (-a)), inv (z + lgm b (-a)) ⟨k, hz b (-a)⟩]
      (e1 := .mul (.var 0) (.neg (.mul .ci (.var 1)))) (e2 := .neg (.mul .ci (.mul (.var 0) (.var 1))))
      (fun v => by cering) (fun v => by cering)
  exact e

/-! ## The dual series -/

theorem duT_add1 (z : Cx) (a b : Int) : Eqv (duT (z + ofR (R.ofQ 1)) a b) (duT z a b) := by
  refine mul_respects (eqv_refl _) ?_
  refine eqv_trans (ee_respects (RE.eqv [z.re, z.im]
    (e1 := .add (.mul (.const (ofInt a)) (.add (.var 0) (.const 1))) (.mul (.const (ofInt b)) (.add (.var 1) (.const 0))))
    (e2 := .add (.add (.mul (.const (ofInt a)) (.var 0)) (.mul (.const (ofInt b)) (.var 1))) (.const (ofInt a)))
    fun v => by qrell)) (eqv_trans (eqv_symm (ee_add _ _)) ?_)
  exact eqv_trans (mul_respects (eqv_refl _) (ee_int _)) (mul_one_eqv' _)

theorem duT_addI (z : Cx) (a b : Int) : Eqv (duT (z + cI) a b) (duT z a b) := by
  refine mul_respects (eqv_refl _) ?_
  refine eqv_trans (ee_respects (RE.eqv [z.re, z.im]
    (e1 := .add (.mul (.const (ofInt a)) (.add (.var 0) (.const 0))) (.mul (.const (ofInt b)) (.add (.var 1) (.const 1))))
    (e2 := .add (.add (.mul (.const (ofInt a)) (.var 0)) (.mul (.const (ofInt b)) (.var 1))) (.const (ofInt b)))
    fun v => by qrell)) (eqv_trans (eqv_symm (ee_add _ _)) ?_)
  exact eqv_trans (mul_respects (eqv_refl _) (ee_int _)) (mul_one_eqv' _)

theorem clnq_neg (a b : Int) : clnq (-a) (-b) = clnq a b := by
  unfold clnq; rw [Int.neg_mul_neg, Int.neg_mul_neg]

theorem clnq_rot (a b : Int) : clnq b (-a) = clnq a b := by
  unfold clnq; rw [Int.neg_mul_neg, Int.add_comm]

theorem wA_neg (a b : Int) : Eqv (wA (-a) (-b)) (-wA a b) := by
  unfold wA; rw [clnq_neg]
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (ofZ_negE a) (mul_respects (eqv_refl _) (ofZ_negE b)))) ?_
  exact CE.eqv [ofR (R.ofQ (clnq a b)), ofZ a, ofZ b] (e1 := .mul (.var 0) (.add (.neg (.var 1)) (.mul .ci (.neg (.var 2)))))
    (e2 := .neg (.mul (.var 0) (.add (.var 1) (.mul .ci (.var 2))))) (fun v => by cering) (fun v => by cering)

theorem wA_rot (a b : Int) : Eqv (wA b (-a)) (-(cI * wA a b)) := by
  unfold wA; rw [clnq_rot]
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofZ_negE a)))) ?_
  exact CE.eqv [ofR (R.ofQ (clnq a b)), ofZ a, ofZ b] (e1 := .mul (.var 0) (.add (.var 2) (.mul .ci (.neg (.var 1)))))
    (e2 := .neg (.mul .ci (.mul (.var 0) (.add (.var 1) (.mul .ci (.var 2)))))) (fun v => by cering) (fun v => by cering)

theorem shs_conj_neg (w : Cx) : Eqv (conj (-w)) (-conj w) := ⟨R.eqv_refl _, R.eqv_refl _⟩

theorem duT_neg (z : Cx) (a b : Int) : Eqv (duT (-z) a b) (-duT z (-a) (-b)) := by
  have hw : Eqv (conj (wA a b)) (-conj (wA (-a) (-b))) :=
    eqv_trans (CE.eqv [conj (wA a b)] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) (fun v => by cering) (fun v => by cering))
      (eqv_trans (neg_respects (eqv_symm (shs_conj_neg (wA a b)))) (neg_respects (eqv_symm (sh_conj_resp (wA_neg a b)))))
  have hg : Eqv (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)) (gq (R.ofQ 1) ((-a) * (-a)) * gq (R.ofQ 1) ((-b) * (-b))) := by
    rw [Int.neg_mul_neg, Int.neg_mul_neg]; exact eqv_refl _
  have he : Eqv (ee (R.ofQ (ofInt a) * (-z).re + R.ofQ (ofInt b) * (-z).im))
      (ee (R.ofQ (ofInt (-a)) * z.re + R.ofQ (ofInt (-b)) * z.im)) :=
    ee_respects (RE.eqv [z.re, z.im] (e1 := .add (.mul (.const (ofInt a)) (.neg (.var 0))) (.mul (.const (ofInt b)) (.neg (.var 1))))
      (e2 := .add (.mul (.const (ofInt (-a))) (.var 0)) (.mul (.const (ofInt (-b))) (.var 1))) fun v => by qrell)
  refine eqv_trans (mul_respects (mul_respects hw hg) he) ?_
  exact CE.eqv [conj (wA (-a) (-b)), gq (R.ofQ 1) ((-a) * (-a)) * gq (R.ofQ 1) ((-b) * (-b)),
      ee (R.ofQ (ofInt (-a)) * z.re + R.ofQ (ofInt (-b)) * z.im)]
    (e1 := .mul (.mul (.neg (.var 0)) (.var 1)) (.var 2)) (e2 := .neg (.mul (.mul (.var 0) (.var 1)) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem conj_negcI (X : Cx) : Eqv (conj (-(cI * X))) (cI * conj X) :=
  ⟨RE.eqv [X.re, X.im] (e1 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.neg (.var 1))))) fun v => by qrell,
    RE.eqv [X.re, X.im] (e1 := .neg (.neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))))
      (e2 := .add (.mul (.const 0) (.neg (.var 1))) (.mul (.const 1) (.var 0))) fun v => by qrell⟩

theorem duT_mulI (z : Cx) (a b : Int) : Eqv (duT (cI * z) a b) (-(cI * duT z b (-a))) := by
  have hw : Eqv (conj (wA a b)) (-(cI * conj (wA b (-a)))) := by
    have h1 : Eqv (conj (wA b (-a))) (cI * conj (wA a b)) := eqv_trans (sh_conj_resp (wA_rot a b)) (conj_negcI _)
    refine eqv_trans ?_ (neg_respects (mul_respects (eqv_refl _) (eqv_symm h1)))
    exact CE.eqv [conj (wA a b)] (e1 := .var 0) (e2 := .neg (.mul .ci (.mul .ci (.var 0)))) (fun v => by cering)
      (fun v => by cering)
  have hg : Eqv (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b)) (gq (R.ofQ 1) (b * b) * gq (R.ofQ 1) ((-a) * (-a))) := by
    rw [Int.neg_mul_neg]; exact mul_comm _ _
  have he : Eqv (ee (R.ofQ (ofInt a) * (cI * z).re + R.ofQ (ofInt b) * (cI * z).im))
      (ee (R.ofQ (ofInt b) * z.re + R.ofQ (ofInt (-a)) * z.im)) :=
    ee_respects (RE.eqv [z.re, z.im]
      (e1 := .add (.mul (.const (ofInt a)) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))))
        (.mul (.const (ofInt b)) (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))))
      (e2 := .add (.mul (.const (ofInt b)) (.var 0)) (.mul (.const (ofInt (-a))) (.var 1))) fun v => by qrell)
  refine eqv_trans (mul_respects (mul_respects hw hg) he) ?_
  exact CE.eqv [conj (wA b (-a)), gq (R.ofQ 1) (b * b) * gq (R.ofQ 1) ((-a) * (-a)),
      ee (R.ofQ (ofInt b) * z.re + R.ofQ (ofInt (-a)) * z.im)]
    (e1 := .mul (.mul (.neg (.mul .ci (.var 0))) (.var 1)) (.var 2)) (e2 := .neg (.mul .ci (.mul (.mul (.var 0) (.var 1)) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem Hs2_add1 (z : Cx) : Eqv (Hs2 (z + ofR (R.ofQ 1))) (Hs2 z) := LS2_congr (duT_dom _) (duT_dom z) (duT_add1 z)

theorem Hs2_addI (z : Cx) : Eqv (Hs2 (z + cI)) (Hs2 z) := LS2_congr (duT_dom _) (duT_dom z) (duT_addI z)

theorem Hs2_neg (z : Cx) : Eqv (Hs2 (-z)) (-Hs2 z) := by
  have hn := lpd_neg (duT_dom z)
  exact eqv_trans (ls2_negidx hn (duT_dom (-z)) (duT_neg z)) (LS2_neg (duT_dom z) hn)

theorem Hs2_mulI (z : Cx) : Eqv (Hs2 (cI * z)) (-(cI * Hs2 z)) := by
  have hc := lpd_cmul (duT_dom z) cI sh3_cI_le
  have hn := lpd_neg hc
  exact eqv_trans (ls2_rot hn (duT_dom (cI * z)) (duT_mulI z))
    (eqv_trans (LS2_neg hc hn) (neg_respects (LS2_cmul cI (duT_dom z) hc)))

/-! ## The symmetries of `Hs` and `ζ_H` -/

/-- **`Hs(z+1) = Hs(z)`**. -/
theorem Hs_add1 (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + ofR (R.ofQ 1))) :
    Eqv (Hs k (z + ofR (R.ofQ 1)) h1) (Hs k z hz) :=
  add_respects (Hs1_add1 k z hz h1) (neg_respects (mul_respects (eqv_refl _) (Hs2_add1 z)))

/-- **`Hs(z+i) = Hs(z)`**. -/
theorem Hs_addI (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + cI)) : Eqv (Hs k (z + cI) h1) (Hs k z hz) :=
  add_respects (Hs1_addI k z hz h1) (neg_respects (mul_respects (eqv_refl _) (Hs2_addI z)))

/-- **`Hs(−z) = −Hs(z)`**. -/
theorem Hs_neg (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (-z)) : Eqv (Hs k (-z) h1) (-Hs k z hz) := by
  refine eqv_trans (add_respects (Hs1_neg k z hz h1) (neg_respects (mul_respects (eqv_refl _) (Hs2_neg z)))) ?_
  exact CE.eqv [Hs1 k z hz, Hs2 z] (e1 := .add (.neg (.var 0)) (.neg (.mul .ci (.neg (.var 1)))))
    (e2 := .neg (.add (.var 0) (.neg (.mul .ci (.var 1))))) (fun v => by cering) (fun v => by cering)

/-- **`Hs(iz) = −i·Hs(z)`**. -/
theorem Hs_mulI (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (cI * z)) :
    Eqv (Hs k (cI * z) h1) (-(cI * Hs k z hz)) := by
  refine eqv_trans (add_respects (Hs1_mulI k z hz h1) (neg_respects (mul_respects (eqv_refl _) (Hs2_mulI z)))) ?_
  exact CE.eqv [Hs1 k z hz, Hs2 z] (e1 := .add (.neg (.mul .ci (.var 0))) (.neg (.mul .ci (.neg (.mul .ci (.var 1))))))
    (e2 := .neg (.mul .ci (.add (.var 0) (.neg (.mul .ci (.var 1)))))) (fun v => by cering) (fun v => by cering)

/-- **`ζ_H(z+1) = ζ_H(z) + π`**. -/
theorem zH_add1 (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + ofR (R.ofQ 1))) :
    Eqv (zH k (z + ofR (R.ofQ 1)) h1) (zH k z hz + ofR R.pi) := by
  unfold zH
  refine eqv_trans (add_respects (Hs_add1 k z hz h1) (mul_respects (eqv_refl _) (sh3_conj_add _ _))) ?_
  show Eqv (Hs k z hz + ofR R.pi * (conj z + ofR (R.ofQ 1))) _
  exact CE.eqv [Hs k z hz, ofR R.pi, conj z] (e1 := .add (.var 0) (.mul (.var 1) (.add (.var 2) (.const 1))))
    (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 1)) (fun v => by cering) (fun v => by cering)

theorem conj_cI : Eqv (conj cI) (-cI) := ⟨RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrell, R.eqv_refl _⟩

/-- **`ζ_H(z+i) = ζ_H(z) − πi`**. -/
theorem zH_addI (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + cI)) :
    Eqv (zH k (z + cI) h1) (zH k z hz + -(ofR R.pi * cI)) := by
  unfold zH
  refine eqv_trans (add_respects (Hs_addI k z hz h1) (mul_respects (eqv_refl _)
    (eqv_trans (sh3_conj_add _ _) (add_respects (eqv_refl _) conj_cI)))) ?_
  exact CE.eqv [Hs k z hz, ofR R.pi, conj z] (e1 := .add (.var 0) (.mul (.var 1) (.add (.var 2) (.neg .ci))))
    (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 1) .ci))) (fun v => by cering) (fun v => by cering)

/-- **`ζ_H(−z) = −ζ_H(z)`**. -/
theorem zH_neg (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (-z)) : Eqv (zH k (-z) h1) (-zH k z hz) := by
  unfold zH
  refine eqv_trans (add_respects (Hs_neg k z hz h1) (mul_respects (eqv_refl _) (shs_conj_neg z))) ?_
  exact CE.eqv [Hs k z hz, ofR R.pi, conj z] (e1 := .add (.neg (.var 0)) (.mul (.var 1) (.neg (.var 2))))
    (e2 := .neg (.add (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **`ζ_H(iz) = −i·ζ_H(z)`**. -/
theorem zH_mulI (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (cI * z)) : Eqv (zH k (cI * z) h1) (-(cI * zH k z hz)) := by
  unfold zH
  refine eqv_trans (add_respects (Hs_mulI k z hz h1) (mul_respects (eqv_refl _) (conj_mulI z))) ?_
  exact CE.eqv [Hs k z hz, ofR R.pi, conj z] (e1 := .add (.neg (.mul .ci (.var 0))) (.mul (.var 1) (.neg (.mul .ci (.var 2)))))
    (e2 := .neg (.mul .ci (.add (.var 0) (.mul (.var 1) (.var 2))))) (fun v => by cering) (fun v => by cering)

end Cx

end TDLean.Constructive
