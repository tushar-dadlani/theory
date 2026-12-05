/-
  TDLean.Constructive.CxHsConj -- **heH′ step S3: `Hs(z̄) = conj Hs(z)`** (docs/heH_scoping.md §2 L3, §5 S3),
  by reindexing, choice-free.

  For `z` off the lattice `L = ℤ[i]` with rate `k` (`Cx.LA`), with `Hs = Hs1 − i·Hs2` (`CxSplitH`):
  * **`Cx.la_conj`**: `LA k z → LA k z̄` (`z̄ + (a + bi) = conj(z + (a − bi))`);
  * **`Cx.bzs_conj`**, **`Cx.LS2_conj`**: dominated two-sided series and product-dominated lattice sums
    commute with conjugation (partial sums, `Cx.dLim_eqv_of`);
  * **`Cx.Hs1_conj`**: `Hs1(z̄) = conj Hs1(z)` (`γ ↦ γ̄`, i.e. `(a, b) ↦ (a, −b)`, `Cx.ls2_negb`);
  * **`Cx.Hs2_conj`**: `Hs2(z̄) = −conj Hs2(z)` (`λ ↦ −λ̄`, i.e. `(a, b) ↦ (−a, b)`, `Cx.ls2_nega`);
  * **`Cx.Hs_conj`**: `Hs(z̄) = conj Hs(z)`.
  No exchange of the order of summation is needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSplitHSym

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Conjugation of series -/

theorem hc_conj_add (x y : Cx) : Eqv (conj (x + y)) (conj x + conj y) := sh3_conj_add x y

theorem hc_conj_mul (x y : Cx) : Eqv (conj (x * y)) (conj x * conj y) :=
  CE.eqv [x, y] (e1 := .conj (.mul (.var 0) (.var 1))) (e2 := .mul (.conj (.var 0)) (.conj (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem hc_norm_conj (z : Cx) : R.Eqv (norm (conj z)) (norm z) := R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)

theorem hc_conj_ofR (r : R) : Eqv (conj (ofR r)) (ofR r) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrell⟩

theorem hc_dsum_conj (f : Nat → Cx) : ∀ N, Eqv (dsum (fun n => conj (f n)) N) (conj (dsum f N))
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (hc_dsum_conj f N) (eqv_refl _)) (eqv_symm (hc_conj_add _ _))

/-- **Series commute with conjugation.** -/
theorem hc_dLim_conj {f : Nat → Cx} {K j K' j' : Nat} (hf : DBound f K j) (hf' : DBound (fun n => conj (f n)) K' j') :
    Eqv (dLim (fun n => conj (f n)) hf') (conj (dLim f hf)) := by
  refine dLim_eqv_of hf' (C := 2) (fun k => dμ K j k) fun k N hN => ?_
  have e := dLim_spec hf k N hN
  have e1 : Eqv (dsum (fun n => conj (f n)) N + -conj (dLim f hf)) (conj (dsum f N + -dLim f hf)) :=
    eqv_trans (add_respects (hc_dsum_conj f N) (eqv_refl _)) (eqv_symm (sh3_conj_add _ _))
  have hq : R.Eqv (R.ofQ (invSucc k + invSucc k)) (R.ofQ (ofInt ((2 : Nat) : Int) * invSucc k)) :=
    RE.eqv [] (e1 := .const (invSucc k + invSucc k)) (e2 := .const (ofInt ((2 : Nat) : Int) * invSucc k))
      fun v => by qrell
  have e2 : R.Eqv (norm (conj (dsum f N + -dLim f hf))) (norm (dsum f N + -dLim f hf)) :=
    R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects e1) e2) (R.le_trans e (R.le_of_eqv hq))

theorem zd_conj {g : Int → Cx} {K j : Nat} (h : BZD g K j) : BZD (fun n => conj (g n)) K j :=
  fun n => R.le_of_eqv_of_le (hc_norm_conj _) (h n)

/-- **`Σ_n conj g(n) = conj Σ_n g(n)`**. -/
theorem bzs_conj {g : Int → Cx} {K j K' j' : Nat} (h : BZD g K j) (h' : BZD (fun n => conj (g n)) K' j') :
    Eqv (bzs _ h') (conj (bzs g h)) := by
  unfold bzs
  have hb : DBound (fun m => conj (bzt g m)) (K + K) j := fun m => R.le_of_eqv_of_le (hc_norm_conj _) (zd_bzt h m)
  exact eqv_trans (dLim_congr _ hb fun m => eqv_symm (hc_conj_add _ _)) (hc_dLim_conj _ _)

theorem lpd_conj {t : Int → Int → Cx} {KA KB : Nat} (h : LPD t KA KB) : LPD (fun a b => conj (t a b)) KA KB :=
  fun a b => R.le_of_eqv_of_le (hc_norm_conj _) (h a b)

/-- **`Σ_a Σ_b conj t(a,b) = conj Σ_a Σ_b t(a,b)`**. -/
theorem LS2_conj {t : Int → Int → Cx} {KA KB K1 K2 : Nat} (h : LPD t KA KB) (hs : LPD (fun a b => conj (t a b)) K1 K2) :
    Eqv (LS2 _ hs) (conj (LS2 t h)) := by
  unfold LS2
  have hr : ∀ a, Eqv (bzs (fun b => conj (t a b)) (pd_row hs a)) (conj (bzs (t a) (pd_row h a))) :=
    fun a => bzs_conj (pd_row h a) (pd_row hs a)
  exact eqv_trans (bzs_congr (pd_R hs) (zd_conj (pd_R h)) hr) (bzs_conj (pd_R h) (zd_conj (pd_R h)))

/-! ## One-index reflections -/

/-- **Reflection of the inner index** `(a, b) ↦ (a, −b)`. -/
theorem ls2_negb {t t' : Int → Int → Cx} {KA KB KA' KB' : Nat} (ht : LPD t KA KB) (ht' : LPD t' KA' KB')
    (e : ∀ a b, Eqv (t' a b) (t a (-b))) : Eqv (LS2 t' ht') (LS2 t ht) := by
  unfold LS2
  refine bzs_congr _ _ fun a => ?_
  have h1 : BZD (fun b => t a (-b)) _ _ := zd_of_eqv (pd_row ht' a) fun b => eqv_symm (e a b)
  exact eqv_trans (bzs_congr _ h1 (e a)) (bzs_negate (g := t a) (pd_row ht a) h1)

/-- **Reflection of the outer index** `(a, b) ↦ (−a, b)`. -/
theorem ls2_nega {t t' : Int → Int → Cx} {KA KB KA' KB' : Nat} (ht : LPD t KA KB) (ht' : LPD t' KA' KB')
    (e : ∀ a b, Eqv (t' a b) (t (-a) b)) : Eqv (LS2 t' ht') (LS2 t ht) := by
  unfold LS2
  have inner : ∀ a, Eqv (bzs (t' a) (pd_row ht' a)) (bzs (t (-a)) (pd_row ht (-a))) := fun a =>
    bzs_congr _ _ (e a)
  have h2 : BZD (fun a => (fun a => bzs (t a) (pd_row ht a)) (-a)) _ _ :=
    zd_of_eqv (pd_R ht') fun a => eqv_symm (inner a)
  exact eqv_trans (bzs_congr _ h2 inner) (bzs_negate (g := fun a => bzs (t a) (pd_row ht a)) (pd_R ht) h2)

/-! ## The off-lattice condition -/

theorem shs_conj (z : Cx) (a b : Int) : Eqv (conj z + lgm a b) (conj (z + lgm a (-b))) :=
  ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.const (ofInt a))) (e2 := .add (.var 0) (.const (ofInt a))) fun v => by qrell,
    RE.eqv [z.im] (e1 := .add (.neg (.var 0)) (.const (ofInt b))) (e2 := .neg (.add (.var 0) (.const (ofInt (-b)))))
      fun v => by qrell⟩

theorem la_conj {k : Nat} {z : Cx} (hz : LA k z) : LA k (conj z) := fun a b =>
  R.le_of_le_of_eqv (hz a (-b)) (R.eqv_symm (R.eqv_trans (norm_respects (shs_conj z a b)) (hc_norm_conj _)))

/-! ## The first series -/

theorem cgs_conj (w : Cx) : Eqv (cgs (conj w)) (conj (cgs w)) := by
  have hP := hc_conj_ofR R.pi
  refine eqv_trans (exp_respects ?_) (Cx.exp_conj _)
  refine eqv_trans (neg_respects (mul_respects (eqv_symm hP) (eqv_refl _))) ?_
  exact CE.eqv [ofR R.pi, w] (e1 := .neg (.mul (.conj (.var 0)) (.mul (.conj (.var 1)) (.conj (.conj (.var 1))))))
    (e2 := .conj (.neg (.mul (.var 0) (.mul (.var 1) (.conj (.var 1)))))) (fun v => by cering) (fun v => by cering)

theorem inv_conj' (w : Cx) (a : Apart0 w) (a' : Apart0 (conj w)) : Eqv (inv (conj w) a') (conj (inv w a)) := by
  refine shs_inv_uniq _ _ a' (eqv_trans (eqv_symm (hc_conj_mul _ _)) (eqv_trans (sh_conj_resp (mul_inv w a)) ?_))
  exact hc_conj_ofR _

theorem hsT_conj (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (conj z)) (a b : Int) :
    Eqv (hsT k (conj z) h1 a b) (conj (hsT k z hz a (-b))) := by
  refine eqv_trans (mul_respects (eqv_trans (cgs_congr (shs_conj z a b)) (cgs_conj _))
    (eqv_trans (sh_inv_resp (shs_conj z a b) _ ⟨k, R.le_of_le_of_eqv (hz a (-b)) (R.eqv_symm (hc_norm_conj _))⟩)
      (inv_conj' _ ⟨k, hz a (-b)⟩ _))) ?_
  exact eqv_symm (hc_conj_mul _ _)

/-- **`Hs1(z̄) = conj Hs1(z)`**. -/
theorem Hs1_conj (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (conj z)) : Eqv (Hs1 k (conj z) h1) (conj (Hs1 k z hz)) := by
  have hc := lpd_conj (hsT_dom k (norm_le_cxM z) hz)
  exact eqv_trans (ls2_negb hc (hsT_dom k (norm_le_cxM _) h1) (hsT_conj k z hz h1))
    (LS2_conj (hsT_dom k (norm_le_cxM z) hz) hc)

/-! ## The dual series -/

theorem clnq_nega (a b : Int) : clnq (-a) b = clnq a b := by
  unfold clnq; rw [Int.neg_mul_neg]

theorem wA_conj (a b : Int) : Eqv (conj (wA a b)) (-wA (-a) b) := by
  unfold wA; rw [clnq_nega]
  refine eqv_trans ?_ (neg_respects (mul_respects (eqv_refl _) (add_respects (eqv_symm (ofZ_negE a)) (eqv_refl _))))
  refine eqv_trans (hc_conj_mul _ _) (eqv_trans (mul_respects (hc_conj_ofR _) (eqv_refl _)) ?_)
  have ha := hc_conj_ofR (R.ofQ (ofInt a))
  have hb := hc_conj_ofR (R.ofQ (ofInt b))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (hc_conj_add _ _) (add_respects ha
    (eqv_trans (hc_conj_mul _ _) (mul_respects (eqv_refl _) hb))))) ?_
  exact CE.eqv [ofR (R.ofQ (clnq a b)), ofZ a, ofZ b]
    (e1 := .mul (.var 0) (.add (.var 1) (.mul (.conj .ci) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.add (.neg (.var 1)) (.mul .ci (.var 2))))) (fun v => by cering) (fun v => by cering)

theorem ee_conj (x : R) : Eqv (conj (ee x)) (ee (-x)) := by
  unfold ee
  refine eqv_trans (eqv_symm (Cx.exp_conj _)) (exp_respects ?_)
  exact ⟨RE.eqv [R.pi, x] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))
      (e2 := .add (.mul (.const 0) (.neg (.var 1))) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0)))) fun v => by qrell,
    RE.eqv [R.pi, x] (e1 := .neg (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1))))
      (e2 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.neg (.var 1)))) fun v => by qrell⟩

theorem duT_conj (z : Cx) (a b : Int) : Eqv (duT (conj z) a b) (-conj (duT z (-a) b)) := by
  have hg : Eqv (gq (R.ofQ 1) (a * a) * gq (R.ofQ 1) (b * b))
      (conj (gq (R.ofQ 1) ((-a) * (-a)) * gq (R.ofQ 1) (b * b))) := by
    rw [Int.neg_mul_neg]
    exact eqv_symm (eqv_trans (hc_conj_mul _ _) (mul_respects (hc_conj_ofR _) (hc_conj_ofR _)))
  have he : Eqv (ee (R.ofQ (ofInt a) * (conj z).re + R.ofQ (ofInt b) * (conj z).im))
      (conj (ee (R.ofQ (ofInt (-a)) * z.re + R.ofQ (ofInt b) * z.im))) :=
    eqv_trans (ee_respects (RE.eqv [z.re, z.im] (e1 := .add (.mul (.const (ofInt a)) (.var 0)) (.mul (.const (ofInt b)) (.neg (.var 1))))
      (e2 := .neg (.add (.mul (.const (ofInt (-a))) (.var 0)) (.mul (.const (ofInt b)) (.var 1)))) fun v => by qrell))
      (eqv_symm (ee_conj _))
  have hw : Eqv (conj (wA a b)) (-conj (conj (wA (-a) b))) :=
    eqv_trans (wA_conj a b) (neg_respects (eqv_symm (Cx.conj_conj _)))
  refine eqv_trans (mul_respects (mul_respects hw hg) he) ?_
  exact CE.eqv [conj (wA (-a) b), gq (R.ofQ 1) ((-a) * (-a)) * gq (R.ofQ 1) (b * b),
      ee (R.ofQ (ofInt (-a)) * z.re + R.ofQ (ofInt b) * z.im)]
    (e1 := .mul (.mul (.neg (.conj (.var 0))) (.conj (.var 1))) (.conj (.var 2)))
    (e2 := .neg (.conj (.mul (.mul (.var 0) (.var 1)) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **`Hs2(z̄) = −conj Hs2(z)`**. -/
theorem Hs2_conj (z : Cx) : Eqv (Hs2 (conj z)) (-conj (Hs2 z)) := by
  have hc := lpd_conj (duT_dom z)
  have hn := lpd_neg hc
  exact eqv_trans (ls2_nega hn (duT_dom (conj z)) (duT_conj z))
    (eqv_trans (LS2_neg hc hn) (neg_respects (LS2_conj (duT_dom z) hc)))

/-! ## The split series -/

/-- **`Hs(z̄) = conj Hs(z)`** (docs/heH_scoping.md L3). -/
theorem Hs_conj (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (conj z)) : Eqv (Hs k (conj z) h1) (conj (Hs k z hz)) := by
  refine eqv_trans (add_respects (Hs1_conj k z hz h1) (neg_respects (mul_respects (eqv_refl _) (Hs2_conj z)))) ?_
  exact CE.eqv [Hs1 k z hz, Hs2 z] (e1 := .add (.conj (.var 0)) (.neg (.mul .ci (.neg (.conj (.var 1))))))
    (e2 := .conj (.add (.var 0) (.neg (.mul .ci (.var 1))))) (fun v => by cering) (fun v => by cering)

/-- `Hs(z̄) = conj Hs(z)` with the off-lattice condition of `z̄` produced by `Cx.la_conj`. -/
theorem Hs_conj' (k : Nat) (z : Cx) (hz : LA k z) : Eqv (Hs k (conj z) (la_conj hz)) (conj (Hs k z hz)) :=
  Hs_conj k z hz (la_conj hz)

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.la_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_conj

/-- info: 'TDLean.Constructive.Cx.bzs_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_conj

/-- info: 'TDLean.Constructive.Cx.LS2_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LS2_conj

/-- info: 'TDLean.Constructive.Cx.Hs1_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs1_conj

/-- info: 'TDLean.Constructive.Cx.Hs2_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs2_conj

/-- info: 'TDLean.Constructive.Cx.Hs_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs_conj

/-- info: 'TDLean.Constructive.Cx.Hs_conj'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs_conj'
