/-
  TDLean.Constructive.CxPsiHolo -- the `ψ`-form near `s = 1`: **`−ζ'/ζ − 1/(s−1) =
  −(η + (s−1)η')/(1 + (s−1)η)` is differentiable**, including at `s = 1`.

  On the disk `‖s − 1‖ ≤ 1/(8m+8)` inside a box around `1` in the strip, with `1 + (s−1)η` apart
  from `0` there (rate `1/(K+1)`), the product and inverse rules give the derivative of
  `Q(s) = −(η + (s−1)η') · (1 + (s−1)η)^{−1}` (**`Cx.psiPole_holo`**), using `η''`
  (`Cx.etaD_holo`). With `Cx.logDeriv_holo` away from `1`, the function `−ζ'/ζ − 1/(s−1)` of
  the `ψ`-form of Newman's argument is differentiable on a neighbourhood of every point of
  `Re s ≥ 1` where `ζ` is apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEtaHolo

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem const_alg (c h : Cx) : Eqv (c + -c + -(ofR (R.ofQ 0) * h)) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects (sub_self_zero c) (eqv_trans (neg_respects (zero_mul_eqv h))
    neg_zero_eqv)) (zero_add' _)

theorem sub1_alg (z h : Cx) :
    Eqv ((z + h) + -ofR (R.ofQ 1) + -(z + -ofR (R.ofQ 1)) + -(ofR (R.ofQ 1) * h))
      (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects (eqv_trans (add_respects (sh_alg z h (ofR (R.ofQ 1))) (eqv_refl _))
    (aba_alg _ _)) (eqv_refl _)) (eqv_trans (add_respects (eqv_symm (one_mul_eqv h))
      (eqv_refl _)) (sub_self_zero _))

theorem const_hasDerivOnD (D : Cx → Prop) (c : Cx) :
    HasDerivOnD D (fun _ _ => c) (fun _ _ => ofR (R.ofQ 0)) (fun _ => 0) :=
  fun k _ h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (const_alg c h)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

theorem sub1_hasDerivOnD (D : Cx → Prop) :
    HasDerivOnD D (fun z _ => z + -ofR (R.ofQ 1)) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub1_alg z h)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

theorem one_le_mq1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv norm_ofR_one) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem zero_le_mq0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem bd_add {a b : Cx} {A B : Nat} (ha : R.Le (norm a) (R.ofQ (mq A)))
    (hb : R.Le (norm b) (R.ofQ (mq B))) : R.Le (norm (a + b)) (R.ofQ (mq (A + B))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq A)) (.const (mq B))) (e2 := .const (mq (A + B))) fun v => by qr2)))

theorem bd_mul {a b : Cx} {A B : Nat} (ha : R.Le (norm a) (R.ofQ (mq A)))
    (hb : R.Le (norm b) (R.ofQ (mq B))) : R.Le (norm (a * b)) (R.ofQ (mq (A * B))) :=
  R.le_trans (norm_mul_le_of ha) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hb)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.const (mq B)))
      (e2 := .const (mq (A * B))) fun v => by qr2)))

theorem bd_neg {a : Cx} {A : Nat} (ha : R.Le (norm a) (R.ofQ (mq A))) :
    R.Le (norm (-a)) (R.ofQ (mq A)) :=
  R.le_of_eqv_of_le (norm_neg _) ha

theorem D8_one {m : Nat} {s : Cx} (h : D8 (ctr 1 0) m s) :
    R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_trans h (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))

section
variable {j S : Nat} {w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box 1 0 w s → EDom j S s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

/-- The numerator `η + (s−1)η'`. -/
abbrev pNum (s : Cx) : Cx := eT hw hbox s + (s + -ofR (R.ofQ 1)) * eTD hw hbox s

/-- The denominator `1 + (s−1)η`. -/
abbrev pDen (s : Cx) : Cx := ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw hbox s

include hDB in
theorem pNum_holo : ∃ ω, HasDerivOnD (D8 (ctr 1 0) m) (fun s _ => pNum hw hbox s)
    (fun s hs => eTD hw hbox s + (ofR (R.ofQ 1) * eTD hw hbox s + (s + -ofR (R.ofQ 1)) *
      Sdd (eT_uc hw hbox hDB) (fun s _ => eT_bd hw hbox s) s hs)) ω := by
  have h1 := hasDerivOnD_mono (D' := D8 (ctr 1 0) m) (fun z hz => D8_DB hz)
    (eT_hasDeriv hw hbox hDB)
  have h2 := mulD (sub1_hasDerivOnD (D8 (ctr 1 0) m)) (etaD_holo hw hbox hDB)
    (fun s hs => D8_one hs) (fun _ _ => one_le_mq1) (fun s _ => eTD_bd hw hbox s)
    (fun s hs => eSdd_bd hw hbox hDB s hs)
  have h3 := addD h1 h2
  exact ⟨_, h3⟩

include hDB in
theorem pDen_holo : ∃ ω, HasDerivOnD (D8 (ctr 1 0) m) (fun s _ => pDen hw hbox s)
    (fun s _ => ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eT hw hbox s + (s + -ofR (R.ofQ 1)) *
      eTD hw hbox s)) ω := by
  have h1 := hasDerivOnD_mono (D' := D8 (ctr 1 0) m) (fun z hz => D8_DB hz)
    (eT_hasDeriv hw hbox hDB)
  have h2 := mulD (sub1_hasDerivOnD (D8 (ctr 1 0) m)) h1
    (fun s hs => D8_one hs) (fun _ _ => one_le_mq1) (fun s _ => eT_bd hw hbox s)
    (fun s _ => eTD_bd hw hbox s)
  have h3 := addD (const_hasDerivOnD (D8 (ctr 1 0) m) (ofR (R.ofQ 1))) h2
  exact ⟨_, h3⟩

theorem pDenD_bd (s : Cx) (hs : D8 (ctr 1 0) m s) :
    R.Le (norm (ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eT hw hbox s + (s + -ofR (R.ofQ 1)) *
      eTD hw hbox s))) (R.ofQ (mq (0 + (1 * etaB j S + 1 * etaDB j S)))) :=
  bd_add zero_le_mq0 (bd_add (bd_mul one_le_mq1 (eT_bd hw hbox s))
    (bd_mul (D8_one hs) (eTD_bd hw hbox s)))

theorem pInv_bd {K : Nat} (s : Cx) (a : Apart0 (pDen hw hbox s)) (ha : a.k = K) :
    R.Le (norm (inv (pDen hw hbox s) a)) (R.ofQ (mq (2 * (K + 1)))) := by
  have hi := norm_inv_le (pDen hw hbox s) a
  rw [ha] at hi
  exact hi

theorem pInvD_bd {K : Nat} (s : Cx) (hs : D8 (ctr 1 0) m s) (a : Apart0 (pDen hw hbox s))
    (ha : a.k = K) :
    R.Le (norm (-((ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eT hw hbox s + (s + -ofR (R.ofQ 1)) *
      eTD hw hbox s)) * (inv (pDen hw hbox s) a * inv (pDen hw hbox s) a))))
      (R.ofQ (mq ((0 + (1 * etaB j S + 1 * etaDB j S)) * ((2 * (K + 1)) * (2 * (K + 1)))))) :=
  bd_neg (bd_mul (pDenD_bd hw hbox s hs) (bd_mul (pInv_bd hw hbox s a ha) (pInv_bd hw hbox s a ha)))

include hDB in
theorem pInv_holo {K : Nat} (ha : ∀ s, D8 (ctr 1 0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (pDen hw hbox s))) :
    ∃ ω, HasDerivOnD (D8 (ctr 1 0) m) (fun s hs => inv (pDen hw hbox s) ⟨K, ha s hs⟩)
      (fun s hs => -((ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eT hw hbox s + (s + -ofR (R.ofQ 1)) *
        eTD hw hbox s)) * (inv (pDen hw hbox s) ⟨K, ha s hs⟩ *
          inv (pDen hw hbox s) ⟨K, ha s hs⟩))) ω := by
  obtain ⟨_, hD⟩ := pDen_holo hw hbox hDB
  have h2 := invD (F := fun s _ => pDen hw hbox s) hD (fun s hs => pDenD_bd hw hbox s hs) ha
  exact ⟨_, h2⟩

theorem pNum_bd (s : Cx) (hs : D8 (ctr 1 0) m s) :
    R.Le (norm (pNum hw hbox s)) (R.ofQ (mq (etaB j S + 1 * etaDB j S))) :=
  bd_add (eT_bd hw hbox s) (bd_mul (D8_one hs) (eTD_bd hw hbox s))

include hDB in
theorem pNumD_bd (s : Cx) (hs : D8 (ctr 1 0) m s) :
    R.Le (norm (eTD hw hbox s + (ofR (R.ofQ 1) * eTD hw hbox s + (s + -ofR (R.ofQ 1)) *
      Sdd (eT_uc hw hbox hDB) (fun s _ => eT_bd hw hbox s) s hs)))
      (R.ofQ (mq (etaDB j S + (1 * etaDB j S + 1 * eBSdd j S m)))) :=
  bd_add (eTD_bd hw hbox s) (bd_add (bd_mul one_le_mq1 (eTD_bd hw hbox s))
    (bd_mul (D8_one hs) (eSdd_bd hw hbox hDB s hs)))

include hDB in
/-- **The `ψ`-form near `s = 1`**: `Q(s) = −(η + (s−1)η')/(1 + (s−1)η)` (which is
  `−ζ'/ζ − 1/(s−1)`) has a derivative on `‖s − 1‖ ≤ 1/(8m+8)`. -/
theorem psiPole_holo {K : Nat} (ha : ∀ s, D8 (ctr 1 0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (pDen hw hbox s))) :
    ∃ G ω, HasDerivOnD (D8 (ctr 1 0) m)
      (fun s hs => -(pNum hw hbox s * inv (pDen hw hbox s) ⟨K, ha s hs⟩)) G ω := by
  obtain ⟨_, hN⟩ := pNum_holo hw hbox hDB
  obtain ⟨_, hI⟩ := pInv_holo hw hbox hDB ha
  have hM := mulD hN hI (fun s hs => pNum_bd hw hbox s hs) (fun s hs => pNumD_bd hw hbox hDB s hs)
    (fun s hs => pInv_bd hw hbox s ⟨K, ha s hs⟩ rfl)
    (fun s hs => pInvD_bd hw hbox s hs ⟨K, ha s hs⟩ rfl)
  have hNg := negD hM
  exact ⟨_, _, hNg⟩

end

end Cx

end TDLean.Constructive
