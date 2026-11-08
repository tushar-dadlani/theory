/-
  TDLean.PureReal.CArgRatio308 -- **H179: the logarithm chain, with no axioms at all** (the parts of
  `TDLean.Constructive.CxArgRatio` the height-308 chain uses): if `∫ₐˢ g − (L(s) − L(a)) ∈ 2πiℤ` at every rational
  `s` and `L` moves by at most `1/2` over steps of `1/(W₀+1)`, then `∫ₐᵇ g = L(b) − L(a)` (`C.log_chain`), by the
  integer chain of `CArgSeg308` on a partition fine enough for both `g` and `L`; and the exponential identity behind a
  ratio of two paths, `exp(I₁ − I₂ − (L_s − L_a)) = 1` (`C.exp_ratio_one`), with right cancellation of an apart factor
  (`C.cancel_right`).

  Guards: `TDLean/Audit/PureRealWave219.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArgSeg308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem lc_re1 (C : Nat) : Q.Eqv (qn C * 0 + qn C * 0) 0 := by pring

/-- **The logarithm chain**: integrality at every rational point and small steps give `∫ₐᵇ g = L(b) − L(a)`. -/
theorem log_chain {g : R → C} {M : Nat} {ωg : Nat → Nat} (hgu : UCI g M ωg)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {Cg : Nat}
    (hgC : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (n1 (g y)) (R.ofQ (qn Cg)))
    {a b : Q} (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    (L : (s : Q) → Q.Le a s → Q.Le s b → C)
    (hLe : ∀ s t h1 h2 h3 h4, Q.Eqv s t → Eqv (L s h1 h2) (L t h3 h4))
    {W0 : Nat} (hL : ∀ s t h1 h2 h3 h4, Q.Le (Q.abs (t + -s)) (invSucc W0) →
      R.Le (n1 (L t h3 h4 + -L s h1 h2)) (R.ofQ (invSucc 1)))
    (hexp : ∀ s (h1 : Q.Lt a s) (h2 : Q.Le s b) (hs : Q.Le (Q.abs s) (qn M)), ∃ n : Z,
      Eqv (intI g hgu ha hs + -(L s (Q.le_of_lt h1) h2 + -L a (Q.le_refl a) (Q.le_of_lt hab)))
        (c2pi * ofR (R.ofQ (Q.ofZ n)))) :
    Eqv (intI g hgu ha hb) (L b (Q.le_of_lt hab) (Q.le_refl b) + -L a (Q.le_refl a) (Q.le_of_lt hab)) := by
  have hab' := Q.le_of_lt hab
  obtain ⟨W, hW⟩ : ∃ W, W = W0 + (8 * Cg + 3) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * M * (W + 1) := ⟨_, rfl⟩
  have hΔ : Q.Le (pΔ a b N) (invSucc W) := by rw [hN]; exact pΔ_le_W hab' ha hb W
  have hW8 : 8 * Cg + 3 ≤ W := hW ▸ Nat.le_add_left _ _
  have hW0 : W0 ≤ W := hW ▸ Nat.le_add_right _ _
  have hC0 : Q.Le 0 (qn Cg) := Q.ofNat_nonneg _
  have h0 : Eqv (intI g hgu ha (pt_abs hab' ha hb N 0) + -(L _ (pt_ge hab' N 0) (pt_le hab' N 0) +
      -L a (Q.le_refl a) hab')) (ofR (R.ofQ 0)) := by
    have hI := intI_bound hgu ha (pt_abs hab' ha hb N 0) hC0 hgC
    have hI0 : Eqv (intI g hgu ha (pt_abs hab' ha hb N 0)) (ofR (R.ofQ 0)) :=
      eqv_zero_of_n1 (R.le_trans hI (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.add_respects
        (Q.mul_respects (Q.eqv_refl' _) (abs_pt_zero a b N)) (Q.mul_respects (Q.eqv_refl' _) (abs_pt_zero a b N))))
        (RE.eqv [] (e1 := .const (qn Cg * 0 + qn Cg * 0)) (e2 := .const 0) fun _ => lc_re1 Cg))))
    have hLe0 := hLe _ _ (pt_ge hab' N 0) (pt_le hab' N 0) (Q.le_refl a) hab' (pt_zero a b N)
    exact eqv_trans (add_respects hI0 (neg_respects (eqv_trans (add_respects hLe0 (eqv_refl _)) (sub_self_zero _))))
      (sub_self_zero _)
  have hint : ∀ k, k ≤ N → ∃ n : Z, Eqv (intI g hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -(L _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1)) + -L a (Q.le_refl a) hab'))
      (c2pi * ofR (R.ofQ (Q.ofZ n))) := fun k hk =>
    hexp _ (Q.lt_of_le_of_lt (pt_ge hab' N k) (pt_lt hab hk)) (pt_le hab' N (k + 1)) (pt_abs hab' ha hb N (k + 1))
  have hLk : ∀ k, k ≤ N → R.Le (n1 (L _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1)) +
      -L _ (pt_ge hab' N k) (pt_le hab' N k))) (R.ofQ (invSucc 1)) := fun k hk =>
    hL _ _ _ _ _ _ (Q.le_of_eqv_of_le (Q.eqv_symm' (abs_pt_step hab' hk)) (Q.le_trans hΔ (Q.invSucc_anti hW0)))
  have hI : ∀ k, k ≤ N → R.Le (n1 (intI g hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -intI g hgu ha (pt_abs hab' ha hb N k))) (R.ofQ (invSucc 3 + invSucc 3)) := fun k hk => by
    match k, hk with
    | 0, _ =>
      have b1 := intI_bound hgu ha (pt_abs hab' ha hb N 1) hC0 hgC
      have b0 := intI_bound hgu ha (pt_abs hab' ha hb N 0) hC0 hgC
      have q1 := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm' (abs_pt_one hab' N)) hΔ) hW8
      have q0 := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm' (abs_pt_zero a b N)) (Q.invSucc_nonneg W)) hW8
      exact R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans b1 (R.ofQ_le q1))
        (R.le_trans (R.le_of_eqv (n1_neg _)) (R.le_trans b0 (R.ofQ_le q0)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 3 + invSucc 3))
            fun _ => Q.eqv_refl' _)))
    | k' + 1, hk =>
      have h0k : Q.Lt a (ptk a b N (k' + 1)) := Q.lt_of_le_of_lt (pt_ge hab' N k') (pt_lt hab (Nat.le_of_succ_le hk))
      have sp := intI_split hgu (fun h => hge _ _ h) ha (pt_abs hab' ha hb N (k' + 1)) (pt_abs hab' ha hb N (k' + 2))
        h0k (pt_lt hab hk)
      have bJ := intI_bound hgu (pt_abs hab' ha hb N (k' + 1)) (pt_abs hab' ha hb N (k' + 2)) hC0 hgC
      have qJ := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm' (abs_pt_step hab' hk)) hΔ) hW8
      exact R.le_trans (R.le_of_eqv (n1_respects (eqv_trans (add_respects sp (eqv_refl _)) (add_sub_cancel_left _ _))))
        (R.le_trans bJ (R.le_trans (R.ofQ_le qJ) (R.ofQ_le (Q.le_add_of_nonneg_right (Q.invSucc_nonneg 3)))))
  have hstep : ∀ k, k ≤ N → R.Le (n1 ((intI g hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -(L _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1)) + -L a (Q.le_refl a) hab')) +
      -(intI g hgu ha (pt_abs hab' ha hb N k) + -(L _ (pt_ge hab' N k) (pt_le hab' N k) +
        -L a (Q.le_refl a) hab')))) (R.ofQ 1) := fun k hk =>
    R.le_trans (R.le_of_eqv (n1_respects (zl3 _ _ _ _ _))) (R.le_trans (n1_add_le _ _) (R.le_trans
      (R.add_le_add (hI k hk) (R.le_trans (R.le_of_eqv (n1_neg _)) (hLk k hk))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 3 + invSucc 3)) (.const (invSucc 1)))
        (e2 := .const ((invSucc 3 + invSucc 3) + invSucc 1)) fun _ => Q.eqv_refl' _)) (R.ofQ_le q_quarter))))
  have hZ := int_chain (Zf := fun k => intI g hgu ha (pt_abs hab' ha hb N k) +
    -(L _ (pt_ge hab' N k) (pt_le hab' N k) + -L a (Q.le_refl a) hab')) h0 hint hstep (N + 1) (Nat.le_refl _)
  have eI := intI_endpoints hgu hgu hge (Q.eqv_refl' a) (pt_last a b N) ha (pt_abs hab' ha hb N (N + 1)) ha hb
  have eL := hLe _ _ (pt_ge hab' N (N + 1)) (pt_le hab' N (N + 1)) hab' (Q.le_refl b) (pt_last a b N)
  exact eqv_trans (eqv_symm eI) (eqv_trans (fadd_sub_cancel'' _ _) (eqv_trans (add_respects hZ (eqv_refl _))
    (eqv_trans (pi1 _) (add_respects eL (eqv_refl _)))))

def ar1L : CE := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3))))) (.var 2)
def ar1R : CE := .add (.var 0) (.add (.neg (.var 1)) (.var 3))

theorem ar1 (I1 I2 Ls La : C) : Eqv ((I1 + -I2 + -(Ls + -La)) + Ls) (I1 + (-I2 + La)) := by
  have e : Eqv (ar1L.toC [I1, I2, Ls, La]) (ar1R.toC [I1, I2, Ls, La]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ar2L : CE := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)
def ar2R : CE := .mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3)))

theorem ar2 (E1 En EL g : C) : Eqv ((E1 * (En * EL)) * g) (E1 * (EL * (En * g))) := by
  have e : Eqv (ar2L.toC [E1, En, EL, g]) (ar2R.toC [E1, En, EL, g]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ar3L : CE := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)
def ar3R : CE := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))

theorem ar3 (u g i h : C) : Eqv ((u * (g * i)) * h) ((u * g) * (i * h)) := by
  have e : Eqv (ar3L.toC [u, g, i, h]) (ar3R.toC [u, g, i, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem ar4 (A P I : C) : Eqv ((A * P) * I) (A * (P * I)) := mul_assoc A P I

theorem cancel_right {A B P : C} (ap : Apart0 P) (h : Eqv (A * P) (B * P)) : Eqv A B :=
  eqv_trans (eqv_symm (mul_one_eqv A)) (eqv_trans (mul_respects (eqv_refl A) (eqv_symm (mul_invA P ap)))
    (eqv_trans (eqv_symm (ar4 _ _ _)) (eqv_trans (mul_respects h (eqv_refl _)) (eqv_trans (ar4 _ _ _)
      (eqv_trans (mul_respects (eqv_refl B) (mul_invA P ap)) (mul_one_eqv B))))))

/-- `exp(I₁ − I₂ − (L_s − L_a)) = 1` from the two path identities and `e^L = u γ₁/γ₂`. -/
theorem exp_ratio_one {I1 I2 Ls La u g1a g1s g2a g2s iS iA : C} (hA : Eqv (cexp I1 * g1a) g1s)
    (hB : Eqv (cexp I2 * g2a) g2s) (eS : Eqv (cexp Ls) (u * (g1s * iS))) (eA : Eqv (cexp La) (u * (g1a * iA)))
    (hiS : Eqv (iS * g2s) (ofR (R.ofQ 1))) (hiA : Eqv (iA * g2a) (ofR (R.ofQ 1)))
    (apS : Apart0 g2s) (apL : Apart0 (cexp Ls)) : Eqv (cexp (I1 + -I2 + -(Ls + -La))) (ofR (R.ofQ 1)) := by
  have k1 : Eqv (cexp (I1 + -I2 + -(Ls + -La)) * cexp Ls) (cexp I1 * (cexp (-I2) * cexp La)) :=
    eqv_trans (eqv_symm (cexp_add _ _)) (eqv_trans (cexp_respects (ar1 _ _ _ _))
      (eqv_trans (cexp_add _ _) (mul_respects (eqv_refl _) (cexp_add _ _))))
  have k2 : Eqv (cexp (-I2) * g2s) g2a := eqv_trans (mul_respects (eqv_refl _) (eqv_symm hB)) (expneg_cancel I2 g2a)
  have k3 : Eqv ((cexp (I1 + -I2 + -(Ls + -La)) * cexp Ls) * g2s) (u * g1s) :=
    eqv_trans (mul_respects k1 (eqv_refl _)) (eqv_trans (ar2 _ _ _ _) (eqv_trans (mul_respects (eqv_refl _)
      (mul_respects eA k2)) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ar3 _ _ _ _)
        (eqv_trans (mul_respects (eqv_refl _) hiA) (mul_one_eqv _)))) (eqv_trans (zl2 _ _ _)
          (mul_respects (eqv_refl _) hA)))))
  have k4 : Eqv (cexp Ls * g2s) (u * g1s) :=
    eqv_trans (mul_respects eS (eqv_refl _)) (eqv_trans (ar3 _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) hiS)
      (mul_one_eqv _)))
  exact cancel_apart apL (cancel_right apS (eqv_trans k3 (eqv_symm k4)))

end C

end TDLean.PureReal
