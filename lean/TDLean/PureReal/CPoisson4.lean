/-
  TDLean.PureReal.CPoisson4 -- **H70: Poisson summation for the Gaussian, `F(0) = Σ_{n∈ℤ} e^{−πxn²} = A W`, with no axioms at
  all** (the parts of `TDLean.Constructive.CxPoisson4` the RH chain uses), `A = ∫_ℝ e^{−πxu²}`, `W = Σ_{m∈ℤ} e^{−πm²/x}`.

  Fejér at `0` for the periodization `F` (with `F(1) = F(0)`, `C.gPer_per`), `∫₀¹ F K_M = S_M A`, and `S_M = M W + O(1)`:
  **`C.poisson`**.

  Guards: `TDLean/Audit/PureRealWave110.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPoisson3

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def gper_algL : CE := (.add (.var 0) (.add (.var 1) (.var 2)))
def gper_algR : CE := (.add (.add (.var 1) (.var 0)) (.var 2))

theorem gper_alg (X g0 Y : C) : Eqv (X + (g0 + Y)) ((g0 + X) + Y) := by
  have e : Eqv (gper_algL.toC [X, g0, Y]) (gper_algR.toC [X, g0, Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pois_algL : CE := (.mul (.var 4) (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))))
def pois_algR : CE := (.add (.neg (.add (.mul (.var 3) (.var 1)) (.neg (.mul (.var 4) (.var 0))))) (.mul (.add (.var 3) (.neg (.mul (.var 4) (.var 2)))) (.var 1)))

theorem pois_alg (F0 A W S Mr : C) : Eqv (Mr * (F0 + (-((A * W))))) ((-(((S * A) + (-((Mr * F0)))))) + ((S + (-((Mr * W)))) * A)) := by
  have e : Eqv (pois_algL.toC [F0, A, W, S, Mr]) (pois_algR.toC [F0, A, W, S, Mr]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


section
variable (p' q : Nat)

theorem gG_abs_ge (n : Nat) : R.Le (R.ofQ (qn n)) (R.abs (R.ofQ (qn n))) := R.le_abs_self' _
theorem gG_abs_ge' (n : Nat) : R.Le (R.ofQ (qn n)) (R.abs (-R.ofQ (qn n))) := R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv _)))
theorem gG_abs_ge1 (n : Nat) : R.Le (R.ofQ (qn n)) (R.abs (R.ofQ (qn (n + 1)))) :=
  R.le_trans (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_succ n)))) (R.le_abs_self' _)
theorem gG_abs_ge1' (n : Nat) : R.Le (R.ofQ (qn n)) (R.abs (-R.ofQ (qn (n + 1)))) := R.le_trans (gG_abs_ge1 n) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv _)))

theorem dbA : DBound (fun n => gG p' q (R.ofQ (qn n))) (gHK (4 * (p' + 1)) 0 q) 0 := fun n => gG_tdecay p' q n _ (gG_abs_ge n)
theorem dbB : DBound (fun n => gG p' q (-R.ofQ (qn n))) (gHK (4 * (p' + 1)) 0 q) 0 := fun n => gG_tdecay p' q n _ (gG_abs_ge' n)
theorem dbA1 : DBound (fun n => gG p' q (R.ofQ (qn (n + 1)))) (gHK (4 * (p' + 1)) 0 q) 0 := fun n => gG_tdecay p' q n _ (gG_abs_ge1 n)
theorem dbB1 : DBound (fun n => gG p' q (-R.ofQ (qn (n + 1)))) (gHK (4 * (p' + 1)) 0 q) 0 := fun n => gG_tdecay p' q n _ (gG_abs_ge1' n)

theorem gPer_zero : Eqv (gPer p' q (R.ofQ 0)) (dLim _ (dbA p' q) + dLim _ (dbB1 p' q)) := by
  have c0 := clamp_self (show Q.Le 0 0 from Q.le_refl _) (show Q.Le (0 : Q) 1 by decide)
  exact eqv_trans (dLim_congr _ (DBound_add (dbA p' q) (dbB1 p' q)) fun n => add_respects
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c0) (add_zero_r _), R.eqv_refl _⟩)
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c0) (add_zero_r _), R.eqv_refl _⟩)) (dLim_add _ _ _)

theorem gPer_one : Eqv (gPer p' q (R.ofQ 1)) (dLim _ (dbA1 p' q) + dLim _ (dbB p' q)) := by
  have c1 := clamp_self (show Q.Le 0 1 by decide) (show Q.Le (1 : Q) 1 from Q.le_refl _)
  exact eqv_trans (dLim_congr _ (DBound_add (dbA1 p' q) (dbB p' q)) fun n => add_respects
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c1) (R.eqv_symm (qn_succ_eqvR n)), R.eqv_refl _⟩)
    (gF_respects _ ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) c1) (negmq_succ_eqv n), R.eqv_refl _⟩)) (dLim_add _ _ _)

/-- **The periodization is periodic**: `F(1) = F(0)`. -/
theorem gPer_per : Eqv (gPer p' q (R.ofQ 1)) (gPer p' q (R.ofQ 0)) := by
  refine eqv_trans (gPer_one p' q) (eqv_trans ?_ (eqv_symm (gPer_zero p' q)))
  have sA := dLim_succ (dbA p' q) (dbA1 p' q)
  have sB := dLim_succ (dbB p' q) (dbB1 p' q)
  have e0 : Eqv (gG p' q (-R.ofQ (qn 0))) (gG p' q (R.ofQ (qn 0))) := gG_even p' q _
  exact eqv_trans (add_respects (eqv_refl _) sB) (eqv_trans (add_respects (eqv_refl _) (add_respects e0 (eqv_refl _)))
    (eqv_trans (gper_alg _ _ _) (add_respects (eqv_symm sA) (eqv_refl _))))

end

theorem qmul_nat (a b : Nat) : R.Eqv (R.ofQ (qn a) * R.ofQ (qn b)) (R.ofQ (qn (a * b))) :=
  R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring))

theorem pois_bound {z : C} {Cf Y M' k : Nat} (hMe : (2 * Cf + Y + 1) * (k + 1) = M' + 1)
    (hz : R.Le (n1 (ofR (R.ofQ (qn (M' + 1))) * z)) (R.ofQ (qn 2) * (R.ofQ (invSucc k) * R.ofQ (qn (M' + 1)) + R.ofQ (qn Cf)) + R.ofQ (qn Y))) :
    R.Le (n1 z) (R.ofQ 0 + R.ofQ (qn 3 * invSucc k)) := by
  have qf : Q.Le (qn (2 * Cf + Y)) (qn (M' + 1) * invSucc k) :=
    Q.le_trans (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _))) (Q.le_of_eqv' (by rw [← hMe]; generalize 2 * Cf + Y = a; pring))
  have hzM : R.Le (R.ofQ (qn (M' + 1)) * n1 z) (R.ofQ (qn (M' + 1)) * R.ofQ (qn 3 * invSucc k)) := by
    refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))) (R.eqv_refl _))))
      (R.le_trans hz ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.mul (.const (qn 2)) (.add (.mul (.const (invSucc k)) (.const (qn (M' + 1)))) (.const (qn Cf)))) (.const (qn Y)))
      (e2 := .add (.mul (.const (qn 2)) (.mul (.const (invSucc k)) (.const (qn (M' + 1))))) (.const (qn (2 * Cf + Y)))) fun _ => by
        show Q.Eqv (qn 2 * (invSucc k * qn (M' + 1) + qn Cf) + qn Y) (qn 2 * (invSucc k * qn (M' + 1)) + qn (2 * Cf + Y))
        generalize invSucc k = i; generalize qn (M' + 1) = m; pring))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le qf)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.mul (.const (qn 2)) (.mul (.const (invSucc k)) (.const (qn (M' + 1))))) (.const (qn (M' + 1) * invSucc k)))
        (e2 := .mul (.const (qn (M' + 1))) (.const (qn 3 * invSucc k))) fun _ => by
          show Q.Eqv (qn 2 * (invSucc k * qn (M' + 1)) + qn (M' + 1) * invSucc k) (qn (M' + 1) * (qn 3 * invSucc k))
          generalize invSucc k = i; generalize qn (M' + 1) = m; pring)))
  have e1 : Q.Eqv (invSucc M' * qn (M' + 1)) 1 := by pring
  have cancel : ∀ X : R, R.Eqv (R.ofQ (invSucc M') * (R.ofQ (qn (M' + 1)) * X)) X := fun X =>
    R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv e1)) (R.eqv_refl X)) (R.one_mulR X))
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (cancel _))) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hzM)
    (R.le_trans (R.le_of_eqv (cancel _)) (R.le_of_eqv (R.eqv_symm (zero_add_r _)))))

theorem pois_idx (a k : Nat) : (a + 1) * (k + 1) = ((a + 1) * k + a) + 1 := by nring

section
variable (p' q : Nat)

/-- **Poisson summation for the Gaussian**: `Σ_{n∈ℤ} e^{−πxn²} = A Σ_{m∈ℤ} e^{−πm²/x}`. -/
theorem poisson : Eqv (gPer p' q (R.ofQ 0)) (gA p' q * gWW p' q) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 3) fun k => ?_)
  have hMe := pois_idx (2 * fejC ((gKK p' q) * (0 + 2) + 2) (gPerω p' q k + 1) + 4 * gKc p' * cxM (gA p' q)) k
  generalize (2 * fejC ((gKK p' q) * (0 + 2) + 2) (gPerω p' q k + 1) + 4 * gKc p' * cxM (gA p' q) + 1) * k +
    (2 * fejC ((gKK p' q) * (0 + 2) + 2) (gPerω p' q k + 1) + 4 * gKc p' * cxM (gA p' q)) = M' at hMe
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (gPer p' q t)) (R.ofQ (qn ((gKK p' q) * (0 + 2) + 2))) := fun t _ => gPer_bd p' q t
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (FS (M' + 1) t * FSc (M' + 1) t)) (R.ofQ (qn ((M' + 1) * 2 * ((M' + 1) * 2)))) :=
    fun t _ => bd_mul (FS_bd (M' + 1) t) (FSc_bd (M' + 1) t)
  have hG := uc_mul (B1 := (gKK p' q) * (0 + 2) + 2) (B2 := (M' + 1) * 2 * ((M' + 1) * 2)) (gPer_uc p' q) (FK_uc (M' + 1)) b1 b2
  have fj := fejer (gPer_uc p' q) (fun t _ => gPer_bd p' q t) (gPer_per p' q) k (M' + 1) hG
  have ik := int_FKF p' q (M' + 1) hG
  have sc := gS_close' p' q (M' + 1)
  have hz : R.Le (n1 (ofR (R.ofQ (qn (M' + 1))) * (gPer p' q (R.ofQ 0) + -(gA p' q * gWW p' q))))
      (R.ofQ (qn 2) * (R.ofQ (invSucc k) * R.ofQ (qn (M' + 1)) + R.ofQ (qn (fejC ((gKK p' q) * (0 + 2) + 2) (gPerω p' q k + 1)))) +
        R.ofQ (qn (4 * gKc p' * cxM (gA p' q)))) :=
    R.le_of_eqv_of_le (n1_respects (pois_alg _ _ _ (gS p' q (M' + 1)) _)) (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (n1_neg _) (R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm ik) (eqv_refl _))) fj))
      (R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 sc (n1_le_cxM _) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (qmul_nat _ _))))))
  exact pois_bound hMe hz

end

end C

end TDLean.PureReal
