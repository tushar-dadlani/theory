/-
  TDLean.Constructive.CxPsiTerm -- **W891 (terms): `1/(k+1) − 1/(w+k)` at the right edge `w = rE t = 3/4 + it`**.

  Kept free of the digamma modules (which bring `Cx.pF` from CxPsiODE) so that it can be imported next to
  CxWeilPsi.
  * `Cx.wsT t k = 1/(k+1) − 1/(w+k)`, `Cx.ws_eq`: `= (w − 1)·(w+k)⁻¹/(k+1)`;
  * `Cx.inv_bd_re`: `‖z⁻¹‖ ≤ 8/(3(c+1))` when `Re z ≥ 3(c+1)/4`;
  * **`Cx.ws_db`**: `‖wsT t k‖ ≤ 3(B+1)/(k+1)²` (`B = cxM (rE t)`), a `DBound` with `j = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEulerEnc
import TDLean.Constructive.CxWeilPrime
import TDLean.Constructive.CxCE
import TDLean.Constructive.CxStirR
import TDLean.Constructive.CxRDeriv
import TDLean.Constructive.CxDigammaRec
import TDLean.Constructive.CxPNT
import TDLean.Constructive.CxGamma
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `‖z⁻¹‖ ≤ 8/(3(c+1))` when `Re z ≥ 3(c+1)/4`. -/
theorem inv_bd_re {z : Cx} (a : Apart0 z) (c : Nat)
    (hc : R.Le (R.ofQ ⟨((3 * (c + 1) : Nat) : Int), 4, by decide⟩) z.re) :
    R.Le (norm (inv z a)) (R.ofQ ⟨8, 3 * (c + 1), by omega⟩) := by
  have h1 : R.Le (R.ofQ ⟨((3 * (c + 1) : Nat) : Int), 4, by decide⟩ * norm (inv z a)) (R.ofQ (mq 2)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.le_trans hc (re_le_norm z)) (norm_nonneg _)) (norm_mul_norm_inv z a)
  have h2 := R.mul_le_mul_left' (R.ofQ_le (tq_nonneg_of (by show (0 : Int) ≤ 4; decide) :
    Q.Le 0 (⟨4, 3 * (c + 1), by omega⟩ : Q))) h1
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (inv z a)] (e1 := .var 0)
    (e2 := .mul (.const ⟨4, 3 * (c + 1), by omega⟩) (.mul (.const ⟨((3 * (c + 1) : Nat) : Int), 4, by decide⟩) (.var 0)))
    fun v => by simp only [RE.ev]; glq)) (R.le_trans h2 (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const ⟨4, 3 * (c + 1), by omega⟩) (.const (mq 2))) (e2 := .const ⟨8, 3 * (c + 1), by omega⟩)
    fun v => by simp only [RE.ev]; glq)))

theorem rE_strip (t : R) : ZStrip 3 (rE t) := R.ofQ_le (by decide)

/-- The apartness witness of `rE t + k`. -/
def wsA (t : R) (k : Nat) : Apart0 (rE t + ofR (R.ofQ (mq k))) :=
  apart_of_re (zs_shift (rE_strip t) (ofInt_nonneg k))

/-- **`1/(k+1) − 1/(w+k)`**, `w = rE t`. -/
def wsT (t : R) (k : Nat) : Cx := ofR (R.ofQ (invSucc k)) + -inv (rE t + ofR (R.ofQ (mq k))) (wsA t k)

theorem ws_eq (t : R) (k : Nat) : Eqv (wsT t k)
    ((rE t + -ofR (R.ofQ 1)) * inv _ (wsA t k) * ofR (R.ofQ (invSucc k))) := by
  have hz := mul_inv _ (wsA t k)
  unfold wsT
  generalize inv (rE t + ofR (R.ofQ (mq k))) (wsA t k) = I at hz ⊢
  refine eqv_trans (CE.eqv [I] (e1 := .add (.const (invSucc k)) (.neg (.var 0)))
    (e2 := .add (.mul (.const (invSucc k)) (.const 1)) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (eqv_symm hz)) (eqv_refl _)) ?_
  exact CE.eqv [rE t, I] (e1 := .add (.mul (.const (invSucc k)) (.mul (.add (.var 0) (.const (mq k))) (.var 1)))
      (.neg (.var 1)))
    (e2 := .mul (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)) (.const (invSucc k)))
    (fun v => by cering) (fun v => by cering)

theorem rE_sub_one (t : R) : R.Le (norm (rE t + -ofR (R.ofQ 1))) (R.ofQ (mq (cxM (rE t) + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_le_cxM _)
    (R.le_of_eqv_of_le (norm_neg _) norm_one_le)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq (cxM (rE t)))) (.const (mq 1))) (e2 := .const (mq (cxM (rE t) + 1)))
      fun v => by simp only [RE.ev]; glq)))

theorem rE_shift_re (t : R) (k : Nat) :
    R.Le (R.ofQ ⟨((3 * (k + 1) : Nat) : Int), 4, by decide⟩) (rE t + ofR (R.ofQ (mq k))).re := by
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  unfold Q.Le; simp only [add_num, add_den, invSucc, mq, ofInt]; push_cast; omega

theorem norm_ofQ_inv (k : Nat) : R.Le (norm (ofR (R.ofQ (invSucc k)))) (R.ofQ (invSucc k)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg k))))

/-- **`‖wsT t k‖ ≤ 3(B+1)/(k+1)²`**. -/
theorem ws_db (t : R) : DBound (wsT t) (3 * (cxM (rE t) + 1)) 0 := fun k => by
  have a := rE_sub_one t
  have b := inv_bd_re (wsA t k) k (rE_shift_re t k)
  have c := norm_ofQ_inv k
  refine R.le_trans (R.le_of_eqv (norm_respects (ws_eq t k))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg (norm_mul_le _ _) (norm_nonneg _)) ?_))
  refine R.le_trans (rmul_le2 (rmul_le2 a b (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) c
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (tq_nonneg_of (by show (0 : Int) ≤ 8; decide)))) (norm_nonneg _)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (cxM (rE t) + 1)))
    (.const ⟨8, 3 * (k + 1), by omega⟩)) (.const (invSucc k)))
    (e2 := .const ⟨((8 * (cxM (rE t) + 1) : Nat) : Int), 3 * (k + 1) * (k + 1), Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos k)) (Nat.succ_pos k)⟩)
    fun v => by simp only [RE.ev]; glq)) ?_
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_trans (RE.eqv []
    (e1 := .const ⟨((3 * (cxM (rE t) + 1) : Nat) : Int), (k + 1) * (k + 1), Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)⟩)
    (e2 := .mul (.const (mq (3 * (cxM (rE t) + 1)))) (.const (invSucc k * invSucc k)))
    fun v => by simp only [RE.ev]; glq) (R.mul_respects (R.eqv_refl _) (inv_sq_rpow k))))
  unfold Q.Le
  show ((8 * (cxM (rE t) + 1) : Nat) : Int) * (((k + 1) * (k + 1) : Nat) : Int) ≤
    ((3 * (cxM (rE t) + 1) : Nat) : Int) * ((3 * (k + 1) * (k + 1) : Nat) : Int)
  apply le_of_sub_eq_nat ((cxM (rE t) + 1) * (k + 1) * (k + 1)); push_cast; iring

end Cx

end TDLean.Constructive
