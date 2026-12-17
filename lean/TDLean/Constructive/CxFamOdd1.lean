/-
  TDLean.Constructive.CxFamOdd1 -- **W1290: the archimedean term of odd Dirichlet characters (shift 3/4) in
  Weierstrass form at the right edge** (family track F1: family-averaged explicit-formula functionals).

  STATEMENTS ABOUT EXPLICIT-FORMULA FUNCTIONALS ON THE ARITHMETIC SIDE, NOT ABOUT ZEROS. RH and GRH are open; nothing
  here bears on them. An odd primitive character mod `q` has the Γ-factor `Γ((s+1)/2)`; in the variable `w = s/2` of the
  tower its digamma term is `ψ(w + ½)` where ζ (and even characters) have `ψ(w)` (`Cx.gwPsi`). For an admissible weight
  `A` (`Cx.AdmW`), at the right edge `rE t = 3/4 + it`:
  * `Cx.wsT3 t k = 1/(k+1) − 1/(rE t + k + ½)`, `Cx.ws3_eq` (`= (w − ½)(w + k + ½)⁻¹/(k+1)`), `Cx.ws3_bd4`, `Cx.ws3_loc`;
  * `Cx.gwsF3 A k t = adW A (rE t)·wsT3 t k`, line data `Cx.gwsF3_loc`, **`Cx.gws3_tpb`** (product bound, `12·C_H`);
  * **`Cx.gwPsi3 A`** `= Σ_k ∫ gwsF3 A k − γ·gwInt0 A`: the shift-3/4 digamma term in the Weierstrass form — the form in
    which `Cx.gwPsi_split` writes the shift-1/4 term `gwPsi`. Its identification with `∫ adW A (rE t)·ψ(rE t + ½) dt`
    is the classical sum/integral swap and is NOT re-proved here (it is the definition); the Davenport–Heilbronn closed
    form `Cx.dhArch` (same shift) is not linked.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilFourier
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `k + ½` as a rational. -/
abbrev khq (k : Nat) : Q := mq k + invSucc 1

theorem khq_nn (k : Nat) : Q.Le 0 (khq k) := Q.add_nonneg (ofInt_nonneg _) (invSucc_nonneg 1)

/-- The apartness witness of `rE t + k + ½`. -/
def wsA3 (t : R) (k : Nat) : Apart0 (rE t + ofR (R.ofQ (khq k))) :=
  apart_of_re (zs_shift (rE_strip t) (khq_nn k))

/-- **`1/(k+1) − 1/(w + k + ½)`**, `w = rE t`. -/
def wsT3 (t : R) (k : Nat) : Cx := ofR (R.ofQ (invSucc k)) + -inv (rE t + ofR (R.ofQ (khq k))) (wsA3 t k)

theorem ws3_eq (t : R) (k : Nat) : Eqv (wsT3 t k)
    ((rE t + -ofR (R.ofQ (invSucc 1))) * inv _ (wsA3 t k) * ofR (R.ofQ (invSucc k))) := by
  have hz := mul_inv _ (wsA3 t k)
  unfold wsT3
  generalize inv (rE t + ofR (R.ofQ (khq k))) (wsA3 t k) = I at hz ⊢
  refine eqv_trans (CE.eqv [I] (e1 := .add (.const (invSucc k)) (.neg (.var 0)))
    (e2 := .add (.mul (.const (invSucc k)) (.const 1)) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (eqv_symm hz)) (eqv_refl _)) ?_
  exact CE.eqv [rE t, I] (e1 := .add (.mul (.const (invSucc k)) (.mul (.add (.var 0) (.const (khq k))) (.var 1)))
      (.neg (.var 1)))
    (e2 := .mul (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 1)) (.const (invSucc k)))
    (fun v => by cering) (fun v => by cering)

theorem rE3_shift_re (t : R) (k : Nat) :
    R.Le (R.ofQ ⟨((3 * (k + 1) : Nat) : Int), 4, by decide⟩) (rE t + ofR (R.ofQ (khq k))).re := by
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  unfold Q.Le; simp only [add_num, add_den, invSucc, mq, ofInt]; push_cast; omega

theorem rE_subh_le (t : R) : R.Le (norm (rE t + -ofR (R.ofQ (invSucc 1)))) (R.ofQ 1 + R.abs t) := by
  show R.Le (R.abs (R.ofQ (invSucc 3 + invSucc 1) + -R.ofQ (invSucc 1)) + R.abs (t + -R.ofQ 0)) _
  refine R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1))
    (.neg (.const (invSucc 1)))) (e2 := .const (invSucc 3 + invSucc 1 + -invSucc 1)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
    (R.abs_ofQ_le (by decide))) (R.le_of_eqv (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) fun v => by simp only [RE.ev]; glq)))

theorem ws3_bd4 (t : R) (k : Nat) : R.Le (norm (wsT3 t k)) (R.ofQ (mq 4)) := by
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_ofQ_inv k)
    (R.le_of_eqv_of_le (norm_neg _) (inv_bd_re (wsA3 t k) k (rE3_shift_re t k)))) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le ?_)))
  unfold Q.Le; simp only [add_num, add_den, invSucc, mq, ofInt]
  apply le_of_sub_eq_nat (12 * k * k + 13 * k + 1); push_cast; iring

theorem ws3_loc (k : Nat) : LocUC (fun t => wsT3 t k) (fun _ m => 64 * (m + 1)) := fun A m x y _ _ hxy => by
  have e : Eqv (wsT3 x k + -wsT3 y k) (inv _ (wsA3 y k) + -inv _ (wsA3 x k)) := by
    unfold wsT3
    exact CE.eqv [inv _ (wsA3 x k), inv _ (wsA3 y k)]
      (e1 := .add (.add (.const (invSucc k)) (.neg (.var 0))) (.neg (.add (.const (invSucc k)) (.neg (.var 1)))))
      (e2 := .add (.var 1) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)
  have h1 := inv_lipW (wsA3 y k) (wsA3 x k) rfl rfl
  have e2 : Eqv ((rE x + ofR (R.ofQ (khq k))) + -(rE y + ofR (R.ofQ (khq k)))) (rE x + -rE y) :=
    CE.eqv [rE x, rE y] (e1 := .add (.add (.var 0) (.const (khq k))) (.neg (.add (.var 1) (.const (khq k)))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans h1 ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le (norm_respects e2)
    (R.le_trans (rE_sub_norm x y) hxy))) (R.le_trans (R.le_of_eqv (ofQ_mul_eqv _ _)) (R.ofQ_le ?_))
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; omega

/-- The term `(adW A)(rE t)·(1/(k+1) − 1/(rE t + k + ½))`. -/
abbrev gwsF3 (A : AdmW) (k : Nat) (t : R) : Cx := (adW A) (rE t) * wsT3 t k

def gwsF3_loc (A : AdmW) (k : Nat) : (ω : Nat → Nat → Nat) ×' LocUC ((gwsF3 A) k) ω :=
  ⟨_, locuc_mul (locuc_rE_ent (adWEnt A)) (ws3_loc k) (adW_rE_bd0 A) (fun t => ws3_bd4 t k)⟩

/-- **The product bound** for `LInt_tsum`. -/
theorem gws3_tpb (A : AdmW) : TPB (gwsF3 A) (12 * A.CH) 0 := by
  intro m n t hn
  have a := (gW_rE_bd3 A) hn
  have b := inv_bd_re (wsA3 t m) m (rE3_shift_re t m)
  have c := norm_ofQ_inv m
  have d := rE_subh_le t
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_trans (R.le_of_eqv (norm_respects (ws3_eq t m))) (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg (norm_mul_le _ _) (norm_nonneg _))))) ?_)
  have h1 : R.Eqv (norm ((adW A) (rE t)) * ((norm (rE t + -ofR (R.ofQ (invSucc 1))) * norm (inv _ (wsA3 t m))) *
      norm (ofR (R.ofQ (invSucc m)))))
      ((norm ((adW A) (rE t)) * norm (rE t + -ofR (R.ofQ (invSucc 1)))) * (norm (inv _ (wsA3 t m)) * norm (ofR (R.ofQ (invSucc m))))) :=
    RE.eqv [norm ((adW A) (rE t)), norm (rE t + -ofR (R.ofQ (invSucc 1))), norm (inv _ (wsA3 t m)), norm (ofR (R.ofQ (invSucc m)))]
      (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) fun v => by simp only [RE.ev]; glq
  have h2 := R.le_trans (R.mul_le_mul_left' (norm_nonneg _) d) a
  have h3 := rmul_le2 b c (R.ofQ_le (tq_nonneg_of (by show (0 : Int) ≤ 8; decide))) (norm_nonneg _)
  refine R.le_trans (R.le_of_eqv h1) (R.le_trans (rmul_le2 h2 h3 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_)
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.mul_respects (R.eqv_refl _) (inv_sq_rpow m)) (inv_sq_rpow n)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const _) (.mul (.const _) (.const _))) (e2 := .const _)
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv []
    (e1 := .const _) (e2 := .mul (.mul (.const _) (.const _)) (.const _)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)))
  generalize A.CH = c
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, mq, ofInt]
  apply le_of_sub_eq_nat (4 * c * (m + 1) * (m + 1) * (n + 1) * (n + 1)); push_cast; iring

/-- The `k`-th shift-3/4 Weierstrass integral `∫ gwsF3_k`. -/
abbrev gwA3 (A : AdmW) (k : Nat) : Cx := LInt ((gwsF3 A) k) ((gwsF3_loc A) k).2 (tdecay_m (gws3_tpb A) k)

/-- **The shift-3/4 digamma term** (Weierstrass form, Lean units like `gwPsi`):
`gwPsi3 A = Σ_k ∫ adW A (rE t)·(1/(k+1) − 1/(rE t + k + ½)) dt − γ·∫ adW A (rE t) dt`. -/
def gwPsi3 (A : AdmW) : Cx :=
  dLim (gwA3 A) (lint_dbound (fun k => ((gwsF3_loc A) k).2) (gws3_tpb A)) + -ofR eulerGamma.re * gwInt0 A

end Cx

end TDLean.Constructive
