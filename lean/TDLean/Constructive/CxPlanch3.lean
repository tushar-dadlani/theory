/-
  TDLean.Constructive.CxPlanch3 -- **P1c (Selberg): the Gaussian-weighted mean square of a trigonometric sum**.

  For `TS(t) = Σ_{k≤J} a_k e^{itx_k/2}`: `|TS|² = Σ_k Σ_l a_k ā_l e^{it(x_k−x_l)/2}` (`TSh_sq`), so
  `∫ e^{−t²/(E+1)}|TS(t)|² dt = Σ_k Σ_l a_k ā_l G(x_k − x_l)` with `G(x) = ∫ e^{−t²/(E+1)}e^{itx/2} dt` (`gmvt_eq`), and if
  `|G(x_k − x_l)| ≤ g_{kl}` with row and column sums `≤ R₀` then **`|∫ e^{−t²/(E+1)}|TS|²| ≤ R₀ Σ_k |a_k|²`** (`gmvt_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem phH_add (t x y : R) : Eqv (phH t x * phH t y) (phH t (x + y)) := by
  refine eqv_trans (eqv_symm (exp_add _ _)) (exp_respects ?_)
  exact ⟨RE.eqv [(cHt t).re, (cHt t).im, x, y]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul (.var 0) (.var 3))
        (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.var 1) (.const 0)))) fun _ => by simp only [RE.ev]; qeq,
    RE.eqv [(cHt t).re, (cHt t).im, x, y]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.var 3)))) fun _ => by simp only [RE.ev]; qeq⟩

/-- `TS(t) = Σ_{k ≤ J} a_k e^{itx_k/2}`. -/
abbrev TSh (a : Nat → Cx) (x : Nat → R) (J : Nat) (t : R) : Cx := dsum (fun k => a k * phH t (x k)) J

/-- **`|TS|² = Σ_k Σ_l a_k ā_l e^{it(x_k − x_l)/2}`.** -/
theorem TSh_sq (a : Nat → Cx) (x : Nat → R) (J : Nat) (t : R) :
    Eqv (TSh a x J t * conj (TSh a x J t)) (dsum (fun k => dsum (fun l => (a k * conj (a l)) * phH t (x k + -x l)) J) J) := by
  refine eqv_trans (mul_respects (eqv_refl _) (conj_dsum _ J)) (eqv_trans (dsum_prod _ _ J J) ?_)
  refine dsum_congr_le J fun k _ => dsum_congr_le J fun l _ => ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (conj_mul' _ _) (mul_respects (eqv_refl _) (eqv_symm (phH_neg _ _))))) ?_
  exact eqv_trans (mul4E _ _ _ _) (mul_respects (eqv_refl _) (phH_add _ _ _))

/-- The explicit modulus of `u ↦ e^{−u²/(E+1)}e^{iux/2}` for `|x| ≤ X`. -/
abbrev ωGP (X : Nat) : Nat → Nat → Nat :=
  fun A k => gLip 1 (A + 0) * (2 * (2 * k + 1 + 1) + 1) + ωph (A + X) (2 * (2 * k + 1 + 1))

theorem gPh_loc (E : Nat) (x : R) {X : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq X))) : LocUC (gPh E x) (ωGP X) := by
  have hz0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))
  have h := locuc_mul (gHr_locuc (invE_norm E) hz0) (phx_locuc x hx) (fun u => gEa_norm (R.ofQ_le (invSucc_nonneg _)) u)
    (fun u => phH_norm u x)
  exact h

section GMVT
variable (E : Nat) (a : Nat → Cx) (x : Nat → R) (J : Nat) {Xb : Nat}
  (hx : ∀ k l, R.Le (R.abs (x k + -x l)) (R.ofQ (mq Xb)))

/-- The weighted pair term `a_k ā_l e^{−t²/(E+1)}e^{it(x_k − x_l)/2}`. -/
abbrev gpair (k l : Nat) (t : R) : Cx := (a k * conj (a l)) * gPh E (x k + -x l) t

include hx in
theorem gpair_uci (M k l : Nat) : UCI (gpair E a x k l) M (fun m => ωGP Xb M (cxM (a k * conj (a l)) * (m + 1))) :=
  uci_cmul _ (gPh_loc E _ (hx k l) M)

theorem gTS_eq (t : R) : Eqv (gEa (R.ofQ (invSucc E)) t * (TSh a x J t * conj (TSh a x J t)))
    (dsum (fun k => dsum (fun l => gpair E a x k l t) J) J) := by
  refine eqv_trans (mul_respects (eqv_refl _) (TSh_sq a x J t)) (eqv_trans (eqv_symm (dsum_cmul _ _ J))
    (dsum_congr_le J fun k _ => eqv_trans (eqv_symm (dsum_cmul _ _ J)) (dsum_congr_le J fun l _ => mul_lcomm _ _ _)))

include hx in
/-- **`∫ e^{−t²/(E+1)}|TS|² = Σ_k Σ_l a_k ā_l G(x_k − x_l)`.** -/
theorem gmvt_eq {M : Nat} {ω : Nat → Nat} (h : UCI (fun t => gEa (R.ofQ (invSucc E)) t * (TSh a x J t * conj (TSh a x J t))) M ω)
    {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    Eqv (intI _ h hp hq) (dsum (fun k => dsum (fun l => (a k * conj (a l)) *
      intI (gPh E (x k + -x l)) (gPh_loc E _ (hx k l) M) hp hq) J) J) := by
  have hk : ∀ k, UCI (fun t => dsum (fun l => gpair E a x k l t) J) M
      (ωDS (fun l m => ωGP Xb M (cxM (a k * conj (a l)) * (m + 1))) J) := fun k =>
    uci_dsum (fun l => gpair_uci E a x hx M k l) J
  have hO := uci_dsum hk J
  refine eqv_trans (intI_congr h hO hp hq hp hq fun t => gTS_eq E a x J t) ?_
  refine eqv_trans (intI_dsum hk hp hq J) (dsum_congr_le J fun k _ => ?_)
  refine eqv_trans (intI_dsum (fun l => gpair_uci E a x hx M k l) hp hq J) (dsum_congr_le J fun l _ => ?_)
  exact intI_cmul _ (gPh_loc E _ (hx k l) M) (gpair_uci E a x hx M k l) hp hq

include hx in
/-- **The Gaussian mean-value inequality**: `|∫ e^{−t²/(E+1)}|TS|²| ≤ R₀ Σ_k |a_k|²`. -/
theorem gmvt_le {M : Nat} {ω : Nat → Nat} (h : UCI (fun t => gEa (R.ofQ (invSucc E)) t * (TSh a x J t * conj (TSh a x J t))) M ω)
    {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M))
    (g : Nat → Nat → R) (hg0 : ∀ k l, R.Le (R.ofQ 0) (g k l))
    (hG : ∀ k l, k ≤ J → l ≤ J → R.Le (norm (intI (gPh E (x k + -x l)) (gPh_loc E _ (hx k l) M) hp hq)) (g k l))
    {R0 : R} (hrow : ∀ k, k ≤ J → R.Le (R.sumR (fun l => g k l) J) R0)
    (hcol : ∀ l, l ≤ J → R.Le (R.sumR (fun k => g k l) J) R0) :
    R.Le (norm (intI _ h hp hq)) (R0 * R.sumR (fun k => norm (a k) * norm (a k)) J) := by
  refine R.le_of_eqv_of_le (norm_respects (gmvt_eq E a x J hx h hp hq)) (R.le_trans (norm_dsum_le _ J) ?_)
  refine R.le_trans (R.sumR_le fun k hk => R.le_trans (norm_dsum_le _ J) (R.sumR_le fun l hl => ?_))
    (schur_fin (fun k => norm (a k)) (fun k => norm_nonneg _) g hg0 hrow hcol)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg ?_ (norm_nonneg _)) (R.mul_le_mul_left' ?_ (hG k l hk hl)))
  · exact R.le_trans (norm_mul_le _ _) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_conj _)))
  · exact R.mul_nonneg (norm_nonneg _) (norm_nonneg _)

end GMVT

end Cx

end TDLean.Constructive
