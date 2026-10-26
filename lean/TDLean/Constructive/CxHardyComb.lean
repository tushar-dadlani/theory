/-
  TDLean.Constructive.CxHardyComb -- **G6h (Hardy): combining the family, and the transform bound**.

  Interval bounds that only need the integrand on `[a, b]` (`Cx.intI_bound_on`, by clamping), the family
  combination `|Δ′ⁿ⁺¹Λ − Δ′ⁿ⁺¹Γ| ≤ 2ⁿ⁺¹·err` (`Cx.dlt_lam`), and the bound on `Δ′ⁿ⁺¹Γ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyTrans

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem uci_eqv {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (e : R.Eqv x y) : Eqv (f x) (f y) :=
  eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => R.le_trans (h k x y hx hy (R.le_trans (R.le_of_eqv (R.eqv_trans
    (R.abs_respects (R.add_respects e (R.eqv_refl _))) (rabs_self_sub y))) (R.ofQ_le (invSucc_nonneg _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
      fun v => by qr2)))

/-- **`|∫ₐᵇ f| ≤ 2C|b − a|`** from `|f| ≤ C` on `[a, b]` only. -/
theorem intI_bound_on {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (norm (f y)) C) :
    R.Le (norm (intI f h ha hb)) (C * R.ofQ (Q.abs (b - a)) + C * R.ofQ (Q.abs (b - a))) := by
  have hcl : ∀ y, R.Le (R.abs (R.clampQ a b y)) (R.ofQ (mq M)) := fun y =>
    R.abs_le_of_both (R.le_trans (R.clampQ_hi hab y) (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb)))
      (R.le_trans (R.neg_le_neg (R.clampQ_lo a b y)) (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv
        (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .neg (.const a)) (e2 := .neg (.const a)) fun _ => Q.eqv_refl _)) (R.abs_neg_eqv _))))
        (R.abs_ofQ_le ha)))
  have hc : UCI (fun y => f (R.clampQ a b y)) M ω := fun k x y _ _ hxy =>
    h k _ _ (hcl x) (hcl y) (R.le_trans (R.abs_clampQ_sub a b x y) hxy)
  have e : Eqv (intI f h ha hb) (intI _ hc ha hb) :=
    intI_congr_on h hc ha hb ha hb hab fun q h1 h2 => by
      have : R.Eqv (R.clampQ a b (R.ofQ q)) (R.ofQ q) := R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)
      exact eqv_symm (uci_eqv h (hcl _) (R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm this)) (hcl _)) this)
  exact R.le_of_eqv_of_le (norm_respects e) (intI_bound_R hc ha hb hC fun y _ =>
    hB _ (R.clampQ_lo a b y) (R.clampQ_hi hab y))

theorem qabs_sub0 {y : Q} (h0 : Q.Le 0 y) : R.Eqv (R.ofQ (Q.abs (y - 0))) (R.ofQ y) :=
  R.eqv_trans (R.ofQ_eqv (Q.abs_respects (show Q.Eqv (y - 0) y by
    unfold Q.Eqv; show (y + -0).num * (y.den : Int) = y.num * ((y + -0).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring)))
    (R.eqv_trans (RE.eqv [] (e1 := .const (Q.abs y)) (e2 := .abs (.const y)) fun _ => Q.eqv_refl _) (R.abs_of_nonneg (R.ofQ_le h0)))

theorem lamCt_mono (A C0 Bβ T0 U : Nat) {y y1 : Q} (h0 : Q.Le 0 y) (h1 : Q.Le y y1) :
    R.Le (lamCt A C0 Bβ T0 U y) (lamCt A C0 Bβ T0 U y1) := by
  have hq : R.Le (R.ofQ (Q.abs (y - 0))) (R.ofQ (Q.abs (y1 - 0))) :=
    R.le_trans (R.le_of_eqv (qabs_sub0 h0)) (R.le_trans (R.ofQ_le h1) (R.le_of_eqv (R.eqv_symm (qabs_sub0 (Q.le_trans h0 h1)))))
  have v := vC_nonneg A C0 T0 U
  have p := R.mul_le_mul_left' v hq
  have pp := R.add_le_add p p
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add pp pp))

section Comb
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

/-- The uniform contour error of one member. -/
abbrev errL (A C0 Bβ T0 U : Nat) (y1 : Q) : R :=
  lamCt A C0 Bβ T0 U y1 * R.ofQ (Q.abs (mq T0 - -(mq T0))) + lamCt A C0 Bβ T0 U y1 * R.ofQ (Q.abs (mq T0 - -(mq T0)))

include hy in
/-- **The family combination**: `|Δ′ⁿ⁺¹Λ − Δ′ⁿ⁺¹Γ| ≤ 2ⁿ⁺¹·err`. -/
theorem dlt_lam {E : Nat} {α h : Q} {Bβ U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hU' : U + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {Yb : Nat} {T0 M : Nat} (hTM : T0 + (U + 1) ≤ M) (n : Nat)
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j)) (mq Bβ) ∧ Q.Lt 0 (bJ α h j + bJ α h j) ∧ Q.Le (bJ α h j + bJ α h j) y1 ∧
        Q.Le (bJ α h j + bJ α h j) (mq Yb))
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ωL ωR : Nat → Nat} (hFL : ∀ j : Int, UC2 (FLs A hy0 hcos E (bJ α h j) U T0) M ωL)
    (hFR : ∀ j : Int, UC2 (FRs A hy0 hcos E (bJ α h j) U T0) M ωR) :
    R.Le (norm (dltN (cHf h) (n + 1) (fun j => intI (PhiF (hFL j) hc hd) (PhiF_uci (hFL j) hc hd) ha hb) 0 +
      -dltN (cHf h) (n + 1) (fun j => intI (PsiF (hFR j) ha hb) (PsiF_uci (hFR j) ha hb) hc hd) 0))
      (R.ofQ (mq (2 ^ (n + 1))) * errL A C0 Bβ T0 U y1) := by
  refine dltN_close (cHf_norm h) (n + 1) _ _ _ 0 fun j h1 h2 => ?_
  obtain ⟨hβ, hyp, hyy, hyB⟩ := hfam j h1 h2
  have l := lam_shift A hy0 hcos hy hβ hm hA hUA hU' hy1 hyp hyy hyB hTM ha hb hc hd (hFL j) (hFR j)
  have mono := lamCt_mono A C0 Bβ T0 U (Q.le_of_lt hyp) hyy
  have q0 := R.ofQ_le (abs_nonneg (mq T0 - -(mq T0)))
  exact R.le_trans l (R.add_le_add (R.mul_le_mul_nonneg mono q0) (R.mul_le_mul_nonneg mono q0))

end Comb

/-- **Three pieces**: `|∫_{−W}^{W} f| ≤ 2·(2B₂(W−ξ)) + 2B₁·2ξ` from `|f| ≤ B₁` on `[−ξ, ξ]`, `≤ B₂` elsewhere. -/
theorem intI_split3_bd {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y)) {W ξ : Q} (hW : Q.Le (Q.abs (-W)) (mq M))
    (hW' : Q.Le (Q.abs W) (mq M)) (hξ0 : Q.Lt 0 ξ) (hξW : Q.Lt ξ W) {B1 B2 : R} (hB1 : R.Le (R.ofQ 0) B1) (hB2 : R.Le (R.ofQ 0) B2)
    (h1 : ∀ y, R.Le (R.ofQ (-ξ)) y → R.Le y (R.ofQ ξ) → R.Le (norm (f y)) B1)
    (h2 : ∀ y, R.Le (R.ofQ (-W)) y → R.Le y (R.ofQ W) → R.Le (norm (f y)) B2) :
    R.Le (norm (intI f h hW hW'))
      (((B2 * R.ofQ (Q.abs (-ξ - -W)) + B2 * R.ofQ (Q.abs (-ξ - -W))) + (B1 * R.ofQ (Q.abs (ξ - -ξ)) + B1 * R.ofQ (Q.abs (ξ - -ξ)))) +
        (B2 * R.ofQ (Q.abs (W - ξ)) + B2 * R.ofQ (Q.abs (W - ξ)))) := by
  have hξ' : Q.Le (Q.abs ξ) (mq M) := Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt hξ0))) (Q.le_trans (Q.le_of_lt hξW)
    (Q.le_trans (le_abs_self W) hW'))
  have hnξ : Q.Le (Q.abs (-ξ)) (mq M) := Q.le_trans (Q.le_of_eqv (abs_neg ξ)) hξ'
  have l1 : Q.Lt (-W) (-ξ) := by
    unfold Q.Lt at hξW ⊢; simp only [neg_num, neg_den]
    have e1 : -W.num * (ξ.den : Int) = -(W.num * ξ.den) := by ring
    have e2 : -ξ.num * (W.den : Int) = -(ξ.num * W.den) := by ring
    omega
  have l2 : Q.Lt (-ξ) ξ := by
    unfold Q.Lt at hξ0 ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hξ0 ⊢
    have := ξ.den_pos_int
    have e1 : -ξ.num * (ξ.den : Int) = -(ξ.num * ξ.den) := by ring
    have : 0 < ξ.num * (ξ.den : Int) := Int.mul_pos (by omega) this
    omega
  have s1 := intI_split h hfe hW hnξ hW' l1 (Q.lt_trans l2 hξW)
  have s2 := intI_split h hfe hnξ hξ' hW' l2 hξW
  have hle : ∀ {a b : Q}, Q.Lt a b → Q.Le a b := fun h => Q.le_of_lt h
  have bL := intI_bound_on h hW hnξ (hle l1) hB2 (fun y a b => h2 y a (R.le_trans b (R.ofQ_le (Q.le_trans (hle l2) (hle hξW)))))
  have bM := intI_bound_on h hnξ hξ' (hle l2) hB1 h1
  have bR := intI_bound_on h hξ' hW' (hle hξW) hB2 (fun y a b => h2 y (R.le_trans (R.ofQ_le (Q.le_trans (hle l1) (hle l2))) a) b)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans s1 (add_respects (eqv_refl _) s2))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add bL (R.le_trans (norm_add_le _ _) (R.add_le_add bM bR))) (R.le_of_eqv ?_)))
  exact RE.eqv [B2 * R.ofQ (Q.abs (-ξ - -W)), B1 * R.ofQ (Q.abs (ξ - -ξ)), B2 * R.ofQ (Q.abs (W - ξ))]
    (e1 := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 1)) (.add (.var 2) (.var 2))))
    (e2 := .add (.add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1))) (.add (.var 2) (.var 2))) fun v => by qring

end Cx

end TDLean.Constructive
