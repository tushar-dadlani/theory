import TDLean.Millennium.BSDAdelSextic1
import TDLean.Millennium.BSDAdelFE4
import TDLean.Constructive.CxRootsUnity
import TDLean.Constructive.CxFejer
import TDLean.Constructive.CxDirPoly

/-!
# Adelic-lite layer over `ℤ[ω]`, F2 part II: the root number and the self-dual package of every
sextic twist, choice-free

* **`dftW_conj`**: for `λ` periodic mod `q` with `λ(γ̄) = conj λ(γ)`: `conj L_q(λ, γ) = L_q(λ, γ̄)`
  (complex conjugation of the box transform; `conj e(k/q) = e(−k/q)`, `conj ω = ω̄`, then `dftC_eqL`);
* **`box_real`**: a box datum with `λ(γ̄) = conj λ(γ)`, `λ(−1) = −1`, `κ ∈ {1, 1 + 2ω}` and
  `W = u f̄` (`u` a unit) has `u = ±1`. (`κ = 1`: `conj W = W`; `κ = 1 + 2ω`: `conj W = −W`, and
  `f̄ = −f`.) So the root number is `±1` *without* any local root-number table;
* `lamG χ`: the finite Hecke character `λ(z) = conj χ(uz) · u`; `lamG_uEq` (`λ(εz) = ε̄ λ(z)`, by
  construction) and `lamG_cEq` (`λ(z̄) = conj λ(z)` from `χ(ᾱ) = conj χ(α)` on `3 ∣ Im α`);
  `chiD_cj`, `chiX_cj`: the conjugation law of `χ_D`, `χ̃_E` (local laws `chi3S_cj`, `chiS_cj`,
  `chiI_cj`);
* **`epsU_pm`**: the glue unit `ε_u = s₂ s₃ λ_2(f₃t) λ_3(f₂t) λ_T(f₃)` is `±1`;
* **`selfDual_sextic`**: `SelfDual Q κ₃ f ε λ_D` with `Q = 2^{e₂} 3^{e₃} tcond|D|`,
  `f = f₂ f₃ tcond|D|`, `(ε : ℤ[ω]) = ε_u`, `ε = ±1`; `selfDual_sexticX` for `λ̃_E`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (md_eq md_dvd md_lt)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Complex conjugation of the box transform -/

theorem conjS_resp {a b : Cx} (h : Eqv a b) : Eqv (Cx.conj a) (Cx.conj b) := ⟨h.1, R.neg_respects h.2⟩

theorem conjS_ofZ (n : ℤ) : Eqv (Cx.conj (ofZ n)) (ofZ n) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp [show (0 : Q).num = 0 from rfl]⟩

theorem conjS_Wc : Eqv (Cx.conj Wc) (-ofR (R.ofQ 1) + -Wc) := by
  refine eqv_trans (conj_ee _) (eqv_trans (eQ_neg 2 1) ?_)
  exact eqv_trans (eqv_symm (eQ_mul41 2 1 1)) Wc_sq

theorem conjS_ofW (w : ZW) : Eqv (Cx.conj (ofW w)) (ofW (cjW w)) := by
  unfold ofW
  refine eqv_trans (conj_add' _ _) (eqv_trans (add_respects (conjS_ofZ _)
    (eqv_trans (conj_mul' _ _) (mul_respects (conjS_ofZ _) conjS_Wc))) ?_)
  show Eqv _ (ofZ (w.re - w.im) + ofZ (-w.im) * Wc)
  refine eqv_symm (eqv_trans (add_respects (ofZ_sub' _ _) (mul_respects (ofZ_negE _) (eqv_refl _))) ?_)
  exact CE.eqv [ofZ w.re, ofZ w.im, Wc]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .add (.var 0) (.mul (.var 1) (.add (.neg (.const 1)) (.neg (.var 2)))))
    (fun v => by cering2) (fun v => by cering2)

theorem conjS_phW (P : ℕ) (z : ZW) : Eqv (Cx.conj (phW P z)) (phW P (-z)) := by
  unfold phW
  have hq : 0 < P + 1 := Nat.succ_pos P
  refine eqv_trans (conj_ee _) (eqv_trans (eQ_neg P _) (eqv_trans (eQ_mod P _) ?_))
  rw [md_eq (Nat.mod_lt _ hq) (show ((P + 1 : ℕ) : ℤ) ∣ (-z).im - (((P * mdP (P + 1) z.im) % (P + 1) : ℕ) : ℤ) by
    obtain ⟨k, hk⟩ := cast_nat_mod (P * mdP (P + 1) z.im) (P + 1)
    obtain ⟨c, hc⟩ := md_dvd hq z.im
    rw [hk, ZW.im_neg]
    refine ⟨-z.im - (P : ℤ) * c + k, ?_⟩
    push_cast at hc ⊢
    linear_combination (-(P : ℤ)) * hc)]
  exact eqv_refl _

/-- **`conj L_q(λ, γ) = L_q(λ, γ̄)`** for `λ(γ̄) = conj λ(γ)`. -/
theorem dftW_conj {P : ℕ} {lam : ZW → ZW}
    (hper : ∀ {z z' : ZW}, WDvd ((P + 1 : ℕ) : ℤ) (z - z') → lam z = lam z')
    (hcE : ∀ z, lam (cjW z) = cjW (lam z)) (g : ZW) :
    Eqv (Cx.conj (dftW P lam g)) (dftW P lam (cjW g)) := by
  have h1 : Eqv (Cx.conj (dftW P lam g)) (dftCL (P + 1) lam (-g)) := by
    unfold dftW dftCL bsumW QG.bsum
    rw [Nat.add_sub_cancel]
    refine eqv_trans (conj_esum _ _) (esum_respects' fun x _ => eqv_trans (conj_esum _ _)
      (esum_respects' fun y _ => ?_))
    refine eqv_trans (conj_mul' _ _) (mul_respects (conjS_ofW _) ?_)
    rw [show (⟨(x : ℤ), (y : ℤ)⟩ : ZW) * -g = -(⟨(x : ℤ), (y : ℤ)⟩ * g) by ring]
    exact conjS_phW _ _
  refine eqv_trans h1 (eqv_trans (dftC_eqL (Q := P + 1) (by omega) hper hcE (-g)) ?_)
  rw [Nat.add_sub_cancel, cjW_neg, neg_neg]
  exact eqv_refl _

/-! ## 2. Injectivity of `ℤ[ω] → ℂ` -/

theorem ofZ_injS {x y : Int} (h : Eqv (ofZ x) (ofZ y)) : x = y := by
  have h1 := R.ofQ_le_reflect (R.le_of_eqv h.1)
  have h2 := R.ofQ_le_reflect (R.le_of_eqv (R.eqv_symm h.1))
  have e1 : x * 1 ≤ y * 1 := h1
  have e2 : y * 1 ≤ x * 1 := h2
  omega

theorem ofW_negS (z : ZW) : Eqv (ofW (-z)) (-ofW z) := by
  unfold ofW
  rw [ZW.re_neg, ZW.im_neg]
  refine eqv_trans (add_respects (ofZ_negE _) (mul_respects (ofZ_negE _) (eqv_refl _))) ?_
  exact CE.eqv [ofZ z.re, ofZ z.im, Wc] (e1 := .add (.neg (.var 0)) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.add (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering2) (fun v => by cering2)

theorem ofW_ne {z : ZW} (hz : z ≠ 0) (h : Eqv (ofW z) (ofR (R.ofQ 0))) : False := by
  have e : Eqv (ofW (z * cjW z)) (ofR (R.ofQ 0)) :=
    eqv_trans (ofW_mul _ _) (eqv_trans (mul_respects h (eqv_refl _)) (zero_mul_eqv _))
  rw [mul_cjW] at e
  have e2 : Eqv (ofZ (nW z)) (ofZ 0) := eqv_trans (eqv_symm (ofW_intCast _)) (eqv_trans e
    (eqv_symm (eqv_trans (eqv_symm (ofW_intCast 0)) (by rw [Int.cast_zero]; exact ofW_zero))))
  exact hz (nW_eq_zero (ofZ_injS e2))

/-- **`ℤ[ω] → ℂ` is injective.** -/
theorem ofW_injS {a b : ZW} (h : Eqv (ofW a) (ofW b)) : a = b := by
  rcases decEq (a - b) 0 with hn | he
  · exfalso
    refine ofW_ne hn ?_
    rw [sub_eq_add_neg]
    refine eqv_trans (ofW_add _ _) (eqv_trans (add_respects h (ofW_negS _)) ?_)
    exact CE.eqv [ofW b] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      (fun v => by cering2) (fun v => by cering2)
  · exact sub_eq_zero.mp he

theorem nW_posS {b : ZW} (hb : b ≠ 0) : 0 < nW b := by
  have h0 := nW_nonneg b
  rcases Int.lt_or_le 0 (nW b) with h | h
  · exact h
  · exact absurd (nW_eq_zero (by omega)) hb

theorem zw_cancel {a F : ZW} (hF : F ≠ 0) (h : a * F = 0) : a = 0 := by
  rcases decEq a 0 with ha | ha
  · exfalso
    have e := nW_mul a F
    rw [h] at e
    have := Int.mul_pos (nW_posS ha) (nW_posS hF)
    have h0 : nW 0 = 0 := by decide
    omega
  · exact ha

theorem uW_sq_one : ∀ k, k < 6 → uW k * uW k = 1 → uW k = 1 ∨ uW k = -1 := by decide +kernel

theorem uz_sq_one {u : ZW} (hu : UZ u) (hu0 : u ≠ 0) (h : u * u = 1) : u = 1 ∨ u = -1 := by
  rcases hu with e | ⟨k, hk, rfl⟩
  · exact absurd e hu0
  · exact uW_sq_one k hk h

/-- `ū f = u f` (or `ū F = u F`) for a nonzero `f` forces `u = ±1`. -/
theorem pm_of_cj {u F : ZW} (hu : UZ u) (hu0 : u ≠ 0) (hF : F ≠ 0) (h : cjW u * F = u * F) : u = 1 ∨ u = -1 := by
  refine uz_sq_one hu hu0 ?_
  have e := uz_mul_cj hu hu0
  have h2 : (u * u - 1) * F = 0 := by
    have : u * (cjW u * F) = u * (u * F) := by rw [h]
    rw [← _root_.mul_assoc, e, _root_.one_mul] at this
    rw [sub_mul, _root_.one_mul, _root_.mul_assoc, ← this, sub_self]
  exact sub_eq_zero.mp (zw_cancel hF h2)

/-! ## 3. The root number is `±1` -/

theorem ofZ_ofW (n : ℤ) (w : ZW) : Eqv (ofZ n * ofW w) (ofW ((n : ZW) * w)) :=
  eqv_trans (mul_respects (eqv_symm (ofW_intCast n)) (eqv_refl _)) (eqv_symm (ofW_mul _ _))

theorem cj_of_kap {f : ZW} {q : ℕ} (h : kapW * f = (q : ZW)) : cjW f = -f := by
  obtain ⟨a, b⟩ := f
  have h2 := congrArg ZW.im h
  simp only [ZW.re_mul, ZW.im_mul, im_natCast, kapW] at h2
  refine ZW.ext ?_ ?_ <;> simp only [cjW, ZW.re_neg, ZW.im_neg] <;> omega

/-- **The root number of a self-conjugate box is `±1`.** -/
theorem box_real (B : BoxD) (hcE : ∀ z, B.lam (cjW z) = cjW (B.lam z)) (hneg : B.lam (-1) = -1)
    (hκ : B.κ = 1 ∨ B.κ = kapW) {u : ZW} (hu : UZ u) (hu0 : u ≠ 0) (hW : B.W = u * cjW B.f) :
    u = 1 ∨ u = -1 := by
  obtain ⟨P, hP⟩ : ∃ P, B.q = P + 1 := ⟨B.q - 1, by have := B.hq; omega⟩
  have hper : ∀ {z z' : ZW}, WDvd ((P + 1 : ℕ) : ℤ) (z - z') → B.lam z = B.lam z' := fun {z z'} h =>
    B.cong z z' (by rw [hP]; exact h)
  have hC := fun g => dftW_conj (P := P) hper hcE g
  have hon : ∀ g, Eqv (dftW P B.lam (B.κ * g)) (ofZ (nW B.κ) * ofW (cjW (B.lam g) * B.W)) := fun g => by
    have := B.onK g; rw [hP, Nat.add_sub_cancel] at this; exact this
  have hf0 : B.f ≠ 0 := fun h => by
    have := B.hκf; rw [h, MulZeroClass.mul_zero] at this
    have h1 := congrArg ZW.re this
    rw [re_natCast] at h1
    have := B.hq; simp only [ZW.re_zero] at h1; omega
  rcases hκ with h1 | hk
  · have e1 := hon 1
    rw [h1, _root_.mul_one, B.one, show nW 1 = 1 by decide, show cjW 1 = 1 by decide, _root_.one_mul] at e1
    have e2 := hC 1
    rw [show cjW 1 = 1 by decide] at e2
    have e3 : Eqv (ofW (cjW B.W)) (ofW B.W) := by
      refine eqv_trans (eqv_symm (conjS_ofW _)) (eqv_trans (conjS_resp (b := dftW P B.lam 1) ?_) ?_)
      · exact eqv_trans (eqv_symm (eqv_trans (ofZ_ofW 1 _) (by rw [Int.cast_one, _root_.one_mul]; exact eqv_refl _))) (eqv_symm e1)
      · exact eqv_trans e2 (eqv_trans e1 (eqv_trans (ofZ_ofW 1 _) (by rw [Int.cast_one, _root_.one_mul]; exact eqv_refl _)))
    have e4 := ofW_injS e3
    have hf : B.f = (B.q : ZW) := by have := B.hκf; rwa [h1, _root_.one_mul] at this
    have hcf : cjW B.f = B.f := by
      rw [hf]; refine ZW.ext ?_ ?_ <;> simp only [cjW, re_natCast, im_natCast, sub_zero, neg_zero]
    rw [hW, cjW_mul, cjW_cjW, hcf] at e4
    exact pm_of_cj hu hu0 hf0 e4
  · have e1 := hon 1
    rw [hk, _root_.mul_one, B.one, show nW kapW = 3 by decide, show cjW 1 = 1 by decide, _root_.one_mul] at e1
    have e1' := hon (-1)
    rw [hk, hneg, show nW kapW = 3 by decide, show cjW (-1) = -1 by decide] at e1'
    have e2 := hC 1
    rw [show cjW 1 = 1 by decide] at e2
    have e2' := hC kapW
    rw [cj_kap, show -kapW = kapW * -1 by ring] at e2'
    have e3 : Eqv (ofW (cjW ((3 : ZW) * B.W))) (ofW ((3 : ZW) * (-1 * B.W))) := by
      refine eqv_trans (eqv_symm (conjS_ofW _)) (eqv_trans (conjS_resp (b := dftW P B.lam kapW) ?_) ?_)
      · exact eqv_trans (eqv_symm (by have := ofZ_ofW 3 B.W; push_cast at this; exact this)) (eqv_symm e1)
      · refine eqv_trans e2' (eqv_trans e1' ?_)
        have := ofZ_ofW 3 (-1 * B.W); push_cast at this; exact this
    have e4 := ofW_injS e3
    have hc := cj_of_kap (q := B.q) (by rw [← hk]; exact B.hκf)
    rw [hW, cjW_mul, cjW_mul, cjW_cjW, hc, show cjW (3 : ZW) = 3 by decide] at e4
    refine pm_of_cj hu hu0 hf0 ?_
    have e5 : (3 : ZW) * (cjW u * B.f - u * B.f) = 0 := by rw [mul_sub]; rw [e4]; ring
    have e6 := zw_cancel (show (3 : ZW) ≠ 0 by decide) (by rw [_root_.mul_comm] at e5; exact e5)
    exact sub_eq_zero.mp e6

/-! ## 4. The finite Hecke character `λ = conj χ(u·) u`: unit and conjugation laws -/

/-- `λ_χ(z) = conj χ(uz) · u`, `u = uW (kP z)`. -/
def lamG (χ : ZW → ZW) (z : ZW) : ZW := cjW (χ (uW (kP z) * z)) * uW (kP z)

theorem lamD_eqG (D : ℤ) (z : ZW) : lamD D z = lamG (chiD D) z := rfl

theorem lamX_eqG (E : ℤ) (z : ZW) : lamX E z = lamG (chiX E) z := rfl

theorem uW_kP_unit : ∀ j, j < 6 → uW (kP (uW j)) = cjW (uW j) := by decide +kernel

/-- **`λ(εz) = ε̄ λ(z)`** for the six units. -/
theorem lamG_uEq (χ : ZW → ZW) (j : ℕ) (z : ZW) (hj : j < 6) : lamG χ (uW j * z) = cjW (uW j) * lamG χ z := by
  unfold lamG
  have hk : uW (kP (uW j * z)) = cjW (uW j) * uW (kP z) := by
    rw [kP_mul, uW_kcomb _ (kP_lt7 _) _ (kP_lt7 z), uW_kP_unit j hj]
  have hα : uW (kP (uW j * z)) * (uW j * z) = uW (kP z) * z := by
    rw [hk, show cjW (uW j) * uW (kP z) * (uW j * z) = (cjW (uW j) * uW j) * (uW (kP z) * z) by ring,
      cjW_uW_inv j hj, _root_.one_mul]
  rw [hα, hk]; ring

/-- **`λ(z̄) = conj λ(z)`** from `χ(ᾱ) = conj χ(α)` on `3 ∣ Im α`. -/
theorem lamG_cEq {χ : ZW → ZW} (hχ : ∀ z : ZW, z.im % 3 = 0 → χ (cjW z) = cjW (χ z)) (z : ZW) :
    lamG χ (cjW z) = cjW (lamG χ z) := by
  unfold lamG
  rw [kP_cj, cjW_uW_kcj _ (kP_lt7 z)]
  rcases Nat.lt_or_ge (kP z) 6 with hk | hk
  · have hP := kP_spec hk
    rw [show cjW (uW (kP z)) * cjW z = cjW (uW (kP z) * z) from (cjW_mul _ _).symm, hχ _ hP.2, cjW_mul,
      cjW_cjW]
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    rw [h6, show uW 6 = 0 from rfl, show cjW (0 : ZW) = 0 by decide, MulZeroClass.mul_zero,
      MulZeroClass.mul_zero, show cjW (0 : ZW) = 0 by decide]

theorem chiS_cj (l : ℕ) (w : ℤ) (z : ZW) : chiS l w (cjW z) = cjW (chiS l w z) := by
  unfold chiS
  rw [rhoW_cj, rhoW_cj, show -1 - (-1 - w) = w by ring, cjW_mul, cjW_cjW, _root_.mul_comm]

theorem chiL_cj {l : ℕ} (hl : IsPrime l) (z : ZW) : chiL l (cjW z) = cjW (chiL l z) := by
  unfold chiL
  by_cases h1 : l % 3 = 1
  · rw [if_pos h1, if_pos h1]; exact chiS_cj l _ z
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : l % 3 = 2
    · rw [if_pos h2, if_pos h2]; exact chiI_cj hl h2 z
    · rw [if_neg h2, if_neg h2]; decide

theorem om_cj_fin : ∀ s, s < 9 → s % 3 = 0 → om (2 * (((9 - s) % 9) / 3)) = cjW (om (2 * (s / 3))) := by
  decide +kernel

theorem chi3S_cj {z : ZW} (hz : z.im % 3 = 0) : chi3S (cjW z) = cjW (chi3S z) := by
  unfold chi3S
  have e0 : (cjW z).im = -z.im := rfl
  rw [e0, neg_neg]
  have e : (z.im % 9).toNat = (9 - ((-z.im) % 9).toNat) % 9 := by omega
  rw [e]
  exact om_cj_fin _ (by omega) (by omega)

theorem chiL'_cj {l : ℕ} (hl : IsPrime l) {z : ZW} (hz : z.im % 3 = 0) : chiL' l (cjW z) = cjW (chiL' l z) := by
  unfold chiL'
  by_cases h3 : l = 3
  · rw [if_pos h3, if_pos h3]; exact chi3S_cj hz
  · rw [if_neg h3, if_neg h3]; exact chiL_cj hl z

theorem pf_cjW (g : ℕ → ZW) : ∀ f n : ℕ, pf (fun l => cjW (g l)) f n = cjW (pf g f n)
  | 0, _ => by unfold pf; decide
  | f + 1, n => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos h2, pf_cjW g f, cjW_mul]
    · rw [if_neg h2, if_neg h2]; decide

/-- **`χ_D(ᾱ) = conj χ_D(α)`** on `3 ∣ Im α`. -/
theorem chiD_cj (D : ℤ) {z : ZW} (hz : z.im % 3 = 0) : chiD D (cjW z) = cjW (chiD D z) := by
  unfold chiD cubD
  rw [nW_cjW, pf_congr (h := fun l => cjW (chiL' l z)) _ _ (le_refl _) (fun l hl _ => chiL'_cj hl hz), pf_cjW,
    cjW_mul, cjW_intW, cjW_cjW]

/-- **`χ̃_E(ᾱ) = conj χ̃_E(α)`** on `3 ∣ Im α`. -/
theorem chiX_cj (E : ℤ) {z : ZW} (hz : z.im % 3 = 0) : chiX E (cjW z) = cjW (chiX E z) := by
  unfold chiX cubX
  rw [nW_cjW, pf_congr (h := fun l => cjW (chiL' l z)) _ _ (le_refl _) (fun l hl _ => chiL'_cj hl hz), pf_cjW,
    cjW_mul, cjW_intW, cjW_cjW]

theorem lamD_uEq (D : ℤ) (j : ℕ) (z : ZW) (hj : j < 6) : lamD D (uW j * z) = cjW (uW j) * lamD D z :=
  lamG_uEq _ j z hj

theorem lamD_cEq (D : ℤ) (z : ZW) : lamD D (cjW z) = cjW (lamD D z) := lamG_cEq (fun _ h => chiD_cj D h) z

theorem lamX_uEq (E : ℤ) (j : ℕ) (z : ZW) (hj : j < 6) : lamX E (uW j * z) = cjW (uW j) * lamX E z :=
  lamG_uEq _ j z hj

theorem lamX_cEq (E : ℤ) (z : ZW) : lamX E (cjW z) = cjW (lamX E z) := lamG_cEq (fun _ h => chiX_cj E h) z

/-! ## 5. The glue unit is `±1` -/

theorem nz_mul {a b : ZW} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have e := nW_mul a b
  rw [h] at e
  have := Int.mul_pos (nW_posS ha) (nW_posS hb)
  have h0 : nW 0 = 0 := by decide
  omega

/-- A box character is nonzero at integers prime to its modulus. -/
theorem BoxD.lam_nat_ne (A : BoxD) {n : ℕ} (hc : Cop A.q n) : A.lam (n : ZW) ≠ 0 := fun h => by
  obtain ⟨x, -, hx, -⟩ := hc
  have := A.lam_inv hx
  rw [h, MulZeroClass.mul_zero] at this
  exact zw_zero_ne_one this

theorem BoxD.lam_dvd_ne (A : BoxD) {a b c : ZW} (h : a * b = c) (hc : A.lam c ≠ 0) : A.lam a ≠ 0 := fun h0 => by
  apply hc; rw [← h, A.mul, h0, MulZeroClass.zero_mul]

theorem cop_pow23 (a b : ℕ) : Cop (2 ^ a) (3 ^ b) :=
  cop_of_primes (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) fun p hp h2 h3 => by
    have := prime_dvd_pow2 hp h2; have := prime_dvd_pow3 hp h3; omega

theorem cop_comm {a b : ℕ} (h : Cop a b) : Cop b a := by
  obtain ⟨x, y, hx, hy⟩ := h; exact ⟨y, x, hy, hx⟩

theorem cop_tc2 (a n : ℕ) : Cop (2 ^ a) (tcond n) :=
  cop_of_primes (Nat.pow_pos (by decide)) (tcond_pos n) fun p hp h2 h3 => by
    have := prime_dvd_pow2 hp h2; have := (tcond_dvd hp h3).1; omega

theorem cop_tc3 (a n : ℕ) : Cop (3 ^ a) (tcond n) :=
  cop_of_primes (Nat.pow_pos (by decide)) (tcond_pos n) fun p hp h2 h3 => by
    have := prime_dvd_pow3 hp h2; have := (tcond_dvd hp h3).1; omega

theorem cop_3_2tc (a b n : ℕ) : Cop (3 ^ a) (2 ^ b * tcond n) :=
  cop_of_primes (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (tcond_pos n)) fun p hp h3 h => by
    have := prime_dvd_pow3 hp h3
    rcases prime_dvd_mulN hp h with h' | h'
    · have := prime_dvd_pow2 hp h'; omega
    · have := (tcond_dvd hp h').1; omega

/-- `λ_T(f₃) ≠ 0` (`f₃ ∣ 3^{e₃}`). -/
theorem lamTm_f3_ne (D : ℤ) {f κ : ZW} {e : ℕ} (h : κ * f = ((3 ^ e : ℕ) : ZW)) : lamTm D f ≠ 0 := fun h0 => by
  have e1 : lamTm D (((3 ^ e : ℕ) : ℤ) : ZW) = 1 := by
    rw [lamTm_eqtg]
    refine pf_tg_int fun l hl h5 _ hd => ?_
    have := prime_dvd_pow3 hl (Int.ofNat_dvd.mp hd); omega
  rw [Int.cast_natCast, ← h, lamTm_mul, h0, MulZeroClass.mul_zero] at e1
  exact zw_zero_ne_one e1

/-- **The glue unit `ε_u` is a nonzero unit.** -/
theorem epsU_unit {D : ℤ} (H : Loc23 D) : UZ (epsU H) ∧ epsU H ≠ 0 := by
  have h3 : H.B3.κ * H.B3.f = ((3 ^ H.e3 : ℕ) : ZW) := by rw [H.B3.hκf, H.q3]
  have hf2 : H.B2.f = ((2 ^ H.e2 : ℕ) : ZW) := by
    have := H.B2.hκf; rw [H.κ2, _root_.one_mul, H.q2] at this; exact this
  have n2a : lam2 D H.B3.f ≠ 0 := by
    rw [← H.lam2e]
    refine H.B2.lam_dvd_ne (by rw [_root_.mul_comm]; exact h3) (H.B2.lam_nat_ne ?_)
    rw [H.q2]; exact cop_pow23 _ _
  have n2b : lam2 D (tW D) ≠ 0 := by
    rw [← H.lam2e]; exact H.B2.lam_nat_ne (by rw [H.q2]; exact cop_tc2 _ _)
  have n3 : lam3 D (H.B2.f * tW D) ≠ 0 := by
    rw [← H.lam3e, hf2, ← Nat.cast_mul]; exact H.B3.lam_nat_ne (by rw [H.q3]; exact cop_3_2tc _ _ _)
  have nT := lamTm_f3_ne D h3
  refine ⟨?_, ?_⟩
  · unfold epsU
    exact uz_mul (uz_mul (uz_mul (uz_mul H.s2u H.s3u) (lam2_UZ D _)) (lam3_UZ D _)) (lamTm_UZ D _)
  · unfold epsU
    rw [lam2_mul]
    exact nz_mul (nz_mul (nz_mul (nz_mul H.s2n H.s3n) (nz_mul n2a n2b)) n3) nT

theorem epsUX_unit {E : ℤ} (H : Loc3X E) : UZ (epsUX H) ∧ epsUX H ≠ 0 := by
  have h3 : H.B3.κ * H.B3.f = ((3 ^ H.e3 : ℕ) : ZW) := by rw [H.B3.hκf, H.q3]
  have n3 : lam3X E (tW E) ≠ 0 := by
    rw [← H.lam3e]; exact H.B3.lam_nat_ne (by rw [H.q3]; exact cop_tc3 _ _)
  have nT := lamTm_f3_ne E h3
  refine ⟨?_, ?_⟩
  · unfold epsUX lam3X
    exact uz_mul (uz_mul H.s3u (lam3G_UZ _ _ _)) (lamTm_UZ E _)
  · unfold epsUX
    exact nz_mul (nz_mul H.s3n n3) nT

/-! ## 6. The self-dual package -/

/-- **`SelfDual` for `λ_D`**, with the root number `ε = ±1`, `(ε : ℤ[ω]) = ε_u`. -/
theorem selfDual_sextic {D : ℤ} (hD : D ≠ 0) (hsf : SF6 D.natAbs) (H : Loc23 D) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ZW) = epsU H ∧
      SelfDual (2 ^ H.e2 * (3 ^ H.e3 * tcond D.natAbs)) H.B3.κ (H.B2.f * (H.B3.f * tW D)) ε (lamD D) := by
  obtain ⟨B, hq, hκ, hf, hl, hW, hper⟩ := glue_sextic hD hsf H
  have huE : ∀ j z, j < 6 → B.lam (uW j * z) = cjW (uW j) * B.lam z := fun j z hj => by
    rw [hl, hl, lamD_uEq D j z hj]
  have hcE : ∀ z, B.lam (cjW z) = cjW (B.lam z) := fun z => by rw [hl, hl, lamD_cEq]
  have hneg : B.lam (-1) = -1 := by rw [neg_of_uEq huE 1, B.one]
  have hκ' : B.κ = 1 ∨ B.κ = kapW := by rw [hκ]; exact H.κ3
  obtain ⟨hu, hu0⟩ := epsU_unit H
  have hpm := box_real B hcE hneg hκ' hu hu0 hW
  have S0 : ∀ ε : ℤ, (ε : ZW) = epsU H → SelfDual B.q B.κ B.f ε B.lam := fun ε he =>
    selfDual_of_box B (by rw [he]; exact hW) hκ' hper huE hcE
  rcases hpm with h1 | h1
  · refine ⟨1, Or.inl rfl, by rw [h1]; rfl, ?_⟩
    have S := S0 1 (by rw [h1]; rfl)
    rw [hq, hκ, hf] at S
    exact S.congr hl
  · refine ⟨-1, Or.inr rfl, by rw [h1]; rfl, ?_⟩
    have S := S0 (-1) (by rw [h1]; rfl)
    rw [hq, hκ, hf] at S
    exact S.congr hl

/-- **`SelfDual` for `λ̃_E`** (`E` odd), `ε = ±1`, `(ε : ℤ[ω]) = ε_u`. -/
theorem selfDual_sexticX {E : ℤ} (hE : E % 2 = 1) (hsf : SF6 E.natAbs) (H : Loc3X E) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ZW) = epsUX H ∧
      SelfDual (3 ^ H.e3 * tcond E.natAbs) H.B3.κ (H.B3.f * tW E) ε (lamX E) := by
  obtain ⟨B, hq, hκ, hf, hl, hW, hper⟩ := glue_sexticX hE hsf H
  have huE : ∀ j z, j < 6 → B.lam (uW j * z) = cjW (uW j) * B.lam z := fun j z hj => by
    rw [hl, hl, lamX_uEq E j z hj]
  have hcE : ∀ z, B.lam (cjW z) = cjW (B.lam z) := fun z => by rw [hl, hl, lamX_cEq]
  have hneg : B.lam (-1) = -1 := by rw [neg_of_uEq huE 1, B.one]
  have hκ' : B.κ = 1 ∨ B.κ = kapW := by rw [hκ]; exact H.κ3
  obtain ⟨hu, hu0⟩ := epsUX_unit H
  have hpm := box_real B hcE hneg hκ' hu hu0 hW
  have S0 : ∀ ε : ℤ, (ε : ZW) = epsUX H → SelfDual B.q B.κ B.f ε B.lam := fun ε he =>
    selfDual_of_box B (by rw [he]; exact hW) hκ' hper huE hcE
  rcases hpm with h1 | h1
  · refine ⟨1, Or.inl rfl, by rw [h1]; rfl, ?_⟩
    have S := S0 1 (by rw [h1]; rfl)
    rw [hq, hκ, hf] at S
    exact S.congr hl
  · refine ⟨-1, Or.inr rfl, by rw [h1]; rfl, ?_⟩
    have S := S0 (-1) (by rw [h1]; rfl)
    rw [hq, hκ, hf] at S
    exact S.congr hl

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.dftW_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.dftW_conj

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.box_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.box_real

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamD_cEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamD_cEq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.selfDual_sextic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.selfDual_sextic

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.selfDual_sexticX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.selfDual_sexticX
