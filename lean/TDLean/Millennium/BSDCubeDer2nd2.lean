/-
  TDLean.Millennium.BSDCubeDer2nd2 -- **the near-exact certificate `Re Λ''(1) ≥ 2T` at an arbitrary scale**
  (choice-free `L''(E, 1)` for the cube sums `x³ + y³ = p`, `p ≡ 1 (mod 9)`, part 2).

  Every head term of `I''(1)` (`IvCPE''_tsum`) is `aₙ Jₘ`, `Jₘ = ∫_0^∞ u² e^{u − λₘeᵘ} du = 2 G₂(λₘ)/λₘ`. With
  `Tₘ(x) = ∫_0^∞ e^{xu − λₘeᵘ} du` (`TQ`), `K = k + 1`, `ε = 1/K`, `k = 2k₂ + 1` (so `2ε = 1/(k₂+1)`):
  * **`termNeg2`/`termPos2`**: from `u² ≤ K²(e^{εu} − 1)²`, `u² ≥ K²(1 − e^{−εu})²` and `TQ_diff`,
    `c ≥ −t ⇒ term ≥ −t·2K ιₘ D⁺ₘ`, `c ≥ s ≥ 0 ⇒ term ≥ s·2K ιₘ D⁻ₘ`, with `D⁺ₘ = Tₘ(2ε) − Tₘ(ε)`,
    `D⁻ₘ = Tₘ(−ε) − Tₘ(−2ε)` (`lin4`, `lin4r`: four-term integration of pointwise bounds);
  * **`telDE`/`telDLE`**: from `e^{−a} − e^{−b}` between `(b − a)e^{−b}` and `(b − a)e^{−a}` times
    `e^{xu} − e^{yu} ≥ 0` (`telD`, `telDL`) and `TQ_rec`, `Dₘ ≤ Dₘ₊₁ + (xTₘ(x) − yTₘ(y))/(m+1)` and
    `Dₘ ≥ Dₘ₊₁ + (xTₘ₊₁(x) − yTₘ₊₁(y))/(m+2)` for `Dₘ = Tₘ(x) − Tₘ(y)`, `y ≤ x`;
  * `Tabs2`, `Tabs2.Ok`: rational tables as functions (rounded powers `PU ≥ e^{−λₘ}`, `PL ≤ e^{−λₘ}`, the
    `T` tables at `±ε`, `±2ε`, the `D±` tables), with local checks; `chainU2`, `chainL2`, `chainDU`, `chainDL`;
  * the head: each term rounded down to `n/DEN` (`fl2`), one strict pass `lwGo`; the tail `m > N0`:
    `|c(n)| ≤ Bt n`, `u² ≤ C eᵘ`, `Tₘ(2) = ιₘe^{−λₘ}(1 + ιₘ)` (`termTail2`);
  * **`LamPEDD_one_ge2`**: `Re Λ''(1) ≥ 2T` for `Λ = LamPE sc 1 c`, as soon as the rational
    `Cc2 … = lwGo/DEN − Kt·At2·r^{N0+2}` is `≥ T` (`decide +kernel` per curve).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDer2nd1
import TDLean.Millennium.BSDCubeDer2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. Four-term integration of pointwise bounds -/

/-- The integral of a two-term combination of ray integrands. -/
theorem HI2_re (L5 L6 : R) {K5 K6 : Nat} (hl5 : R.Le (R.ofQ (invSucc K5)) (R.exp L5))
    (hl6 : R.Le (R.ofQ (invSucc K6)) (R.exp L6)) (x5 x6 : Q) (α5 α6 : R) :
    R.Eqv (HInt (fun u => ofR α5 * eE (vQ x5) (-ofR (R.exp L5)) u + ofR α6 * eE (vQ x6) (-ofR (R.exp L6)) u)
      (locuc_add (locuc_cmul (ofR α5) (eE_locuc (vQ x5) (ofR (R.exp L5))))
        (locuc_cmul (ofR α6) (eE_locuc (vQ x6) (ofR (R.exp L6)))))
      (rdecay_add (rdecay_cmul' (ofR α5) (eE_rdecay (lam := ofR (R.exp L5)) (norm_le_cxM (vQ x5)) hl5))
        (rdecay_cmul' (ofR α6) (eE_rdecay (lam := ofR (R.exp L6)) (norm_le_cxM (vQ x6)) hl6)))).re
      (α5 * (TQ L5 hl5 x5).re + α6 * (TQ L6 hl6 x6).re) :=
  R.eqv_trans (HInt_add (locuc_cmul (ofR α5) (eE_locuc (vQ x5) (ofR (R.exp L5))))
      (rdecay_cmul' (ofR α5) (eE_rdecay (lam := ofR (R.exp L5)) (norm_le_cxM (vQ x5)) hl5))
      (locuc_cmul (ofR α6) (eE_locuc (vQ x6) (ofR (R.exp L6))))
      (rdecay_cmul' (ofR α6) (eE_rdecay (lam := ofR (R.exp L6)) (norm_le_cxM (vQ x6)) hl6)) _ _).1
    (R.add_respects (HI_cmulQ α5 L5 hl5 x5) (HI_cmulQ α6 L6 hl6 x6))

/-- The pointwise value of a four-term combination. -/
theorem pt4_re {u : R} (hu : R.Le (R.ofQ 0) u) (L1 L2 L3 L4 : R) (x1 x2 x3 x4 : Q) (α1 α2 α3 α4 : R) :
    R.Eqv ((((ofR α1 * eE (vQ x1) (-ofR (R.exp L1)) u + ofR α2 * eE (vQ x2) (-ofR (R.exp L2)) u) +
        ofR α3 * eE (vQ x3) (-ofR (R.exp L3)) u) + ofR α4 * eE (vQ x4) (-ofR (R.exp L4)) u).re)
      (α1 * R.exp (R.ofQ x1 * R.abs u + -(R.exp L1 * R.exp (R.abs u))) +
        α2 * R.exp (R.ofQ x2 * R.abs u + -(R.exp L2 * R.exp (R.abs u))) +
        α3 * R.exp (R.ofQ x3 * R.abs u + -(R.exp L3 * R.exp (R.abs u))) +
        α4 * R.exp (R.ofQ x4 * R.abs u + -(R.exp L4 * R.exp (R.abs u)))) :=
  have q : ∀ (α L : R) (x : Q), R.Eqv (ofR α * eE (vQ x) (-ofR (R.exp L)) u).re
      (α * R.exp (R.ofQ x * R.abs u + -(R.exp L * R.exp (R.abs u)))) := fun α L x =>
    R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ x (R.exp L) hu).1)
  R.add_respects (R.add_respects (R.add_respects (q α1 L1 x1) (q α2 L2 x2)) (q α3 L3 x3)) (q α4 L4 x4)

/-- **`Σ αᵢ Tᵢ(xᵢ) ≤ ∫ g`** (four terms) from the pointwise bound. -/
theorem lin4 {g : R → Cx} {ωg : Nat → Nat → Nat} {Kg : Nat} (hUg : LocUC g ωg) (hDg : RDecay g Kg)
    (L1 L2 L3 L4 : R) {K1 K2 K3 K4 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (hl3 : R.Le (R.ofQ (invSucc K3)) (R.exp L3))
    (hl4 : R.Le (R.ofQ (invSucc K4)) (R.exp L4)) (x1 x2 x3 x4 : Q) (α1 α2 α3 α4 : R)
    (hpt : ∀ u, R.Le (R.ofQ 0) u →
      R.Le (α1 * R.exp (R.ofQ x1 * R.abs u + -(R.exp L1 * R.exp (R.abs u))) +
        α2 * R.exp (R.ofQ x2 * R.abs u + -(R.exp L2 * R.exp (R.abs u))) +
        α3 * R.exp (R.ofQ x3 * R.abs u + -(R.exp L3 * R.exp (R.abs u))) +
        α4 * R.exp (R.ofQ x4 * R.abs u + -(R.exp L4 * R.exp (R.abs u)))) (g u).re) :
    R.Le (α1 * (TQ L1 hl1 x1).re + α2 * (TQ L2 hl2 x2).re + α3 * (TQ L3 hl3 x3).re + α4 * (TQ L4 hl4 x4).re)
      (HInt g hUg hDg).re := by
  have hU10 := eE_locuc (vQ x1) (ofR (R.exp L1))
  have hU1 := locuc_cmul (ofR α1) hU10
  have hD10 := eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ x1)) hl1
  have hD1 := rdecay_cmul' (ofR α1) hD10
  have hU20 := eE_locuc (vQ x2) (ofR (R.exp L2))
  have hU2 := locuc_cmul (ofR α2) hU20
  have hD20 := eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ x2)) hl2
  have hD2 := rdecay_cmul' (ofR α2) hD20
  have hU30 := eE_locuc (vQ x3) (ofR (R.exp L3))
  have hU3 := locuc_cmul (ofR α3) hU30
  have hD30 := eE_rdecay (lam := ofR (R.exp L3)) (norm_le_cxM (vQ x3)) hl3
  have hD3 := rdecay_cmul' (ofR α3) hD30
  have hU40 := eE_locuc (vQ x4) (ofR (R.exp L4))
  have hU4 := locuc_cmul (ofR α4) hU40
  have hD40 := eE_rdecay (lam := ofR (R.exp L4)) (norm_le_cxM (vQ x4)) hl4
  have hD4 := rdecay_cmul' (ofR α4) hD40
  have hU12 := locuc_add hU1 hU2
  have hD12 := rdecay_add hD1 hD2
  have hU123 := locuc_add hU12 hU3
  have hD123 := rdecay_add hD12 hD3
  have hUs := locuc_add hU123 hU4
  have hDs := rdecay_add hD123 hD4
  have e := (eqv_trans (HInt_add hU123 hD123 hU4 hD4 hUs hDs) (add_respects (eqv_trans
    (HInt_add hU12 hD12 hU3 hD3 hU123 hD123) (add_respects (HInt_add hU1 hD1 hU2 hD2 hU12 hD12) (eqv_refl _)))
    (eqv_refl _))).1
  have hm := HInt_re_mono hUs hDs hUg hDg fun u hu => R.le_of_eqv_of_le
    (pt4_re hu L1 L2 L3 L4 x1 x2 x3 x4 α1 α2 α3 α4) (hpt u hu)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_of_eqv_of_le (R.eqv_symm e) hm)
  exact R.eqv_symm (R.add_respects (R.add_respects (R.add_respects (HI_cmulQ α1 L1 hl1 x1) (HI_cmulQ α2 L2 hl2 x2))
    (HI_cmulQ α3 L3 hl3 x3)) (HI_cmulQ α4 L4 hl4 x4))

/-- **`∫ g ≤ Σ αᵢ Tᵢ(xᵢ)`** (four terms) from the pointwise bound. -/
theorem lin4r {g : R → Cx} {ωg : Nat → Nat → Nat} {Kg : Nat} (hUg : LocUC g ωg) (hDg : RDecay g Kg)
    (L1 L2 L3 L4 : R) {K1 K2 K3 K4 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (hl3 : R.Le (R.ofQ (invSucc K3)) (R.exp L3))
    (hl4 : R.Le (R.ofQ (invSucc K4)) (R.exp L4)) (x1 x2 x3 x4 : Q) (α1 α2 α3 α4 : R)
    (hpt : ∀ u, R.Le (R.ofQ 0) u →
      R.Le (g u).re (α1 * R.exp (R.ofQ x1 * R.abs u + -(R.exp L1 * R.exp (R.abs u))) +
        α2 * R.exp (R.ofQ x2 * R.abs u + -(R.exp L2 * R.exp (R.abs u))) +
        α3 * R.exp (R.ofQ x3 * R.abs u + -(R.exp L3 * R.exp (R.abs u))) +
        α4 * R.exp (R.ofQ x4 * R.abs u + -(R.exp L4 * R.exp (R.abs u))))) :
    R.Le (HInt g hUg hDg).re
      (α1 * (TQ L1 hl1 x1).re + α2 * (TQ L2 hl2 x2).re + α3 * (TQ L3 hl3 x3).re + α4 * (TQ L4 hl4 x4).re) := by
  have hU10 := eE_locuc (vQ x1) (ofR (R.exp L1))
  have hU1 := locuc_cmul (ofR α1) hU10
  have hD10 := eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ x1)) hl1
  have hD1 := rdecay_cmul' (ofR α1) hD10
  have hU20 := eE_locuc (vQ x2) (ofR (R.exp L2))
  have hU2 := locuc_cmul (ofR α2) hU20
  have hD20 := eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ x2)) hl2
  have hD2 := rdecay_cmul' (ofR α2) hD20
  have hU30 := eE_locuc (vQ x3) (ofR (R.exp L3))
  have hU3 := locuc_cmul (ofR α3) hU30
  have hD30 := eE_rdecay (lam := ofR (R.exp L3)) (norm_le_cxM (vQ x3)) hl3
  have hD3 := rdecay_cmul' (ofR α3) hD30
  have hU40 := eE_locuc (vQ x4) (ofR (R.exp L4))
  have hU4 := locuc_cmul (ofR α4) hU40
  have hD40 := eE_rdecay (lam := ofR (R.exp L4)) (norm_le_cxM (vQ x4)) hl4
  have hD4 := rdecay_cmul' (ofR α4) hD40
  have hU12 := locuc_add hU1 hU2
  have hD12 := rdecay_add hD1 hD2
  have hU123 := locuc_add hU12 hU3
  have hD123 := rdecay_add hD12 hD3
  have hUs := locuc_add hU123 hU4
  have hDs := rdecay_add hD123 hD4
  have e := (eqv_trans (HInt_add hU123 hD123 hU4 hD4 hUs hDs) (add_respects (eqv_trans
    (HInt_add hU12 hD12 hU3 hD3 hU123 hD123) (add_respects (HInt_add hU1 hD1 hU2 hD2 hU12 hD12) (eqv_refl _)))
    (eqv_refl _))).1
  have hm := HInt_re_mono hUg hDg hUs hDs fun u hu => R.le_of_le_of_eqv (hpt u hu)
    (R.eqv_symm (pt4_re hu L1 L2 L3 L4 x1 x2 x3 x4 α1 α2 α3 α4))
  refine R.le_trans (R.le_of_le_of_eqv hm e) (R.le_of_eqv ?_)
  exact R.add_respects (R.add_respects (R.add_respects (HI_cmulQ α1 L1 hl1 x1) (HI_cmulQ α2 L2 hl2 x2))
    (HI_cmulQ α3 L3 hl3 x3)) (HI_cmulQ α4 L4 hl4 x4)

/-! ## 2. Telescoping differences `T(x) − T(y)` in `λ` -/

/-- **`(T₁(x) − T₂(x)) − (T₁(y) − T₂(y)) ≤ (λ₂ − λ₁)(T₁(x+1) − T₁(y+1))`** for `y ≤ x`. -/
theorem telD (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) {x y : Q} (hxy : Q.Le y x) :
    R.Le (R.ofQ 1 * (TQ L1 hl1 x).re + -(R.ofQ 1) * (TQ L2 hl2 x).re + -(R.ofQ 1) * (TQ L1 hl1 y).re +
        R.ofQ 1 * (TQ L2 hl2 y).re)
      ((R.exp L2 + -R.exp L1) * (TQ L1 hl1 (x + 1)).re + -(R.exp L2 + -R.exp L1) * (TQ L1 hl1 (y + 1)).re) := by
  have h := lin4 (locuc_add (locuc_cmul (ofR (R.exp L2 + -R.exp L1)) (eE_locuc (vQ (x + 1)) (ofR (R.exp L1))))
        (locuc_cmul (ofR (-(R.exp L2 + -R.exp L1))) (eE_locuc (vQ (y + 1)) (ofR (R.exp L1)))))
      (rdecay_add (rdecay_cmul' (ofR (R.exp L2 + -R.exp L1)) (eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ (x + 1))) hl1))
        (rdecay_cmul' (ofR (-(R.exp L2 + -R.exp L1))) (eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ (y + 1))) hl1)))
      L1 L2 L1 L2 hl1 hl2 hl1 hl2 x x y y (R.ofQ 1) (-(R.ofQ 1)) (-(R.ofQ 1)) (R.ofQ 1) fun u hu => by
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.add_respects
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L1) hu).1))
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (y + 1) (R.exp L1) hu).1))))
    have ht := R.abs_nonneg u
    generalize R.abs u = t at ht ⊢
    have hP : R.Le (R.ofQ 0) (R.exp (R.ofQ x * t) + -R.exp (R.ofQ y * t)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ y * t)] (e1 := .const 0)
        (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
        (R.add_le_add (R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le hxy) ht)) (R.le_refl _))
    have hT := tel_pt (A := R.exp L1 * R.exp t) (B := R.exp L2 * R.exp t) hP
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.add_respects (R.add_respects
      (R.mul_respects (R.eqv_refl _) (exp_split x t _)) (R.mul_respects (R.eqv_refl _) (exp_split x t _)))
      (R.mul_respects (R.eqv_refl _) (exp_split y t _))) (R.mul_respects (R.eqv_refl _) (exp_split y t _)))) ?_
    refine R.le_trans ?_ (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split1 x t _)))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split1 y t _)))))
    generalize R.exp (-(R.exp L1 * R.exp t)) = EA at hT ⊢
    generalize R.exp (-(R.exp L2 * R.exp t)) = EB at hT ⊢
    generalize R.exp (R.ofQ x * t) = X at hT ⊢
    generalize R.exp (R.ofQ y * t) = Y at hT ⊢
    generalize R.exp L1 = l1 at hT ⊢
    generalize R.exp L2 = l2 at hT ⊢
    generalize R.exp t = w at hT ⊢
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hT (R.le_of_eqv ?_))
    · exact RE.eqv [X, Y, EA, EB] (e1 := .add (.add (.add (.mul (.const 1) (.mul (.var 0) (.var 2)))
          (.mul (.neg (.const 1)) (.mul (.var 0) (.var 3)))) (.mul (.neg (.const 1)) (.mul (.var 1) (.var 2))))
          (.mul (.const 1) (.mul (.var 1) (.var 3))))
        (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 3))))
        fun v => by qrc
    · exact RE.eqv [X, Y, EA, l1, l2, w]
        (e1 := .mul (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.add (.mul (.var 4) (.var 5)) (.neg (.mul (.var 3) (.var 5)))))
        (e2 := .add (.mul (.add (.var 4) (.neg (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.var 5)))
          (.mul (.neg (.add (.var 4) (.neg (.var 3)))) (.mul (.mul (.var 1) (.var 2)) (.var 5))))
        fun v => by qrc
  exact R.le_trans h (R.le_of_eqv (HI2_re L1 L1 hl1 hl1 (x + 1) (y + 1) _ _))

/-- **`(λ₂ − λ₁)(T₂(x+1) − T₂(y+1)) ≤ (T₁(x) − T₂(x)) − (T₁(y) − T₂(y))`** for `y ≤ x`. -/
theorem telDL (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) {x y : Q} (hxy : Q.Le y x) :
    R.Le ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1)).re + -(R.exp L2 + -R.exp L1) * (TQ L2 hl2 (y + 1)).re)
      (R.ofQ 1 * (TQ L1 hl1 x).re + -(R.ofQ 1) * (TQ L2 hl2 x).re + -(R.ofQ 1) * (TQ L1 hl1 y).re +
        R.ofQ 1 * (TQ L2 hl2 y).re) := by
  have h := lin4r (locuc_add (locuc_cmul (ofR (R.exp L2 + -R.exp L1)) (eE_locuc (vQ (x + 1)) (ofR (R.exp L2))))
        (locuc_cmul (ofR (-(R.exp L2 + -R.exp L1))) (eE_locuc (vQ (y + 1)) (ofR (R.exp L2)))))
      (rdecay_add (rdecay_cmul' (ofR (R.exp L2 + -R.exp L1)) (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (x + 1))) hl2))
        (rdecay_cmul' (ofR (-(R.exp L2 + -R.exp L1))) (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (y + 1))) hl2)))
      L1 L2 L1 L2 hl1 hl2 hl1 hl2 x x y y (R.ofQ 1) (-(R.ofQ 1)) (-(R.ofQ 1)) (R.ofQ 1) fun u hu => by
    refine R.le_of_eqv_of_le (R.add_respects
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L2) hu).1))
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (y + 1) (R.exp L2) hu).1))) ?_
    have ht := R.abs_nonneg u
    generalize R.abs u = t at ht ⊢
    have hP : R.Le (R.ofQ 0) (R.exp (R.ofQ x * t) + -R.exp (R.ofQ y * t)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ y * t)] (e1 := .const 0)
        (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
        (R.add_le_add (R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le hxy) ht)) (R.le_refl _))
    have hT := tel_ptL (A := R.exp L1 * R.exp t) (B := R.exp L2 * R.exp t) hP
    refine R.le_trans ?_ (R.le_of_eqv (R.add_respects (R.add_respects (R.add_respects
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split x t _))) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split x t _))))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split y t _)))) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split y t _)))))
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) (exp_split1 x t _))
      (R.mul_respects (R.eqv_refl _) (exp_split1 y t _)))) ?_
    generalize R.exp (-(R.exp L1 * R.exp t)) = EA at hT ⊢
    generalize R.exp (-(R.exp L2 * R.exp t)) = EB at hT ⊢
    generalize R.exp (R.ofQ x * t) = X at hT ⊢
    generalize R.exp (R.ofQ y * t) = Y at hT ⊢
    generalize R.exp L1 = l1 at hT ⊢
    generalize R.exp L2 = l2 at hT ⊢
    generalize R.exp t = w at hT ⊢
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hT (R.le_of_eqv ?_))
    · exact RE.eqv [X, Y, EB, l1, l2, w]
        (e2 := .mul (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.add (.mul (.var 4) (.var 5)) (.neg (.mul (.var 3) (.var 5)))))
        (e1 := .add (.mul (.add (.var 4) (.neg (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.var 5)))
          (.mul (.neg (.add (.var 4) (.neg (.var 3)))) (.mul (.mul (.var 1) (.var 2)) (.var 5))))
        fun v => by qrc
    · exact RE.eqv [X, Y, EA, EB] (e2 := .add (.add (.add (.mul (.const 1) (.mul (.var 0) (.var 2)))
          (.mul (.neg (.const 1)) (.mul (.var 0) (.var 3)))) (.mul (.neg (.const 1)) (.mul (.var 1) (.var 2))))
          (.mul (.const 1) (.mul (.var 1) (.var 3))))
        (e1 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 3))))
        fun v => by qrc
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (HI2_re L2 L2 hl2 hl2 (x + 1) (y + 1) _ _))) h

/-! ## 3. On the grid of a scale -/

theorem sub_le_selfR {X Y : R} (h : R.Le (R.ofQ 0) Y) : R.Le (X + -Y) X :=
  R.le_trans (R.add_le_add (R.le_refl X) (R.neg_le_neg h)) (R.le_of_eqv (RE.eqv [X]
    (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc))

theorem q_pred1 (x : Q) : Q.Eqv (x + 1 + -1) x := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; ring

/-- `ε = 1/(2(k₂+1))`. -/
abbrev eps1 (k2 : Nat) : Q := invSucc (2 * k2 + 1)

theorem eps_le2 (k2 : Nat) : Q.Le (eps1 k2) (invSucc k2) := by
  unfold eps1 Q.Le invSucc; simp only; push_cast; omega

theorem neps_le2 (k2 : Nat) : Q.Le (-invSucc k2) (-eps1 k2) := by
  unfold eps1 Q.Le invSucc; simp only [neg_num, neg_den]; push_cast; omega

theorem eps_nn (k : Nat) : Q.Le (-invSucc k) (invSucc k) := by
  unfold Q.Le invSucc; simp only [neg_num, neg_den]; push_cast; omega


section Grid2

variable (sc : ScaleE) (g : GQ) (hg : g.Ok sc)
include hg

/-- `Tₘ(x)` on the grid. -/
abbrev TG (m : Nat) (x : Q) : R := (TQ (LbPE sc m) (hlamE sc g hg m) x).re

theorem TG_congr (m : Nat) {x y : Q} (h : Q.Eqv x y) : R.Eqv (TG sc g hg m x) (TG sc g hg m y) :=
  TQ_congr _ _ h

/-- `(λₘ₊₁ − λₘ) Tₘ(x+1) = (e^{−λₘ} + x Tₘ(x))/(m+1)`. -/
theorem stepU_val (m : Nat) (x : Q) :
    R.Eqv ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * TG sc g hg m (x + 1))
      (R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) + R.ofQ x * TG sc g hg m x)) := by
  have hr := TQ_rec (LbPE sc m) (hlamE sc g hg m) (x + 1)
  have ex := TG_congr sc g hg m (q_pred1 x)
  refine R.eqv_trans (R.mul_respects (lam_stepE sc g hg m) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [R.exp (LbPE sc m), TG sc g hg m (x + 1)]
    (e1 := .mul (.mul (.var 0) (.const (invSucc m))) (.var 1))
    (e2 := .mul (.const (invSucc m)) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
  refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
  exact R.mul_respects (R.ofQ_eqv (q_pred1 x)) ex

/-- `(λₘ₊₁ − λₘ) Tₘ₊₁(x+1) = (e^{−λₘ₊₁} + x Tₘ₊₁(x))/(m+2)`. -/
theorem stepL_val (m : Nat) (x : Q) :
    R.Eqv ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * TG sc g hg (m + 1) (x + 1))
      (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * TG sc g hg (m + 1) x)) := by
  have hr := TQ_rec (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)
  have ex := TG_congr sc g hg (m + 1) (q_pred1 x)
  refine R.eqv_trans (R.mul_respects (lam_stepLE sc g hg m) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [R.exp (LbPE sc (m + 1)), TG sc g hg (m + 1) (x + 1)]
    (e1 := .mul (.mul (.var 0) (.const (invSucc (m + 1)))) (.var 1))
    (e2 := .mul (.const (invSucc (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
  refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
  exact R.mul_respects (R.ofQ_eqv (q_pred1 x)) ex

/-- **`Dₘ ≤ Dₘ₊₁ + (x Tₘ(x) − y Tₘ(y))/(m+1)`**, `Dₘ = Tₘ(x) − Tₘ(y)`, `y ≤ x`. -/
theorem telDE (m : Nat) {x y : Q} (hxy : Q.Le y x) :
    R.Le (TG sc g hg m x + -TG sc g hg m y)
      (TG sc g hg (m + 1) x + -TG sc g hg (m + 1) y +
        R.ofQ (invSucc m) * (R.ofQ x * TG sc g hg m x + -(R.ofQ y * TG sc g hg m y))) := by
  have h := telD (LbPE sc m) (LbPE sc (m + 1)) (hlamE sc g hg m) (hlamE sc g hg (m + 1)) hxy
  have ex := stepU_val sc g hg m x
  have ey := stepU_val sc g hg m y
  change R.Le (R.ofQ 1 * TG sc g hg m x + -(R.ofQ 1) * TG sc g hg (m + 1) x + -(R.ofQ 1) * TG sc g hg m y +
    R.ofQ 1 * TG sc g hg (m + 1) y) ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * TG sc g hg m (x + 1) +
    -(R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * TG sc g hg m (y + 1)) at h
  generalize (R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) = Δ at h ex ey
  generalize TG sc g hg m (x + 1) = A1 at h ex
  generalize TG sc g hg m (y + 1) = B1 at h ey
  generalize TG sc g hg m x = Ax at h ex ⊢
  generalize TG sc g hg m y = Ay at h ey ⊢
  generalize TG sc g hg (m + 1) x = Bx at h ⊢
  generalize TG sc g hg (m + 1) y = By at h ⊢
  generalize R.exp (-R.exp (LbPE sc m)) = E at ex ey
  have h2 : R.Le (Ax + -Ay + -(Bx + -By)) (Δ * A1 + -(Δ * B1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [Ax, Ay, Bx, By] (e1 := .add (.add (.var 0) (.neg (.var 1)))
      (.neg (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.add (.mul (.const 1) (.var 0)) (.mul (.neg (.const 1)) (.var 2)))
        (.mul (.neg (.const 1)) (.var 1))) (.mul (.const 1) (.var 3))) fun v => by qrc))
      (R.le_trans h (R.le_of_eqv (RE.eqv [Δ, A1, B1] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.var 2)))
        (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) fun v => by qrc)))
  have h3 := R.le_trans h2 (R.le_of_eqv (R.add_respects ex (R.neg_respects ey)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [Ax, Ay, Bx, By] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .add (.add (.var 2) (.neg (.var 3))) (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3))))))
    fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) h3) (R.le_of_eqv ?_))
  exact RE.eqv [Ax, Ay, Bx, By, E] (e1 := .add (.add (.var 2) (.neg (.var 3)))
      (.add (.mul (.const (invSucc m)) (.add (.var 4) (.mul (.const x) (.var 0))))
        (.neg (.mul (.const (invSucc m)) (.add (.var 4) (.mul (.const y) (.var 1)))))))
    (e2 := .add (.add (.var 2) (.neg (.var 3))) (.mul (.const (invSucc m))
      (.add (.mul (.const x) (.var 0)) (.neg (.mul (.const y) (.var 1)))))) fun v => by qrc

/-- **`Dₘ ≥ Dₘ₊₁ + (x Tₘ₊₁(x) − y Tₘ₊₁(y))/(m+2)`**, `Dₘ = Tₘ(x) − Tₘ(y)`, `y ≤ x`. -/
theorem telDLE (m : Nat) {x y : Q} (hxy : Q.Le y x) :
    R.Le (TG sc g hg (m + 1) x + -TG sc g hg (m + 1) y +
        R.ofQ (invSucc (m + 1)) * (R.ofQ x * TG sc g hg (m + 1) x + -(R.ofQ y * TG sc g hg (m + 1) y)))
      (TG sc g hg m x + -TG sc g hg m y) := by
  have h := telDL (LbPE sc m) (LbPE sc (m + 1)) (hlamE sc g hg m) (hlamE sc g hg (m + 1)) hxy
  have ex := stepL_val sc g hg m x
  have ey := stepL_val sc g hg m y
  change R.Le ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * TG sc g hg (m + 1) (x + 1) +
    -(R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * TG sc g hg (m + 1) (y + 1))
    (R.ofQ 1 * TG sc g hg m x + -(R.ofQ 1) * TG sc g hg (m + 1) x + -(R.ofQ 1) * TG sc g hg m y +
    R.ofQ 1 * TG sc g hg (m + 1) y) at h
  generalize (R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) = Δ at h ex ey
  generalize TG sc g hg (m + 1) (x + 1) = A1 at h ex
  generalize TG sc g hg (m + 1) (y + 1) = B1 at h ey
  generalize TG sc g hg m x = Ax at h ⊢
  generalize TG sc g hg m y = Ay at h ⊢
  generalize TG sc g hg (m + 1) x = Bx at h ex ⊢
  generalize TG sc g hg (m + 1) y = By at h ey ⊢
  generalize R.exp (-R.exp (LbPE sc (m + 1))) = E at ex ey
  have h2 : R.Le (Δ * A1 + -(Δ * B1)) (Ax + -Ay + -(Bx + -By)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [Δ, A1, B1] (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.var 2)))
        (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) fun v => by qrc))
      (R.le_trans h (R.le_of_eqv (RE.eqv [Ax, Ay, Bx, By] (e2 := .add (.add (.var 0) (.neg (.var 1)))
      (.neg (.add (.var 2) (.neg (.var 3)))))
      (e1 := .add (.add (.add (.mul (.const 1) (.var 0)) (.mul (.neg (.const 1)) (.var 2)))
        (.mul (.neg (.const 1)) (.var 1))) (.mul (.const 1) (.var 3))) fun v => by qrc)))
  have h3 := R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_respects ex (R.neg_respects ey)))) h2
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (Bx + -By)) h3) (R.le_of_eqv ?_))
  · exact RE.eqv [Ax, Ay, Bx, By, E] (e2 := .add (.add (.var 2) (.neg (.var 3)))
        (.add (.mul (.const (invSucc (m + 1))) (.add (.var 4) (.mul (.const x) (.var 2))))
          (.neg (.mul (.const (invSucc (m + 1))) (.add (.var 4) (.mul (.const y) (.var 3)))))))
      (e1 := .add (.add (.var 2) (.neg (.var 3))) (.mul (.const (invSucc (m + 1)))
        (.add (.mul (.const x) (.var 2)) (.neg (.mul (.const y) (.var 3)))))) fun v => by qrc
  · exact RE.eqv [Ax, Ay, Bx, By] (e2 := .add (.var 0) (.neg (.var 1)))
      (e1 := .add (.add (.var 2) (.neg (.var 3))) (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3))))))
      fun v => by qrc

/-! ## 4. The rational tables -/

/-- `e^{−λₘ₊₁} = e^{−λₘ} e^{−λ₀}`. -/
theorem expNegLam_succ (m : Nat) :
    R.Eqv (R.exp (-R.exp (LbPE sc (m + 1)))) (R.exp (-R.exp (LbPE sc m)) * R.exp (-R.exp (LbPE sc 0))) := by
  refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
  refine R.eqv_trans (R.neg_respects (expLbE sc g hg (m + 1))) (R.eqv_trans ?_ (R.add_respects
    (R.neg_respects (R.eqv_symm (expLbE sc g hg m))) (R.neg_respects (R.eqv_symm (expLbE sc g hg 0)))))
  exact RE.eqv [R.exp lB, R.exp (-sc.ℓ)] (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1 + 1))))))
    (e2 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1))))))
      (.neg (.mul (.var 0) (.mul (.var 1) (.const (mq (0 + 1))))))) fun v => by qrc

/-- The rational tables, as functions of the index. -/
structure Tabs2 where
  PU : Nat → Q
  PL : Nat → Q
  U1 : Nat → Q
  L1 : Nat → Q
  U2 : Nat → Q
  L2 : Nat → Q
  DU : Nat → Q
  DL : Nat → Q

/-- The local checks of one row `m < M`. -/
structure Row2 (g : GQ) (r e0 : Q) (k2 : Nat) (t : Tabs2) (m : Nat) : Prop where
  pus : Q.Le (t.PU m * r) (t.PU (m + 1))
  pls : Q.Le (t.PL (m + 1)) (t.PL m * e0)
  hU1 : Q.Le (t.U1 (m + 1) + invSucc m * (t.PU m + eps1 k2 * (UmE g m * t.PU m))) (t.U1 m)
  hL1 : Q.Le (t.L1 m) (t.L1 (m + 1) + invSucc (m + 1) * (t.PL (m + 1) + -(eps1 k2 * (UmE g (m + 1) * t.PU (m + 1)))))
  hU2 : Q.Le (t.U2 (m + 1) + invSucc m * (t.PU m + invSucc k2 * (UmE g m * t.PU m))) (t.U2 m)
  hL2 : Q.Le (t.L2 m) (t.L2 (m + 1) + invSucc (m + 1) * (t.PL (m + 1) + -(invSucc k2 * (UmE g (m + 1) * t.PU (m + 1)))))
  hDU : Q.Le (t.DU (m + 1) + invSucc m * (invSucc k2 * t.U2 m + -(eps1 k2 * t.L1 m))) (t.DU m)
  hDL : Q.Le (t.DL m) (t.DL (m + 1) + invSucc (m + 1) * (invSucc k2 * t.L2 (m + 1) + -(eps1 k2 * t.U1 (m + 1))))

/-- The tables' hypotheses: the rows `m < M` and the ends. -/
structure Tabs2.Ok (g : GQ) (r e0 : Q) (k2 M : Nat) (t : Tabs2) : Prop where
  row : ∀ m, m < M → Row2 g r e0 k2 t m
  pu0 : Q.Le r (t.PU 0)
  pl0 : Q.Le (t.PL 0) e0
  hU1e : Q.Le (UmE g M * t.PU M) (t.U1 M)
  hL1e : Q.Le (t.L1 M) 0
  hU2e : Q.Le (UmE g M * t.PU M) (t.U2 M)
  hL2e : Q.Le (t.L2 M) 0
  hDUe : Q.Le (UmE g M * t.PU M) (t.DU M)
  hDLe : Q.Le (t.DL M) 0

variable {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
  (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0)
  {k2 M : Nat} {t : Tabs2} (ht : t.Ok g r e0 k2 M)
include hG hr he0 he00 ht

/-- `e^{−λₘ} ≤ PUₘ`. -/
theorem powU2 : ∀ m, m ≤ M → R.Le (R.exp (-R.exp (LbPE sc m))) (R.ofQ (t.PU m))
  | 0, _ => R.le_trans (R.le_trans (epsUE sc g hg hG hr 0) (R.le_of_eqv (RE.eqv [] (e1 := .const (pwQ r (0 + 1)))
      (e2 := .const r) fun v => by unfold pwQ pwQ; qrc))) (R.ofQ_le ht.pu0)
  | m + 1, hm => by
    have ih := powU2 m (by omega)
    have h0 := R.le_trans (epsUE sc g hg hG hr 0) (R.le_of_eqv (RE.eqv [] (e1 := .const (pwQ r (0 + 1)))
      (e2 := .const r) fun v => by unfold pwQ pwQ; qrc))
    refine R.le_trans (R.le_of_eqv (expNegLam_succ sc g hg m)) (R.le_trans (rmul_le2 ih h0
      (R.le_trans (R.exp_nonneg _) ih) (R.exp_nonneg _)) ?_)
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _))) (R.ofQ_le (ht.row m (by omega)).pus)

/-- `PLₘ ≤ e^{−λₘ}`. -/
theorem powL2 : ∀ m, m ≤ M → R.Le (R.ofQ (t.PL m)) (R.exp (-R.exp (LbPE sc m)))
  | 0, _ => R.le_trans (R.ofQ_le ht.pl0) he0
  | m + 1, hm => by
    have ih := powL2 m (by omega)
    refine R.le_trans (R.ofQ_le (ht.row m (by omega)).pls) (R.le_trans (R.le_of_eqv (ofQ_mulG _ _))
      (R.le_trans (rmul_le2 ih he0 (R.exp_nonneg _) (R.ofQ_le he00)) (R.le_of_eqv (R.eqv_symm (expNegLam_succ sc g hg m)))))

theorem TG_le_one2 (m : Nat) (hm : m ≤ M) {x : Q} (hx : Q.Le x 1) :
    R.Le (TG sc g hg m x) (R.ofQ (UmE g m * t.PU m)) :=
  R.le_trans (TQ_mono _ _ hx) (R.le_trans (R.le_of_eqv (TQ1 _ _)) (R.le_trans (rmul_le2 (iotaUE sc g hg m)
    (powU2 sc g hg hG hr he0 he00 ht m hm) (R.ofQ_le (UmE_nonneg sc g hg m)) (R.exp_nonneg _))
    (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _)))))

/-- **The upper chain** `Tₘ(1/(k+1)) ≤ Uₘ`, for a table `U` with local checks. -/
theorem chainU2 (k : Nat) (U : Nat → Q)
    (hc : ∀ m, m < M → Q.Le (U (m + 1) + invSucc m * (t.PU m + invSucc k * (UmE g m * t.PU m))) (U m))
    (he : Q.Le (UmE g M * t.PU M) (U M)) :
    ∀ d, d ≤ M → R.Le (TG sc g hg (M - d) (invSucc k)) (R.ofQ (U (M - d)))
  | 0, _ => R.le_trans (TG_le_one2 sc g hg hG hr he0 he00 ht M (Nat.le_refl _) (invSucc_le1 k)) (R.ofQ_le he)
  | d + 1, hd => by
    have ih := chainU2 k U hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have h := telUE sc g hg m (invSucc k)
    have h1 := TG_le_one2 sc g hg hG hr he0 he00 ht m (by omega) (invSucc_le1 k)
    have hE := powU2 sc g hg hG hr he0 he00 ht m (by omega)
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc m) := invSucc_nonneg _
    refine R.le_trans h (R.le_trans ?_ (R.ofQ_le (hc m (by omega))))
    refine R.le_trans (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') (R.add_le_add hE
      (R.mul_le_mul_left' (R.ofQ_le hk) h1)))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (U (m + 1))) (.mul (.const (invSucc m)) (.add (.const (t.PU m))
      (.mul (.const (invSucc k)) (.const (UmE g m * t.PU m))))))
      (e2 := .const (U (m + 1) + invSucc m * (t.PU m + invSucc k * (UmE g m * t.PU m))))
      fun _ => Q.eqv_refl _

/-- **The lower chain** `Tₘ(−1/(k+1)) ≥ Lₘ`, for a table `L` with local checks. -/
theorem chainL2 (k : Nat) (L : Nat → Q)
    (hc : ∀ m, m < M → Q.Le (L m) (L (m + 1) + invSucc (m + 1) * (t.PL (m + 1) +
      -(invSucc k * (UmE g (m + 1) * t.PU (m + 1))))))
    (he : Q.Le (L M) 0) :
    ∀ d, d ≤ M → R.Le (R.ofQ (L (M - d))) (TG sc g hg (M - d) (-invSucc k))
  | 0, _ => R.le_trans (R.ofQ_le he) (TQ_nonneg _ _ _)
  | d + 1, hd => by
    have ih := chainL2 k L hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have h := telLE sc g hg m (-invSucc k)
    have h1 := TG_le_one2 sc g hg hG hr he0 he00 ht (m + 1) (by omega) (ninvSucc_le1 k)
    have hE := powL2 sc g hg hG hr he0 he00 ht (m + 1) (by omega)
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    refine R.le_trans (R.ofQ_le (hc m (by omega))) (R.le_trans ?_ h)
    change R.Le _ (TG sc g hg (m + 1) (-invSucc k) + R.ofQ (invSucc (m + 1)) *
      (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ (-invSucc k) * TG sc g hg (m + 1) (-invSucc k)))
    generalize TG sc g hg (m + 1) (-invSucc k) = B at ih h1 ⊢
    have h2 : R.Le (R.ofQ (t.PL (m + 1)) + -(R.ofQ (invSucc k) * R.ofQ (UmE g (m + 1) * t.PU (m + 1))))
        (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ (-invSucc k) * B) :=
      R.le_trans (R.add_le_add hE (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk) h1))) (R.le_of_eqv
        (RE.eqv [R.exp (-R.exp (LbPE sc (m + 1))), B] (e1 := .add (.var 0) (.neg (.mul (.const (invSucc k))
          (.var 1)))) (e2 := .add (.var 0) (.mul (.const (-invSucc k)) (.var 1))) fun v => by qrc))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') h2))
    exact RE.eqv [] (e1 := .const (L (m + 1) + invSucc (m + 1) * (t.PL (m + 1) +
        -(invSucc k * (UmE g (m + 1) * t.PU (m + 1))))))
      (e2 := .add (.const (L (m + 1))) (.mul (.const (invSucc (m + 1))) (.add (.const (t.PL (m + 1)))
        (.neg (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * t.PU (m + 1))))))))
      fun _ => Q.eqv_refl _

theorem T1U (m : Nat) (hm : m ≤ M) : R.Le (TG sc g hg m (eps1 k2)) (R.ofQ (t.U1 m)) := by
  have h := chainU2 sc g hg hG hr he0 he00 ht (2 * k2 + 1) t.U1 (fun m hm => (ht.row m hm).hU1) ht.hU1e (M - m) (by omega)
  rwa [show M - (M - m) = m by omega] at h

theorem T2U (m : Nat) (hm : m ≤ M) : R.Le (TG sc g hg m (invSucc k2)) (R.ofQ (t.U2 m)) := by
  have h := chainU2 sc g hg hG hr he0 he00 ht k2 t.U2 (fun m hm => (ht.row m hm).hU2) ht.hU2e (M - m) (by omega)
  rwa [show M - (M - m) = m by omega] at h

theorem T1L (m : Nat) (hm : m ≤ M) : R.Le (R.ofQ (t.L1 m)) (TG sc g hg m (-eps1 k2)) := by
  have h := chainL2 sc g hg hG hr he0 he00 ht (2 * k2 + 1) t.L1 (fun m hm => (ht.row m hm).hL1) ht.hL1e
    (M - m) (by omega)
  rwa [show M - (M - m) = m by omega] at h

theorem T2L (m : Nat) (hm : m ≤ M) : R.Le (R.ofQ (t.L2 m)) (TG sc g hg m (-invSucc k2)) := by
  have h := chainL2 sc g hg hG hr he0 he00 ht k2 t.L2 (fun m hm => (ht.row m hm).hL2) ht.hL2e (M - m) (by omega)
  rwa [show M - (M - m) = m by omega] at h

/-- **The `D⁺` chain**: `Tₘ(2ε) − Tₘ(ε) ≤ DUₘ`. -/
theorem chainDU : ∀ d, d ≤ M →
    R.Le (TG sc g hg (M - d) (invSucc k2) + -TG sc g hg (M - d) (eps1 k2)) (R.ofQ (t.DU (M - d)))
  | 0, _ => by
    rw [Nat.sub_zero]
    have h1 := TG_le_one2 sc g hg hG hr he0 he00 ht M (Nat.le_refl _) (invSucc_le1 k2)
    have h0 := TQ_nonneg (LbPE sc M) (hlamE sc g hg M) (eps1 k2)
    exact R.le_trans (sub_le_selfR h0) (R.le_trans h1 (R.ofQ_le ht.hDUe))
  | d + 1, hd => by
    have ih := chainDU d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have h := telDE sc g hg m (eps_le2 k2)
    have hU := T2U sc g hg hG hr he0 he00 ht m (by omega)
    have hL := R.le_trans (T1L sc g hg hG hr he0 he00 ht m (by omega)) (TQ_mono _ _ (eps_nn (2 * k2 + 1)))
    have hrow := (ht.row m (by omega)).hDU
    refine R.le_trans h (R.le_trans ?_ (R.ofQ_le hrow))
    have hk : Q.Le 0 (invSucc k2) := invSucc_nonneg _
    have hk1 : Q.Le 0 (eps1 k2) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc m) := invSucc_nonneg _
    refine R.le_trans (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') (R.add_le_add
      (R.mul_le_mul_left' (R.ofQ_le hk) hU) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk1) hL))))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (t.DU (m + 1))) (.mul (.const (invSucc m)) (.add (.mul (.const (invSucc k2))
      (.const (t.U2 m))) (.neg (.mul (.const (eps1 k2)) (.const (t.L1 m)))))))
      (e2 := .const (t.DU (m + 1) + invSucc m * (invSucc k2 * t.U2 m + -(eps1 k2 * t.L1 m)))) fun _ => Q.eqv_refl _

/-- **The `D⁻` chain**: `DLₘ ≤ Tₘ(−ε) − Tₘ(−2ε)`. -/
theorem chainDL : ∀ d, d ≤ M →
    R.Le (R.ofQ (t.DL (M - d))) (TG sc g hg (M - d) (-eps1 k2) + -TG sc g hg (M - d) (-invSucc k2))
  | 0, _ => by
    rw [Nat.sub_zero]
    have h0 := TQ_mono (LbPE sc M) (hlamE sc g hg M) (neps_le2 k2)
    refine R.le_trans (R.ofQ_le ht.hDLe) ?_
    change R.Le (R.ofQ 0) (TG sc g hg M (-eps1 k2) + -TG sc g hg M (-invSucc k2))
    change R.Le (TG sc g hg M (-invSucc k2)) (TG sc g hg M (-eps1 k2)) at h0
    generalize TG sc g hg M (-eps1 k2) = X at h0 ⊢
    generalize TG sc g hg M (-invSucc k2) = Y at h0 ⊢
    exact R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
      (R.add_le_add h0 (R.le_refl _))
  | d + 1, hd => by
    have ih := chainDL d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have h := telDLE sc g hg m (neps_le2 k2)
    have hL := T2L sc g hg hG hr he0 he00 ht (m + 1) (by omega)
    have hU := R.le_trans (TQ_mono (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (eps_nn (2 * k2 + 1)))
      (T1U sc g hg hG hr he0 he00 ht (m + 1) (by omega))
    have hrow := (ht.row m (by omega)).hDL
    refine R.le_trans (R.ofQ_le hrow) (R.le_trans ?_ h)
    have hk : Q.Le 0 (invSucc k2) := invSucc_nonneg _
    have hk1 : Q.Le 0 (eps1 k2) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    change R.Le _ (TG sc g hg (m + 1) (-eps1 k2) + -TG sc g hg (m + 1) (-invSucc k2) + R.ofQ (invSucc (m + 1)) *
      (R.ofQ (-eps1 k2) * TG sc g hg (m + 1) (-eps1 k2) + -(R.ofQ (-invSucc k2) * TG sc g hg (m + 1) (-invSucc k2))))
    change R.Le (TG sc g hg (m + 1) (-eps1 k2)) (R.ofQ (t.U1 (m + 1))) at hU
    generalize TG sc g hg (m + 1) (-eps1 k2) = X at ih hU ⊢
    generalize TG sc g hg (m + 1) (-invSucc k2) = Y at ih hL ⊢
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') (R.add_le_add
      (R.mul_le_mul_left' (R.ofQ_le hk) hL) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk1) hU))))) (R.le_of_eqv ?_))
    · exact RE.eqv [] (e2 := .add (.const (t.DL (m + 1))) (.mul (.const (invSucc (m + 1))) (.add (.mul (.const (invSucc k2))
        (.const (t.L2 (m + 1)))) (.neg (.mul (.const (eps1 k2)) (.const (t.U1 (m + 1))))))))
        (e1 := .const (t.DL (m + 1) + invSucc (m + 1) * (invSucc k2 * t.L2 (m + 1) + -(eps1 k2 * t.U1 (m + 1)))))
        fun _ => Q.eqv_refl _
    · exact RE.eqv [X, Y] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.const (invSucc (m + 1)))
          (.add (.mul (.const (invSucc k2)) (.var 1)) (.neg (.mul (.const (eps1 k2)) (.var 0))))))
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.const (invSucc (m + 1)))
          (.add (.mul (.const (-eps1 k2)) (.var 0)) (.neg (.mul (.const (-invSucc k2)) (.var 1)))))) fun v => by qrc

theorem DU_le (m : Nat) (hm : m ≤ M) :
    R.Le (TG sc g hg m (invSucc k2) + -TG sc g hg m (eps1 k2)) (R.ofQ (t.DU m)) := by
  have h := chainDU sc g hg hG hr he0 he00 ht (M - m) (by omega)
  rwa [show M - (M - m) = m by omega] at h

theorem DL_le (m : Nat) (hm : m ≤ M) :
    R.Le (R.ofQ (t.DL m)) (TG sc g hg m (-eps1 k2) + -TG sc g hg m (-invSucc k2)) := by
  have h := chainDL sc g hg hG hr he0 he00 ht (M - m) (by omega)
  rwa [show M - (M - m) = m by omega] at h

/-- `e^{−λ_{M+d}} ≤ PU_M r^d`. -/
theorem powT2 : ∀ d, R.Le (R.exp (-R.exp (LbPE sc (M + d)))) (R.ofQ (t.PU M * pwQ r d))
  | 0 => R.le_trans (powU2 sc g hg hG hr he0 he00 ht M (Nat.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .const (t.PU M)) (e2 := .const (t.PU M * pwQ r 0)) fun v => by unfold pwQ; qrc))
  | d + 1 => by
    have ih := powT2 d
    have h0 := R.le_trans (epsUE sc g hg hG hr 0) (R.le_of_eqv (RE.eqv [] (e1 := .const (pwQ r (0 + 1)))
      (e2 := .const r) fun v => by unfold pwQ pwQ; qrc))
    refine R.le_trans (R.le_of_eqv (expNegLam_succ sc g hg (M + d))) (R.le_trans (rmul_le2 ih h0
      (R.le_trans (R.exp_nonneg _) ih) (R.exp_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (t.PU M * pwQ r d)) (.const r)) (e2 := .const (t.PU M * (pwQ r d * r)))
      fun v => by qrc

end Grid2

theorem sub_nonnegR {X Y : R} (h : R.Le Y X) : R.Le (R.ofQ 0) (X + -Y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

/-! ## 5. The terms `∫ c u² e^{u − λₘeᵘ}` -/

section Cert2

variable (sc : ScaleE) (g : GQ) (hg : g.Ok sc) (c : Nat → Int) {B : Nat} (hc : CBd c B)
include hg

theorem termLin2nd (m : Nat) (x1 x2 x3 x4 : Q) (α1 α2 α3 α4 : R)
    (hpt : ∀ t Y : R, R.Le (R.ofQ 0) t →
      R.Le (α1 * R.exp (R.ofQ x1 * t + -Y) + α2 * R.exp (R.ofQ x2 * t + -Y) + α3 * R.exp (R.ofQ x3 * t + -Y) +
        α4 * R.exp (R.ofQ x4 * t + -Y)) (R.ofQ (ofInt (c (m + 1))) * (t * (t * R.exp (t + -Y))))) :
    R.Le (α1 * TG sc g hg m x1 + α2 * TG sc g hg m x2 + α3 * TG sc g hg m x3 + α4 * TG sc g hg m x4)
      (termD2PE sc c hc m).re :=
  lin4 (gD2PE_locuc sc hc m) (rdecay_m (gD2PE_tpb sc hc) m) _ _ _ _ (hlamE sc g hg m) (hlamE sc g hg m)
    (hlamE sc g hg m) (hlamE sc g hg m) x1 x2 x3 x4 α1 α2 α3 α4 fun u hu =>
    R.le_of_le_of_eqv (hpt (R.abs u) (R.exp (LbPE sc m) * R.exp (R.abs u)) (R.abs_nonneg u))
      (R.eqv_symm (gD2PE_real sc c m u).1)

/-- **`c(m+1) ≥ −t ⇒ term ≥ −t · 2K ιₘ (Tₘ(2ε) − Tₘ(ε))`**, `K = 2(k₂+1)`, `ε = 1/K`. -/
theorem termNeg2 (m t0 k2 : Nat) (hct : -((t0 : Nat) : Int) ≤ c (m + 1)) :
    R.Le (-(R.ofQ (mq t0) * (R.ofQ (mq (2 * (2 * k2 + 1 + 1))) * (R.exp (-LbPE sc m) *
      (TG sc g hg m (invSucc k2) + -TG sc g hg m (eps1 k2))))))
      (termD2PE sc c hc m).re := by
  have hL := termLin2nd sc g hg c hc m 1 (1 + eps1 k2) (1 + invSucc k2) 1
    (R.ofQ (-(mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))))
    (R.ofQ (mq 2 * (mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))))
    (R.ofQ (-(mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (R.ofQ 0) fun s Y hs => by
      have hX := R.exp_nonneg (s + -Y)
      have e1 : R.Eqv (R.exp (R.ofQ 1 * s + -Y)) (R.exp (s + -Y)) :=
        R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.var 1)))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
      have e2 : R.Eqv (R.exp (R.ofQ (1 + eps1 k2) * s + -Y)) (R.exp (R.ofQ (eps1 k2) * s) * R.exp (s + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const (1 + eps1 k2)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.mul (.const (eps1 k2)) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.exp_add _ _)
      have e3 : R.Eqv (R.exp (R.ofQ (1 + invSucc k2) * s + -Y))
          (R.exp (R.ofQ (eps1 k2) * s) * R.exp (R.ofQ (eps1 k2) * s) * R.exp (s + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const (1 + invSucc k2)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.add (.mul (.const (eps1 k2)) (.var 0)) (.mul (.const (eps1 k2)) (.var 0)))
            (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))
      have h1 := one_add_le_exp' (R.ofQ (eps1 k2) * s)
      have h2 : R.Le s (R.ofQ (mq (2 * k2 + 1 + 1)) * (R.exp (R.ofQ (eps1 k2) * s) + -R.ofQ 1)) := by
        refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .var 0) (e2 := .mul (.const (mq (2 * k2 + 1 + 1)))
          (.add (.add (.const 1) (.mul (.const (eps1 k2)) (.var 0))) (.neg (.const 1)))) fun v => by qrc))
          (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add h1 (R.le_refl _)))
      have hsq := rmul_le2 h2 h2 (R.le_trans hs h2) hs
      have h3 := R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg t0)) (R.mul_le_mul_nonneg hsq hX))
      have hq : Q.Le (-mq t0) (ofInt (c (m + 1))) := by
        unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
      have h4 := R.mul_le_mul_nonneg (R.ofQ_le hq) hX
      have h5 := R.mul_le_mul_nonneg h4 (R.mul_nonneg hs hs)
      refine R.le_trans (R.le_of_eqv (R.add_respects (R.add_respects (R.add_respects
        (R.mul_respects (R.eqv_refl _) e1) (R.mul_respects (R.eqv_refl _) e2)) (R.mul_respects (R.eqv_refl _) e3))
        (R.mul_respects (R.eqv_refl _) e1))) ?_
      generalize R.exp (s + -Y) = X at hX h3 h4 h5 ⊢
      generalize R.exp (R.ofQ (eps1 k2) * s) = P at h2 hsq h3 ⊢
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_trans (R.le_of_eqv ?_) (R.le_trans h5 (R.le_of_eqv ?_))))
      · exact RE.eqv [X, P]
          (e1 := .add (.add (.add (.mul (.const (-(mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.var 0))
            (.mul (.const (mq 2 * (mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.mul (.var 1) (.var 0))))
            (.mul (.const (-(mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.mul (.mul (.var 1) (.var 1)) (.var 0))))
            (.mul (.const 0) (.var 0)))
          (e2 := .neg (.mul (.const (mq t0)) (.mul (.mul (.mul (.const (mq (2 * k2 + 1 + 1))) (.add (.var 1) (.neg (.const 1))))
            (.mul (.const (mq (2 * k2 + 1 + 1))) (.add (.var 1) (.neg (.const 1))))) (.var 0)))) fun v => by qrc
      · exact RE.eqv [s, X] (e1 := .neg (.mul (.const (mq t0)) (.mul (.mul (.var 0) (.var 0)) (.var 1))))
          (e2 := .mul (.mul (.const (-mq t0)) (.var 1)) (.mul (.var 0) (.var 0))) fun v => by qrc
      · exact RE.eqv [s, X] (e1 := .mul (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.mul (.var 0) (.var 0)))
          (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.mul (.var 0) (.var 1)))) fun v => by qrc
  have hd1 := TQ_diff (LbPE sc m) (hlamE sc g hg m) (eps1 k2)
  have hd2 := TQ_diff (LbPE sc m) (hlamE sc g hg m) (invSucc k2)
  refine R.le_trans (R.le_of_eqv ?_) hL
  unfold TG
  change R.Eqv _ (_ * (TQ (LbPE sc m) (hlamE sc g hg m) 1).re + _ * (TQ (LbPE sc m) (hlamE sc g hg m) (1 + eps1 k2)).re +
    _ * (TQ (LbPE sc m) (hlamE sc g hg m) (1 + invSucc k2)).re + _ * (TQ (LbPE sc m) (hlamE sc g hg m) 1).re)
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (1 + eps1 k2)).re = A1 at hd1 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (1 + invSucc k2)).re = A2 at hd2 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) 1).re = C at hd1 hd2 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (eps1 k2)).re = T1 at hd1 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (invSucc k2)).re = T2 at hd2 ⊢
  generalize R.exp (-LbPE sc m) = I at hd1 hd2 ⊢
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [A1, A2, C]
    (e1 := .add (.add (.add (.mul (.const (-(mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.var 2))
      (.mul (.const (mq 2 * (mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.var 0)))
      (.mul (.const (-(mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.var 1))) (.mul (.const 0) (.var 2)))
    (e2 := .add (.mul (.const (mq 2 * (mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.add (.var 0) (.neg (.var 2))))
      (.neg (.mul (.const (mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))) (.add (.var 1) (.neg (.var 2))))))
    fun v => by qrc)
    (R.add_respects (R.mul_respects (R.eqv_refl _) hd1) (R.neg_respects (R.mul_respects (R.eqv_refl _) hd2)))))
  exact RE.eqv [I, T1, T2] (e1 := .neg (.mul (.const (mq t0)) (.mul (.const (mq (2 * (2 * k2 + 1 + 1))))
      (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))))
    (e2 := .add (.mul (.const (mq 2 * (mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))))
        (.mul (.var 0) (.mul (.const (eps1 k2)) (.var 1))))
      (.neg (.mul (.const (mq t0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))
        (.mul (.var 0) (.mul (.const (invSucc k2)) (.var 2)))))) fun v => by qrc

/-- **`c(m+1) ≥ s ≥ 0 ⇒ term ≥ s · 2K ιₘ (Tₘ(−ε) − Tₘ(−2ε))`**. -/
theorem termPos2 (m s0 k2 : Nat) (hct : ((s0 : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (mq s0) * (R.ofQ (mq (2 * (2 * k2 + 1 + 1))) * (R.exp (-LbPE sc m) *
      (TG sc g hg m (-eps1 k2) + -TG sc g hg m (-invSucc k2)))))
      (termD2PE sc c hc m).re := by
  have hL := termLin2nd sc g hg c hc m 1 (1 + -eps1 k2) (1 + -invSucc k2) 1
    (R.ofQ (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))
    (R.ofQ (-(mq 2 * (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))))
    (R.ofQ (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))) (R.ofQ 0) fun w Y hw => by
      have hX := R.exp_nonneg (w + -Y)
      have e1 : R.Eqv (R.exp (R.ofQ 1 * w + -Y)) (R.exp (w + -Y)) :=
        R.exp_respects (RE.eqv [w, Y] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.var 1)))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
      have e2 : R.Eqv (R.exp (R.ofQ (1 + -eps1 k2) * w + -Y)) (R.exp (R.ofQ (-eps1 k2) * w) * R.exp (w + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [w, Y] (e1 := .add (.mul (.const (1 + -eps1 k2)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.mul (.const (-eps1 k2)) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.exp_add _ _)
      have e3 : R.Eqv (R.exp (R.ofQ (1 + -invSucc k2) * w + -Y))
          (R.exp (R.ofQ (-eps1 k2) * w) * R.exp (R.ofQ (-eps1 k2) * w) * R.exp (w + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [w, Y] (e1 := .add (.mul (.const (1 + -invSucc k2)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.add (.mul (.const (-eps1 k2)) (.var 0)) (.mul (.const (-eps1 k2)) (.var 0)))
            (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))
      have h1 := one_add_le_exp' (R.ofQ (-eps1 k2) * w)
      have h2 : R.Le (R.ofQ (mq (2 * k2 + 1 + 1)) * (R.ofQ 1 + -R.exp (R.ofQ (-eps1 k2) * w))) w := by
        refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (R.le_refl _)
          (R.neg_le_neg h1))) (R.le_of_eqv (RE.eqv [w] (e1 := .mul (.const (mq (2 * k2 + 1 + 1)))
          (.add (.const 1) (.neg (.add (.const 1) (.mul (.const (-eps1 k2)) (.var 0))))))
          (e2 := .var 0) fun v => by qrc))
      have hP1 : R.Le (R.exp (R.ofQ (-eps1 k2) * w)) (R.ofQ 1) := by
        have hn : R.Le (R.ofQ (-eps1 k2) * w) (R.ofQ 0) := by
          have h0 := R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg (2 * k2 + 1))) hw)
          refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h0 (R.le_of_eqv ?_))
          · exact RE.eqv [w] (e1 := .mul (.const (-eps1 k2)) (.var 0))
              (e2 := .neg (.mul (.const (invSucc (2 * k2 + 1))) (.var 0))) fun v => by qrc
          · exact RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
              simp only [RE.ev]; unfold Q.Eqv; decide
        exact R.le_trans (R.exp_mono hn) (R.le_of_eqv R.exp_zero)
      have hb0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * k2 + 1 + 1)) * (R.ofQ 1 + -R.exp (R.ofQ (-eps1 k2) * w))) :=
        R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (sub_nonnegR hP1)
      have hsq := rmul_le2 h2 h2 hw hb0
      have h3 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg s0)) (R.mul_le_mul_nonneg hsq hX)
      have hq : Q.Le (mq s0) (ofInt (c (m + 1))) := by
        unfold Q.Le mq ofInt; push_cast; omega
      have h4 := R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg (R.mul_nonneg hw hw) hX)
      refine R.le_trans (R.le_of_eqv (R.add_respects (R.add_respects (R.add_respects
        (R.mul_respects (R.eqv_refl _) e1) (R.mul_respects (R.eqv_refl _) e2)) (R.mul_respects (R.eqv_refl _) e3))
        (R.mul_respects (R.eqv_refl _) e1))) ?_
      generalize R.exp (w + -Y) = X at hX h3 h4 ⊢
      generalize R.exp (R.ofQ (-eps1 k2) * w) = P at h2 hsq h3 hb0 ⊢
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_trans h4 (R.le_of_eqv ?_)))
      · exact RE.eqv [X, P]
          (e1 := .add (.add (.add (.mul (.const (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))) (.var 0))
            (.mul (.const (-(mq 2 * (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))))) (.mul (.var 1) (.var 0))))
            (.mul (.const (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))) (.mul (.mul (.var 1) (.var 1)) (.var 0))))
            (.mul (.const 0) (.var 0)))
          (e2 := .mul (.const (mq s0)) (.mul (.mul (.mul (.const (mq (2 * k2 + 1 + 1))) (.add (.const 1) (.neg (.var 1))))
            (.mul (.const (mq (2 * k2 + 1 + 1))) (.add (.const 1) (.neg (.var 1))))) (.var 0))) fun v => by qrc
      · exact RE.eqv [w, X] (e1 := .mul (.const (ofInt (c (m + 1)))) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
          (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.mul (.var 0) (.var 1)))) fun v => by qrc
  have hd1 := TQ_diff (LbPE sc m) (hlamE sc g hg m) (-eps1 k2)
  have hd2 := TQ_diff (LbPE sc m) (hlamE sc g hg m) (-invSucc k2)
  refine R.le_trans (R.le_of_eqv ?_) hL
  unfold TG
  change R.Eqv _ (_ * (TQ (LbPE sc m) (hlamE sc g hg m) 1).re + _ * (TQ (LbPE sc m) (hlamE sc g hg m) (1 + -eps1 k2)).re +
    _ * (TQ (LbPE sc m) (hlamE sc g hg m) (1 + -invSucc k2)).re + _ * (TQ (LbPE sc m) (hlamE sc g hg m) 1).re)
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (1 + -eps1 k2)).re = A1 at hd1 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (1 + -invSucc k2)).re = A2 at hd2 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) 1).re = C at hd1 hd2 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (-eps1 k2)).re = T1 at hd1 ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (-invSucc k2)).re = T2 at hd2 ⊢
  generalize R.exp (-LbPE sc m) = I at hd1 hd2 ⊢
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [A1, A2, C]
    (e1 := .add (.add (.add (.mul (.const (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))) (.var 2))
      (.mul (.const (-(mq 2 * (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))))) (.var 0)))
      (.mul (.const (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))) (.var 1))) (.mul (.const 0) (.var 2)))
    (e2 := .add (.neg (.mul (.const (mq 2 * (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))) (.add (.var 0) (.neg (.var 2)))))
      (.mul (.const (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))) (.add (.var 1) (.neg (.var 2)))))
    fun v => by qrc)
    (R.add_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) hd1)) (R.mul_respects (R.eqv_refl _) hd2))))
  exact RE.eqv [I, T1, T2] (e1 := .mul (.const (mq s0)) (.mul (.const (mq (2 * (2 * k2 + 1 + 1))))
      (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))))
    (e2 := .add (.neg (.mul (.const (mq 2 * (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1)))))
        (.mul (.var 0) (.mul (.const (-eps1 k2)) (.var 1)))))
      (.mul (.const (mq s0 * (mq (2 * k2 + 1 + 1) * mq (2 * k2 + 1 + 1))))
        (.mul (.var 0) (.mul (.const (-invSucc k2)) (.var 2))))) fun v => by qrc

/-- **The tail term**: `c(m+1) ≥ −t ⇒ term ≥ −t C Tₘ(2)`, from `u² ≤ C eᵘ`. -/
theorem termTail2 (m t0 : Nat) (hct : -((t0 : Nat) : Int) ≤ c (m + 1)) {E C : Q}
    (hE : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E)) (hCq : Q.Le (mq 4 * (E * E)) (mq ((0 + 1) * (0 + 1)) * C)) :
    R.Le (-(R.ofQ (mq t0 * C) * TG sc g hg m (1 + 1))) (termD2PE sc c hc m).re := by
  have hL := termLin2nd sc g hg c hc m (1 + 1) 1 1 1 (R.ofQ (-(mq t0 * C))) (R.ofQ 0) (R.ofQ 0) (R.ofQ 0)
    fun s Y hs => by
      have hX := R.exp_nonneg (s + -Y)
      have e1 : R.Eqv (R.exp (R.ofQ (1 + 1) * s + -Y)) (R.exp (R.ofQ (mq (0 + 1)) * s) * R.exp (s + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const (1 + 1)) (.var 0)) (.neg (.var 1)))
          (e2 := .add (.mul (.const (mq (0 + 1))) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.exp_add _ _)
      have h1 := sq_le_Cexp 0 hE hCq hs
      have h3 := R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg t0)) (R.mul_le_mul_nonneg h1 hX))
      have hq : Q.Le (-mq t0) (ofInt (c (m + 1))) := by
        unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
      have h4 := R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg (R.mul_nonneg hs hs) hX)
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_trans (R.le_of_eqv ?_) (R.le_trans h4 (R.le_of_eqv ?_))))
      · refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
          (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_
        exact RE.eqv [R.exp (R.ofQ (mq (0 + 1)) * s), R.exp (s + -Y), R.exp (R.ofQ 1 * s + -Y)]
          (e1 := .add (.add (.add (.mul (.const (-(mq t0 * C))) (.mul (.var 0) (.var 1))) (.mul (.const 0) (.var 2)))
            (.mul (.const 0) (.var 2))) (.mul (.const 0) (.var 2)))
          (e2 := .neg (.mul (.const (mq t0)) (.mul (.mul (.const C) (.var 0)) (.var 1)))) fun v => by qrc
      · exact RE.eqv [s, R.exp (s + -Y)] (e1 := .neg (.mul (.const (mq t0)) (.mul (.mul (.var 0) (.var 0)) (.var 1))))
          (e2 := .mul (.const (-mq t0)) (.mul (.mul (.var 0) (.var 0)) (.var 1))) fun v => by qrc
      · exact RE.eqv [s, R.exp (s + -Y)] (e1 := .mul (.const (ofInt (c (m + 1)))) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
          (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.mul (.var 0) (.var 1)))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv ?_) hL
  exact RE.eqv [TG sc g hg m (1 + 1), TG sc g hg m 1]
    (e1 := .neg (.mul (.const (mq t0 * C)) (.var 0)))
    (e2 := .add (.add (.add (.mul (.const (-(mq t0 * C))) (.var 0)) (.mul (.const 0) (.var 1)))
      (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 1))) fun v => by qrc

end Cert2

/-! ## 6. The head and the tail -/

/-- The head bound of the term `m` with `c(m+1) ≥ a`. -/
def d2hd (g : GQ) (t : Tabs2) (k2 : Nat) (a : Int) (m : Nat) : Q :=
  if a < 0 then -(mq (-a).toNat * (mq (2 * (2 * k2 + 1 + 1)) * (UmE g m * t.DU m)))
  else mq a.toNat * (mq (2 * (2 * k2 + 1 + 1)) * (iLoE g m * t.DL m))

/-- `⌊q (D+1)⌋`. -/
def d2fl (q : Q) (Dn : Nat) : Int := q.num * ((Dn + 1 : Nat) : Int) / (q.den : Int)

/-- The rounded head bound (numerator over `Dn + 1`). -/
def d2hI (g : GQ) (t : Tabs2) (k2 Dn : Nat) (a : Int) (m : Nat) : Int :=
  if a = 0 then 0 else d2fl (d2hd g t k2 a m) Dn

/-- The head pass (plain). -/
def d2lwPl (g : GQ) (t : Tabs2) (k2 Dn : Nat) : List Int → Nat → Int → Int
  | [], _, S => S
  | a :: l, m, S => d2lwPl g t k2 Dn l (m + 1) (S + d2hI g t k2 Dn a m)

/-- Force `x` to constructor form before continuing with `k`. -/
def frc2 {α : Sort _} (x : Int) (k : Int → α) : α :=
  match x with
  | .ofNat n => k (.ofNat n)
  | .negSucc n => k (.negSucc n)

theorem frc2_eq {α : Sort _} (x : Int) (k : Int → α) : frc2 x k = k x := by
  cases x <;> rfl

/-- **The strict head pass** (each running sum forced to a literal). -/
def d2lwGo (g : GQ) (t : Tabs2) (k2 Dn : Nat) : List Int → Nat → Int → Int
  | [], _, S => S
  | a :: l, m, S => frc2 (S + d2hI g t k2 Dn a m) fun S' => d2lwGo g t k2 Dn l (m + 1) S'

theorem d2lwGo_eq (g : GQ) (t : Tabs2) (k2 Dn : Nat) : ∀ (l : List Int) (m : Nat) (S : Int),
    d2lwGo g t k2 Dn l m S = d2lwPl g t k2 Dn l m S
  | [], _, _ => rfl
  | a :: l, m, S => by
    show frc2 (S + d2hI g t k2 Dn a m) (fun S' => d2lwGo g t k2 Dn l (m + 1) S') = _
    rw [frc2_eq, d2lwGo_eq g t k2 Dn l]
    rfl

/-- The tail constant `Bt (0.90033 eH) C (1 + U_N)`. -/
abbrev d2At (g : GQ) (Bt : Nat) (C : Q) (N : Nat) : Q := mq Bt * (iq17 * g.eH) * C * (1 + UmE g N)

/-- **The certified lower bound** `lw/(Dn+1) − Kt At PU_{N0+1}`. -/
def d2Cc (g : GQ) (t : Tabs2) (k2 Dn a b Bt : Nat) (C : Q) (A : List Int) (N0 : Nat) : Q :=
  (⟨d2lwGo g t k2 Dn A 0 0, Dn + 1, Nat.succ_pos _⟩ : Q) + -(Ktg a b * (d2At g Bt C (N0 + 1) * t.PU (N0 + 1)))

theorem d2fl_le (q : Q) (Dn : Nat) : Q.Le ⟨d2fl q Dn, Dn + 1, Nat.succ_pos _⟩ q := by
  unfold Q.Le d2fl
  exact Int.ediv_mul_le _ (Int.ofNat_ne_zero.mpr (Nat.pos_iff_ne_zero.mp q.den_pos))

section Head2

variable (sc : ScaleE) (g : GQ) (hg : g.Ok sc) (c : Nat → Int) {B : Nat} (hc : CBd c B)
  {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
  (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0)
  {k2 M : Nat} {t : Tabs2} (ht : t.Ok g r e0 k2 M)
include hg hG hr he0 he00 ht

/-- **The head term with the tables.** -/
theorem termTb2 (a : Int) (m : Nat) (hmM : m ≤ M) (hd : a ≤ c (m + 1)) :
    R.Le (R.ofQ (d2hd g t k2 a m)) (termD2PE sc c hc m).re := by
  unfold d2hd
  by_cases hn : a < 0
  · rw [if_pos hn]
    have h := termNeg2 sc g hg c hc m (-a).toNat k2 (by omega)
    refine R.le_trans ?_ h
    have hD := DU_le sc g hg hG hr he0 he00 ht m hmM
    have hD0 := sub_nonnegR (TQ_mono (LbPE sc m) (hlamE sc g hg m) (eps_le2 k2))
    have hb := rmul_le2 (iotaUE sc g hg m) hD (R.ofQ_le (UmE_nonneg sc g hg m)) hD0
    refine R.le_trans (R.le_of_eqv ?_) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb)))
    exact RE.eqv [] (e1 := .const (-(mq (-a).toNat * (mq (2 * (2 * k2 + 1 + 1)) * (UmE g m * t.DU m)))))
      (e2 := .neg (.mul (.const (mq (-a).toNat)) (.mul (.const (mq (2 * (2 * k2 + 1 + 1))))
        (.mul (.const (UmE g m)) (.const (t.DU m)))))) fun _ => Q.eqv_refl _
  · rw [if_neg hn]
    have h := termPos2 sc g hg c hc m a.toNat k2 (by omega)
    refine R.le_trans ?_ h
    have hD := DL_le sc g hg hG hr he0 he00 ht m hmM
    have hD0 := sub_nonnegR (TQ_mono (LbPE sc m) (hlamE sc g hg m) (neps_le2 k2))
    have hb := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (iLoE_nonneg sc g hg m)) hD)
      (R.mul_le_mul_nonneg (iota_geE sc g hg m) hD0)
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb))
    exact RE.eqv [] (e1 := .const (mq a.toNat * (mq (2 * (2 * k2 + 1 + 1)) * (iLoE g m * t.DL m))))
      (e2 := .mul (.const (mq a.toNat)) (.mul (.const (mq (2 * (2 * k2 + 1 + 1))))
        (.mul (.const (iLoE g m)) (.const (t.DL m))))) fun _ => Q.eqv_refl _

theorem termRd2 (Dn : Nat) (a : Int) (m : Nat) (hmM : m ≤ M) (hd : a ≤ c (m + 1)) :
    R.Le (R.ofQ ⟨d2hI g t k2 Dn a m, Dn + 1, Nat.succ_pos _⟩) (termD2PE sc c hc m).re := by
  unfold d2hI
  by_cases hz : a = 0
  · rw [if_pos hz]
    have h := termPos2 sc g hg c hc m 0 k2 (by omega)
    refine R.le_trans (R.le_of_eqv ?_) h
    exact RE.eqv [TG sc g hg m (-eps1 k2) + -TG sc g hg m (-invSucc k2), R.exp (-LbPE sc m)]
      (e1 := .const ⟨0, Dn + 1, Nat.succ_pos _⟩)
      (e2 := .mul (.const (mq 0)) (.mul (.const (mq (2 * (2 * k2 + 1 + 1)))) (.mul (.var 1) (.var 0))))
      fun v => by qrc
  · rw [if_neg hz]
    exact R.le_trans (R.ofQ_le (d2fl_le _ Dn)) (termTb2 sc g hg c hc hG hr he0 he00 ht a m hmM hd)

/-- **The head pass bounds the partial sums.** -/
theorem head2 (Dn : Nat) : ∀ (l : List Int) (m : Nat) (S : Int),
    (∀ i, i < l.length → l.getD i 0 ≤ c (m + i + 1)) → m + l.length ≤ M + 1 →
    R.Le (R.ofQ ⟨S, Dn + 1, Nat.succ_pos _⟩) (esum (termD2PE sc c hc) m).re →
    R.Le (R.ofQ ⟨d2lwPl g t k2 Dn l m S, Dn + 1, Nat.succ_pos _⟩) (esum (termD2PE sc c hc) (m + l.length)).re
  | [], m, S, _, _, h => h
  | a :: l, m, S, hl, hM, h => by
    have ha : a ≤ c (m + 1) := by
      have := hl 0 (by simp only [List.length_cons]; omega)
      simpa only [List.getD_cons_zero, Nat.add_zero] using this
    have hl' : ∀ i, i < l.length → l.getD i 0 ≤ c (m + 1 + i + 1) := fun i hi => by
      have := hl (i + 1) (by simp only [List.length_cons]; omega)
      rw [show m + 1 + i + 1 = m + (i + 1) + 1 by omega]
      simpa only [List.getD_cons_succ] using this
    have hlen : (a :: l).length = l.length + 1 := List.length_cons
    have hM' : m + 1 + l.length ≤ M + 1 := by omega
    have hT := termRd2 sc g hg c hc hG hr he0 he00 ht Dn a m (by omega) ha
    have hS : R.Le (R.ofQ ⟨S + d2hI g t k2 Dn a m, Dn + 1, Nat.succ_pos _⟩) (esum (termD2PE sc c hc) (m + 1)).re := by
      show R.Le _ ((esum (termD2PE sc c hc) m).re + (termD2PE sc c hc m).re)
      refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add h hT)
      refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_addG _ _)
      unfold Q.Eqv; simp only [add_num, add_den]; push_cast; ring
    have ih := head2 Dn l (m + 1) (S + d2hI g t k2 Dn a m) hl' hM' hS
    rw [hlen, show m + (l.length + 1) = m + 1 + l.length by omega]
    exact ih

end Head2

section Tail2

variable (sc : ScaleE) (g : GQ) (hg : g.Ok sc) (c : Nat → Int) {B : Nat} (hc : CBd c B)
include hg

/-- **The tail terms** `m ≥ N`: `term ≥ −At P` for `e^{−λₘ} ≤ P`. -/
theorem tail_term2 {Bt : Nat} (hBt : CBd c Bt) {E C : Q} (hE : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E))
    (hCq : Q.Le (mq 4 * (E * E)) (mq ((0 + 1) * (0 + 1)) * C)) (hC0 : Q.Le 0 C) {N m : Nat} (hm : N ≤ m) {P : Q}
    (hP : R.Le (R.exp (-R.exp (LbPE sc m))) (R.ofQ P)) :
    R.Le (-(R.ofQ (d2At g Bt C N) * R.ofQ P)) (termD2PE sc c hc m).re := by
  have h := termTail2 sc g hg c hc m (Bt * (m + 1)) (negBt_le sc g hg c hBt m) hE hCq
  refine R.le_trans (R.neg_le_neg ?_) h
  have hd := TQ_diff (LbPE sc m) (hlamE sc g hg m) 1
  have h1 := TQ1 (LbPE sc m) (hlamE sc g hg m)
  have hI := iotaUE sc g hg m
  have hIN := R.le_trans hI (UmE_anti sc g hg hm)
  have hU0 := R.ofQ_le (UmE_nonneg sc g hg m)
  have hE0 := R.exp_nonneg (-R.exp (LbPE sc m))
  have hI0 := R.exp_nonneg (-LbPE sc m)
  change R.Le (R.ofQ (mq (Bt * (m + 1)) * C) * (TQ (LbPE sc m) (hlamE sc g hg m) (1 + 1)).re) _
  have e : R.Eqv (TQ (LbPE sc m) (hlamE sc g hg m) (1 + 1)).re
      (R.exp (-LbPE sc m) * (R.exp (-R.exp (LbPE sc m)) * (R.ofQ 1 + R.exp (-LbPE sc m)))) := by
    generalize (TQ (LbPE sc m) (hlamE sc g hg m) (1 + 1)).re = A at hd ⊢
    generalize (TQ (LbPE sc m) (hlamE sc g hg m) 1).re = T at hd h1 ⊢
    generalize R.exp (-LbPE sc m) = I at hd h1 ⊢
    generalize R.exp (-R.exp (LbPE sc m)) = Ee at h1 ⊢
    refine R.eqv_trans (RE.eqv [A, T] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      fun v => by qrc) ?_
    refine R.eqv_trans (R.add_respects hd h1) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h1))
      (R.eqv_refl _)) ?_
    exact RE.eqv [I, Ee] (e1 := .add (.mul (.var 0) (.mul (.const 1) (.mul (.var 0) (.var 1)))) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.mul (.var 1) (.add (.const 1) (.var 0)))) fun v => by qrc
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) hC0)) (R.le_of_eqv e)) ?_
  have h1I : R.Le (R.ofQ 0) (R.ofQ 1 + R.exp (-LbPE sc m)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add (R.ofQ_le (by decide)) hI0)
  have hin := rmul_le2 hP (R.add_le_add (R.le_refl (R.ofQ 1)) hIN) (R.le_trans hE0 hP) h1I
  have hout := rmul_le2 hI hin hU0 (R.mul_nonneg hE0 h1I)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) hC0)) hout) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (Bt * (m + 1)) * C)) (.mul (.const (UmE g m)) (.mul (.const P) (.add (.const 1) (.const (UmE g N))))))
    (e2 := .mul (.const (mq (Bt * (m + 1)) * UmE g m)) (.mul (.const C) (.mul (.const P) (.add (.const 1) (.const (UmE g N))))))
    fun v => by qrc)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.ofQ_eqv (keyAtE sc g hg Bt m)) (R.eqv_refl _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq Bt * (iq17 * g.eH))) (.mul (.const C) (.mul (.const P) (.add (.const 1) (.const (UmE g N))))))
    (e2 := .mul (.const (d2At g Bt C N)) (.const P)) fun v => by qrc

theorem d2At_nonneg (Bt : Nat) {C : Q} (hC0 : Q.Le 0 C) (N : Nat) : Q.Le 0 (d2At g Bt C N) :=
  Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (by unfold iq17; decide) hg.eH0)) hC0)
    (Q.le_trans (by decide) (Q.add_le_add (Q.le_refl 1) (UmE_nonneg sc g hg N)))

/-- **`Re Λ''(1) ≥ 2T`** for `Λ = LamPE sc 1 c`, from the tables (`M = N0 + 1`), the coefficient list `A`
  (`c(m+1) ≥ A[m]`, `m ≤ N0`), `|c(n)| ≤ Bt n`, `u² ≤ C eᵘ` and the rational check `T ≤ d2Cc …`. -/
theorem LamPEDD_one_ge2 {a b : Nat} {e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ (rr a b)))
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k2 N0 : Nat} {t : Tabs2}
    (ht : t.Ok g (rr a b) e0 k2 (N0 + 1)) (Dn : Nat) (A : List Int) (hlen : A.length = N0 + 1)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) {Bt : Nat} (hBt : CBd c Bt) {E C : Q}
    (hE : R.Le (R.exp (-R.ofQ 1)) (R.ofQ E)) (hCq : Q.Le (mq 4 * (E * E)) (mq ((0 + 1) * (0 + 1)) * C))
    (hC0 : Q.Le 0 C) {T : Q} (hT : Q.Le T (d2Cc g t k2 Dn a b Bt C A N0)) :
    R.Le (R.ofQ (T + T)) (LamPEDD sc 1 c hc oneB).re := by
  have hr := rr_nonneg a b
  have hH : R.Le (R.ofQ ⟨d2lwGo g t k2 Dn A 0 0, Dn + 1, Nat.succ_pos _⟩) (dsum (termD2PE sc c hc) N0).re := by
    rw [d2lwGo_eq]
    have h := head2 sc g hg c hc hG hr he0 he00 ht Dn A 0 0 (fun i hi => by
      rw [Nat.zero_add]; exact hlow i (by omega)) (by omega)
      (R.le_of_eqv (R.ofQ_eqv (by
        unfold Q.Eqv; show (0 : Int) * 1 = 0 * ((Dn + 1 : Nat) : Int); rw [Int.zero_mul, Int.zero_mul])))
    rw [Nat.zero_add, hlen] at h
    exact R.le_trans h (R.le_of_eqv (R.eqv_symm (dsum_esum _ N0).1))
  have hTl : ∀ d, R.Le (R.ofQ (d2Cc g t k2 Dn a b Bt C A N0) +
      R.ofQ (Ktg a b * (d2At g Bt C (N0 + 1) * t.PU (N0 + 1))) * R.ofQ (pwQ (rr a b) d))
      (dsum (termD2PE sc c hc) (N0 + d)).re := by
    intro d
    induction d with
    | zero =>
      refine R.le_trans (R.le_of_eqv ?_) hH
      unfold d2Cc
      generalize (⟨d2lwGo g t k2 Dn A 0 0, Dn + 1, Nat.succ_pos _⟩ : Q) = x
      generalize Ktg a b * (d2At g Bt C (N0 + 1) * t.PU (N0 + 1)) = k
      exact RE.eqv [] (e1 := .add (.const (x + -k)) (.mul (.const k) (.const (pwQ (rr a b) 0))))
        (e2 := .const x) fun v => by
          unfold pwQ
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring
    | succ d ih =>
      have hP := powT2 sc g hg hG hr he0 he00 ht d
      have hT := tail_term2 sc g hg c hc hBt hE hCq hC0 (N := N0 + 1) (m := N0 + 1 + d) (by omega) hP
      rw [show N0 + 1 + d = N0 + d + 1 by omega] at hT
      refine R.le_trans (R.le_of_eqv (tail_keyg a b (d2Cc g t k2 Dn a b Bt C A N0)
        (d2At g Bt C (N0 + 1) * t.PU (N0 + 1)) (pwQ (rr a b) d))) (R.add_le_add ih (R.le_trans (R.le_of_eqv ?_) hT))
      exact R.neg_respects (RE.eqv [] (e1 := .mul (.const (d2At g Bt C (N0 + 1) * t.PU (N0 + 1))) (.const (pwQ (rr a b) d)))
        (e2 := .mul (.const (d2At g Bt C (N0 + 1))) (.const (t.PU (N0 + 1) * pwQ (rr a b) d))) fun v => by qrc)
  have hPU0 : R.Le (R.ofQ 0) (R.ofQ (t.PU (N0 + 1))) :=
    R.le_trans (R.exp_nonneg _) (powU2 sc g hg hG hr he0 he00 ht (N0 + 1) (Nat.le_refl _))
  have hK0 : R.Le (R.ofQ 0) (R.ofQ (Ktg a b * (d2At g Bt C (N0 + 1) * t.PU (N0 + 1)))) :=
    R.le_trans (R.mul_nonneg (R.ofQ_le (Ktg_nonneg a b)) (R.mul_nonneg (R.ofQ_le (d2At_nonneg sc g hg Bt hC0 (N0 + 1)))
      hPU0)) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (ofQ_mulG _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mulG _ _)))))
  have hI : R.Le (R.ofQ T) (IvCPE'' sc c hc oneB).re := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCPE''_tsum sc c hc).1))
    refine dLim_re_ge _ N0 fun N hN => ?_
    obtain ⟨d, rfl⟩ : ∃ d, N = N0 + d := ⟨N - N0, by omega⟩
    refine R.le_trans (R.ofQ_le hT) (R.le_trans ?_ (hTl d))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (d2Cc g t k2 Dn a b Bt C A N0))
      (e2 := .add (.const (d2Cc g t k2 Dn a b Bt C A N0)) (.const 0)) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.mul_nonneg hK0 (R.ofQ_le (pwQ_nonneg hr _))))
  exact R.le_trans (R.le_trans (R.le_of_eqv (ofQ_addG _ _)) (R.add_le_add hI hI))
    (R.le_of_eqv (R.eqv_symm (LamPEDD_one sc c hc).1))

end Tail2

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.lin4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lin4

/-- info: 'TDLean.Millennium.BSD.MCx.lin4r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lin4r

/-- info: 'TDLean.Millennium.BSD.MCx.telDE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.telDE

/-- info: 'TDLean.Millennium.BSD.MCx.telDLE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.telDLE

/-- info: 'TDLean.Millennium.BSD.MCx.chainDU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainDU

/-- info: 'TDLean.Millennium.BSD.MCx.chainDL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainDL

/-- info: 'TDLean.Millennium.BSD.MCx.termNeg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termNeg2

/-- info: 'TDLean.Millennium.BSD.MCx.termPos2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termPos2

/-- info: 'TDLean.Millennium.BSD.MCx.termTail2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termTail2

/-- info: 'TDLean.Millennium.BSD.MCx.head2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.head2

/-- info: 'TDLean.Millennium.BSD.MCx.tail_term2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tail_term2

/-- info: 'TDLean.Millennium.BSD.MCx.LamPEDD_one_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPEDD_one_ge2
