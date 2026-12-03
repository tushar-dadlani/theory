/-
  TDLean.Millennium.BSDp5Gen4 -- **BSD rank 1 for `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)`: a near-exact
  certificate `Re I'(1) ≥ T`** (choice-free `L'(E_p, 1)`, generic part 4).

  Every head term is `aₙ Jₘ`, `Jₘ = ∫_0^∞ u e^{u − λₘeᵘ} du = ιₘ E₁(λₘ)`. The bounds of `BSDp5Gen3` lose
  a constant factor at small `n`; here `Jₘ` is pinned between `ιₘ T(−ε)` and `ιₘ T(ε)` (`T(x)` the ray
  integral with the rational exponent `x`, `TQ`), and `T(±ε)` is computed by telescoping along the grid
  `λₘ = (m+1) λ₀` itself:
  * `TQ_rec`: `λ T(x) = e^{−λ} + (x − 1) T(x − 1)` (integration by parts, `Cx.Tint_rec`);
  * **`termNegJ`/`termPosJ`**: from `1 + εu ≤ e^{εu}` resp. `1 − εu ≤ e^{−εu}` and `TQ_rec` at `1 ± ε`,
    `c ≥ −t ⇒ term ≥ −t ι T(ε)` and `c ≥ s ≥ 0 ⇒ term ≥ s ι T(−ε)`;
  * **`telU`/`telL`**: from `e^{−a} − e^{−b} ≤ (b − a) e^{−a}` (and `≥ (b − a) e^{−b}`) and `TQ_rec`,
    `Tₘ(x) ≤ Tₘ₊₁(x) + (e^{−λₘ} + x Tₘ(x))/(m+1)` and `Tₘ(x) ≥ Tₘ₊₁(x) + (e^{−λₘ₊₁} + x Tₘ₊₁(x))/(m+2)`;
  * `chainU`/`chainL`: rational tables `U`, `L` with local checks give `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`m ≤ M`), using `e^{−λₘ} ≤ r^{m+1}`, `e^{−λₘ} ≥ e₀^{m+1}` (`epsLg`) and `T(±ε) ≤ T(1) = ιe^{−λ}`;
  * **`LamPD_one_ge4`**: `Re Λ'(1) ≥ 2T` as soon as `Cc4 … = Lw4 N − Kt·A·r^{N+2} ≥ T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Ray integrals with a rational exponent -/

/-- `x` as a complex number. -/
abbrev vQ (x : Q) : Cx := ofR (R.ofQ x)

/-- `T(x) = ∫_0^∞ e^{xu − e^L eᵘ} du`. -/
abbrev TQ (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (x : Q) : Cx :=
  Tint (vQ x) (ofR (R.exp L)) (norm_le_cxM (vQ x)) hlam

theorem eE_realQ (x : Q) (E u : R) :
    Eqv (eE (vQ x) (-ofR E) u) (ofR (R.exp (R.ofQ x * u + -(E * R.exp u)))) := by
  refine eqv_trans (exp_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR u))))
    (eqv_trans (exp_respects ?_) (exp_ofR _))
  exact ⟨RE.eqv [u, E, R.exp u]
      (e1 := .add (.add (.mul (.const x) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.neg (.var 1)) (.var 2)) (.neg (.mul (.neg (.const 0)) (.const 0)))))
      (e2 := .add (.mul (.const x) (.var 0)) (.neg (.mul (.var 1) (.var 2)))) fun v => by qrc,
    RE.eqv [u, E, R.exp u]
      (e1 := .add (.add (.mul (.const x) (.const 0)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.neg (.var 1)) (.const 0)) (.mul (.neg (.const 0)) (.var 2))))
      (e2 := .const 0) fun v => by qrc⟩

theorem eE_absQ (x : Q) (E : R) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (eE (vQ x) (-ofR E) u) (ofR (R.exp (R.ofQ x * R.abs u + -(E * R.exp (R.abs u))))) :=
  have e : R.Eqv u (R.abs u) := R.eqv_symm (R.abs_of_nonneg hu)
  eqv_trans (eE_realQ x E u) (ofR_respects' (R.exp_respects (R.add_respects (R.mul_respects (R.eqv_refl _) e)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects e))))))

theorem vQ_pred (x : Q) : Eqv (vQ x + -ofR (R.ofQ 1)) (vQ (x + -1)) :=
  ⟨RE.eqv [] (e1 := .add (.const x) (.neg (.const 1))) (e2 := .const (x + -1)) fun v => Q.eqv_refl _,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide⟩

theorem TQ_congr (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) {x y : Q} (h : Q.Eqv x y) :
    R.Eqv (TQ L hlam x).re (TQ L hlam y).re := by
  have e : Eqv (vQ x) (vQ y) := ofR_respects' (R.ofQ_eqv h)
  exact (Tint_resp e (eqv_refl (ofR (R.exp L))) (norm_le_cxM (vQ x)) (norm_le_cxM (vQ y)) hlam hlam).1

theorem invSucc_le1 (k : Nat) : Q.Le (invSucc k) 1 := by
  unfold Q.Le; change (1 : Int) * 1 ≤ 1 * ((k + 1 : Nat) : Int); push_cast; omega

theorem ninvSucc_le1 (k : Nat) : Q.Le (-invSucc k) 1 := by
  unfold Q.Le; change (-1 : Int) * 1 ≤ 1 * ((k + 1 : Nat) : Int); push_cast; omega

/-- **`e^L Re T(x) = e^{−e^L} + (x − 1) Re T(x − 1)`.** -/
theorem TQ_rec (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (x : Q) :
    R.Eqv (R.exp L * (TQ L hlam x).re) (R.exp (-R.exp L) + R.ofQ (x + -1) * (TQ L hlam (x + -1)).re) := by
  have h := Tint_rec (v := vQ x) (lam := ofR (R.exp L)) (norm_le_cxM (vQ x)) (norm_le_cxM _) hlam
  have e := Tint_resp (vQ_pred x) (eqv_refl (ofR (R.exp L))) (norm_le_cxM _) (norm_le_cxM (vQ (x + -1)))
    hlam hlam
  have h2 := eqv_trans h (add_respects (eqv_trans (exp_respects (neg_ofR_eqv _)) (exp_ofR _))
    (mul_respects (vQ_pred x) e))
  have h3 := h2.1
  show R.Eqv (R.exp L * (Tint (vQ x) (ofR (R.exp L)) (norm_le_cxM (vQ x)) hlam).re)
    (R.exp (-R.exp L) + R.ofQ (x + -1) * (Tint (vQ (x + -1)) (ofR (R.exp L)) (norm_le_cxM (vQ (x + -1))) hlam).re)
  generalize Tint (vQ x) (ofR (R.exp L)) (norm_le_cxM (vQ x)) hlam = T at h3 ⊢
  generalize Tint (vQ (x + -1)) (ofR (R.exp L)) (norm_le_cxM (vQ (x + -1))) hlam = T' at h3 ⊢
  refine R.eqv_trans (RE.eqv [R.exp L, T.re, T.im] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun v => by qrc)
    (R.eqv_trans h3 (RE.eqv [R.exp (-R.exp L), T'.re, T'.im]
      (e1 := .add (.var 0) (.add (.mul (.const (x + -1)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .add (.var 0) (.mul (.const (x + -1)) (.var 1))) fun v => by qrc))

theorem TQ_nonneg (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (x : Q) :
    R.Le (R.ofQ 0) (TQ L hlam x).re :=
  HInt_re_nonneg (eE_locuc (vQ x) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vQ x)) hlam)
    fun u _ => R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm (eE_realQ x (R.exp L) u).1)

/-- `T(x) ≤ T(y)` for `x ≤ y`. -/
theorem TQ_mono (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) {x y : Q} (hxy : Q.Le x y) :
    R.Le (TQ L hlam x).re (TQ L hlam y).re :=
  HInt_re_mono (eE_locuc (vQ x) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vQ x)) hlam)
    (eE_locuc (vQ y) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vQ y)) hlam) fun u hu =>
      R.le_of_eqv_of_le (eE_realQ x (R.exp L) u).1 (R.le_of_le_of_eqv (R.exp_mono (R.add_le_add
        (R.mul_le_mul_nonneg (R.ofQ_le hxy) hu) (R.le_refl _))) (R.eqv_symm (eE_realQ y (R.exp L) u).1))

/-- `Re T(1) = e^{−L} e^{−e^L}`. -/
theorem TQ1 (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) :
    R.Eqv (TQ L hlam 1).re (R.exp (-L) * R.exp (-R.exp L)) :=
  R.eqv_trans (cancelE L (TQ_rec L hlam 1)) (R.mul_respects (R.eqv_refl _)
    (RE.eqv [R.exp (-R.exp L), (TQ L hlam (1 + -1)).re]
      (e1 := .add (.var 0) (.mul (.const (1 + -1)) (.var 1))) (e2 := .var 0) fun v => by qrc))

/-- `Re T(1 + x) − Re T(1) = e^{−L} x Re T(x)`. -/
theorem TQ_diff (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (x : Q) :
    R.Eqv ((TQ L hlam (1 + x)).re + -(TQ L hlam 1).re) (R.exp (-L) * (R.ofQ x * (TQ L hlam x).re)) := by
  have h1 := cancelE L (TQ_rec L hlam (1 + x))
  have h0 := cancelE L (TQ_rec L hlam 1)
  have ex := TQ_congr L hlam (x := 1 + x + -1) (y := x) (by unfold Q.Eqv; simp only [add_num, add_den,
    neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring)
  refine R.eqv_trans (R.add_respects h1 (R.neg_respects h0)) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) ex))) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp (-L), R.exp (-R.exp L), (TQ L hlam x).re, (TQ L hlam (1 + -1)).re]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.mul (.const (1 + x + -1)) (.var 2))))
      (.neg (.mul (.var 0) (.add (.var 1) (.mul (.const (1 + -1)) (.var 3))))))
    (e2 := .mul (.var 0) (.mul (.const x) (.var 2))) fun v => by qrc

/-! ## Integrating pointwise bounds -/

/-- **`α T₁(x₁) − β T₂(x₂) ≤ ∫ g`** from the pointwise bound. -/
theorem lin2 {g : R → Cx} {ωg : Nat → Nat → Nat} {Kg : Nat} (hUg : LocUC g ωg) (hDg : RDecay g Kg)
    (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (x1 x2 : Q) (α β : R)
    (hpt : ∀ u, R.Le (R.ofQ 0) u →
      R.Le (α * R.exp (R.ofQ x1 * R.abs u + -(R.exp L1 * R.exp (R.abs u))) +
        -(β * R.exp (R.ofQ x2 * R.abs u + -(R.exp L2 * R.exp (R.abs u))))) (g u).re) :
    R.Le (α * (TQ L1 hl1 x1).re + -(β * (TQ L2 hl2 x2).re)) (HInt g hUg hDg).re := by
  have hU1 := eE_locuc (vQ x1) (ofR (R.exp L1))
  have hD1 := eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ x1)) hl1
  have hU0 := eE_locuc (vQ x2) (ofR (R.exp L2))
  have hD0 := eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ x2)) hl2
  have hU1c := locuc_cmul (ofR α) hU1
  have hD1c := rdecay_cmul' (ofR α) hD1
  have hU0c := locuc_cmul (ofR β) hU0
  have hD0c := rdecay_cmul' (ofR β) hD0
  have hUn := locuc_negf hU0c
  have hDn := rdecay_negf hD0c
  have hUs := locuc_add hU1c hUn
  have hDs := rdecay_add hD1c hDn
  have e := eqv_trans (HInt_add hU1c hD1c hUn hDn hUs hDs) (add_respects (HInt_cmul _ hU1 hD1 hU1c hD1c)
    (eqv_trans (HInt_neg hU0c hD0c hUn hDn) (neg_respects (HInt_cmul _ hU0 hD0 hU0c hD0c))))
  have hm := HInt_re_mono hUs hDs hUg hDg fun u hu => by
    have hc1 := (add_respects (mul_respects (eqv_refl (ofR α)) (eE_absQ x1 (R.exp L1) hu))
      (neg_respects (mul_respects (eqv_refl (ofR β)) (eE_absQ x2 (R.exp L2) hu)))).1
    refine R.le_of_eqv_of_le (R.eqv_trans hc1 (R.add_respects (re_ofR_mul _ _)
      (R.neg_respects (re_ofR_mul _ _)))) ?_
    exact hpt u hu
  refine R.le_trans (R.le_of_eqv ?_) (R.le_of_eqv_of_le (R.eqv_symm e.1) hm)
  exact R.eqv_symm (R.add_respects (re_ofR_mul _ _) (R.neg_respects (re_ofR_mul _ _)))

/-- **`∫ g ≤ α T₁(x₁) − β T₂(x₂)`** from the pointwise bound. -/
theorem lin2r {g : R → Cx} {ωg : Nat → Nat → Nat} {Kg : Nat} (hUg : LocUC g ωg) (hDg : RDecay g Kg)
    (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (x1 x2 : Q) (α β : R)
    (hpt : ∀ u, R.Le (R.ofQ 0) u →
      R.Le (g u).re (α * R.exp (R.ofQ x1 * R.abs u + -(R.exp L1 * R.exp (R.abs u))) +
        -(β * R.exp (R.ofQ x2 * R.abs u + -(R.exp L2 * R.exp (R.abs u)))))) :
    R.Le (HInt g hUg hDg).re (α * (TQ L1 hl1 x1).re + -(β * (TQ L2 hl2 x2).re)) := by
  have hU1 := eE_locuc (vQ x1) (ofR (R.exp L1))
  have hD1 := eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ x1)) hl1
  have hU0 := eE_locuc (vQ x2) (ofR (R.exp L2))
  have hD0 := eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ x2)) hl2
  have hU1c := locuc_cmul (ofR α) hU1
  have hD1c := rdecay_cmul' (ofR α) hD1
  have hU0c := locuc_cmul (ofR β) hU0
  have hD0c := rdecay_cmul' (ofR β) hD0
  have hUn := locuc_negf hU0c
  have hDn := rdecay_negf hD0c
  have hUs := locuc_add hU1c hUn
  have hDs := rdecay_add hD1c hDn
  have e := eqv_trans (HInt_add hU1c hD1c hUn hDn hUs hDs) (add_respects (HInt_cmul _ hU1 hD1 hU1c hD1c)
    (eqv_trans (HInt_neg hU0c hD0c hUn hDn) (neg_respects (HInt_cmul _ hU0 hD0 hU0c hD0c))))
  have hm := HInt_re_mono hUg hDg hUs hDs fun u hu => by
    have hc1 := (add_respects (mul_respects (eqv_refl (ofR α)) (eE_absQ x1 (R.exp L1) hu))
      (neg_respects (mul_respects (eqv_refl (ofR β)) (eE_absQ x2 (R.exp L2) hu)))).1
    refine R.le_of_le_of_eqv (hpt u hu) (R.eqv_symm (R.eqv_trans hc1 (R.add_respects (re_ofR_mul _ _)
      (R.neg_respects (re_ofR_mul _ _)))))
  refine R.le_trans (R.le_of_le_of_eqv hm e.1) (R.le_of_eqv ?_)
  exact R.add_respects (re_ofR_mul _ _) (R.neg_respects (re_ofR_mul _ _))

theorem HI_cmulQ (γ : R) (L : R) {Kk : Nat} (hlam : R.Le (R.ofQ (invSucc Kk)) (R.exp L)) (x : Q) :
    R.Eqv (HInt (fun u => ofR γ * eE (vQ x) (-ofR (R.exp L)) u)
      (locuc_cmul (ofR γ) (eE_locuc (vQ x) (ofR (R.exp L))))
      (rdecay_cmul' (ofR γ) (eE_rdecay (norm_le_cxM (vQ x)) hlam))).re (γ * (TQ L hlam x).re) :=
  R.eqv_trans (HInt_cmul _ (eE_locuc (vQ x) (ofR (R.exp L))) (eE_rdecay (norm_le_cxM (vQ x)) hlam) _ _).1
    (re_ofR_mul _ _)

/-! ## The telescoping in `λ` -/

/-- `P e^{−A} − P e^{−B} ≤ P e^{−A} (B − A)`. -/
theorem tel_pt {P A B : R} (hP : R.Le (R.ofQ 0) P) :
    R.Le (P * R.exp (-A) + -(P * R.exp (-B))) (P * R.exp (-A) * (B + -A)) := by
  have h1 := one_add_le_exp' (-(B + -A))
  have e1 : R.Eqv (R.exp (-B)) (R.exp (-A) * R.exp (-(B + -A))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [A, B] (e1 := .neg (.var 1))
      (e2 := .add (.neg (.var 0)) (.neg (.add (.var 1) (.neg (.var 0))))) fun v => by qrc)) (R.exp_add _ _)
  have h2 := R.mul_le_mul_left' (R.mul_nonneg hP (R.exp_nonneg (-A))) h1
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans h2 (R.le_of_eqv
    (R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm e1))))))) (R.le_of_eqv ?_)
  exact RE.eqv [P * R.exp (-A), A, B] (e1 := .add (.var 0) (.neg (.mul (.var 0) (.add (.const 1)
    (.neg (.add (.var 2) (.neg (.var 1))))))))
    (e2 := .mul (.var 0) (.add (.var 2) (.neg (.var 1)))) fun v => by qrc

/-- `P e^{−B} (B − A) ≤ P e^{−A} − P e^{−B}`. -/
theorem tel_ptL {P A B : R} (hP : R.Le (R.ofQ 0) P) :
    R.Le (P * R.exp (-B) * (B + -A)) (P * R.exp (-A) + -(P * R.exp (-B))) := by
  have h1 := one_add_le_exp' (B + -A)
  have e1 : R.Eqv (R.exp (-A)) (R.exp (-B) * R.exp (B + -A)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [A, B] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.var 1)) (.add (.var 1) (.neg (.var 0)))) fun v => by qrc)) (R.exp_add _ _)
  have h2 := R.mul_le_mul_left' (R.mul_nonneg hP (R.exp_nonneg (-B))) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_trans h2 (R.le_of_eqv
    (R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm e1))))) (R.le_refl _))
  exact RE.eqv [P * R.exp (-B), A, B] (e1 := .mul (.var 0) (.add (.var 2) (.neg (.var 1))))
    (e2 := .add (.mul (.var 0) (.add (.const 1) (.add (.var 2) (.neg (.var 1))))) (.neg (.var 0)))
    fun v => by qrc

/-- `e^{xt − Λeᵗ} = eˣᵗ e^{−Λeᵗ}`, `e^{(x+1)t − Λeᵗ} = eˣᵗ e^{−Λeᵗ} eᵗ`. -/
theorem exp_split (x : Q) (t Λ : R) :
    R.Eqv (R.exp (R.ofQ x * t + -(Λ * R.exp t))) (R.exp (R.ofQ x * t) * R.exp (-(Λ * R.exp t))) :=
  R.exp_add _ _

theorem exp_split1 (x : Q) (t Λ : R) :
    R.Eqv (R.exp (R.ofQ (x + 1) * t + -(Λ * R.exp t)))
      (R.exp (R.ofQ x * t) * R.exp (-(Λ * R.exp t)) * R.exp t) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [t, Λ * R.exp t]
    (e1 := .add (.mul (.const (x + 1)) (.var 0)) (.neg (.var 1)))
    (e2 := .add (.add (.mul (.const x) (.var 0)) (.neg (.var 1))) (.var 0)) fun v => by qrc)) ?_
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))

theorem tel_alg (P E1 W Λ1 Λ2 : R) :
    R.Eqv (P * E1 * (Λ2 * W + -(Λ1 * W))) ((Λ2 + -Λ1) * (P * E1 * W)) :=
  RE.eqv [P, E1, W, Λ1, Λ2] (e1 := .mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 4) (.var 2))
    (.neg (.mul (.var 3) (.var 2))))) (e2 := .mul (.add (.var 4) (.neg (.var 3)))
    (.mul (.mul (.var 0) (.var 1)) (.var 2))) fun v => by qrc

/-- **`T₁(x) − T₂(x) ≤ (λ₂ − λ₁) T₁(x+1)`** for `λ₁ ≤ λ₂`. -/
theorem telG (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (x : Q) :
    R.Le ((TQ L1 hl1 x).re + -(TQ L2 hl2 x).re) ((R.exp L2 + -R.exp L1) * (TQ L1 hl1 (x + 1)).re) := by
  have h := lin2 (locuc_cmul (ofR (R.exp L2 + -R.exp L1)) (eE_locuc (vQ (x + 1)) (ofR (R.exp L1))))
    (rdecay_cmul' (ofR (R.exp L2 + -R.exp L1)) (eE_rdecay (norm_le_cxM (vQ (x + 1))) hl1)) L1 L2 hl1 hl2 x x
    (R.ofQ 1) (R.ofQ 1) fun u hu => by
      refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _)
        (eE_absQ (x + 1) (R.exp L1) hu).1)))
      generalize R.abs u = t
      have hP := R.exp_nonneg (R.ofQ x * t)
      refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_trans (one_mulR _) (exp_split x t _))
        (R.neg_respects (R.eqv_trans (one_mulR _) (exp_split x t _))))) ?_
      refine R.le_trans (tel_pt hP) (R.le_of_eqv ?_)
      refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (RE.eqv [R.exp L1 * R.exp t, R.exp L2 * R.exp t]
        (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc)) ?_
      exact R.eqv_trans (tel_alg _ _ _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split1 x t _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h (R.le_of_eqv (HI_cmulQ _ L1 hl1 (x + 1))))
  exact R.add_respects (R.eqv_symm (one_mulR _)) (R.neg_respects (R.eqv_symm (one_mulR _)))

/-- **`(λ₂ − λ₁) T₂(x+1) ≤ T₁(x) − T₂(x)`** for `λ₁ ≤ λ₂`. -/
theorem telGL (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (x : Q) :
    R.Le ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1)).re) ((TQ L1 hl1 x).re + -(TQ L2 hl2 x).re) := by
  have h := lin2r (locuc_cmul (ofR (R.exp L2 + -R.exp L1)) (eE_locuc (vQ (x + 1)) (ofR (R.exp L2))))
    (rdecay_cmul' (ofR (R.exp L2 + -R.exp L1)) (eE_rdecay (norm_le_cxM (vQ (x + 1))) hl2)) L1 L2 hl1 hl2 x x
    (R.ofQ 1) (R.ofQ 1) fun u hu => by
      refine R.le_of_eqv_of_le (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _)
        (eE_absQ (x + 1) (R.exp L2) hu).1)) ?_
      generalize R.abs u = t
      have hP := R.exp_nonneg (R.ofQ x * t)
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (tel_ptL hP) (R.le_of_eqv (R.add_respects
        (R.eqv_symm (R.eqv_trans (one_mulR _) (exp_split x t _)))
        (R.neg_respects (R.eqv_symm (R.eqv_trans (one_mulR _) (exp_split x t _)))))))
      refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (exp_split1 x t _)) ?_
      refine R.eqv_trans (R.eqv_symm (tel_alg _ _ _ _ _)) (R.mul_respects (R.eqv_refl _) ?_)
      exact RE.eqv [R.exp L1 * R.exp t, R.exp L2 * R.exp t]
        (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (HI_cmulQ _ L2 hl2 (x + 1)))) (R.le_trans h (R.le_of_eqv ?_))
  exact R.add_respects (one_mulR _) (R.neg_respects (one_mulR _))

/-! ## On the grid `λₘ = (m+1) λ₀` -/

section Gen

variable (q : Nat)

abbrev Lg (m : Nat) : R := LbP (q + 1) m

/-- `λₘ₊₁ − λₘ = λₘ/(m+1)`. -/
theorem lam_step (m : Nat) :
    R.Eqv (R.exp (LbP (q + 1) (m + 1)) + -R.exp (LbP (q + 1) m)) (R.exp (LbP (q + 1) m) * R.ofQ (invSucc m)) :=
  R.eqv_trans (R.add_respects (expLbPg q (m + 1)) (R.neg_respects (expLbPg q m))) (R.eqv_trans
    (RE.eqv [R.exp lB] (e1 := .add (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1 + 1)))))
      (.neg (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1)))))))
      (e2 := .mul (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1))))) (.const (invSucc m)))
      fun v => by qrc) (R.mul_respects (R.eqv_symm (expLbPg q m)) (R.eqv_refl _)))

/-- `λₘ₊₁ − λₘ = λₘ₊₁/(m+2)`. -/
theorem lam_stepL (m : Nat) :
    R.Eqv (R.exp (LbP (q + 1) (m + 1)) + -R.exp (LbP (q + 1) m))
      (R.exp (LbP (q + 1) (m + 1)) * R.ofQ (invSucc (m + 1))) :=
  R.eqv_trans (R.add_respects (expLbPg q (m + 1)) (R.neg_respects (expLbPg q m))) (R.eqv_trans
    (RE.eqv [R.exp lB] (e1 := .add (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1 + 1)))))
      (.neg (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1)))))))
      (e2 := .mul (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1 + 1))))) (.const (invSucc (m + 1))))
      fun v => by qrc) (R.mul_respects (R.eqv_symm (expLbPg q (m + 1))) (R.eqv_refl _)))

/-- **`Tₘ(x) ≤ Tₘ₊₁(x) + (e^{−λₘ} + x Tₘ(x))/(m+1)`.** -/
theorem telU (m : Nat) (x : Q) :
    R.Le (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x).re ((TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) x).re +
      R.ofQ (invSucc m) * (R.exp (-R.exp (LbP (q + 1) m)) + R.ofQ x * (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x).re)) := by
  have h := telG _ _ (hlamP (q + 1) m) (hlamP (q + 1) (m + 1)) x
  have hr := TQ_rec (LbP (q + 1) m) (hlamP (q + 1) m) (x + 1)
  have ex := TQ_congr (LbP (q + 1) m) (hlamP (q + 1) m) (x := x + 1 + -1) (y := x) (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring)
  have e : R.Eqv ((R.exp (LbP (q + 1) (m + 1)) + -R.exp (LbP (q + 1) m)) *
      (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (x + 1)).re)
      (R.ofQ (invSucc m) * (R.exp (-R.exp (LbP (q + 1) m)) + R.ofQ x * (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x).re)) := by
    refine R.eqv_trans (R.mul_respects (lam_step q m) (R.eqv_refl _)) ?_
    refine R.eqv_trans (RE.eqv [R.exp (LbP (q + 1) m), (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (x + 1)).re]
      (e1 := .mul (.mul (.var 0) (.const (invSucc m))) (.var 1))
      (e2 := .mul (.const (invSucc m)) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
    refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
    refine R.mul_respects (R.ofQ_eqv ?_) ex
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x).re = A at h e ⊢
  generalize (TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) x).re = B at h e ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0)
    (.neg (.var 1)))) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.le_trans h (R.le_of_eqv e)))

/-- **`Tₘ₊₁(x) + (e^{−λₘ₊₁} + x Tₘ₊₁(x))/(m+2) ≤ Tₘ(x)`.** -/
theorem telL (m : Nat) (x : Q) :
    R.Le ((TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) x).re + R.ofQ (invSucc (m + 1)) *
      (R.exp (-R.exp (LbP (q + 1) (m + 1))) + R.ofQ x * (TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) x).re))
      (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x).re := by
  have h := telGL _ _ (hlamP (q + 1) m) (hlamP (q + 1) (m + 1)) x
  have hr := TQ_rec (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) (x + 1)
  have ex := TQ_congr (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) (x := x + 1 + -1) (y := x) (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring)
  have e : R.Eqv ((R.exp (LbP (q + 1) (m + 1)) + -R.exp (LbP (q + 1) m)) *
      (TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) (x + 1)).re)
      (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbP (q + 1) (m + 1))) +
        R.ofQ x * (TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) x).re)) := by
    refine R.eqv_trans (R.mul_respects (lam_stepL q m) (R.eqv_refl _)) ?_
    refine R.eqv_trans (RE.eqv [R.exp (LbP (q + 1) (m + 1)),
      (TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) (x + 1)).re]
      (e1 := .mul (.mul (.var 0) (.const (invSucc (m + 1)))) (.var 1))
      (e2 := .mul (.const (invSucc (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
    refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
    refine R.mul_respects (R.ofQ_eqv ?_) ex
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x).re = A at h e ⊢
  generalize (TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) x).re = B at h e ⊢
  generalize R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbP (q + 1) (m + 1))) + R.ofQ x * B) = C at h e ⊢
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (R.eqv_symm e)) h))
    (R.le_of_eqv (RE.eqv [A, B] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0)
      fun v => by qrc))

/-- `e^{−λₘ} ≥ e₀^{m+1}` from `e₀ ≤ e^{−λ₀}`. -/
theorem epsLg {e0 : Q} (he : R.Le (R.ofQ e0) (R.exp (-R.exp (LbP (q + 1) 0)))) (he0 : Q.Le 0 e0) :
    ∀ m, R.Le (R.ofQ (pwQ e0 (m + 1))) (R.exp (-R.exp (LbP (q + 1) m)))
  | 0 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (pwQ e0 (0 + 1))) (e2 := .const e0)
      fun v => by unfold pwQ pwQ; qrc)) he
  | m + 1 => by
    have ih := epsLg he he0 m
    have e : R.Eqv (R.exp (-R.exp (LbP (q + 1) (m + 1))))
        (R.exp (-R.exp (LbP (q + 1) m)) * R.exp (-R.exp (LbP (q + 1) 0))) := by
      refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
      refine R.eqv_trans (R.neg_respects (expLbPg q (m + 1))) (R.eqv_trans ?_ (R.add_respects
        (R.neg_respects (R.eqv_symm (expLbPg q m))) (R.neg_respects (R.eqv_symm (expLbPg q 0)))))
      exact RE.eqv [R.exp lB] (e1 := .neg (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1 + 1))))))
        (e2 := .add (.neg (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (m + 1))))))
          (.neg (.mul (.var 0) (.mul (.const (invSucc q)) (.const (mq (0 + 1))))))) fun v => by qrc
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (pwQ e0 (m + 1 + 1)))
      (e2 := .mul (.const (pwQ e0 (m + 1))) (.const e0)) fun _ => Q.eqv_refl _))
      (R.le_trans (rmul_le2 ih he (R.exp_nonneg _) (R.ofQ_le he0)) (R.le_of_eqv (R.eqv_symm e)))

theorem TQ_le_one (m : Nat) {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) {x : Q} (hx : Q.Le x 1) :
    R.Le (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x).re (R.ofQ (Umg q m * pwQ r (m + 1))) :=
  R.le_trans (TQ_mono _ _ hx) (R.le_trans (R.le_of_eqv (TQ1 _ _)) (R.le_trans (rmul_le2 (iotaUg q m)
    (epsUg q hG hr m) (R.ofQ_le (Umg_nonneg q m)) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _)))))

/-! ## The rational tables -/

/-- The `m`-th entry of a table. -/
def lgQ (l : List Q) (m : Nat) : Q := l.getD m 0

/-- **The upper chain**: `Tₘ(ε) ≤ Uₘ` for `m ≤ M`. -/
theorem chainU {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (k : Nat) (U : List Q) (M : Nat)
    (hc : ∀ m, m < M → Q.Le (lgQ U (m + 1) + invSucc m * (pwQ r (m + 1) + invSucc k * (Umg q m * pwQ r (m + 1))))
      (lgQ U m))
    (he : Q.Le (Umg q M * pwQ r (M + 1)) (lgQ U M)) :
    ∀ d, d ≤ M → R.Le (TQ (LbP (q + 1) (M - d)) (hlamP (q + 1) (M - d)) (invSucc k)).re (R.ofQ (lgQ U (M - d)))
  | 0, _ => R.le_trans (TQ_le_one q M hG hr (invSucc_le1 k)) (R.ofQ_le he)
  | d + 1, hd => by
    have ih := chainU hG hr k U M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telU q m (invSucc k)
    have h1 := TQ_le_one q m hG hr (invSucc_le1 k)
    have hE := epsUg q hG hr m
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc m) := invSucc_nonneg _
    refine R.le_trans ht (R.le_trans ?_ (R.ofQ_le (hc m (by omega))))
    refine R.le_trans (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') (R.add_le_add hE
      (R.mul_le_mul_left' (R.ofQ_le hk) h1)))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (lgQ U (m + 1))) (.mul (.const (invSucc m)) (.add (.const (pwQ r (m + 1)))
      (.mul (.const (invSucc k)) (.const (Umg q m * pwQ r (m + 1)))))))
      (e2 := .const (lgQ U (m + 1) + invSucc m * (pwQ r (m + 1) + invSucc k * (Umg q m * pwQ r (m + 1)))))
      fun _ => Q.eqv_refl _

/-- **The lower chain**: `Tₘ(−ε) ≥ Lₘ` for `m ≤ M`. -/
theorem chainL {r e0 : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbP (q + 1) 0)))) (he00 : Q.Le 0 e0) (k : Nat) (L : List Q) (M : Nat)
    (hc : ∀ m, m < M → Q.Le (lgQ L m) (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) +
      -(invSucc k * (Umg q (m + 1) * pwQ r (m + 2))))))
    (he : Q.Le (lgQ L M) 0) :
    ∀ d, d ≤ M → R.Le (R.ofQ (lgQ L (M - d))) (TQ (LbP (q + 1) (M - d)) (hlamP (q + 1) (M - d)) (-invSucc k)).re
  | 0, _ => R.le_trans (R.ofQ_le he) (TQ_nonneg _ _ _)
  | d + 1, hd => by
    have ih := chainL hG hr he0 he00 k L M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telL q m (-invSucc k)
    have h1 := TQ_le_one q (m + 1) hG hr (ninvSucc_le1 k)
    have hE := epsLg q he0 he00 (m + 1)
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    refine R.le_trans (R.ofQ_le (hc m (by omega))) (R.le_trans ?_ ht)
    generalize (TQ (LbP (q + 1) (m + 1)) (hlamP (q + 1) (m + 1)) (-invSucc k)).re = B at ih h1 ⊢
    have h2 : R.Le (R.ofQ (pwQ e0 (m + 2)) + -(R.ofQ (invSucc k) * R.ofQ (Umg q (m + 1) * pwQ r (m + 2))))
        (R.exp (-R.exp (LbP (q + 1) (m + 1))) + R.ofQ (-invSucc k) * B) :=
      R.le_trans (R.add_le_add hE (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk) h1))) (R.le_of_eqv
        (RE.eqv [R.exp (-R.exp (LbP (q + 1) (m + 1))), B] (e1 := .add (.var 0) (.neg (.mul (.const (invSucc k))
          (.var 1)))) (e2 := .add (.var 0) (.mul (.const (-invSucc k)) (.var 1))) fun v => by qrc))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') h2))
    exact RE.eqv [] (e1 := .const (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) +
        -(invSucc k * (Umg q (m + 1) * pwQ r (m + 2))))))
      (e2 := .add (.const (lgQ L (m + 1))) (.mul (.const (invSucc (m + 1))) (.add (.const (pwQ e0 (m + 2)))
        (.neg (.mul (.const (invSucc k)) (.const (Umg q (m + 1) * pwQ r (m + 2))))))))
      fun _ => Q.eqv_refl _

/-! ## The terms -/

section Cert

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- `ιlo = 0.90025·p/(m+1) ≤ ιₘ`. -/
abbrev iLo (m : Nat) : Q := mq (q + 1) * ilo17 * invSucc m

theorem iota_geg (m : Nat) : R.Le (R.ofQ (iLo q m)) (R.exp (-LbP (q + 1) m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (iLo q m))
    (e2 := .mul (.const ilo17) (.mul (.const (mq (q + 1))) (.const (invSucc m)))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg iota0_ge (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbPg_neg q m))))

theorem iLo_nonneg (m : Nat) : Q.Le 0 (iLo q m) :=
  Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (by unfold ilo17; decide)) (invSucc_nonneg _)

theorem termLinQ (m : Nat) (x1 x2 : Q) (α β : R)
    (hpt : ∀ t Y : R, R.Le (R.ofQ 0) t →
      R.Le (α * R.exp (R.ofQ x1 * t + -Y) + -(β * R.exp (R.ofQ x2 * t + -Y)))
        (R.ofQ (ofInt (c (m + 1))) * (t * R.exp (t + -Y)))) :
    R.Le (α * (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x1).re + -(β * (TQ (LbP (q + 1) m) (hlamP (q + 1) m) x2).re))
      (termDP (q + 1) c hc m).re :=
  lin2 (gDP_locuc (q + 1) hc m) (rdecay_m (gDP_tpb (q + 1) hc) m) _ _ _ _ x1 x2 α β fun u hu =>
    R.le_of_le_of_eqv (hpt (R.abs u) (R.exp (LbP (q + 1) m) * R.exp (R.abs u)) (R.abs_nonneg u))
      (R.eqv_symm (gDP_real (q + 1) c m u).1)

/-- **`c(m+1) ≥ −t ⇒ term ≥ −t ιₘ Tₘ(ε)`**, `ε = 1/(k+1)`. -/
theorem termNegJ (m t k : Nat) (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (-(R.ofQ (mq t) * (R.exp (-LbP (q + 1) m) * (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (invSucc k)).re)))
      (termDP (q + 1) c hc m).re := by
  have hL := termLinQ q c hc m 1 (1 + invSucc k) (R.ofQ (mq t * mq (k + 1))) (R.ofQ (mq t * mq (k + 1)))
    fun s Y hs => by
      -- `t(k+1)(X − e^{εs}X) ≤ −t s X ≤ c s X`
      have hX := R.exp_nonneg (s + -Y)
      have e1 : R.Eqv (R.exp (R.ofQ 1 * s + -Y)) (R.exp (s + -Y)) :=
        R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.var 1)))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
      have e2 : R.Eqv (R.exp (R.ofQ (1 + invSucc k) * s + -Y)) (R.exp (R.ofQ (invSucc k) * s) * R.exp (s + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const (1 + invSucc k)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.exp_add _ _)
      have h1 := one_add_le_exp' (R.ofQ (invSucc k) * s)
      -- `s ≤ (k+1)(e^{εs} − 1)`
      have h2 : R.Le s (R.ofQ (mq (k + 1)) * (R.exp (R.ofQ (invSucc k) * s) + -R.ofQ 1)) := by
        refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .var 0) (e2 := .mul (.const (mq (k + 1)))
          (.add (.add (.const 1) (.mul (.const (invSucc k)) (.var 0))) (.neg (.const 1)))) fun v => by qrc))
          (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add h1 (R.le_refl _)))
      have h3 := R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg t)) (R.mul_le_mul_nonneg h2 hX))
      have hq : Q.Le (-mq t) (ofInt (c (m + 1))) := by
        unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
      have h4 := R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg hs hX)
      refine R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
        (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))) ?_
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_trans (R.le_of_eqv ?_) h4))
      · exact RE.eqv [R.exp (s + -Y), R.exp (R.ofQ (invSucc k) * s)]
          (e1 := .add (.mul (.const (mq t * mq (k + 1))) (.var 0))
            (.neg (.mul (.const (mq t * mq (k + 1))) (.mul (.var 1) (.var 0)))))
          (e2 := .neg (.mul (.const (mq t)) (.mul (.mul (.const (mq (k + 1))) (.add (.var 1) (.neg (.const 1))))
            (.var 0)))) fun v => by qrc
      · exact RE.eqv [s, R.exp (s + -Y)] (e1 := .neg (.mul (.const (mq t)) (.mul (.var 0) (.var 1))))
          (e2 := .mul (.const (-mq t)) (.mul (.var 0) (.var 1))) fun v => by qrc
  have hd := TQ_diff (LbP (q + 1) m) (hlamP (q + 1) m) (invSucc k)
  refine R.le_trans (R.le_of_eqv ?_) hL
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (1 + invSucc k)).re = A at hd ⊢
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) 1).re = C at hd ⊢
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (invSucc k)).re = T at hd ⊢
  generalize R.exp (-LbP (q + 1) m) = I at hd ⊢
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [A, C]
    (e1 := .add (.mul (.const (mq t * mq (k + 1))) (.var 1)) (.neg (.mul (.const (mq t * mq (k + 1))) (.var 0))))
    (e2 := .neg (.mul (.const (mq t * mq (k + 1))) (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) hd))))
  exact RE.eqv [I, T] (e1 := .neg (.mul (.const (mq t)) (.mul (.var 0) (.var 1))))
    (e2 := .neg (.mul (.const (mq t * mq (k + 1))) (.mul (.var 0) (.mul (.const (invSucc k)) (.var 1)))))
    fun v => by qrc

/-- **`c(m+1) ≥ s ≥ 0 ⇒ term ≥ s ιₘ Tₘ(−ε)`**, `ε = 1/(k+1)`. -/
theorem termPosJ (m s k : Nat) (hct : ((s : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (mq s) * (R.exp (-LbP (q + 1) m) * (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (-invSucc k)).re))
      (termDP (q + 1) c hc m).re := by
  have hL := termLinQ q c hc m 1 (1 + -invSucc k) (R.ofQ (mq s * mq (k + 1))) (R.ofQ (mq s * mq (k + 1)))
    fun w Y hw => by
      have hX := R.exp_nonneg (w + -Y)
      have e1 : R.Eqv (R.exp (R.ofQ 1 * w + -Y)) (R.exp (w + -Y)) :=
        R.exp_respects (RE.eqv [w, Y] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.var 1)))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
      have e2 : R.Eqv (R.exp (R.ofQ (1 + -invSucc k) * w + -Y))
          (R.exp (R.ofQ (-invSucc k) * w) * R.exp (w + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [w, Y] (e1 := .add (.mul (.const (1 + -invSucc k)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.mul (.const (-invSucc k)) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.exp_add _ _)
      have h1 := one_add_le_exp' (R.ofQ (-invSucc k) * w)
      have h2 : R.Le (R.ofQ (mq (k + 1)) * (R.ofQ 1 + -R.exp (R.ofQ (-invSucc k) * w))) w := by
        refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (R.le_refl _)
          (R.neg_le_neg h1))) (R.le_of_eqv (RE.eqv [w] (e1 := .mul (.const (mq (k + 1)))
          (.add (.const 1) (.neg (.add (.const 1) (.mul (.const (-invSucc k)) (.var 0))))))
          (e2 := .var 0) fun v => by qrc))
      have h3 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg s)) (R.mul_le_mul_nonneg h2 hX)
      have hq : Q.Le (mq s) (ofInt (c (m + 1))) := by
        unfold Q.Le mq ofInt; push_cast; omega
      have h4 := R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg hw hX)
      refine R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
        (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))) ?_
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 h4)
      exact RE.eqv [R.exp (w + -Y), R.exp (R.ofQ (-invSucc k) * w)]
        (e1 := .add (.mul (.const (mq s * mq (k + 1))) (.var 0))
          (.neg (.mul (.const (mq s * mq (k + 1))) (.mul (.var 1) (.var 0)))))
        (e2 := .mul (.const (mq s)) (.mul (.mul (.const (mq (k + 1))) (.add (.const 1) (.neg (.var 1))))
          (.var 0))) fun v => by qrc
  have hd := TQ_diff (LbP (q + 1) m) (hlamP (q + 1) m) (-invSucc k)
  refine R.le_trans (R.le_of_eqv ?_) hL
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (1 + -invSucc k)).re = A at hd ⊢
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) 1).re = C at hd ⊢
  generalize (TQ (LbP (q + 1) m) (hlamP (q + 1) m) (-invSucc k)).re = T at hd ⊢
  generalize R.exp (-LbP (q + 1) m) = I at hd ⊢
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [A, C]
    (e1 := .add (.mul (.const (mq s * mq (k + 1))) (.var 1)) (.neg (.mul (.const (mq s * mq (k + 1))) (.var 0))))
    (e2 := .neg (.mul (.const (mq s * mq (k + 1))) (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) hd))))
  exact RE.eqv [I, T] (e1 := .mul (.const (mq s)) (.mul (.var 0) (.var 1)))
    (e2 := .neg (.mul (.const (mq s * mq (k + 1))) (.mul (.var 0) (.mul (.const (-invSucc k)) (.var 1)))))
    fun v => by qrc

/-! ## The head with the tables -/

/-- The head bound of the term `m` (`n = m + 1`). -/
def hd4 (U L : List Q) (tb : List (Nat × Int × Nat)) (m : Nat) : Q :=
  if tbD tb (m + 1) < 0 then -(mq (-(tbD tb (m + 1))).toNat * (Umg q m * lgQ U m))
  else mq (tbD tb (m + 1)).toNat * (iLo q m * lgQ L m)

/-- The tables' hypotheses. -/
structure Tabs (r e0 : Q) (k : Nat) (U L : List Q) (M : Nat) : Prop where
  hU : ∀ m, m < M → Q.Le (lgQ U (m + 1) + invSucc m * (pwQ r (m + 1) + invSucc k * (Umg q m * pwQ r (m + 1))))
    (lgQ U m)
  hUe : Q.Le (Umg q M * pwQ r (M + 1)) (lgQ U M)
  hL : ∀ m, m < M → Q.Le (lgQ L m) (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) +
      -(invSucc k * (Umg q (m + 1) * pwQ r (m + 2)))))
  hLe : Q.Le (lgQ L M) 0

theorem termTb4 {r e0 : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbP (q + 1) 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : Tabs q r e0 k U L M) (tb : List (Nat × Int × Nat)) (m : Nat) (hmM : m ≤ M)
    (hd : tbD tb (m + 1) ≤ c (m + 1)) :
    R.Le (R.ofQ (hd4 q U L tb m)) (termDP (q + 1) c hc m).re := by
  have hTU := chainU q hG hr k U M ht.hU ht.hUe (M - m) (by omega)
  rw [show M - (M - m) = m by omega] at hTU
  have hTL := chainL q hG hr he0 he00 k L M ht.hL ht.hLe (M - m) (by omega)
  rw [show M - (M - m) = m by omega] at hTL
  unfold hd4
  by_cases hn : tbD tb (m + 1) < 0
  · rw [if_pos hn]
    have h := termNegJ q c hc m (-(tbD tb (m + 1))).toNat k (by omega)
    refine R.le_trans ?_ h
    have hb := rmul_le2 (iotaUg q m) hTU (R.ofQ_le (Umg_nonneg q m)) (TQ_nonneg _ _ _)
    refine R.le_trans (R.le_of_eqv ?_) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb))
    exact RE.eqv [] (e1 := .const (-(mq (-(tbD tb (m + 1))).toNat * (Umg q m * lgQ U m))))
      (e2 := .neg (.mul (.const (mq (-(tbD tb (m + 1))).toNat)) (.mul (.const (Umg q m)) (.const (lgQ U m)))))
      fun _ => Q.eqv_refl _
  · rw [if_neg hn]
    have h := termPosJ q c hc m (tbD tb (m + 1)).toNat k (by omega)
    refine R.le_trans ?_ h
    have hb := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (iLo_nonneg q m)) hTL)
      (R.mul_le_mul_nonneg (iota_geg q m) (TQ_nonneg _ _ _))
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb)
    exact RE.eqv [] (e1 := .const (mq (tbD tb (m + 1)).toNat * (iLo q m * lgQ L m)))
      (e2 := .mul (.const (mq (tbD tb (m + 1)).toNat)) (.mul (.const (iLo q m)) (.const (lgQ L m))))
      fun _ => Q.eqv_refl _

/-- The lower bounds of the partial sums. -/
def Lw4 (U L : List Q) (tb : List (Nat × Int × Nat)) : Nat → Q
  | 0 => mq 1 * (iLo q 0 * lgQ L 0)
  | N + 1 => if tbD tb (N + 1 + 1) = 0 then Lw4 U L tb N else Lw4 U L tb N + hd4 q U L tb (N + 1)

theorem head_sum4 {r e0 : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbP (q + 1) 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : Tabs q r e0 k U L M) (tb : List (Nat × Int × Nat)) (h1 : c 1 = 1) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ n, 2 ≤ n → n ≤ N0 + 1 → tbD tb n ≤ c n) :
    ∀ N, N ≤ N0 → R.Le (R.ofQ (Lw4 q U L tb N)) (dsum (termDP (q + 1) c hc) N).re
  | 0, _ => by
    have hTL := chainL q hG hr he0 he00 k L M ht.hL ht.hLe M (Nat.le_refl _)
    rw [show M - M = 0 by omega] at hTL
    have h := termPosJ q c hc 0 1 k (by rw [h1]; decide)
    refine R.le_trans ?_ h
    have hb := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (iLo_nonneg q 0)) hTL)
      (R.mul_le_mul_nonneg (iota_geg q 0) (TQ_nonneg _ _ _))
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb)
    exact RE.eqv [] (e1 := .const (mq 1 * (iLo q 0 * lgQ L 0)))
      (e2 := .mul (.const (mq 1)) (.mul (.const (iLo q 0)) (.const (lgQ L 0)))) fun _ => Q.eqv_refl _
  | N + 1, h => by
    have ih := head_sum4 hG hr he0 he00 ht tb h1 N0 hNM hlow N (by omega)
    have hl := hlow (N + 1 + 1) (by omega) (by omega)
    show R.Le (R.ofQ (if tbD tb (N + 1 + 1) = 0 then Lw4 q U L tb N else Lw4 q U L tb N + hd4 q U L tb (N + 1)))
      ((dsum (termDP (q + 1) c hc) N).re + (termDP (q + 1) c hc (N + 1)).re)
    by_cases hz : tbD tb (N + 1 + 1) = 0
    · rw [if_pos hz]
      have ht0 := termBtE (q + 1) c hc (N + 1) 0 einv_le17 (by omega)
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw4 q U L tb N))
        (e2 := .add (.const (Lw4 q U L tb N)) (.const 0)) fun v => by qrc))
        (R.add_le_add ih (R.le_trans (R.le_of_eqv ?_) ht0))
      exact RE.eqv [(TT (LbP (q + 1) (N + 1)) (hlamP (q + 1) (N + 1)) 2).re] (e1 := .const 0)
        (e2 := .mul (.const (-(mq 0 * E117))) (.var 0)) fun v => by qrc
    · rw [if_neg hz]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw4 q U L tb N + hd4 q U L tb (N + 1)))
        (e2 := .add (.const (Lw4 q U L tb N)) (.const (hd4 q U L tb (N + 1)))) fun _ => Q.eqv_refl _))
        (R.add_le_add ih (termTb4 q c hc hG hr he0 he00 ht tb (N + 1) (by omega) hl))

/-- `C = Lw4 N − Kt A r^{N+2}`. -/
def Cc4 (a b : Nat) (U L : List Q) (tb : List (Nat × Int × Nat)) (N : Nat) : Q :=
  Lw4 q U L tb N + -(Ktg a b * Atg q * pwQ (rr a b) (N + 2))

theorem tail_sum4 {a b : Nat} {e0 : Q} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b)))
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbP (q + 1) 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : Tabs q (rr a b) e0 k U L M) (tb : List (Nat × Int × Nat)) (h1 : c 1 = 1) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ n, 2 ≤ n → n ≤ N0 + 1 → tbD tb n ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) :
    ∀ d, R.Le (R.ofQ (Cc4 q a b U L tb N0) + R.ofQ (Ktg a b * Atg q) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))
      (dsum (termDP (q + 1) c hc) (N0 + d)).re
  | 0 => by
    have h := head_sum4 q c hc hG (rr_nonneg a b) he0 he00 ht tb h1 N0 hNM hlow N0 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ (Cc4 q a b U L tb N0) + R.ofQ (Ktg a b * Atg q) * R.ofQ (pwQ (rr a b) (N0 + 0 + 2)))
        (R.ofQ (Lw4 q U L tb N0)) := by
      unfold Cc4
      generalize Lw4 q U L tb N0 = x
      generalize Ktg a b * Atg q = k
      show R.Eqv (R.ofQ (x + -(k * pwQ (rr a b) (N0 + 2))) + R.ofQ k * R.ofQ (pwQ (rr a b) (N0 + 2))) (R.ofQ x)
      generalize pwQ (rr a b) (N0 + 2) = y
      exact RE.eqv [] (e1 := .add (.const (x + -(k * y))) (.mul (.const k) (.const y)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sum4 hG he0 he00 ht tb h1 N0 hNM hlow h6 hU d
    have hT : R.Le (-(R.ofQ (Atg q) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))) (termDP (q + 1) c hc (N0 + d + 1)).re :=
      tail_termg q c hc hG (rr_nonneg a b) h6 (m := N0 + d + 1) (by omega)
    exact R.le_trans (R.le_of_eqv (tail_keyg a b (Cc4 q a b U L tb N0) (Atg q) (pwQ (rr a b) (N0 + d + 2))))
      (R.add_le_add ih hT)

/-- **`Re Λ'(1) ≥ 2T`** for `Λ = LamP p (−1) c`, from the tables, `c 1 = 1`, `c n ≥ tbD tb n`
  (`2 ≤ n ≤ N0 + 1 ≤ M + 1`), `|c(n)| ≤ 6n` and the rational check `T ≤ Cc4 …`. -/
theorem LamPD_one_ge4 {a b : Nat} {e0 : Q} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b)))
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbP (q + 1) 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : Tabs q (rr a b) e0 k U L M) (tb : List (Nat × Int × Nat)) (h1 : c 1 = 1) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ n, 2 ≤ n → n ≤ N0 + 1 → tbD tb n ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) {T : Q} (hC : Q.Le T (Cc4 q a b U L tb N0)) :
    R.Le (R.ofQ (T + T)) (LamPD (q + 1) (-1) c hc oneB).re := by
  have hI : R.Le (R.ofQ T) (IvCP' (q + 1) c hc oneB).re := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCP'_tsum (q + 1) c hc).1))
    refine dLim_re_ge _ N0 fun N hN => ?_
    obtain ⟨d, rfl⟩ : ∃ d, N = N0 + d := ⟨N - N0, by omega⟩
    refine R.le_trans (R.ofQ_le hC) (R.le_trans ?_ (tail_sum4 q c hc hG he0 he00 ht tb h1 N0 hNM hlow h6 hU d))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Cc4 q a b U L tb N0))
      (e2 := .add (.const (Cc4 q a b U L tb N0)) (.const 0)) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Ktg_nonneg a b) (Atg_nonneg q)))
        (R.ofQ_le (pwQ_nonneg (rr_nonneg a b) _))))
  exact R.le_trans (R.le_trans (R.le_of_eqv (ofQ_addG _ _)) (R.add_le_add hI hI))
    (R.le_of_eqv (R.eqv_symm (LamPD_one (q + 1) c hc).1))

end Cert

end Gen

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.chainU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainU

/-- info: 'TDLean.Millennium.BSD.MCx.termTb4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termTb4

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD_one_ge4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD_one_ge4
