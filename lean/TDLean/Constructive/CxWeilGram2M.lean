/-
  TDLean.Constructive.CxWeilGram2M -- **W926: the meaning of the Gram certificate: Weil's functional on
  `span{hat, hat(x − 1)}` through the explicit formula** (move 10, family certificates; route (b)).

  Both Gram entries now come from the one generic chain: `W₀ = Re gWArith S0.adm` (the hat weight
  `z⁴H₀ = 6 − 4(e^{iz} + e^{−iz}) + (e^{2iz} + e^{−2iz})`, W924–W925; it agrees with the W907 value `Re WArith` to
  `10⁻¹⁰`, `Cx.W0_cross`) and `W₁ = Re gWArith S1.adm` (the symmetrised cross weight
  `z⁴H₁ = −4 + (7/2)(e^{iz} + e^{−iz}) − 2(e^{2iz} + e^{−2iz}) + ½(e^{3iz} + e^{−3iz})`, W917–W920).
  For real `c₀, c₁` and `F = c₀·hat + c₁·hat(· − 1)` the (symmetrised) weight of `F ∗ F̃` is
  **`Cx.admF c₀ c₁ = (c₀² + c₁²)·H₀ + 2c₀c₁·H₁`** (`Cx.AdmW.lin2`, W923).

  * `Cx.gWArith_F`: `gWArith (admF c₀ c₁) ≈ c₀²W₀ + 2c₀c₁W₁ + c₁²W₀` (linearity, W923; both entries real);
  * **`Cx.weil_gram2_strict`**: `c₀²W₀ + 2c₀c₁W₁ + c₁²W₀ ≥ 8.1·10⁻⁴·(c₀² + c₁²)` (eigenvalues `W₀ ± W₁ ≥ 8.1·10⁻⁴`,
    `Cx.g2Z_pd`), so the form is `≥ 0` and bounded away from `0` off the origin;
  * **`Cx.weil_gram2_meaning`**: for all real `c₀, c₁`: the explicit formula for the weight `admF c₀ c₁`
    (`Cx.gweil_explicit`, W922: along good heights `(1/2πi)∮ adW·ξ′/ξ → Q(c)/π`) holds with limit the Gram form
    `Q(c) = c₀²W₀ + 2c₀c₁W₁ + c₁²W₀`, and `Q(c) ≥ 8.1·10⁻⁴·(c₀² + c₁²)`;
  * **`Cx.weil_gram2_zeros`**: the zero side: over certified zero lists at good heights,
    `‖π·Σᵢ adW (admF c₀ c₁)(ρᵢ) − Q(c)‖ ≤ C/(n′+1)`, with `adW (admF c₀ c₁)(1/4 + iγ/2) = (c₀² + c₁²)H₀(γ) + 2c₀c₁H₁(γ)`
    (`Cx.adW_line`) and `Σᵢ` linear in the weight (`Cx.sumW_lin2`).

  So Weil's functional `F ↦ π·Σ_ρ |F̂|²(γ)` (zeros counted through the contour limit) is positive definite on the real
  span of `hat` and `hat(· − 1)`, unconditionally. This is a finite-dimensional positivity statement, not progress
  on RH; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWLin
import TDLean.Constructive.CxWeilFam0
import TDLean.Constructive.CxWeilGram2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The Gram form in the generic framework -/

/-- `W₀ = Re gWArith S0.adm` (the hat weight through the generic chain). -/
abbrev gZ0 : R := (gWArith S0.adm).re

/-- **The Gram form** `Q(c) = c₀²W₀ + 2c₀c₁W₁ + c₁²W₀`. -/
abbrev qG2 (c0 c1 : R) : R := c0 * c0 * gZ0 + R.ofQ 2 * (c0 * c1) * gW1 + c1 * c1 * gZ0

theorem g2Z_eig_chk : Q.Le g2Min (wZL + wFL) ∧ Q.Le g2Min (wZL + -wFU) := ⟨by decide +kernel, by decide +kernel⟩

/-- **The eigenvalues** `W₀ ± W₁ ≥ 8.1·10⁻⁴`. -/
theorem g2Z_pd : R.Le (R.ofQ g2Min) (gZ0 + gW1) ∧ R.Le (R.ofQ g2Min) (gZ0 + -gW1) :=
  ⟨R.le_trans (R.ofQ_le g2Z_eig_chk.1) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add WFam0_in.1.1 WFam1_in.1.1)),
   R.le_trans (R.ofQ_le g2Z_eig_chk.2) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add))
     (R.add_le_add WFam0_in.1.1 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-wFU)) (e2 := .neg (.const wFU))
       fun v => Q.eqv_refl _)) (R.neg_le_neg WFam1_in.1.2))))⟩

theorem qG2_split (c0 c1 W0 W1 : R) : R.Eqv (c0 * c0 * W0 + R.ofQ 2 * (c0 * c1) * W1 + c1 * c1 * W0)
    (R.ofQ (invSucc 1) * ((c0 + c1) * (c0 + c1) * (W0 + W1)) + R.ofQ (invSucc 1) * ((c0 + -c1) * (c0 + -c1) * (W0 + -W1))) :=
  RE.eqv [c0, c1, W0, W1]
    (e1 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 3)))
      (.mul (.mul (.var 1) (.var 1)) (.var 2)))
    (e2 := .add (.mul (.const (invSucc 1)) (.mul (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.add (.var 2) (.var 3))))
      (.mul (.const (invSucc 1)) (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))
        (.add (.var 2) (.neg (.var 3)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]
      push_cast; iring

theorem qG2_lo (c0 c1 : R) (m : Q) : R.Eqv
    (R.ofQ (invSucc 1) * ((c0 + c1) * (c0 + c1) * R.ofQ m) + R.ofQ (invSucc 1) * ((c0 + -c1) * (c0 + -c1) * R.ofQ m))
    (R.ofQ m * (c0 * c0 + c1 * c1)) :=
  RE.eqv [c0, c1]
    (e1 := .add (.mul (.const (invSucc 1)) (.mul (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.const m)))
      (.mul (.const (invSucc 1)) (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))) (.const m))))
    (e2 := .mul (.const m) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by
      simp only [RE.ev]; generalize m = p; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc]
      push_cast; iring

/-- **Strict positivity**: `Q(c) ≥ 8.1·10⁻⁴·(c₀² + c₁²)` for all real `c₀, c₁`. -/
theorem weil_gram2_strict (c0 c1 : R) : R.Le (R.ofQ g2Min * (c0 * c0 + c1 * c1)) (qG2 c0 c1) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have s1 := R.mul_le_mul_left' hh (R.mul_le_mul_left' (R.mul_self_nonneg (c0 + c1)) g2Z_pd.1)
  have s2 := R.mul_le_mul_left' hh (R.mul_le_mul_left' (R.mul_self_nonneg (c0 + -c1)) g2Z_pd.2)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (qG2_lo c0 c1 g2Min)))
    (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv (R.eqv_symm (qG2_split c0 c1 gZ0 gW1))))

theorem weil_gram2_nonneg (c0 c1 : R) : R.Le (R.ofQ 0) (qG2 c0 c1) :=
  R.le_trans (R.mul_nonneg (R.ofQ_le (by decide)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.mul_self_nonneg c0) (R.mul_self_nonneg c1))))
    (weil_gram2_strict c0 c1)

/-! ## The weight of `F ∗ F̃` -/

/-- **The symmetrised weight of `F ∗ F̃`**, `F = c₀·hat + c₁·hat(· − 1)`: `(c₀² + c₁²)·H₀ + 2c₀c₁·H₁`. -/
def admF (c0 c1 : R) : AdmW := AdmW.lin2 (ofR (c0 * c0 + c1 * c1)) (ofR (R.ofQ 2 * (c0 * c1))) S0.adm S1.adm

theorem gWArith_S0' : Eqv (gWArith S0.adm) (ofR gZ0) := ⟨R.eqv_refl _, WFam0_in.2⟩
theorem gWArith_S1' : Eqv (gWArith S1.adm) (ofR gW1) := ⟨R.eqv_refl _, WFam1_in.2⟩

theorem qG2_alg (c0 c1 W0 W1 : R) :
    R.Eqv ((c0 * c0 + c1 * c1) * W0 + R.ofQ 2 * (c0 * c1) * W1) (c0 * c0 * W0 + R.ofQ 2 * (c0 * c1) * W1 + c1 * c1 * W0) :=
  RE.eqv [c0, c1, W0, W1]
    (e1 := .add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 2))
      (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 3)))
    (e2 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 3)))
      (.mul (.mul (.var 1) (.var 1)) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
      push_cast; iring

/-- **The arithmetic side of `F ∗ F̃` is the Gram form**: `gWArith (admF c₀ c₁) ≈ Q(c)`. -/
theorem gWArith_F (c0 c1 : R) : Eqv (gWArith (admF c0 c1)) (ofR (qG2 c0 c1)) :=
  eqv_trans (gWArith_lin_re _ _ _ _ S0.adm S1.adm gWArith_S0' gWArith_S1') (ofR_respR (qG2_alg c0 c1 gZ0 gW1))

/-! ## The meaning -/

theorem lim_resp {X Y W : Cx} {b : R} (e : Eqv Y W) (h : R.Le (norm (X + -(cI * Y + cI * Y))) b) :
    R.Le (norm (X + -(cI * W + cI * W))) b :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (add_respects (mul_respects (eqv_refl _) (eqv_symm e))
    (mul_respects (eqv_refl _) (eqv_symm e)))))) h

/-- **Weil's functional on `span{hat, hat(x − 1)}`, through the explicit formula** (unconditional): for all real
  `c₀, c₁`, along good heights the contour integrals of the weight of `F ∗ F̃` converge to `2i·Q(c)` (i.e.
  `(1/2πi)∮ adW ξ′/ξ → Q(c)/π`), and `Q(c) ≥ 8.1·10⁻⁴·(c₀² + c₁²)`. -/
theorem weil_gram2_meaning (c0 c1 : R) :
    (∃ K : Nat, ∀ n k, gkW (admF c0 c1) n ≤ k → ∃ G : WSide k (KZw K),
      R.Le (norm (gwindW (admF c0 c1) G + -(cI * ofR (qG2 c0 c1) + cI * ofR (qG2 c0 c1))))
        (R.ofQ (mq (8 + 16 * (gedgeF_dec (admF c0 c1)).1 + 4 * ((admF c0 c1).CH * KZw K)) * invSucc n))) ∧
    R.Le (R.ofQ g2Min * (c0 * c0 + c1 * c1)) (qG2 c0 c1) :=
  ⟨match gweil_explicit (admF c0 c1) with
    | ⟨K, hK⟩ => ⟨K, fun n k hk => match hK n k hk with
      | ⟨G, hG⟩ => ⟨G, lim_resp (gWArith_F c0 c1) hG⟩⟩,
   weil_gram2_strict c0 c1⟩

/-- **The zero side**: over certified zero lists at good heights, `π·Σᵢ adW (admF c₀ c₁)(ρᵢ)` is within
  `C/(n′+1)` of the Gram form `Q(c)`. -/
theorem weil_gram2_zeros (c0 c1 : R) {k Kg : Nat} (G : WSide k Kg) {n' : Nat} (hk : gkW (admF c0 c1) n' ≤ k)
    {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (ofR R.pi * sumW (adW (admF c0 c1)) zs n + -ofR (qG2 c0 c1)))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec (admF c0 c1)).1 + 4 * ((admF c0 c1).CH * Kg)) * invSucc n')) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (gWArith_F c0 c1)))))
    (gzerosW_pi (admF c0 c1) G hk hin n hMB zs h0s hap hc hlow hn)

end Cx

end TDLean.Constructive
