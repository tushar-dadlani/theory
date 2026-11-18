/-
  TDLean.Constructive.CxWeilGram3Z -- **W933: the zero side of the `k = 3` Gram certificate, and both zero sides
  with the weight in closed form** (move 10, family certificates).

  * **`Cx.weil_gram3_zeros`** (the `k = 3` copy of `Cx.weil_gram2_zeros`, W926): over certified zero lists at good
    heights, `‖π·Σᵢ adW (admF3 c₀ c₁ c₂)(ρᵢ) − Q₃(c)‖ ≤ C/(n′+1)`;
  * **`Cx.weil_gram2_zeros_closed`**, **`Cx.weil_gram3_zeros_closed`**: the same with the summed weight written out
    (W931 `Cx.adW_admF`, W932 `Cx.adW_admF3`, pointwise at every point, so no apartness bound at the zeros):
    `π·Σᵢ ((c₀² + c₁²) + 2c₀c₁ cos zᵢ)·h(zᵢ)` resp.
    `π·Σᵢ ((c₀² + c₁² + c₂²) + 2(c₀c₁ + c₁c₂) cos(zᵢ/2) + 2c₀c₂ cos zᵢ)·h(zᵢ)`, `zᵢ = wC·ρᵢ + wD` (`= γᵢ` on the
    line), tends to the Gram form, which is `≥ 8.1·10⁻⁴·|c|²` resp. `≥ 5·10⁻⁴·|c|²` (W926, W930).

  So `π·Σ_ρ |F̂(γ)|²` (zeros through the contour limit) is the positive definite Gram form on
  `span{hat, hat(x − 1)}` and on `span{hat, hat(x − ½), hat(x − 1)}`. Unconditional; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecHalf

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The zero side, `k = 3`**: over certified zero lists at good heights, `π·Σᵢ adW (admF3 c)(ρᵢ)` is within
  `C/(n′+1)` of the Gram form `Q₃(c)`. -/
theorem weil_gram3_zeros (c0 c1 c2 : R) {k Kg : Nat} (G : WSide k Kg) {n' : Nat} (hk : gkW (admF3 c0 c1 c2) n' ≤ k)
    {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (ofR R.pi * sumW (adW (admF3 c0 c1 c2)) zs n + -ofR (qG3 c0 c1 c2)))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec (admF3 c0 c1 c2)).1 + 4 * ((admF3 c0 c1 c2).CH * Kg)) * invSucc n')) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (gWArith_F3 c0 c1 c2)))))
    (gzerosW_pi (admF3 c0 c1 c2) G hk hin n hMB zs h0s hap hc hlow hn)

/-- **The zero side, `k = 2`, weight written out**: `π·Σᵢ ((c₀² + c₁²) + 2c₀c₁ cos zᵢ)·h(zᵢ) → Q(c)`. -/
theorem weil_gram2_zeros_closed (c0 c1 : R) {k Kg : Nat} (G : WSide k Kg) {n' : Nat} (hk : gkW (admF c0 c1) n' ≤ k)
    {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (ofR R.pi * sumW (fun w => (ofR (c0 * c0 + c1 * c1) + ofR (R.ofQ 2 * (c0 * c1)) * cosW (wC * w + wD)) *
        tfW w) zs n + -ofR (qG2 c0 c1)))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec (admF c0 c1)).1 + 4 * ((admF c0 c1).CH * Kg)) * invSucc n')) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _)
      (eqv_symm (sumW_cong (fun w => adW_admF c0 c1 w) n zs))) (eqv_refl _)))
    (weil_gram2_zeros c0 c1 G hk hin n hMB zs h0s hap hc hlow hn)

/-- **The zero side, `k = 3`, weight written out**:
  `π·Σᵢ ((c₀² + c₁² + c₂²) + 2(c₀c₁ + c₁c₂) cos(zᵢ/2) + 2c₀c₂ cos zᵢ)·h(zᵢ) → Q₃(c)`. -/
theorem weil_gram3_zeros_closed (c0 c1 c2 : R) {k Kg : Nat} (G : WSide k Kg) {n' : Nat}
    (hk : gkW (admF3 c0 c1 c2) n' ≤ k) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {Asep : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc Asep)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (ofR R.pi * sumW (fun w => (ofR (c0 * c0 + c1 * c1 + c2 * c2) +
        ofR (R.ofQ 2 * (c0 * c1 + c1 * c2)) * cosH (wC * w + wD) + ofR (R.ofQ 2 * (c0 * c2)) * cosW (wC * w + wD)) *
        tfW w) zs n + -ofR (qG3 c0 c1 c2)))
      (R.ofQ (mq (8 + 16 * (gedgeF_dec (admF3 c0 c1 c2)).1 + 4 * ((admF3 c0 c1 c2).CH * Kg)) * invSucc n')) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _)
      (eqv_symm (sumW_cong (fun w => adW_admF3 c0 c1 c2 w) n zs))) (eqv_refl _)))
    (weil_gram3_zeros c0 c1 c2 G hk hin n hMB zs h0s hap hc hlow hn)

end Cx

end TDLean.Constructive
