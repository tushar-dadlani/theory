/-
  TDLean.Constructive.CxWeilZeros -- **W870: the Weil explicit formula over certified zero lists**
  (move 7, stage 3, item 7).

  On the good-height rectangles `rWk G` of W869, if the zeros of `ξ` inside are listed (separated, with the winding
  number equal to their count, and `|ξ| ≥ 1/(c′+1)` on the boundary for some `c′ ≤ cWk G`), the weighted argument
  principle (`Cx.windh_tfW`, W817) and the change of kernel index (`Cx.windh_mod`) give

  * **`Cx.windW_zeros`**: `∮_{∂(rWk G)} tfW ξ′/ξ = 2πi·Σ_{i<n} tfW(zᵢ)`;
  * **`Cx.zerosW_lim`**: `‖2πi·Σ_{i<n} tfW(zᵢ) − 2i·WArith‖ ≤ (8 + 16K_F + 4·CW·K)/(n′+1)` for `k ≥ kW n′`;
  * **`Cx.zerosW_pi`**: `‖π·Σ_{i<n} tfW(zᵢ) − WArith‖ ≤ (8 + 16K_F + 4·CW·K)/(n′+1)`.

  With `zᵢ = 1/4 + iγᵢ/2` this is `Σ h(γᵢ)` (`Cx.tfW_line`), so `π Σ_{|γ| ≤ 2y_k} h(γ) → WArith`: the Weil explicit
  formula, with the zeros counted through certificates. Whether all certificates exist (they do classically) is not
  claimed here; the statement is relative to the listed data. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilLim

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The contour integral at a good height as a sum over certified zeros.** -/
theorem windW_zeros {k Kg : Nat} (G : WSide k Kg) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windW G) (c2pi * sumW tfW zs n) :=
  eqv_trans (windh_mod (tfWEnt.holo (rWk_bd G)) (xiHolo (rWk_bd G)) (c := c) (E1 := 2 * (2 * cWk G + 1) + 1)
      (E2 := 2 * (2 * c + 1) + 1) (by omega) (Nat.le_refl _) (rWk_bd G) hlow)
    (windh_tfW (rWk_bd G) (Nat.le_add_left 1 (k + 1)) hin n hMB zs h0s hap hlow hn)

/-- **The sum over certified zeros converges to the arithmetic side** (`c2pi` form). -/
theorem zerosW_lim {k Kg : Nat} (G : WSide k Kg) {n' : Nat} (hk : kW n' ≤ k) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (c2pi * sumW tfW zs n + -(cI * WArith + cI * WArith)))
      (R.ofQ (mq (8 + 16 * edgeF_dec.1 + 4 * (CW * Kg)) * invSucc n')) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (windW_zeros G hin n hMB zs h0s hap hc hlow hn))
    (eqv_refl _))) (windW_lim G hk)

/-- `π S − W = (−i/2)·(2πi S − 2i W)`. -/
theorem pi_form_alg (S W : Cx) :
    Eqv (ofR R.pi * S + -W) ((⟨R.ofQ 0, R.ofQ (-invSucc 1)⟩ : Cx) * (c2pi * S + -(cI * W + cI * W))) := by
  have e1 : Eqv c2pi (⟨R.ofQ 0, R.ofQ (mq 2) * R.pi⟩ : Cx) :=
    ⟨R.eqv_refl _, R.mul_respects (RE.eqv [] (e1 := .const 2) (e2 := .const (mq 2)) fun v => by
      simp only [RE.ev]; decide) (R.eqv_refl _)⟩
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_symm e1) (eqv_refl _)) (eqv_refl _)))
  refine ⟨?_, ?_⟩
  · exact RE.eqv [S.re, S.im, W.re, W.im, R.pi]
      (e1 := .add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.var 2)))
      (e2 := .add (.mul (.const 0)
          (.add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.mul (.const (mq 2)) (.var 4)) (.var 1))))
            (.neg (.add (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 1) (.var 3))))
              (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 1) (.var 3))))))))
        (.neg (.mul (.const (-invSucc 1))
          (.add (.add (.mul (.const 0) (.var 1)) (.mul (.mul (.const (mq 2)) (.var 4)) (.var 0)))
            (.neg (.add (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2)))
              (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))))))))) fun v => by qrc
  · exact RE.eqv [S.re, S.im, W.re, W.im, R.pi]
      (e1 := .add (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.var 3)))
      (e2 := .add (.mul (.const 0)
          (.add (.add (.mul (.const 0) (.var 1)) (.mul (.mul (.const (mq 2)) (.var 4)) (.var 0)))
            (.neg (.add (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2)))
              (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2)))))))
        (.mul (.const (-invSucc 1))
          (.add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.mul (.const (mq 2)) (.var 4)) (.var 1))))
            (.neg (.add (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 1) (.var 3))))
              (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 1) (.var 3))))))))) fun v => by qrc

theorem cneg_half_norm : R.Le (norm (⟨R.ofQ 0, R.ofQ (-invSucc 1)⟩ : Cx)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const (-invSucc 1)))) (e2 := .const (invSucc 1))
    fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))

/-- **`‖π·Σ_{i<n} tfW(zᵢ) − WArith‖ ≤ (8 + 16K_F + 4·CW·K)/(n′+1)`** for certified zero lists at good heights `k ≥ kW n′`. -/
theorem zerosW_pi {k Kg : Nat} (G : WSide k Kg) {n' : Nat} (hk : kW n' ≤ k) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, (rWk G).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt (rWk G) (k + 2)) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hc : c ≤ cWk G) (hlow : BdLowF (rWk G) Xi c)
    (hn : Eqv (windI (xiHolo (rWk_bd G)) (2 * (2 * c + 1) + 1 + 1) (rWk_bd G)) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Le (norm (ofR R.pi * sumW tfW zs n + -WArith))
      (R.ofQ (mq (8 + 16 * edgeF_dec.1 + 4 * (CW * Kg)) * invSucc n')) := by
  have h := zerosW_lim G hk hin n hMB zs h0s hap hc hlow hn
  refine R.le_of_eqv_of_le (norm_respects (pi_form_alg _ _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg cneg_half_norm (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv
      [norm (c2pi * sumW tfW zs n + -(cI * WArith + cI * WArith))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun v => by qrc)) h)))

end Cx

end TDLean.Constructive
