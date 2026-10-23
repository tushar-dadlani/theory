/-
  TDLean.Constructive.CxZModel -- **W290b: the polynomial model of `(s − 1)ζ` at height `T`, with error `1/A`**.

  The model of the `N(T)` budget (`Cx.zeta_taylor`, `Cx.zErr_le`, parameters `Cx.bpN0` … `Cx.bpKη` of
  `CxBudgetNat`) at the centre `c = 9/8 + iT`, for **any** precision parameter `z`: on `‖u‖ ≤ 4`,
  `‖(c + u − 1) ζ_E(c + u) − κ·p(u)‖ ≤ 1/A` with `p = mon K_η (gpoly c N₀ D)` monic,
  `κ = 1/(K_η + 1)` and `A = bpA z (T+6) ≥ 4z + 4` (`Cx.zmodel`, `Cx.bpA_ge`). The degree `D = bpD z (T+6)`
  is `O(log T + log z)`.
* **Root exclusion** (`Cx.root_excl`): if `‖(a − 1)Z‖ ≤ e` where `Z = ζ(a)` whenever `Re a ≥ 1 + 1/(j+1)`,
  `‖a − 1‖ ≥ 1` and `4e² < ℓ²` with `ℓ = 1/(2j+6)` (`Cx.zeta_lower_mu`), then `Re a ≤ 1 + 1/(j+1)`: a root of
  the model inside the box lies to the left of that line.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaT
import TDLean.Constructive.CxZetaLowMu
import TDLean.Constructive.CxLogDerivCmp

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The centre `9/8 + iT`. -/
abbrev zcT (T : Nat) : Cx := ctr σc (mq T)
/-- The monic model polynomial (in `u = s − c`). -/
abbrev zpT (z T : Nat) : List Cx := mon (bpKη z (T + 6)) (gpoly (zcT T) (bpN0 z (T + 6)) (bpD z (T + 6)))

theorem bpA_ge (z S : Nat) : 4 * z + 4 ≤ bpA z S := by
  have h := bp_hge z S; have h1 := bpA_succ z S; omega

/-- **The model at height `T`**: `‖(s − 1)ζ_E(s) − κ p(s − c)‖ ≤ 1/A` on `‖s − c‖ ≤ 4`. -/
theorem zmodel (z T : Nat) {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq 4)))
    (hS : R.Le (norm (zcT T + u)) (R.ofQ (mq (T + 6))))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + u + -ofR (R.ofQ 1))))
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + u).re + R.ofQ (mq 4))) :
    R.Le (norm ((zcT T + u + -ofR (R.ofQ 1)) * zetaE (bpN0 z (T + 6)) (zcT T + u) ⟨0, hk⟩
        (emtail_dbound hS hk (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) (R.le_trans (R.le_of_eqv_of_le
          (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
          (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hσ)) +
        -(ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpT z T) u)))
      (R.ofQ (invSucc (bpA z (T + 6) - 1))) := by
  have hlen : (gpoly (zcT T) (bpN0 z (T + 6)) (bpD z (T + 6))).length = bpD z (T + 6) + 3 := gpoly_length _ _ _
  refine R.le_trans (zeta_taylor (Rr := 4) (D := bpD z (T + 6)) (Kη := bpKη z (T + 6)) (j := 15) (i := 15)
    (cle (a := 0) (b := σc) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + -1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + 1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    hu hS hk (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) hσ (bpk z (T + 6))) ?_
  rw [hlen]
  exact zErr_le (Nat.le_of_eq (bp_hr _ _)) (bp_hD _ _) (bp_hD2 _ _) (bp_hr1 _ _) (bp_hT5 _ _) (bp_hk _ _) (bp_hKη _ _)

/-- `‖x‖ ≥ 1`, `‖y‖ ≥ ℓ`, `‖xy‖ ≤ e` and `4e² < ℓ²` are incompatible. -/
theorem excl_core {x y : Cx} {l e : Q} (hl : Q.Le 0 l) (hx : R.Le (R.ofQ 1) (norm x)) (hy : R.Le (R.ofQ l) (norm y))
    (hxy : R.Le (norm (x * y)) (R.ofQ e)) (he : Q.Le 0 e) (hc : Q.Lt (mq 4 * (e * e)) (l * l)) : False := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq 2) * normSq x) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1))
      fun _ => show Q.Eqv 1 (1 * 1) by decide))
      (rmul_le2 hx hx (norm_nonneg _) (R.ofQ_le (by decide)))) (norm_sq_le_two x)
  have h2 : R.Le (R.ofQ l * R.ofQ l) (R.ofQ (mq 2) * normSq y) :=
    R.le_trans (rmul_le2 hy hy (norm_nonneg _) (R.ofQ_le hl)) (norm_sq_le_two y)
  have h3 : R.Le (normSq (x * y)) (R.ofQ e * R.ofQ e) :=
    R.le_trans (normSq_le_norm_sq _) (rmul_le2 hxy hxy (R.ofQ_le he) (norm_nonneg _))
  -- `l² ≤ 4 |x|²|y|² = 4|xy|² ≤ 4e²`
  have h4 : R.Le (R.ofQ (l * l)) (R.ofQ (mq 4 * (e * e))) := by
    have k := rmul_le2 h1 h2 (R.mul_nonneg (R.ofQ_le (by decide)) (normSq_nonneg x)) (R.mul_nonneg (R.ofQ_le hl) (R.ofQ_le hl))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (l * l)) (e2 := .mul (.const 1) (.mul (.const l) (.const l)))
      fun v => by qrc)) (R.le_trans k (R.le_trans (R.le_of_eqv (RE.eqv [normSq x, normSq y]
        (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
        (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by qrc)) (R.le_trans (R.mul_le_mul_ofQ (by decide)
          (R.le_of_eqv_of_le (R.eqv_symm (normSq_mul x y)) h3)) (R.le_of_eqv (RE.eqv []
            (e1 := .mul (.const (mq 4)) (.mul (.const e) (.const e))) (e2 := .const (mq 4 * (e * e))) fun _ => Q.eqv_refl _)))))
  exact Q.not_lt_of_le (R.ofQ_le_reflect h4) hc

/-- **Root exclusion**: `Re a ≤ 1 + 1/(j+1)` if `(a − 1)ζ(a)` would be `≤ e < ℓ/2` there. -/
theorem root_excl {a Z : Cx} {j : Nat} {e : Q} (hk : R.Le (R.ofQ 1) (norm (a + -ofR (R.ofQ 1))))
    (hZ : ∀ h : ZHalf j a, Eqv Z (zeta j a h)) (hsmall : R.Le (norm ((a + -ofR (R.ofQ 1)) * Z)) (R.ofQ e))
    (he : Q.Le 0 e) (hc : Q.Lt (mq 4 * (e * e)) (invSucc (2 * (j + 2) + 2 - 1) * invSucc (2 * (j + 2) + 2 - 1))) :
    R.Le a.re (R.ofQ 1 + R.ofQ (invSucc j)) :=
  R.le_of_le_imp fun h => (excl_core (invSucc_nonneg _) hk (R.le_of_le_of_eqv (zeta_lower_mu h)
    (norm_respects (eqv_symm (hZ h)))) hsmall he hc).elim

end Cx

end TDLean.Constructive
