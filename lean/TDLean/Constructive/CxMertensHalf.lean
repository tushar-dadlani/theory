/-
  TDLean.Constructive.CxMertensHalf -- **no Mertens bound below `1/2`**.

  `Cx.mertens_zeta_low` (W254) turns `|M(n)| ≤ C n^{σ₀}` into `|ζ(s)| ≥ 1/(B+1)` on `Re s ≥ σ₀ + 1/(L+1)`,
  `|Im s| ≥ 1`. The certified first zero `ζ(1/2 + i t₁) = 0`, `t₁ ≈ 14.1347` (`Cx.zeta_zero_15`, `Cx.rho15_loc`,
  W283–286), lies in that region as soon as `σ₀ + 1/(L+1) ≤ 1/2`:
  * **`Cx.no_mertens_below_half`**: `MertensBound σ₀ C`, `σ₀ ≥ 0`, `σ₀ + 1/(L+1) ≤ 1/2` is contradictory.

  So the best exponent a Mertens bound can have is `σ₀ ≥ 1/2`; `σ₀ = 1/2 + ε` for every `ε` is equivalent to RH, and every
  `σ₀ < 1` is open (it is equivalent to a zero-free half-plane).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensZero
import TDLean.Constructive.CxRH15
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `t₁ ≥ 1`. -/
theorem zeta15_ge1 : R.Le (R.ofQ 1) zeta15 := by
  have a1 : R.Le (-R.ofQ (mq 2 * rH)) (zeta15 + -R.ofQ (mq 2 * (bC1 + uzC1.2))) :=
    R.le_trans (R.neg_le_neg rho15_loc) (R.neg_abs_le_self' _)
  refine R.le_trans ?_ (R.le_trans (R.add_le_add a1 (R.le_refl (R.ofQ (mq 2 * (bC1 + uzC1.2)))))
    (R.le_of_eqv (RE.eqv [zeta15] (e1 := .add (.add (.var 0) (.neg (.const (mq 2 * (bC1 + uzC1.2)))))
      (.const (mq 2 * (bC1 + uzC1.2)))) (e2 := .var 0) fun v => by qr2)))
  refine R.le_trans (R.ofQ_le (q := -(mq 2 * rH) + mq 2 * (bC1 + uzC1.2)) ?_) (R.le_of_eqv (RE.eqv []
    (e1 := .const (-(mq 2 * rH) + mq 2 * (bC1 + uzC1.2)))
    (e2 := .add (.neg (.const (mq 2 * rH))) (.const (mq 2 * (bC1 + uzC1.2)))) fun _ => Q.eqv_refl _))
  unfold rH hRC1 etaL bC1 uzC1; decide

theorem q_mdom (L : Nat) : Q.Le (invSucc (4 * L + 3) + invSucc (2 * (4 * L + 3) + 1)) (invSucc L) := by
  have h : (0 : Int) ≤ (L : Int) * L := Int.mul_nonneg (by omega) (by omega)
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast; revert h; iring_nf; intro h; omega

set_option maxHeartbeats 1000000 in
/-- **No Mertens bound below `1/2`**: `|M(n+1)| ≤ C(n+1)^{σ₀}` for all `n`, with `0 ≤ σ₀` and
`σ₀ + 1/(L+1) ≤ 1/2`, is impossible, because `ζ(1/2 + i t₁) = 0`. -/
theorem no_mertens_below_half {σ0 : R} {C L : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    (hσ : R.Le (σ0 + R.ofQ (invSucc L)) (R.ofQ (invSucc 1))) : False := by
  obtain ⟨hz, -, ht0, ht15⟩ := zeta_zero_15
  have ht1 := zeta15_ge1
  have ere : R.Eqv (wLine zeta15 + wLine zeta15).re (R.ofQ (invSucc 1)) :=
    RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1)) fun v => by qrh2
  have eim : R.Eqv (wLine zeta15 + wLine zeta15).im zeta15 :=
    RE.eqv [zeta15] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .var 0) fun v => by qrh2
  have tn : R.Le (R.ofQ 0) zeta15 := ht0
  have aim : R.Eqv (R.abs (wLine zeta15 + wLine zeta15).im) zeta15 :=
    R.eqv_trans (R.abs_respects eim) (R.abs_of_nonneg tn)
  have are : R.Le (R.abs (wLine zeta15 + wLine zeta15).re) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv (R.eqv_trans (R.abs_respects ere) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))))
  have hS : R.Le (norm (wLine zeta15 + wLine zeta15)) (R.ofQ (mq 16)) :=
    R.le_trans (R.add_le_add are (R.le_trans (R.le_of_eqv aim) ht15))
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold invSucc mq ofInt Q.Le; decide)))
  have him : R.Le (R.ofQ 1) (R.abs (wLine zeta15 + wLine zeta15).im) := R.le_trans ht1 (R.le_of_eqv (R.eqv_symm aim))
  have hre : R.Le (σ0 + R.ofQ (invSucc L)) (wLine zeta15 + wLine zeta15).re := R.le_trans hσ (R.le_of_eqv (R.eqv_symm ere))
  have hmd : R.Le (σ0 + R.ofQ (invSucc (4 * L + 3)) + R.ofQ (invSucc (2 * (4 * L + 3) + 1)))
      (wLine zeta15 + wLine zeta15).re :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.add (.var 0) (.const (invSucc (4 * L + 3))))
      (.const (invSucc (2 * (4 * L + 3) + 1))))
      (e2 := .add (.var 0) (.const (invSucc (4 * L + 3) + invSucc (2 * (4 * L + 3) + 1)))) fun v => by qr2))
      (R.add_le_add (R.le_refl _) (R.ofQ_le (q_mdom L)))) hre
  have hP : PDom 1 (wLine zeta15 + wLine zeta15) := by
    show R.Le _ (R.abs ((wLine zeta15 + wLine zeta15).re + -R.ofQ 1) + R.abs ((wLine zeta15 + wLine zeta15).im + -R.ofQ 0))
    refine R.le_trans (R.ofQ_le (by unfold invSucc Q.Le; decide)) (R.le_trans him (R.le_trans (R.le_of_eqv
      (R.abs_respects (RE.eqv [(wLine zeta15 + wLine zeta15).im]
        (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2))) ?_))
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs ((wLine zeta15 + wLine zeta15).im + -R.ofQ 0)] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _))
  have hs : MEDom σ0 (4 * L + 3) (16 + 3) (wLine zeta15 + wLine zeta15) :=
    ⟨⟨hmd, R.le_trans hS (mq_cast_le (by omega))⟩, hP⟩
  have low := mertens_zeta_low hM h0 hre hS him hs
  have e := zetaC_eqv2 (eqv_refl (wLine zeta15 + wLine zeta15)) (mE_cdom h0 hs).1.1 (mE_cdom h0 hs).1.2
    ⟨1, (mE_cdom h0 hs).2⟩ (FD_cdom (wFD zeta15)).1.1 (FD_cdom (wFD zeta15)).1.2 ⟨3, (FD_cdom (wFD zeta15)).2⟩
  have h0' : R.Le (R.ofQ (invSucc (C * dKm (16 + 3) * (4 * L + 3 + 2) + 1))) (R.ofQ 0) :=
    R.le_trans low (R.le_of_eqv (R.eqv_trans (norm_respects (eqv_trans e hz))
      (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))))
  have q := R.ofQ_le_reflect h0'
  unfold Q.Le invSucc at q; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at q
  omega

end Cx

end TDLean.Constructive
