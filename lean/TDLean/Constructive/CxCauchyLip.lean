/-
  TDLean.Constructive.CxCauchyLip -- **W288a: Cauchy's estimate as a Lipschitz bound, in general**.

  For `F` with a uniform derivative on `‖w − z₀‖ ≤ 4ρ` (`ρ = 1/(m+1)`) and `‖F‖ ≤ 1` on `‖w − z₀‖ ≤ 3ρ`:
  * `F` is **`4β`-Lipschitz** on `‖w − z₀‖ ≤ r` for `r ≤ ρ/4`, as soon as `(1+α)Mr ≤ α` and
    `(1+α)M ≤ β(1 − Mr)`, `M = m + 1` (`Cx.cauchy_lip`): `F` is its Taylor series (`Cx.F_eq_S`) with
    `‖aₙ‖ ≤ 4Mⁿ`, whose partial sums are `4 Σ tₙ`-Lipschitz (`Cx.psumN_lip`, `Cx.tS_le`);
  * **`‖F′(z)‖ ≤ 4β`** wherever `‖z − z₀‖ + 1/(j+1) ≤ r` (`Cx.cauchy_deriv`), from the derivative at a
    short real step.

  This is the argument of W283 (`Cx.HoleCert.FE_lip`) for any function; it bounds derivatives of
  model errors, as needed for `ζ′/ζ`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiHole
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ds_db_gen {z0 : Cx} {m : Nat} {w : Cx} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; omega))

theorem ds_resp_gen {z0 : Cx} {m : Nat} {a b : Cx} (e : Eqv a b) (h : DS z0 m a) : DS z0 m b :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) h

theorem cancelL_alg (P A B : Cx) : Eqv (P + ((A + -B) + -P)) (A + -B) :=
  ⟨RE.eqv [(P).re, (P).im, (A).re, (A).im, (B).re, (B).im]
      (e1 := (.add (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.var 0)))))
      (e2 := (.add (.var 2) (.neg (.var 4))))
      fun v => by qrc,
    RE.eqv [(P).re, (P).im, (A).re, (A).im, (B).re, (B).im]
      (e1 := (.add (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.var 1)))))
      (e2 := (.add (.var 3) (.neg (.var 5))))
      fun v => by qrc⟩

section
variable {F F' : Cx → Cx} {z0 : Cx} {m : Nat} {ωF : Nat → Nat} {BF BF' : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hF1 : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq 1)))

include hF hFe hBF' in
theorem cauchy_uc : ∀ k z w, DS z0 m z → DS z0 m w →
    R.Le (norm (z + -w)) (R.ofQ (invSucc (ωF 0 + (BF' + 1) * (k + 1)))) → R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)) :=
  deriv_ucF (D := DS z0 m) ds_resp_gen (fun k z h hz hzh hh => hF k z h (ds_db_gen hz) (ds_db_gen hzh) hh)
    (fun z hz => hBF' z (ds_db_gen hz)) hFe

include hF hFe hF'e hBF hBF' hF1 in
/-- **Cauchy's estimate as a Lipschitz bound**: `‖F a − F b‖ ≤ 4β ‖a − b‖` on `‖w − z₀‖ ≤ r`. -/
theorem cauchy_lip {r α β : Q} (hr : Q.Le r (invSucc (4 * m + 3))) (hr0 : Q.Le 0 r) (hα : Q.Le 0 α)
    (hβ : Q.Le 0 β) (hc1 : Q.Le ((1 + α) * (mq (m + 1) * r) + -α) 0)
    (hc2 : Q.Le ((1 + α) * mq (m + 1) + (β * (mq (m + 1) * r) + -β)) 0) {a b : Cx}
    (ha : R.Le (norm (a + -z0)) (R.ofQ r)) (hb : R.Le (norm (b + -z0)) (R.ofQ r)) :
    R.Le (norm (F a + -F b)) (R.ofQ (mq (2 * (1 * 2)) * β) * norm (a + -b)) := by
  have huc := cauchy_uc hF hFe hBF'
  have ha4 := R.le_trans ha (R.ofQ_le hr)
  have hb4 := R.le_trans hb (R.ofQ_le hr)
  have eA := F_eq_S hF hFe hF'e hBF hBF' huc hF1 ha4
  have eB := F_eq_S hF hFe hF'e hBF hBF' huc hF1 hb4
  have hM : Q.Le 0 (mq (m + 1)) := ofInt_nonneg _
  have hC : Q.Le 0 (mq (2 * (1 * 2))) := ofInt_nonneg _
  refine R.le_of_le_add_small (c := 4) fun k => ?_
  have pA := psumRho_spec (invSucc_nonneg m) (tcoef_rho huc hF1) (hu4 ha4) k _ (Nat.le_refl _)
  have pB := psumRho_spec (invSucc_nonneg m) (tcoef_rho huc hF1) (hu4 hb4) k _ (Nat.le_refl _)
  have l := psumN_lip hM hC hr0 (tcoef_bound huc hF1) ha hb (radμ (2 * (1 * 2)) 1 k)
  have hS := tS_le hM hr0 hα hβ hc1 hc2 (radμ (2 * (1 * 2)) 1 k)
  have l' : R.Le (norm (psumN (tcoef huc hF1) (a + -z0) (radμ (2 * (1 * 2)) 1 k) +
      -psumN (tcoef huc hF1) (b + -z0) (radμ (2 * (1 * 2)) 1 k))) (R.ofQ (mq (2 * (1 * 2)) * β) * norm (a + -b)) :=
    R.le_trans l (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (Q.mul_le_mul_left' hC hS)) (norm_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg hC hβ)) (R.le_of_eqv (norm_respects (subxy_alg _ _ _)))))
  refine R.le_of_eqv_of_le (norm_respects (add_respects eA (neg_respects eB))) (R.le_of_eqv_of_le
    (norm_respects (sdiff_alg _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) pA) l')) pB) (R.le_of_eqv ?_))))
  exact RE.eqv [norm (a + -b)] (e1 := .add (.add (.const (invSucc k + invSucc k))
      (.mul (.const (mq (2 * (1 * 2)) * β)) (.var 0))) (.const (invSucc k + invSucc k)))
    (e2 := .add (.mul (.const (mq (2 * (1 * 2)) * β)) (.var 0)) (.const (ofInt ((4 : Nat) : Int) * invSucc k)))
    fun v => by qrc

include hF hFe hF'e hBF hBF' hF1 in
/-- **`‖F′(z)‖ ≤ 4β`** where `‖z − z₀‖ + 1/(j+1) ≤ r`. -/
theorem cauchy_deriv {r α β : Q} (hr : Q.Le r (invSucc (4 * m + 3))) (hr0 : Q.Le 0 r) (hα : Q.Le 0 α)
    (hβ : Q.Le 0 β) (hc1 : Q.Le ((1 + α) * (mq (m + 1) * r) + -α) 0)
    (hc2 : Q.Le ((1 + α) * mq (m + 1) + (β * (mq (m + 1) * r) + -β)) 0) {z : Cx} {r1 : Q} {j : Nat}
    (hz : R.Le (norm (z + -z0)) (R.ofQ r1)) (hj : Q.Le (r1 + invSucc j) r) :
    R.Le (norm (F' z)) (R.ofQ (mq (2 * (1 * 2)) * β)) := by
  have hb : R.Le (norm (z + -z0)) (R.ofQ r) :=
    R.le_trans hz (R.ofQ_le (Q.le_trans (Q.le_trans (Q.le_of_eqv (show Q.Eqv r1 (r1 + 0) by
      unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl];
        push_cast; iring)) (Q.add_le_add (Q.le_refl _) (invSucc_nonneg j))) hj))
  have hDB : DB z0 m z := R.le_trans hb (R.le_trans (R.ofQ_le hr) (R.ofQ_le (by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
  refine R.le_of_le_add_small (c := 1) fun k => ?_
  obtain ⟨n, hn⟩ : ∃ n, n = ωF k + j := ⟨_, rfl⟩
  have ht1 : Q.Le (invSucc n) (invSucc (ωF k)) := invSucc_anti (by omega)
  have htj : Q.Le (invSucc n) (invSucc j) := invSucc_anti (by omega)
  have hh : R.Eqv (norm (ofR (R.ofQ (invSucc n)))) (R.ofQ (invSucc n)) :=
    R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg n)))
  have ha : R.Le (norm ((z + ofR (R.ofQ (invSucc n))) + -z0)) (R.ofQ r) :=
    R.le_of_eqv_of_le (norm_respects (zsh_alg z _ z0)) (R.le_trans (normAddB hz (R.le_trans (R.le_of_eqv hh)
      (R.ofQ_le htj))) (R.ofQ_le hj))
  have hDB' : DB z0 m (z + ofR (R.ofQ (invSucc n))) := R.le_trans ha (R.le_trans (R.ofQ_le hr) (R.ofQ_le (by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
  have hder : R.Le (norm (F (z + ofR (R.ofQ (invSucc n))) + -F z + -(F' z * ofR (R.ofQ (invSucc n)))))
      (R.ofQ (invSucc k) * norm (ofR (R.ofQ (invSucc n)))) :=
    hF k z (ofR (R.ofQ (invSucc n))) hDB hDB' (R.le_trans (R.le_of_eqv hh) (R.ofQ_le ht1))
  have lip := cauchy_lip hF hFe hF'e hBF hBF' hF1 hr hr0 hα hβ hc1 hc2 ha hb
  have e1 : R.Eqv (norm ((z + ofR (R.ofQ (invSucc n))) + -z)) (R.ofQ (invSucc n)) :=
    R.eqv_trans (norm_respects (zh_sub z _)) hh
  -- `t ‖F′‖ = ‖F′ h‖ ≤ ‖F(z+h) − F z‖ + ‖rem‖ ≤ 4β t + t/(k+1)`
  have eFh : R.Eqv (norm (F' z * ofR (R.ofQ (invSucc n)))) (norm (F' z) * R.ofQ (invSucc n)) :=
    R.eqv_trans (norm_respects (mul_comm _ _)) (R.eqv_trans (norm_ofR_mul _ _)
      (R.eqv_trans (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg n))) (R.eqv_refl _)) (R.mul_comm _ _)))
  have up : R.Le (norm (F' z) * R.ofQ (invSucc n))
      (R.ofQ (mq (2 * (1 * 2)) * β) * R.ofQ (invSucc n) + R.ofQ (invSucc k) * R.ofQ (invSucc n)) := by
    have t := R.le_of_eqv_of_le (norm_respects (lower_alg (F' z * ofR (R.ofQ (invSucc n)))
      (F (z + ofR (R.ofQ (invSucc n))) + -F z + -(F' z * ofR (R.ofQ (invSucc n)))))) (R.le_trans (norm_add_le _ _)
        (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
    refine R.le_of_eqv_of_le (R.eqv_symm eFh) (R.le_trans t (R.add_le_add (R.le_of_eqv_of_le (norm_respects
      (cancelL_alg _ _ _)) (R.le_trans lip (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) hβ))
        (R.le_of_eqv e1)))) (R.le_trans hder (R.mul_le_mul_left'
          (R.ofQ_le (invSucc_nonneg k)) (R.le_of_eqv hh)))))
  -- divide by `t = 1/(n+1)`
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (F' z)] (e1 := .var 0)
    (e2 := .mul (.const (mq (n + 1))) (.mul (.var 0) (.const (invSucc n)))) fun v => by qrc; try simp))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) up) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (n + 1))) (.add (.mul (.const (mq (2 * (1 * 2)) * β)) (.const (invSucc n)))
        (.mul (.const (invSucc k)) (.const (invSucc n)))))
      (e2 := .add (.const (mq (2 * (1 * 2)) * β)) (.const (ofInt ((1 : Nat) : Int) * invSucc k))) fun v => by qrc; try simp)))

end

end Cx

end TDLean.Constructive
