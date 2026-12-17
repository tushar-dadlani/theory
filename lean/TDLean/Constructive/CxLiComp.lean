/-
  TDLean.Constructive.CxLiComp -- **W1047: `φ(z) = ξ(1/(1−z))` from the Taylor series at `s = 1`** (move 14, L3).

  Let `u(1 − z) = z` (so `u = z/(1−z)` and `v := 1 + u = 1/(1−z)`). The partial sums of `Σ_j a_j u^j`
  (`ξ(1+u)`, `a_j = Cx.xiA j`) and of `Σ_k c_k z^k` (`c_k = Cx.cPhi k`, the coefficients of `φ`) differ by an
  **exact** finite remainder (`Cx.lp_err`):

      Σ_{j ≤ K} a_j u^j − Σ_{k ≤ K} c_k z^k = z^{K+1}·v·Σ_{i<K} a_{i+1} P_{i,K}(u),

  with the polynomials `P_{0,K} = 1`, `P_{i+1,K} = C(K,i+1) + u P_{i,K}` (`Cx.lpP`; `(1+u)P_{i,K} − uP_{i,K+1} =
  C(K,i)`, `Cx.lp_Q`; `P_{i,i} = (1+u)^i`, `Cx.lp_diag`). With `|a_{i+1}| ≤ Aβ^{i+1}` (`Cx.lc_xiA_bd`) and
  `β‖u‖ ≤ 1/2`, the weighted sum is at most `2Aβ(1+β)^K` (`Cx.lp_wsum`), hence (**`Cx.lp_comp`**)

      ‖Σ_{j ≤ K} a_j u^j − Σ_{k ≤ K} c_k z^k‖ ≤ ‖z^{K+1}‖·(1+U)·2Aβ(1+β)^K.

  Only `‖z^{K+1}‖` enters, never `‖z‖` itself: the bound is used with `‖zⁿ‖ ≤ 2ρⁿ` from the Euclidean size of `z`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiCoef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finite sums in `Cx` -/

theorem lp_esum_add (f g : Nat → Cx) : ∀ n, Eqv (esum (fun i => f i + g i) n) (esum f n + esum g n)
  | 0 => eqv_symm (zero_add' _)
  | n + 1 => eqv_trans (add_respects (lp_esum_add f g n) (eqv_refl _))
      (CE.eqv [esum f n, esum g n, f n, g n] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))

theorem lp_esum_mul (c : Cx) (f : Nat → Cx) : ∀ n, Eqv (esum (fun i => c * f i) n) (c * esum f n)
  | 0 => CE.eqv [c] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) (fun v => by cering) (fun v => by cering)
  | n + 1 => eqv_trans (add_respects (lp_esum_mul c f n) (eqv_refl _))
      (CE.eqv [c, esum f n, f n] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering))

theorem lp_esum_neg (f : Nat → Cx) : ∀ n, Eqv (esum (fun i => -f i) n) (-esum f n)
  | 0 => CE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) (fun v => by first | cering | (simp only [CE.ri, RE.ev]; decide))
      (fun v => by first | cering | (simp only [CE.ri, RE.ev]; decide))
  | n + 1 => eqv_trans (add_respects (lp_esum_neg f n) (eqv_refl _))
      (CE.eqv [esum f n, f n] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
        (e2 := .neg (.add (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))

theorem lp_esum_congr {f g : Nat → Cx} : ∀ n, (∀ i, i < n → Eqv (f i) (g i)) → Eqv (esum f n) (esum g n)
  | 0, _ => eqv_refl _
  | n + 1, h => add_respects (lp_esum_congr n fun i hi => h i (by omega)) (h n (by omega))

theorem lp_esum_norm {f : Nat → Cx} {g : Nat → R} : ∀ n, (∀ i, i < n → R.Le (norm (f i)) (g i)) →
    R.Le (norm (esum f n)) (liSum g n)
  | 0, _ => R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))
  | n + 1, h => R.le_trans (norm_add_le _ _) (R.add_le_add (lp_esum_norm n fun i hi => h i (by omega)) (h n (by omega)))

theorem lp_ofR_liSum (f : Nat → R) : ∀ n, Eqv (ofR (liSum f n)) (esum (fun i => ofR (f i)) n)
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (ofR_add _ _) (add_respects (lp_ofR_liSum f n) (eqv_refl _))

theorem liSum_le_of {f g : Nat → R} : ∀ n, (∀ i, i < n → R.Le (f i) (g i)) → R.Le (liSum f n) (liSum g n)
  | 0, _ => R.le_refl _
  | n + 1, h => R.add_le_add (liSum_le_of n fun i hi => h i (by omega)) (h n (by omega))

/-! ## The polynomials `P_{i,K}` -/

/-- `P_{0,K} = 1`, `P_{i+1,K} = C(K, i+1) + u·P_{i,K}`, i.e. `P_{i,K}(u) = Σ_{j ≤ i} C(K, i−j) u^j`. -/
def lpP (u : Cx) (K : Nat) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | i + 1 => ofR (R.ofQ (mq (bin K (i + 1)))) + u * lpP u K i

theorem lp_bin_cx (K i : Nat) : Eqv (ofR (R.ofQ (mq (bin (K + 1) (i + 1)))))
    (ofR (R.ofQ (mq (bin K i))) + ofR (R.ofQ (mq (bin K (i + 1))))) :=
  eqv_trans (ofR_respects' (lc_bin_cast K i)) (ofR_add _ _)

/-- **`(1+u)P_{i,K} − u P_{i,K+1} = C(K, i)`.** -/
theorem lp_Q (u : Cx) (K : Nat) : ∀ i, Eqv ((ofR (R.ofQ 1) + u) * lpP u K i + -(u * lpP u (K + 1) i))
    (ofR (R.ofQ (mq (bin K i))))
  | 0 => by
    show Eqv ((ofR (R.ofQ 1) + u) * ofR (R.ofQ 1) + -(u * ofR (R.ofQ 1))) (ofR (R.ofQ (mq (bin K 0))))
    rw [bin_zero_right]
    exact CE.eqv [u] (e1 := .add (.mul (.add (.const 1) (.var 0)) (.const 1)) (.neg (.mul (.var 0) (.const 1))))
      (e2 := .const (mq 1)) (fun v => by cering) (fun v => by cering)
  | i + 1 => by
    have ih := lp_Q u K i
    show Eqv ((ofR (R.ofQ 1) + u) * (ofR (R.ofQ (mq (bin K (i + 1)))) + u * lpP u K i) +
      -(u * (ofR (R.ofQ (mq (bin (K + 1) (i + 1)))) + u * lpP u (K + 1) i))) _
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
      (add_respects (lp_bin_cx K i) (eqv_refl _))))) ?_
    refine eqv_trans (CE.eqv [ofR (R.ofQ (mq (bin K (i + 1)))), ofR (R.ofQ (mq (bin K i))), lpP u K i, lpP u (K + 1) i, u]
      (e1 := .add (.mul (.add (.const 1) (.var 4)) (.add (.var 0) (.mul (.var 4) (.var 2))))
        (.neg (.mul (.var 4) (.add (.add (.var 1) (.var 0)) (.mul (.var 4) (.var 3))))))
      (e2 := .add (.var 0) (.mul (.var 4) (.add (.add (.mul (.add (.const 1) (.var 4)) (.var 2))
        (.neg (.mul (.var 4) (.var 3)))) (.neg (.var 1)))))
      (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects ih (eqv_refl _)))) ?_
    exact CE.eqv [ofR (R.ofQ (mq (bin K (i + 1)))), ofR (R.ofQ (mq (bin K i))), u]
      (e1 := .add (.var 0) (.mul (.var 2) (.add (.var 1) (.neg (.var 1))))) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)

/-- **`P_{i,i} = (1+u)^i`.** -/
theorem lp_diag (u : Cx) : ∀ i, Eqv (lpP u i i) (pow (ofR (R.ofQ 1) + u) i)
  | 0 => eqv_refl _
  | i + 1 => by
    have h0 := lp_Q u i i
    rw [bin_self] at h0
    have ih := lp_diag u i
    show Eqv (ofR (R.ofQ (mq (bin (i + 1) (i + 1)))) + u * lpP u (i + 1) i) (pow (ofR (R.ofQ 1) + u) i * (ofR (R.ofQ 1) + u))
    rw [bin_self]
    refine eqv_trans (CE.eqv [lpP u i i, lpP u (i + 1) i, u]
      (e1 := .add (.const (mq 1)) (.mul (.var 2) (.var 1)))
      (e2 := .add (.mul (.var 0) (.add (.const 1) (.var 2))) (.add (.const (mq 1))
        (.neg (.add (.mul (.add (.const 1) (.var 2)) (.var 0)) (.neg (.mul (.var 2) (.var 1)))))))
      (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (add_respects (mul_respects ih (eqv_refl _)) (add_respects (eqv_refl _) (neg_respects h0))) ?_
    exact CE.eqv [pow (ofR (R.ofQ 1) + u) i, u] (e1 := .add (.mul (.var 0) (.add (.const 1) (.var 1)))
      (.add (.const (mq 1)) (.neg (.const (mq 1))))) (e2 := .mul (.var 0) (.add (.const 1) (.var 1)))
      (fun v => by cering) (fun v => by cering)

/-! ## The exact remainder -/

section
variable {z u : Cx} (hzu : Eqv (u * (ofR (R.ofQ 1) + -z)) z)

include hzu in
/-- `z(1 + u) = u`. -/
theorem lp_zv : Eqv (z * (ofR (R.ofQ 1) + u)) u :=
  eqv_trans (CE.eqv [z, u] (e1 := .mul (.var 0) (.add (.const 1) (.var 1))) (e2 := .add (.var 0) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (add_respects (eqv_symm hzu) (eqv_refl _))
      (CE.eqv [z, u] (e1 := .add (.mul (.var 1) (.add (.const 1) (.neg (.var 0)))) (.mul (.var 0) (.var 1)))
        (e2 := .var 1) (fun v => by cering) (fun v => by cering)))

include hzu in
/-- **The term identity** `z^{K+1} v P_{i,K} − C(K,i) z^{K+1} = z^{K+2} v P_{i,K+1}`. -/
theorem lp_T (K i : Nat) :
    Eqv (pow z (K + 1) * (ofR (R.ofQ 1) + u) * lpP u K i + -(ofR (R.ofQ (mq (bin K i))) * pow z (K + 1)))
      ((pow z (K + 1) * z) * (ofR (R.ofQ 1) + u) * lpP u (K + 1) i) := by
  have hQ := lp_Q u K i
  refine eqv_trans (CE.eqv [pow z (K + 1), u, lpP u K i, lpP u (K + 1) i, ofR (R.ofQ (mq (bin K i)))]
    (e1 := .add (.mul (.mul (.var 0) (.add (.const 1) (.var 1))) (.var 2)) (.neg (.mul (.var 4) (.var 0))))
    (e2 := .mul (.var 0) (.add (.add (.add (.mul (.add (.const 1) (.var 1)) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.neg (.var 4))) (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (add_respects hQ (eqv_refl _)) (eqv_refl _))) ?_
  refine eqv_trans (CE.eqv [pow z (K + 1), u, lpP u (K + 1) i, ofR (R.ofQ (mq (bin K i)))]
    (e1 := .mul (.var 0) (.add (.add (.var 3) (.neg (.var 3))) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_symm (lp_zv hzu)) (eqv_refl _))) ?_
  exact CE.eqv [pow z (K + 1), z, ofR (R.ofQ 1) + u, lpP u (K + 1) i]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- `Σ_{i<K} a_{i+1} P_{i,K}`. -/
abbrev lpEs (u : Cx) (K : Nat) : Cx := esum (fun i => ofR (xiA (i + 1)) * lpP u K i) K

theorem lp_ofR_cPhi (K : Nat) : Eqv (ofR (cPhi (K + 1)))
    (esum (fun i => ofR (R.ofQ (mq (bin K i))) * ofR (xiA (i + 1))) (K + 1)) :=
  eqv_trans (lp_ofR_liSum _ (K + 1)) (lp_esum_congr _ fun i _ => ofR_mul' _ _)

theorem lp_alg_sum (Z V A P B : Cx) : Eqv ((Z * V) * (A * P) + -(Z * (B * A))) (A * (Z * V * P + -(B * Z))) :=
  CE.eqv [Z, V, A, P, B] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.neg (.mul (.var 0) (.mul (.var 4) (.var 2)))))
    (e2 := .mul (.var 2) (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.neg (.mul (.var 4) (.var 0)))))
    (fun v => by cering) (fun v => by cering)

include hzu in
/-- **The exact remainder** `Σ_{j ≤ K} a_j u^j − Σ_{k ≤ K} c_k z^k = z^{K+1}·(1+u)·Σ_{i<K} a_{i+1} P_{i,K}(u)`. -/
theorem lp_err : ∀ K, Eqv (dsum (fun j => ofR (xiA j) * pow u j) K + -dsum (fun k => ofR (cPhi k) * pow z k) K)
    (pow z (K + 1) * (ofR (R.ofQ 1) + u) * lpEs u K)
  | 0 => by
    show Eqv (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 1) + -(ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 1)))
      (ofR (R.ofQ 1) * z * (ofR (R.ofQ 1) + u) * ofR (R.ofQ 0))
    exact CE.eqv [z, u] (e1 := .add (.mul (.const (invSucc 1)) (.const 1)) (.neg (.mul (.const (invSucc 1)) (.const 1))))
      (e2 := .mul (.mul (.mul (.const 1) (.var 0)) (.add (.const 1) (.var 1))) (.const 0))
      (fun v => by cering) (fun v => by cering)
  | K + 1 => by
    have ih := lp_err K
    have hd := lp_diag u K
    have hc := lp_ofR_cPhi K
    -- the sum of the term identities
    have hG : Eqv (esum (fun i => (pow z (K + 1) * (ofR (R.ofQ 1) + u)) * (ofR (xiA (i + 1)) * lpP u K i) +
        -(pow z (K + 1) * (ofR (R.ofQ (mq (bin K i))) * ofR (xiA (i + 1))))) (K + 1))
        ((pow z (K + 1) * z * (ofR (R.ofQ 1) + u)) * lpEs u (K + 1)) := by
      refine eqv_trans (lp_esum_congr _ fun i _ => eqv_trans (lp_alg_sum _ _ _ _ _)
        (mul_respects (eqv_refl _) (lp_T hzu K i))) ?_
      refine eqv_trans (lp_esum_congr _ fun i _ => CE.eqv [ofR (xiA (i + 1)), pow z (K + 1) * z * (ofR (R.ofQ 1) + u),
        lpP u (K + 1) i] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
        (fun v => by cering) (fun v => by cering)) (lp_esum_mul _ _ _)
    have hS : Eqv (esum (fun i => (pow z (K + 1) * (ofR (R.ofQ 1) + u)) * (ofR (xiA (i + 1)) * lpP u K i) +
        -(pow z (K + 1) * (ofR (R.ofQ (mq (bin K i))) * ofR (xiA (i + 1))))) (K + 1))
        ((pow z (K + 1) * (ofR (R.ofQ 1) + u)) * (lpEs u K + ofR (xiA (K + 1)) * lpP u K K) +
          -(pow z (K + 1) * esum (fun i => ofR (R.ofQ (mq (bin K i))) * ofR (xiA (i + 1))) (K + 1))) :=
      eqv_trans (lp_esum_add _ _ _) (add_respects (lp_esum_mul _ _ _) (eqv_trans (lp_esum_neg _ _)
        (neg_respects (lp_esum_mul _ _ _))))
    -- `z^{K+1}(1+u)(1+u)^K = u^{K+1}`
    have hu : Eqv (pow z (K + 1) * (ofR (R.ofQ 1) + u) * pow (ofR (R.ofQ 1) + u) K) (pow u (K + 1)) :=
      eqv_trans (CE.eqv [pow z (K + 1), ofR (R.ofQ 1) + u, pow (ofR (R.ofQ 1) + u) K]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1)))
        (fun v => by cering) (fun v => by cering)) (eqv_trans (eqv_symm (pow_mul z _ (K + 1)))
          (pow_respects (lp_zv hzu) (K + 1)))
    show Eqv (dsum (fun j => ofR (xiA j) * pow u j) K + ofR (xiA (K + 1)) * pow u (K + 1) +
      -(dsum (fun k => ofR (cPhi k) * pow z k) K + ofR (cPhi (K + 1)) * pow z (K + 1))) _
    refine eqv_trans (CE.eqv [dsum (fun j => ofR (xiA j) * pow u j) K, ofR (xiA (K + 1)) * pow u (K + 1),
      dsum (fun k => ofR (cPhi k) * pow z k) K, ofR (cPhi (K + 1)), pow z (K + 1)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.mul (.var 3) (.var 4)))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.var 1)) (.neg (.mul (.var 4) (.var 3))))
      (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (add_respects (add_respects ih (mul_respects (eqv_refl _) (eqv_symm hu)))
      (neg_respects (mul_respects (eqv_refl _) hc))) ?_
    refine eqv_trans ?_ (eqv_trans (eqv_symm hS) hG)
    refine add_respects ?_ (eqv_refl _)
    refine eqv_trans ?_ (eqv_symm (CE.eqv [pow z (K + 1) * (ofR (R.ofQ 1) + u), lpEs u K, ofR (xiA (K + 1)), lpP u K K]
      (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 0) (.var 3))))
      (fun v => by cering) (fun v => by cering)))
    exact add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm hd)))

end

/-! ## The bound -/

/-- The majorant of `‖P_{i,K}‖`: `p₀ = 1`, `p_{i+1} = C(K,i+1) + U pᵢ`. -/
def lpp (U : R) (K : Nat) : Nat → R
  | 0 => R.ofQ 1
  | i + 1 => R.ofQ (mq (bin K (i + 1))) + U * lpp U K i

theorem lpp_nonneg {U : R} (hU : R.Le (R.ofQ 0) U) (K : Nat) : ∀ i, R.Le (R.ofQ 0) (lpp U K i)
  | 0 => R.ofQ_le (by decide)
  | i + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide))
      (R.add_le_add (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg hU (lpp_nonneg hU K i)))

theorem lp_P_bd {u : Cx} {U : R} (hu : R.Le (norm u) U) (K : Nat) : ∀ i, R.Le (norm (lpP u K i)) (lpp U K i)
  | 0 => R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide))))
  | i + 1 => R.le_trans (norm_add_le _ _) (R.add_le_add (norm_ofQ_le _) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hu (lp_P_bd hu K i) (R.le_trans (norm_nonneg _) hu) (norm_nonneg _))))

theorem lp_bterm_nonneg {b : R} (hb : R.Le (R.ofQ 0) b) (K i : Nat) :
    R.Le (R.ofQ 0) (R.ofQ (mq (bin K i)) * R.pw b i) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg hb i)

/-- **The weighted sum**: `Σ_{i<I} bⁱ pᵢ ≤ 2 Σ_{i<I} C(K,i) bⁱ` when `bU ≤ 1/2`. -/
theorem lp_wsum {b U : R} (hb : R.Le (R.ofQ 0) b) (hU : R.Le (R.ofQ 0) U) (hbU : R.Le (b * U) (R.ofQ (invSucc 1)))
    (K : Nat) : ∀ I, R.Le (liSum (fun i => R.pw b i * lpp U K i) I)
      (R.ofQ (mq 2) * liSum (fun i => R.ofQ (mq (bin K i)) * R.pw b i) I)
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (mq 2)) (.const 0)) fun v => by
      simp only [RE.ev]; decide)
  | I + 1 => by
    have ih := lp_wsum hb hU hbU K I
    -- t_{i+1} ≤ C(K,i+1) b^{i+1} + t_i / 2
    have hstep : ∀ i, R.Le (R.pw b (i + 1) * lpp U K (i + 1))
        (R.ofQ (mq (bin K (i + 1))) * R.pw b (i + 1) + R.ofQ (invSucc 1) * (R.pw b i * lpp U K i)) := by
      intro i
      show R.Le (R.pw b i * b * (R.ofQ (mq (bin K (i + 1))) + U * lpp U K i)) _
      have ht := R.mul_nonneg (R.pw_nonneg hb i) (lpp_nonneg hU K i)
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw b i, b, R.ofQ (mq (bin K (i + 1))), U, lpp U K i]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.mul (.var 3) (.var 4))))
        (e2 := .add (.mul (.var 2) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 4))))
        fun v => by qring)) (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg hbU ht))
    have hB : R.Le (liSum (fun i => R.ofQ (mq (bin K i)) * R.pw b i) I)
        (liSum (fun i => R.ofQ (mq (bin K i)) * R.pw b i) (I + 1)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [liSum (fun i => R.ofQ (mq (bin K i)) * R.pw b i) I] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (lp_bterm_nonneg hb K I))
    -- s_{I+1} = t₀ + Σ_{i<I} t_{i+1} ≤ B_{I+1} + s_I/2
    have h1 : R.Le (liSum (fun i => R.pw b i * lpp U K i) (I + 1))
        (liSum (fun i => R.ofQ (mq (bin K i)) * R.pw b i) (I + 1) +
          R.ofQ (invSucc 1) * liSum (fun i => R.pw b i * lpp U K i) I) := by
      refine R.le_of_eqv_of_le (liSum_first _ I) ?_
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (liSum_le_of I fun i _ => hstep i)
        (R.le_of_eqv (R.eqv_trans (liSum_addE _ _ _) (R.add_respects (R.eqv_refl _) (liSum_mulE _ _ _)))))) ?_
      refine R.le_of_eqv (R.eqv_trans ?_ (R.add_respects (R.eqv_symm (liSum_first _ I)) (R.eqv_refl _)))
      show R.Eqv (R.ofQ 1 * R.ofQ 1 + (liSum (fun i => R.ofQ (mq (bin K (i + 1))) * R.pw b (i + 1)) I +
        R.ofQ (invSucc 1) * liSum (fun i => R.pw b i * lpp U K i) I))
        (R.ofQ (mq (bin K 0)) * R.ofQ 1 + liSum (fun i => R.ofQ (mq (bin K (i + 1))) * R.pw b (i + 1)) I +
          R.ofQ (invSucc 1) * liSum (fun i => R.pw b i * lpp U K i) I)
      rw [bin_zero_right]
      exact RE.eqv [liSum (fun i => R.ofQ (mq (bin K (i + 1))) * R.pw b (i + 1)) I,
        liSum (fun i => R.pw b i * lpp U K i) I]
        (e1 := .add (.mul (.const 1) (.const 1)) (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1))))
        (e2 := .add (.add (.mul (.const (mq 1)) (.const 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))) fun v => by qrc
    refine R.le_trans h1 (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1))
      (R.le_trans ih (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hB)))) (R.le_of_eqv ?_))
    exact RE.eqv [liSum (fun i => R.ofQ (mq (bin K i)) * R.pw b i) (I + 1)]
      (e1 := .add (.var 0) (.mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))))
      (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc

/-- **The composition bound**: for `u(1 − z) = z`, `‖u‖ ≤ U` and `βU ≤ 1/2` (`β = Cx.lcB p`),
`‖Σ_{j ≤ K} a_j u^j − Σ_{k ≤ K} c_k z^k‖ ≤ ‖z^{K+1}‖·(1+U)·2A_pβ(1+β)^K`. -/
theorem lp_comp (p : Nat) {z u : Cx} {U : Nat} (hzu : Eqv (u * (ofR (R.ofQ 1) + -z)) z)
    (hU : R.Le (norm u) (R.ofQ (mq U))) (hbU : R.Le (R.ofQ (lcB p) * R.ofQ (mq U)) (R.ofQ (invSucc 1))) (K : Nat) :
    R.Le (norm (dsum (fun j => ofR (xiA j) * pow u j) K + -dsum (fun k => ofR (cPhi k) * pow z k) K))
      (norm (pow z (K + 1)) * (R.ofQ (mq (1 + U)) * (R.ofQ (mq 2 * lcA p * lcB p) *
        R.pw (R.ofQ 1 + R.ofQ (lcB p)) K))) := by
  have hb0 := R.ofQ_le (lc_B_nonneg p)
  have hU0 : R.Le (R.ofQ 0) (R.ofQ (mq U)) := R.ofQ_le (ofInt_nonneg _)
  have hA0 := lc_A_nonneg p
  -- ‖Σ a_{i+1} P_{i,K}‖ ≤ Σ A β^{i+1} p_i = Aβ·Σ βⁱ pᵢ ≤ 2Aβ(1+β)^K
  have hE : R.Le (norm (lpEs u K)) (R.ofQ (mq 2 * lcA p * lcB p) * R.pw (R.ofQ 1 + R.ofQ (lcB p)) K) := by
    refine R.le_trans (lp_esum_norm (g := fun i => R.ofQ (lcA p * lcB p) * (R.pw (R.ofQ (lcB p)) i *
      lpp (R.ofQ (mq U)) K i)) K fun i _ => ?_) ?_
    · refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv_of_le (norm_ofR _) (lc_xiA_bd p i))
        (lp_P_bd hU K i) (R.ofQ_le (Q.mul_nonneg hA0 (ls_pq_nonneg (lc_B_nonneg p) _))) (norm_nonneg _)) (R.le_of_eqv ?_))
      refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) (Q.eqv_refl
        (liPq (lcB p) i * lcB p)))) (RE.eqv [] (e1 := .const (lcA p * (liPq (lcB p) i * lcB p)))
          (e2 := .mul (.const (lcA p * lcB p)) (.const (liPq (lcB p) i))) fun v => by
            simp only [RE.ev]; generalize lcA p = A; generalize lcB p = B; generalize liPq B i = P
            unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)) (R.eqv_refl _)) ?_
      refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (li_pw_ofQ _ i))) (R.eqv_refl _)) ?_
      exact RE.eqv [R.ofQ (lcA p * lcB p), R.pw (R.ofQ (lcB p)) i, lpp (R.ofQ (mq U)) K i]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring
    · refine R.le_of_eqv_of_le (liSum_mulE _ _ _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg hA0
        (lc_B_nonneg p))) (R.le_trans (lp_wsum hb0 hU0 hbU K K) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
          (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [liSum (fun i => R.ofQ (mq (bin K i)) * R.pw (R.ofQ (lcB p)) i) K]
            (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _)
              (lp_bterm_nonneg hb0 K K))) (R.le_of_eqv (lc_binom _ K)))))) (R.le_of_eqv ?_))
      exact RE.eqv [R.pw (R.ofQ 1 + R.ofQ (lcB p)) K] (e1 := .mul (.const (lcA p * lcB p)) (.mul (.const (mq 2)) (.var 0)))
        (e2 := .mul (.const (mq 2 * lcA p * lcB p)) (.var 0)) fun v => by qrc
  have hv : R.Le (norm (ofR (R.ofQ 1) + u)) (R.ofQ (mq (1 + U))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.ofQ_le (by decide))))) hU) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (mq U)))
        (e2 := .const (mq (1 + U))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, Int.natCast_add,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))
  refine R.le_of_eqv_of_le (norm_respects (lp_err hzu K)) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (norm_mul_le _ _) (norm_nonneg _)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (pow z (K + 1)), norm (ofR (R.ofQ 1) + u), norm (lpEs u K)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring))
    (R.mul_le_mul_left' (norm_nonneg _) (rmul_le2 hv hE (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))

end Cx

end TDLean.Constructive
