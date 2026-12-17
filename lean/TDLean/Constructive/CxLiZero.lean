/-
  TDLean.Constructive.CxLiZero -- **W1048: the Cauchy identity `ψ·φ = 1` on partial sums, and Bernoulli** (move 14, L3).

  * `Cx.lz_tri`: triangular reindexing of double finite sums in `Cx`;
  * `Cx.lz_prod`: `Σ_{l ≤ m} (a_l z^l)·Σ_{j ≤ m−l} b_j z^j = Σ_{k ≤ m} (a ∗ b)_k z^k`;
  * **`Cx.lz_one`**: with `d = Cx.ldD`, `c = Cx.cPhi`: `Σ_{l ≤ m} d_l z^l·Φ_{m−l}(z) = 1` for every `z` and `m`, where
    `Φ_K(z) = Σ_{k ≤ K} c_k z^k` (from `Cx.ld_inv`);
  * `Cx.lz_bern`: `1 + Kx + (K(K−1)/2)x² ≤ (1+x)^K` for `x ≥ 0`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiComp
import TDLean.Constructive.CxRootsUnity
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lz_esum_congrEq {f g : Nat → Cx} : ∀ n, (∀ i, i < n → f i = g i) → esum f n = esum g n
  | 0, _ => rfl
  | n + 1, h => by
    show esum f n + f n = esum g n + g n
    rw [lz_esum_congrEq n (fun j hj => h j (by omega)), h n (by omega)]

/-- **Triangular reindexing** in `Cx`. -/
theorem lz_tri (F : Nat → Nat → Cx) : ∀ m,
    Eqv (esum (fun i => esum (F i) (m + 1 - i)) (m + 1)) (esum (fun k => esum (fun i => F i (k - i)) (k + 1)) (m + 1))
  | 0 => eqv_refl _
  | m + 1 => by
    have h1 : ∀ i, i < m + 1 → esum (F i) (m + 1 + 1 - i) = esum (F i) (m + 1 - i) + F i (m + 1 - i) := by
      intro i hi; rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega]; rfl
    have hL : esum (fun i => esum (F i) (m + 1 + 1 - i)) (m + 1 + 1) =
        esum (fun i => esum (F i) (m + 1 - i) + F i (m + 1 - i)) (m + 1) + esum (F (m + 1)) (m + 1 + 1 - (m + 1)) := by
      show esum (fun i => esum (F i) (m + 1 + 1 - i)) (m + 1) + esum (F (m + 1)) (m + 1 + 1 - (m + 1)) = _
      rw [lz_esum_congrEq (m + 1) h1]
    rw [hL, show m + 1 + 1 - (m + 1) = 1 by omega]
    have ih := lz_tri F m
    show Eqv _ (esum (fun k => esum (fun i => F i (k - i)) (k + 1)) (m + 1) +
      (esum (fun i => F i (m + 1 - i)) (m + 1) + F (m + 1) (m + 1 - (m + 1))))
    rw [Nat.sub_self]
    refine eqv_trans (add_respects (lp_esum_add _ _ _) (eqv_refl _)) ?_
    show Eqv (esum (fun i => esum (F i) (m + 1 - i)) (m + 1) + esum (fun i => F i (m + 1 - i)) (m + 1) +
      (ofR (R.ofQ 0) + F (m + 1) 0)) _
    refine eqv_trans (add_respects (add_respects ih (eqv_refl _)) (eqv_refl _)) ?_
    exact CE.eqv [esum (fun k => esum (fun i => F i (k - i)) (k + 1)) (m + 1), esum (fun i => F i (m + 1 - i)) (m + 1),
      F (m + 1) 0] (e1 := .add (.add (.var 0) (.var 1)) (.add (.const 0) (.var 2)))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem lz_term (z : Cx) (a b : Nat → R) {i k : Nat} (hi : i ≤ k) :
    Eqv ((ofR (a i) * pow z i) * (ofR (b (k - i)) * pow z (k - i))) (ofR (a i * b (k - i)) * pow z k) := by
  have hp : Eqv (pow z k) (pow z i * pow z (k - i)) := by
    have := pow_addN z i (k - i)
    rw [show i + (k - i) = k by omega] at this
    exact this
  refine eqv_trans ?_ (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_symm hp))
  exact CE.eqv [ofR (a i), pow z i, ofR (b (k - i)), pow z (k - i)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **The Cauchy product of partial sums**: `Σ_{l ≤ m} (a_l z^l)·Σ_{j<m+1−l} b_j z^j = Σ_{k ≤ m} (a ∗ b)_k z^k`. -/
theorem lz_prod (z : Cx) (a b : Nat → R) (m : Nat) :
    Eqv (esum (fun l => (ofR (a l) * pow z l) * esum (fun j => ofR (b j) * pow z j) (m + 1 - l)) (m + 1))
      (esum (fun k => ofR (conv a b k) * pow z k) (m + 1)) := by
  refine eqv_trans (lp_esum_congr _ fun l _ => eqv_symm (lp_esum_mul _ _ _)) ?_
  refine eqv_trans (lz_tri (fun l j => (ofR (a l) * pow z l) * (ofR (b j) * pow z j)) m) ?_
  refine lp_esum_congr _ fun k _ => ?_
  refine eqv_trans (lp_esum_congr _ fun i hi => lz_term z a b (by omega)) ?_
  refine eqv_trans (lp_esum_congr _ fun i _ => mul_comm _ _) (eqv_trans (lp_esum_mul _ _ _) ?_)
  exact eqv_trans (mul_comm _ _) (mul_respects (eqv_symm (lp_ofR_liSum _ _)) (eqv_refl _))

/-- `Σ_{k ≤ m} δ_{k0} z^k = 1`. -/
theorem lz_delta (z : Cx) : ∀ m, Eqv (esum (fun k => ofR (conv ldD cPhi k) * pow z k) (m + 1)) (ofR (R.ofQ 1))
  | 0 => by
    have h := ld_inv 0
    rw [if_pos rfl] at h
    show Eqv (ofR (R.ofQ 0) + ofR (conv ldD cPhi 0) * ofR (R.ofQ 1)) _
    refine eqv_trans (add_respects (eqv_refl _) (mul_respects (ofR_respects' h) (eqv_refl _))) ?_
    exact CE.eqv [] (e1 := .add (.const 0) (.mul (.const 1) (.const 1))) (e2 := .const 1)
      (fun v => by first | cering | (simp only [CE.ri, RE.ev]; decide))
      (fun v => by first | cering | (simp only [CE.ri, RE.ev]; decide))
  | m + 1 => by
    have h := ld_inv (m + 1)
    rw [if_neg (Nat.succ_ne_zero m)] at h
    refine eqv_trans (add_respects (lz_delta z m) (mul_respects (ofR_respects' h) (eqv_refl _))) ?_
    exact CE.eqv [pow z (m + 1)] (e1 := .add (.const 1) (.mul (.const 0) (.var 0))) (e2 := .const 1)
      (fun v => by cering) (fun v => by cering)

/-- `Φ_K(z) = Σ_{k ≤ K} c_k z^k`. -/
abbrev lzPhi (z : Cx) (K : Nat) : Cx := dsum (fun k => ofR (cPhi k) * pow z k) K

/-- **`ψ·φ = 1` on partial sums**: `Σ_{l ≤ m} d_l z^l·Φ_{m−l}(z) = 1` (unconditional). -/
theorem lz_one (z : Cx) (m : Nat) :
    Eqv (esum (fun l => (ofR (ldD l) * pow z l) * lzPhi z (m - l)) (m + 1)) (ofR (R.ofQ 1)) := by
  refine eqv_trans (lp_esum_congr _ fun l hl => mul_respects (eqv_refl _) ?_) (eqv_trans (lz_prod z ldD cPhi m)
    (lz_delta z m))
  refine eqv_trans (dsum_esum _ _) ?_
  rw [show m - l + 1 = m + 1 - l by omega]
  exact eqv_refl _

/-! ## Bernoulli -/

/-- `0 + 1 + ⋯ + (K−1) = K(K−1)/2`. -/
def lzT : Nat → Nat
  | 0 => 0
  | K + 1 => lzT K + K

/-- **`1 + Kx + T_K x² ≤ (1+x)^K`** for `x ≥ 0`, `T_K = K(K−1)/2`. -/
theorem lz_bern {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ K,
    R.Le (R.ofQ 1 + R.ofQ (mq K) * x + R.ofQ (mq (lzT K)) * (x * x)) (R.pw (R.ofQ 1 + x) K)
  | 0 => R.le_of_eqv (RE.eqv [x] (e1 := .add (.add (.const 1) (.mul (.const (mq 0)) (.var 0)))
      (.mul (.const (mq 0)) (.mul (.var 0) (.var 0)))) (e2 := .const 1) fun v => by qrc)
  | K + 1 => by
    have ih := lz_bern hx K
    have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
        simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide)) hx)
    refine R.le_trans ?_ (R.mul_le_mul_nonneg ih h1x)
    have hx3 : R.Le (R.ofQ 0) (R.ofQ (mq (lzT K)) * (x * x * x)) :=
      R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.mul_self_nonneg x) hx)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 1 + R.ofQ (mq (K + 1)) * x + R.ofQ (mq (lzT (K + 1))) * (x * x)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) hx3)
        (R.le_of_eqv ?_))
    show R.Eqv (R.ofQ 1 + R.ofQ (mq (K + 1)) * x + R.ofQ (mq (lzT K + K)) * (x * x) + R.ofQ (mq (lzT K)) * (x * x * x)) _
    refine RE.eqv [x] (e1 := .add (.add (.add (.const 1) (.mul (.const (mq (K + 1))) (.var 0)))
        (.mul (.const (mq (lzT K + K))) (.mul (.var 0) (.var 0)))) (.mul (.const (mq (lzT K))) (.mul (.mul (.var 0) (.var 0)) (.var 0))))
      (e2 := .mul (.add (.add (.const 1) (.mul (.const (mq K)) (.var 0))) (.mul (.const (mq (lzT K))) (.mul (.var 0) (.var 0))))
        (.add (.const 1) (.var 0))) fun v => ?_
    simp only [RE.ev]; generalize v 0 = y; generalize lzT K = T
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

end Cx

end TDLean.Constructive
