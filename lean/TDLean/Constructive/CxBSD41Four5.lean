/-
  TDLean.Constructive.CxBSD41Four5 -- **BSD rank 2, `y² = x³ − 1681x`: the Fourier transform of the weight table**
  (`Cx.fourier41`), choice-free.

  For `O` odd and `E` even on `ℤ/164` (`O(0) = 0`, `O(164 − k) = −O(k)`, `E(164 − l) = E(l)`):
  **`Σ_{k,l<164} T̂41(k,l) O_k E_l = 82i · Σ_{k,l<164} Tq41(k,l) O_k E_l`**, where
  `T̂41(k,l) = Σ_{r,s<164} T41(r,s) e(kr/164) e(ls/164)`.
  * `T̂41 = Thr41 + Thi41·i` (`Cx.That_val41`, with the fibre checks mod 41 `Cx.rh41_all`);
  * the `(odd, even)` parts: `Thr41^sym = 0` and `Thi41^sym = 82·Tq41` on `(ℤ/164)²` (`Cx.symR41_all`,
    `Cx.symI41_all`, kernel checks in blocks of 41 rows);
  * symmetrisation (`Cx.symFour41`).

  Nothing here uses `Classical.choice`.
-/

import TDLean.Constructive.CxBSD41Four3
import TDLean.Constructive.CxBSD41Four4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The symmetrised tables -/

/-- The `(odd, even)` part of `Thr41` vanishes at `(k, l)`. -/
abbrev SR41 (k l : Nat) : Prop :=
  ((Thr41 k l + -Thr41 (ng41 k) l) + Thr41 k (ng41 l)) + -Thr41 (ng41 k) (ng41 l) = ((0 + 0) + 0) + 0

/-- The `(odd, even)` part of `Thi41` is `82·Tq41` at `(k, l)`. -/
abbrev SI41 (k l : Nat) : Prop :=
  ((Thi41 k l + -Thi41 (ng41 k) l) + Thi41 k (ng41 l)) + -Thi41 (ng41 k) (ng41 l) =
    ((82 * Tq41 k l + 82 * Tq41 k l) + 82 * Tq41 k l) + 82 * Tq41 k l

theorem symR41_0 : ∀ k, k < 41 → ∀ l, l < 164 → SR41 (k + 0) l := by decide +kernel
theorem symR41_1 : ∀ k, k < 41 → ∀ l, l < 164 → SR41 (k + 41) l := by decide +kernel
theorem symR41_2 : ∀ k, k < 41 → ∀ l, l < 164 → SR41 (k + 82) l := by decide +kernel
theorem symR41_3 : ∀ k, k < 41 → ∀ l, l < 164 → SR41 (k + 123) l := by decide +kernel
theorem symI41_0 : ∀ k, k < 41 → ∀ l, l < 164 → SI41 (k + 0) l := by decide +kernel
theorem symI41_1 : ∀ k, k < 41 → ∀ l, l < 164 → SI41 (k + 41) l := by decide +kernel
theorem symI41_2 : ∀ k, k < 41 → ∀ l, l < 164 → SI41 (k + 82) l := by decide +kernel
theorem symI41_3 : ∀ k, k < 41 → ∀ l, l < 164 → SI41 (k + 123) l := by decide +kernel

theorem comb41 {P : Nat → Prop} (h0 : ∀ k, k < 41 → P (k + 0)) (h1 : ∀ k, k < 41 → P (k + 41))
    (h2 : ∀ k, k < 41 → P (k + 82)) (h3 : ∀ k, k < 41 → P (k + 123)) : ∀ k, k < 164 → P k := by
  intro k hk
  rcases Nat.lt_or_ge k 41 with a | a
  · exact h0 k a
  rcases Nat.lt_or_ge k 82 with b | b
  · have h := h1 (k - 41) (by omega); rwa [Nat.sub_add_cancel a] at h
  rcases Nat.lt_or_ge k 123 with c | c
  · have h := h2 (k - 82) (by omega); rwa [Nat.sub_add_cancel b] at h
  · have h := h3 (k - 123) (by omega); rwa [Nat.sub_add_cancel c] at h

theorem symR41_all : ∀ k, k < 164 → ∀ l, l < 164 → SR41 k l :=
  comb41 (P := fun k => ∀ l, l < 164 → SR41 k l) symR41_0 symR41_1 symR41_2 symR41_3

theorem symI41_all : ∀ k, k < 164 → ∀ l, l < 164 → SI41 k l :=
  comb41 (P := fun k => ∀ l, l < 164 → SI41 k l) symI41_0 symI41_1 symI41_2 symI41_3

/-! ## The Fourier transform -/

theorem negz41 : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  CE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))
    (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))

theorem split_alg41 (a b X : Cx) : Eqv ((a + b * I) * X) (a * X + I * (b * X)) :=
  CE.eqv [a, b, X, I] (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 3))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 3) (.mul (.var 1) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem fin_alg41 (Z X : Cx) (hZ : Eqv Z (ofR (R.ofQ 0))) :
    Eqv (Z + I * (ofZ 82 * X)) ((ofR (R.ofQ (mq 82)) * I) * X) :=
  eqv_trans (add_respects hZ (eqv_refl _))
    (CE.eqv [X, I] (e1 := .add (.const 0) (.mul (.var 1) (.mul (.const (ofInt 82)) (.var 0))))
      (e2 := .mul (.mul (.const (mq 82)) (.var 1)) (.var 0)) (fun v => by cering) (fun v => by cering))

/-- **The Fourier transform of `T41`, paired with an odd and an even function on `ℤ/164`**:
`Σ_{k,l<164} T̂41(k,l) O_k E_l = 82i Σ_{k,l<164} Tq41(k,l) O_k E_l`. -/
theorem fourier41 (O E : Nat → Cx) (hO0 : Eqv (O 0) (ofR (R.ofQ 0)))
    (hO : ∀ k, 0 < k → k < 164 → Eqv (O (164 - k)) (-O k))
    (hE : ∀ l, 0 < l → l < 164 → Eqv (E (164 - l)) (E l)) :
    Eqv (esum (fun k => esum (fun l =>
          esum (fun r => esum (fun s => ofZ (T41 r s) * (eQ 163 (k * r) * eQ 163 (l * s))) 164) 164 * (O k * E l)) 164) 164)
      ((ofR (R.ofQ (mq 82)) * I) * esum (fun k => esum (fun l => ofZ (Tq41 k l) * (O k * E l)) 164) 164) := by
  have hOng : ∀ k, k < 164 → Eqv (O (ng41 k)) (-O k) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      show Eqv (O 0) (-O 0)
      exact eqv_trans hO0 (eqv_symm (eqv_trans (neg_respects hO0) negz41))
    · rw [show ng41 k = 164 - k by unfold ng41; omega]; exact hO k h hk
  have hEng : ∀ l, l < 164 → Eqv (E (ng41 l)) (E l) := fun l hl => by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; exact eqv_refl _
    · rw [show ng41 l = 164 - l by unfold ng41; omega]; exact hE l h hl
  -- `T̂ = Thr + Thi·i`, split the sum
  refine eqv_trans (esum_respects' fun k _ => esum_respects' fun l _ =>
    eqv_trans (mul_respects (That_val41 rh41_all k l) (eqv_refl _)) (split_alg41 _ _ _)) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_add2 _ _ 164)
    (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ 164)))) ?_
  refine eqv_trans (esum_add2 _ _ 164) (eqv_trans (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ 164))) ?_)
  -- the real part vanishes, the imaginary part is `82·Tq41`
  have hR := symFour41 O E hOng hEng Thr41 (fun _ _ => 0) symR41_all
  have hI := symFour41 O E hOng hEng Thi41 (fun k l => 82 * Tq41 k l) symI41_all
  have hZ : Eqv (Ssum41 O E (fun _ _ => 0)) (ofR (R.ofQ 0)) :=
    esum_zeroN 164 fun k _ => esum_zeroN 164 fun l _ => ofZ_zero_mul _
  have h34 : Eqv (Ssum41 O E (fun k l => 82 * Tq41 k l))
      (ofZ 82 * esum (fun k => esum (fun l => ofZ (Tq41 k l) * (O k * E l)) 164) 164) :=
    eqv_symm (eqv_trans (mul_esum' _ _ 164) (esum_respects' fun k _ => eqv_trans (mul_esum' _ _ 164)
      (esum_respects' fun l _ => eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _))
        (eqv_refl _)))))
  exact fin_alg41 _ _ (eqv_trans hR hZ) |> fun h => eqv_trans (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_trans hI h34))) h

end Cx

end TDLean.Constructive
