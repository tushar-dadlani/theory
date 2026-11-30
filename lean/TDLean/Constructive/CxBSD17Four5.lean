/-
  TDLean.Constructive.CxBSD17Four5 -- **BSD rank 2, `y² = x³ − 17x`: the Fourier transform of the weight table**
  (`Cx.fourier17`), choice-free.

  For `O` odd and `E` even on `ℤ/68` (`O(0) = 0`, `O(68 − k) = −O(k)`, `E(68 − l) = E(l)`):
  **`Σ_{k,l<68} T̂17(k,l) O_k E_l = 34i · Σ_{k,l<68} Tq17(k,l) O_k E_l`**, where
  `T̂17(k,l) = Σ_{r,s<68} T17(r,s) e(kr/68) e(ls/68)`.
  * `T̂17 = Thr17 + Thi17·i` (`Cx.That_val17`, with the table checks mod 17 `Cx.rhR17_all`, `Cx.rhI17_all`);
  * the `(odd, even)` parts: `Thr17^sym = 0` and `Thi17^sym = 34·Tq17` on `(ℤ/68)²` (`Cx.symR17_all`,
    `Cx.symI17_all`, kernel checks in blocks of 17 rows);
  * symmetrisation (`Cx.symFour17`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD17Four2
import TDLean.Constructive.CxBSD17Four3
import TDLean.Constructive.CxBSD17Four4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The symmetrised tables -/

/-- The `(odd, even)` part of `Thr17` vanishes at `(k, l)`. -/
abbrev SR17 (k l : Nat) : Prop :=
  ((Thr17 k l + -Thr17 (ng17 k) l) + Thr17 k (ng17 l)) + -Thr17 (ng17 k) (ng17 l) = ((0 + 0) + 0) + 0

/-- The `(odd, even)` part of `Thi17` is `34·Tq17` at `(k, l)`. -/
abbrev SI17 (k l : Nat) : Prop :=
  ((Thi17 k l + -Thi17 (ng17 k) l) + Thi17 k (ng17 l)) + -Thi17 (ng17 k) (ng17 l) =
    ((34 * Tq17 k l + 34 * Tq17 k l) + 34 * Tq17 k l) + 34 * Tq17 k l

theorem symR17_0 : ∀ k, k < 17 → ∀ l, l < 68 → SR17 (k + 0) l := by decide +kernel
theorem symR17_1 : ∀ k, k < 17 → ∀ l, l < 68 → SR17 (k + 17) l := by decide +kernel
theorem symR17_2 : ∀ k, k < 17 → ∀ l, l < 68 → SR17 (k + 34) l := by decide +kernel
theorem symR17_3 : ∀ k, k < 17 → ∀ l, l < 68 → SR17 (k + 51) l := by decide +kernel
theorem symI17_0 : ∀ k, k < 17 → ∀ l, l < 68 → SI17 (k + 0) l := by decide +kernel
theorem symI17_1 : ∀ k, k < 17 → ∀ l, l < 68 → SI17 (k + 17) l := by decide +kernel
theorem symI17_2 : ∀ k, k < 17 → ∀ l, l < 68 → SI17 (k + 34) l := by decide +kernel
theorem symI17_3 : ∀ k, k < 17 → ∀ l, l < 68 → SI17 (k + 51) l := by decide +kernel

theorem comb17 {P : Nat → Prop} (h0 : ∀ k, k < 17 → P (k + 0)) (h1 : ∀ k, k < 17 → P (k + 17))
    (h2 : ∀ k, k < 17 → P (k + 34)) (h3 : ∀ k, k < 17 → P (k + 51)) : ∀ k, k < 68 → P k := by
  intro k hk
  rcases Nat.lt_or_ge k 17 with a | a
  · exact h0 k a
  rcases Nat.lt_or_ge k 34 with b | b
  · have h := h1 (k - 17) (by omega); rwa [Nat.sub_add_cancel a] at h
  rcases Nat.lt_or_ge k 51 with c | c
  · have h := h2 (k - 34) (by omega); rwa [Nat.sub_add_cancel b] at h
  · have h := h3 (k - 51) (by omega); rwa [Nat.sub_add_cancel c] at h

theorem symR17_all : ∀ k, k < 68 → ∀ l, l < 68 → SR17 k l :=
  comb17 (P := fun k => ∀ l, l < 68 → SR17 k l) symR17_0 symR17_1 symR17_2 symR17_3

theorem symI17_all : ∀ k, k < 68 → ∀ l, l < 68 → SI17 k l :=
  comb17 (P := fun k => ∀ l, l < 68 → SI17 k l) symI17_0 symI17_1 symI17_2 symI17_3

/-! ## The Fourier transform -/

theorem negz17 : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  CE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))
    (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))

theorem split_alg17 (a b X : Cx) : Eqv ((a + b * I) * X) (a * X + I * (b * X)) :=
  CE.eqv [a, b, X, I] (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 3))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 3) (.mul (.var 1) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem fin_alg17 (Z X : Cx) (hZ : Eqv Z (ofR (R.ofQ 0))) :
    Eqv (Z + I * (ofZ 34 * X)) ((ofR (R.ofQ (mq 34)) * I) * X) :=
  eqv_trans (add_respects hZ (eqv_refl _))
    (CE.eqv [X, I] (e1 := .add (.const 0) (.mul (.var 1) (.mul (.const (ofInt 34)) (.var 0))))
      (e2 := .mul (.mul (.const (mq 34)) (.var 1)) (.var 0)) (fun v => by cering) (fun v => by cering))

/-- **The Fourier transform of `T17`, paired with an odd and an even function on `ℤ/68`**:
`Σ_{k,l<68} T̂17(k,l) O_k E_l = 34i Σ_{k,l<68} Tq17(k,l) O_k E_l`. -/
theorem fourier17 (O E : Nat → Cx) (hO0 : Eqv (O 0) (ofR (R.ofQ 0)))
    (hO : ∀ k, 0 < k → k < 68 → Eqv (O (68 - k)) (-O k))
    (hE : ∀ l, 0 < l → l < 68 → Eqv (E (68 - l)) (E l)) :
    Eqv (esum (fun k => esum (fun l =>
          esum (fun r => esum (fun s => ofZ (T17 r s) * (eQ 67 (k * r) * eQ 67 (l * s))) 68) 68 * (O k * E l)) 68) 68)
      ((ofR (R.ofQ (mq 34)) * I) * esum (fun k => esum (fun l => ofZ (Tq17 k l) * (O k * E l)) 68) 68) := by
  have hOng : ∀ k, k < 68 → Eqv (O (ng17 k)) (-O k) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      show Eqv (O 0) (-O 0)
      exact eqv_trans hO0 (eqv_symm (eqv_trans (neg_respects hO0) negz17))
    · rw [show ng17 k = 68 - k by unfold ng17; omega]; exact hO k h hk
  have hEng : ∀ l, l < 68 → Eqv (E (ng17 l)) (E l) := fun l hl => by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; exact eqv_refl _
    · rw [show ng17 l = 68 - l by unfold ng17; omega]; exact hE l h hl
  -- `T̂ = Thr + Thi·i`, split the sum
  refine eqv_trans (esum_respects' fun k _ => esum_respects' fun l _ =>
    eqv_trans (mul_respects (That_val17 rhR17_all rhI17_all k l) (eqv_refl _)) (split_alg17 _ _ _)) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_add2 _ _ 68)
    (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ 68)))) ?_
  refine eqv_trans (esum_add2 _ _ 68) (eqv_trans (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ 68))) ?_)
  -- the real part vanishes, the imaginary part is `34·Tq17`
  have hR := symFour17 O E hOng hEng Thr17 (fun _ _ => 0) symR17_all
  have hI := symFour17 O E hOng hEng Thi17 (fun k l => 34 * Tq17 k l) symI17_all
  have hZ : Eqv (Ssum17 O E (fun _ _ => 0)) (ofR (R.ofQ 0)) :=
    esum_zeroN 68 fun k _ => esum_zeroN 68 fun l _ => ofZ_zero_mul _
  have h34 : Eqv (Ssum17 O E (fun k l => 34 * Tq17 k l))
      (ofZ 34 * esum (fun k => esum (fun l => ofZ (Tq17 k l) * (O k * E l)) 68) 68) :=
    eqv_symm (eqv_trans (mul_esum' _ _ 68) (esum_respects' fun k _ => eqv_trans (mul_esum' _ _ 68)
      (esum_respects' fun l _ => eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _))
        (eqv_refl _)))))
  exact fin_alg17 _ _ (eqv_trans hR hZ) |> fun h => eqv_trans (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_trans hI h34))) h

end Cx

end TDLean.Constructive
