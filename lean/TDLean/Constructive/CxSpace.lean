/-
  TDLean.Constructive.CxSpace -- **D7 (Selberg): the spacing sums of the off-diagonal**.

  The off-diagonal terms of `|K|²` are bounded by `1/|U − V|`, `U = (n+1)A`, `V = (n'+1)B`.
  For fixed `U`, the values `V` are spaced by `B ≥ 1`, so with `k = ⌊U/B⌋`:
  **`1/|U − (m+1)B| ≤ 3/(|m − k| + 1)`** (`Cx.spacing`, cases on `m` vs `k` with `U = kB + r`, `r < B`), and
  `Σ_{m ≤ N} 1/(|m − k| + 1) ≤ 4(1 + log(N+1))` for every `k` (`Cx.sum_invd_le`, via W478's `wHsum_le`, `left_tail`).
  Hence **`Σ_{m ≤ N} 1/|U − (m+1)B| ≤ 12(1 + log(N+1))`** (`Cx.spacing_sum`; the term `U = (m+1)B` is `0`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDiagC
import TDLean.Constructive.CxDirMVT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|m − k|` on `Nat`. -/
abbrev dN (m k : Nat) : Nat := if m ≤ k then k - m else m - k

theorem fS_nonneg (N k : Nat) : R.Le (R.ofQ 0) (fS N k) := by
  induction N with
  | zero => exact wHk_nonneg 0 k
  | succ N ih =>
    show R.Le (R.ofQ 0) (fS N k + wHk (N + 1) k)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
      simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)) (R.add_le_add ih (wHk_nonneg _ _))

/-- **`Σ_{l ≤ N} 1/|l − k| ≤ 2(1 + log(N+1))` for every `k`.** -/
theorem fS_all (N k : Nat) : R.Le (fS N k) (R.ofQ (mq 2) * (R.ofQ 1 + R.lnat N)) := by
  by_cases hk : k ≤ N
  · exact wHsum_le hk
  · have hmono : R.Le (fS N k) (fS N (N + 1)) := R.sumR_le fun l hl => by
      rw [wHk_lt (show l < k by omega), wHk_lt (show l < N + 1 by omega)]
      exact R.ofQ_le (invSucc_anti (by omega))
    have lt := left_tail N (N + 1) (Nat.lt_succ_self N)
    rw [show N + 1 - N - 1 = 0 by omega] at lt
    have h1 : R.Le (fS N (N + 1)) (Hh (N + 1)) := R.le_trans (R.le_of_eqv (RE.eqv [fS N (N + 1)] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)) (R.le_of_eqv lt)
    have h2 := Hh_succ_le N
    have h3 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N) := R.add_nonneg' (R.ofQ_le (by decide)) (R.lnat_nonneg N)
    refine R.le_trans hmono (R.le_trans h1 (R.le_trans h2 (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 1 + R.lnat N] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.le_refl _) h3)
        (R.le_of_eqv (RE.eqv [R.ofQ 1 + R.lnat N] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0))
          fun _ => by simp only [RE.ev]; qeqA))))))

/-- `1/(|m − k| + 1) ≤ 1/|m − (k+1)| + 1/|m − k|`. -/
theorem invd_le (m k : Nat) : R.Le (R.ofQ (invSucc (dN m k))) (wHk m (k + 1) + wHk m k) := by
  by_cases h : m ≤ k
  · have e : dN m k = k - m := by simp only [dN, if_pos h]
    rw [e, wHk_lt (show m < k + 1 by omega), show k + 1 - m - 1 = k - m by omega]
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc (k - m))] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by
      simp only [RE.ev]; qeqA)) (R.add_le_add (R.le_refl _) (wHk_nonneg _ _))
  · have e : dN m k = m - k := by simp only [dN, if_neg h]
    rw [e, wHk_gt (show k < m by omega)]
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc (m - k))] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by
      simp only [RE.ev]; qeqA)) (R.add_le_add (wHk_nonneg _ _) (R.ofQ_le (invSucc_anti (by omega))))

/-- **`Σ_{m ≤ N} 1/(|m − k| + 1) ≤ 4(1 + log(N+1))`.** -/
theorem sum_invd_le (N k : Nat) :
    R.Le (R.sumR (fun m => R.ofQ (invSucc (dN m k))) N) (R.ofQ (mq 4) * (R.ofQ 1 + R.lnat N)) := by
  refine R.le_trans (R.sumR_le (c := fun m => wHk m (k + 1) + wHk m k) fun m _ => invd_le m k) ?_
  refine R.le_trans (R.le_of_eqv (R.sumR_add _ _ N)) (R.le_trans (R.add_le_add (fS_all N (k + 1)) (fS_all N k)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ 1 + R.lnat N] (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0)))
    (e2 := .mul (.const (mq 4)) (.var 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- The Nat core of the spacing bound: `|m − k| + 1 ≤ 3|U − (m+1)B|` for `U ≠ (m+1)B`, `k = ⌊U/B⌋`. -/
theorem spacing_nat {B U m : Nat} (hB : 1 ≤ B) (hne : U ≠ (m + 1) * B) :
    dN m (U / B) + 1 ≤ 3 * dN U ((m + 1) * B) := by
  have hdm := Nat.div_add_mod U B
  have hr := Nat.mod_lt U (show 0 < B by omega)
  generalize U / B = q at hdm ⊢
  generalize U % B = r at hdm hr
  rcases Nat.lt_or_ge m q with h | h
  · -- `q = m + 1 + s`
    obtain ⟨s, rfl⟩ : ∃ s, q = m + 1 + s := ⟨q - (m + 1), by omega⟩
    have hs : s ≤ s * B := Nat.le_mul_of_pos_right s (by omega)
    have e1 : B * (m + 1 + s) = (m + 1) * B + s * B := by iring
    have e2 : dN m (m + 1 + s) = s + 1 := by simp only [dN, if_pos (show m ≤ m + 1 + s by omega)]; omega
    rw [e2]
    by_cases hUV : U ≤ (m + 1) * B
    · have : U = (m + 1) * B := by omega
      exact absurd this hne
    · simp only [dN, if_neg hUV]
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · have : 2 ≤ s + s * B := by omega
        omega
  · obtain ⟨t, rfl⟩ : ∃ t, m = q + t := ⟨m - q, by omega⟩
    have ht : t ≤ t * B := Nat.le_mul_of_pos_right t (by omega)
    have e1 : (q + t + 1) * B = B * q + t * B + B := by iring
    have e2 : dN (q + t) q = t := by simp only [dN]; split <;> omega
    rw [e2]
    simp only [dN, if_pos (show U ≤ (q + t + 1) * B by omega)]
    omega

/-- **`1/|U − (m+1)B| ≤ 3/(|m − ⌊U/B⌋| + 1)`** (the left side is `0` when `U = (m+1)B`). -/
theorem spacing {B U m : Nat} (hB : 1 ≤ B) :
    R.Le (wHk U ((m + 1) * B)) (R.ofQ (mq 3) * R.ofQ (invSucc (dN m (U / B)))) := by
  by_cases hne : U = (m + 1) * B
  · rw [← hne, wHk_eq]; exact R.mul_nonneg (mq_nn 3) (R.ofQ_le (invSucc_nonneg _))
  · have hn := spacing_nat hB hne
    have hw : wHk U ((m + 1) * B) = R.ofQ (invSucc (dN U ((m + 1) * B) - 1)) := by
      unfold wHk dN
      by_cases h1 : U < (m + 1) * B
      · rw [if_pos h1, if_pos (Nat.le_of_lt h1)]
      · rw [if_neg h1, if_pos (show (m + 1) * B < U by omega), if_neg (show ¬ U ≤ (m + 1) * B by omega)]
    rw [hw]
    refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
    generalize dN U ((m + 1) * B) = D at hn
    generalize dN m (U / B) = d at hn
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **`Σ_{m ≤ N} 1/|U − (m+1)B| ≤ 12(1 + log(N+1))`.** -/
theorem spacing_sum {B : Nat} (hB : 1 ≤ B) (U N : Nat) :
    R.Le (R.sumR (fun m => wHk U ((m + 1) * B)) N) (R.ofQ (mq 12) * (R.ofQ 1 + R.lnat N)) := by
  refine R.le_trans (R.sumR_le (c := fun m => R.ofQ (mq 3) * R.ofQ (invSucc (dN m (U / B)))) fun m _ => spacing hB)
    (R.le_trans (R.le_of_eqv (R.sumR_smul _ _ N)) (R.le_trans (R.mul_le_mul_left' (mq_nn 3) (sum_invd_le N (U / B)))
      (R.le_of_eqv ?_)))
  exact RE.eqv [R.ofQ 1 + R.lnat N] (e1 := .mul (.const (mq 3)) (.mul (.const (mq 4)) (.var 0)))
    (e2 := .mul (.const (mq 12)) (.var 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive
