/-
  TDLean.Constructive.CxPlanch1 -- **P1a (Selberg): Schur's test for finite sums**.

  For `x ≥ 0` and a nonnegative matrix `g` with row and column sums `≤ R₀`:
  **`Σ_k Σ_l x_k x_l g_{kl} ≤ R₀ Σ_k x_k²`** (`schur_fin`, from `2x_kx_l ≤ x_k² + x_l²`). Two-sided sums of a
  nonnegative `f` along distances: `Σ_{l ≤ J} f(|k − l|) ≤ 2F₀` when every `Σ_{m ≤ n} f(m) ≤ F₀` (`dist_sum_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSbound
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Schur's test**: `Σ_k Σ_l x_k x_l g_{kl} ≤ R₀ Σ_k x_k²`. -/
theorem schur_fin {J : Nat} (x : Nat → R) (hx : ∀ k, R.Le (R.ofQ 0) (x k)) (g : Nat → Nat → R)
    (hg : ∀ k l, R.Le (R.ofQ 0) (g k l)) {R0 : R}
    (hrow : ∀ k, k ≤ J → R.Le (R.sumR (fun l => g k l) J) R0)
    (hcol : ∀ l, l ≤ J → R.Le (R.sumR (fun k => g k l) J) R0) :
    R.Le (R.sumR (fun k => R.sumR (fun l => x k * x l * g k l) J) J) (R0 * R.sumR (fun k => x k * x k) J) := by
  -- `x_k x_l g ≤ ½x_k² g + ½x_l² g`
  have hpt : ∀ k l, R.Le (x k * x l * g k l)
      (R.ofQ (invSucc 1) * (x k * x k) * g k l + R.ofQ (invSucc 1) * (x l * x l) * g k l) := by
    intro k l
    have hsq := R.mul_self_nonneg (x k + -x l)
    have h2 : R.Le (x k * x l) (R.ofQ (invSucc 1) * (x k * x k) + R.ofQ (invSucc 1) * (x l * x l)) := by
      have := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hsq
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (x k * x l)) this) (R.le_of_eqv ?_))
      · exact RE.eqv [x k * x l] (e1 := .var 0) (e2 := .add (.var 0) (.mul (.const (invSucc 1)) (.const 0))) fun _ => by
          simp only [RE.ev]; qeqA
      · exact RE.eqv [x k, x l] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1))
          (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))))
          (e2 := .add (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0))) (.mul (.const (invSucc 1)) (.mul (.var 1) (.var 1))))
          fun _ => by simp only [RE.ev]; qeqA
    refine R.le_trans (R.mul_le_mul_nonneg h2 (hg k l)) (R.le_of_eqv ?_)
    exact RE.eqv [x k * x k, x l * x l, g k l] (e1 := .mul (.add (.mul (.const (invSucc 1)) (.var 0))
      (.mul (.const (invSucc 1)) (.var 1))) (.var 2)) (e2 := .add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2))
      (.mul (.mul (.const (invSucc 1)) (.var 1)) (.var 2))) fun _ => by simp only [RE.ev]; qeqA
  refine R.le_trans (R.sumR_le fun k _ => R.sumR_le fun l _ => hpt k l) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.sumR_congr fun k _ => R.sumR_add _ _ J) (R.sumR_add _ _ J))) ?_
  -- first part: `Σ_k ½x_k² Σ_l g_{kl} ≤ ½R₀ Σx²`
  have hx2 : ∀ k, R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * (x k * x k)) := fun k =>
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_self_nonneg _)
  have p1 : R.Le (R.sumR (fun k => R.sumR (fun l => R.ofQ (invSucc 1) * (x k * x k) * g k l) J) J)
      (R.sumR (fun k => R.ofQ (invSucc 1) * (x k * x k) * R0) J) :=
    R.sumR_le fun k hk => R.le_trans (R.le_of_eqv (R.sumR_smul _ _ J)) (R.mul_le_mul_left' (hx2 k) (hrow k hk))
  have p2 : R.Le (R.sumR (fun k => R.sumR (fun l => R.ofQ (invSucc 1) * (x l * x l) * g k l) J) J)
      (R.sumR (fun l => R.ofQ (invSucc 1) * (x l * x l) * R0) J) := by
    refine R.le_trans (R.le_of_eqv (sumR_swapR _ J J)) (R.sumR_le fun l hl => ?_)
    exact R.le_trans (R.le_of_eqv (R.sumR_smul _ (fun k => g k l) J)) (R.mul_le_mul_left' (hx2 l) (hcol l hl))
  refine R.le_trans (R.add_le_add p1 p2) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.add_respects (sumR_mulR _ R0 J) (sumR_mulR _ R0 J)) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.sumR_smul _ _ J) (R.eqv_refl _))
    (R.mul_respects (R.sumR_smul _ _ J) (R.eqv_refl _))) ?_
  exact RE.eqv [R.sumR (fun k => x k * x k) J, R0] (e1 := .add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))
    (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) (e2 := .mul (.var 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA

/-! ## Sums along distances -/

/-- `|k − l|`. -/
abbrev ndist (k l : Nat) : Nat := if l ≤ k then k - l else l - k

theorem sumR_nonneg' {f : Nat → R} (hf : ∀ i, R.Le (R.ofQ 0) (f i)) : ∀ n, R.Le (R.ofQ 0) (R.sumR f n)
  | 0 => hf 0
  | n + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
      simp only [RE.ev]; decide)) (R.add_le_add (sumR_nonneg' hf n) (hf _))

/-- The right half: `Σ_{l ≤ J} [l > k] f(l − k) ≤ Σ_{m ≤ J − k} f(m)`. -/
theorem right_half (f : Nat → R) (hf : ∀ i, R.Le (R.ofQ 0) (f i)) (k : Nat) : ∀ J,
    R.Le (R.sumR (fun l => if k < l then f (l - k) else R.ofQ 0) J) (R.sumR f (J - k))
  | 0 => by
    show R.Le (if k < 0 then f (0 - k) else R.ofQ 0) (R.sumR f (0 - k))
    rw [if_neg (Nat.not_lt_zero k)]; exact sumR_nonneg' hf _
  | J + 1 => by
    show R.Le (R.sumR _ J + (if k < J + 1 then f (J + 1 - k) else R.ofQ 0)) _
    by_cases h : k < J + 1
    · rw [if_pos h, show J + 1 - k = (J - k) + 1 by omega]
      exact R.add_le_add (right_half f hf k J) (R.le_refl _)
    · rw [if_neg h]
      refine R.le_trans (R.add_le_add (right_half f hf k J) (R.le_refl _)) (R.le_of_eqv ?_)
      rw [show J - k = J + 1 - k by omega]
      exact RE.eqv [R.sumR f (J + 1 - k)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

/-- The left half: `Σ_{l ≤ J} [l ≤ k] f(k − l) ≤ Σ_{m ≤ k} f(m)`. -/
theorem left_half (f : Nat → R) (hf : ∀ i, R.Le (R.ofQ 0) (f i)) (k J : Nat) :
    R.Le (R.sumR (fun l => if l ≤ k then f (k - l) else R.ofQ 0) J) (R.sumR f k) := by
  iset g := fun l => if l ≤ k then f (k - l) else R.ofQ 0
  have hg : ∀ i, R.Le (R.ofQ 0) (g i) := fun i => by
    show R.Le _ (if i ≤ k then _ else _); split
    · exact hf _
    · exact R.le_refl _
  -- `Σ_{l ≤ k} g = Σ_{m ≤ k} f`
  have hk : R.Eqv (R.sumR g k) (R.sumR f k) := by
    refine R.eqv_trans (R.sumR_rev k g) (R.sumR_congr fun j hj => ?_)
    show R.Eqv (if k - j ≤ k then f (k - (k - j)) else R.ofQ 0) (f j)
    rw [if_pos (Nat.sub_le k j), Nat.sub_sub_self hj]; exact R.eqv_refl _
  rcases Nat.le_total J k with hJ | hJ
  · -- `J ≤ k`: the sum only grows up to `k`
    obtain ⟨d, rfl⟩ : ∃ d, k = J + d := ⟨k - J, by omega⟩
    have mono : ∀ d', R.Le (R.sumR g J) (R.sumR g (J + d')) := by
      intro d'
      induction d' with
      | zero => exact R.le_refl _
      | succ e ih => exact R.le_trans ih (R.le_trans (R.le_of_eqv (RE.eqv [R.sumR g (J + e)] (e1 := .var 0)
          (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA)) (R.add_le_add (R.le_refl _) (hg _)))
    exact R.le_trans (mono d) (R.le_of_eqv hk)
  · obtain ⟨d, rfl⟩ : ∃ d, J = k + d := ⟨J - k, by omega⟩
    refine R.le_of_eqv (R.eqv_trans (sumR_ext0 g k d fun i h1 _ => ?_) hk)
    show R.Eqv (if i ≤ k then _ else _) _
    rw [if_neg (by omega)]; exact R.eqv_refl _

/-- **`Σ_{l ≤ J} f(|k − l|) ≤ 2F₀`** when all partial sums of `f ≥ 0` are `≤ F₀`. -/
theorem dist_sum_le (f : Nat → R) (hf : ∀ i, R.Le (R.ofQ 0) (f i)) {F0 : R} (hF : ∀ n, R.Le (R.sumR f n) F0) (k J : Nat) :
    R.Le (R.sumR (fun l => f (ndist k l)) J) (F0 + F0) := by
  have e : ∀ l, R.Le (f (ndist k l)) ((if l ≤ k then f (k - l) else R.ofQ 0) + (if k < l then f (l - k) else R.ofQ 0)) := by
    intro l
    by_cases h : l ≤ k
    · show R.Le (f (if l ≤ k then k - l else l - k)) _
      rw [if_pos h, if_pos h, if_neg (by omega)]
      exact R.le_of_eqv (RE.eqv [f (k - l)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA)
    · show R.Le (f (if l ≤ k then k - l else l - k)) _
      rw [if_neg h, if_neg h, if_pos (by omega)]
      exact R.le_of_eqv (RE.eqv [f (l - k)] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)
  refine R.le_trans (R.sumR_le fun l _ => e l) (R.le_trans (R.le_of_eqv (R.sumR_add _ _ J)) ?_)
  exact R.add_le_add (R.le_trans (left_half f hf k J) (hF k)) (R.le_trans (right_half f hf k J) (hF _))

end Cx

end TDLean.Constructive
