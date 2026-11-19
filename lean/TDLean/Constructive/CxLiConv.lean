/-
  TDLean.Constructive.CxLiConv -- **W1038: finite sums and the Cauchy product** (move 14, L2).

  Tools for the a-posteriori certificate of Li's recursion: congruence, linearity and bounds for `Cx.liSum`
  (`Σ_{i<n}` in `R`), sums of rationals (`Cx.qSum`), the truncated Cauchy product
  `Cx.conv a b m = Σ_{i ≤ m} aᵢ b_{m−i}`, the triangular reindexing `Σᵢ Σ_{j ≤ m−i} = Σ_k Σ_{i ≤ k}`
  (`Cx.li_tri_swap`) and **associativity** `(a ∗ b) ∗ c = a ∗ (b ∗ c)` (`Cx.conv_assoc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiDef

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finite sums in `R` -/

theorem liSum_congrE {f g : Nat → R} : ∀ n, (∀ i, i < n → R.Eqv (f i) (g i)) → R.Eqv (liSum f n) (liSum g n)
  | 0, _ => R.eqv_refl _
  | n + 1, h => R.add_respects (liSum_congrE n fun i hi => h i (by omega)) (h n (by omega))

theorem liSum_addE (f g : Nat → R) : ∀ n, R.Eqv (liSum (fun i => f i + g i) n) (liSum f n + liSum g n)
  | 0 => RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2
  | n + 1 => by
    refine R.eqv_trans (R.add_respects (liSum_addE f g n) (R.eqv_refl _)) ?_
    exact RE.eqv [liSum f n, liSum g n, f n, g n] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qr2

theorem liSum_negE (f : Nat → R) : ∀ n, R.Eqv (liSum (fun i => -f i) n) (-liSum f n)
  | 0 => RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2
  | n + 1 => by
    refine R.eqv_trans (R.add_respects (liSum_negE f n) (R.eqv_refl _)) ?_
    exact RE.eqv [liSum f n, f n] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
      (e2 := .neg (.add (.var 0) (.var 1))) fun v => by qr2

theorem liSum_mulE (c : R) (f : Nat → R) : ∀ n, R.Eqv (liSum (fun i => c * f i) n) (c * liSum f n)
  | 0 => RE.eqv [c] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) fun v => by qr2
  | n + 1 => by
    refine R.eqv_trans (R.add_respects (liSum_mulE c f n) (R.eqv_refl _)) ?_
    exact RE.eqv [c, liSum f n, f n] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qr2

theorem liSum_mulR (c : R) (f : Nat → R) : ∀ n, R.Eqv (liSum (fun i => f i * c) n) (liSum f n * c)
  | 0 => RE.eqv [c] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0)) fun v => by qr2
  | n + 1 => by
    refine R.eqv_trans (R.add_respects (liSum_mulR c f n) (R.eqv_refl _)) ?_
    exact RE.eqv [c, liSum f n, f n] (e1 := .add (.mul (.var 1) (.var 0)) (.mul (.var 2) (.var 0)))
      (e2 := .mul (.add (.var 1) (.var 2)) (.var 0)) fun v => by qr2

/-- `Σ_{i<n}` in `Q`. -/
def qSum (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => qSum f n + f n

theorem qSum_ofQ (f : Nat → Q) : ∀ n, R.Eqv (R.ofQ (qSum f n)) (liSum (fun i => R.ofQ (f i)) n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.ofQ_eqv (Q.eqv_refl _)) (R.eqv_trans (RE.eqv [] (e1 := .const (qSum f n + f n))
      (e2 := .add (.const (qSum f n)) (.const (f n))) fun _ => Q.eqv_refl _)
      (R.add_respects (qSum_ofQ f n) (R.eqv_refl _)))

/-- **`|Σ fᵢ| ≤ Σ bᵢ`** from `|fᵢ| ≤ bᵢ`. -/
theorem liSum_abs_le {f : Nat → R} {b : Nat → Q} : ∀ n, (∀ i, i < n → R.Le (R.abs (f i)) (R.ofQ (b i))) →
    R.Le (R.abs (liSum f n)) (R.ofQ (qSum b n))
  | 0, _ => R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.le_refl _)) (R.eqv_refl _))
  | n + 1, h => R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (liSum_abs_le n fun i hi => h i (by omega))
      (h n (by omega))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qSum b n)) (.const (b n)))
        (e2 := .const (qSum b n + b n)) fun _ => Q.eqv_refl _)))

theorem liSum_first (f : Nat → R) : ∀ n, R.Eqv (liSum f (n + 1)) (f 0 + liSum (fun i => f (i + 1)) n)
  | 0 => RE.eqv [f 0] (e1 := .add (.const 0) (.var 0)) (e2 := .add (.var 0) (.const 0)) fun v => by qr2
  | n + 1 => by
    show R.Eqv (liSum f (n + 1) + f (n + 1)) (f 0 + (liSum (fun i => f (i + 1)) n + f (n + 1)))
    refine R.eqv_trans (R.add_respects (liSum_first f n) (R.eqv_refl _)) ?_
    exact RE.eqv [f 0, liSum (fun i => f (i + 1)) n, f (n + 1)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qr2

/-! ## The truncated Cauchy product -/

/-- **`(a ∗ b)_m = Σ_{i ≤ m} aᵢ b_{m−i}`.** -/
def conv (a b : Nat → R) (m : Nat) : R := liSum (fun i => a i * b (m - i)) (m + 1)

/-- **Triangular reindexing**: `Σ_{i ≤ m} Σ_{j ≤ m−i} F i j = Σ_{k ≤ m} Σ_{i ≤ k} F i (k − i)`. -/
theorem li_tri_swap (F : Nat → Nat → R) : ∀ m,
    R.Eqv (liSum (fun i => liSum (F i) (m + 1 - i)) (m + 1)) (liSum (fun k => liSum (fun i => F i (k - i)) (k + 1)) (m + 1))
  | 0 => R.eqv_refl _
  | m + 1 => by
    have h1 : ∀ i, i < m + 1 → liSum (F i) (m + 1 + 1 - i) = liSum (F i) (m + 1 - i) + F i (m + 1 - i) := by
      intro i hi; rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega]; rfl
    have hL : liSum (fun i => liSum (F i) (m + 1 + 1 - i)) (m + 1 + 1) =
        liSum (fun i => liSum (F i) (m + 1 - i) + F i (m + 1 - i)) (m + 1) + liSum (F (m + 1)) (m + 1 + 1 - (m + 1)) := by
      show liSum (fun i => liSum (F i) (m + 1 + 1 - i)) (m + 1) + liSum (F (m + 1)) (m + 1 + 1 - (m + 1)) = _
      rw [liSum_congr (m + 1) h1]
    have h2 : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hL, h2]
    have ih := li_tri_swap F m
    show R.Eqv _ (liSum (fun k => liSum (fun i => F i (k - i)) (k + 1)) (m + 1) +
      (liSum (fun i => F i (m + 1 - i)) (m + 1) + F (m + 1) (m + 1 - (m + 1))))
    rw [Nat.sub_self]
    refine R.eqv_trans (R.add_respects (liSum_addE _ _ _) (R.eqv_refl _)) ?_
    show R.Eqv (liSum (fun i => liSum (F i) (m + 1 - i)) (m + 1) + liSum (fun i => F i (m + 1 - i)) (m + 1) +
      (R.ofQ 0 + F (m + 1) 0)) _
    refine R.eqv_trans (R.add_respects (R.add_respects ih (R.eqv_refl _)) (R.eqv_refl _)) ?_
    exact RE.eqv [liSum (fun k => liSum (fun i => F i (k - i)) (k + 1)) (m + 1), liSum (fun i => F i (m + 1 - i)) (m + 1),
      F (m + 1) 0] (e1 := .add (.add (.var 0) (.var 1)) (.add (.const 0) (.var 2)))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qr2

/-- **Associativity of the truncated Cauchy product.** -/
theorem conv_assoc (a b c : Nat → R) (m : Nat) : R.Eqv (conv (conv a b) c m) (conv a (conv b c) m) := by
  unfold conv
  -- left: Σ_k (Σ_{i ≤ k} aᵢ b_{k−i}) c_{m−k} = Σ_k Σ_{i ≤ k} aᵢ b_{k−i} c_{m−k}
  have eL : R.Eqv (liSum (fun k => liSum (fun i => a i * b (k - i)) (k + 1) * c (m - k)) (m + 1))
      (liSum (fun k => liSum (fun i => a i * b (k - i) * c (m - i - (k - i))) (k + 1)) (m + 1)) :=
    liSum_congrE (m + 1) fun k hk => R.eqv_trans (R.eqv_symm (liSum_mulR _ _ _)) (liSum_congrE (k + 1) fun i hi => by
      rw [show m - i - (k - i) = m - k by omega]; exact R.eqv_refl _)
  -- right: Σ_i aᵢ Σ_{j ≤ m−i} b_j c_{m−i−j} = Σ_i Σ_{j < m+1−i} aᵢ b_j c_{m−i−j}
  have eR : R.Eqv (liSum (fun i => a i * liSum (fun j => b j * c (m - i - j)) (m - i + 1)) (m + 1))
      (liSum (fun i => liSum (fun j => a i * b j * c (m - i - j)) (m + 1 - i)) (m + 1)) :=
    liSum_congrE (m + 1) fun i hi => by
      rw [show m - i + 1 = m + 1 - i by omega]
      refine R.eqv_trans (R.eqv_symm (liSum_mulE _ _ _)) (liSum_congrE _ fun j _ => ?_)
      exact RE.eqv [a i, b j, c (m - i - j)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qr2
  exact R.eqv_trans eL (R.eqv_trans (R.eqv_symm (li_tri_swap (fun i j => a i * b j * c (m - i - j)) m)) (R.eqv_symm eR))

theorem conv_congr {a a' b b' : Nat → R} (m : Nat) (ha : ∀ i, i ≤ m → R.Eqv (a i) (a' i))
    (hb : ∀ i, i ≤ m → R.Eqv (b i) (b' i)) : R.Eqv (conv a b m) (conv a' b' m) :=
  liSum_congrE (m + 1) fun i hi => R.mul_respects (ha i (by omega)) (hb (m - i) (by omega))

/-- The last term of a product: `(a ∗ b)_m = Σ_{i<m} aᵢ b_{m−i} + a_m b₀`. -/
theorem conv_last (a b : Nat → R) (m : Nat) :
    conv a b m = liSum (fun i => a i * b (m - i)) m + a m * b (m - m) := rfl

end Cx

end TDLean.Constructive
