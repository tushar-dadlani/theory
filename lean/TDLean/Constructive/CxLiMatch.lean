/-
  TDLean.Constructive.CxLiMatch -- **W1052: Li's coefficients from the Taylor coefficients of `ξ′/ξ` at `s = 1`**
  (move 14, L4 step 2(c), the algebraic match).

  Let `a_j = Cx.xiA j` (`ξ(1+u) = Σ a_j u^j`) and let `e` be any sequence with `Σ_{i≤m} e_i a_{m−i} = (m+1)a_{m+1}`
  (the Taylor coefficients of `ξ′/ξ` at `s = 1`, `ξ′ = (ξ′/ξ)·ξ`). Then

      λ_{n+1} = Σ_{m ≤ n} C(n+1, m+1)·e_m        (`Cx.li_match`).

  The proof is pure algebra on finite sums: the composition `σ(c) = C(z/(1−z))` is written by the recursion
  `σ(c)_{k+1} = Σ_{l≤k} σ(c⁺)_l` (`Cx.mG`, `c⁺_j = c_{j+1}`), which gives the binomial form (`Cx.mG_bin`, so
  `cPhi = σ(xiA)`), the product rule `σ(e ∗ a) = σ(e) ∗ σ(a)` (`Cx.mG_conv`, by strong induction and
  `cumsum (X ∗ Y) = (cumsum X) ∗ Y`), and `Σ_m C(n+1,m+1)e_m = σ(S²e)_{n+2}` with the double shift `S²`. Then
  `Σ_m C(n+1,m+1)e_m` solves the recursion of `λ` and `Cx.li_unique` applies.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiIdent

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The composition with `z/(1−z)` by recursion -/

/-- The shift `c⁺_j = c_{j+1}`. -/
abbrev mSh (c : Nat → R) : Nat → R := fun j => c (j + 1)

/-- The table `l ↦ σ(c)_l` for `l ≤ k`. -/
def mzT : Nat → (Nat → R) → Nat → R
  | 0, c => fun _ => c 0
  | k + 1, c => fun l => if l = 0 then c 0 else liSum (fun i => mzT k (mSh c) i) l

/-- **`σ(c)_k`**, the coefficients of `C(z/(1−z))`. -/
def mG (k : Nat) (c : Nat → R) : R := mzT k c k

theorem mT_cons : ∀ k k' (c : Nat → R) l, l ≤ k → l ≤ k' → mzT k c l = mzT k' c l
  | 0, 0, _, _, _, _ => rfl
  | 0, k' + 1, c, l, h, _ => by
    rw [Nat.le_zero.mp h]
    show c 0 = (if (0 : Nat) = 0 then c 0 else liSum (fun i => mzT k' (mSh c) i) 0); rw [if_pos rfl]
  | k + 1, 0, c, l, _, h => by
    rw [Nat.le_zero.mp h]
    show (if (0 : Nat) = 0 then c 0 else liSum (fun i => mzT k (mSh c) i) 0) = c 0; rw [if_pos rfl]
  | k + 1, k' + 1, c, l, h1, h2 => by
    show (if l = 0 then c 0 else liSum (fun i => mzT k (mSh c) i) l) =
      (if l = 0 then c 0 else liSum (fun i => mzT k' (mSh c) i) l)
    by_cases hl : l = 0
    · rw [if_pos hl, if_pos hl]
    · rw [if_neg hl, if_neg hl]
      exact liSum_congr l fun i hi => mT_cons k k' (mSh c) i (by omega) (by omega)

theorem mG_zero (c : Nat → R) : mG 0 c = c 0 := rfl

theorem mG_succ (k : Nat) (c : Nat → R) : mG (k + 1) c = liSum (fun i => mG i (mSh c)) (k + 1) := by
  show (if k + 1 = 0 then c 0 else liSum (fun i => mzT k (mSh c) i) (k + 1)) = _
  rw [if_neg (by omega)]
  exact liSum_congr (k + 1) fun i hi => mT_cons k i (mSh c) i (by omega) (Nat.le_refl i)

theorem mG_congr : ∀ k, ∀ i, i ≤ k → ∀ (c d : Nat → R), (∀ j, R.Eqv (c j) (d j)) → R.Eqv (mG i c) (mG i d)
  | 0, i, hi, c, d, h => by rw [Nat.le_zero.mp hi]; exact h 0
  | k + 1, i, hi, c, d, h => by
    cases i with
    | zero => exact h 0
    | succ i =>
      rw [mG_succ, mG_succ]
      exact liSum_congrE (i + 1) fun l hl => mG_congr k l (by omega) _ _ fun j => h (j + 1)

theorem mG_congr' (i : Nat) {c d : Nat → R} (h : ∀ j, R.Eqv (c j) (d j)) : R.Eqv (mG i c) (mG i d) :=
  mG_congr i i (Nat.le_refl i) c d h

theorem mG_lin : ∀ k, ∀ i, i ≤ k → ∀ (x : R) (c d : Nat → R),
    R.Eqv (mG i (fun j => x * c j + d j)) (x * mG i c + mG i d)
  | 0, i, hi, x, c, d => by rw [Nat.le_zero.mp hi]; exact R.eqv_refl _
  | k + 1, i, hi, x, c, d => by
    cases i with
    | zero => exact R.eqv_refl _
    | succ i =>
      rw [mG_succ, mG_succ, mG_succ]
      refine R.eqv_trans (liSum_congrE (i + 1) fun l hl => mG_lin k l (by omega) x (mSh c) (mSh d)) ?_
      refine R.eqv_trans (liSum_addE _ _ _) (R.add_respects (liSum_mulE _ _ _) (R.eqv_refl _))

/-! ## The binomial form -/

/-- `B(k, c) = Σ_{j ≤ k} C(k, j) c_{j+1}`. -/
abbrev mzB (k : Nat) (c : Nat → R) : R := liSum (fun j => R.ofQ (mq (bin k j)) * c (j + 1)) (k + 1)

theorem mq_bin_add (k j : Nat) : R.Eqv (R.ofQ (mq (bin (k + 1) (j + 1))))
    (R.ofQ (mq (bin k j)) + R.ofQ (mq (bin k (j + 1)))) := by
  show R.Eqv (R.ofQ (mq (bin k j + bin k (j + 1)))) _
  exact R.eqv_symm (mq_addR _ _)

theorem mB_rec (k : Nat) (c : Nat → R) : R.Eqv (mzB (k + 1) c) (mzB k c + mzB k (mSh c)) := by
  -- B(k+1,c) = c₁ + Σ_{j≤k} (C(k,j) + C(k,j+1)) c_{j+2}
  have e1 := liSum_first (fun j => R.ofQ (mq (bin (k + 1) j)) * c (j + 1)) (k + 1)
  have e2 : R.Eqv (liSum (fun j => R.ofQ (mq (bin (k + 1) (j + 1))) * c (j + 1 + 1)) (k + 1))
      (liSum (fun j => R.ofQ (mq (bin k j)) * c (j + 2)) (k + 1) +
        liSum (fun j => R.ofQ (mq (bin k (j + 1))) * c (j + 2)) (k + 1)) :=
    R.eqv_trans (liSum_congrE (k + 1) fun j _ => R.eqv_trans (R.mul_respects (mq_bin_add k j) (R.eqv_refl _))
      (RE.eqv [R.ofQ (mq (bin k j)), R.ofQ (mq (bin k (j + 1))), c (j + 2)]
        (e1 := .mul (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
        fun v => by qr2)) (liSum_addE _ _ _)
  -- the last term of the second sum vanishes: C(k, k+1) = 0
  have e3 : R.Eqv (liSum (fun j => R.ofQ (mq (bin k (j + 1))) * c (j + 2)) (k + 1))
      (liSum (fun j => R.ofQ (mq (bin k (j + 1))) * c (j + 2)) k) := by
    show R.Eqv (liSum _ k + R.ofQ (mq (bin k (k + 1))) * c (k + 2)) _
    rw [bin_lt k (k + 1) (by omega)]
    exact RE.eqv [liSum (fun j => R.ofQ (mq (bin k (j + 1))) * c (j + 2)) k, c (k + 2)]
      (e1 := .add (.var 0) (.mul (.const (mq 0)) (.var 1))) (e2 := .var 0) fun v => by qr2
  have e4 := liSum_first (fun j => R.ofQ (mq (bin k j)) * c (j + 1)) k
  rw [bin_zero_right] at e1 e4
  refine R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_trans e2 (R.add_respects (R.eqv_refl _) e3))) ?_)
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm e4) (R.eqv_refl _))
  exact RE.eqv [c 1, liSum (fun j => R.ofQ (mq (bin k j)) * c (j + 2)) (k + 1),
      liSum (fun j => R.ofQ (mq (bin k (j + 1))) * c (j + 2)) k]
    (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.add (.var 1) (.var 2)))
    (e2 := .add (.add (.mul (.const (mq 1)) (.var 0)) (.var 2)) (.var 1)) fun v => by qr2

theorem mG_rec (k : Nat) (c : Nat → R) : R.Eqv (mG (k + 2) c) (mG (k + 1) c + mG (k + 1) (mSh c)) := by
  rw [mG_succ (k + 1), mG_succ k]
  exact R.eqv_refl _

/-- **The binomial form** `σ(c)_{k+1} = Σ_{j≤k} C(k,j) c_{j+1}`. -/
theorem mG_bin : ∀ k (c : Nat → R), R.Eqv (mG (k + 1) c) (mzB k c)
  | 0, c => by
    rw [mG_succ]
    exact RE.eqv [c 1] (e1 := .add (.const 0) (.var 0)) (e2 := .add (.const 0) (.mul (.const (mq 1)) (.var 0)))
      fun v => by qr2
  | k + 1, c => R.eqv_trans (mG_rec k c) (R.eqv_trans (R.add_respects (mG_bin k c) (mG_bin k (mSh c)))
      (R.eqv_symm (mB_rec k c)))

/-- **`cPhi = σ(xiA)`.** -/
theorem cPhi_mG : ∀ k, R.Eqv (cPhi k) (mG k xiA)
  | 0 => R.eqv_refl _
  | k + 1 => R.eqv_symm (mG_bin k xiA)

/-! ## The product rule -/

/-- The all-ones sequence. -/
abbrev mOne : Nat → R := fun _ => R.ofQ 1

theorem cumsum_conv (Z : Nat → R) (k : Nat) : R.Eqv (liSum Z (k + 1)) (conv Z mOne k) :=
  liSum_congrE (k + 1) fun i _ => RE.eqv [Z i] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2

/-- `cumsum (X ∗ Y) = (cumsum X) ∗ Y`. -/
theorem conv_cumsum (X Y : Nat → R) (k : Nat) :
    R.Eqv (conv (fun i => liSum X (i + 1)) Y k) (liSum (conv X Y) (k + 1)) := by
  refine R.eqv_trans (conv_congr k (fun i _ => cumsum_conv X i) (fun i _ => R.eqv_refl _)) ?_
  refine R.eqv_trans (conv_assoc X mOne Y k) ?_
  refine R.eqv_trans (conv_congr k (fun i _ => R.eqv_refl _) (fun i _ => conv_comm mOne Y i)) ?_
  exact R.eqv_trans (R.eqv_symm (conv_assoc X Y mOne k)) (R.eqv_symm (cumsum_conv _ k))

/-- `(e ∗ a)_{j+1} = e₀ a_{j+1} + (e⁺ ∗ a)_j`. -/
theorem conv_succ_split (e a : Nat → R) (j : Nat) :
    R.Eqv (conv e a (j + 1)) (e 0 * a (j + 1) + conv (mSh e) a j) := by
  unfold conv
  refine R.eqv_trans (liSum_first _ (j + 1)) (R.add_respects (R.eqv_refl _) (liSum_congrE (j + 1) fun i _ => ?_))
  rw [show j + 1 - (i + 1) = j - i by omega]
  exact R.eqv_refl _

theorem conv_zero_val (X Y : Nat → R) : R.Eqv (conv X Y 0) (X 0 * Y 0) :=
  RE.eqv [X 0 * Y 0] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qr2

/-- **The product rule** `σ(e ∗ a) = σ(e) ∗ σ(a)`. -/
theorem mG_conv : ∀ k, ∀ i, i ≤ k → ∀ (e a : Nat → R),
    R.Eqv (mG i (conv e a)) (conv (fun l => mG l e) (fun l => mG l a) i)
  | 0, i, hi, e, a => by
    rw [Nat.le_zero.mp hi]
    exact R.eqv_trans (conv_zero_val e a) (R.eqv_symm (conv_zero_val _ _))
  | k + 1, i, hi, e, a => by
    cases i with
    | zero => exact R.eqv_trans (conv_zero_val e a) (R.eqv_symm (conv_zero_val _ _))
    | succ i =>
      rw [mG_succ]
      -- termwise: σ((e∗a)⁺)_l = e₀ σ(a⁺)_l + (σ(e⁺) ∗ σ(a))_l
      have t : ∀ l, l < i + 1 → R.Eqv (mG l (mSh (conv e a)))
          (e 0 * mG l (mSh a) + conv (fun m => mG m (mSh e)) (fun m => mG m a) l) := fun l hl =>
        R.eqv_trans (mG_congr' l fun j => conv_succ_split e a j)
          (R.eqv_trans (mG_lin l l (Nat.le_refl l) (e 0) (mSh a) (conv (mSh e) a))
            (R.add_respects (R.eqv_refl _) (mG_conv k l (by omega) (mSh e) a)))
      refine R.eqv_trans (liSum_congrE (i + 1) t) (R.eqv_trans (liSum_addE _ _ _) ?_)
      refine R.eqv_trans (R.add_respects (liSum_mulE _ _ _) (R.eqv_symm (conv_cumsum _ _ i))) ?_
      -- right: (σe ∗ σa)_{i+1} = e₀ σ(a)_{i+1} + Σ_{m ≤ i} σ(e)_{m+1} σ(a)_{i−m}
      refine R.eqv_symm (R.eqv_trans (liSum_first _ (i + 1)) (R.add_respects ?_ (liSum_congrE (i + 1) fun m hm => ?_)))
      · show R.Eqv (e 0 * mG (i + 1 - 0) a) _
        rw [Nat.sub_zero, mG_succ i a]
        exact R.eqv_refl _
      · show R.Eqv (mG (m + 1) e * mG (i + 1 - (m + 1)) a) (liSum (fun l => mG l (mSh e)) (m + 1) * mG (i - m) a)
        rw [mG_succ, show i + 1 - (m + 1) = i - m by omega]
        exact R.eqv_refl _

/-! ## The double shift and the match -/

/-- The double shift `S²e`: `0, 0, e₀, e₁, …`. -/
def mR2 (e : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | 1 => R.ofQ 0
  | j + 2 => e j

theorem conv_R2 (e a : Nat → R) : ∀ j, R.Eqv (conv (mR2 e) a j) (mR2 (conv e a) j)
  | 0 => RE.eqv [a 0] (e1 := .add (.const 0) (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by qr2
  | 1 => RE.eqv [a 0, a 1] (e1 := .add (.add (.const 0) (.mul (.const 0) (.var 1))) (.mul (.const 0) (.var 0)))
      (e2 := .const 0) fun v => by qr2
  | j + 2 => by
    show R.Eqv (liSum (fun i => mR2 e i * a (j + 2 - i)) (j + 2 + 1)) (conv e a j)
    refine R.eqv_trans (liSum_first _ (j + 2)) (R.eqv_trans (R.add_respects (R.eqv_refl _) (liSum_first _ (j + 1))) ?_)
    show R.Eqv (R.ofQ 0 * a (j + 2 - 0) + (R.ofQ 0 * a (j + 2 - (0 + 1)) +
      liSum (fun i => e i * a (j + 2 - (i + 1 + 1))) (j + 1))) (conv e a j)
    have hs : liSum (fun i => e i * a (j + 2 - (i + 1 + 1))) (j + 1) = conv e a j :=
      liSum_congr (j + 1) fun i _ => by rw [show j + 2 - (i + 1 + 1) = j - i by omega]
    rw [hs]
    exact RE.eqv [a (j + 2 - 0), a (j + 2 - (0 + 1)), conv e a j]
      (e1 := .add (.mul (.const 0) (.var 0)) (.add (.mul (.const 0) (.var 1)) (.var 2))) (e2 := .var 2) fun v => by qr2

/-- `Σ_{m ≤ n} C(n+1, m+1) e_m = σ(S²e)_{n+2}`. -/
theorem mG_R2 (e : Nat → R) (n : Nat) :
    R.Eqv (mG (n + 2) (mR2 e)) (liSum (fun m => R.ofQ (mq (bin (n + 1) (m + 1))) * e m) (n + 1)) := by
  refine R.eqv_trans (mG_bin (n + 1) (mR2 e)) (R.eqv_trans (liSum_first _ (n + 1)) ?_)
  show R.Eqv (R.ofQ (mq (bin (n + 1) 0)) * R.ofQ 0 + liSum (fun m => R.ofQ (mq (bin (n + 1) (m + 1))) * e m) (n + 1)) _
  exact RE.eqv [R.ofQ (mq (bin (n + 1) 0)), liSum (fun m => R.ofQ (mq (bin (n + 1) (m + 1))) * e m) (n + 1)]
    (e1 := .add (.mul (.var 0) (.const 0)) (.var 1)) (e2 := .var 1) fun v => by qr2

/-- `(X ∗ Y)_{n+2} = (X(·+2) ∗ Y)_n` when `X₀ = X₁ = 0`. -/
theorem conv_shift2 (X Y : Nat → R) (h0 : R.Eqv (X 0) (R.ofQ 0)) (h1 : R.Eqv (X 1) (R.ofQ 0)) (n : Nat) :
    R.Eqv (conv X Y (n + 2)) (conv (fun i => X (i + 2)) Y n) := by
  unfold conv
  refine R.eqv_trans (liSum_first _ (n + 2)) (R.eqv_trans (R.add_respects (R.eqv_refl _) (liSum_first _ (n + 1))) ?_)
  have hs : liSum (fun i => X (i + 1 + 1) * Y (n + 2 - (i + 1 + 1))) (n + 1) =
      liSum (fun i => X (i + 2) * Y (n - i)) (n + 1) :=
    liSum_congr (n + 1) fun i _ => by rw [show n + 2 - (i + 1 + 1) = n - i by omega]
  show R.Eqv (X 0 * Y (n + 2 - 0) + (X (0 + 1) * Y (n + 2 - (0 + 1)) +
    liSum (fun i => X (i + 1 + 1) * Y (n + 2 - (i + 1 + 1))) (n + 1))) _
  rw [hs]
  refine R.eqv_trans (R.add_respects (R.mul_respects h0 (R.eqv_refl _)) (R.add_respects
    (R.mul_respects h1 (R.eqv_refl _)) (R.eqv_refl _))) ?_
  exact RE.eqv [Y (n + 2 - 0), Y (n + 2 - (0 + 1)), liSum (fun i => X (i + 2) * Y (n - i)) (n + 1)]
    (e1 := .add (.mul (.const 0) (.var 0)) (.add (.mul (.const 0) (.var 1)) (.var 2))) (e2 := .var 2) fun v => by qr2

/-- `(m+1)·C(n+1, m+1) = (n+1)·C(n, m)`. -/
theorem bin_absorb : ∀ n m, (m + 1) * bin (n + 1) (m + 1) = (n + 1) * bin n m
  | 0, 0 => rfl
  | 0, m + 1 => by
    show (m + 1 + 1) * (bin 0 (m + 1) + bin 0 (m + 1 + 1)) = 1 * bin 0 (m + 1)
    rw [bin_lt 0 (m + 1) (by omega), bin_lt 0 (m + 2) (by omega), Nat.add_zero, Nat.mul_zero, Nat.mul_zero]
  | n + 1, 0 => by
    have h : 1 * bin (n + 1) 1 = (n + 1) * 1 := by
      have h' := bin_absorb n 0; rw [bin_zero_right] at h'; exact h'
    show 1 * (bin (n + 1) 0 + bin (n + 1) 1) = (n + 1 + 1) * bin (n + 1) 0
    rw [bin_zero_right]; omega
  | n + 1, m + 1 => by
    have h1 := bin_absorb n (m + 1)
    have h2 := bin_absorb n m
    have hA : bin (n + 1) (m + 1) = bin n m + bin n (m + 1) := rfl
    show (m + 1 + 1) * (bin (n + 1) (m + 1) + bin (n + 1) (m + 1 + 1)) = (n + 1 + 1) * bin (n + 1) (m + 1)
    generalize bin (n + 1) (m + 1 + 1) = B at h1 ⊢
    generalize bin (n + 1) (m + 1) = A at h2 hA ⊢
    generalize bin n m = C' at h2 hA
    generalize bin n (m + 1) = D at h1 hA
    subst hA
    calc (m + 1 + 1) * (C' + D + B) = ((m + 1) * (C' + D) + (C' + D)) + (m + 1 + 1) * B := by iring
      _ = ((n + 1) * C' + (C' + D)) + (n + 1) * D := by rw [h2, h1]
      _ = (n + 1 + 1) * (C' + D) := by iring

theorem mq_absorb (n m : Nat) : Q.Eqv (mq (bin (n + 1) (m + 1)) * mq (m + 1)) (mq (n + 1) * mq (bin n m)) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]
  have h := bin_absorb n m
  have h2 : ((m : Int) + 1) * (bin (n + 1) (m + 1) : Int) = ((n : Int) + 1) * (bin n m : Int) := by exact_mod_cast h
  push_cast; rw [Int.mul_one, Int.mul_one, Int.mul_comm]; exact h2

/-- `Σ_m C(n+1,m+1)(m+1)a_{m+1} = (n+1)·c_{n+1}`. -/
theorem match_deriv (n : Nat) :
    R.Eqv (liSum (fun m => R.ofQ (mq (bin (n + 1) (m + 1))) * (R.ofQ (mq (m + 1)) * xiA (m + 1))) (n + 1))
      (R.ofQ (mq (n + 1)) * cPhi (n + 1)) := by
  refine R.eqv_trans (liSum_congrE (n + 1) fun m _ => ?_) (liSum_mulE _ _ _)
  have e : R.Eqv (R.ofQ (mq (bin (n + 1) (m + 1))) * R.ofQ (mq (m + 1))) (R.ofQ (mq (n + 1)) * R.ofQ (mq (bin n m))) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_trans (R.ofQ_eqv (mq_absorb n m)) (ofQ_mul2 _ _))
  refine R.eqv_trans (RE.eqv [R.ofQ (mq (bin (n + 1) (m + 1))), R.ofQ (mq (m + 1)), xiA (m + 1)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qr2) ?_
  refine R.eqv_trans (R.mul_respects e (R.eqv_refl _)) ?_
  exact RE.eqv [R.ofQ (mq (n + 1)), R.ofQ (mq (bin n m)), xiA (m + 1)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qr2

/-- **Li's coefficients from the Taylor coefficients of `ξ′/ξ` at `s = 1`**: if
  `Σ_{i≤m} e_i a_{m−i} = (m+1)a_{m+1}` for all `m` (`a = Cx.xiA`), then `λ_{n+1} = Σ_{m≤n} C(n+1, m+1) e_m`. -/
theorem li_match (e : Nat → R) (he : ∀ m, R.Eqv (conv e xiA m) (R.ofQ (mq (m + 1)) * xiA (m + 1))) (n : Nat) :
    R.Eqv (liSum (fun m => R.ofQ (mq (bin (n + 1) (m + 1))) * e m) (n + 1)) (liL (n + 1)) := by
  refine li_unique (g := fun n => liSum (fun m => R.ofQ (mq (bin (n + 1) (m + 1))) * e m) (n + 1)) (fun n => ?_) n
  have h0 : R.Eqv (mG 0 (mR2 e)) (R.ofQ 0) := R.eqv_refl _
  have h1 : R.Eqv (mG 1 (mR2 e)) (R.ofQ 0) := by
    rw [mG_succ]
    exact RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide
  refine R.eqv_trans (conv_congr n (fun i _ => R.eqv_symm (mG_R2 e i)) (fun i _ => cPhi_mG i)) ?_
  refine R.eqv_trans (R.eqv_symm (conv_shift2 (fun l => mG l (mR2 e)) (fun l => mG l xiA) h0 h1 n)) ?_
  refine R.eqv_trans (R.eqv_symm (mG_conv (n + 2) (n + 2) (Nat.le_refl _) (mR2 e) xiA)) ?_
  refine R.eqv_trans (mG_congr' (n + 2) (conv_R2 e xiA)) ?_
  have hD : ∀ j, R.Eqv (mR2 (conv e xiA) j) (mR2 (fun m => R.ofQ (mq (m + 1)) * xiA (m + 1)) j) := fun j => by
    match j with
    | 0 => exact R.eqv_refl _
    | 1 => exact R.eqv_refl _
    | j + 2 => exact he j
  refine R.eqv_trans (mG_congr' (n + 2) hD) (R.eqv_trans (mG_R2 _ n) (match_deriv n))

end Cx

end TDLean.Constructive
