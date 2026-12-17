/-
  TDLean.Constructive.CxBlkK -- **D28 (Selberg): `|Km|²` on one block**.

  * Near the origin, `‖m‖ ≤ H`: **`Re∫|Km|² ≤ H²Re∫|K|²`** (`Cx.blk_h`).
  * On a block `[P, r]` with `εr/2 ≤ 1` and `|x|‖m(x)‖ ≤ 8`:
    **`Re∫_P^r|Km|² ≤ (64e/P²)·Re∫_P^r e^{−εx/2}|K|²`** (`Cx.blk_x`).
  * Dyadically, `x_j = (N₀ + 1)2^j`, `ε_j = 1/x_j`: **`Re∫_0^{x_{J+1}}|Km|² ≤ H²Re∫_0^{x_0}|K|² + Σ_{j≤J}(64e/x_j²)T_j`**
    whenever `Re∫_0^{S₀}e^{−ε_jx/2}|K|² ≤ T_j` (`Cx.pos_dyad`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIntChain
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem intI_re_cmul (c : R) {f : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hf : UCI f M ω) (h : UCI (fun x => ofR c * f x) M ω')
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Eqv (intI (fun x => ofR c * f x) h ha hb).re (c * (intI f hf ha hb).re) :=
  R.eqv_trans (intI_cmul (ofR c) hf h ha hb).1 (RE.eqv [c, (intI f hf ha hb).re, (intI f hf ha hb).im]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1)) fun _ => by
      simp only [RE.ev]; qeqA)

/-- **`Re∫|Km|² ≤ H²Re∫|K|²`** for `‖m‖ ≤ H`. -/
theorem blk_h {K m : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hK : UCI (fun u => K u * conj (K u)) M ω2) (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {H : R}
    (hm : ∀ u, R.Le (R.ofQ a) u → R.Le u (R.ofQ b) → R.Le (norm (m u)) H) :
    R.Le (intI _ hk ha hb).re (H * H * (intI _ hK ha hb).re) := by
  have hc := uci_cmul (ofR (H * H)) hK
  refine R.le_trans (intI_re_mono' hk hc hM ha hb hab fun u h1 h2 => ?_) (R.le_of_eqv (intI_re_cmul _ hK hc ha hb))
  refine R.le_trans (ksq_le_h (K u) (hm u h1 h2)) (R.le_of_eqv ?_)
  exact RE.eqv [(K u * conj (K u)).re, (K u * conj (K u)).im, H]
    (e1 := .mul (.var 0) (.mul (.var 2) (.var 2)))
    (e2 := .add (.mul (.mul (.var 2) (.var 2)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun _ => by simp only [RE.ev]; qeqA

/-- **`Re∫_P^r|Km|² ≤ (64e/P²)Re∫_P^r e^{−εx/2}|K|²`** for `εr/2 ≤ 1`, `|x|‖m(x)‖ ≤ 8`. -/
theorem blk_x {K m : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (e : Nat)
    (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hK : UCI (fun u => ofR (wv e u) * (K u * conj (K u))) M ω2) (hM : 1 ≤ M) (Pm : Nat) {r : Q}
    (ha : Q.Le (Q.abs (mq (Pm + 1))) (mq M)) (hb : Q.Le (Q.abs r) (mq M)) (hab : Q.Le (mq (Pm + 1)) r)
    (hε : R.Le (R.ofQ (hqe e) * R.ofQ r) (R.ofQ 1))
    (hm : ∀ u, R.Le (R.ofQ (mq (Pm + 1))) u → R.Le u (R.ofQ r) → R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8))) :
    R.Le (intI _ hk ha hb).re (R.ofQ (invSucc (Pm * Pm + 2 * Pm)) * (R.ofQ (mq 64 * mq eN1) * (intI _ hK ha hb).re)) := by
  have hc := uci_cmul (ofR (R.ofQ (mq 64 * mq eN1))) hK
  have hk2 := uci_cmul (ofR (R.ofQ (mq (Pm * Pm + 2 * Pm + 1)))) hk
  refine div_mq _ (R.le_trans (R.le_of_eqv (R.eqv_symm (intI_re_cmul _ hk hk2 ha hb)))
    (R.le_trans (intI_re_mono' hk2 hc hM ha hb hab fun u h1 h2 => ?_) (R.le_of_eqv (intI_re_cmul _ hK hc ha hb))))
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (mq_nn _) h1
  have hεu : R.Le (R.ofQ (hqe e) * u) (R.ofQ 1) := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (hqe_nn e)) h2) hε
  have h1' := ksq_P (K u) (m u) (Pm + 1) h1 (hm u h1 h2)
  have h2' := K_le_wv e hεu (K u)
  have eP : Pm * Pm + 2 * Pm + 1 = (Pm + 1) * (Pm + 1) := by iring
  rw [eP]
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h1' (R.le_trans (R.mul_le_mul_nonneg h2' (mq_nn 64)) (R.le_of_eqv ?_)))
  · exact RE.eqv [R.ofQ (mq ((Pm + 1) * (Pm + 1))), ((K u * m u) * conj (K u * m u)).re, ((K u * m u) * conj (K u * m u)).im]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1)) fun _ => by
        simp only [RE.ev]; qeqA
  · exact RE.eqv [(ofR (wv e u) * (K u * conj (K u))).re, (ofR (wv e u) * (K u * conj (K u))).im]
      (e1 := .mul (.mul (.const (mq eN1)) (.var 0)) (.const (mq 64)))
      (e2 := .add (.mul (.const (mq 64 * mq eN1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun _ => by
        simp only [RE.ev]; qeqA

/-- The dyadic nodes `x_j = (N₀ + 1)2^j = Pmd N₀ j + 1`. -/
abbrev Pmd (N0 j : Nat) : Nat := (N0 + 1) * 2 ^ j - 1

theorem Pmd_succ (N0 j : Nat) : Pmd N0 (j + 1) + 1 = 2 * (Pmd N0 j + 1) := by
  have h1 : 1 ≤ (N0 + 1) * 2 ^ j := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos j)
  have h2 : (N0 + 1) * 2 ^ (j + 1) = 2 * ((N0 + 1) * 2 ^ j) := by rw [Nat.pow_succ]; iring
  unfold Pmd; omega

theorem Pmd_mono (N0 : Nat) {j k : Nat} (h : j ≤ k) : Pmd N0 j ≤ Pmd N0 k := by
  have := Nat.mul_le_mul_left (N0 + 1) (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
  unfold Pmd; omega

theorem Pmd_bd {N0 J S0 M : Nat} (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0M : S0 ≤ M) {j : Nat} (hj : j ≤ J + 1) :
    Pmd N0 j + 1 ≤ M := by
  have := Pmd_mono N0 hj
  omega

theorem hqe_mul_le (P : Nat) : Q.Le (hqe P * mq (2 * (P + 1))) 1 := by
  unfold Q.Le hqe invSucc mq ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
  exact Int.le_of_eq (by iring)

/-- **The positive side, dyadically**: `Re∫_0^{x_{J+1}}|Km|² ≤ H²Re∫_0^{x_0}|K|² + Σ_{j≤J}(64e/x_j²)T_j`,
  where `T_j` bounds `Re∫_0^{S₀}e^{−ε_jx/2}|K|²` with `ε_j = 1/x_j`. -/
theorem pos_dyad {K m : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} {ωw : Nat → Nat → Nat}
    (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hke : ∀ x y, R.Eqv x y → Eqv ((K x * m x) * conj (K x * m x)) ((K y * m y) * conj (K y * m y)))
    (hK0 : UCI (fun u => K u * conj (K u)) M ω2)
    (hKw : ∀ e, UCI (fun u => ofR (wv e u) * (K u * conj (K u))) M (ωw e))
    (hwe : ∀ e x y, R.Eqv x y → Eqv (ofR (wv e x) * (K x * conj (K x))) (ofR (wv e y) * (K y * conj (K y))))
    (hM : 1 ≤ M) (N0 J S0 : Nat) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0M : S0 ≤ M) {H : R}
    (hm0 : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (Pmd N0 0 + 1))) → R.Le (norm (m u)) H)
    (hmx : ∀ u, R.Le (R.ofQ (mq (Pmd N0 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd N0 (J + 1) + 1))) →
      R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8)))
    (T : Nat → R) (hT : ∀ j, j ≤ J → R.Le (intI _ (hKw (Pmd N0 j)) (zero_abs_le M) (mq_abs_le' hS0M)).re (T j)) :
    R.Le (intI _ hk (zero_abs_le M) (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.le_refl _)))).re
      (H * H * (intI _ hK0 (zero_abs_le M) (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.zero_le _)))).re +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * T j)) J) := by
  have hqb : ∀ j, j ≤ J + 1 → Q.Le (Q.abs (mq (Pmd N0 j + 1))) (mq M) := fun j hj => mq_abs_le' (Pmd_bd hS0 hS0M hj)
  have hq : ∀ j, Q.Lt (mq (Pmd N0 j + 1)) (mq (Pmd N0 (j + 1) + 1)) := fun j => mq_lt (by rw [Pmd_succ]; omega)
  have hq0 : Q.Lt 0 (mq (Pmd N0 0 + 1)) := mq_lt (Nat.succ_pos _)
  have hs := intI_split hk hke (zero_abs_le M) (hqb 0 (Nat.zero_le _)) (hqb (J + 1) (Nat.le_refl _)) hq0
    (q_lt_chain (fun j => mq (Pmd N0 j + 1)) hq J)
  have hA := blk_h hk hK0 hM (zero_abs_le M) (hqb 0 (Nat.zero_le _)) (Q.le_of_lt hq0) hm0
  have hC := intI_chain_le hk hke (fun j => mq (Pmd N0 j + 1)) hq
    (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * T j)) J hqb (fun j hj => by
      have hε : R.Le (R.ofQ (hqe (Pmd N0 j)) * R.ofQ (mq (Pmd N0 (j + 1) + 1))) (R.ofQ 1) :=
        R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by rw [Pmd_succ N0 j]; exact hqe_mul_le _))
      have hB := blk_x (Pmd N0 j) hk (hKw (Pmd N0 j)) hM (Pmd N0 j) (hqb j (Nat.le_succ_of_le hj))
        (hqb (j + 1) (Nat.succ_le_succ hj)) (Q.le_of_lt (hq j)) hε (fun u h1 h2 => hmx u (R.le_trans
          (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.succ_le_succ (Pmd_mono N0 (Nat.zero_le j)))))) h1)
          (R.le_trans h2 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.succ_le_succ (Pmd_mono N0 (Nat.succ_le_succ hj))))))))
      have hsub := intI_sub_le (hKw (Pmd N0 j)) (hwe _) hM (zero_abs_le M) (hqb j (Nat.le_succ_of_le hj))
        (hqb (j + 1) (Nat.succ_le_succ hj)) (mq_abs_le' hS0M) (Q.lt_of_lt_of_le hq0 (ofInt_le (Int.ofNat_le.mpr
          (Nat.succ_le_succ (Pmd_mono N0 (Nat.zero_le j)))))) (hq j)
        (mq_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Pmd_mono N0 (Nat.succ_le_succ hj))) hS0))
        (fun y _ _ => re_ofR_sq_nonneg _ (wv_nonneg _ y) (K y))
      exact R.le_trans hB (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.mul_le_mul_left'
        (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))) (R.le_trans hsub (hT j hj)))))
  exact R.le_of_eqv_of_le hs.1 (R.add_le_add hA hC)

end Cx

end TDLean.Constructive
