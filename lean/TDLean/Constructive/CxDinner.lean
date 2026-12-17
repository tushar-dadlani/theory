/-
  TDLean.Constructive.CxDinner -- **Fx6 (Selberg): the region near the origin, with Selberg's saving**.

  `Cx.pos_dyad` bounded `∫_0^{x₀}|Km|²` by `H²∫_0^{x₀}|K|²`, but Lemma 16 needs `x₀ ≥ 2/η ≫ 1/h`, and then the factor
  `h²x₀` loses the saving. Here the inner region is an abstract bound (`Cx.pos_dyad_g`), proved separately from a block
  `[0, x₁]` with `|m| ≤ H` and unweighted dyadic blocks `[x_j, x_{j+1}]` with `|x|·|m| ≤ 8`, on which
  **`∫|Km|² ≤ (64/x_j²)∫|K|²`** (`Cx.blk_x0`, `Cx.inner_dyad`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHbox
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Re∫_P^r|Km|² ≤ (64/P²)Re∫_P^r|K|²`** when `|x|‖m(x)‖ ≤ 8`. -/
theorem blk_x0 {K m : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat}
    (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hK : UCI (fun u => K u * conj (K u)) M ω2) (hM : 1 ≤ M) (Pm : Nat) {r : Q}
    (ha : Q.Le (Q.abs (mq (Pm + 1))) (mq M)) (hb : Q.Le (Q.abs r) (mq M)) (hab : Q.Le (mq (Pm + 1)) r)
    (hm : ∀ u, R.Le (R.ofQ (mq (Pm + 1))) u → R.Le u (R.ofQ r) → R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8))) :
    R.Le (intI _ hk ha hb).re (R.ofQ (invSucc (Pm * Pm + 2 * Pm)) * (R.ofQ (mq 64) * (intI _ hK ha hb).re)) := by
  have hc := uci_cmul (ofR (R.ofQ (mq 64))) hK
  have hk2 := uci_cmul (ofR (R.ofQ (mq (Pm * Pm + 2 * Pm + 1)))) hk
  refine div_mq _ (R.le_trans (R.le_of_eqv (R.eqv_symm (intI_re_cmul _ hk hk2 ha hb)))
    (R.le_trans (intI_re_mono' hk2 hc hM ha hb hab fun u h1 h2 => ?_) (R.le_of_eqv (intI_re_cmul _ hK hc ha hb))))
  have h1' := ksq_P (K u) (m u) (Pm + 1) h1 (hm u h1 h2)
  have eP : Pm * Pm + 2 * Pm + 1 = (Pm + 1) * (Pm + 1) := by iring
  rw [eP]
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h1' (R.le_of_eqv ?_))
  · exact RE.eqv [R.ofQ (mq ((Pm + 1) * (Pm + 1))), ((K u * m u) * conj (K u * m u)).re, ((K u * m u) * conj (K u * m u)).im]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1)) fun _ => by
        simp only [RE.ev]; qeqA
  · exact RE.eqv [(K u * conj (K u)).re, (K u * conj (K u)).im]
      (e1 := .mul (.var 0) (.const (mq 64)))
      (e2 := .add (.mul (.const (mq 64)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun _ => by
        simp only [RE.ev]; qeqA

theorem pos_dyad_g {K m : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} {ωw : Nat → Nat → Nat}
    (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hke : ∀ x y, R.Eqv x y → Eqv ((K x * m x) * conj (K x * m x)) ((K y * m y) * conj (K y * m y)))
    (hK0 : UCI (fun u => K u * conj (K u)) M ω2)
    (hKw : ∀ e, UCI (fun u => ofR (wv e u) * (K u * conj (K u))) M (ωw e))
    (hwe : ∀ e x y, R.Eqv x y → Eqv (ofR (wv e x) * (K x * conj (K x))) (ofR (wv e y) * (K y * conj (K y))))
    (hM : 1 ≤ M) (N0 J S0 : Nat) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0M : S0 ≤ M) {H : R}
    (hIn : R.Le (intI _ hk (zero_abs_le M) (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.zero_le _)))).re H)
    (hmx : ∀ u, R.Le (R.ofQ (mq (Pmd N0 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd N0 (J + 1) + 1))) →
      R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8)))
    (T : Nat → R) (hT : ∀ j, j ≤ J → R.Le (intI _ (hKw (Pmd N0 j)) (zero_abs_le M) (mq_abs_le' hS0M)).re (T j)) :
    R.Le (intI _ hk (zero_abs_le M) (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.le_refl _)))).re
      (H +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * T j)) J) := by
  have hqb : ∀ j, j ≤ J + 1 → Q.Le (Q.abs (mq (Pmd N0 j + 1))) (mq M) := fun j hj => mq_abs_le' (Pmd_bd hS0 hS0M hj)
  have hq : ∀ j, Q.Lt (mq (Pmd N0 j + 1)) (mq (Pmd N0 (j + 1) + 1)) := fun j => mq_lt (by rw [Pmd_succ]; omega)
  have hq0 : Q.Lt 0 (mq (Pmd N0 0 + 1)) := mq_lt (Nat.succ_pos _)
  have hs := intI_split hk hke (zero_abs_le M) (hqb 0 (Nat.zero_le _)) (hqb (J + 1) (Nat.le_refl _)) hq0
    (q_lt_chain (fun j => mq (Pmd N0 j + 1)) hq J)
  have hA := hIn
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

/-- **The inner region with Selberg's saving**: `∫_0^{x_{J+1}}|Km|² ≤ H²∫_0^{x_0}|K|² + Σ_j (64/x_j²)·T_j`, where
  `T_j` bounds `∫_{x_j}^{x_{j+1}}|K|²`, `x_j = (n₁+1)2^j`. -/
theorem inner_dyad {K m : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat}
    (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hke : ∀ x y, R.Eqv x y → Eqv ((K x * m x) * conj (K x * m x)) ((K y * m y) * conj (K y * m y)))
    (hK0 : UCI (fun u => K u * conj (K u)) M ω2) (hM : 1 ≤ M) (n1 J : Nat)
    (hqb : ∀ j, j ≤ J + 1 → Q.Le (Q.abs (mq (Pmd n1 j + 1))) (mq M)) {H : R}
    (hm0 : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (Pmd n1 0 + 1))) → R.Le (norm (m u)) H)
    (hmx : ∀ u, R.Le (R.ofQ (mq (Pmd n1 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd n1 (J + 1) + 1))) →
      R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8)))
    (T : Nat → R) (hT : ∀ j (hj : j ≤ J), R.Le (intI _ hK0 (hqb j (Nat.le_succ_of_le hj)) (hqb (j + 1) (Nat.succ_le_succ hj))).re (T j)) :
    R.Le (intI _ hk (zero_abs_le M) (hqb (J + 1) (Nat.le_refl _))).re
      (H * H * (intI _ hK0 (zero_abs_le M) (hqb 0 (Nat.zero_le _))).re +
        R.sumR (fun j => R.ofQ (invSucc (Pmd n1 j * Pmd n1 j + 2 * Pmd n1 j)) * (R.ofQ (mq 64) * T j)) J) := by
  have hq : ∀ j, Q.Lt (mq (Pmd n1 j + 1)) (mq (Pmd n1 (j + 1) + 1)) := fun j => mq_lt (by rw [Pmd_succ]; omega)
  have hq0 : Q.Lt 0 (mq (Pmd n1 0 + 1)) := mq_lt (Nat.succ_pos _)
  have hs := intI_split hk hke (zero_abs_le M) (hqb 0 (Nat.zero_le _)) (hqb (J + 1) (Nat.le_refl _)) hq0
    (q_lt_chain (fun j => mq (Pmd n1 j + 1)) hq J)
  have hA := blk_h hk hK0 hM (zero_abs_le M) (hqb 0 (Nat.zero_le _)) (Q.le_of_lt hq0) hm0
  have hC := intI_chain_le hk hke (fun j => mq (Pmd n1 j + 1)) hq
    (fun j => R.ofQ (invSucc (Pmd n1 j * Pmd n1 j + 2 * Pmd n1 j)) * (R.ofQ (mq 64) * T j)) J hqb (fun j hj => by
      have hB := blk_x0 hk hK0 hM (Pmd n1 j) (hqb j (Nat.le_succ_of_le hj)) (hqb (j + 1) (Nat.succ_le_succ hj)) (Q.le_of_lt (hq j))
        (fun u h1 h2 => hmx u (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.succ_le_succ (Pmd_mono n1 (Nat.zero_le j)))))) h1)
          (R.le_trans h2 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.succ_le_succ (Pmd_mono n1 (Nat.succ_le_succ hj))))))))
      exact R.le_trans hB (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hT j hj))))
  exact R.le_of_eqv_of_le hs.1 (R.add_le_add hA hC)

end Cx

end TDLean.Constructive
