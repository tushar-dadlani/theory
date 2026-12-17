/-
  TDLean.Constructive.CxBSDTh1 -- **BSD-5: Fubini for dominated double series** (theta transformation
  of the CM form of `y² = x³ − x`, step 1).

  UNCONDITIONAL, generic. For a double sequence `t i j` with product domination
  `‖t i j‖ ≤ (K_A (i+1)^{−1−δ_A}) (K_B (j+1)^{−1−δ_B})`:
  * `Cx.bth_half`: the row sums `Σ_{i ≤ N} Σ_j t i j` are within `C (N+1)^{−δ_B}` of the square sums;
  * **`Cx.fubiniD`**: `Σ_i Σ_j t i j = Σ_j Σ_i t i j` (any dominations of the rows, columns and outer sums).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM4
import TDLean.Constructive.CxLineSeries
import TDLean.Constructive.CxRegroup
import TDLean.Constructive.CxPsiSeries
import TDLean.Constructive.CxFubini
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `(n+1)^{−1−δ}`, `δ = 1/(j+1)`. -/
abbrev bRp (j n : Nat) : R := R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n

/-- **Row sums against square sums**: `‖Σ_{i≤N} Σ_j t i j − Σ_{i≤N} Σ_{j≤N} t i j‖ ≤ C (N+1)^{−δ_B}`. -/
theorem bth_half {t : Nat → Nat → Cx} {KA jA KB jB Kr : Nat}
    (ht : ∀ i j, R.Le (norm (t i j)) ((R.ofQ (mq KA) * bRp jA i) * (R.ofQ (mq KB) * bRp jB j)))
    (hrow : ∀ i, DBound (t i) Kr jB) (N : Nat) :
    R.Le (norm (dsum (fun i => dLim (t i) (hrow i)) N + -dsum (fun i => dsum (t i) N) N))
      (R.ofQ (mq (KA * KB * (jA + 2) * (jB + 1))) * R.rpowNeg (R.ofQ (invSucc jB)) N) := by
  have hρ := R.rpow_nonneg (R.ofQ (invSucc jB)) N
  generalize hρd : R.rpowNeg (R.ofQ (invSucc jB)) N = ρ at hρ
  have hT0 : R.Le (R.ofQ 0) (R.ofQ (mq KA) * R.ofQ (mq KB) * (R.ofQ (mq (jB + 1)) * ρ)) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hρ)
  have term : ∀ i, R.Le (norm (dLim (t i) (hrow i) + -dsum (t i) N))
      ((R.ofQ (mq KA) * R.ofQ (mq KB) * (R.ofQ (mq (jB + 1)) * ρ)) * bRp jA i) := by
    intro i
    have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq KA) * bRp jA i * R.ofQ (mq KB)) :=
      R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _))
    have tl := dLim_tail_real (hrow i) hc0 (fun m => R.le_trans (ht i m) (R.le_of_eqv
      (RE.eqv [bRp jA i, bRp jB m]
        (e1 := .mul (.mul (.const (mq KA)) (.var 0)) (.mul (.const (mq KB)) (.var 1)))
        (e2 := .mul (.mul (.mul (.const (mq KA)) (.var 0)) (.const (mq KB))) (.var 1)) fun v => by qring))) N
    rw [hρd] at tl
    exact R.le_trans tl (R.le_of_eqv (RE.eqv [bRp jA i, ρ]
      (e1 := .mul (.mul (.mul (.const (mq KA)) (.var 0)) (.const (mq KB))) (.mul (.const (mq (jB + 1))) (.var 1)))
      (e2 := .mul (.mul (.mul (.const (mq KA)) (.const (mq KB))) (.mul (.const (mq (jB + 1))) (.var 1))) (.var 0))
      fun v => by qring))
  refine R.le_of_eqv_of_le (norm_respects (dsum_sub' _ _ N)) (R.le_trans (dsum_le_real' hT0 term N)
    (R.le_of_eqv (RE.eqv [ρ]
      (e1 := .mul (.mul (.mul (.const (mq KA)) (.const (mq KB))) (.mul (.const (mq (jB + 1))) (.var 0)))
        (.const (mq (jA + 2))))
      (e2 := .mul (.const (mq (KA * KB * (jA + 2) * (jB + 1)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

theorem bth_alg (A S S' C Y : Cx) (h : Eqv S' S) :
    Eqv (A + -Y) ((A + -S) + (-(C + -S') + (C + -Y))) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (neg_respects (add_respects (eqv_refl _)
    (neg_respects (eqv_symm h)))) (eqv_refl _)))
  exact CE.eqv [A, S, C, Y] (e1 := .add (.var 0) (.neg (.var 3)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.neg (.add (.var 2) (.neg (.var 1))))
      (.add (.var 2) (.neg (.var 3))))) (fun v => by cering) (fun v => by cering)

theorem bth_q (k : Nat) :
    Q.Le (invSucc (2 * k + 1) + (invSucc (2 * k + 1) + (invSucc (2 * k + 1) + invSucc (2 * k + 1))))
      (invSucc k + invSucc k) :=
  Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring)

/-- **Fubini for dominated double series**: `Σ_i Σ_j t i j = Σ_j Σ_i t i j`. -/
theorem fubiniD {t : Nat → Nat → Cx} {KA jA KB jB Kr Kc K1 j1 K2 j2 : Nat}
    (ht : ∀ i j, R.Le (norm (t i j)) ((R.ofQ (mq KA) * bRp jA i) * (R.ofQ (mq KB) * bRp jB j)))
    (hrow : ∀ i, DBound (t i) Kr jB) (hcol : ∀ j, DBound (fun i => t i j) Kc jA)
    (hR : DBound (fun i => dLim (t i) (hrow i)) K1 j1)
    (hC : DBound (fun j => dLim (fun i => t i j) (hcol j)) K2 j2) :
    Eqv (dLim _ hR) (dLim _ hC) := by
  refine dLim_eqv_of' hR fun k => ?_
  refine ⟨dμ K1 j1 k + dμ K2 j2 (2 * k + 1) + dμ (KA * KB * (jA + 2)) jB (2 * k + 1) +
    dμ (KB * KA * (jB + 2)) jA (2 * k + 1), by omega, ?_⟩
  generalize hN : dμ K1 j1 k + dμ K2 j2 (2 * k + 1) + dμ (KA * KB * (jA + 2)) jB (2 * k + 1) +
    dμ (KB * KA * (jB + 2)) jA (2 * k + 1) = N
  have b1 := R.le_trans (bth_half ht hrow N) (derr (K := KA * KB * (jA + 2)) (j := jB) (k := 2 * k + 1) (by omega))
  have ht' : ∀ j i, R.Le (norm (t i j)) ((R.ofQ (mq KB) * bRp jB j) * (R.ofQ (mq KA) * bRp jA i)) :=
    fun j i => R.le_trans (ht i j) (R.le_of_eqv (R.mul_comm _ _))
  have b2 := R.le_trans (bth_half (t := fun j i => t i j) ht' hcol N)
    (derr (K := KB * KA * (jB + 2)) (j := jA) (k := 2 * k + 1) (by omega))
  have b3 := dLim_spec hC (2 * k + 1) N (by omega)
  refine R.le_of_eqv_of_le (norm_respects (bth_alg _ _ _ _ _ (eqv_symm (dsum_swap t N N))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add b1 (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) b2) b3))) ?_))
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1))) (.add (.const (invSucc (2 * k + 1)))
      (.const (invSucc (2 * k + 1) + invSucc (2 * k + 1)))))
    (e2 := .const (invSucc (2 * k + 1) + (invSucc (2 * k + 1) + (invSucc (2 * k + 1) + invSucc (2 * k + 1)))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den]) (R.ofQ_le (bth_q k))

end Cx

end TDLean.Constructive
