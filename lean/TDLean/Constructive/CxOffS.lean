/-
  TDLean.Constructive.CxOffS -- **D10 (Selberg): the off-diagonal of one pair of pairs**.

  For fixed mollifier pairs `(a,b)`, `(a′,b′)` the θ-indices `n, n′ ≤ N₁` with `U ≠ V` contribute
  `Σ 1/(|U−V|(U+V)) ≤ Σ_n (1/(n+1))·Σ_{n′} 1/|U − V| ≤ 12(1 + log(N₁+1))²` (`Cx.offd_sum`, from W507's spacing),
  hence **`|Σ_{n,n′ ≤ N₁, U≠V} ∫_{x₁}^{x₂}e^{qx}e^{−zeˣ}| ≤ D²(8+8(x₂−x₁))·12(1+log(N₁+1))²`** (`Cx.offd_block`):
  the truncation `N₁` of the θ-series enters only through `log² N₁`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOffD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem sum_invSucc_Hh : ∀ N : Nat, R.Eqv (R.sumR (fun n => R.ofQ (invSucc n)) N) (Hh (N + 1))
  | 0 => RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 0) (.const (invSucc 0))) fun _ => by
      simp only [RE.ev]; first | decide | (unfold Q.Eqv invSucc; decide) | qeqA
  | N + 1 => R.add_respects (sum_invSucc_Hh N) (R.eqv_refl _)

theorem invSucc_UV_le {n A V : Nat} (hA : 1 ≤ A) :
    R.Le (R.ofQ (invSucc ((n + 1) * A + V - 1))) (R.ofQ (invSucc n)) :=
  R.ofQ_le (invSucc_anti (by have : n + 1 ≤ (n + 1) * A := Nat.le_mul_of_pos_right _ hA; omega))

/-- **`Σ_{n,n′ ≤ N} 1/(|U−V|(U+V)) ≤ 12(1 + log(N+1))²`**, `U = (n+1)A`, `V = (n′+1)B`. -/
theorem offd_sum {A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) (N : Nat) :
    R.Le (R.sumR (fun n => R.sumR (fun n' => wHk ((n + 1) * A) ((n' + 1) * B) *
      R.ofQ (invSucc ((n + 1) * A + (n' + 1) * B - 1))) N) N)
      (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N) * (R.ofQ 1 + R.lnat N))) := by
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N) := R.add_nonneg' (R.ofQ_le (by decide)) (R.lnat_nonneg N)
  have step : ∀ n, R.Le (R.sumR (fun n' => wHk ((n + 1) * A) ((n' + 1) * B) * R.ofQ (invSucc ((n + 1) * A + (n' + 1) * B - 1))) N)
      (R.ofQ (invSucc n) * (R.ofQ (mq 12) * (R.ofQ 1 + R.lnat N))) := fun n =>
    R.le_trans (R.sumR_le (c := fun n' => R.ofQ (invSucc n) * wHk ((n + 1) * A) ((n' + 1) * B)) fun n' _ =>
      R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_nonneg (invSucc_UV_le hA) (wHk_nonneg _ _)))
      (R.le_trans (R.le_of_eqv (R.sumR_smul _ _ N)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg n)) (spacing_sum hB _ N)))
  refine R.le_trans (R.sumR_le (c := fun n => R.ofQ (invSucc n) * (R.ofQ (mq 12) * (R.ofQ 1 + R.lnat N))) fun n _ => step n) ?_
  refine R.le_trans (R.le_of_eqv (sumR_mulR _ _ N)) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (sum_invSucc_Hh N))
    (Hh_succ_le N)) (R.mul_nonneg (mq_nn 12) hL0)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ 1 + R.lnat N] (e1 := .mul (.var 0) (.mul (.const (mq 12)) (.var 0)))
    (e2 := .mul (.const (mq 12)) (.mul (.var 0) (.var 0))) fun _ => by simp only [RE.ev]; qeqA

theorem Uf_eq (n a b' : Nat) : Uf n a b' = (n + 1) * ((a + 1) * (b' + 1)) := by unfold Uf; iring

/-- **The off-diagonal of one pair of pairs**: `|Σ_{U≠V}∫| ≤ D²(8+8(x₂−x₁))·12(1+log(N₁+1))²`. -/
theorem offd_block {q : Q} (hq0 : Q.Le 0 q) (hq1 : Q.Le q 1) {y : R} (hc : R.Le (R.ofQ 0) (R.cos y))
    (hs : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y))) (a b a' b' N1 : Nat) {M : Nat} (hM : 1 ≤ M) {x1 x2 : Q}
    (ha : Q.Le (Q.abs x1) (mq M)) (hb : Q.Le (Q.abs x2) (mq M)) (h0 : Q.Le 0 x1) (h12 : Q.Le x1 x2) {ω : Nat → Nat → Nat → Nat}
    (hU : ∀ n n', UCI (eE (ofR (R.ofQ q)) (-zPr n n' (θab a b) (θab a' b') y)) M (ω n n')) :
    R.Le (norm (dsum (fun n => dsum (fun n' => if Uf n a b' = Uf n' a' b then ofR (R.ofQ 0) else intI _ (hU n n') ha hb) N1) N1))
      (R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (x2 - x1))) *
        (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) := by
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (x2 - x1)))) :=
    R.mul_nonneg (mq_nn _) (R.add_nonneg' (mq_nn 8) (R.mul_nonneg (mq_nn 8) (R.ofQ_le (Q.abs_nonneg _))))
  generalize hCd : R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (x2 - x1))) = C at hC0
  have term : ∀ n n', R.Le (norm (if Uf n a b' = Uf n' a' b then ofR (R.ofQ 0) else intI _ (hU n n') ha hb))
      (C * (wHk ((n + 1) * ((a + 1) * (b' + 1))) ((n' + 1) * ((a' + 1) * (b + 1))) *
        R.ofQ (invSucc ((n + 1) * ((a + 1) * (b' + 1)) + (n' + 1) * ((a' + 1) * (b + 1)) - 1)))) := by
    intro n n'
    rw [← Uf_eq n a b', ← Uf_eq n' a' b]
    by_cases h : Uf n a b' = Uf n' a' b
    · rw [if_pos h]
      exact R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)) (R.mul_nonneg hC0 (R.mul_nonneg (wHk_nonneg _ _)
        (R.ofQ_le (invSucc_nonneg _))))
    · rw [if_neg h]
      refine R.le_trans (offd_pair hq0 hq1 hc hs n a b n' a' b' h hM ha hb h0 h12 (hU n n')) (R.le_of_eqv ?_)
      rw [← hCd]
      generalize wHk (Uf n a b') (Uf n' a' b) * R.ofQ (invSucc (Uf n a b' + Uf n' a' b - 1)) = W
      exact RE.eqv [R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))), W, R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (x2 - x1))]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun _ => by simp only [RE.ev]; qeqA
  refine R.le_trans (norm_dsum_le _ N1) (R.le_trans (R.sumR_le fun n _ => R.le_trans (norm_dsum_le _ N1)
    (R.sumR_le (c := fun n' => C * (wHk ((n + 1) * ((a + 1) * (b' + 1))) ((n' + 1) * ((a' + 1) * (b + 1))) *
        R.ofQ (invSucc ((n + 1) * ((a + 1) * (b' + 1)) + (n' + 1) * ((a' + 1) * (b + 1)) - 1)))) fun n' _ => term n n')) ?_)
  refine R.le_trans (R.sumR_le fun n _ => R.le_of_eqv (R.sumR_smul _ _ N1)) (R.le_trans (R.le_of_eqv (R.sumR_smul _ _ N1))
    (R.mul_le_mul_left' hC0 (offd_sum (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) N1)))

end Cx

end TDLean.Constructive
