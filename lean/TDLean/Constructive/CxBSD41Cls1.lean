/-
  TDLean.Constructive.CxBSD41Cls1 -- **BSD rank 2, `y² = x³ − 1681x`: theta series with complex weights**
  (tools for the theta transformation of the residue-class sums `Cx.Ecl41`, `Cx.Ocl41`).

  UNCONDITIONAL, generic. For weights `ω : ℕ → ℂ` with `‖ω(m)‖ ≤ W`:
  * `Cx.dbound_wmul41`: dominations of `ω(m) f(m)`;
  * **`Cx.psiC_close41`**, **`Cx.psiC1_close41`**: continuity of `Σ_m ω(m) e^{−π(m+1)²s}` and of
    `Σ_m ω(m)(m+1) e^{−π(m+1)²s}` in `s`, with explicit moduli (`Cx.psDW41`, `Cx.psDW1_41`) — the complex-weight
    versions of `Cx.psiw_close`, `Cx.psiw1_close`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Defs
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Dominations of weighted terms, `‖ω(i)‖ ≤ W`. -/
theorem dbound_wmul41 {f : Nat → Cx} {K j W : Nat} {ω : Nat → Cx}
    (hω : ∀ i, R.Le (norm (ω i)) (R.ofQ (mq W))) (hf : DBound f K j) :
    DBound (fun i => ω i * f i) (W * K) j := fun i =>
  R.le_trans (norm_mul_le_of (hω i)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf i))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) i]
      (e1 := .mul (.const (mq W)) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (W * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

theorem wdiff41 {ω : Cx} {W : Nat} (hω : R.Le (norm ω) (R.ofQ (mq W))) (a b : Cx) :
    R.Le (norm (ω * a + -(ω * b))) (R.ofQ (mq W) * norm (a + -b)) :=
  R.le_of_eqv_of_le (norm_respects (mul_sub_alg _ _ _)) (norm_mul_le_of hω)

/-- The modulus of `Ψ_ω`. -/
abbrev psDW41 (K j S W k : Nat) : Nat :=
  (dμ K j k + 1) * W * Cbd (psC (dμ K j k) * S + 2) * psC (dμ K j k) * (k + 1)

/-- **Continuity of `Ψ_ω(s) = Σ_m ω(m) e^{−π(m+1)²s}`**, `‖ω‖ ≤ W`. -/
theorem psiC_close41 {ω : Nat → Cx} {W : Nat} (hω : ∀ i, R.Le (norm (ω i)) (R.ofQ (mq W)))
    {K j S k : Nat} {s s' : R}
    (hf : DBound (fun m => ω m * pt s m) K j) (hg : DBound (fun m => ω m * pt s' m) K j)
    (hs : R.Le (R.abs s) (R.ofQ (mq S))) (hs' : R.Le (R.abs s') (R.ofQ (mq S)))
    (hd : R.Le (R.abs (s + -s')) (R.ofQ (invSucc (psDW41 K j S W k)))) :
    R.Le (norm (dLim _ hf + -dLim _ hg)) (R.ofQ (mq 5 * invSucc k)) := by
  refine dLim_near hf hg k ?_
  generalize hN : dμ K j k = N
  have hD : psDW41 K j S W k = (N + 1) * W * Cbd (psC N * S + 2) * psC N * (k + 1) := by rw [← hN]
  rw [hD] at hd
  have h0 : ∀ a : Nat, Q.Le 0 (mq a) := fun a => ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  refine R.le_trans (dsum_norm_const N fun n hn => R.le_trans (wdiff41 (hω n) _ _)
    (R.mul_le_mul_ofQ (h0 W) (pt_diff hn hs hs'))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (h0 _) (R.mul_le_mul_ofQ (h0 _) (R.mul_le_mul_ofQ (h0 _)
    (R.mul_le_mul_ofQ (h0 _) hd)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul (.const (mq W))
      (.mul (.const (mq (Cbd (psC N * S + 2)))) (.mul (.const (mq (psC N)))
        (.const (invSucc ((N + 1) * W * Cbd (psC N * S + 2) * psC N * (k + 1))))))))
    (e2 := .const (mq ((N + 1) * W * Cbd (psC N * S + 2) * psC N) *
      invSucc ((N + 1) * W * Cbd (psC N * S + 2) * psC N * (k + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
    (R.ofQ_le (qsmall _ k))

/-- The modulus of `Ψ₁_ω`. -/
abbrev psDW1_41 (K j S W k : Nat) : Nat :=
  (dμ K j k + 1) * (dμ K j k + 1) * W * Cbd (psC (dμ K j k) * S + 2) * psC (dμ K j k) * (k + 1)

theorem pto_diff41 (s s' : R) {n N : Nat} (hn : n ≤ N) :
    R.Le (norm (pto s n + -pto s' n)) (R.ofQ (mq (N + 1)) * norm (pt s n + -pt s' n)) := by
  have hA : R.Le (R.abs (R.ofQ (mq (n + 1)))) (R.ofQ (mq (N + 1))) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (mul_sub_alg _ _ _)) (norm_ofR_mul _ _))
    (R.mul_le_mul_nonneg hA (norm_nonneg _))

/-- **Continuity of `Ψ₁_ω(s) = Σ_m ω(m)(m+1) e^{−π(m+1)²s}`**, `‖ω‖ ≤ W`. -/
theorem psiC1_close41 {ω : Nat → Cx} {W : Nat} (hω : ∀ i, R.Le (norm (ω i)) (R.ofQ (mq W)))
    {K j S k : Nat} {s s' : R}
    (hf : DBound (fun m => ω m * pto s m) K j) (hg : DBound (fun m => ω m * pto s' m) K j)
    (hs : R.Le (R.abs s) (R.ofQ (mq S))) (hs' : R.Le (R.abs s') (R.ofQ (mq S)))
    (hd : R.Le (R.abs (s + -s')) (R.ofQ (invSucc (psDW1_41 K j S W k)))) :
    R.Le (norm (dLim _ hf + -dLim _ hg)) (R.ofQ (mq 5 * invSucc k)) := by
  refine dLim_near hf hg k ?_
  generalize hN : dμ K j k = N
  have hD : psDW1_41 K j S W k = (N + 1) * (N + 1) * W * Cbd (psC N * S + 2) * psC N * (k + 1) := by rw [← hN]
  rw [hD] at hd
  have h0 : ∀ a : Nat, Q.Le 0 (mq a) := fun a => ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  refine R.le_trans (dsum_norm_const N fun n hn => R.le_trans (wdiff41 (hω n) _ _)
    (R.mul_le_mul_ofQ (h0 W) (R.le_trans (pto_diff41 s s' hn) (R.mul_le_mul_ofQ (h0 _)
      (pt_diff hn hs hs'))))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (h0 _) (R.mul_le_mul_ofQ (h0 _) (R.mul_le_mul_ofQ (h0 _)
    (R.mul_le_mul_ofQ (h0 _) (R.mul_le_mul_ofQ (h0 _) hd))))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul (.const (mq W))
      (.mul (.const (mq (N + 1))) (.mul (.const (mq (Cbd (psC N * S + 2)))) (.mul (.const (mq (psC N)))
        (.const (invSucc ((N + 1) * (N + 1) * W * Cbd (psC N * S + 2) * psC N * (k + 1)))))))))
    (e2 := .const (mq ((N + 1) * (N + 1) * W * Cbd (psC N * S + 2) * psC N) *
      invSucc ((N + 1) * (N + 1) * W * Cbd (psC N * S + 2) * psC N * (k + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
    (R.ofQ_le (qsmall _ k))

end Cx

end TDLean.Constructive
