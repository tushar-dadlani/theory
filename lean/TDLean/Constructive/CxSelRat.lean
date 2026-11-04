/-
  TDLean.Constructive.CxSelRat -- **H2e (Selberg): the remaining reals of the race as rationals** (W707).

  After W701–W706 the bounds of the race contain three real constants besides the dyadic exponentials:
  `√(C₀+1)` (from `e^{−ℓ_c/2}`), the arithmetic constant `S_b = 4K₀²e^{1537}/(m+1)` of `Seps_le`, and the Plancherel
  factor `2e(408e^{1/4} + 1)` of `q2E`. Here `√(n+1) ≤ s` for `n+1 ≤ s²` (`sqrt_le_mq`), `S_b ≤ c_S/(m+1)` with an
  explicit rational `c_S` (`SbE_le`, using `e ≤ 5`), and `q2E ≤ 2·5·817·(X + ε) + 2ε²·2A_p` (`q2E_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelErr

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`√(n+1) ≤ s`** for `n + 1 ≤ s²`. -/
theorem sqrt_le_mq {n s : Nat} (hs : 1 ≤ s) (h : n + 1 ≤ s * s) :
    R.Le (R.rpowNeg (-R.ofQ (invSucc 1)) n) (R.ofQ (mq s)) := by
  have hp : R.PosBound (R.ofQ (mq s)) := R.posBound_of_ge 0 (R.ofQ_le (by
    unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega))
  refine R.le_of_sq_le_pos hp (R.exp_nonneg _) (R.le_trans (R.le_of_eqv (rpowH_sq n)) ?_)
  exact R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))) (R.le_of_eqv (R.eqv_symm (mq_mulR s s)))

/-- The rational bound of `e⁶C₁₃`. -/
abbrev ESq : Q := mq (eN1 ^ 6) * C13q
/-- The rational bound of `K₀ = 64(e⁶C₁₃)²e³`. -/
abbrev KSq : Q := mq 64 * (ESq * ESq) * mq (eN1 ^ 3)
/-- **The arithmetic constant** `c_S = 4K₀²e^{1537}` as a rational. -/
abbrev cSq : Q := mq 4 * (KSq * KSq) * mq (eN1 ^ 1537)

theorem C13q_nn : Q.Le 0 C13q := ofInt_nonneg _

/-- **`S_b ≤ c_S/(m+1)`.** -/
theorem SbE_le (m : Nat) : R.Le (SbE m) (R.ofQ (cSq * invSucc m)) := by
  have hE : R.Le ES0 (R.ofQ ESq) :=
    R.le_trans (R.mul_le_mul_nonneg (exp_nat_le 6) (R.ofQ_le C13q_nn)) (R.le_of_eqv (ofQ_mulE _ _))
  have hE0 : R.Le (R.ofQ 0) ES0 := R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le C13q_nn)
  have hEE : R.Le (ES0 * ES0) (R.ofQ (ESq * ESq)) :=
    R.le_trans (rmul_le2 hE hE (R.le_trans hE0 hE) hE0) (R.le_of_eqv (ofQ_mulE _ _))
  have hK : R.Le KS0 (R.ofQ KSq) := by
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 64)) hEE) (R.exp_nonneg _)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 64)) (R.le_trans (R.mul_self_nonneg _) hEE))
      (exp_nat_le 3)) (R.le_of_eqv ?_)
    exact R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (ofQ_mulE _ _)
  have hK0 : R.Le (R.ofQ 0) KS0 :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 64)) (R.mul_self_nonneg _)) (R.exp_nonneg _)
  have hKK : R.Le (KS0 * KS0) (R.ofQ (KSq * KSq)) :=
    R.le_trans (rmul_le2 hK hK (R.le_trans hK0 hK) hK0) (R.le_of_eqv (ofQ_mulE _ _))
  have h1 : R.Le (R.ofQ (mq 4) * (KS0 * KS0) * R.exp (R.ofQ (mq 1537)))
      (R.ofQ (mq 4) * R.ofQ (KSq * KSq) * R.ofQ (mq (eN1 ^ 1537))) :=
    rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) hKK) (exp_nat_le 1537)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.le_trans (R.mul_self_nonneg _) hKK)) (R.exp_nonneg _)
  refine R.le_trans (R.mul_le_mul_nonneg h1 (R.ofQ_le (invSucc_nonneg m))) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.mul_respects (R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (ofQ_mulE _ _)) (R.eqv_refl _))
    (ofQ_mulE _ _)

/-- **The Plancherel factor**: `q2E ≤ 2·5·(408·2 + 1)·(X + ε) + 2ε²·2A_p` for `X + ε ≥ 0`. -/
theorem q2E_le {S' Kq Ap : Nat} {X : R} (hX : R.Le (R.ofQ 0) (X + epsRS S' Kq)) :
    R.Le (q2E S' Kq Ap X) ((R.ofQ (mq 2) * R.ofQ (mq eN1)) * ((R.ofQ (mq 408) * R.ofQ (mq 2) + R.ofQ 1) * (X + epsRS S' Kq)) +
      (R.ofQ (mq 2) * (epsRS S' Kq * epsRS S' Kq)) * R.ofQ (mq Ap + -(-mq Ap))) := by
  have h4 : R.Le (R.exp (R.ofQ (invSucc 3))) (R.ofQ (mq 2)) :=
    R.le_trans (R.exp_ofQ_le _ (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))
  have a1 : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1)) (R.ofQ (mq 2) * R.ofQ (mq eN1)) :=
    R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) e_le
  have a2 : R.Le (R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) (R.ofQ (mq 408) * R.ofQ (mq 2) + R.ofQ 1) :=
    R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 408)) h4) (R.le_refl _)
  have a20 : R.Le (R.ofQ 0) (R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) :=
    R.add_nn (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 408)) (R.exp_nonneg _)) (R.ofQ_le (by decide))
  have a3 := rmul_le2 a2 (R.le_refl (X + epsRS S' Kq)) (R.le_trans a20 a2) hX
  have a30 : R.Le (R.ofQ 0) ((R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) * (X + epsRS S' Kq)) := R.mul_nonneg a20 hX
  exact R.add_le_add (rmul_le2 a1 a3 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (ofInt_nonneg _))) a30) (R.le_refl _)

end Cx

end TDLean.Constructive
