/-
  TDLean.Constructive.CxJgTuranAll -- **W1097: the Turán inequalities for all `n`** (move 15, P4).

  Assembly of move 15, P4: `E_M(t) = P_M P_M′ + t(P_M′² − P_M P_M″) ≥ 0` for all `t ≥ 0` and `M ≥ 3`
  (**`Cx.jg_E : JgE 3`**) from three regions —

  * `t ≤ 1/16`: `Cx.je_near` (W1092; theta functional-equation identities `jo_id_c1`, `jo_id_c3` at `t = 0` and a third-order
    Taylor bound) with the certificate `Cx.jk_cert1` and the values `Cx.jk_val0`;
  * `1/32 ≤ t ≤ 17/16`: the window certificate `Cx.jk_cert2` (W1095);
  * `t ≥ 1`: `Cx.je_far` (W1088; the `m = 0` theta term dominates);

  then **`Cx.jg_LC : JgLC`** by `Cx.jg_LC_of` (W1090; monotonicity of `q_M = −P_M′/(tP_M)`), and

      **`Cx.turan_all : ∀ n, 1 ≤ n → γ(n−1)γ(n+1) ≤ γ(n)²`**   (`turan_all_of jg_LC`, W1084).

  These are the Turán inequalities for the Taylor coefficients of `Ξ`, an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986). They do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEChain
import TDLean.Constructive.CxJgENear
import TDLean.Constructive.CxJgEFar
import TDLean.Constructive.CxJgLC

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem jt_ok0 : jkOK 0 = true := by decide +kernel

theorem jt_hat0 (k M : Nat) : R.Eqv (jdP k M (R.ofQ 0)) (jeQh k (R.ofQ 0) M) := by
  refine R.eqv_trans (jdP_hat k M _) ?_
  have e : R.Eqv (R.exp (R.ofQ (invSucc 3) * R.ofQ 0)) (R.ofQ 1) :=
    R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const 0)) (e2 := .const 0)
      fun _ => by joqr)) R.exp_zero
  refine R.eqv_trans (R.mul_respects e (R.eqv_refl _)) ?_
  exact RE.eqv [jeQh k (R.ofQ 0) M] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by joqr

theorem jt_b0lo : Q.Le (invSucc 4) ((jkQB 0 0).1 + -(jkQB 0 0).2) := by decide +kernel
theorem jt_b0hi : Q.Le ((jkQB 0 0).1 + (jkQB 0 0).2) (invSucc 3) := by decide +kernel
theorem jt_b2lo : Q.Le (-(mq 2)) ((jkQB 2 0).1 + -(jkQB 2 0).2) := by decide +kernel
theorem jt_b2hi : Q.Le ((jkQB 2 0).1 + (jkQB 2 0).2) (mq 2) := by decide +kernel

/-- **`1/5 ≤ P_M(0) ≤ 1/4` and `|P_M″(0)| ≤ 2`** for `M ≥ 3`. -/
theorem jk_val0 (M : Nat) (hM : 3 ≤ M) :
    (R.Le (R.ofQ (invSucc 4)) (jdP 0 M (R.ofQ 0)) ∧ R.Le (jdP 0 M (R.ofQ 0)) (R.ofQ (invSucc 3))) ∧
      R.Le (R.abs (jdP 2 M (R.ofQ 0))) (R.ofQ (mq 2)) := by
  have b0 := jk_QB 0 M hM jt_ok0
  have b2 := jk_QB 2 M hM jt_ok0
  refine ⟨⟨R.le_of_le_of_eqv (R.le_trans (R.ofQ_le jt_b0lo) (jk_lo b0)) (R.eqv_symm (jt_hat0 0 M)),
    R.le_of_eqv_of_le (jt_hat0 0 M) (R.le_trans (jk_hi b0) (R.ofQ_le jt_b0hi))⟩, ?_⟩
  refine R.le_of_eqv_of_le (R.abs_respects (jt_hat0 2 M)) (R.abs_le_of_both
    (R.le_trans (jk_hi b2) (R.ofQ_le jt_b2hi)) ?_)
  have h := R.neg_le_neg (R.le_trans (R.ofQ_le jt_b2lo) (jk_lo b2))
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .neg (.const (-(mq 2)))) (e2 := .const (mq 2)) fun _ => by joqr

/-- **`E_M(t) ≥ 0` for all `t ≥ 0`, `M ≥ 3`.** -/
theorem jg_E : JgE 3 := by
  intro M hM t ht
  obtain ⟨hP0, hP2⟩ := jk_val0 M hM
  rcases R.dichQ t (invSucc 31) 65535 with h1 | h1
  · exact je_near M hM hP0 hP2 (jk_cert1 M hM) t ht (R.le_trans h1 (R.ofQ_le (by decide)))
  · rcases R.dichQ t 1 65535 with h2 | h2
    · exact jk_cert2 M hM t h1 (R.le_trans h2 (R.ofQ_le (by decide)))
    · have hf := je_far M h2
      refine R.le_of_le_of_eqv ?_ (R.eqv_symm (jeG_hat jeE M t))
      exact R.mul_nonneg (R.exp_nonneg _) hf

/-- **Log-concavity of the truncated CNV kernel** (`W_M ≥ 0` exactly for `M ≥ 3`). -/
theorem jg_LC : JgLC := jg_LC_of jg_E (fun M _ => jdP1_zero_nonneg M)

/-- **The Turán inequalities `γ(n−1)γ(n+1) ≤ γ(n)²` for every `n ≥ 1`** (Csordas–Norfolk–Varga 1986; unconditional,
  independent of RH). -/
theorem turan_all : ∀ n, 1 ≤ n → R.Le (jgam (n - 1) * jgam (n + 1)) (jgam n * jgam n) := turan_all_of jg_LC

end Cx

end TDLean.Constructive
