/-
  TDLean.Constructive.CxZetaExp -- **`ζ(s)` is exponentially close to `1` far to the right** (W621, Turing's bound
  TB5, part 8).

  For `Re s = σ ≥ 2`: `(n+1)^{−σ} = (n+1)^{−2} (n+1)^{−(σ−2)} ≤ (n+1)^{−2} 2^{−(σ−2)}` (`Cx.rpow_split`,
  `R.rpow_mono_n`), `(n+1)^{−2} = 1/(n+1)²` (`Cx.rpow2_inv`, from `exp(2 log(n+1)) = (n+1)²`), so `(N+2)^{−2} ≤ 1/((N+1)(N+2))`, and the
  telescoping sum `Σ_{n=1}^{N} 1/(n(n+1)) = 1 − 1/(N+1)` gives **`|Σ_{n=0}^{N} (n+1)^{−s} − 1| ≤ 2·2^{−(σ−2)} (1 − 1/(N+1))`**
  (`Cx.zsum_near1`); letting `N → ∞` against the error of the partial sums (`Cx.zeta_spec`, `R.le_of_le_add_all`),
  **`|ζ(s) − 1| ≤ 2·2^{2−σ}`** (`Cx.zeta_near_exp`), and the same for the continuation `ζ_C` (`Cx.zetaC_near_exp`).

  This is the decay in `σ` that the right side of Turing's rectangle needs: at `σ ≈ 2 log₂ T` the argument of `ζ` is
  `O(1/T)`, so the weighted right-side integral is `O(1)`. (The bound `|ζ − 1| ≤ 1/2` of `Cx.zeta_near_one` holds only from
  a large fixed `σ₀` on, with no decay.)

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMPoly
import TDLean.Constructive.CxZetaRight

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`(n+1)^{−2} ≤ 1/((n+1)²)`.** -/
theorem rpow2_inv (n : Nat) : R.Le (R.rpowNeg (R.ofQ (mq 2)) n) (R.ofQ (invSucc (n * n + 2 * n))) := by
  have hE : R.Eqv (R.exp (R.ofQ (mq 2) * R.lnat n)) (R.ofQ (mq (n + 1) * mq (n + 1))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n] (e1 := .mul (.const (mq 2)) (.var 0))
      (e2 := .add (.var 0) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; ring))
      (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat n) (R.exp_lnat n))
        (RE.eqv [] (e1 := .mul (.const (mq (n + 1))) (.const (mq (n + 1)))) (e2 := .const (mq (n + 1) * mq (n + 1)))
          fun _ => Q.eqv_refl _)))
  refine R.le_of_eqv ?_
  have e1 : R.Eqv (R.rpowNeg (R.ofQ (mq 2)) n)
      ((R.rpowNeg (R.ofQ (mq 2)) n * R.ofQ (mq (n + 1) * mq (n + 1))) * R.ofQ (invSucc (n * n + 2 * n))) :=
    RE.eqv [R.rpowNeg (R.ofQ (mq 2)) n] (e1 := .var 0)
      (e2 := .mul (.mul (.var 0) (.const (mq (n + 1) * mq (n + 1)))) (.const (invSucc (n * n + 2 * n)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring
  refine R.eqv_trans e1 (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hE)) (R.eqv_refl _)) ?_)
  refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)) (R.eqv_refl _)) ?_
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc (n * n + 2 * n)))) (e2 := .const (invSucc (n * n + 2 * n)))
    fun v => by qr2

/-- The constant `2 · 2^{−(σ−2)}`. -/
abbrev zNc (σ : R) : R := R.ofQ (mq 2) * R.rpowNeg (σ + -R.ofQ (mq 2)) 1

theorem zNc_nonneg (σ : R) : R.Le (R.ofQ 0) (zNc σ) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)

/-- One term: `|(N+2)^{−s}| ≤ 2·2^{−(σ−2)}/((N+1)(N+2))`. -/
theorem npow_near1 {s : Cx} (hσ : R.Le (R.ofQ (mq 2)) s.re) (N : Nat) :
    R.Le (norm (npow s (N + 1))) (zNc s.re * R.ofQ (invSucc (N * N + 3 * N + 1))) := by
  have h0 : R.Le (R.ofQ 0) (s.re + -R.ofQ (mq 2)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const (mq 2)) (.neg (.const (mq 2)))) fun v => by qr2)) (R.add_le_add hσ (R.le_refl _))
  have hsp : R.Eqv (R.rpowNeg s.re (N + 1)) (R.rpowNeg (R.ofQ (mq 2)) (N + 1) * R.rpowNeg (s.re + -R.ofQ (mq 2)) (N + 1)) :=
    R.eqv_trans (R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv [s.re] (e1 := .var 0)
      (e2 := .add (.const (mq 2)) (.add (.var 0) (.neg (.const (mq 2))))) fun v => by qringc) (R.eqv_refl _))))
      (rpow_split _ _ _)
  have hb2 : R.Le (R.rpowNeg (R.ofQ (mq 2)) (N + 1)) (R.ofQ (invSucc (N * N + 3 * N + 1))) := by
    refine R.le_trans (rpow2_inv (N + 1)) (R.ofQ_le (invSucc_anti ?_))
    have : (N + 1) * (N + 1) + 2 * (N + 1) = N * N + 3 * N + 1 + (N + 2) := by ring
    rw [this]; exact Nat.le_add_right _ _
  refine R.le_trans (norm_npow_le s (N + 1)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv hsp) (rmul_le2 hb2 (R.rpow_mono_n h0 (Nat.le_add_left 1 N))
      (R.ofQ_le (invSucc_nonneg _)) (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (s.re + -R.ofQ (mq 2)) 1]
    (e1 := .mul (.const (mq 2)) (.mul (.const (invSucc (N * N + 3 * N + 1))) (.var 0)))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (invSucc (N * N + 3 * N + 1)))) fun v => by qringc

theorem tele_step (N : Nat) : Q.Eqv ((1 - invSucc N) + invSucc (N * N + 3 * N + 1)) (1 - invSucc (N + 1)) := by
  show Q.Eqv (Q.add (Q.add 1 (Q.neg (invSucc N))) (invSucc (N * N + 3 * N + 1))) (Q.add 1 (Q.neg (invSucc (N + 1))))
  unfold Q.Eqv Q.add Q.neg invSucc
  simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; ring

/-- **The partial sums: `|Σ_{n=0}^{N} (n+1)^{−s} − 1| ≤ 2·2^{−(σ−2)}(1 − 1/(N+1))`** for `Re s ≥ 2`. -/
theorem zsum_near1 {s : Cx} (hσ : R.Le (R.ofQ (mq 2)) s.re) :
    ∀ N, R.Le (norm (zsum s N + -npow s 0)) (zNc s.re * R.ofQ (1 - invSucc N))
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.le_of_eqv (R.eqv_trans
      (RE.eqv [zNc s.re] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) fun v => by qringc)
      (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (by unfold Q.Eqv; decide)))))
  | N + 1 => by
    have ih := zsum_near1 hσ N
    refine R.le_of_eqv_of_le (norm_respects (zt_alg _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih (npow_near1 hσ N)) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [zNc s.re]
      (e1 := .add (.mul (.var 0) (.const (1 - invSucc N))) (.mul (.var 0) (.const (invSucc (N * N + 3 * N + 1)))))
      (e2 := .mul (.var 0) (.const ((1 - invSucc N) + invSucc (N * N + 3 * N + 1)))) fun v => by qringc)) ?_
    exact R.mul_le_mul_left' (zNc_nonneg _) (R.ofQ_le (Q.le_of_eqv (tele_step N)))

/-- `X ≤ c + 1/(i+1)` for every `i`, with `c` real, gives `X ≤ c`. -/
theorem le_of_le_add_allR {X c : R} (h : ∀ i, R.Le X (c + R.ofQ (invSucc i))) : R.Le X c := by
  have h0 : R.Le (X + -c) (R.ofQ 0) := R.le_of_le_add_all fun i => R.le_trans (R.add_le_add (h i) (R.le_refl _))
    (R.le_of_eqv (RE.eqv [c] (e1 := .add (.add (.var 0) (.const (invSucc i))) (.neg (.var 0)))
      (e2 := .const (0 + invSucc i)) fun v => by qringc))
  exact R.le_trans (R.le_of_eqv (RE.eqv [X, c] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    fun v => by qringc)) (R.le_trans (R.add_le_add h0 (R.le_refl _)) (R.le_of_eqv (RE.eqv [c]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc)))

/-- **`|ζ(s) − 1| ≤ 2·2^{2−σ}`** for `Re s = σ ≥ 2`. -/
theorem zeta_near_exp {j : Nat} {s : Cx} (hs : ZHalf j s) (hσ : R.Le (R.ofQ (mq 2)) s.re) :
    R.Le (norm (zeta j s hs + -ofR (R.ofQ 1))) (zNc s.re) := by
  refine le_of_le_add_allR fun i => ?_
  have e1 := zeta_spec hs (4 * i + 3) (zμ j (4 * i + 3)) (Nat.le_refl _)
  have e2 := zsum_near1 hσ (zμ j (4 * i + 3))
  refine R.le_of_eqv_of_le (norm_respects (zn_alg (zeta j s hs) (zsum s (zμ j (4 * i + 3))) (npow s 0) (npow_zero s)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_sub_comm _ _) e1) e2) ?_))
  have hq : Q.Le (invSucc (4 * i + 3) + invSucc (4 * i + 3)) (invSucc i) :=
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm (inv2_eqv i))) (invSucc_anti (by omega))
  have h1 : R.Le (zNc s.re * R.ofQ (1 - invSucc (zμ j (4 * i + 3)))) (zNc s.re) := by
    refine R.le_trans (R.mul_le_mul_left' (zNc_nonneg _) (R.ofQ_le (q := 1) ?_)) (R.le_of_eqv (RE.eqv [zNc s.re]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2))
    show Q.Le (Q.add 1 (Q.neg (invSucc _))) 1
    unfold Q.Le Q.add Q.neg invSucc
    simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  exact R.le_trans (R.add_le_add (R.ofQ_le hq) h1) (R.le_of_eqv (RE.eqv [zNc s.re]
    (e1 := .add (.const (invSucc i)) (.var 0)) (e2 := .add (.var 0) (.const (invSucc i))) fun v => by qringc))

/-- The same for the continuation `ζ_C`. -/
theorem zetaC_near_exp {j S k : Nat} {s : Cx} (hC : CDom j S k s) (hs : ZHalf 0 s) (hσ : R.Le (R.ofQ (mq 2)) s.re) :
    R.Le (norm (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩ + -ofR (R.ofQ 1))) (zNc s.re) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (zeta_eqv_zetaC hs hC.1.1 hC.1.2 _)) (eqv_refl _)))
    (zeta_near_exp hs hσ)

end Cx

end TDLean.Constructive
