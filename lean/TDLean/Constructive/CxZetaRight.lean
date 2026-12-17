/-
  TDLean.Constructive.CxZetaRight -- **`ζ` on the far right**, for the right side of the `N(T)` contour.

  For `Re s = σ ≥ 2`, `|ζ(s) − 1| ≤ 2·2^{2−σ}` (`Cx.zeta_near_exp`: `(n+1)^{−σ} ≤ (n+1)^{−2} 2^{−(σ−2)}` and the
  telescoping sum of `1/(n(n+1))`), so **`|ζ(s) − 1| ≤ 1/2` for `Re s ≥ σ₀ = 4`** (`Cx.zeta_near_one`; until W655
  `σ₀ = 2(8·zμ(0,7) + 1) = 274`, from a truncated tail without decay); hence `Re ζ_C(s) ≥ 1/2` and `ζ_C(s)` lies in the log domain
  (`Cx.near_one_LD`, `Cx.zetaC_near`) -- the principal logarithm of `ζ` is continuous there, with `|arg ζ| < π/2`.
  Folding `log ζ(2w)` into the continuous logarithm of `Cx.log_ratio_K` (against the constant path `1`), **the
  right side of the contour is `∫ ξ'/ξ = ΔL + Δ log ζ`** with no derivative of `ζ` (`Cx.xi_rgt_far`), and
  `|Im Δ log ζ| ≤ π` (`Cx.zlogR_im_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRightRegion
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zt_alg (A f0 fN : Cx) : Eqv ((A + fN) + -f0) ((A + -f0) + fN) :=
  ⟨RE.eqv [A.re, A.im, fN.re, fN.im, f0.re, f0.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 4))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.var 2))) fun v => by qringc,
  RE.eqv [A.re, A.im, fN.re, fN.im, f0.re, f0.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 5))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.var 3))) fun v => by qringc⟩

theorem zn_alg0 (Z S f0 : Cx) : Eqv (Z + -f0) ((Z + -S) + (S + -f0)) :=
  ⟨RE.eqv [Z.re, Z.im, f0.re, f0.im, S.re, S.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 4) (.neg (.var 2))))) fun v => by qringc,
  RE.eqv [Z.re, Z.im, f0.re, f0.im, S.re, S.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 5) (.neg (.var 3))))) fun v => by qringc⟩

theorem zn_alg (Z S f0 : Cx) (h : Eqv f0 (ofR (R.ofQ 1))) : Eqv (Z + -ofR (R.ofQ 1)) ((Z + -S) + (S + -f0)) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm h))) (zn_alg0 _ _ _)

/-- `e^{−x} ≤ 1/(m+1)` for `x ≥ m + 1`. -/
theorem exp_neg_le_inv {x : R} {m : Nat} (h : R.Le (R.ofQ (mq (m + 1))) x) : R.Le (R.exp (-x)) (R.ofQ (invSucc m)) := by
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (ofInt_nonneg _)) h
  have he0 := R.exp_nonneg (-x)
  have h1 : R.Le (R.ofQ 1) (R.exp x * R.ofQ (invSucc m)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq (m + 1))) (.const (invSucc m)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
      (R.mul_le_mul_nonneg (R.le_trans h (R.le_exp_self hx0)) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-x)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by first | qr2 | qrh2 | qringc)) (R.le_trans (R.mul_le_mul_left' he0 h1) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [R.exp (-x), R.exp x] (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc m))))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.const (invSucc m))) fun v => by qringc)
    (R.eqv_trans (R.mul_respects (R.exp_mul_exp_neg x) (R.eqv_refl _)) ?_)
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc m))) (e2 := .const (invSucc m)) fun v => by
    first | qr2 | qrh2 | qringc

/-- `2^{−σ} ≤ 1/(m+1)` for `σ ≥ 2(m+1)`. -/
theorem rpow1_small {σ : R} {m : Nat} (h : R.Le (R.ofQ (mq (2 * (m + 1)))) σ) :
    R.Le (R.rpowNeg σ 1) (R.ofQ (invSucc m)) := by
  refine exp_neg_le_inv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1)))
    (e2 := .mul (.const (mq (2 * (m + 1)))) (.const (invSucc 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))
    (rmul_le2 h R.lnat_one_ge (R.le_trans (R.ofQ_le (ofInt_nonneg _)) h) (R.ofQ_le (invSucc_nonneg _))))

/-- **`|n^{−s}| ≤ 2/(m+1)` for `n ≥ 1`** (i.e. `(n+1)^{−s}`, `n + 1 ≥ 2`) and `Re s ≥ 2(m+1)`. -/
theorem npow_small {s : Cx} {m : Nat} (h : R.Le (R.ofQ (mq (2 * (m + 1)))) s.re) {n : Nat} (hn : 1 ≤ n) :
    R.Le (norm (npow s n)) (R.ofQ (mq 2) * R.ofQ (invSucc m)) :=
  R.le_trans (norm_npow_le s n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.rpow_mono_n (R.le_trans (R.ofQ_le (ofInt_nonneg _)) h) hn) (rpow1_small h)))

theorem zsum_tail {s : Cx} {c : R} (hc : R.Le (R.ofQ 0) c) :
    ∀ N, (∀ n, 1 ≤ n → n ≤ N → R.Le (norm (npow s n)) c) → R.Le (norm (zsum s N + -npow s 0)) (R.ofQ (mq N) * c)
  | 0, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.le_of_eqv (RE.eqv [c]
      (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qringc))
  | N + 1, h => by
    have ih := zsum_tail hc N fun n h1 h2 => h n h1 (Nat.le_succ_of_le h2)
    refine R.le_of_eqv_of_le (norm_respects (zt_alg _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih (h (N + 1) (Nat.le_add_left _ _) (Nat.le_refl _))) (R.le_of_eqv ?_)))
    exact RE.eqv [c] (e1 := .add (.mul (.const (mq N)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (N + 1))) (.var 0))
      fun v => by qringc

theorem rpow_splitR (a b : R) (n : Nat) : R.Eqv (R.rpowNeg (a + b) n) (R.rpowNeg a n * R.rpowNeg b n) :=
  R.eqv_trans (R.exp_respects (RE.eqv [a, b, R.lnat n]
    (e1 := .neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
    (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) fun v => by qringc)) (R.exp_add _ _)

/-- **`(n+1)^{−2} ≤ 1/((n+1)²)`.** -/
theorem rpow2_inv (n : Nat) : R.Le (R.rpowNeg (R.ofQ (mq 2)) n) (R.ofQ (invSucc (n * n + 2 * n))) := by
  have hE : R.Eqv (R.exp (R.ofQ (mq 2) * R.lnat n)) (R.ofQ (mq (n + 1) * mq (n + 1))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n] (e1 := .mul (.const (mq 2)) (.var 0))
      (e2 := .add (.var 0) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; first | iring | (push_cast; iring)))
      (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat n) (R.exp_lnat n))
        (RE.eqv [] (e1 := .mul (.const (mq (n + 1))) (.const (mq (n + 1)))) (e2 := .const (mq (n + 1) * mq (n + 1)))
          fun _ => Q.eqv_refl _)))
  refine R.le_of_eqv ?_
  have e1 : R.Eqv (R.rpowNeg (R.ofQ (mq 2)) n)
      ((R.rpowNeg (R.ofQ (mq 2)) n * R.ofQ (mq (n + 1) * mq (n + 1))) * R.ofQ (invSucc (n * n + 2 * n))) :=
    RE.eqv [R.rpowNeg (R.ofQ (mq 2)) n] (e1 := .var 0)
      (e2 := .mul (.mul (.var 0) (.const (mq (n + 1) * mq (n + 1)))) (.const (invSucc (n * n + 2 * n)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)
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
      (rpow_splitR _ _ _)
  have hb2 : R.Le (R.rpowNeg (R.ofQ (mq 2)) (N + 1)) (R.ofQ (invSucc (N * N + 3 * N + 1))) := by
    refine R.le_trans (rpow2_inv (N + 1)) (R.ofQ_le (invSucc_anti ?_))
    have : (N + 1) * (N + 1) + 2 * (N + 1) = N * N + 3 * N + 1 + (N + 2) := by iring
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
  first | iring | (push_cast; iring)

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

/-- `2^{−x} ≤ 1/4` for `x ≥ 2`. -/
theorem rpow1_two_le {x : R} (h : R.Le (R.ofQ (mq 2)) x) : R.Le (R.rpowNeg x 1) (R.ofQ (invSucc 3)) := by
  have hl : R.Le (R.ofQ (mq 2) * R.lnat 1) (x * R.lnat 1) :=
    rmul_le2 h (R.le_refl _) (R.le_trans (R.ofQ_le (ofInt_nonneg _)) h) (R.lnat_nonneg 1)
  exact R.le_trans (show R.Le (R.exp (-(x * R.lnat 1))) (R.exp (-(R.ofQ (mq 2) * R.lnat 1))) from
    R.exp_mono (R.neg_le_neg hl)) (rpow2_inv 1)

/-- **The threshold `σ₀ = 4`**: where `2·2^{2−σ} ≤ 1/2` (`Cx.zeta_near_exp`). It was `2(8·zμ(0,7) + 1) = 274`, from a
  truncated tail with no decay (W655). -/
abbrev sig0 : Nat := 4

/-- **`|ζ(s) − 1| ≤ 1/2` for `Re s ≥ σ₀ = 4`.** -/
theorem zeta_near_one {s : Cx} (hs : ZHalf 0 s) (h : R.Le (R.ofQ (mq sig0)) s.re) :
    R.Le (norm (zeta 0 s hs + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1)) := by
  have h2 : R.Le (R.ofQ (mq 2)) s.re := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) h
  have hx : R.Le (R.ofQ (mq 2)) (s.re + -R.ofQ (mq 2)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.const (mq 4)) (.neg (.const (mq 2))))
      fun v => by qr2)) (R.add_le_add h (R.le_refl _))
  refine R.le_trans (zeta_near_exp hs h2) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (rpow1_two_le hx)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (invSucc 3))) (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide

theorem one_d_alg (X : Cx) : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1) + -(ofR (R.ofQ 0) * X)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [X.re, X.im]
    (e1 := (.add (.add (.const 1) (.neg (.const 1))) (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [X.re, X.im]
    (e1 := (.add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩

theorem zmul_alg (X : Cx) : Eqv (ofR (R.ofQ 0) * X) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [X.re, X.im]
    (e1 := (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [X.re, X.im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩

theorem csub0_alg (X : Cx) : Eqv (X + -X) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [X.re, X.im]
    (e1 := (.add (.var 0) (.neg (.var 0))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [X.re, X.im]
    (e1 := (.add (.var 1) (.neg (.var 1))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩

theorem xz_alg (X I Z : Cx) : Eqv ((X * I) * Z) (X * (Z * I)) :=
  ⟨RE.eqv [X.re, X.im, I.re, I.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [X.re, X.im, I.re, I.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem ke_alg (K E F : Cx) : Eqv ((K * E) * F) (K * (E * F)) :=
  ⟨RE.eqv [K.re, K.im, E.re, E.im, F.re, F.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [K.re, K.im, E.re, E.im, F.re, F.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem ab4_alg (A B C D : Cx) : Eqv ((A + B) + -(C + D)) ((A + -C) + (B + -D)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7))))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem sub0_alg (X Y : Cx) : Eqv (X + -Y) ((X + -Y) + -(ofR (R.ofQ 0))) :=
  ⟨RE.eqv [X.re, X.im, Y.re, Y.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.const 0)))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [X.re, X.im, Y.re, Y.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.const 0)))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem twice_alg (w w' : Cx) : Eqv (w' + w') ((w + w) + ((w' + w') + -(w + w))) :=
  ⟨RE.eqv [w'.re, w'.im, w.re, w.im]
    (e1 := (.add (.var 0) (.var 0)))
    (e2 := (.add (.add (.var 2) (.var 2)) (.add (.add (.var 0) (.var 0)) (.neg (.add (.var 2) (.var 2)))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [w'.re, w'.im, w.re, w.im]
    (e1 := (.add (.var 1) (.var 1)))
    (e2 := (.add (.add (.var 3) (.var 3)) (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 3) (.var 3)))))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem twosub_alg (w w' : Cx) : Eqv ((w' + w') + -(w + w)) ((w' + -w) + (w' + -w)) :=
  ⟨RE.eqv [w'.re, w'.im, w.re, w.im]
    (e1 := (.add (.add (.var 0) (.var 0)) (.neg (.add (.var 2) (.var 2)))))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [w'.re, w'.im, w.re, w.im]
    (e1 := (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 3) (.var 3)))))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3))))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem dz_alg (z : Cx) : Eqv z (ofR (R.ofQ 1) + (z + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [z.re, z.im]
    (e1 := (.var 0))
    (e2 := (.add (.const 1) (.add (.var 0) (.neg (.const 1))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [z.re, z.im]
    (e1 := (.var 1))
    (e2 := (.add (.const 0) (.add (.var 1) (.neg (.const 0))))) fun v => by first | qr2 | qrh2 | qringc⟩


/-- Within `1/2` of `1` lies in the log domain. -/
theorem near_one_LD {z : Cx} (h : R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1))) : LD 1 2 z :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le _) h)) (neg_abs_le _)))
        (R.le_of_eqv (RE.eqv [z.re] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
          fun v => by qringc))),
   R.le_of_eqv_of_le (norm_respects (dz_alg z)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add one_le_mq1 h) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))))⟩

/-- `ζ_C` within `1/2` of `1` for `Re s ≥ σ₀`. -/
theorem zetaC_near {j S k : Nat} {s : Cx} (hC : CDom j S k s) (hs : ZHalf 0 s) (h : R.Le (R.ofQ (mq sig0)) s.re) :
    R.Le (norm (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩ + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1)) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (zeta_eqv_zetaC hs hC.1.1 hC.1.2 _)) (eqv_refl _)))
    (zeta_near_one hs h)

/-- The step size for `L` to move by at most `1/4`. -/
abbrev LW3 (j S e' S' : Nat) : Nat := (lgK (2 * j + 1) S + lgK e' S' + 4) * (7 + 1) + SxW j S 7

/-- **`L` moves by at most `1/4` over steps of size `1/(W₀+1)`.** -/
theorem Lxi_close3 {j S e' S' : Nat} {u w w' : Cx} (hU : R.Le (norm u) (R.ofQ (mq 1))) (h1 : LD (2 * j + 1) S w)
    (h1' : LD (2 * j + 1) S w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e' S' (u * (w' + -hf)))
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (hZ' : R.Le (R.ofQ (mq Z0)) (norm w'))
    (h : R.Le (norm (w + -w')) (R.ofQ (invSucc (LW3 j S e' S')))) :
    R.Le (norm (Lxi u w h1 h2 hZ + -Lxi u w' h1' h2' hZ')) (R.ofQ (invSucc 3)) := by
  have ha := lg_lip h1' h1
  have hb : R.Le (norm (lgD e' S' _ h2 + -lgD e' S' _ h2')) (R.ofQ (mq (lgK e' S')) * (R.ofQ (mq 1) * norm (w + -w'))) :=
    R.le_trans (lg_lip h2' h2) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le
      (norm_respects (eqv_trans (usub_alg _ _ _) (mul_respects (eqv_refl _) (sc_shift_alg _ _ _))))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hU (norm_nonneg _)))))
  have hc : R.Le (norm (-(w * ofR R.lpi) + -(-(w' * ofR R.lpi)))) (norm (w + -w') * R.ofQ (mq 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (negmul_sub_alg _ _ _)) (norm_neg _))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) norm_lpi_le))
  have hd := Sx_close h1.1 h1'.1 hZ hZ' h1.2 h1'.2 7 (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have hlin : R.Le (R.ofQ (mq (lgK (2 * j + 1) S)) * norm (w + -w') +
      R.ofQ (mq (lgK e' S')) * (R.ofQ (mq 1) * norm (w + -w')) + norm (w + -w') * R.ofQ (mq 4)) (R.ofQ (invSucc 7)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (w + -w')]
      (e1 := .add (.add (.mul (.const (mq (lgK (2 * j + 1) S))) (.var 0))
        (.mul (.const (mq (lgK e' S'))) (.mul (.const (mq 1)) (.var 0)))) (.mul (.var 0) (.const (mq 4))))
      (e2 := .mul (.const (mq (lgK (2 * j + 1) S + lgK e' S' + 4))) (.var 0)) fun v => by
        generalize lgK (2 * j + 1) S = A; generalize lgK e' S' = B; qringc)) ?_
    exact small_mul (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  refine R.le_of_eqv_of_le (norm_respects (l4_alg _ _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add ha hb)) hc) hlin)) hd) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double 3))))))


/-! ## The right side of the contour -/

theorem vp_sig {x a b s : Q} (hσ : Q.Le (mq sig0) (x + x)) :
    R.Le (R.ofQ (mq sig0)) (vp x a b (R.ofQ s) + vp x a b (R.ofQ s)).re :=
  R.le_trans (R.ofQ_le hσ) (R.le_of_eqv (R.eqv_symm R.ofQ_add))

theorem vp_ZH {x a b s : Q} (hσ : Q.Le (mq sig0) (x + x)) : ZHalf 0 (vp x a b (R.ofQ s) + vp x a b (R.ofQ s)) :=
  R.le_trans (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc sig0; decide)))
    (vp_sig hσ)

theorem vp_zLD {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) {s : Q} (h1 : Q.Le r.y1 s)
    (h2 : Q.Le s r.y2) :
    LD 1 2 (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s))
      (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)).1.1 (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)).1.2
      ⟨k, (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)).2⟩) :=
  near_one_LD (zetaC_near (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)) (vp_ZH hσ) (vp_sig hσ))

/-- The principal logarithm of `ζ(2w)` on the right side. -/
abbrev zlogR {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) (s : Q) (h1 : Q.Le r.y1 s)
    (h2 : Q.Le s r.y2) : Cx :=
  lgD 1 2 _ (vp_zLD hM h14 hk hσ h1 h2)

theorem inv_one_eqv (a : Apart0 (ofR (R.ofQ 1))) : Eqv (inv (ofR (R.ofQ 1)) a) (ofR (R.ofQ 1)) :=
  inv_unique (mul_inv _ a) one11_alg

/-- The constant path `1`. -/
theorem one_derivI (a b : Q) : HasDerivI (fun _ => ofR (R.ofQ 1)) (fun _ => ofR (R.ofQ 0)) a b (fun k => k) :=
  fun _ _ _ _ _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (one_d_alg _)))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.abs_nonneg _))

theorem one_low (t : R) : R.Le (R.ofQ (invSucc 0)) (norm ((fun _ => ofR (R.ofQ 1)) t)) :=
  R.le_trans (R.ofQ_le (invSucc_le_one 0)) (R.le_of_eqv (R.eqv_symm norm_ofR_one))

theorem zero_uci (M : Nat) : UCI (fun t => (fun _ => ofR (R.ofQ 0)) t * inv ((fun _ => ofR (R.ofQ 1)) t) ⟨0, one_low t⟩) M
    (fun k => k) :=
  fun _ x _ _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (csub0_alg (ofR (R.ofQ 0) * inv (ofR (R.ofQ 1)) ⟨0, one_low x⟩))))
    (R.ofQ_le (invSucc_nonneg _))

theorem norm_zero_le0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)) (R.ofQ_le (ofInt_nonneg 0))

/-- The step size on the right side. -/
abbrev RW (M k : Nat) : Nat :=
  LW3 1 (M + M) 1 (M + M + 1) + (lgK 1 2 * zLip (2 * 1 + 1) ((M + M) + (M + M)) k * 2) * (3 + 1) + 31

/-- **The right side far out: `∫ ξ'/ξ = ΔL + Δ log ζ`**, the principal logarithm of `ζ(2w)` being
  continuous with `|ζ − 1| ≤ 1/2` there -- no derivative of `ζ` needed. -/
theorem xi_rgt_far {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 r.y1 r.y2 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) :
    Eqv (rRgt ((xiHolo hM).ucs (E' + 1)).2 hM)
      (dLR hM h14 hk he hZ + (zlogR hM h14 hk hσ r.y2 (Q.le_of_lt r.hy) (Q.le_refl _) +
        -zlogR hM h14 hk hσ r.y1 (Q.le_refl _) (Q.le_of_lt r.hy))) := by
  have hx1 := Q.le_of_lt r.hx
  have hk' : ∀ t, Eqv (wF Xi Xid (E' + 1) (vp r.x2 r.y1 r.y2 t) * cI)
      ((Xid (vp r.x2 r.y1 r.y2 t) * cI) * inv (Xi (vp r.x2 r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have hgu1 := uci_congr (vp_uci ((xiHolo hM).ucs (E' + 1)).2 hx1 (Q.le_refl _) M) hk'
  have FDs := fun (s : Q) (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) => vp_FD hM hM.x2 h14 hk h1 h2
  have P := log_ratio_K (γ1 := fun t => Xi (vp r.x2 r.y1 r.y2 t)) (γ1' := fun t => Xid (vp r.x2 r.y1 r.y2 t) * cI)
    (B1 := (xiHolo hM).B) (B1' := (xiHolo hM).B') (B2 := 1) (B2' := 0)
    ((vp_derivI (xiHolo hM).der (xiHolo hM).eF hx1 (Q.le_refl _)).sub (Q.le_refl _) (Q.le_refl _))
    (fun _ _ e => Xi_respects (vp_resp _ _ _ e)) hlow
    (fun t => (xiHolo hM).bF _ (vp_in r hx1 (Q.le_refl _) t))
    (fun t => R.le_trans (norm_mul_cI _) ((xiHolo hM).bF' _ (vp_in r hx1 (Q.le_refl _) t))) hgu1
    (fun _ _ e => mul_respects (mul_respects (Xid_respects (vp_resp _ _ _ e)) (eqv_refl cI))
      (inv_resp (Xi_respects (vp_resp _ _ _ e)) _ _))
    (one_derivI r.y1 r.y2) (fun _ _ _ => eqv_refl _) one_low (fun _ => one_le_mq1) (fun _ => norm_zero_le0)
    (zero_uci M) (fun _ _ _ => eqv_refl _) r.hy hM.y1 hM.y2 hM1
    (fun s h1 h2 => Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ s)) ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) + zlogR hM h14 hk hσ s h1 h2)
    (fun s t h1 h2 h3 h4 hst => add_respects (Lxi_respects (vp_resp _ _ _ (R.ofQ_eqv hst)) _ _ _ _ _ _)
      (lg_resp _ _ (zetaC_resp (FD_cdom (FDs s h1 h2)) (FD_cdom (FDs t h3 h4)) (add_respects (vp_resp _ _ _ (R.ofQ_eqv hst)) (vp_resp _ _ _ (R.ofQ_eqv hst))))))
    (W0 := RW M k) ?_ (BL := BLx 1 (M + M) 1 (M + M + 1) + lgK 1 2 * (2 + 1))
    (fun s h1 h2 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (Lxi_bd (by omega) (by omega) _ _ _)
      (lgD_bdN _ (by omega))) (R.le_of_eqv (mq_addR _ _))))
    ((ofR (R.ofQ 2) * ofR (R.ofQ 1) * (Gam (2 * 0 + 1) Z0 (ofR (R.ofQ (mq Z0))) w0_re w0_norm *
      exp (-Sx (ofR (R.ofQ (mq Z0))) w0_re w0_Z)))) ?_
  · -- the integral of the constant path vanishes, and the left side is the side integral
    have h0 : Eqv (intI _ (zero_uci M) hM.y1 hM.y2) (ofR (R.ofQ 0)) :=
      eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 0)) M) _ _ hM.y1 hM.y2 fun t => zmul_alg _)
        (eqv_trans (intI_const (ofR (R.ofQ 0)) hM1 hM.y1 hM.y2) (zmul_alg _))
    refine eqv_trans (intI_congr _ hgu1 _ _ hM.y1 hM.y2 hk') (eqv_trans (of_sub_eqv P) ?_)
    exact eqv_trans (add_respects h0 (ab4_alg _ _ _ _)) (zero_add' _)
  · intro s t h1 h2 h3 h4 hst
    have hd : R.Le (norm (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))) (R.ofQ (invSucc (RW M k))) :=
      R.le_trans (norm_vp_sub _ _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _))) (R.ofQ_le hst))
    have hA := Lxi_close3 one_le_mq1 ⟨(FDs t h3 h4).1, (FDs t h3 h4).2.1⟩ ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LD1 hM hM.x2 he h3 h4) (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) (vp_Z hZ) (R.le_trans hd (R.ofQ_le (invSucc_anti
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    have hd31 : R.Le (norm (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))) (R.ofQ (invSucc 31)) :=
      R.le_trans hd (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
    have hh : R.Le (norm ((vp r.x2 r.y1 r.y2 (R.ofQ t) + vp r.x2 r.y1 r.y2 (R.ofQ t)) +
        -(vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s))))
        (norm (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s)) +
          norm (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))) :=
      R.le_of_eqv_of_le (norm_respects (twosub_alg _ _)) (norm_add_le _ _)
    have hh15 := R.le_trans hh (R.le_trans (R.add_le_add hd31 hd31) (R.le_of_eqv (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (invSucc_double 15)))))
    have Cs := FD_cdom (FDs s h1 h2)
    have Ct := FD_cdom (FDs t h3 h4)
    have Csh := CDom_respects (twice_alg (vp r.x2 r.y1 r.y2 (R.ofQ s)) (vp r.x2 r.y1 r.y2 (R.ofQ t))) Ct
    have hz := zetaC_lip Cs Csh hh15
    have hzt : Eqv (zetaC (2 * 1 + 1) ((M + M) + (M + M)) _ Ct.1.1 Ct.1.2 ⟨k, Ct.2⟩)
        (zetaC (2 * 1 + 1) ((M + M) + (M + M)) _ Csh.1.1 Csh.1.2 ⟨k, Csh.2⟩) :=
      zetaC_resp Ct Csh (twice_alg _ _)
    have hB : R.Le (norm (zlogR hM h14 hk hσ t h3 h4 + -zlogR hM h14 hk hσ s h1 h2)) (R.ofQ (invSucc 3)) := by
      refine R.le_trans (lg_lip (vp_zLD hM h14 hk hσ h1 h2) (vp_zLD hM h14 hk hσ h3 h4)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_of_eqv_of_le (norm_respects (add_respects hzt (eqv_refl _))) hz)) ?_)
      refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_of_eqv_of_le (norm_respects (twosub_alg _ _)) (norm_add_le _ _)))) ?_
      refine R.le_trans (R.le_of_eqv (RE.eqv [norm (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))]
        (e1 := .mul (.const (mq (lgK 1 2))) (.mul (.const (mq (zLip (2 * 1 + 1) ((M + M) + (M + M)) k))) (.add (.var 0) (.var 0))))
        (e2 := .mul (.const (mq (lgK 1 2 * zLip (2 * 1 + 1) ((M + M) + (M + M)) k * 2))) (.var 0)) fun v => by
          generalize lgK 1 2 = A; generalize zLip (2 * 1 + 1) ((M + M) + (M + M)) k = B; qringc)) ?_
      exact small_mul (R.le_trans hd (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))))
    exact R.le_of_eqv_of_le (norm_respects (ab4_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add hA hB) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double 1))))))
  · intro s h1 h2
    have C := FD_cdom (FDs s h1 h2)
    have hLD := vp_zLD hM h14 hk hσ h1 h2
    have hx := xi_ratio one11_alg (FDs s h1 h2) (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) w0_re w0_norm w0_Z
      (apart_of_re hLD.1)
    have ez := Cx.exp_log _ (R.posBound_of_ge 1 hLD.1)
    refine eqv_trans (mul_respects (eqv_refl _) (inv_one_eqv _)) (eqv_trans (mul_one_eqv _) ?_)
    have hXZ : Eqv ((Xi (vp r.x2 r.y1 r.y2 (R.ofQ s)) * inv (zetaC (2 * 1 + 1) ((M + M) + (M + M))
        (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)) C.1.1 C.1.2 ⟨k, C.2⟩) (apart_of_re hLD.1)) *
        zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)) C.1.1 C.1.2
          ⟨k, C.2⟩) (Xi (vp r.x2 r.y1 r.y2 (R.ofQ s))) :=
      eqv_trans (xz_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ _)) (mul_one_eqv _))
    refine eqv_trans (eqv_symm hXZ) ?_
    exact eqv_trans (mul_respects hx (eqv_symm ez)) (eqv_trans (ke_alg _ _ _) (mul_respects (eqv_refl _)
      (eqv_symm (exp_add _ _))))

/-- **The `ζ` part of the right side is bounded**: `|Im Δ log ζ| ≤ π`. -/
theorem zlogR_im_bd {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) :
    R.Le (R.abs (zlogR hM h14 hk hσ r.y2 (Q.le_of_lt r.hy) (Q.le_refl _) +
      -zlogR hM h14 hk hσ r.y1 (Q.le_refl _) (Q.le_of_lt r.hy)).im) (R.piHalf + R.piHalf) :=
  R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_arctan_le_piHalf _)
    (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_arctan_le_piHalf _)))

end Cx


end TDLean.Constructive
