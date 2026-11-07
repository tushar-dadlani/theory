/-
  TDLean.PureReal.CKnDesc308 -- **H164: Kneser's descent step, with no axioms at all** (the parts of
  `TDLean.Constructive.CxKnDesc` the height-308 chain uses): for `p = b₀ + b₁w + ⋯` with `|b₀|² = c₀ > 0`, a scale `τ`
  and an index `k` with `A_k = |b_k|²τᵏ ∈ [ℓc₀, c₀]` dominating every other `A_j` by a factor `D`, the point
  `z = (−α b₀/b_k)^{1/k}`, `α = √(A_k/c₀)`, has `b_k zᵏ = −αb₀`, `|z|² ≤ τ`, and `|p(z)|² ≤ (1 − ℓ/2) c₀`
  (`C.kn_descent`). Tools: `α|x + y|² ≤ α(1+α)|x|² + (1+α)|y|²` (`C.ns_split`), `|Σ_{j ≤ N} g_j|² ≤ 2ᴺ Σ |g_j|²`
  (`C.ns_dsum`), and `σᵏ ≤ τᵏ ⇒ σ ≤ τ` for `σ = |e^w|²` through `exp` (`C.ns_exp_le`).

  Guards: `TDLean/Audit/PureRealWave204.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CKnSel308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-- `(eˣ)ᵐ = e^{mx}` for reals. -/
theorem kd308_re1 (v0 : Q) :
    Q.Eqv ((qn 0) * (v0)) (0) := by pring

theorem R.pw_expK (x : R) : ∀ m, R.Eqv (R.pw (R.exp x) m) (R.exp (R.ofQ (qn m) * x))
  | 0 => R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0)
      fun v => kd308_re1 (v 0))) R.exp_zero)
  | m + 1 => R.eqv_trans (R.mul_respects (R.pw_expK x m) (R.eqv_refl _)) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.exp_respects (RE.eqv [x] (e1 := .add (.mul (.const (qn m)) (.var 0)) (.var 0))
        (e2 := .mul (.const (qn (m + 1))) (.var 0)) fun v => by show Q.Eqv (((qn m) * (v 0)) + (v 0)) ((qn (m + 1)) * (v 0)); generalize v 0 = v0; pring)))

/-- **`(eᶜ)^{k+1} ≤ (eᵇ)^{k+1}` gives `eᶜ ≤ eᵇ`.** -/
theorem kd308_re2 (v0 : Q) (k : Nat) :
    Q.Eqv (v0) ((invSucc k) * ((qn (k + 1)) * (v0))) := by pring

theorem kd308_re3 (v0 : Q) (k : Nat) :
    Q.Eqv ((invSucc k) * ((qn (k + 1)) * (v0))) (v0) := by pring

theorem R.exp_pw_leK {c b : R} (k : Nat) (h : R.Le (R.pw (R.exp c) (k + 1)) (R.pw (R.exp b) (k + 1))) :
    R.Le (R.exp c) (R.exp b) := by
  have h1 := R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.eqv_symm (R.pw_expK c (k + 1))))
    (R.le_trans h (R.le_of_eqv (R.pw_expK b (k + 1)))))
  refine R.exp_mono (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg k)) h1)
    (R.le_of_eqv ?_)))
  · exact RE.eqv [c] (e1 := .var 0) (e2 := .mul (.const (invSucc k)) (.mul (.const (qn (k + 1))) (.var 0)))
      fun v => kd308_re2 (v 0) k
  · exact RE.eqv [b] (e1 := .mul (.const (invSucc k)) (.mul (.const (qn (k + 1))) (.var 0))) (e2 := .var 0)
      fun v => kd308_re3 (v 0) k

namespace C

/-- **`σᵏ ≤ τᵏ ⇒ σ ≤ τ`** for `σ = |e^w|²` and `τ > 0`. -/
theorem ns_exp_le (w : C) {τ : R} (hτ : R.PosBound τ) (k : Nat)
    (h : R.Le (R.pw (normSq (cexp w)) (k + 1)) (R.pw τ (k + 1))) : R.Le (normSq (cexp w)) τ := by
  have e1 := normSq_exp w
  have e2 := R.exp_log τ hτ
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.exp_pw_leK k ?_) (R.le_of_eqv e2))
  exact R.le_trans (R.le_of_eqv (R.pw_respects (R.eqv_symm e1) _)) (R.le_trans h
    (R.le_of_eqv (R.pw_respects (R.eqv_symm e2) _)))

/-- **`α|x + y|² ≤ α(1+α)|x|² + (1+α)|y|²`** for `α ≥ 0`. -/
theorem ns_split {α : R} (hα : R.Le (R.ofQ 0) α) (x y : C) :
    R.Le (α * normSq (x + y)) (α * (R.ofQ 1 + α) * normSq x + (R.ofQ 1 + α) * normSq y) := by
  have sq := R.add_le_add (R.mul_self_nonneg (α * x.re + -y.re)) (R.mul_self_nonneg (α * x.im + -y.im))
  change R.Le (α * ((x.re + y.re) * (x.re + y.re) + (x.im + y.im) * (x.im + y.im))) _
  change R.Le _ (α * (R.ofQ 1 + α) * (x.re * x.re + x.im * x.im) + (R.ofQ 1 + α) * (y.re * y.re + y.im * y.im))
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [α, x.re, x.im, y.re, y.im]
    (e1 := .mul (.var 0) (.add (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3)))
      (.mul (.add (.var 2) (.var 4)) (.add (.var 2) (.var 4)))))
    (e2 := .add (.add (.mul (.mul (.var 0) (.add (.const 1) (.var 0))) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
      (.mul (.add (.const 1) (.var 0)) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))))
      (.neg (.add (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.var 3))) (.add (.mul (.var 0) (.var 1)) (.neg (.var 3))))
        (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.var 4))) (.add (.mul (.var 0) (.var 2)) (.neg (.var 4)))))))
    (by decide +kernel))) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg sq)) (R.le_of_eqv ?_))
  exact RE.eqvQ [α, x.re, x.im, y.re, y.im]
    (e1 := .add (.add (.mul (.mul (.var 0) (.add (.const 1) (.var 0))) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
      (.mul (.add (.const 1) (.var 0)) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))))
      (.neg (.add (.const 0) (.const 0))))
    (e2 := .add (.mul (.mul (.var 0) (.add (.const 1) (.var 0))) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
      (.mul (.add (.const 1) (.var 0)) (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))) (by decide +kernel)

/-- `|x + y|² ≤ 2|x|² + 2|y|²`. -/
theorem kd308_re4 (v0 v1 : Q) :
    Q.Eqv ((((1) * ((1) + (1))) * (v0)) + (((1) + (1)) * (v1))) (((qn 2) * (v0)) + ((qn 2) * (v1))) := by pring

theorem ns_add2 (x y : C) :
    R.Le (normSq (x + y)) (R.ofQ (qn 2) * normSq x + R.ofQ (qn 2) * normSq y) := by
  have h := ns_split (R.ofQ_le (by decide) : R.Le (R.ofQ 0) (R.ofQ 1)) x y
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [normSq (x + y)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    (by decide +kernel))) (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [normSq x, normSq y]
    (e1 := .add (.mul (.mul (.const 1) (.add (.const 1) (.const 1))) (.var 0)) (.mul (.add (.const 1) (.const 1)) (.var 1)))
    (e2 := .add (.mul (.const (qn 2)) (.var 0)) (.mul (.const (qn 2)) (.var 1))) fun v => kd308_re4 (v 0) (v 1)

/-- **`|Σ_{j ≤ N} g_j|² ≤ 2ᴺ Σ_{j ≤ N} |g_j|²`.** -/
theorem kd308_re5 (v0 : Q) :
    Q.Eqv (v0) ((qn 1) * (v0)) := by pring

theorem two_le_pow (N : Nat) : 2 ≤ 2 ^ (N + 1) := by
  rw [Nat.pow_succ]
  have := Nat.mul_le_mul_right 2 (npow_pos (Nat.le_succ 1) N)
  rwa [Nat.one_mul] at this

theorem ns_dsum (g : Nat → C) : ∀ N,
    R.Le (normSq (dsum g N)) (R.ofQ (qn (2 ^ N)) * R.sumR (fun j => normSq (g j)) N)
  | 0 => R.le_of_eqv (RE.eqv [normSq (g 0)] (e1 := .var 0) (e2 := .mul (.const (qn (2 ^ 0))) (.var 0))
      fun v => kd308_re5 (v 0))
  | N + 1 => by
    have ih := ns_dsum g N
    have h2 : R.Le (R.ofQ (qn 2)) (R.ofQ (qn (2 ^ (N + 1)))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (two_le_pow N)))
    refine R.le_trans (ns_add2 _ _) (R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) ih)
      (R.mul_le_mul_right_r h2 (normSq_nonneg _))) (R.le_of_eqv ?_))
    show R.Eqv _ (R.ofQ (qn (2 ^ (N + 1))) * (R.sumR (fun j => normSq (g j)) N + normSq (g (N + 1))))
    rw [Nat.pow_succ]
    exact RE.eqv [R.sumR (fun j => normSq (g j)) N, normSq (g (N + 1))]
      (e1 := .add (.mul (.const (qn 2)) (.mul (.const (qn (2 ^ N))) (.var 0))) (.mul (.const (qn (2 ^ N * 2))) (.var 1)))
      (e2 := .mul (.const (qn (2 ^ N * 2))) (.add (.var 0) (.var 1))) fun v => by
        show Q.Eqv (qn 2 * (qn (2 ^ N) * v 0) + qn (2 ^ N * 2) * v 1) (qn (2 ^ N * 2) * (v 0 + v 1))
        generalize v 0 = a; generalize v 1 = b; generalize 2 ^ N = P; pring

/-! ## The size `α` of the cancellation -/

theorem le_mul_inv {a b c : R} (hc : R.PosBound c) (h : R.Le (a * c) b) : R.Le a (b * R.inv c hc) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_right_r h (R.inv_nonneg hc))
  exact R.eqv_symm (R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv c hc))
    (RE.eqvQ [a] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))))

theorem mul_inv_le {a b c : R} (hc : R.PosBound c) (h : R.Le a (b * c)) : R.Le (a * R.inv c hc) b := by
  refine R.le_trans (R.mul_le_mul_right_r h (R.inv_nonneg hc)) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv c hc))
    (RE.eqvQ [b] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel)))

/-- **`α = √(A/c₀)`**. -/
def knα {A c0 : R} {eℓ e0 : Nat} (hc0 : R.Le (R.ofQ (invSucc e0)) c0) (h1 : R.Le (R.ofQ (invSucc eℓ) * c0) A) : R :=
  R.sqrtP (A * R.inv c0 (R.posBound_of_ge e0 hc0)) (R.posBound_of_ge eℓ (le_mul_inv _ h1))

theorem sqrt_facts {r : R} (hr : R.PosBound r) {eℓ : Nat} (hr1 : R.Le (R.ofQ (invSucc eℓ)) r)
    (hr2 : R.Le r (R.ofQ 1)) :
    R.Le (R.ofQ (invSucc eℓ)) (R.sqrtP r hr) ∧ R.Le (R.sqrtP r hr) (R.ofQ 1) ∧ R.Le (R.ofQ 0) (R.sqrtP r hr) := by
  have hl : R.Le (R.log r hr) (R.ofQ 0) :=
    R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log r hr)) (R.le_trans hr2 (R.le_of_eqv (R.eqv_symm R.exp_zero))))
  have hle1 : R.Le (R.sqrtP r hr) (R.ofQ 1) :=
    R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left (R.ofQ_le (by decide)) hl)
      (R.le_of_eqv (RE.eqvQ [R.ofQ (invSucc 1)]
      (e1 := .mul (.var 0) (.const 0))
      (e2 := .const 0)
      (by decide +kernel))))) (R.le_of_eqv R.exp_zero)
  refine ⟨?_, hle1, (R.exp_nonneg _)⟩
  refine R.le_trans hr1 (R.le_trans (R.le_of_eqv (R.eqv_symm (R.sqrtP_sq r hr))) (R.le_trans
    (R.mul_le_mul_left (R.exp_nonneg _) hle1) (R.le_of_eqv (RE.eqvQ [R.sqrtP r hr] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) (by decide +kernel)))))

/-- `α² = A/c₀` and `ℓ ≤ α ≤ 1`. -/
theorem knα_spec {A c0 : R} {eℓ e0 : Nat} (hc0 : R.Le (R.ofQ (invSucc e0)) c0)
    (h1 : R.Le (R.ofQ (invSucc eℓ) * c0) A) (h2 : R.Le A c0) :
    R.Eqv (knα hc0 h1 * knα hc0 h1) (A * R.inv c0 (R.posBound_of_ge e0 hc0)) ∧
      R.Le (R.ofQ (invSucc eℓ)) (knα hc0 h1) ∧ R.Le (knα hc0 h1) (R.ofQ 1) ∧ R.Le (R.ofQ 0) (knα hc0 h1) := by
  have hr2 : R.Le (A * R.inv c0 (R.posBound_of_ge e0 hc0)) (R.ofQ 1) :=
    mul_inv_le _ (R.le_trans h2 (R.le_of_eqv (RE.eqvQ [c0] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (by decide +kernel))))
  have f := sqrt_facts (R.posBound_of_ge eℓ (le_mul_inv _ h1)) (le_mul_inv _ h1) hr2
  exact ⟨R.sqrtP_sq _ _, f.1, f.2.1, f.2.2⟩

/-! ## The root `z` -/

theorem R.cancel_mul {x y c : R} (hc : R.PosBound c) (h : R.Eqv (x * c) (y * c)) : R.Eqv x y := by
  have e : ∀ u : R, R.Eqv u (u * c * R.inv c hc) := fun u => R.eqv_symm (R.eqv_trans (R.mul_assoc _ _ _)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv c hc)) (RE.eqvQ [u] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) (by decide +kernel))))
  exact R.eqv_trans (e x) (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) (R.eqv_symm (e y)))

/-- The target `t = −α b₀ / b_k`. -/
def knT (α : R) (b0 bk : C) (abk : Apart0 bk) : C := -(ofR α * b0) * invA bk abk

theorem bx_alg (b X J : C) : Eqv (b * (X * J)) (X * (b * J)) := ⟨RE.eqvQ [b.re, b.im, X.re, X.im, J.re, J.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) (by decide +kernel),
    RE.eqvQ [b.re, b.im, X.re, X.im, J.re, J.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) (by decide +kernel)⟩
theorem tb_alg (A B J K : C) : Eqv ((-(A * B) * J) * K) (-(A * B) * (J * K)) := ⟨RE.eqvQ [A.re, A.im, B.re, B.im, J.re, J.im, K.re, K.im]
      (e1 := (.add (.mul (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.var 4)) (.neg (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.var 5)) (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 4))) (.var 7)))))
      (e2 := (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (by decide +kernel),
    RE.eqvQ [A.re, A.im, B.re, B.im, J.re, J.im, K.re, K.im]
      (e1 := (.add (.mul (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.var 4)) (.neg (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.var 5)) (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 4))) (.var 6))))
      (e2 := (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (by decide +kernel)⟩

/-- **`b_k t = −α b₀`.** -/
theorem knT_bk (α : R) (b0 bk : C) (abk : Apart0 bk) : Eqv (bk * knT α b0 bk abk) (-(ofR α * b0)) :=
  eqv_trans (bx_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_invA bk abk)) (mul_one_eqv _))

theorem normSq_negK (z : C) : R.Eqv (normSq (-z)) (normSq z) :=
  RE.eqvQ [z.re, z.im] (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.neg (.var 1)) (.neg (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (by decide +kernel)

theorem normSq_ofRK (a : R) : R.Eqv (normSq (ofR a)) (a * a) :=
  RE.eqvQ [a] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.const 0) (.const 0))) (e2 := .mul (.var 0) (.var 0))
    (by decide +kernel)

/-- **`|t|² |b_k|² = α² |b₀|²`.** -/
theorem knT_normSq (α : R) (b0 bk : C) (abk : Apart0 bk) :
    R.Eqv (normSq (knT α b0 bk abk) * normSq bk) (α * α * normSq b0) := by
  refine R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects (eqv_trans (tb_alg _ _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_invA bk abk))) (mul_one_eqv _))))
    (R.eqv_trans (normSq_negK _) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofRK α) (R.eqv_refl _)))))

/-! ## Splitting off the terms `0` and `k` -/

/-- The terms `0` and `k` only. -/
def selT (k : Nat) (f : Nat → C) (j : Nat) : C := if j = 0 ∨ j = k then f j else ofR (R.ofQ 0)

/-- All terms but `0` and `k`. -/
def mskT (k : Nat) (f : Nat → C) (j : Nat) : C := if j = 0 ∨ j = k then ofR (R.ofQ 0) else f j

theorem sel_msk (k : Nat) (f : Nat → C) (j : Nat) : Eqv (f j) (selT k f j + mskT k f j) := by
  unfold selT mskT
  by_cases h : j = 0 ∨ j = k
  · rw [if_pos h, if_pos h]; exact eqv_symm (pi6 _)
  · rw [if_neg h, if_neg h]; exact eqv_symm (pi1 _)

theorem dsum_sel {k : Nat} (hk : 1 ≤ k) (f : Nat → C) :
    ∀ N, Eqv (dsum (selT k f) N) (f 0 + if k ≤ N then f k else ofR (R.ofQ 0))
  | 0 => by
    show Eqv (selT k f 0) _
    unfold selT; rw [if_pos (Or.inl rfl), if_neg (fun h => Nat.not_succ_le_zero 0 (Nat.le_trans hk h))]; exact eqv_symm (pi6 _)
  | N + 1 => by
    have ih := dsum_sel hk f N
    show Eqv (dsum (selT k f) N + selT k f (N + 1)) _
    unfold selT
    by_cases hN : N + 1 = k
    · rw [if_pos (Or.inr hN)]
      rw [if_neg (show ¬ k ≤ N from fun h => by rw [← hN] at h; exact Nat.not_succ_le_self N h)] at ih
      rw [if_pos (Nat.le_of_eq hN.symm), hN]
      exact eqv_trans (add_respects ih (eqv_refl _)) (add_respects (pi6 _) (eqv_refl _))
    · rw [if_neg (show ¬ (N + 1 = 0 ∨ N + 1 = k) from fun h => h.elim (fun e => Nat.noConfusion e) hN)]
      by_cases hkN : k ≤ N
      · rw [if_pos hkN] at ih; rw [if_pos (Nat.le_succ_of_le hkN)]
        exact eqv_trans (add_respects ih (eqv_refl _)) (pi6 _)
      · rw [if_neg hkN] at ih
        rw [if_neg (show ¬ k ≤ N + 1 from fun h => by
          rcases Nat.eq_or_lt_of_le h with e | e
          · exact hN e.symm
          · exact hkN (Nat.le_of_lt_succ e))]
        exact eqv_trans (add_respects ih (eqv_refl _)) (pi6 _)

/-- **`Σ_{j ≤ N} f j = f 0 + f k + Σ_{j ≠ 0, k} f j`** for `1 ≤ k ≤ N`. -/
theorem dsum_split0k {k N : Nat} (hk : 1 ≤ k) (hkN : k ≤ N) (f : Nat → C) :
    Eqv (dsum f N) (f 0 + f k + dsum (mskT k f) N) := by
  refine eqv_trans (dsum_respects (sel_msk k f) N) (eqv_trans (dsum_add' _ _ N) (add_respects ?_ (eqv_refl _)))
  have := dsum_sel hk f N
  rw [if_pos hkN] at this
  exact this

theorem kd308_re6 (v0 : Q) :
    Q.Eqv (v0) ((qn (0 + 1)) * (v0)) := by pring

theorem R.sumR_constRK (c : R) : ∀ N, R.Eqv (R.sumR (fun _ => c) N) (R.ofQ (qn (N + 1)) * c)
  | 0 => RE.eqv [c] (e1 := .var 0) (e2 := .mul (.const (qn (0 + 1))) (.var 0)) fun v => kd308_re6 (v 0)
  | N + 1 => R.eqv_trans (R.add_respects (R.sumR_constRK c N) (R.eqv_refl _)) (RE.eqv [c]
      (e1 := .add (.mul (.const (qn (N + 1))) (.var 0)) (.var 0)) (e2 := .mul (.const (qn (N + 1 + 1))) (.var 0))
      fun v => by show Q.Eqv (((qn (N + 1)) * (v 0)) + (v 0)) ((qn (N + 1 + 1)) * (v 0)); generalize v 0 = v0; pring)

/-- `Σ |masked terms|² ≤ (N+1)·c` when every unmasked term has `|·|² ≤ c`. -/
theorem msk_sum_le {k N : Nat} {f : Nat → C} {c : R} (hc : R.Le (R.ofQ 0) c)
    (h : ∀ j, j ≤ N → j ≠ 0 → j ≠ k → R.Le (normSq (f j)) c) :
    R.Le (R.sumR (fun j => normSq (mskT k f j)) N) (R.ofQ (qn (N + 1)) * c) := by
  refine R.le_trans (R.sumR_le (c := fun _ => c) fun j hj => ?_) (R.le_of_eqv ?_)
  · unfold mskT
    by_cases hjk : j = 0 ∨ j = k
    · rw [if_pos hjk]; exact R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .add (.mul (.const 0) (.const 0))
        (.mul (.const 0) (.const 0))) (e2 := .const 0) (by decide +kernel))) hc
    · rw [if_neg hjk]; exact h j hj (fun e => hjk (Or.inl e)) (fun e => hjk (Or.inr e))
  · exact R.sumR_constRK c N

/-! ## The final inequality -/

theorem cancel_le {α x y : R} {eℓ : Nat} (hℓ : R.Le (R.ofQ (invSucc eℓ)) α) (h : R.Le (α * x) (α * y)) :
    R.Le x y := by
  have hp := R.posBound_of_ge eℓ hℓ
  have e : ∀ u : R, R.Eqv u (R.inv α hp * (α * u)) := fun u => R.eqv_symm (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _))
    (R.eqv_trans (R.mul_respects (R.eqv_trans (R.mul_comm _ _) (R.mul_inv α hp)) (R.eqv_refl _))
      (RE.eqvQ [u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel))))
  exact R.le_trans (R.le_of_eqv (e x)) (R.le_trans (R.mul_le_mul_left (R.inv_nonneg hp) h) (R.le_of_eqv (R.eqv_symm (e y))))

/-- **The descent inequality**: `|p(z)|² ≤ (1 − ℓ/2) c₀`. -/
theorem kd308_re7  :
    Q.Eqv ((1) + (1)) (qn 2) := by pring

theorem kd308_re8 (v0 v1 : Q) :
    Q.Eqv ((qn 2) * ((invSucc 3) * ((v0) * (v1)))) (((invSucc 1) * (v0)) * (v1)) := by pring

theorem desc_final {α c0 P X0 NE K : R} {eℓ : Nat} (hα0 : R.Le (R.ofQ 0) α) (hα1 : R.Le α (R.ofQ 1))
    (hℓ : R.Le (R.ofQ (invSucc eℓ)) α) (hc0 : R.Le (R.ofQ 0) c0) (hK0 : R.Le (R.ofQ 0) K)
    (hK : R.Le K (R.ofQ (invSucc 3)))
    (hP : R.Le (α * P) (α * (R.ofQ 1 + α) * X0 + (R.ofQ 1 + α) * NE))
    (hX : R.Eqv X0 ((R.ofQ 1 + -α) * (R.ofQ 1 + -α) * c0)) (hNE : R.Le NE (K * (α * α * c0))) :
    R.Le P ((R.ofQ 1 + -(R.ofQ (invSucc eℓ) * R.ofQ (invSucc 1))) * c0) := by
  have h1α : R.Le (R.ofQ 0) (R.ofQ 1 + α) := R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) (by decide +kernel))) (R.add_le_add (R.ofQ_le (by decide)) hα0)
  have hom : R.Le (R.ofQ 0) (R.ofQ 1 + -α) := R.sub_nonneg hα1
  -- `α P ≤ α Y`
  have s1 : R.Le (α * P) (α * ((R.ofQ 1 + α) * ((R.ofQ 1 + -α) * (R.ofQ 1 + -α) * c0) + (R.ofQ 1 + α) * (K * α * c0))) := by
    refine R.le_trans hP (R.le_trans (R.add_le_add (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hX))
      (R.mul_le_mul_left h1α hNE)) (R.le_of_eqv ?_))
    exact RE.eqvQ [α, c0, K] (e1 := .add (.mul (.mul (.var 0) (.add (.const 1) (.var 0)))
        (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 0)))) (.var 1)))
        (.mul (.add (.const 1) (.var 0)) (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 1)))))
      (e2 := .mul (.var 0) (.add (.mul (.add (.const 1) (.var 0)) (.mul (.mul (.add (.const 1) (.neg (.var 0)))
        (.add (.const 1) (.neg (.var 0)))) (.var 1))) (.mul (.add (.const 1) (.var 0)) (.mul (.mul (.var 2) (.var 0)) (.var 1)))))
      (by decide +kernel)
  have s2 := cancel_le hℓ s1
  -- `Y ≤ (1 − α/2) c₀`
  have t1 : R.Le (R.ofQ 0) (α * α * (R.ofQ 1 + -α) * c0) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg α) hom) hc0
  have hαc := R.mul_nonneg hα0 hc0
  have a1 : R.Le (R.ofQ 1 + α) (R.ofQ (qn 2)) := R.le_trans (R.add_le_add (R.le_refl _) hα1)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const (qn 2)) fun v => kd308_re7 ))
  have b0 : R.Le (R.ofQ 0) (K * α * c0) := R.mul_nonneg (R.mul_nonneg hK0 hα0) hc0
  have d1 : R.Le (K * α * c0) (R.ofQ (invSucc 3) * (α * c0)) :=
    R.le_trans (R.le_of_eqv (R.mul_assoc _ _ _)) (R.mul_le_mul_right_r hK hαc)
  have t2 : R.Le ((R.ofQ 1 + α) * (K * α * c0)) (R.ofQ (invSucc 1) * α * c0) :=
    R.le_trans (R.mul_le_mul_right_r a1 b0) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) d1)
      (R.le_of_eqv (RE.eqv [α, c0] (e1 := .mul (.const (qn 2)) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)) fun v => kd308_re8 (v 0) (v 1))))
  have s3 : R.Le ((R.ofQ 1 + α) * ((R.ofQ 1 + -α) * (R.ofQ 1 + -α) * c0) + (R.ofQ 1 + α) * (K * α * c0))
      ((R.ofQ 1 + -(α * R.ofQ (invSucc 1))) * c0) := by
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [α, c0, (R.ofQ 1 + α) * (K * α * c0)]
      (e1 := .add (.mul (.add (.const 1) (.var 0)) (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 0)))) (.var 1))) (.var 2))
      (e2 := .add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
        (.neg (.mul (.mul (.mul (.var 0) (.var 0)) (.add (.const 1) (.neg (.var 0)))) (.var 1)))) (.var 2)) (by decide +kernel)))
      (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg t1) (R.le_of_eqv
        (RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel))))) t2) (R.le_of_eqv ?_))
    exact RE.eqvQ [α, c0] (e1 := .add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)) (.const 0))
        (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (e2 := .mul (.add (.const 1) (.neg (.mul (.var 0) (.const (invSucc 1))))) (.var 1)) (by decide +kernel)
  refine R.le_trans s2 (R.le_trans s3 (R.mul_le_mul_right_r (R.add_le_add (R.le_refl _) (R.neg_le_neg
    (R.mul_le_mul_right_r hℓ (R.ofQ_le (Q.invSucc_nonneg 1))))) hc0))

/-! ## The descent point -/

section Desc
variable {p : List C} {m e0 eb etk eℓ : Nat} {τ : Q}
  (hb0 : R.Le (R.ofQ (invSucc e0)) (normSq (pcoef p 0)))
  (hbk : R.Le (R.ofQ (invSucc eb)) (normSq (pcoef p (m + 1))))
  (hA1 : R.Le (R.ofQ (invSucc eℓ) * normSq (pcoef p 0)) (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)))

/-- `|t|² = τᵏ` for the target `t`. -/
theorem kt_normSq :
    R.Eqv (normSq (knT (knα hb0 hA1) (pcoef p 0) (pcoef p (m + 1)) ⟨eb, norm_ge_of_normSq hbk⟩))
      (R.pw (R.ofQ τ) (m + 1)) := by
  have ha := R.sqrtP_sq _ (R.posBound_of_ge eℓ (le_mul_inv (R.posBound_of_ge e0 hb0) hA1))
  have hn := knT_normSq (knα hb0 hA1) (pcoef p 0) (pcoef p (m + 1)) ⟨eb, norm_ge_of_normSq hbk⟩
  refine R.cancel_mul (R.posBound_of_ge eb hbk) (R.eqv_trans hn ?_)
  refine R.eqv_trans (R.mul_respects ha (R.eqv_refl _)) (R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_comm _ _) (R.mul_inv _ _))) ?_))
  exact R.eqv_trans (RE.eqvQ [normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)] (e1 := .mul (.var 0) (.const 1))
    (e2 := .var 0) (by decide +kernel)) (R.mul_comm _ _)

/-- **The descent point** `z = (−αb₀/b_k)^{1/k}`. -/
def kz (htk : R.Le (R.ofQ (invSucc etk)) (R.pw (R.ofQ τ) (m + 1))) : C :=
  croot (knT (knα hb0 hA1) (pcoef p 0) (pcoef p (m + 1)) ⟨eb, norm_ge_of_normSq hbk⟩) etk
    (norm_ge_of_normSq (R.le_trans htk (R.le_of_eqv (R.eqv_symm (kt_normSq hb0 hbk hA1))))) m

/-- **`b_k zᵏ = −α b₀`.** -/
theorem kz_bk (htk : R.Le (R.ofQ (invSucc etk)) (R.pw (R.ofQ τ) (m + 1))) :
    Eqv (pcoef p (m + 1) * pow (kz hb0 hbk hA1 htk) (m + 1)) (-(ofR (knα hb0 hA1) * pcoef p 0)) :=
  eqv_trans (mul_respects (eqv_refl _) (croot_pow _ _ _ m)) (knT_bk _ _ _ _)

/-- **`|z|² ≤ τ`.** -/
theorem kz_le (htk : R.Le (R.ofQ (invSucc etk)) (R.pw (R.ofQ τ) (m + 1))) {et : Nat} (hτ : Q.Le (invSucc et) τ) :
    R.Le (normSq (kz hb0 hbk hA1 htk)) (R.ofQ τ) := by
  refine ns_exp_le _ (R.posBound_of_ge et (R.ofQ_le hτ)) m (R.le_of_eqv ?_)
  exact R.eqv_trans (R.eqv_symm (normSq_pow _ (m + 1))) (R.eqv_trans (normSq_respects (croot_pow _ _ _ m))
    (kt_normSq hb0 hbk hA1))

end Desc

theorem xe_alg (b E : C) (a : R) :
    Eqv ((b + -(ofR a * b)) + E) (ofR (R.ofQ 1 + -a) * b + E) := ⟨RE.eqvQ [b.re, b.im, a, E.re, E.im]
      (e1 := (.add (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.var 3)))
      (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 3))) (by decide +kernel),
    RE.eqvQ [b.re, b.im, a, E.re, E.im]
      (e1 := (.add (.add (.var 1) (.neg (.add (.mul (.var 2) (.var 1)) (.mul (.const 0) (.var 0))))) (.var 4)))
      (e2 := (.add (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 1)) (.mul (.const 0) (.var 0))) (.var 4))) (by decide +kernel)⟩

theorem normSq_ofR_mulK (a : R) (b : C) : R.Eqv (normSq (ofR a * b)) (a * a * normSq b) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofRK a) (R.eqv_refl _))

theorem kd308_re9 (v0 : Q) (D : Nat) :
    Q.Eqv (v0) (((v0) * (qn (D + 1))) * (invSucc D)) := by pring

theorem le_mul_invSucc {x A : R} {D : Nat} (h : R.Le (x * R.ofQ (qn (D + 1))) A) : R.Le x (A * R.ofQ (invSucc D)) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_right_r h (R.ofQ_le (Q.invSucc_nonneg D)))
  exact RE.eqv [x] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (qn (D + 1)))) (.const (invSucc D))) fun v => kd308_re9 (v 0) D

section Desc2
variable {p : List C} {m e0 eb etk eℓ : Nat} {τ : Q}
  (hb0 : R.Le (R.ofQ (invSucc e0)) (normSq (pcoef p 0)))
  (hbk : R.Le (R.ofQ (invSucc eb)) (normSq (pcoef p (m + 1))))
  (hA1 : R.Le (R.ofQ (invSucc eℓ) * normSq (pcoef p 0)) (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)))
  (htk : R.Le (R.ofQ (invSucc etk)) (R.pw (R.ofQ τ) (m + 1)))

/-- **The other terms are small**: `|Σ_{j ≠ 0,k} b_j zʲ|² ≤ 2ⁿ (n+1) A/(D+1)`. -/
theorem kn_rest {et n Dd : Nat} (hτ : Q.Le (invSucc et) τ)
    (hdom : ∀ j, 1 ≤ j → j ≤ n → j ≠ m + 1 → R.Le (normSq (pcoef p j) * R.pw (R.ofQ τ) j * R.ofQ (qn (Dd + 1)))
      (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1))) :
    R.Le (normSq (dsum (mskT (m + 1) (fun j => pcoef p j * pow (kz hb0 hbk hA1 htk) j)) n))
      (R.ofQ (qn (2 ^ n)) * (R.ofQ (qn (n + 1)) *
        (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1) * R.ofQ (invSucc Dd)))) := by
  have hσ := kz_le hb0 hbk hA1 htk hτ
  have hσ0 := normSq_nonneg (kz hb0 hbk hA1 htk)
  have hc : R.Le (R.ofQ 0) (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1) * R.ofQ (invSucc Dd)) :=
    R.mul_nonneg (R.mul_nonneg (normSq_nonneg _) (R.pw_nonneg (R.ofQ_le (Q.le_trans (Q.invSucc_nonneg et) hτ)) _))
      (R.ofQ_le (Q.invSucc_nonneg Dd))
  refine R.le_trans (ns_dsum _ n) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (msk_sum_le hc fun j hj h0 hk => ?_))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_pow _ j))))
    (R.le_trans (R.mul_le_mul_left (normSq_nonneg _) (R.pw_mono hσ0 hσ j)) (le_mul_invSucc ?_))
  exact hdom j (Nat.pos_of_ne_zero h0) hj hk

/-- **Kneser's descent step.** -/
theorem kd308_re10  (n Dd : Nat) :
    Q.Eqv (((qn (2 ^ n)) * (qn (n + 1))) * (invSucc Dd)) (qn (2 ^ n * (n + 1)) * invSucc Dd) := by pring

theorem kd308_re11 (v0 : Q) (n Dd : Nat) :
    Q.Eqv ((qn (2 ^ n)) * ((qn (n + 1)) * ((v0) * (invSucc Dd)))) ((((qn (2 ^ n)) * (qn (n + 1))) * (invSucc Dd)) * (v0)) := by pring

def kn_descent {et n Dd : Nat} (hlen : p.length ≤ n + 1) (hkn : m + 1 ≤ n) (hτ : Q.Le (invSucc et) τ)
    (hA2 : R.Le (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)) (normSq (pcoef p 0)))
    (hdom : ∀ j, 1 ≤ j → j ≤ n → j ≠ m + 1 → R.Le (normSq (pcoef p j) * R.pw (R.ofQ τ) j * R.ofQ (qn (Dd + 1)))
      (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)))
    (hDd : 4 * (2 ^ n * (n + 1)) ≤ Dd + 1) :
    {z : C // R.Le (normSq (peval p z)) ((R.ofQ 1 + -(R.ofQ (invSucc eℓ) * R.ofQ (invSucc 1))) * normSq (pcoef p 0)) ∧
      R.Le (normSq z) (R.ofQ τ)} := by
  refine ⟨kz hb0 hbk hA1 htk, ?_, kz_le hb0 hbk hA1 htk hτ⟩
  have hsp := knα_spec hb0 hA1 hA2
  have hrest := kn_rest hb0 hbk hA1 htk hτ hdom
  have hsplit := dsum_split0k (Nat.succ_pos m) hkn (fun j => pcoef p j * pow (kz hb0 hbk hA1 htk) j)
  have hev := peval_dsum p (kz hb0 hbk hA1 htk) n hlen
  have hbkz := kz_bk hb0 hbk hA1 htk
  generalize kz hb0 hbk hA1 htk = z at hrest hsplit hev hbkz
  generalize knα hb0 hA1 = α at hsp hbkz
  generalize dsum (mskT (m + 1) (fun j => pcoef p j * pow z j)) n = E at hrest hsplit
  -- `p(z) = (1 − α) b₀ + E`
  have hpz : Eqv (peval p z) (ofR (R.ofQ 1 + -α) * pcoef p 0 + E) :=
    eqv_trans hev (eqv_trans hsplit (eqv_trans (add_respects (add_respects (mul_one_eqv _) hbkz) (eqv_refl _))
      (xe_alg _ _ _)))
  have hA : R.Eqv (α * α * normSq (pcoef p 0)) (normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)) :=
    R.eqv_trans (R.mul_respects hsp.1 (R.eqv_refl _)) (R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_comm _ _) (R.mul_inv _ _)))
      (RE.eqvQ [normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        (by decide +kernel))))
  have hK : R.Le (R.ofQ (qn (2 ^ n)) * R.ofQ (qn (n + 1)) * R.ofQ (invSucc Dd)) (R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (qn (2 ^ n))) (.const (qn (n + 1)))) (.const (invSucc Dd)))
      (e2 := .const (qn (2 ^ n * (n + 1)) * invSucc Dd)) fun _ => by
        show Q.Eqv (qn (2 ^ n) * qn (n + 1) * invSucc Dd) (qn (2 ^ n * (n + 1)) * invSucc Dd)
        generalize 2 ^ n = P; pring)) (R.ofQ_le ?_)
    generalize 2 ^ n * (n + 1) = M at hDd
    exact Q.ofNat_mul_invSucc_le (by rw [Nat.mul_comm]; exact hDd)
  refine desc_final hsp.2.2.2 hsp.2.2.1 hsp.2.1 (normSq_nonneg _)
    (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (R.ofQ_le (Q.invSucc_nonneg _))) hK
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (normSq_respects hpz))) (ns_split hsp.2.2.2 _ _))
    (normSq_ofR_mulK _ _) (R.le_trans hrest (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm hA))
  exact RE.eqv [normSq (pcoef p (m + 1)) * R.pw (R.ofQ τ) (m + 1)]
    (e1 := .mul (.const (qn (2 ^ n))) (.mul (.const (qn (n + 1))) (.mul (.var 0) (.const (invSucc Dd)))))
    (e2 := .mul (.mul (.mul (.const (qn (2 ^ n))) (.const (qn (n + 1)))) (.const (invSucc Dd))) (.var 0)) fun v => kd308_re11 (v 0) n Dd

end Desc2

end C

end TDLean.PureReal
