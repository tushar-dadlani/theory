/-
  TDLean.Constructive.CxZNum -- **the numbers of the Poisson–Jensen side bound** (W732, sharp Turing sides, part 15:
  the `ζ` instance, step 5).

  Instance-independent facts for `Cx.pj_side` at `ζ`:
  * `e^{a/b} ≤ b/(b − a)` (`Cx.exp_le_frac`, from `1 − s ≤ e^{−s}`), `e^{ky} = (e^y)^k` both ways (`Cx.exp_pw_le`,
    `Cx.exp_pw_ge`): upper and lower bounds of `exp` at rationals;
  * the weights: **`e^{2·23/20} ≤ (640/617)^{64} ≤ 10.41`** (`Cx.exp_l0`, the inner weight `ℓ₀ = 23/20`),
    `e^{2·47/50} ≥ 25/4` (`Cx.exp_LR`, `L_R = 47/50 ≥ log 5/2`), `e^{2/15} ≥ (17/16)²` (`Cx.exp_Ll`),
    `log(3/5) ≥ −13/25` (`Cx.log35`), `e^{49/10} ≥ 130` (`Cx.exp_c1`; `e^{36/5} ≥ 1300` before W736), `e^{13/100} ≥ (9/8)(1 + 1/529)` (`Cx.exp_c2`),
    `e^{7/10} ≥ 2` (`Cx.exp_L2`);
  * the kernel on the symmetric segment: `β^{n} − (−β)^{n} ∈ {0, 2βⁿ}` (`Cx.qpw_neg`), so the coefficients of
    `Cx.segc` are `0 ≤ c_k ≤ 2β (qi β)^k`, and **`Re H_j[c] ≤ (4/5)/2^m`** for `qi β ≤ 1/4`, `β ≤ 3/5`
    (`Cx.swKc_seg_le`);
  * `x ↦ f(x + q)` is uniformly continuous when `f` is (`Cx.R.ucOn_shift`);
  * the numeric conditions of `Cx.phiSeg_cls` and `Cx.pj_side` at `β = 3/5`, `τ = 57/100`, outer `s = 133/100`,
    `G = 176/100`, `N D = 8/5` (`Cx.num_seg0` … `Cx.num_out3`, `Cx.num_l0`, `Cx.num_qb`, `Cx.num_D`), and **the inner-root
    inequality** `E_in + W ℓ₀ ≥ ℓ(L_R + q)` with `W = 14/5` (`Cx.num_inr`, margin `≈ 0.09`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZDomH
import TDLean.Constructive.CxSegPoisson
import TDLean.Constructive.CxPhiBd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


/-! ## Bounds of `exp` at rationals -/

/-- **`e^{a/b} ≤ b/(b − a)`** for `a < b`. -/
theorem exp_le_frac {a b : Nat} (hab : a < b) :
    R.Le (R.exp (R.ofQ (mq a * invSucc (b - 1)))) (R.ofQ (mq b * invSucc (b - a - 1))) := by
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq a * invSucc (b - 1))) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have h1 := R.one_sub_le_exp_neg hy0
  have e1 := R.exp_mul_exp_neg (R.ofQ (mq a * invSucc (b - 1)))
  -- `e^y (1 − y) ≤ e^y e^{−y} = 1`
  have h2 : R.Le (R.exp (R.ofQ (mq a * invSucc (b - 1))) * (R.ofQ 1 + -R.ofQ (mq a * invSucc (b - 1)))) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h1) (R.le_of_eqv e1)
  have hq : 0 < (mq (b - a) * invSucc (b - 1)).num := by
    unfold mq ofInt invSucc; simp only [mul_num]; push_cast; omega
  refine cancel_qmul hq ?_
  have e2 : R.Eqv (R.ofQ 1 + -R.ofQ (mq a * invSucc (b - 1))) (R.ofQ (mq (b - a) * invSucc (b - 1))) :=
    RE.eqv [] (e1 := .add (.const 1) (.neg (.const (mq a * invSucc (b - 1))))) (e2 := .const (mq (b - a) * invSucc (b - 1)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]; push_cast; rw [Int.natCast_sub (by omega : a ≤ b)]; push_cast; iring
  refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm e2)))
    (R.le_trans h2 (R.le_of_eqv ?_)))
  refine RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq (b - a) * invSucc (b - 1))) (.const (mq b * invSucc (b - a - 1))))
    fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b), Nat.sub_add_cancel (by omega : 1 ≤ b - a)]; push_cast
  rw [Int.natCast_sub (by omega : a ≤ b)]; iring

/-- `e^{ky} ≤ u^k` from `e^y ≤ u`. -/
theorem exp_pw_le {y u : Q} (k : Nat) (h : R.Le (R.exp (R.ofQ y)) (R.ofQ u)) :
    R.Le (R.exp (R.ofQ (mq k * y))) (R.ofQ (TDLean.Constructive.qpw u k)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects (R.eqv_symm (ofQ_mulE _ _))) (R.eqv_symm (R.pw_exp _ k))))
    (R.le_trans (R.pw_mono (R.exp_nonneg _) h k) (R.le_of_eqv (pw_ofQc u k)))

/-- `(1 + y)^k ≤ e^{ky}` for `y ≥ 0`. -/
theorem exp_pw_ge {y : Q} (hy : Q.Le 0 y) (k : Nat) :
    R.Le (R.ofQ (TDLean.Constructive.qpw (1 + y) k)) (R.exp (R.ofQ (mq k * y))) := by
  have h1 : R.Le (R.ofQ (1 + y)) (R.exp (R.ofQ y)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.one_add_le_exp (R.ofQ_le hy))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (pw_ofQc _ k))) (R.le_trans (R.pw_mono (R.ofQ_le (Q.add_nonneg (by decide) hy)) h1 k)
    (R.le_of_eqv (R.eqv_trans (R.pw_exp _ k) (R.exp_respects (ofQ_mulE _ _)))))

/-! ## The weights -/

/-- `ℓ₀ = 23/20`. -/
abbrev l0q : Q := mq 23 * invSucc 19
/-- `L_R = 47/50`. -/
abbrev LRq : Q := mq 47 * invSucc 49
/-- `c₁ = 49/20` (`18/5` before W736). -/
abbrev c1q : Q := mq 49 * invSucc 19
/-- `c₂ = 13/200`. -/
abbrev c2q : Q := mq 13 * invSucc 199
/-- `L₂ = 7/10 ≥ log 2`. -/
abbrev L2q : Q := mq 7 * invSucc 9

/-- **`e^{2ℓ₀} ≤ (640/617)^{64}`**. -/
theorem exp_l0 : R.Le (R.exp (R.ofQ l0q + R.ofQ l0q)) (R.ofQ (TDLean.Constructive.qpw (mq 640 * invSucc 616) 64)) := by
  have h := exp_pw_le 64 (exp_le_frac (a := 23) (b := 640) (by decide))
  refine R.le_trans (R.le_of_eqv (R.exp_respects ?_)) h
  exact RE.eqv [] (e1 := .add (.const l0q) (.const l0q)) (e2 := .const (mq 64 * (mq 23 * invSucc (640 - 1))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide

/-- **`e^{2L_R} ≥ 25/4`**. -/
theorem exp_LR : R.Le (R.ofQ (mq 25 * invSucc 3)) (R.exp (R.ofQ LRq + R.ofQ LRq)) := by
  have h := exp_pw_ge (y := mq 47 * invSucc 1599) (by unfold Q.Le mq ofInt invSucc; decide) 64
  refine R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.le_trans h (R.le_of_eqv (R.exp_respects ?_)))
  exact RE.eqv [] (e1 := .const (mq 64 * (mq 47 * invSucc 1599))) (e2 := .add (.const LRq) (.const LRq))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide

/-- `e^{2/15} ≥ (17/16)²`. -/
theorem exp_Ll : R.Le (R.ofQ ((1 + invSucc 15) * (1 + invSucc 15))) (R.exp (R.ofQ (invSucc 14) + R.ofQ (invSucc 14))) := by
  have h := R.one_add_le_exp (R.add_nn (R.ofQ_le (invSucc_nonneg 14)) (R.ofQ_le (invSucc_nonneg 14)))
  refine R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide :
    Q.Le ((1 + invSucc 15) * (1 + invSucc 15)) (1 + (invSucc 14 + invSucc 14)))) (R.le_of_eqv ?_)) h
  exact RE.eqv [] (e1 := .const (1 + (invSucc 14 + invSucc 14))) (e2 := .add (.const 1) (.add (.const (invSucc 14))
    (.const (invSucc 14)))) fun v => Q.eqv_refl _

/-- `e^{−x} ≤ 1/L` from `e^x ≥ L > 0`. -/
theorem expn_le_inv {x : R} {L : Q} (hL : 0 < L.num) (h : R.Le (R.ofQ L) (R.exp x)) {u : Q}
    (hu : Q.Le 1 (L * u)) : R.Le (R.exp (-x)) (R.ofQ u) := by
  refine cancel_qmul hL ?_
  have e := R.exp_mul_exp_neg x
  refine R.le_trans (R.mul_le_mul_nonneg h (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv e) ?_)
  exact R.le_trans (R.ofQ_le hu) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))

/-- **`log(3/5) ≥ −13/25`**. -/
theorem log35 {c : Nat} (hc : Q.Le (invSucc c) (mq 3 * invSucc 4)) :
    R.Le (R.ofQ (-(mq 13 * invSucc 24))) (R.logC c (R.ofQ (mq 3 * invSucc 4))) := by
  have hy : R.Le (R.ofQ (invSucc c)) (R.ofQ (mq 3 * invSucc 4)) := R.ofQ_le hc
  have hp := R.posBound_of_ge c hy
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (logC_eqv_log hy hp))
  refine R.le_of_exp_le (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.exp_log _ hp))))
  have h1 := exp_pw_ge (y := mq 13 * invSucc 799) (by unfold Q.Le mq ofInt invSucc; decide) 32
  have h2 : R.Le (R.ofQ (mq 5 * invSucc 2)) (R.exp (R.ofQ (mq 13 * invSucc 24))) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.le_trans h1 (R.le_of_eqv (R.exp_respects
      (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; decide)))))
  refine R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .const (-(mq 13 * invSucc 24)))
    (e2 := .neg (.const (mq 13 * invSucc 24))) fun v => Q.eqv_refl _))) (expn_le_inv (by unfold mq ofInt invSucc; decide) h2 ?_)
  unfold Q.Le mq ofInt invSucc; decide

/-- **`e^{2c₁} ≥ 130`** (`e ≥ 2.718`, `e^{9/10} ≥ (1 + 9/640)^{64}`; `1300` with `c₁ = 18/5` before W736). -/
theorem exp_c1 : R.Le (R.ofQ (mq 130)) (R.exp (R.ofQ c1q + R.ofQ c1q)) := by
  have h4 : R.Le (R.ofQ (TDLean.Constructive.qpw (mq 2718 * invSucc 999) 4)) (R.exp (R.ofQ (mq 4))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (pw_ofQc _ 4))) (R.le_trans (R.pw_mono (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide))
      exp1_ge 4) (R.le_of_eqv (R.eqv_trans (R.pw_exp _ 4) (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq 4)) (.const 1))
        (e2 := .const (mq 4)) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))))
  have h9 := exp_pw_ge (y := mq 9 * invSucc 639) (by unfold Q.Le mq ofInt invSucc; decide) 64
  have h := rmul_le2 h4 h9 (R.exp_nonneg _) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide))
  refine R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide :
    Q.Le (mq 130) (TDLean.Constructive.qpw (mq 2718 * invSucc 999) 4 * TDLean.Constructive.qpw (1 + mq 9 * invSucc 639) 64)))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.le_trans h (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  exact RE.eqv [] (e1 := .add (.const (mq 4)) (.const (mq 64 * (mq 9 * invSucc 639)))) (e2 := .add (.const c1q) (.const c1q))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide

/-- `e^{2c₂} ≥ (9/8)(1 + 1/529)`. -/
theorem exp_c2 : R.Le (R.ofQ (mq 9 * invSucc 7 * (1 + invSucc 528))) (R.exp (R.ofQ c2q + R.ofQ c2q)) := by
  have h := R.one_add_le_exp (R.add_nn (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 13) (invSucc_nonneg 199)) : R.Le (R.ofQ 0) (R.ofQ c2q))
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 13) (invSucc_nonneg 199))))
  refine R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide :
    Q.Le (mq 9 * invSucc 7 * (1 + invSucc 528)) (1 + (c2q + c2q)))) (R.le_of_eqv ?_)) h
  exact RE.eqv [] (e1 := .const (1 + (c2q + c2q))) (e2 := .add (.const 1) (.add (.const c2q) (.const c2q))) fun v => Q.eqv_refl _

/-- **`e^{7/10} ≥ 2`**. -/
theorem exp_L2 : R.Le (R.ofQ (mq 2)) (R.exp (R.ofQ L2q)) := by
  have h := exp_pw_ge (y := mq 7 * invSucc 639) (by unfold Q.Le mq ofInt invSucc; decide) 64
  refine R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.le_trans h (R.le_of_eqv (R.exp_respects
    (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; decide)))))

/-! ## The kernel on the symmetric segment -/

/-- `(−β)^n = ±βⁿ`. -/
theorem pw_negR (β : Q) : ∀ n, R.Eqv (R.pw (R.ofQ (-β)) n) (R.pw (R.ofQ β) n) ∨
    R.Eqv (R.pw (R.ofQ (-β)) n) (-R.pw (R.ofQ β) n)
  | 0 => Or.inl (R.eqv_refl _)
  | n + 1 => by
    rcases pw_negR β n with h | h
    · refine Or.inr (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) ?_)
      exact RE.eqv [R.pw (R.ofQ β) n] (e1 := .mul (.var 0) (.const (-β))) (e2 := .neg (.mul (.var 0) (.const β)))
        fun v => by qringc
    · refine Or.inl (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) ?_)
      exact RE.eqv [R.pw (R.ofQ β) n] (e1 := .mul (.neg (.var 0)) (.const (-β))) (e2 := .mul (.var 0) (.const β))
        fun v => by qringc

/-- The coefficient of `Cx.segc` on `[−β, β]`. -/
abbrev segY (qi β : Q) (k : Nat) : R :=
  R.pw (R.ofQ qi) k * (R.ofQ (invSucc k) * (R.pw (R.ofQ β) (k + 1) + -R.pw (R.ofQ (-β)) (k + 1)))

/-- **`0 ≤ c_k ≤ 2β (1/4)^k`** for `qi β ≤ 1/4`. -/
theorem segY_bd {qi β : Q} (hqi : Q.Le 0 qi) (hβ : Q.Le 0 β) (hqb : Q.Le (qi * β) (invSucc 3)) (k : Nat) :
    R.Le (R.abs (segY qi β k)) (R.ofQ (β + β) * R.pw (R.ofQ (invSucc 3)) k) := by
  have ha := R.pw_nonneg (R.ofQ_le hqi) k
  have hb := R.pw_nonneg (R.ofQ_le hβ) (k + 1)
  have hi0 := R.ofQ_le (invSucc_nonneg k)
  have hi1 : R.Le (R.ofQ (invSucc k)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one k)
  -- `0 ≤ d ≤ 2b`
  have hd : R.Le (R.ofQ 0) (R.pw (R.ofQ β) (k + 1) + -R.pw (R.ofQ (-β)) (k + 1)) ∧
      R.Le (R.pw (R.ofQ β) (k + 1) + -R.pw (R.ofQ (-β)) (k + 1)) (R.pw (R.ofQ β) (k + 1) + R.pw (R.ofQ β) (k + 1)) := by
    rcases pw_negR β (k + 1) with h | h
    · have e : R.Eqv (R.pw (R.ofQ β) (k + 1) + -R.pw (R.ofQ (-β)) (k + 1)) (R.ofQ 0) :=
        R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects h)) (RE.eqv [R.pw (R.ofQ β) (k + 1)]
          (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)
      exact ⟨R.le_of_eqv (R.eqv_symm e), R.le_trans (R.le_of_eqv e) (R.add_nn hb hb)⟩
    · have e : R.Eqv (R.pw (R.ofQ β) (k + 1) + -R.pw (R.ofQ (-β)) (k + 1)) (R.pw (R.ofQ β) (k + 1) + R.pw (R.ofQ β) (k + 1)) :=
        R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects h)) (RE.eqv [R.pw (R.ofQ β) (k + 1)]
          (e1 := .add (.var 0) (.neg (.neg (.var 0)))) (e2 := .add (.var 0) (.var 0)) fun v => by qringc)
      exact ⟨R.le_trans (R.add_nn hb hb) (R.le_of_eqv (R.eqv_symm e)), R.le_of_eqv e⟩
  have hy0 : R.Le (R.ofQ 0) (segY qi β k) := R.mul_nonneg ha (R.mul_nonneg hi0 hd.1)
  refine R.le_trans (R.le_of_eqv (R.abs_of_nonneg hy0)) ?_
  -- `c_k ≤ qiᵏ · 2β^{k+1} = 2β (qi β)^k ≤ 2β (1/4)^k`
  have h1 : R.Le (segY qi β k) (R.pw (R.ofQ qi) k * (R.pw (R.ofQ β) (k + 1) + R.pw (R.ofQ β) (k + 1))) :=
    R.mul_le_mul_left' ha (R.le_trans (R.mul_le_mul_nonneg hi1 hd.1) (R.le_trans (R.le_of_eqv (RE.eqv
      [R.pw (R.ofQ β) (k + 1) + -R.pw (R.ofQ (-β)) (k + 1)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)) hd.2))
  have hqb' : R.Le (R.pw (R.ofQ qi * R.ofQ β) k) (R.pw (R.ofQ (invSucc 3)) k) :=
    R.pw_mono (R.mul_nonneg (R.ofQ_le hqi) (R.ofQ_le hβ)) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le hqb)) k
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (Q.add_nonneg hβ hβ)) hqb'))
  have e := R.pw_mul (R.ofQ qi) (R.ofQ β) k
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm e))
  exact RE.eqv [R.pw (R.ofQ qi) k, R.pw (R.ofQ β) k]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.const β)) (.mul (.var 1) (.const β))))
    (e2 := .mul (.const (β + β)) (.mul (.var 0) (.var 1))) fun v => by qringc

/-- `Σ_{l<K} |c_{l+1}| + (2β/3)(1/4)^K ≤ 2β/3`. -/
theorem segY_sum {qi β : Q} (hqi : Q.Le 0 qi) (hβ : Q.Le 0 β) (hqb : Q.Le (qi * β) (invSucc 3)) : ∀ K,
    R.Le ((esum (fun l => ofR (R.abs (segY qi β (l + 1)))) K).re + R.ofQ ((β + β) * invSucc 2) * R.pw (R.ofQ (invSucc 3)) K)
      (R.ofQ ((β + β) * invSucc 2))
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.mul (.const ((β + β) * invSucc 2)) (.const 1)))
      (e2 := .const ((β + β) * invSucc 2)) fun v => by qringc)
  | K + 1 => by
    have ih := segY_sum hqi hβ hqb K
    have hb := segY_bd hqi hβ hqb (K + 1)
    have hp := R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) K
    show R.Le ((esum (fun l => ofR (R.abs (segY qi β (l + 1)))) K).re + R.abs (segY qi β (K + 1)) +
      R.ofQ ((β + β) * invSucc 2) * (R.pw (R.ofQ (invSucc 3)) K * R.ofQ (invSucc 3))) _
    refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.add_nn (R.sub_nonneg ih) (R.sub_nonneg hb)) ?_)
    exact RE.eqv [(esum (fun l => ofR (R.abs (segY qi β (l + 1)))) K).re, R.abs (segY qi β (K + 1)), R.pw (R.ofQ (invSucc 3)) K]
      (e1 := .add (.add (.const ((β + β) * invSucc 2)) (.neg (.add (.var 0) (.mul (.const ((β + β) * invSucc 2)) (.var 2)))))
        (.add (.mul (.const (β + β)) (.mul (.var 2) (.const (invSucc 3)))) (.neg (.var 1))))
      (e2 := .add (.const ((β + β) * invSucc 2)) (.neg (.add (.add (.var 0) (.var 1))
        (.mul (.const ((β + β) * invSucc 2)) (.mul (.var 2) (.const (invSucc 3))))))) fun v => by qrc

/-- **The kernel on `[−3/5, 3/5]`**: `Re H_j[c] ≤ (8/5)/2^m` for `qi · 3/5 ≤ 1/4`. -/
theorem swKc_seg_le {qi : Q} (hqi : Q.Le 0 qi) (hqb : Q.Le (qi * (mq 3 * invSucc 4)) (invSucc 3)) (K m j : Nat) :
    R.Le (swKc K m j (segc qi (-(mq 3 * invSucc 4)) (mq 3 * invSucc 4))).re (R.ofQ (mq 8 * invSucc (5 * 2 ^ m - 1))) := by
  have hβ : Q.Le 0 (mq 3 * invSucc 4) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have h1 := swKc_re_le K m j (segY qi (mq 3 * invSucc 4))
  have h2 := segY_sum hqi hβ hqb K
  have hp := R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) K
  have h3 : R.Le (esum (fun l => ofR (R.abs (segY qi (mq 3 * invSucc 4) (l + 1)))) K).re
      (R.ofQ ((mq 3 * invSucc 4 + mq 3 * invSucc 4) * invSucc 2)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [(esum (fun l => ofR (R.abs (segY qi (mq 3 * invSucc 4) (l + 1)))) K).re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Q.add_nonneg hβ hβ) (invSucc_nonneg _))) hp)) h2)
  have hP1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _))) h3)
    (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_)))
  generalize 2 ^ m = P at hP1 ⊢
  have e : Q.Eqv (mq 2 * invSucc (P - 1) * ((mq 3 * invSucc 4 + mq 3 * invSucc 4) * invSucc 2)) (mq 4 * invSucc (5 * P - 1)) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast
    rw [Int.natCast_sub hP1, Int.natCast_sub (by omega : 1 ≤ 5 * P)]; push_cast; iring
  exact Q.le_of_eqv_of_le (Q.eqv_symm e) (frac_leJ (by omega) (by omega) (Nat.mul_le_mul_left _ (by decide)))

/-! ## Shifts -/

/-- **`x ↦ f(x + q)` is uniformly continuous on `[−M′, M′]`** when `f` is on `[−M, M]`, `M′ + |q| ≤ M`. -/
theorem R.ucOn_shift {f : R → R} {M M' B : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {q : Q} (hq : Q.Le (Q.abs q) (mq B))
    (hMB : M' + B ≤ M) : R.UCOn (fun x => f (x + R.ofQ q)) M' ω := fun k x y hx hy hxy => by
  have hb : ∀ z : R, R.Le (R.abs z) (R.ofQ (mq M')) → R.Le (R.abs (z + R.ofQ q)) (R.ofQ (mq M)) := fun z hz =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz (R.abs_ofQ_le hq)) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
  refine hf k _ _ (hb x hx) (hb y hy) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, y]
    (e1 := .add (.add (.var 0) (.const q)) (.neg (.add (.var 1) (.const q)))) (e2 := .add (.var 0) (.neg (.var 1)))
      fun v => by qringc)) hxy)

/-! ## The numeric conditions at `β = 3/5`, `τ = 57/100` -/

abbrev τq : Q := mq 57 * invSucc 99
abbrev βq : Q := mq 3 * invSucc 4
abbrev sq : Q := mq 133 * invSucc 99
abbrev Gzq : Q := mq 176 * invSucc 99
abbrev qBq : Q := mq 2 * invSucc 24

theorem num_seg0 : 0 < (τq + -invSucc 400).num := by decide
theorem num_seg1 : Q.Le (βq * βq) (q9 * q9 * (τq + -invSucc 400)) := by unfold Q.Le; decide
theorem num_seg2 : Q.Le (βq * βq) (q9 * q9 * invSucc 1) := by unfold Q.Le; decide
theorem num_seg3 : Q.Le (βq * βq * (τq + invSucc 400)) (q9 * q9) := by unfold Q.Le; decide
theorem num_seg4 : Q.Le 0 τq := by unfold Q.Le; decide
theorem num_out1 : Q.Le 1 (sq * sq * (τq + -invSucc 400)) := by unfold Q.Le; decide
theorem num_out2 : Q.Le (sq * sq * (βq * βq) * 1) (Gzq * (1 + -(sq * sq * (βq * βq)))) := by unfold Q.Le; decide
theorem num_out3 : Q.Le ((βq + βq) * invSucc 2 * Gzq) (invSucc 1 * (mq 8 * invSucc 4)) := by unfold Q.Le; decide

/-- The inner weight: `(τ + 1/401)(640/617)^{64} ≤ (49/20)²`. -/
theorem num_l0 : Q.Le ((τq + invSucc 400) * TDLean.Constructive.qpw (mq 640 * invSucc 616) 64) (mq 49 * invSucc 19 * (mq 49 * invSucc 19)) := by
  unfold Q.Le; decide

/-- The inner Blaschke factors on the segment: `β²(20/49)⁴(τ + 1/401) ≤ (2/25)²`. -/
theorem num_qb : Q.Le (βq * βq * ((mq 400 * invSucc 2400) * (mq 400 * invSucc 2400) * (τq + invSucc 400))) (qBq * qBq) := by
  unfold Q.Le; decide

/-- **The inner-root inequality** at `W = 6/5 + 8/5`, `ℓ₀ = 23/20`, `L_R = 47/50`, `L_λ = 1/15`, `q = 2/25`, `t₀ = 3/5`. -/
theorem num_inr {ρ' : Q} (hρ0 : Q.Le 0 ρ') (hρ1 : Q.Le ρ' (invSucc 999)) {c : Nat} (hc : Q.Le (invSucc c) βq) {D : R}
    (m : Nat) (hD : R.Eqv (R.ofQ (mq (2 ^ m)) * D) (R.ofQ (mq 8 * invSucc 4))) :
    R.Le (R.ofQ 0) (R.ofQ (βq + -(-βq) + (ρ' + ρ')) * R.logC c (R.ofQ βq) + -R.ofQ (βq + βq) +
        -(R.ofQ (invSucc 14) * (R.ofQ βq + -R.ofQ (-βq))) + ((R.ofQ βq + -R.ofQ (-βq)) + R.ofQ (mq (2 ^ m)) * D) * R.ofQ l0q +
        -((R.ofQ βq + -R.ofQ (-βq)) * (R.ofQ LRq + R.ofQ qBq))) := by
  have hl := log35 hc
  have hco : Q.Le 0 (βq + -(-βq) + (ρ' + ρ')) := Q.le_trans (by unfold Q.Le; decide) (Q.add_le_add
    (Q.le_refl (βq + -(-βq))) (Q.add_nonneg hρ0 hρ0))
  have h1 := R.mul_le_mul_left' (R.ofQ_le hco) hl
  refine R.le_of_le_of_eqv (b := R.ofQ (βq + -(-βq) + (ρ' + ρ')) * R.logC c (R.ofQ βq) + -R.ofQ (βq + βq) +
        -(R.ofQ (invSucc 14) * (R.ofQ βq + -R.ofQ (-βq))) + ((R.ofQ βq + -R.ofQ (-βq)) + R.ofQ (mq 8 * invSucc 4)) * R.ofQ l0q +
        -((R.ofQ βq + -R.ofQ (-βq)) * (R.ofQ LRq + R.ofQ qBq))) ?_
    (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm hD))
      (R.eqv_refl _))) (R.eqv_refl _))
  have k : Q.Le (βq + -(-βq) + (ρ' + ρ')) (βq + -(-βq) + (invSucc 999 + invSucc 999)) :=
    Q.add_le_add (Q.le_refl _) (Q.add_le_add hρ1 hρ1)
  have X1 := R.sub_nonneg h1
  have X2 : R.Le (R.ofQ 0) (R.ofQ ((βq + -(-βq) + (invSucc 999 + invSucc 999) + -(βq + -(-βq) + (ρ' + ρ'))) *
      (mq 13 * invSucc 24))) := R.ofQ_le (Q.mul_nonneg (Q.sub_nonneg' k) (by unfold Q.Le; decide))
  have X3 : R.Le (R.ofQ 0) (R.ofQ ((βq + -(-βq) + (invSucc 999 + invSucc 999)) * -(mq 13 * invSucc 24) + -(βq + βq) +
      -(invSucc 14 * (βq + -(-βq))) + ((βq + -(-βq)) + mq 8 * invSucc 4) * l0q + -((βq + -(-βq)) * (LRq + qBq)))) :=
    R.ofQ_le (by unfold Q.Le; decide)
  refine R.le_of_le_of_eqv (R.add_nn (R.add_nn X1 X2) X3) ?_
  exact RE.eqv [R.logC c (R.ofQ βq)]
    (e1 := .add (.add (.add (.mul (.const (βq + -(-βq) + (ρ' + ρ'))) (.var 0))
        (.neg (.mul (.const (βq + -(-βq) + (ρ' + ρ'))) (.const (-(mq 13 * invSucc 24))))))
      (.const ((βq + -(-βq) + (invSucc 999 + invSucc 999) + -(βq + -(-βq) + (ρ' + ρ'))) * (mq 13 * invSucc 24))))
      (.const ((βq + -(-βq) + (invSucc 999 + invSucc 999)) * -(mq 13 * invSucc 24) + -(βq + βq) +
        -(invSucc 14 * (βq + -(-βq))) + ((βq + -(-βq)) + mq 8 * invSucc 4) * l0q + -((βq + -(-βq)) * (LRq + qBq)))))
    (e2 := .add (.add (.add (.add (.mul (.const (βq + -(-βq) + (ρ' + ρ'))) (.var 0)) (.neg (.const (βq + βq))))
        (.neg (.mul (.const (invSucc 14)) (.add (.const βq) (.neg (.const (-βq)))))))
        (.mul (.add (.add (.const βq) (.neg (.const (-βq)))) (.const (mq 8 * invSucc 4))) (.const l0q)))
      (.neg (.mul (.add (.const βq) (.neg (.const (-βq)))) (.add (.const LRq) (.const qBq))))) fun v => by qrcN

/-- `2^m · (8/5)/2^m = 8/5`. -/
theorem num_D (m : Nat) : R.Eqv (R.ofQ (mq (2 ^ m)) * R.ofQ (mq 8 * invSucc (5 * 2 ^ m - 1))) (R.ofQ (mq 8 * invSucc 4)) := by
  have hP1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)
  generalize 2 ^ m = P at hP1 ⊢
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub (by omega : 1 ≤ 5 * P)]; push_cast; iring

end Cx

end TDLean.Constructive
