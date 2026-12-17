/-
  TDLean.Constructive.CxIntChain -- **D27 (Selberg): comparing integrals piece by piece**.

  * **Monotonicity** `Re f ≤ Re g ⇒ Re∫f ≤ Re∫g`, with no separate bound (`Cx.intI_re_mono'`, via W523).
  * **Chains**: `Re∫_{q₀}^{q_{J+1}} f ≤ Σ_{j ≤ J} B_j` when each `Re∫_{q_j}^{q_{j+1}} f ≤ B_j` (`Cx.intI_chain_le`).
  * **Sub-intervals**: `Re∫_p^r f ≤ Re∫_a^b f` for `a ≤ p ≤ r ≤ b` and `Re f ≥ 0` (`Cx.intI_sub_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMh
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rabs_between {a b : Q} {M : Nat} {y : R} (h1 : R.Le (R.ofQ a) y) (h2 : R.Le y (R.ofQ b))
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) : R.Le (R.abs y) (R.ofQ (mq M)) :=
  R.abs_le_of_both (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.neg_le_abs _) (R.abs_ofQ_le ha)))

/-- **`Re f ≤ Re g` on `[a, b]` ⇒ `Re∫f ≤ Re∫g`.** -/
theorem intI_re_mono' {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (hf : UCI f M ω1) (hg : UCI g M ω2) (hM : 1 ≤ M)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b)
    (hle : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (f y).re (g y).re) :
    R.Le (intI f hf ha hb).re (intI g hg ha hb).re := by
  have hd := uci_add hg (uci_neg hf)
  exact intI_re_mono hf hg hM ha hb hab hle (fun y h1 h2 => R.le_trans (re_le_norm _)
    (uci_bounded hd (rabs_between h1 h2 ha hb)))

theorem q_lt_chain (q : Nat → Q) (hq : ∀ j, Q.Lt (q j) (q (j + 1))) : ∀ J, Q.Lt (q 0) (q (J + 1))
  | 0 => hq 0
  | J + 1 => Q.lt_of_lt_of_le (q_lt_chain q hq J) (Q.le_of_lt (hq (J + 1)))

/-- **Chains of intervals.** -/
theorem intI_chain_le {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    (q : Nat → Q) (hq : ∀ j, Q.Lt (q j) (q (j + 1))) (B : Nat → R) :
    ∀ (J : Nat) (hqb : ∀ j, j ≤ J + 1 → Q.Le (Q.abs (q j)) (mq M)),
      (∀ j (hj : j ≤ J), R.Le (intI f hf (hqb j (Nat.le_succ_of_le hj)) (hqb (j + 1) (Nat.succ_le_succ hj))).re (B j)) →
      R.Le (intI f hf (hqb 0 (Nat.zero_le _)) (hqb (J + 1) (Nat.le_refl _))).re (R.sumR B J)
  | 0, hqb, hB => hB 0 (Nat.le_refl 0)
  | J + 1, hqb, hB => by
    have ih := intI_chain_le hf hfe q hq B J (fun j hj => hqb j (Nat.le_succ_of_le hj))
      (fun j hj => hB j (Nat.le_succ_of_le hj))
    have hs := intI_split hf hfe (hqb 0 (Nat.zero_le _)) (hqb (J + 1) (Nat.le_succ _)) (hqb (J + 2) (Nat.le_refl _))
      (q_lt_chain q hq J) (hq (J + 1))
    exact R.le_of_eqv_of_le hs.1 (R.add_le_add ih (hB (J + 1) (Nat.le_refl _)))

/-- **Sub-intervals of a nonnegative integrand.** -/
theorem intI_sub_le {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    (hM : 1 ≤ M) {a p r b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hp : Q.Le (Q.abs p) (mq M)) (hr : Q.Le (Q.abs r) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hap : Q.Lt a p) (hpr : Q.Lt p r) (hrb : Q.Lt r b)
    (h0 : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (R.ofQ 0) (f y).re) :
    R.Le (intI f hf hp hr).re (intI f hf ha hb).re := by
  have s1 := intI_split hf hfe ha hp hb hap (Q.lt_of_lt_of_le hpr (Q.le_of_lt hrb))
  have s2 := intI_split hf hfe hp hr hb hpr hrb
  have n1 := intI_re_nonneg hf hM ha hp (Q.le_of_lt hap) (fun y h1 h2 => h0 y h1 (R.le_trans h2 (R.ofQ_le
    (Q.le_of_lt (Q.lt_of_lt_of_le hpr (Q.le_of_lt hrb))))))
  have n2 := intI_re_nonneg hf hM hr hb (Q.le_of_lt hrb) (fun y h1 h2 => h0 y (R.le_trans (R.ofQ_le
    (Q.le_of_lt (Q.lt_of_lt_of_le hap (Q.le_of_lt hpr)))) h1) h2)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans s1.1 (R.add_respects (R.eqv_refl _) s2.1))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [(intI f hf hp hr).re] (e1 := .var 0) (e2 := .add (.const 0) (.add (.var 0) (.const 0))) fun _ => by
    simp only [RE.ev]; qeqA)) (R.add_le_add n1 (R.add_le_add (R.le_refl _) n2))

/-- **Dividing by `m + 1`.** -/
theorem div_mq {Y Z : R} (m : Nat) (h : R.Le (R.ofQ (mq (m + 1)) * Y) Z) : R.Le Y (R.ofQ (invSucc m) * Z) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg m)) h)
  exact RE.eqv [Y] (e1 := .var 0) (e2 := .mul (.const (invSucc m)) (.mul (.const (mq (m + 1))) (.var 0))) fun v => by
    simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **`1 ≤ e·e^{−εx/2}`** for `εx/2 ≤ 1`. -/
theorem one_le_wv (e : Nat) {u : R} (hu : R.Le (R.ofQ (hqe e) * u) (R.ofQ 1)) :
    R.Le (R.ofQ 1) (R.ofQ (mq eN1) * wv e u) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm R.exp_zero) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))))
    (R.mul_le_mul_nonneg (R.le_trans (R.exp_mono hu) e_le) (wv_nonneg e u))
  exact RE.eqv [u] (e1 := .const 0) (e2 := .add (.mul (.const (hqe e)) (.var 0)) (.mul (.const (-(hqe e))) (.var 0)))
    fun _ => by simp only [RE.ev]; qeqA

/-- **`|K|² ≤ e·e^{−εx/2}|K|²`** for `εx/2 ≤ 1`. -/
theorem K_le_wv (e : Nat) {u : R} (hu : R.Le (R.ofQ (hqe e) * u) (R.ofQ 1)) (K : Cx) :
    R.Le (K * conj K).re (R.ofQ (mq eN1) * (ofR (wv e u) * (K * conj K)).re) := by
  have h := R.mul_le_mul_nonneg (one_le_wv e hu) (mulconj_nonneg K)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h (R.le_of_eqv ?_))
  · exact RE.eqv [(K * conj K).re] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA
  · exact RE.eqv [wv e u, (K * conj K).re, (K * conj K).im] (e1 := .mul (.mul (.const (mq eN1)) (.var 0)) (.var 1))
      (e2 := .mul (.const (mq eN1)) (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))) fun _ => by
        simp only [RE.ev]; qeqA

/-- **`P²|Km|² ≤ 64|K|²`** at `x ≥ P` with `|x|‖m‖ ≤ 8`. -/
theorem ksq_P (K m : Cx) {u : R} (P : Nat) (hP : R.Le (R.ofQ (mq P)) u) (hm : R.Le (R.abs u * norm m) (R.ofQ (mq 8))) :
    R.Le (R.ofQ (mq (P * P)) * ((K * m) * conj (K * m)).re) ((K * conj K).re * R.ofQ (mq 64)) := by
  have hu : R.Le (R.ofQ (mq P)) (R.abs u) := R.le_trans hP (R.le_abs_self' u)
  have h2 : R.Le (R.ofQ (mq (P * P))) (R.abs u * R.abs u) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (mq_mulR P P))) (rmul_le2 hu hu (R.abs_nonneg u) (mq_nn P))
  exact R.le_trans (R.mul_le_mul_nonneg h2 (mulconj_nonneg _)) (ksq_le_x K hm)

end Cx

end TDLean.Constructive
