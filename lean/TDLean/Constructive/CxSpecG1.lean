/-
  TDLean.Constructive.CxSpecG1 -- **W918: the exponential sum `G₁` of the translate weight, enclosed**
  (move 10, family certificates).

  `G₁ = Σ_k (k+¼)^{−4}(−(7/2)e^{−2(k+¼)} + 2e^{−4(k+¼)} − ½e^{−6(k+¼)})` (`Cx.wG1`, W917):
  * `Cx.wEj_geo`: `e^{j p_n} ≤ e^{p_n} ≤ 7^{−n}`; `Cx.wf4S_tb`: `‖term n‖ ≤ 6·hqT 2 (K+1)·7^{−n}` for `n ≥ K+1`;
  * **`Cx.wG1_near K`**: `|G₁ − Σ_{k≤K} g_k| ≤ gcT1 K·7^{−K}/6`;
  * `Cx.g1R_in`: the partial sum between `Σ lo_k` and `Σ hi_k` (the `e^{−y}` evaluator `pnLo`/`pnHi`, CxPsiNeg),
    under a Boolean check;
  * **`Cx.wG1_in`**: `G₁ ∈ [G1Lq, G1Uq]` (9 terms plus the tail, width `≈ 1e-10`); mpmath `G₁ = −383.7716852557780`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecPsi1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qk8" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (-1 : Q).num = -1 from rfl, show (-1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## Geometric bound -/

theorem wEj_1 (n : Nat) : R.Eqv (wEj 1 n) (R.exp (R.ofQ (pyk n))) :=
  R.exp_respects (RE.eqv [pR n] (e1 := .neg (.mul (.add (.const 0) (.const (-mq 1))) (.var 0))) (e2 := .var 0)
    fun v => by qk8)

theorem wEj_le1 (j n : Nat) (hj : 1 ≤ j) : R.Le (wEj j n) (wEj 1 n) := by
  refine R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [pR n] (e1 := .neg (.mul (.add (.const 0) (.const (-mq j))) (.var 0)))
    (e2 := .add (.var 0) (.mul (.const (mq (j - 1))) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]
      have : ((j - 1 : Nat) : Int) = (j : Int) - 1 := by omega
      push_cast [this]; iring)) ?_)
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (pyk_np n))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (j - 1))) (.const 0)) (e2 := .const 0)
      fun v => by qk8)))) (R.le_of_eqv ?_)
  exact RE.eqv [pR n] (e1 := .add (.var 0) (.const 0)) (e2 := .neg (.mul (.add (.const 0) (.const (-mq 1))) (.var 0)))
    fun v => by qk8

theorem wEj_geo (j n : Nat) (hj : 1 ≤ j) : R.Le (wEj j n) (R.ofQ (qp7 n)) :=
  R.le_trans (wEj_le1 j n hj) (R.le_of_eqv_of_le (wEj_1 n) (e1_geo0 n))

theorem wD1_geo (n : Nat) : R.Le (R.abs (wD1 n)) (R.ofQ (mq 6 * qp7 n)) := by
  have t : ∀ (c : Q) (j : Nat) {b : Q}, 1 ≤ j → Q.Le (Q.abs c) b → R.Le (R.abs (R.ofQ c * wEj j n)) (R.ofQ (b * qp7 n)) :=
    fun c j b hj hb => R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le hb)
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (wEj_geo j n hj))
      (R.ofQ_le (Q.le_trans (Q.abs_nonneg c) hb)) (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (t (-(qr 7 1)) 1 (b := qr 7 1) (Nat.le_refl _) (by decide))
      (t (mq 2) 2 (b := mq 2) (by decide) (by decide))))
    (t (-invSucc 1) 3 (b := invSucc 1) (by decide) (by decide))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const (qr 7 1 * qp7 n)) (.const (mq 2 * qp7 n))) (.const (invSucc 1 * qp7 n)))
    (e2 := .const (mq 6 * qp7 n)) fun v => by simp only [RE.ev]; generalize qp7 n = x; (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring)

/-- The tail constant `6·hqT 2 (K+1)`. -/
abbrev gcT1 (K : Nat) : Q := hqT 2 (K + 1) * mq 6

theorem wf4S_tb {K n : Nat} (h : K + 1 ≤ n) : R.Le (norm (wf4S n)) (R.ofQ (gcT1 K * qp7 n)) := by
  refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg n)))) (R.ofQ_le (hq2_anti h)))
      (wD1_geo n) (R.ofQ_le ((hqS 2).nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (hqT 2 (K + 1))) (.const (mq 6 * qp7 n)))
    (e2 := .const (hqT 2 (K + 1) * mq 6 * qp7 n)) fun v => by
      simp only [RE.ev]; generalize hqT 2 (K + 1) = a; generalize qp7 n = x; (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring)

theorem tail_norm1 (K : Nat) : ∀ d, R.Le (norm (dsum wf4S (K + d) + -dsum wf4S K)) (R.ofQ (gcT1 K * tsQ K d))
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (add_neg _)))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (gcT1 K * tsQ K 0) by show Q.Eqv 0 (gcT1 K * 0); generalize gcT1 K = c; glq)))
  | d + 1 => by
    have ih := tail_norm1 K d
    have tb := wf4S_tb (K := K) (n := K + d + 1) (by omega)
    show R.Le (norm (dsum wf4S (K + d) + wf4S (K + d + 1) + -dsum wf4S K)) (R.ofQ (gcT1 K * (tsQ K d + qp7 (K + d + 1))))
    have e : Eqv (dsum wf4S (K + d) + wf4S (K + d + 1) + -dsum wf4S K)
        ((dsum wf4S (K + d) + -dsum wf4S K) + wf4S (K + d + 1)) :=
      CE.eqv [dsum wf4S (K + d), wf4S (K + d + 1), dsum wf4S K]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih tb)
      (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (gcT1 K * tsQ K d)) (.const (gcT1 K * qp7 (K + d + 1))))
      (e2 := .const (gcT1 K * (tsQ K d + qp7 (K + d + 1)))) fun v => by
        simp only [RE.ev]; generalize gcT1 K = c; generalize tsQ K d = x; generalize qp7 (K + d + 1) = y; glq

/-! ## The partial sums -/

/-- `g_k = hqT 2 k·(−(7/2)E₁ + 2E₂ − ½E₃)`. -/
abbrev g1k (k : Nat) : R := R.ofQ ((hqS 2).t k) * wD1 k

def g1Rs : Nat → R
  | 0 => g1k 0
  | N + 1 => g1Rs N + g1k (N + 1)

theorem dsum_re4S : ∀ N, R.Eqv (dsum wf4S N).re (g1Rs N)
  | 0 => R.eqv_refl _
  | N + 1 => R.add_respects (dsum_re4S N) (R.eqv_refl _)

/-- **`|G₁ − Σ_{k ≤ K} g_k| ≤ gcT1 K·7^{−K}/6`.** -/
theorem wG1_near (K : Nat) : R.Le (R.abs (wG1 + -g1Rs K)) (R.ofQ (gcT1 K * (qp7 K * invSucc 5))) := by
  have h := dlim_tail db4S1 K (T := gcT1 K * (qp7 K * invSucc 5)) fun d =>
    R.le_trans (tail_norm1 K d) (R.ofQ_le (Q.mul_le_mul_left' (Q.mul_nonneg ((hqS 2).nonneg _) (ofInt_nonneg _))
      (tsQ_le K d)))
  show R.Le (R.abs ((dLim wf4S db4S1).re + -g1Rs K)) _
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.eqv_symm (dsum_re4S K)))))) (R.le_trans (abs_re_le (dLim wf4S db4S1 + -dsum wf4S K)) h)

/-! ## Per-term enclosures -/

/-- `j(2k + ½)`. -/
abbrev gyj (j k : Nat) : Q := -(mq j * pyk k)

theorem ej_y (j k : Nat) : R.Eqv (wEj j k) (R.exp (-R.ofQ (gyj j k))) :=
  R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.add (.const 0) (.const (-mq j))) (.const (pyk k))))
    (e2 := .neg (.const (-(mq j * pyk k)))) fun v => by qk8)

abbrev g1lo (k : Nat) : Q :=
  hqT 2 k * (-(qr 7 1) * pnHi (gyj 1 k) + mq 2 * pnLo (gyj 2 k) + -invSucc 1 * pnHi (gyj 3 k))
abbrev g1hi (k : Nat) : Q :=
  hqT 2 k * (-(qr 7 1) * pnLo (gyj 1 k) + mq 2 * pnHi (gyj 2 k) + -invSucc 1 * pnLo (gyj 3 k))

/-- The checks for term `k`. -/
def g1ok (k : Nat) : Bool :=
  pnLoOK (gyj 1 k) && pnHiOK (gyj 1 k) && pnLoOK (gyj 2 k) && pnHiOK (gyj 2 k) && pnLoOK (gyj 3 k) && pnHiOK (gyj 3 k)

def g1chk : Nat → Bool
  | 0 => g1ok 0
  | n + 1 => g1chk n && g1ok (n + 1)

theorem g1q_alg (h a b c : Q) : R.Eqv (R.ofQ (h * (-(qr 7 1) * a + mq 2 * b + -invSucc 1 * c)))
    (R.ofQ h * (R.ofQ (-(qr 7 1)) * R.ofQ a + R.ofQ (mq 2) * R.ofQ b + R.ofQ (-invSucc 1) * R.ofQ c)) :=
  RE.eqv [] (e1 := .const (h * (-(qr 7 1) * a + mq 2 * b + -invSucc 1 * c)))
    (e2 := .mul (.const h) (.add (.add (.mul (.const (-(qr 7 1))) (.const a)) (.mul (.const (mq 2)) (.const b)))
      (.mul (.const (-invSucc 1)) (.const c)))) fun v => Q.eqv_refl _

/-- `c·x` for a negative constant: upper bounds of `x` give lower bounds of `c·x`. -/
theorem negc_lo {c : Q} (hc : Q.Le c 0) {x : R} {b : Q} (h : R.Le x (R.ofQ b)) : R.Le (R.ofQ c * R.ofQ b) (R.ofQ c * x) := by
  have h1 : R.Le (R.ofQ 0) (R.ofQ (-c)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; decide : Q.Eqv 0 (-0))) (Q.neg_le_neg' hc))
  have h2 := R.mul_le_mul_left' h1 h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .mul (.const c) (.const b)) (e2 := .neg (.mul (.const (-c)) (.const b))) fun v => by
      simp only [RE.ev]; generalize c = p; generalize b = q; glq
  · exact RE.eqv [x] (e1 := .neg (.mul (.const (-c)) (.var 0))) (e2 := .mul (.const c) (.var 0)) fun v => by
      simp only [RE.ev]; generalize c = p; generalize v 0 = q; glq

theorem negc_hi {c : Q} (hc : Q.Le c 0) {x : R} {a : Q} (h : R.Le (R.ofQ a) x) : R.Le (R.ofQ c * x) (R.ofQ c * R.ofQ a) := by
  have h1 : R.Le (R.ofQ 0) (R.ofQ (-c)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; decide : Q.Eqv 0 (-0))) (Q.neg_le_neg' hc))
  have h2 := R.mul_le_mul_left' h1 h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
  · exact RE.eqv [x] (e1 := .mul (.const c) (.var 0)) (e2 := .neg (.mul (.const (-c)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize c = p; generalize v 0 = q; glq
  · exact RE.eqv [] (e1 := .neg (.mul (.const (-c)) (.const a))) (e2 := .mul (.const c) (.const a)) fun v => by
      simp only [RE.ev]; generalize c = p; generalize a = q; glq

theorem g1ok_spec {k : Nat} (h : g1ok k = true) : R.Le (R.ofQ (g1lo k)) (g1k k) ∧ R.Le (g1k k) (R.ofQ (g1hi k)) := by
  simp only [g1ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have l1 := R.le_of_le_of_eqv (pnLo_spec h1) (R.eqv_symm (ej_y 1 k))
  have u1 := R.le_of_eqv_of_le (ej_y 1 k) (pnHi_spec h2)
  have l2 := R.le_of_le_of_eqv (pnLo_spec h3) (R.eqv_symm (ej_y 2 k))
  have u2 := R.le_of_eqv_of_le (ej_y 2 k) (pnHi_spec h4)
  have l3 := R.le_of_le_of_eqv (pnLo_spec h5) (R.eqv_symm (ej_y 3 k))
  have u3 := R.le_of_eqv_of_le (ej_y 3 k) (pnHi_spec h6)
  have hp : R.Le (R.ofQ 0) (R.ofQ ((hqS 2).t k)) := R.ofQ_le ((hqS 2).nonneg k)
  have h2p : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have c7 : Q.Le (-(qr 7 1)) 0 := by decide
  have c1 : Q.Le (-invSucc 1) 0 := by decide
  refine ⟨R.le_trans (R.le_of_eqv (g1q_alg _ _ _ _)) (R.mul_le_mul_left' hp (R.add_le_add (R.add_le_add
    (negc_lo c7 u1) (R.mul_le_mul_left' h2p l2)) (negc_lo c1 u3))),
    R.le_trans (R.mul_le_mul_left' hp (R.add_le_add (R.add_le_add (negc_hi c7 l1) (R.mul_le_mul_left' h2p u2))
      (negc_hi c1 l3))) (R.le_of_eqv (R.eqv_symm (g1q_alg _ _ _ _)))⟩

/-- **The partial sum between `Σ lo` and `Σ hi`.** -/
theorem g1R_in (N : Nat) (h : g1chk N = true) :
    R.Le (R.ofQ (tqsum g1lo N)) (g1Rs N) ∧ R.Le (g1Rs N) (R.ofQ (tqsum g1hi N)) := by
  induction N with
  | zero => simp only [g1chk] at h; exact g1ok_spec h
  | succ N ih =>
    simp only [g1chk, Bool.and_eq_true] at h
    have ih' := ih h.1
    have t := g1ok_spec h.2
    exact ⟨R.le_trans (R.le_of_eqv (R.eqv_symm (tq_succ g1lo N))) (R.add_le_add ih'.1 t.1),
      R.le_trans (R.add_le_add ih'.2 t.2) (R.le_of_eqv (tq_succ g1hi N))⟩

/-! ## The enclosure -/

def G1Lq : Q := tqsum g1lo 8 + -(gcT1 8 * (qp7 8 * invSucc 5))
def G1Uq : Q := tqsum g1hi 8 + gcT1 8 * (qp7 8 * invSucc 5)

theorem g1chk8 : g1chk 8 = true := by decide +kernel

/-- **`G₁ ∈ [G1Lq, G1Uq]`.** -/
theorem wG1_in : R.Le (R.ofQ G1Lq) wG1 ∧ R.Le wG1 (R.ofQ G1Uq) :=
  abs_enc (wG1_near 8) (g1R_in 8 g1chk8).1 (g1R_in 8 g1chk8).2

end Cx

end TDLean.Constructive
