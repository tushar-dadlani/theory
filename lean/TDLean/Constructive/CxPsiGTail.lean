/-
  TDLean.Constructive.CxPsiGTail -- **W904: `G` = a finite sum plus a certified geometric tail** (Move 10, digamma
  identity, stage D, part 4).

  * `Cx.e1_geo`: `e^{p_n} ≤ 7^{−n}` (`Cx.qp7`), from `e^{−2} ≤ 1/7` (`pnHi 2`);
  * `Cx.wf4_tb`: `‖wf4 n‖ ≤ 5·hqT 2 (K+1)·7^{−n}` for `n ≥ K+1` (`Cx.gcT`);
  * `Cx.tsQ_le`: `Σ_{n=a+1}^{a+d} 7^{−n} ≤ 7^{−a}/6`; `Cx.dlim_tail` (generic tail of a `dLim`);
  * **`Cx.wG_near K`**: `|G − Σ_{k≤K} g_k| ≤ gcT K·7^{−K}/6` (`Cx.gRs`, `g_k = hqT 2 k·(4e^{p_k} − e^{2p_k})`);
  * **`Cx.gR_in`**: the partial sum against `Σ lo_k`, `Σ hi_k` built from `pnLo`/`pnHi` (CxPsiNeg),
    under a Boolean check `Cx.gchkA N = true`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiDB
import TDLean.Constructive.CxPsiNeg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qk4" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (-1 : Q).num = -1 from rfl, show (-1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## Geometric bound -/

/-- `7^{−n}`. -/
def qp7 : Nat → Q
  | 0 => 1
  | n + 1 => qp7 n * invSucc 6

theorem qp7_nn : ∀ n, Q.Le 0 (qp7 n)
  | 0 => by unfold Q.Le; decide
  | n + 1 => Q.mul_nonneg (qp7_nn n) (invSucc_nonneg 6)

theorem em2_le : R.Le (R.exp (-R.ofQ (mq 2))) (R.ofQ (invSucc 6)) :=
  R.le_trans (pnHi_spec (by decide +kernel)) (R.ofQ_le (by decide +kernel))

theorem e1_geo0 : ∀ n, R.Le (R.exp (R.ofQ (pyk n))) (R.ofQ (qp7 n))
  | 0 => exp_le1 (R.ofQ_le (pyk_np 0))
  | n + 1 => by
    have e : R.Eqv (R.ofQ (pyk (n + 1))) (R.ofQ (pyk n) + -R.ofQ (mq 2)) :=
      RE.eqv [] (e1 := .const (pyk (n + 1))) (e2 := .add (.const (pyk n)) (.neg (.const (mq 2)))) fun v => by qk4
    exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects e) (R.exp_add _ _)))
      (R.le_trans (rmul_le2 (e1_geo0 n) em2_le (R.ofQ_le (qp7_nn n)) (R.exp_nonneg _))
        (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

theorem e1_eq (n : Nat) : R.Eqv (wE1 n) (R.exp (R.ofQ (pyk n))) :=
  R.exp_respects (RE.eqv [pR n] (e1 := .neg (.mul (.const (-1)) (.var 0))) (e2 := .var 0) fun v => by qk4)

theorem e1_geo (n : Nat) : R.Le (wE1 n) (R.ofQ (qp7 n)) := R.le_of_eqv_of_le (e1_eq n) (e1_geo0 n)

theorem e21 (n : Nat) : R.Le (wE2 n) (wE1 n) := by
  refine R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [pR n] (e1 := .neg (.mul (.const (-mq 2)) (.var 0)))
    (e2 := .add (.var 0) (.var 0)) fun v => by qk4)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (pyk_np n)))
      (R.le_of_eqv (RE.eqv [pR n] (e1 := .add (.var 0) (.const 0)) (e2 := .neg (.mul (.const (-1)) (.var 0)))
        fun v => by qk4))))

theorem wD_geo (n : Nat) : R.Le (R.abs (R.ofQ (mq 4) * wE1 n + -wE2 n)) (R.ofQ (mq 5 * qp7 n)) := by
  have a1 : R.Le (R.abs (wE1 n)) (R.ofQ (qp7 n)) := R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (e1_geo n)
  have a2 : R.Le (R.abs (-wE2 n)) (R.ofQ (qp7 n)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg (R.exp_nonneg _))) (R.le_trans (e21 n) (e1_geo n))
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
    (rmul_le2 (abs_ofQ_mq 4) a1 (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _))) a2) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq 4)) (.const (qp7 n))) (.const (qp7 n))) (e2 := .const (mq 5 * qp7 n))
    fun v => by qk4

theorem hq2_anti {m n : Nat} (h : m ≤ n) : Q.Le (hqT 2 n) (hqT 2 m) := by
  unfold Q.Le hqT
  show ((4 ^ (2 + 2) : Nat) : Int) * (((4 * m + 1) ^ (2 + 2) : Nat) : Int) ≤
    ((4 ^ (2 + 2) : Nat) : Int) * (((4 * n + 1) ^ (2 + 2) : Nat) : Int)
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  exact Int.ofNat_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- The tail constant `5·hqT 2 (K+1)`. -/
abbrev gcT (K : Nat) : Q := hqT 2 (K + 1) * mq 5

theorem wf4_tb {K n : Nat} (h : K + 1 ≤ n) : R.Le (norm (wf4 n)) (R.ofQ (gcT K * qp7 n)) := by
  refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg n)))) (R.ofQ_le (hq2_anti h)))
      (wD_geo n) (R.ofQ_le ((hqS 2).nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (hqT 2 (K + 1))) (.const (mq 5 * qp7 n)))
    (e2 := .const (hqT 2 (K + 1) * mq 5 * qp7 n)) fun v => by qk4

/-! ## Tails -/

/-- `Σ_{n=a+1}^{a+d} 7^{−n}`. -/
def tsQ (a : Nat) : Nat → Q
  | 0 => 0
  | d + 1 => tsQ a d + qp7 (a + d + 1)

theorem tsQ_eq (a : Nat) : ∀ d, Q.Eqv (tsQ a d + qp7 (a + d) * invSucc 5) (qp7 a * invSucc 5)
  | 0 => by show Q.Eqv (0 + qp7 a * invSucc 5) _; generalize qp7 a = x; glq
  | d + 1 => by
    have ih := tsQ_eq a d
    show Q.Eqv ((tsQ a d + qp7 (a + d) * invSucc 6) + (qp7 (a + d) * invSucc 6) * invSucc 5) _
    generalize tsQ a d = X at ih ⊢
    generalize qp7 (a + d) = y at ih ⊢
    exact Q.eqv_trans (by glq : Q.Eqv ((X + y * invSucc 6) + (y * invSucc 6) * invSucc 5) (X + y * invSucc 5)) ih

theorem tsQ_le (a d : Nat) : Q.Le (tsQ a d) (qp7 a * invSucc 5) :=
  Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (qp7_nn _) (invSucc_nonneg 5))) (Q.le_of_eqv (tsQ_eq a d))

theorem tail_norm (K : Nat) : ∀ d, R.Le (norm (dsum wf4 (K + d) + -dsum wf4 K)) (R.ofQ (gcT K * tsQ K d))
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (add_neg _)))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (gcT K * tsQ K 0) by show Q.Eqv 0 (gcT K * 0); generalize gcT K = c; glq)))
  | d + 1 => by
    have ih := tail_norm K d
    have tb := wf4_tb (K := K) (n := K + d + 1) (by omega)
    show R.Le (norm (dsum wf4 (K + d) + wf4 (K + d + 1) + -dsum wf4 K)) (R.ofQ (gcT K * (tsQ K d + qp7 (K + d + 1))))
    have e : Eqv (dsum wf4 (K + d) + wf4 (K + d + 1) + -dsum wf4 K)
        ((dsum wf4 (K + d) + -dsum wf4 K) + wf4 (K + d + 1)) :=
      CE.eqv [dsum wf4 (K + d), wf4 (K + d + 1), dsum wf4 K]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih tb)
      (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (gcT K * tsQ K d)) (.const (gcT K * qp7 (K + d + 1))))
      (e2 := .const (gcT K * (tsQ K d + qp7 (K + d + 1)))) fun v => by
        simp only [RE.ev]; generalize gcT K = c; generalize tsQ K d = x; generalize qp7 (K + d + 1) = y; glq

/-- **The tail of a `dLim`.** -/
theorem dlim_tail {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (M : Nat) {T : Q}
    (h : ∀ d, R.Le (norm (dsum f (M + d) + -dsum f M)) (R.ofQ T)) :
    R.Le (norm (dLim f hf + -dsum f M)) (R.ofQ T) :=
  R.le_of_le_add_small (c := 2) fun k => by
    have s := dLim_spec hf k (M + dμ K j k) (Nat.le_add_left _ _)
    have t := h (dμ K j k)
    have e : Eqv (dLim f hf + -dsum f M)
        (-(dsum f (M + dμ K j k) + -dLim f hf) + (dsum f (M + dμ K j k) + -dsum f M)) :=
      CE.eqv [dLim f hf, dsum f M, dsum f (M + dμ K j k)] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1))))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) s) t) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const T))
      (e2 := .add (.const T) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
        simp only [RE.ev]; generalize T = x; glq

/-! ## The partial sums -/

/-- `g_k = hqT 2 k·(4e^{p_k} − e^{2p_k})`. -/
abbrev gk (k : Nat) : R := R.ofQ ((hqS 2).t k) * (R.ofQ (mq 4) * wE1 k + -wE2 k)

def gRs : Nat → R
  | 0 => gk 0
  | N + 1 => gRs N + gk (N + 1)

theorem dsum_re4 : ∀ N, R.Eqv (dsum wf4 N).re (gRs N)
  | 0 => R.eqv_refl _
  | N + 1 => R.add_respects (dsum_re4 N) (R.eqv_refl _)

/-- **`|G − Σ_{k ≤ K} g_k| ≤ gcT K·7^{−K}/6`.** -/
theorem wG_near (K : Nat) : R.Le (R.abs (wG + -gRs K)) (R.ofQ (gcT K * (qp7 K * invSucc 5))) := by
  have h := dlim_tail db4 K (T := gcT K * (qp7 K * invSucc 5)) fun d =>
    R.le_trans (tail_norm K d) (R.ofQ_le (Q.mul_le_mul_left' (Q.mul_nonneg ((hqS 2).nonneg _) (ofInt_nonneg _))
      (tsQ_le K d)))
  show R.Le (R.abs ((dLim wf4 db4).re + -gRs K)) _
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.eqv_symm (dsum_re4 K)))))) (R.le_trans (abs_re_le (dLim wf4 db4 + -dsum wf4 K)) h)

/-! ## Per-term enclosures -/

/-- `2k + ½` and `4k + 1`. -/
abbrev gy1 (k : Nat) : Q := -pyk k
abbrev gy2 (k : Nat) : Q := -(mq 2 * pyk k)

abbrev glo (k : Nat) : Q := hqT 2 k * (mq 4 * pnLo (gy1 k) + -pnHi (gy2 k))
abbrev ghi (k : Nat) : Q := hqT 2 k * (mq 4 * pnHi (gy1 k) + -pnLo (gy2 k))

/-- The checks for term `k`. -/
def gok (k : Nat) : Bool := pnLoOK (gy1 k) && pnHiOK (gy1 k) && pnLoOK (gy2 k) && pnHiOK (gy2 k)

def gchkA : Nat → Bool
  | 0 => gok 0
  | n + 1 => gchkA n && gok (n + 1)

theorem e1_y (k : Nat) : R.Eqv (wE1 k) (R.exp (-R.ofQ (gy1 k))) :=
  R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (-1)) (.const (pyk k)))) (e2 := .neg (.const (-pyk k)))
    fun v => by qk4)

theorem e2_y (k : Nat) : R.Eqv (wE2 k) (R.exp (-R.ofQ (gy2 k))) :=
  R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (-mq 2)) (.const (pyk k))))
    (e2 := .neg (.const (-(mq 2 * pyk k)))) fun v => by qk4)

theorem gqA_alg (h a b : Q) : R.Eqv (R.ofQ (h * (mq 4 * a + -b))) (R.ofQ h * (R.ofQ (mq 4) * R.ofQ a + -R.ofQ b)) :=
  RE.eqv [] (e1 := .const (h * (mq 4 * a + -b)))
    (e2 := .mul (.const h) (.add (.mul (.const (mq 4)) (.const a)) (.neg (.const b)))) fun v => Q.eqv_refl _

theorem gok_spec {k : Nat} (h : gok k = true) : R.Le (R.ofQ (glo k)) (gk k) ∧ R.Le (gk k) (R.ofQ (ghi k)) := by
  simp only [gok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have l1 := R.le_of_le_of_eqv (pnLo_spec h1) (R.eqv_symm (e1_y k))
  have u1 := R.le_of_eqv_of_le (e1_y k) (pnHi_spec h2)
  have l2 := R.le_of_le_of_eqv (pnLo_spec h3) (R.eqv_symm (e2_y k))
  have u2 := R.le_of_eqv_of_le (e2_y k) (pnHi_spec h4)
  have hp : R.Le (R.ofQ 0) (R.ofQ ((hqS 2).t k)) := R.ofQ_le ((hqS 2).nonneg k)
  have h4p : R.Le (R.ofQ 0) (R.ofQ (mq 4)) := R.ofQ_le (ofInt_nonneg _)
  refine ⟨R.le_trans (R.le_of_eqv (gqA_alg _ _ _)) (R.mul_le_mul_left' hp (R.add_le_add (R.mul_le_mul_left' h4p l1)
    (R.neg_le_neg u2))), R.le_trans (R.mul_le_mul_left' hp (R.add_le_add (R.mul_le_mul_left' h4p u1)
    (R.neg_le_neg l2))) (R.le_of_eqv (R.eqv_symm (gqA_alg _ _ _)))⟩

theorem tq_succ (t : Nat → Q) (N : Nat) : R.Eqv (R.ofQ (tqsum t N) + R.ofQ (t (N + 1))) (R.ofQ (tqsum t (N + 1))) :=
  RE.eqv [] (e1 := .add (.const (tqsum t N)) (.const (t (N + 1)))) (e2 := .const (tqsum t (N + 1))) fun v => Q.eqv_refl _

/-- **The partial sum between `Σ lo` and `Σ hi`.** -/
theorem gR_in (N : Nat) (h : gchkA N = true) :
    R.Le (R.ofQ (tqsum glo N)) (gRs N) ∧ R.Le (gRs N) (R.ofQ (tqsum ghi N)) := by
  induction N with
  | zero => simp only [gchkA] at h; exact gok_spec h
  | succ N ih =>
    simp only [gchkA, Bool.and_eq_true] at h
    have ih' := ih h.1
    have t := gok_spec h.2
    exact ⟨R.le_trans (R.le_of_eqv (R.eqv_symm (tq_succ glo N))) (R.add_le_add ih'.1 t.1),
      R.le_trans (R.add_le_add ih'.2 t.2) (R.le_of_eqv (tq_succ ghi N))⟩

end Cx

end TDLean.Constructive
