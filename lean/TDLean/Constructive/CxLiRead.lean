/-
  TDLean.Constructive.CxLiRead -- **W1055: the Li weight is almost nonnegative near the critical line**
  (move 14, L4, the reading positivity used under RH).

  * `Cx.lr_binom`: the binomial theorem in `Cx`, `Σ_{j≤K} C(K,j) xʲ = (1 + x)^K`;
  * `Cx.lr_W`: **`W_n = 1 − (1 + K/2)^n`** for the weight `Cx.lbW` of W1054 (`K = 1/(w − 1/2)`, so
    `1 + K/2 = w/(w − 1/2) = s/(s − 1)`);
  * `Cx.lr_nsq`: `|w/(w − 1/2)|² = 1 + (Re w − 1/4)·|K|²` (no trigonometry: `|w|² − |w − 1/2|² = Re w − 1/4`);
  * **`Cx.lr_read`**: if `|Re q − 1/2| ≥ 1/8` and `|Re q − 1/4| ≤ 1/(128 n (k+1) + 1)`, then
    `Re W_n(q) ≥ −1/(k+1)` (from `2 Re z ≤ 1 + |z|²` and `(1+x)^n ≤ 1 + 2nx`).

  On the critical line `Re W_n = 1 − Re (s/(s−1))^n ≥ 0`; this is the quantitative form used for the readings of
  `Cx.box_xi` under RH. RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiBox
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The binomial theorem in `Cx` -/

theorem lr_bin_cast (K j : Nat) : Eqv (ofR (R.ofQ (mq (bin (K + 1) (j + 1)))))
    (ofR (R.ofQ (mq (bin K j))) + ofR (R.ofQ (mq (bin K (j + 1))))) :=
  eqv_trans (ofR_respects (lc_bin_cast K j)) ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide⟩

/-- **The binomial theorem**: `Σ_{j ≤ K} C(K, j) xʲ = (1 + x)^K`. -/
theorem lr_binom (x : Cx) : ∀ K, Eqv (esum (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1))
    (pow (ofR (R.ofQ 1) + x) K)
  | 0 => CE.eqv [] (e1 := .add (.const 0) (.mul (.const (mq 1)) (.const 1))) (e2 := .const 1)
      (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)
  | K + 1 => by
    have ih := lr_binom x K
    refine eqv_trans (lxd_esum_shift _ (K + 1)) ?_
    have e1 : Eqv (esum (fun j => ofR (R.ofQ (mq (bin (K + 1) (j + 1)))) * pow x (j + 1)) (K + 1))
        (esum (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1) * x +
          esum (fun j => ofR (R.ofQ (mq (bin K (j + 1)))) * pow x (j + 1)) (K + 1)) := by
      refine eqv_trans (lp_esum_congr _ fun j _ => ?_) (eqv_trans (lp_esum_add _ _ _) (add_respects
        (eqv_trans (lp_esum_mul x _ _) (mul_comm _ _)) (eqv_refl _)))
      refine eqv_trans (mul_respects (lr_bin_cast K j) (eqv_refl _)) ?_
      show Eqv _ (x * (ofR (R.ofQ (mq (bin K j))) * pow x j) + ofR (R.ofQ (mq (bin K (j + 1)))) * (pow x j * x))
      exact CE.eqv [ofR (R.ofQ (mq (bin K j))), ofR (R.ofQ (mq (bin K (j + 1)))), pow x j, x]
        (e1 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (e2 := .add (.mul (.var 3) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        (fun v => by cering) (fun v => by cering)
    have e2 : Eqv (ofR (R.ofQ (mq (bin (K + 1) 0))) * pow x 0 +
        esum (fun j => ofR (R.ofQ (mq (bin K (j + 1)))) * pow x (j + 1)) (K + 1))
        (esum (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1)) := by
      have f := lxd_esum_shift (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1)
      have hz : bin K (K + 1) = 0 := bin_lt K (K + 1) (Nat.lt_succ_self K)
      have g : Eqv (esum (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1 + 1))
          (esum (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1)) := by
        show Eqv (esum _ (K + 1) + ofR (R.ofQ (mq (bin K (K + 1)))) * pow x (K + 1)) _
        rw [hz]
        exact CE.eqv [esum (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1), pow x (K + 1)]
          (e1 := .add (.var 0) (.mul (.const (mq 0)) (.var 1))) (e2 := .var 0) (fun v => by cering)
          (fun v => by cering)
      refine eqv_trans ?_ (eqv_trans (eqv_symm f) g)
      rw [bin_zero_right, bin_zero_right]
      exact eqv_refl _
    refine eqv_trans (add_respects (eqv_refl _) e1) ?_
    refine eqv_trans (CE.eqv [ofR (R.ofQ (mq (bin (K + 1) 0))) * pow x 0,
        esum (fun j => ofR (R.ofQ (mq (bin K j))) * pow x j) (K + 1) * x,
        esum (fun j => ofR (R.ofQ (mq (bin K (j + 1)))) * pow x (j + 1)) (K + 1)]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.var 1) (.add (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (add_respects (mul_respects ih (eqv_refl _)) (eqv_trans e2 ih)) ?_
    show Eqv _ (pow (ofR (R.ofQ 1) + x) K * (ofR (R.ofQ 1) + x))
    exact CE.eqv [pow (ofR (R.ofQ 1) + x) K, x] (e1 := .add (.mul (.var 0) (.var 1)) (.var 0))
      (e2 := .mul (.var 0) (.add (.const 1) (.var 1))) (fun v => by cering) (fun v => by cering)

/-- **`W_n = 1 − (1 + K/2)^n`.** -/
theorem lr_W (n E0 : Nat) (z : Cx) :
    Eqv (lbW n E0 z) (ofR (R.ofQ 1) + -pow (ofR (R.ofQ 1) + hf * lbK E0 z) n) := by
  have b := lr_binom (hf * lbK E0 z) n
  have s := lxd_esum_shift (fun j => ofR (R.ofQ (mq (bin n j))) * pow (hf * lbK E0 z) j) n
  have t : Eqv (esum (fun j => ofR (R.ofQ (mq (bin n (j + 1)))) * pow (hf * lbK E0 z) (j + 1)) n)
      (esum (fun j => lbC n j * pow (lbK E0 z) (j + 1)) n) := by
    refine lp_esum_congr n (fun j _ => ?_)
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (pow_mul _ _ _) (mul_respects (lx_powQ _ _)
      (eqv_refl _)))) ?_
    have hc : Eqv (lbC n j) (ofR (R.ofQ (mq (bin n (j + 1)))) * ofR (R.ofQ (liPq (invSucc 1) (j + 1)))) :=
      eqv_trans (ofR_respects (ofQ_mul2 _ _)) (ofR_mul' _ _)
    refine eqv_trans ?_ (mul_respects (eqv_symm hc) (eqv_refl _))
    exact CE.eqv [ofR (R.ofQ (mq (bin n (j + 1)))), ofR (R.ofQ (liPq (invSucc 1) (j + 1))), pow (lbK E0 z) (j + 1)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (fun v => by cering) (fun v => by cering)
  have h0 : Eqv (ofR (R.ofQ (mq (bin n 0))) * pow (hf * lbK E0 z) 0) (ofR (R.ofQ 1)) := by
    rw [bin_zero_right]
    exact CE.eqv [] (e1 := .mul (.const (mq 1)) (.const 1)) (e2 := .const 1)
      (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)
  have P := eqv_trans (eqv_symm b) (eqv_trans s (add_respects h0 t))
  show Eqv (-esum (fun j => lbC n j * pow (lbK E0 z) (j + 1)) n) _
  refine eqv_trans ?_ (add_respects (eqv_refl _) (neg_respects (eqv_symm P)))
  exact CE.eqv [esum (fun j => lbC n j * pow (lbK E0 z) (j + 1)) n] (e1 := .neg (.var 0))
    (e2 := .add (.const 1) (.neg (.add (.const 1) (.var 0)))) (fun v => by cering) (fun v => by cering)

/-! ## The modulus of `s/(s−1)` near the line -/

theorem lr_re2 (w : Cx) : R.Le (R.ofQ (mq 2) * w.re) (R.ofQ 1 + normSq w) := by
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add (R.mul_self_nonneg (w.re + -R.ofQ 1)) (R.mul_self_nonneg w.im))) ?_)
  exact RE.eqv [w.re, w.im] (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))
    (.mul (.var 1) (.var 1))) (e2 := .add (.add (.const 1) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc

theorem lr_nsq_alg (q : Cx) : R.Eqv (normSq q) (normSq (q + -hf) + (q.re + -R.ofQ (invSucc 3))) :=
  RE.eqv [q.re, q.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .add (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.var 0) (.neg (.const (invSucc 1)))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))) (.add (.var 0) (.neg (.const (invSucc 3)))))
    fun v => by qrc

/-- `|q·K|² = 1 + (Re q − 1/4)|K|²` when `(q − 1/2)K = 1`. -/
theorem lr_nsqK {q K : Cx} (h : Eqv ((q + -hf) * K) (ofR (R.ofQ 1))) :
    R.Eqv (normSq (q * K)) (R.ofQ 1 + (q.re + -R.ofQ (invSucc 3)) * normSq K) := by
  have e1 : R.Eqv (normSq (q + -hf) * normSq K) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects h)
      (RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1)
        fun v => by simp only [RE.ev]; decide))
  refine R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (lr_nsq_alg q) (R.eqv_refl _)) ?_)
  refine R.eqv_trans (RE.eqv [normSq (q + -hf), q.re, normSq K] (e1 := .mul (.add (.var 0) (.add (.var 1)
    (.neg (.const (invSucc 3))))) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.add (.var 1)
      (.neg (.const (invSucc 3)))) (.var 2))) fun v => by qrc) (R.add_respects e1 (R.eqv_refl _))

theorem lr_qmc (a c : Q) : Q.Eqv (a * c) (c * a) := by
  unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring

theorem lr_mulr {a b c : Q} (hc : Q.Le 0 c) (h : Q.Le a b) : Q.Le (a * c) (b * c) :=
  Q.le_trans (Q.le_of_eqv (lr_qmc a c)) (Q.le_trans (Q.mul_le_mul_left' hc h) (Q.le_of_eqv (lr_qmc c b)))

theorem lr_bern0 (x : Q) : Q.Eqv 1 (1 + mq (2 * 0) * x) := by
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **Bernoulli upside down**: `(1+x)^m ≤ 1 + 2mx` for `0 ≤ x`, `2nx ≤ 1`, `m ≤ n`. -/
theorem lr_bern {x : Q} (hx : Q.Le 0 x) {n : Nat} (hn : Q.Le (mq (2 * n) * x) 1) :
    ∀ m, m ≤ n → R.Le (R.pw (R.ofQ (1 + x)) m) (R.ofQ (1 + mq (2 * m) * x))
  | 0, _ => R.le_of_eqv (R.ofQ_eqv (lr_bern0 x))
  | m + 1, hm => by
    have ih := lr_bern hx hn m (by omega)
    have h1 : Q.Le 0 (1 + x) := Q.add_nonneg (by decide) hx
    refine R.le_trans (R.mul_le_mul_nonneg ih (R.ofQ_le h1)) (R.le_of_eqv_of_le (R.eqv_symm (ofQ_mul2 _ _))
      (R.ofQ_le ?_))
    -- (1 + 2mx)(1+x) = 1 + (2m+1)x + 2m x² ≤ 1 + (2m+2)x since 2m x ≤ 1
    have hmx : Q.Le (mq (2 * m) * x) 1 := Q.le_trans (lr_mulr hx (mq_le_of (by omega))) hn
    have key : Q.Le (mq (2 * m) * x * x) x := Q.le_trans (lr_mulr hx hmx)
      (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans (Q.add_le_add (Q.le_refl (1 + mq (2 * m + 1) * x)) key)
      (Q.le_of_eqv ?_))
    · unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring
    · unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring


theorem lr_sq_ge {x : R} {c : Q} (hc : Q.Le 0 c) (h : R.Le (R.ofQ c) (R.abs x)) : R.Le (R.ofQ (c * c)) (x * x) := by
  refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (rmul_le2 h h (R.abs_nonneg _) (R.ofQ_le hc))
    (R.le_of_eqv ?_))
  exact R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg x))

theorem lrd_q1 (n k : Nat) : Q.Le (mq (2 * n) * (mq 64 * invSucc (128 * n * (k + 1)))) (mq 1) := by
  refine Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring :
    Q.Eqv (mq (2 * n) * (mq 64 * invSucc (128 * n * (k + 1)))) (mq (128 * n) * invSucc (128 * n * (k + 1)))))
    (Q.le_trans (lxd_qfrac (c := 0) (Q.le_refl _) ?_) (Q.le_of_eqv (by decide)))
  exact Nat.le_succ_of_le (Nat.mul_le_mul_left _ (by omega))

theorem lr_q2 (n k : Nat) :
    Q.Le (invSucc 1 * (1 + (1 + mq (2 * n) * (mq 64 * invSucc (128 * n * (k + 1)))))) (1 + invSucc k) := by
  refine Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, mq, ofInt,
    invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring :
    Q.Eqv (invSucc 1 * (1 + (1 + mq (2 * n) * (mq 64 * invSucc (128 * n * (k + 1))))))
      (1 + mq (64 * n) * invSucc (128 * n * (k + 1))))) (Q.add_le_add (Q.le_refl _) (lxd_qfrac (Q.le_refl _) ?_))
  exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ (by omega))

theorem lr_hu {q : Cx} (hfar : R.Le (R.ofQ (invSucc 7)) (R.abs (q.re + -R.ofQ (invSucc 1)))) :
    R.Le (R.ofQ (invSucc 7 * invSucc 7)) (normSq (q + -hf)) := by
  show R.Le _ ((q.re + -R.ofQ (invSucc 1)) * (q.re + -R.ofQ (invSucc 1)) + (q.im + -R.ofQ 0) * (q.im + -R.ofQ 0))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 7 * invSucc 7))
    (e2 := .add (.const (invSucc 7 * invSucc 7)) (.const 0)) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add (lr_sq_ge (invSucc_nonneg 7) hfar) (R.mul_self_nonneg _))

theorem lr_NK {u K : Cx} (hu : R.Le (R.ofQ (invSucc 7 * invSucc 7)) (normSq u))
    (hK : Eqv (u * K) (ofR (R.ofQ 1))) : R.Le (normSq K) (R.ofQ (mq 64)) := by
  have e1 : R.Eqv (normSq u * normSq K) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects hK)
      (RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1)
        fun v => by first | decide | (simp only [RE.ev]; decide)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [normSq K] (e1 := .var 0)
    (e2 := .mul (.const (mq 64)) (.mul (.const (invSucc 7 * invSucc 7)) (.var 0))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg hu (normSq_nonneg _)))
      (R.le_of_eqv ?_))
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) (RE.eqv [] (e1 := .mul (.const (mq 64)) (.const 1))
    (e2 := .const (mq 64)) fun v => by simp only [RE.ev]; decide)

theorem lr_fin {Z : Cx} {k : Nat} (ht : R.Le Z.re (R.ofQ (1 + invSucc k))) :
    R.Le (-(R.ofQ (invSucc k))) (ofR (R.ofQ 1) + -Z).re := by
  show R.Le _ (R.ofQ 1 + -Z.re)
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg ht) ?_)
  exact RE.eqv [Z.re] (e1 := .add (.const (1 + invSucc k)) (.neg (.var 0)))
    (e2 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.neg (.const (invSucc k))))) fun v => by qrc

theorem lr_ht {Z : Cx} {n k : Nat}
    (hpw : R.Le (normSq Z) (R.ofQ (1 + mq (2 * n) * (mq 64 * invSucc (128 * n * (k + 1)))))) :
    R.Le Z.re (R.ofQ (1 + invSucc k)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [Z.re] (e1 := .var 0) (e2 := .mul (.const (invSucc 1))
    (.mul (.const (mq 2)) (.var 0))) fun v => by qrc)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le
      (invSucc_nonneg 1)) (R.le_trans (lr_re2 Z) (R.add_le_add (R.le_refl _) hpw))) ?_)
  exact R.le_of_eqv_of_le (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.ofQ_add) (R.eqv_symm (ofQ_mul2 _ _)))
    (R.ofQ_le (lr_q2 n k))

/-- **Readings near the line**: if `|Re q − 1/2| ≥ 1/8` and `|Re q − 1/4| ≤ 1/(128n(k+1)+1)`, then
  `Re W_n(q) ≥ −1/(k+1)`. -/
theorem lr_read (n k E0 : Nat) (hE0 : 7 ≤ E0) (q : Cx)
    (hfar : R.Le (R.ofQ (invSucc 7)) (R.abs (q.re + -R.ofQ (invSucc 1))))
    (hnear : R.Le (R.abs (q.re + -R.ofQ (invSucc 3))) (R.ofQ (invSucc (128 * n * (k + 1))))) :
    R.Le (-(R.ofQ (invSucc k))) (lbW n E0 q).re := by
  have hF : Far (invSucc 1) 0 E0 q := Or.inl (R.le_trans (R.ofQ_le (invSucc_anti hE0)) hfar)
  have hK : Eqv ((q + -hf) * lbK E0 q) (ofR (R.ofQ 1)) := kern_mul (far_dsq (Nat.le_refl E0) hF)
  have hz : Eqv (ofR (R.ofQ 1) + hf * lbK E0 q) (q * lbK E0 q) := by
    refine eqv_trans (add_respects (eqv_symm hK) (eqv_refl _)) ?_
    exact CE.eqv [q, lbK E0 q] (e1 := .add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 1))
      (.mul (.const (invSucc 1)) (.var 1))) (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)
  have hNK := lr_NK (lr_hu hfar) hK
  have hd : R.Le ((q.re + -R.ofQ (invSucc 3)) * normSq (lbK E0 q))
      (R.ofQ (invSucc (128 * n * (k + 1))) * R.ofQ (mq 64)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.le_abs_self' _) (normSq_nonneg _))
      (rmul_le2 hnear hNK (R.ofQ_le (invSucc_nonneg _)) (normSq_nonneg _))
  have hzs : R.Le (normSq (ofR (R.ofQ 1) + hf * lbK E0 q)) (R.ofQ (1 + mq 64 * invSucc (128 * n * (k + 1)))) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects hz) (lr_nsqK hK)) (R.le_trans (R.add_le_add
      (R.le_refl _) hd) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const 1) (.mul (.const (invSucc (128 * n * (k + 1)))) (.const (mq 64))))
      (e2 := .const (1 + mq 64 * invSucc (128 * n * (k + 1)))) fun v => by qrc
  have hx : Q.Le 0 (mq 64 * invSucc (128 * n * (k + 1))) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hpw : R.Le (normSq (pow (ofR (R.ofQ 1) + hf * lbK E0 q) n))
      (R.ofQ (1 + mq (2 * n) * (mq 64 * invSucc (128 * n * (k + 1))))) :=
    R.le_of_eqv_of_le (normSq_pow _ n) (R.le_trans (R.pw_mono (normSq_nonneg _) hzs n)
      (lr_bern hx (lrd_q1 n k) n (Nat.le_refl n)))
  exact R.le_of_le_of_eqv (lr_fin (lr_ht hpw)) (R.eqv_symm (lr_W n E0 q).1)

end Cx

end TDLean.Constructive
