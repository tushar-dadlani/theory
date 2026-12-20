/-
  TDLean.Constructive.CxJgLim -- **W1073: the Pólya limit `J^{d,0}(4h²/d)/8 → ξ(1/2 + 2h)` with a rate** (move 15, P2).

  With `d = D + 1` and `κ = 4/d`:

  * **`Cx.jg_link`**: `J^{d,0}(κx) = 8·Q_d(x)`, `Q_d(x) = Σ_{j ≤ d} (C(d,j) j!/dʲ)·b_j xʲ` (`Cx.jgQd`): the Jensen
    polynomial is the Taylor polynomial of `Xi(1/4 + h)` (`x = h²`) with the factors `jt D j ∈ [0, 1]`;
  * `Cx.jg_QS`: `‖Q_d(x) − Σ_{j ≤ d} b_j xʲ‖ ≤ 2A/d` on `‖x‖ ≤ U²` (`1 − jt ≤ j²/d`, `j² ≤ 4ʲ`, `|b_j| ≤ A·(3U+1)^{−2j}`);
  * **`Cx.jg_polya`**: `‖Q_d(h²) − Xi(1/4 + h)‖ ≤ (2A + jgC U)/d` on `‖h‖ ≤ U` — the Pólya limit, uniformly on discs,
    with rate `C/d`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgHyp

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Powers of rationals -/

theorem jg_pq_resp {a b : Q} (h : Q.Eqv a b) : ∀ k, Q.Eqv (liPq a k) (liPq b k)
  | 0 => Q.eqv_refl _
  | k + 1 => Q.mul_respects (jg_pq_resp h k) h

theorem jg_pq2 (q : Q) : ∀ j, Q.Eqv (liPq q (2 * j)) (liPq (q * q) j)
  | 0 => Q.eqv_refl _
  | j + 1 => by
    rw [Nat.mul_succ]
    show Q.Eqv (liPq q (2 * j) * q * q) (liPq (q * q) j * (q * q))
    refine Q.eqv_trans ?_ (Q.mul_respects (jg_pq2 q j) (Q.eqv_refl _))
    generalize liPq q (2 * j) = a
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem jg_pq_mono {a b : Q} (h0 : Q.Le 0 a) (h : Q.Le a b) : ∀ k, R.Le (R.ofQ (liPq a k)) (R.ofQ (liPq b k))
  | 0 => R.le_refl _
  | k + 1 => by
    have ih := jg_pq_mono h0 h k
    refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (rmul_le2 ih (R.ofQ_le h)
      (R.le_trans (R.ofQ_le (ls_pq_nonneg h0 k)) ih) (R.ofQ_le h0)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

theorem jg_sq4 : ∀ j, j * j ≤ 4 ^ j
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
    have ih := jg_sq4 (j + 1)
    have e : (j + 2) * (j + 2) ≤ 4 * ((j + 1) * (j + 1)) := by
      have e1 : (j + 2) * (j + 2) = j * j + 4 * j + 4 := by iring
      have e2 : 4 * ((j + 1) * (j + 1)) = 4 * (j * j) + 8 * j + 4 := by iring
      omega
    calc (j + 2) * (j + 2) ≤ 4 * ((j + 1) * (j + 1)) := e
      _ ≤ 4 * 4 ^ (j + 1) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (j + 2) := by rw [Nat.pow_succ 4 (j + 1)]; iring

theorem jg_pq_nat (n : Nat) : ∀ k, Q.Eqv (liPq (mq n) k) (mq (n ^ k))
  | 0 => by show Q.Eqv 1 (mq (n ^ 0)); rw [Nat.pow_zero]; decide
  | k + 1 => by
    have ih := jg_pq_nat n k
    show Q.Eqv (liPq (mq n) k * mq n) (mq (n ^ (k + 1)))
    refine Q.eqv_trans (Q.mul_respects ih (Q.eqv_refl _)) ?_
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Nat.pow_succ]; push_cast; iring

theorem jg_mq_nat_le {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; push_cast; omega

theorem jg_pw_mono {a b : R} (ha : R.Le (R.ofQ 0) a) (hab : R.Le a b) : ∀ k, R.Le (R.pw a k) (R.pw b k)
  | 0 => R.le_refl _
  | k + 1 => rmul_le2 (jg_pw_mono ha hab k) hab (R.le_trans (R.pw_nonneg ha k) (jg_pw_mono ha hab k)) ha

/-- `Σ_{j ≤ N} 2^{−j} ≤ 2`. -/
theorem jg_geo_id : ∀ N, Q.Eqv (sumTo (liPq (invSucc 1)) N + liPq (invSucc 1) N) (mq 2)
  | 0 => by decide
  | N + 1 => by
    have ih := jg_geo_id N
    show Q.Eqv (sumTo (liPq (invSucc 1)) N + liPq (invSucc 1) (N + 1) + liPq (invSucc 1) N * invSucc 1) _
    refine Q.eqv_trans ?_ ih
    show Q.Eqv (sumTo (liPq (invSucc 1)) N + liPq (invSucc 1) N * invSucc 1 + liPq (invSucc 1) N * invSucc 1) _
    generalize sumTo (liPq (invSucc 1)) N = s; generalize liPq (invSucc 1) N = p
    unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem jg_geo (N : Nat) : R.Le (R.sumR (fun j => R.ofQ (liPq (invSucc 1) j)) N) (R.ofQ (mq 2)) := by
  refine R.le_of_eqv_of_le (R.sumR_ofQ _ N) (R.le_trans ?_ (R.le_of_eqv (R.ofQ_eqv (jg_geo_id N))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (sumTo (liPq (invSucc 1)) N))
    (e2 := .add (.const (sumTo (liPq (invSucc 1)) N)) (.const 0)) fun v => by
      simp only [RE.ev]; generalize sumTo (liPq (invSucc 1)) N = s
      unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (ls_pq_nonneg (invSucc_nonneg 1) N))) (R.le_of_eqv R.ofQ_add)

theorem jg_norm_dsum (f : Nat → Cx) : ∀ N, R.Le (norm (dsum f N)) (R.sumR (fun k => norm (f k)) N)
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (norm_add_le _ _) (R.add_le_add (jg_norm_dsum f N) (R.le_refl _))

/-! ## The link -/

/-- `Q_d(x) = Σ_{j ≤ d} jt(D,j)·b_j·xʲ` for `d = D + 1`. -/
def jgQd (D : Nat) (x : Cx) : Cx := dsum (fun j => ofR (R.ofQ (jt D j) * jb j) * pow x j) (D + 1)

theorem jg_ofR2 (X Y : R) (P : Cx) : Eqv (ofR X * (ofR Y * P)) (ofR (X * Y) * P) :=
  eqv_trans (CE.eqv [ofR X, ofR Y, P] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering))
    (mul_respects (eqv_symm (ofR_mul' X Y)) (eqv_refl P))

theorem jg_link_cx (b g l t : Q) (J : R) (P : Cx) (h : Q.Eqv (b * g * l) (mq 8 * t)) :
    Eqv (ofR (R.ofQ b * (R.ofQ g * J)) * (ofR (R.ofQ l) * P)) (ofR (R.ofQ (mq 8)) * (ofR (R.ofQ t * J) * P)) := by
  refine eqv_trans (jg_ofR2 _ _ P) (eqv_trans (mul_respects (ofR_respects' ?_) (eqv_refl P)) (eqv_symm (jg_ofR2 _ _ P)))
  refine R.eqv_trans (RE.eqv [J] (e1 := .mul (.mul (.const b) (.mul (.const g) (.var 0))) (.const l))
    (e2 := .mul (.const (b * g * l)) (.var 0)) fun v => by qrc) (R.eqv_trans (R.mul_respects (R.ofQ_eqv h) (R.eqv_refl J)) ?_)
  exact RE.eqv [J] (e1 := .mul (.const (mq 8 * t)) (.var 0)) (e2 := .mul (.const (mq 8)) (.mul (.const t) (.var 0)))
    fun v => by qrc

theorem jg_link_q (B F : Nat) (L1 L2 Lb : Q) (h : Q.Eqv (L1 * L2) Lb) :
    Q.Eqv (mq B * (mq (8 * F) * L1) * L2) (mq 8 * (mq (B * F) * Lb)) := by
  refine Q.eqv_trans ?_ (Q.eqv_trans (Q.mul_respects (Q.eqv_refl (mq 8 * mq (B * F))) h) ?_)
  · unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  · unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem jg_pq_14 (D j : Nat) : Q.Eqv (liPq (invSucc 3) j * liPq (mq 4 * invSucc D) j) (liPq (invSucc D) j) :=
  Q.eqv_trans (lc_pq_mul _ _ j) (jg_pq_resp (by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring) j)

/-- **`J^{d,0}(4x/d) = 8·Q_d(x)`** (`d = D + 1`). -/
theorem jg_link (D : Nat) (x : Cx) :
    Eqv (jpoly (D + 1) 0 (ofR (R.ofQ (mq 4 * invSucc D)) * x)) (ofR (R.ofQ (mq 8)) * jgQd D x) := by
  refine eqv_trans (jpoly0 _ _) (eqv_trans (dsum_respects (fun j => ?_) (D + 1)) (dsum_cmul _ _ (D + 1)))
  have ep := eqv_trans (pow_mul (ofR (R.ofQ (mq 4 * invSucc D))) x j) (mul_respects (lx_powQ _ j) (eqv_refl _))
  refine eqv_trans (mul_respects (eqv_refl _) ep) ?_
  exact jg_link_cx _ _ _ _ (jb j) (pow x j) (jg_link_q (bin (D + 1) j) (fact j) _ _ _ (jg_pq_14 D j))

/-! ## The rate -/

theorem jg_sub_alg (t b : R) (P : Cx) :
    Eqv (ofR (t * b) * P + -(ofR b * P)) (ofR ((t + -R.ofQ 1) * b) * P) :=
  ⟨RE.eqv [t, b, P.re, P.im]
      (e1 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
        (.neg (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
      (e2 := .add (.mul (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
      fun v => by qrc,
   RE.eqv [t, b, P.re, P.im]
      (e1 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.const 0) (.var 2)))
        (.neg (.add (.mul (.var 1) (.var 3)) (.mul (.const 0) (.var 2)))))
      (e2 := .add (.mul (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)) (.var 3)) (.mul (.const 0) (.var 2)))
      fun v => by qrc⟩

theorem jg_dsum_sub (f g : Nat → Cx) : ∀ N, Eqv (dsum f N + -dsum g N) (dsum (fun j => f j + -g j) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (CE.eqv [dsum f N, dsum g N, f (N + 1), g (N + 1)]
      (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3)))) (fun v => by cering) (fun v => by cering))
      (add_respects (jg_dsum_sub f g N) (eqv_refl _))

theorem jg_bu (U : Nat) : Q.Le (invSucc (3 * U) * mq U) (invSucc 2) := by
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; omega

/-- `j²·(3U+1)^{−2j}·U^{2j} ≤ 2^{−j}`. -/
theorem jg_term_q (U j : Nat) :
    R.Le (R.ofQ (mq (j * j) * liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j)) (R.ofQ (liPq (invSucc 1) j)) := by
  have e1 : Q.Eqv (liPq (mq 4) j * liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j)
      (liPq (mq 4 * ((invSucc (3 * U) * mq U) * (invSucc (3 * U) * mq U))) j) := by
    refine Q.eqv_trans (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (jg_pq2 _ j)) (Q.eqv_refl _)) ?_
    refine Q.eqv_trans (Q.mul_respects (lc_pq_mul _ _ j) (Q.eqv_refl _)) (Q.eqv_trans (lc_pq_mul _ _ j) ?_)
    refine jg_pq_resp ?_ j
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  have hb := jg_bu U
  have hb0 : Q.Le 0 (invSucc (3 * U) * mq U) := Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _)
  have hsq : R.Le (R.ofQ (mq 4 * ((invSucc (3 * U) * mq U) * (invSucc (3 * U) * mq U)))) (R.ofQ (invSucc 1)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mul2 _ _))))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) (rmul_le2 (R.ofQ_le hb) (R.ofQ_le hb)
        (R.ofQ_le (invSucc_nonneg 2)) (R.ofQ_le hb0))) (R.le_of_eqv_of_le ?_ (R.ofQ_le (by decide : Q.Le (mq 4 * (invSucc 2 * invSucc 2)) (invSucc 1)))))
    exact R.eqv_symm (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mul2 _ _)))
  have h4 : R.Le (R.ofQ (mq (j * j))) (R.ofQ (liPq (mq 4) j)) :=
    R.le_trans (R.ofQ_le (jg_mq_nat_le (jg_sq4 j))) (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (jg_pq_nat 4 j))))
  have hr0 : Q.Le 0 (liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j) :=
    Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg _) _) (ls_pq_nonneg (ofInt_nonneg _) _)
  refine R.le_trans (R.le_of_eqv (R.ofQ_eqv (by
    generalize liPq (invSucc (3 * U)) (2 * j) = a; generalize liPq (mq (U * U)) j = b
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring :
      Q.Eqv (mq (j * j) * liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j)
        (mq (j * j) * (liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j))))) ?_
  refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_nonneg h4 (R.ofQ_le hr0)) ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (Q.eqv_trans (by
    generalize liPq (invSucc (3 * U)) (2 * j) = a; generalize liPq (mq (U * U)) j = b; generalize liPq (mq 4) j = c
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring :
      Q.Eqv (liPq (mq 4) j * (liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j))
        (liPq (mq 4) j * liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j)) e1)))) ?_
  exact jg_pq_mono (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg hb0 hb0)) (R.ofQ_le_reflect hsq) j

theorem jg_absb (t b : R) (P : Cx) : R.Le (norm (ofR ((t + -R.ofQ 1) * b) * P))
    (R.abs (R.ofQ 1 + -t) * R.abs b * norm P) := by
  refine R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (norm_ofR _)
    (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_respects (RE.eqv [t]
      (e1 := .add (.var 0) (.neg (.const 1))) (e2 := .neg (.add (.const 1) (.neg (.var 0)))) fun v => by qrc))
      (R.abs_neg_eqv _)) (R.eqv_refl _))))) (norm_nonneg _))

/-- **`‖Q_d(x) − Σ_{j ≤ d} b_j xʲ‖ ≤ 2A/d`** on `‖x‖ ≤ U²` (`A = jbA (3U)`, `d = D + 1`). -/
theorem jg_QS (D U : Nat) (x : Cx) (hx : R.Le (norm x) (R.ofQ (mq (U * U)))) :
    R.Le (norm (jgQd D x + -dsum (fun j => ofR (jb j) * pow x j) (D + 1)))
      (R.ofQ (mq (2 * jbA (3 * U)) * invSucc D)) := by
  refine R.le_of_eqv_of_le (norm_respects (jg_dsum_sub _ _ _)) (R.le_trans (jg_norm_dsum _ _) ?_)
  have hterm : ∀ j, R.Le (norm (ofR (R.ofQ (jt D j) * jb j) * pow x j + -(ofR (jb j) * pow x j)))
      (R.ofQ (mq (jbA (3 * U)) * invSucc D) * R.ofQ (liPq (invSucc 1) j)) := fun j => by
    refine R.le_of_eqv_of_le (norm_respects (jg_sub_alg _ _ _)) (R.le_trans (jg_absb _ _ _) ?_)
    have h1 := (jt_bd D j).2
    have h1' : R.Le (R.abs (R.ofQ 1 + -R.ofQ (jt D j))) (R.ofQ (mq (j * j) * invSucc D)) :=
      R.le_of_eqv_of_le (R.abs_of_nonneg (R.sub_nonneg (jt_bd D j).1)) h1
    have h2 := jb_bd (3 * U) j
    have h3 : R.Le (norm (pow x j)) (R.ofQ (liPq (mq (U * U)) j)) :=
      R.le_trans (norm_pow_le_pw x j) (R.le_trans (jg_pw_mono (norm_nonneg x) hx j) (R.le_of_eqv (li_pw_ofQ _ j)))
    have hn1 : R.Le (R.ofQ 0) (R.ofQ (mq (j * j) * invSucc D)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg D))
    have hn2 : R.Le (R.ofQ 0) (R.ofQ (mq (jbA (3 * U)) * liPq (invSucc (3 * U)) (2 * j))) :=
      R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg _) _))
    have i1 := rmul_le2 h1' h2 hn1 (R.abs_nonneg _)
    refine R.le_trans (rmul_le2 i1 h3 (R.mul_nonneg hn1 hn2) (norm_nonneg _)) ?_
    have hq := jg_term_q U j
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (j * j) * invSucc D))
        (.const (mq (jbA (3 * U)) * liPq (invSucc (3 * U)) (2 * j)))) (.const (liPq (mq (U * U)) j)))
      (e2 := .mul (.const (mq (jbA (3 * U)) * invSucc D)) (.const (mq (j * j) * liPq (invSucc (3 * U)) (2 * j) * liPq (mq (U * U)) j)))
      fun v => by
        simp only [RE.ev]; generalize liPq (invSucc (3 * U)) (2 * j) = a; generalize liPq (mq (U * U)) j = b
        generalize jbA (3 * U) = A; generalize invSucc D = i
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)) ?_
    exact R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) hq
  refine R.le_trans (R.sumR_le (fun j _ => hterm j)) (R.le_trans (R.le_of_eqv (R.sumR_smul _ _ _)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (jg_geo (D + 1)))
    (R.le_of_eqv ?_)
  refine RE.eqv [] (e1 := .mul (.const (mq (jbA (3 * U)) * invSucc D)) (.const (mq 2)))
    (e2 := .const (mq (2 * jbA (3 * U)) * invSucc D)) fun v => ?_
  simp only [RE.ev]; generalize jbA (3 * U) = A; generalize invSucc D = i
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem jg_pq_half (k : Nat) : R.Le (R.ofQ (liPq (invSucc 1) k)) (R.ofQ (invSucc k)) := by
  induction k with
  | zero => exact R.le_of_eqv (R.ofQ_eqv (by decide))
  | succ k ih =>
    refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_nonneg ih (R.ofQ_le (invSucc_nonneg 1)))
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le ?_)))
    unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **The Pólya limit with rate `C/d`**: `‖Q_d(h²) − Xi(1/4 + h)‖ ≤ (2A + jgC U)/d` on `‖h‖ ≤ U`. -/
theorem jg_polya (D : Nat) (h : Cx) {U : Nat} (hU : R.Le (norm h) (R.ofQ (mq U))) :
    R.Le (norm (jgQd D (h * h) + -Xi (jq + h)))
      (R.ofQ (mq (2 * jbA (3 * U)) * invSucc D) + R.ofQ (jgC U * invSucc D)) := by
  have hx : R.Le (norm (h * h)) (R.ofQ (mq (U * U))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hU hU (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg h))
      (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring :
        Q.Eqv (mq (U * U)) (mq U * mq U))) (ofQ_mul2 _ _)))))
  have s1 := jg_QS D U (h * h) hx
  have s2 := jg_ser h hU D
  have hD : R.Le (R.ofQ (jgC U * liPq (invSucc 1) (2 * D + 1 + 1))) (R.ofQ (jgC U * invSucc D)) := by
    refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (jg_pq_half _) (R.ofQ_le (invSucc_anti (by omega))))) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  have e : Eqv (jgQd D (h * h) + -Xi (jq + h))
      ((jgQd D (h * h) + -dsum (fun j => ofR (jb j) * pow (h * h) j) (D + 1)) +
        -(Xi (jq + h) + -dsum (fun j => ofR (jb j) * pow (h * h) j) (D + 1))) :=
    CE.eqv [jgQd D (h * h), Xi (jq + h), dsum (fun j => ofR (jb j) * pow (h * h) j) (D + 1)]
      (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (fun v => by cering) (fun v => by cering)
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.add_le_add s1
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans s2 hD))))

end Cx

end TDLean.Constructive
