/-
  TDLean.Constructive.ExpPos -- `exp x > 0`, with the witness computed.

  The rational core: at the product degree `K = pdeg M e`, the Cauchy product estimate gives
  `T_K(q) T_K(−q) ≥ 1 − 1/2`. Whichever of `q`, `−q` is `≥ 0` (a decidable rational comparison)
  has `T_K ≥ 1`; if it is `−q`, then `1 ≤ T_K(−q) ≤ C` forces `T_K(q) ≥ 1/(2C+1)`. A tail step
  moves the bound to the degree `exp` actually reads, giving a lower bound `1/(4C+2)` from index
  `2C` on (`R.PosBound`, so `1/exp x` is defined) and a positivity witness (`R.Pos`).

  Also `exp x · exp (−x) = 1`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ExpAdd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Rational lower bounds -/

theorem tm_nonneg_of {q : Q} (hq : Le 0 q) : ∀ k, Le 0 (tm q k)
  | 0 => one_nonneg
  | k + 1 => Q.mul_nonneg (Q.mul_nonneg (tm_nonneg_of hq k) hq) (invSucc_nonneg k)

/-- For `q ≥ 0`, `T_K(q) ≥ 1`. -/
theorem one_le_tay {q : Q} (hq : Le 0 q) : ∀ K, Le 1 (tay q K)
  | 0 => Q.le_refl _
  | K + 1 => Q.le_trans (one_le_tay hq K) (Q.le_add_of_nonneg_right (tm_nonneg_of hq _))

theorem tm_respects {q q' : Q} (h : Eqv q q') : ∀ k, Eqv (tm q k) (tm q' k)
  | 0 => Q.eqv_refl _
  | k + 1 => Q.mul_respects (Q.mul_respects (tm_respects h k) h) (Q.eqv_refl _)

theorem tay_respects {q q' : Q} (h : Eqv q q') : ∀ K, Eqv (tay q K) (tay q' K)
  | 0 => Q.eqv_refl _
  | K + 1 => Q.add_respects (tay_respects h K) (tm_respects h _)

theorem neg_nonneg_of_not {q : Q} (h : ¬ Le 0 q) : Le 0 (-q) := by
  have h1 := Q.lt_of_not_le h
  have h0n : (0 : Q).num = 0 := rfl
  have h0d : (0 : Q).den = 1 := rfl
  unfold Lt at h1; unfold Le
  simp only [h0n, h0d, neg_num, neg_den, Int.zero_mul, Int.natCast_one, Int.mul_one] at h1 ⊢
  omega

theorem abs_neg_le {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) : Le (abs (-q)) (mq M) :=
  le_of_eqv_of_le (Q.eqv_symm (abs_neg q)) hq

/-- `1 ≤ w ≤ C` and `t · w ≥ 1/2` give `t ≥ 1/(2C+1)`. -/
theorem lower_of_mul {t w : Q} {C : Nat} (hw : Le 1 w) (hwC : Le w (ofInt (C : Int)))
    (hP : Le (invSucc 1) (t * w)) : Le (invSucc (2 * C)) t := by
  have hw0 : Le 0 w := Q.le_trans one_nonneg hw
  cases Q.instDecidableLe 0 t with
  | isFalse ht =>
    -- `t < 0`, `w > 0` make `t · w < 0`
    exfalso
    have h1 := Q.lt_of_not_le ht
    have hwn : 0 < w.num := by
      have := hw; unfold Le at this
      change (1 : Int) * (w.den : Int) ≤ w.num * 1 at this
      have := w.den_pos_int; omega
    unfold Lt at h1
    change t.num * 1 < 0 * (t.den : Int) at h1
    unfold Le at hP
    change (1 : Int) * ((t.den * w.den : Nat) : Int) ≤ t.num * w.num * ((1 + 1 : Nat) : Int) at hP
    have htn : t.num < 0 := by omega
    have := Int.mul_neg_of_neg_of_pos htn hwn
    have hd : (0 : Int) < ((t.den * w.den : Nat) : Int) :=
      Int.ofNat_lt.2 (Nat.mul_pos t.den_pos w.den_pos)
    generalize t.num * w.num = P at this hP
    simp only [Int.natCast_add, Int.natCast_one] at hP
    omega
  | isTrue ht =>
    have h2 := Q.le_trans hP (Q.mul_le_mul ht (Q.le_refl t) hw0 hwC)
    have ha := num_nonneg_of_le ht
    unfold Le at h2 ⊢
    change (1 : Int) * ((t.den * 1 : Nat) : Int) ≤ t.num * C * ((1 + 1 : Nat) : Int) at h2
    change (1 : Int) * (t.den : Int) ≤ t.num * ((2 * C + 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int, Int.mul_one,
      Int.one_mul] at h2 ⊢
    have : t.num * (2 * (C : Int) + 1) = t.num * C * (1 + 1) + t.num := by iring
    omega

/-- **At the product degree, `T_K(q) ≥ 1/(2C+1)`** for `|q| ≤ M`. -/
theorem tay_lower {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) {e : Nat} (he : pe M 1 ≤ e) :
    Le (invSucc (2 * Cbd M)) (tay q (pdeg M e)) := by
  cases Q.instDecidableLe 0 q with
  | isTrue h => exact Q.le_trans (invSucc_le_one _) (one_le_tay h _)
  | isFalse h =>
    have hn := neg_nonneg_of_not h
    -- `T(q) T(−q) ≥ T(q + −q) − 1/2 = 1/2`
    have pc := tay_mul_close hq (abs_neg_le hq) he
    have hz : Eqv (tay (q + -q) (pdeg M e)) 1 :=
      Q.eqv_trans (tay_respects (add_neg_self q) _) (tay_zero _)
    have s := le_add_of_abs_sub_le (le_of_eqv_of_le (Q.abs_sub_comm' _ _) pc)
    have s' : Le (invSucc 1 + invSucc 1) (tay q (pdeg M e) * tay (-q) (pdeg M e) + invSucc 1) :=
      le_of_eqv_of_le (Q.eqv_trans hz (by unfold Eqv; decide)) s
    exact lower_of_mul (one_le_tay hn _)
      (Q.le_trans (le_abs_self _) (abs_tay_le_Cbd (abs_neg_le hq) _))
      (le_of_add_le_add_right s')

/-! ## The real lower bound and the witness -/

/-- **`exp x` is bounded below**: `(exp x)ₘ ≥ 1/(4C+2)` from `m = 2C` on, `C = Cbd (bound x)`. -/
def R.expPosBound (x : R) : R.PosBound (R.exp x) where
  K := 2 * Cbd (R.bound x)
  c := 2 * (2 * Cbd (R.bound x)) + 1
  bound m hm := by
    change Le _ (tay (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hL : deg (R.bound x) m ≤ pdeg (R.bound x) (pe (R.bound x) 1 + deg (R.bound x) m) := by
      unfold pdeg; omega
    have low := tay_lower hu (Nat.le_add_right (pe (R.bound x) 1) (deg (R.bound x) m))
    have tail := Q.le_trans (Q.le_trans (tay_close hu (le_deg _ m) hL) (tm_deg_le _ m))
      (invSucc_anti (i := 2 * (2 * Cbd (R.bound x)) + 1) (by omega))
    -- `1/(4C+2) + 1/(4C+2) = 1/(2C+1) ≤ T_L ≤ T_{deg} + 1/(4C+2)`
    exact le_of_add_le_add_right (Q.le_trans (le_of_eqv_of_le
      (Q.eqv_symm (invSucc_double _)) low) (Q.le_trans (le_add_of_abs_sub_le tail)
        (Q.le_refl _)))

theorem invSucc_lt {c n : Nat} (h : c < n) : Lt (invSucc n) (invSucc c) := by
  unfold Lt; change (1 : Int) * ((c + 1 : Nat) : Int) < 1 * ((n + 1 : Nat) : Int)
  rw [Int.one_mul, Int.one_mul]; exact Int.ofNat_lt.2 (Nat.succ_lt_succ h)

/-- A lower bound gives a positivity witness, at index `K + c + 1`. -/
def R.PosBound.toPos {x : R} (hx : R.PosBound x) : R.Pos x where
  n := hx.K + hx.c + 1
  witness := Q.lt_of_lt_of_le (invSucc_lt (by omega)) (hx.bound _ (by omega))

/-- **`exp x > 0`**, with its witness. -/
def R.exp_pos (x : R) : R.Pos (R.exp x) := (R.expPosBound x).toPos

/-- `1 / exp x`, defined from the computed lower bound. -/
def R.invExp (x : R) : R := R.inv (R.exp x) (R.expPosBound x)

/-! ## `exp x · exp (−x) = 1` -/

theorem R.add_neg_eqv (x : R) : R.Eqv (x + -x) (R.ofQ 0) := fun n => by
  have e : Q.Eqv ((x + -x).seq n - (R.ofQ 0).seq n) ((0 : Q) - 0) :=
    Q.add_respects (add_neg_self (x.seq (2 * n + 1))) (Q.eqv_refl _)
  exact le_of_eqv_of_le (abs_respects (Q.eqv_symm e))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **`exp x · exp (−x) = 1`**. -/
theorem R.exp_mul_exp_neg (x : R) : R.Eqv (R.exp x * R.exp (-x)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add x (-x)))
    (R.eqv_trans (R.exp_respects (R.add_neg_eqv x)) R.exp_zero)

/-! ## Uniqueness of inverses, and `exp (−x) = 1/exp x` -/

/-- `v − 1/a = (a v − 1) · (1/a)`. -/
theorem sub_inv_eqv (a v : Q) (h : 0 < a.num) : Eqv (v - inv a h) ((a * v - 1) * inv a h) := by
  have t : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (by omega)
  have h1 : (1 : Q).num = 1 := rfl
  have h1' : (1 : Q).den = 1 := rfl
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den, inv,
    Int.natCast_mul, h1, h1', t, Int.natCast_one]
  iring

/-- The bookkeeping: `((B_u · 2/(m+1) + B_v · 2/(m+1)) + 2/(m+1)) · (c+1) = D/(m+1)`. -/
theorem inv_unique_arith (Bu Bv c m : Nat) :
    Eqv ((ofInt (Bu : Int) * (invSucc m + invSucc m) + ofInt (Bv : Int) * (invSucc m + invSucc m) +
        (invSucc m + invSucc m)) * ofInt ((c + 1 : Nat) : Int))
      (ofInt (((c + 1) * (2 * Bu + 2 * Bv + 2) : Nat) : Int) * invSucc m) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **Inverses are unique**: if `u · v = 1` and `u` is bounded below, then `v = 1/u`. By Bishop's
  criterion with `N j = D(j+1)`, `D = (c+1)(2B_u + 2B_v + 2)`: at index `m`, with `p` the
  reciprocal's index and `r` the product's, `|v_m − 1/u_p| = |u_p v_m − 1| / u_p` and
  `|u_p v_m − 1| ≤ |u_p v_m − u_r v_r| + |u_r v_r − 1|`. -/
theorem R.eqv_inv_of_mul_eqv_one {u v : R} (h : R.Eqv (u * v) (R.ofQ 1)) (hu : R.PosBound u) :
    R.Eqv v (R.inv u hu) :=
  R.eqv_of_eventually _ _
    (fun j => (hu.c + 1) * (2 * R.bound u + 2 * R.bound v + 2) * (j + 1)) fun j m hm => by
    dsimp only at hm
    have hb := hu.bound (hu.idx m) (Nat.le_add_right _ _)
    change Le (abs (v.seq m - Q.inv (u.seq (hu.idx m)) (num_pos_of_ge hb))) (invSucc j)
    have hp : m ≤ hu.idx m := by
      unfold R.PosBound.idx
      have := Nat.le_mul_of_pos_left (m + 1)
        (show 0 < (hu.c + 1) * (hu.c + 1) from Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      omega
    have hB : 1 ≤ R.bound u + R.bound v := by
      have : 2 ≤ R.bound u := Nat.le_add_left 2 _
      omega
    have hr := R.le_mul_idx m hB
    have hm1 := h m
    change Le (abs (u.seq (2 * (R.bound u + R.bound v) * m + 2 * (R.bound u + R.bound v) - 1) *
      v.seq (2 * (R.bound u + R.bound v) * m + 2 * (R.bound u + R.bound v) - 1) - 1))
      (invSucc m + invSucc m) at hm1
    generalize 2 * (R.bound u + R.bound v) * m + 2 * (R.bound u + R.bound v) - 1 = r at hr hm1
    -- `|u_p v_m − u_r v_r| ≤ B_u |v_m − v_r| + B_v |u_p − u_r|`
    have e1 := abs_respects (mul_sub_mul (u.seq (hu.idx m)) (v.seq m) (u.seq r) (v.seq r))
    have q1 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) (R.bound_spec u (hu.idx m)) (abs_nonneg _)
        (Q.le_trans (v.reg m r) (Q.add_le_add (Q.le_refl _) (invSucc_anti hr))))
    have q2 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) (R.bound_spec v r) (abs_nonneg _)
        (Q.le_trans (u.reg (hu.idx m) r) (Q.add_le_add (invSucc_anti hp) (invSucc_anti hr))))
    have d1 := le_of_eqv_of_le (Q.eqv_symm e1) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add q1 q2))
    have d2 := le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split (u.seq (hu.idx m) * v.seq m)
      (u.seq r * v.seq r) 1))) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add d1 hm1))
    -- divide by `u_p ≥ 1/(c+1)`
    have e2 := Q.eqv_trans (abs_respects (sub_inv_eqv (u.seq (hu.idx m)) (v.seq m)
      (num_pos_of_ge hb))) (abs_mul _ _)
    have tot := le_of_eqv_of_le (Q.eqv_symm e2)
      (Q.mul_le_mul (abs_nonneg _) d2 (abs_nonneg _) (abs_inv_le hb))
    exact Q.le_trans (le_of_le_of_eqv tot (inv_unique_arith _ _ _ m))
      (ofInt_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m)))

/-- **`exp (−x) = 1/exp x`**. -/
theorem R.exp_neg (x : R) : R.Eqv (R.exp (-x)) (R.invExp x) :=
  R.eqv_inv_of_mul_eqv_one (R.exp_mul_exp_neg x) (R.expPosBound x)

end TDLean.Constructive
