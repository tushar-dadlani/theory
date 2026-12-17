/-
  TDLean.Constructive.Pi -- `π`, as twice the zero of `cos` in `[1, 2]`.

  The zero is found by a **trisection** that keeps genuine signs: an interval `[a, a + w]` with
  `cos a ≥ 0 ≥ cos (a + w)`. At `p = a + w/3` one rational test of `cos p` decides between
  `[p, a + w]` (then `cos p ≥ 0`) and `[a, a + 2w/3]` (then `cos (a + 2w/3) ≤ 0`, by the slope
  `cos p − cos (p + d) ≥ d/6` on `[1, 2]`). The slope comes from
  `cos (x − y) − cos (x + y) = 2 sin x sin y` and the alternating lower bound
  `sin q ≥ q − q³/6` on `[0, 2]`. The left ends form a regular sequence `z`; `R.cos_lip` and the
  signs at both ends give `cos z = 0`. With `π = 2z`, the double-angle and addition formulas give
  `cos π = −1`, `sin π = 0`, and the half-turn and full-turn periodicities.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.TrigId
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## `sin q ≥ q − q³/6` on `[0, 2]` -/

theorem Q.neg_le_neg' {a b : Q} (h : Le a b) : Le (-b) (-a) := by
  unfold Le at *; simp only [neg_num, neg_den, Int.neg_mul]; omega

/-- The terms decrease: `q^{n+2}/(n+2)! ≤ qⁿ/n!` for `0 ≤ q ≤ 2`, `n ≥ 1`. -/
theorem tm_step2_le {q : Q} (hq0 : Le 0 q) (hq2 : Le q 2) {n : Nat} (hn : 1 ≤ n) :
    Le (tm q (n + 2)) (tm q n) := by
  change Le (tm q n * q * invSucc n * q * invSucc (n + 1)) _
  have e := quad_term_eqv (tm q n) q (invSucc n) (invSucc (n + 1))
  have ht := tm_nonneg_of hq0 n
  have qq : Le (q * q) 4 := le_of_le_of_eqv (Q.mul_le_mul hq0 hq2 hq0 hq2) (by unfold Eqv; decide)
  have II : Le (invSucc n * invSucc (n + 1)) (invSucc 1 * invSucc 2) :=
    Q.mul_le_mul (invSucc_nonneg _) (invSucc_anti hn) (invSucc_nonneg _)
      (invSucc_anti (by omega))
  have f : Le ((q * q) * (invSucc n * invSucc (n + 1))) 1 :=
    Q.le_trans (Q.mul_le_mul (Q.mul_nonneg hq0 hq0) qq
      (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) II) (by unfold Le; decide)
  refine le_of_eqv_of_le (Q.eqv_symm e) (Q.le_trans (Q.le_of_eqv (show Eqv _
    (tm q n * ((q * q) * (invSucc n * invSucc (n + 1)))) by
      unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring))
    (Q.le_trans (Q.mul_le_mul ht (Q.le_refl _)
      (Q.mul_nonneg (Q.mul_nonneg hq0 hq0) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) f)
      (Q.le_of_eqv (show Eqv (tm q n * 1) (tm q n) by
        unfold Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, Int.natCast_mul]; iring))))

theorem le_add_sub_of_le {S t1 t2 : Q} (h : Le t2 t1) : Le S ((S + t1) + -t2) :=
  le_of_eqv_of_le (show Eqv ((S + t2) + -t2) S by
      unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    (Q.add_le_add (Q.add_le_add (Q.le_refl S) h) (Q.le_refl _))

theorem sinT_odd_ge {q : Q} (hq0 : Le 0 q) (hq2 : Le q 2) :
    ∀ j, Le (sinT q 1) (sinT q (1 + 2 * j))
  | 0 => Q.le_refl _
  | j + 1 => by
    change Le _ ((sinT q (1 + 2 * j) + sgn (1 + 2 * j + 1) (tm q (2 * (1 + 2 * j + 1) + 1))) +
      sgn (1 + 2 * j + 1 + 1) (tm q (2 * (1 + 2 * j + 1 + 1) + 1)))
    unfold sgn
    rw [if_pos (by omega), if_neg (by omega)]
    exact Q.le_trans (sinT_odd_ge hq0 hq2 j) (le_add_sub_of_le
      (tm_step2_le hq0 hq2 (n := 2 * (1 + 2 * j + 1) + 1) (by omega)))

/-- **The alternating lower bound**: `sinT q K ≥ sinT q 1 = q − q³/6` for `0 ≤ q ≤ 2`, `K ≥ 1`. -/
theorem sinT_ge {q : Q} (hq0 : Le 0 q) (hq2 : Le q 2) {K : Nat} (hK : 1 ≤ K) :
    Le (sinT q 1) (sinT q K) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, K = 1 + 2 * j ∨ K = 1 + 2 * j + 1 := ⟨(K - 1) / 2, by omega⟩
  · exact sinT_odd_ge hq0 hq2 j
  · change Le _ (sinT q (1 + 2 * j) + sgn (1 + 2 * j + 1) (tm q (2 * (1 + 2 * j + 1) + 1)))
    unfold sgn
    rw [if_pos (by omega)]
    exact Q.le_trans (sinT_odd_ge hq0 hq2 j) (Q.le_add_of_nonneg_right (tm_nonneg_of hq0 _))

/-- `q − q³/6 ≥ q (1 − c/6)` for `q² ≤ c`. -/
theorem sinT_one_ge {q c : Q} (hq0 : Le 0 q) (hc : Le (q * q) c) :
    Le (q + -(q * c * ⟨1, 6, by decide⟩)) (sinT q 1) := by
  have e : Eqv (sinT q 1) (q + -(q * (q * q) * ⟨1, 6, by decide⟩)) := by
    change Eqv (1 * q * invSucc 0 + -(1 * q * invSucc 0 * q * invSucc 1 * q * invSucc 2)) _
    unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)
  refine le_of_le_of_eqv (Q.add_le_add (Q.le_refl q) (Q.neg_le_neg' ?_)) (Q.eqv_symm e)
  exact Q.mul_le_mul (Q.mul_nonneg hq0 (Q.mul_nonneg hq0 hq0)) (Q.mul_le_mul hq0 (Q.le_refl q)
    (Q.mul_nonneg hq0 hq0) hc) (by unfold Le; decide) (Q.le_refl _)

/-! ## Lower bounds on the reals -/

/-- At a rational point `q ∈ [0, 2]`: `sin q ≥ q − q³/6`. -/
theorem R.sin_ofQ_ge {q : Q} (hq0 : Q.Le 0 q) (hq2 : Q.Le q 2) :
    R.Le (R.ofQ (sinT q 1)) (R.sin (R.ofQ q)) := fun n =>
  Q.le_trans (sinT_ge hq0 hq2 (show 1 ≤ deg (R.bound (R.ofQ q)) n by unfold deg; omega))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem mul_nonneg_aux {a b e T : Q} (ha : Le 0 (a + e)) (hb : Le 0 (b + e)) (he : Le 0 e)
    (hT : Le (e * (a + e) + e * (b + e)) T) : Le 0 (a * b + T) := by
  have e1 : Eqv ((a + e) * (b + e) + (e * e + (T - (e * (a + e) + e * (b + e))))) (a * b + T) := by
    unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      Int.natCast_mul]; iring
  refine le_of_le_of_eqv (add_nonneg (Q.mul_nonneg ha hb) (add_nonneg (Q.mul_nonneg he he) ?_)) e1
  exact le_sub_of_add_le (le_of_eqv_of_le (Q.eqv_symm (add_zero' _ 0 rfl)) hT)

theorem mul_nonneg_err (Bu Bv r : Nat) :
    Eqv ((invSucc r + invSucc r) * (ofInt (Bu : Int) + 2) +
        (invSucc r + invSucc r) * (ofInt (Bv : Int) + 2))
      (ofInt ((2 * (Bu + Bv + 4) : Nat) : Int) * invSucc r) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **A product of nonnegative reals is nonnegative.** -/
theorem R.mul_nonneg {u v : R} (hu : R.Le (R.ofQ 0) u) (hv : R.Le (R.ofQ 0) v) :
    R.Le (R.ofQ 0) (u * v) :=
  R.le_of_eventually _ _ (fun j => 2 * (R.bound u + R.bound v + 4) * (j + 1)) fun j m hm => by
    dsimp only at hm
    rw [R.mul_seq]
    change Q.Le 0 (u.seq (pidx u v m) * v.seq (pidx u v m) + invSucc j)
    have hr := le_pidx u v m
    generalize pidx u v m = r at hr ⊢
    have a : Q.Le 0 (u.seq r + (invSucc r + invSucc r)) :=
      Q.le_of_eqv_of_le (Q.zero_add_eqv _) (hu r)
    have b : Q.Le 0 (v.seq r + (invSucc r + invSucc r)) :=
      Q.le_of_eqv_of_le (Q.zero_add_eqv _) (hv r)
    have he := add_nonneg (invSucc_nonneg r) (invSucc_nonneg r)
    have e2 : Q.Le (invSucc r + invSucc r) 2 := Q.le_trans (Q.add_le_add (invSucc_le_one r)
      (invSucc_le_one r)) (by unfold Q.Le; decide)
    have bu : Q.Le (u.seq r + (invSucc r + invSucc r)) (ofInt (R.bound u : Int) + 2) :=
      Q.add_le_add (Q.le_trans (le_abs_self _) (R.bound_spec u r)) e2
    have bv : Q.Le (v.seq r + (invSucc r + invSucc r)) (ofInt (R.bound v : Int) + 2) :=
      Q.add_le_add (Q.le_trans (le_abs_self _) (R.bound_spec v r)) e2
    refine mul_nonneg_aux a b he (Q.le_trans (Q.add_le_add
      (Q.mul_le_mul he (Q.le_refl _) a bu) (Q.mul_le_mul he (Q.le_refl _) b bv))
      (Q.le_trans (Q.le_of_eqv (mul_nonneg_err _ _ r)) (ofInt_mul_invSucc_le ?_)))
    have : 2 * (R.bound u + R.bound v + 4) * (j + 1) ≤ m := hm
    omega

/-- **Lower bounds multiply**: `α ≤ a`, `β ≤ b` with `α, β ≥ 0` give `αβ ≤ ab`. -/
theorem R.mul_ge {a b : R} {α β : Q} (hα : Q.Le 0 α) (hβ : Q.Le 0 β)
    (ha : R.Le (R.ofQ α) a) (hb : R.Le (R.ofQ β) b) : R.Le (R.ofQ (α * β)) (a * b) := by
  have z : ∀ {c : Q} {x : R}, R.Le (R.ofQ c) x → R.Le (R.ofQ 0) (x + -R.ofQ c) := fun h =>
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const _) (.neg (.const _)))
      fun v => by
        simp only [RE.ev]
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
      (R.add_le_add h (R.le_refl _))
  have p1 := R.mul_le_mul_ofQ hα (z hb)
  have p2 := R.mul_le_mul_ofQ hβ (z ha)
  have p3 := R.mul_nonneg (z ha) (z hb)
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ (α * β)))
    (R.add_le_add (R.add_le_add p1 p2) p3)) ?_)
  · exact RE.eqv [] (e1 := .const (α * β)) (e2 := .add (.const (α * β))
      (.add (.add (.mul (.const α) (.const 0)) (.mul (.const β) (.const 0))) (.const 0)))
      fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  · exact RE.eqv [a, b] (e1 := .add (.const (α * β)) (.add (.add
        (.mul (.const α) (.add (.var 1) (.neg (.const β))))
        (.mul (.const β) (.add (.var 0) (.neg (.const α)))))
        (.mul (.add (.var 0) (.neg (.const α))) (.add (.var 1) (.neg (.const β))))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring

/-! ## The slope of `cos` on `[1, 2]` -/

def qhalf : Q := ⟨1, 2, by decide⟩
def qthird : Q := ⟨1, 3, by decide⟩
def qsixth : Q := ⟨1, 6, by decide⟩
def q12 : Q := ⟨1, 12, by decide⟩

/-- `sin x ≥ 1/3` at rational `x ∈ [1, 2]`. -/
theorem R.sin_ge_third {x : Q} (h1 : Q.Le 1 x) (h2 : Q.Le x 2) :
    R.Le (R.ofQ qthird) (R.sin (R.ofQ x)) := by
  have hx0 : Q.Le 0 x := Q.le_trans (by unfold Q.Le; decide) h1
  have hc : Q.Le (x * x) 4 :=
    Q.le_of_le_of_eqv (Q.mul_le_mul hx0 h2 hx0 h2) (by unfold Q.Eqv; decide)
  refine R.le_trans (R.ofQ_le ?_) (R.sin_ofQ_ge hx0 h2)
  refine Q.le_trans ?_ (sinT_one_ge hx0 hc)
  refine Q.le_trans (Q.le_trans (Q.le_of_eqv (show Q.Eqv qthird (1 * qthird) by
      unfold Q.Eqv qthird; decide))
    (Q.mul_le_mul (by unfold Q.Le; decide) h1 (by unfold Q.Le qthird; decide) (Q.le_refl _)))
    (Q.le_of_eqv ?_)
  unfold Q.Eqv qthird; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl, Int.natCast_mul]; iring

/-- `sin y ≥ y/2` at rational `y ∈ [0, 1]`. -/
theorem R.sin_ge_half {y : Q} (h0 : Q.Le 0 y) (h1 : Q.Le y 1) :
    R.Le (R.ofQ (y * qhalf)) (R.sin (R.ofQ y)) := by
  have hc : Q.Le (y * y) 1 :=
    Q.le_of_le_of_eqv (Q.mul_le_mul h0 h1 h0 h1) (by unfold Q.Eqv; decide)
  refine R.le_trans (R.ofQ_le ?_) (R.sin_ofQ_ge h0 (Q.le_trans h1 (by unfold Q.Le; decide)))
  refine Q.le_trans ?_ (sinT_one_ge h0 hc)
  refine Q.le_trans (Q.mul_le_mul h0 (Q.le_refl y) (by unfold Q.Le qhalf; decide)
    (show Q.Le qhalf ⟨5, 6, by decide⟩ by unfold Q.Le qhalf; decide)) (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]; iring

/-- **The slope**: `cos (p + d) + d/6 ≤ cos p` for rational `1 ≤ p`, `0 ≤ d ≤ 1`, `p + d ≤ 2`,
  from `cos (x − y) − cos (x + y) = 2 sin x sin y` at `x = p + d/2`, `y = d/2`. -/
theorem R.cos_slope {p d : Q} (hp : Q.Le 1 p) (hd0 : Q.Le 0 d) (hd1 : Q.Le d 1)
    (hpd : Q.Le (p + d) 2) :
    R.Le (R.cos (R.ofQ (p + d)) + R.ofQ (d * qsixth)) (R.cos (R.ofQ p)) := by
  have hy0 : Q.Le 0 (d * qhalf) := Q.mul_nonneg hd0 (by unfold Q.Le qhalf; decide)
  have hy1 : Q.Le (d * qhalf) 1 := Q.le_trans (Q.mul_le_mul hd0 hd1
    (by unfold Q.Le qhalf; decide) (Q.le_refl _)) (by unfold Q.Le qhalf; decide)
  have hyd : Q.Le (d * qhalf) d := Q.le_of_le_of_eqv (Q.mul_le_mul hd0 (Q.le_refl d)
    (by unfold Q.Le qhalf; decide) (show Q.Le qhalf 1 by unfold Q.Le qhalf; decide))
    (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
  have hx1 : Q.Le 1 (p + d * qhalf) := Q.le_trans hp (Q.le_add_of_nonneg_right hy0)
  have hx2 : Q.Le (p + d * qhalf) 2 := Q.le_trans (Q.add_le_add (Q.le_refl p) hyd) hpd
  have ex1 : R.Eqv (R.ofQ p) (R.ofQ (p + d * qhalf) + -R.ofQ (d * qhalf)) :=
    RE.eqv [] (e1 := .const p) (e2 := .add (.const _) (.neg (.const _))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have ex2 : R.Eqv (R.ofQ (p + d)) (R.ofQ (p + d * qhalf) + R.ofQ (d * qhalf)) :=
    RE.eqv [] (e1 := .const (p + d)) (e2 := .add (.const _) (.const _)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]
      first | iring | (push_cast; iring)
  have cp := R.eqv_trans (R.cos_respects ex1) (R.cos_sub _ _)
  have cq := R.eqv_trans (R.cos_respects ex2) (R.cos_add _ _)
  have pr := R.mul_ge (by unfold Q.Le qthird; decide) (Q.mul_nonneg hy0
    (by unfold Q.Le qhalf; decide)) (R.sin_ge_third hx1 hx2) (R.sin_ge_half hy0 hy1)
  refine R.le_of_eqv_of_le (R.add_respects cq (R.eqv_refl _)) ?_
  refine R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (RE.eqv []
    (e1 := .const (d * qsixth))
    (e2 := .add (.const (qthird * (d * qhalf * qhalf))) (.const (qthird * (d * qhalf * qhalf))))
    fun v => by
      simp only [RE.ev]
      unfold Q.Eqv qthird qhalf qsixth; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul]; first | iring | (push_cast; iring))) ?_
  refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.add_le_add pr pr)) ?_
  refine R.eqv_trans ?_ (R.eqv_symm cp)
  exact RE.eqv [R.cos (R.ofQ (p + d * qhalf)) * R.cos (R.ofQ (d * qhalf)),
      R.sin (R.ofQ (p + d * qhalf)) * R.sin (R.ofQ (d * qhalf))]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.var 1)))
    (e2 := .add (.var 0) (.var 1)) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-! ## Rational evaluation at rational points -/

/-- A series at a rational point `|a| ≤ 2` is within `2^K/K! + 1/(n+1)` of `P a K`, `K ≥ 4`. -/
theorem R.ofSeries_ofQ_close (S : Series) {a : Q} (ha : Q.Le (Q.abs a) (mq 2)) {K : Nat}
    (hK : 4 ≤ K) (n : Nat) :
    Q.Le (Q.abs ((R.ofSeries S (R.ofQ a)).seq n - S.P a K)) (tm (mq 2) K + invSucc n) := by
  change Q.Le (Q.abs (S.P a (deg (R.bound (R.ofQ a)) n) - S.P a K)) _
  have hu : Q.Le (Q.abs a) (mq (R.bound (R.ofQ a))) := R.bound_spec (R.ofQ a) 0
  cases Nat.decLe K (deg (R.bound (R.ofQ a)) n) with
  | isTrue h =>
    exact Q.le_trans (S.tail ha hK h) (Q.le_add_of_nonneg_right (invSucc_nonneg n))
  | isFalse h =>
    have t := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (S.tail hu (le_deg _ n) (Nat.le_of_lt (Nat.lt_of_not_le h)))) (tm_deg_le _ n))
      (invSucc_anti (show n ≤ 2 * n + 1 by omega))
    exact Q.le_trans t (Q.le_add_of_nonneg_left (tm_nonneg 2 K))

theorem shift_ge {t z e i : Q} (h : Q.Le t (z + (e + i))) (hi : Q.Le 0 i) :
    Q.Le (t + -e) (z + (i + i)) :=
  Q.le_trans (Q.add_le_add h (Q.le_refl (-e))) (Q.le_trans (Q.le_of_eqv (show Q.Eqv _ (z + i) by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
    (Q.add_le_add (Q.le_refl z) (Q.le_add_of_nonneg_right hi)))

theorem shift_le {t z e i : Q} (h : Q.Le z (t + (e + i))) (hi : Q.Le 0 i) :
    Q.Le z ((t + e) + (i + i)) :=
  Q.le_trans h (Q.le_trans (Q.le_of_eqv (show Q.Eqv _ ((t + e) + i) by
    unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))
    (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right hi)))

theorem R.ofSeries_ofQ_ge (S : Series) {a : Q} (ha : Q.Le (Q.abs a) (mq 2)) {K : Nat}
    (hK : 4 ≤ K) : R.Le (R.ofQ (S.P a K + -(tm (mq 2) K))) (R.ofSeries S (R.ofQ a)) := fun n =>
  shift_ge (Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (R.ofSeries_ofQ_close S ha hK n))) (invSucc_nonneg n)

theorem R.ofSeries_ofQ_le (S : Series) {a : Q} (ha : Q.Le (Q.abs a) (mq 2)) {K : Nat}
    (hK : 4 ≤ K) : R.Le (R.ofSeries S (R.ofQ a)) (R.ofQ (S.P a K + tm (mq 2) K)) := fun n =>
  shift_le (Q.le_add_of_abs_sub_le (R.ofSeries_ofQ_close S ha hK n)) (invSucc_nonneg n)

/-! ## The trisection -/

theorem Q.nonneg_add_neg {e c : Q} (h : Le e c) : Le 0 (c + -e) := by
  unfold Le at *; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul,
    Int.neg_mul]; omega

theorem Q.le_of_not_le' {a b : Q} (h : ¬ Le a b) : Le b a := by unfold Le at *; omega

/-- The width `(2/3)ˢ`. -/
def pzW (s : Nat) : Q := ⟨((2 ^ s : Nat) : Int), 3 ^ s, Nat.pow_pos (by decide)⟩
/-- A third of the width, `2ˢ/3ˢ⁺¹`. -/
def pzT (s : Nat) : Q := ⟨((2 ^ s : Nat) : Int), 3 ^ (s + 1), Nat.pow_pos (by decide)⟩
/-- The test degree: `2^K/K! ≤ pzT s / 12`. -/
def pzK (s : Nat) : Nat := deg 2 (12 * 3 ^ (s + 1))

/-- The left ends: keep `[p, a + w]` when `cosT p ≥ w/36` at `p = a + w/3`, else `[a, a + 2w/3]`
  (evaluated through the normalised `cosTN`, the new end kept in lowest terms). -/
def pzA : Nat → Q
  | 0 => 1
  | s + 1 => if Q.Le (pzT s * q12) (cosTN (pzA s + pzT s) (pzK s)) then
      Q.norm (pzA s + pzT s) else pzA s

theorem pzW_split (s : Nat) : Q.Eqv (pzW s) (pzT s + pzW (s + 1)) := by
  unfold Q.Eqv pzW pzT; simp only [add_num, add_den, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem pzW_two (s : Nat) : Q.Eqv (pzW (s + 1)) (pzT s + pzT s) := by
  unfold Q.Eqv pzW pzT; simp only [add_num, add_den, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem pzT_nonneg (s : Nat) : Q.Le 0 (pzT s) := by
  unfold Q.Le pzT; change (0 : Int) * _ ≤ _ * _; rw [Int.zero_mul]; exact Int.mul_nonneg
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem pzW_nonneg (s : Nat) : Q.Le 0 (pzW s) := by
  unfold Q.Le pzW; change (0 : Int) * _ ≤ _ * _; rw [Int.zero_mul]; exact Int.mul_nonneg
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem pzT_le_one (s : Nat) : Q.Le (pzT s) 1 := by
  unfold Q.Le pzT
  change ((2 ^ s : Nat) : Int) * ((1 : Nat) : Int) ≤ (1 : Int) * ((3 ^ (s + 1) : Nat) : Int)
  rw [Int.one_mul, ← Int.natCast_mul, Nat.mul_one]
  exact Int.ofNat_le.2 (Nat.le_trans (Nat.pow_le_pow_left (by decide) s)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ s)))

theorem pzK_ge (s : Nat) : 4 ≤ pzK s := by unfold pzK deg; omega

theorem pzK_err (s : Nat) : Q.Le (tm (mq 2) (pzK s)) (pzT s * q12) := by
  refine Q.le_trans (tm_deg_le 2 _) ?_
  unfold Q.Le invSucc pzT q12
  simp only [mul_num, mul_den]
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  generalize 3 ^ (s + 1) = P
  generalize 2 ^ s = A at h1
  have : P * 12 ≤ A * (2 * (12 * P) + 1 + 1) :=
    Nat.le_trans (by omega) (Nat.mul_le_mul_right _ h1)
  have h := Int.ofNat_le.2 this
  push_cast at h ⊢
  rw [Int.one_mul, Int.mul_one]; exact h

theorem pzW_le (s : Nat) : Q.Le (pzW (s + 1)) (pzW s) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_left (pzT_nonneg s)) (Q.eqv_symm (pzW_split s))

theorem abs_le_two {a : Q} (h0 : Q.Le 0 a) (h2 : Q.Le a 2) : Q.Le (Q.abs a) (mq 2) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg h0)) h2

/-- The invariant: `[a, a + w] ⊆ [1, 2]`, `cos a ≥ 0`, `cos (a + w) ≤ 0`. -/
def pzInv (s : Nat) : Prop :=
  Q.Le 1 (pzA s) ∧ Q.Le (pzA s + pzW s) 2 ∧ R.Le (R.ofQ 0) (R.cos (R.ofQ (pzA s))) ∧
    R.Le (R.cos (R.ofQ (pzA s + pzW s))) (R.ofQ 0)

theorem one_nonneg' : Q.Le 0 1 := by unfold Q.Le; decide

theorem pzInv_zero : pzInv 0 := by
  refine ⟨Q.le_refl _, by unfold Q.Le pzA pzW; decide, ?_, ?_⟩
  · exact R.le_trans (R.ofQ_le (by unfold Q.Le; decide : Q.Le 0 (cosT 1 12 + -(tm (mq 2) 12))))
      (R.ofSeries_ofQ_ge cosSeries (by unfold Q.Le; decide) (K := 12) (by decide))
  · refine R.le_of_eqv_of_le (R.cos_respects (R.ofQ_eqv (show Q.Eqv (pzA 0 + pzW 0) (1 + 1) by
      unfold Q.Eqv pzA pzW; decide))) ?_
    exact R.le_trans (R.ofSeries_ofQ_le cosSeries (by unfold Q.Le; decide) (K := 12) (by decide))
      (R.ofQ_le (by unfold Q.Le; decide : Q.Le (cosT (1 + 1) 12 + tm (mq 2) 12) 0))

theorem add_assoc_eqv (a b c : Q) : Q.Eqv ((a + b) + c) (a + (b + c)) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- `X + c ≤ c'` with `c' = c` gives `X ≤ 0`. -/
theorem R.le_zero_of_add_le {X : R} {c c' : Q} (h : R.Le (X + R.ofQ c) (R.ofQ c'))
    (hc : Q.Eqv c' c) : R.Le X (R.ofQ 0) := by
  refine R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.const c)) (.neg (.const c))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _)) ?_)
  exact RE.eqv [] (e1 := .add (.const c') (.neg (.const c))) (e2 := .const 0) fun v => by
    simp only [RE.ev]
    exact Q.eqv_trans (Q.add_respects hc (Q.eqv_refl _)) (show Q.Eqv (c + -c) 0 by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)

theorem twelfths_eqv (t : Q) : Q.Eqv (t * q12 + t * q12) (t * qsixth) := by
  unfold Q.Eqv q12 qsixth; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **The step keeps the invariant**, and the intervals are nested. -/
theorem pzInv_succ {s : Nat} (h : pzInv s) :
    pzInv (s + 1) ∧ Q.Le (pzA s) (pzA (s + 1)) ∧
      Q.Le (pzA (s + 1) + pzW (s + 1)) (pzA s + pzW s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hT := pzT_nonneg s
  have hW' := pzW_nonneg (s + 1)
  have hsplit : Q.Eqv ((pzA s + pzT s) + pzW (s + 1)) (pzA s + pzW s) :=
    Q.eqv_trans (add_assoc_eqv _ _ _) (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm (pzW_split s)))
  have hp1 : Q.Le 1 (pzA s + pzT s) := Q.le_trans h1 (Q.le_add_of_nonneg_right hT)
  have hp0 : Q.Le 0 (pzA s + pzT s) := Q.le_trans one_nonneg' hp1
  have hp2 : Q.Le (pzA s + pzT s) 2 := Q.le_trans (Q.le_add_of_nonneg_right hW')
    (Q.le_trans (Q.le_of_eqv hsplit) h2)
  cases (inferInstance : Decidable (Q.Le (pzT s * q12) (cosTN (pzA s + pzT s) (pzK s)))) with
  | isTrue ht' =>
    have ht := Q.le_of_le_of_eqv ht' (cosTN_eqv _ _)
    have e : pzA (s + 1) = Q.norm (pzA s + pzT s) := by
      change (if _ then _ else _) = _; rw [if_pos ht']
    have hn := Q.norm_eqv (pzA s + pzT s)
    have hs' : Q.Eqv (Q.norm (pzA s + pzT s) + pzW (s + 1)) (pzA s + pzW s) :=
      Q.eqv_trans (Q.add_respects hn (Q.eqv_refl _)) hsplit
    unfold pzInv; rw [e]
    refine ⟨⟨Q.le_of_le_of_eqv hp1 (Q.eqv_symm hn), Q.le_trans (Q.le_of_eqv hs') h2, ?_, ?_⟩,
      Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right hT) (Q.eqv_symm hn), Q.le_of_eqv hs'⟩
    · exact R.le_of_le_of_eqv (R.le_trans (R.ofQ_le (Q.nonneg_add_neg
        (Q.le_trans (pzK_err s) ht)))
        (R.ofSeries_ofQ_ge cosSeries (abs_le_two hp0 hp2) (pzK_ge s)))
        (R.cos_respects (R.ofQ_eqv (Q.eqv_symm hn)))
    · exact R.le_of_eqv_of_le (R.cos_respects (R.ofQ_eqv hs')) h4
  | isFalse ht' =>
    have ht : ¬ Q.Le (pzT s * q12) (cosT (pzA s + pzT s) (pzK s)) := fun h =>
      ht' (Q.le_of_le_of_eqv h (Q.eqv_symm (cosTN_eqv _ _)))
    have e : pzA (s + 1) = pzA s := by
      change (if _ then _ else _) = _; rw [if_neg ht']
    unfold pzInv; rw [e]
    have hww : Q.Le (pzA s + pzW (s + 1)) (pzA s + pzW s) :=
      Q.add_le_add (Q.le_refl _) (pzW_le s)
    have e2 : Q.Eqv ((pzA s + pzT s) + pzT s) (pzA s + pzW (s + 1)) :=
      Q.eqv_trans (add_assoc_eqv _ _ _) (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm (pzW_two s)))
    have hpd : Q.Le ((pzA s + pzT s) + pzT s) 2 :=
      Q.le_trans (Q.le_of_eqv e2) (Q.le_trans hww h2)
    have up := R.le_trans (R.ofSeries_ofQ_le cosSeries (abs_le_two hp0 hp2) (pzK_ge s))
      (R.ofQ_le (Q.add_le_add (Q.le_of_not_le' ht) (pzK_err s)))
    have sl := R.le_trans (R.cos_slope hp1 hT (pzT_le_one s) hpd) up
    refine ⟨⟨h1, Q.le_trans hww h2, h3, ?_⟩, Q.le_refl _, hww⟩
    exact R.le_of_eqv_of_le (R.cos_respects (R.ofQ_eqv (Q.eqv_symm e2)))
      (R.le_zero_of_add_le sl (twelfths_eqv _))

theorem pzInv_all : ∀ s, pzInv s
  | 0 => pzInv_zero
  | s + 1 => (pzInv_succ (pzInv_all s)).1

/-- **Nested intervals**: `a_s ≤ a_{s+d}` and `a_{s+d} + w_{s+d} ≤ a_s + w_s`. -/
theorem pz_nest (s : Nat) : ∀ d, Q.Le (pzA s) (pzA (s + d)) ∧
    Q.Le (pzA (s + d) + pzW (s + d)) (pzA s + pzW s)
  | 0 => ⟨Q.le_refl _, Q.le_refl _⟩
  | d + 1 => by
    obtain ⟨a, b⟩ := pz_nest s d
    obtain ⟨_, c, e⟩ := pzInv_succ (pzInv_all (s + d))
    exact ⟨Q.le_trans a c, Q.le_trans e b⟩

/-- Any two left ends: `a_t ≤ a_s + (w_s + w_t)`. -/
theorem pz_le (s t : Nat) : Q.Le (pzA t) (pzA s + (pzW s + pzW t)) := by
  cases Nat.decLe s t with
  | isTrue h =>
    obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
    exact Q.le_trans (Q.le_add_of_nonneg_right (pzW_nonneg _)) (Q.le_trans (pz_nest s d).2
      (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (pzW_nonneg (s + d)))
        (add_assoc_eqv _ _ _)))
  | isFalse h =>
    obtain ⟨d, rfl⟩ : ∃ d, s = t + d := ⟨s - t, by omega⟩
    exact Q.le_trans (pz_nest t d).1 (Q.le_add_of_nonneg_right
      (add_nonneg (pzW_nonneg _) (pzW_nonneg _)))

theorem pz_abs (s t : Nat) : Q.Le (Q.abs (pzA t - pzA s)) (pzW s + pzW t) :=
  abs_sub_le_of (pz_le s t) (Q.le_trans (pz_le t s) (Q.add_le_add (Q.le_refl _)
    (Q.le_of_eqv (Q.add_comm _ _))))

theorem pow_two_three : ∀ k, 2 ^ (2 * k) * (k + 1) ≤ 3 ^ (2 * k)
  | 0 => by decide
  | k + 1 => by
    have ih := pow_two_three k
    rw [show 2 * (k + 1) = 2 * k + 2 by iring, Nat.pow_add, Nat.pow_add]
    generalize 2 ^ (2 * k) = A at ih ⊢
    generalize 3 ^ (2 * k) = B at ih ⊢
    have hA : A ≤ A * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have e : A * 2 ^ 2 * (k + 1 + 1) = 4 * (A * (k + 1)) + 4 * A := by iring
    rw [e]
    generalize A * (k + 1) = X at ih hA ⊢
    omega

/-- `w_{2k} ≤ 1/(k+1)`. -/
theorem pzW_two_le (k : Nat) : Q.Le (pzW (2 * k)) (invSucc k) := by
  unfold Q.Le pzW invSucc
  change ((2 ^ (2 * k) : Nat) : Int) * ((k + 1 : Nat) : Int) ≤
    (1 : Int) * ((3 ^ (2 * k) : Nat) : Int)
  rw [Int.one_mul, ← Int.natCast_mul]
  exact Int.ofNat_le.2 (pow_two_three k)

/-- **`π/2`**: the limit of the left ends, `zₙ = a_{2n}`. -/
def R.piHalf : R where
  seq n := pzA (2 * n)
  reg m n := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (pz_abs (2 * m) (2 * n)))
    (Q.add_le_add (pzW_two_le m) (pzW_two_le n))

/-! ## `cos (π/2) = 0` -/

theorem R.one_le_piHalf : R.Le (R.ofQ 1) R.piHalf := fun n =>
  Q.le_trans (pzInv_all (2 * n)).1 (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem pzA_le_two (t : Nat) : Q.Le (pzA t) 2 :=
  Q.le_trans (Q.le_add_of_nonneg_right (pzW_nonneg t)) (pzInv_all t).2.1

theorem pzA_nonneg (t : Nat) : Q.Le 0 (pzA t) := Q.le_trans one_nonneg' (pzInv_all t).1

theorem R.piHalf_le_two : R.Le R.piHalf (R.ofQ 2) := fun n =>
  Q.le_trans (pzA_le_two _) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.piHalf_abs : R.Le (R.abs R.piHalf) (R.ofQ (mq 2)) := fun n =>
  Q.le_trans (abs_le_two (pzA_nonneg _) (pzA_le_two _)) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- From a bound on every left end: `|π/2 − c| ≤ E`. -/
theorem R.piHalf_dist {c E : Q} (h : ∀ t, Q.Le (Q.abs (pzA t - c)) (E + pzW t)) :
    R.Le (R.abs (R.piHalf + -R.ofQ c)) (R.ofQ E) := fun n =>
  Q.le_trans (h (2 * (2 * n + 1))) (Q.add_le_add (Q.le_refl E) (Q.le_trans (pzW_two_le _)
    (Q.le_trans (invSucc_anti (show n ≤ 2 * n + 1 by omega))
      (Q.le_add_of_nonneg_right (invSucc_nonneg n)))))

theorem pz_abs_right (s t : Nat) :
    Q.Le (Q.abs (pzA t - (pzA s + pzW s))) ((pzW s + pzW s) + pzW t) := by
  have w := pzW_nonneg s
  refine abs_sub_le_of (Q.le_trans (pz_le s t) (Q.le_of_le_of_eqv
    (Q.le_add_of_nonneg_right (add_nonneg w w)) ?_))
    (Q.le_trans (Q.add_le_add (pz_le t s) (Q.le_refl _)) (Q.le_of_eqv ?_))
  · unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring
  · unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem R.le_abs_self' (u : R) : R.Le u (R.abs u) := fun n =>
  Q.le_trans (le_abs_self _) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.le_of_abs_add {X Y : R} {e : Q} (h : R.Le (R.abs (X + -Y)) (R.ofQ e)) :
    R.Le X (Y + R.ofQ e) :=
  R.le_of_eqv_of_le (RE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1)))
    (.var 1)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) h) (R.le_refl Y))
      (R.le_of_eqv (RE.eqv [Y] (e1 := .add (.const e) (.var 0)) (e2 := .add (.var 0) (.const e))
        fun v => by simp only [RE.ev]; exact Q.add_comm _ _)))

theorem R.ge_of_abs_add {X Y : R} {e : Q} (h : R.Le (R.abs (X + -Y)) (R.ofQ e)) :
    R.Le Y (X + R.ofQ e) :=
  R.le_of_eqv_of_le (RE.eqv [X, Y] (e1 := .var 1) (e2 := .add (.neg (.add (.var 0)
    (.neg (.var 1)))) (.var 0)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _)
        (R.le_of_eqv_of_le (R.abs_neg_eqv _) h)) (R.le_refl X))
      (R.le_of_eqv (RE.eqv [X] (e1 := .add (.const e) (.var 0)) (e2 := .add (.var 0) (.const e))
        fun v => by simp only [RE.ev]; exact Q.add_comm _ _)))

theorem lip_err_le (C n : Nat) {E : Q} (hE0 : Q.Le 0 E) (hE : Q.Le E (invSucc n + invSucc n)) :
    Q.Le (ofInt (C : Int) * E) (ofInt ((2 * C : Nat) : Int) * invSucc n) :=
  Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) hE0 hE)
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
      Int.natCast_mul]; first | iring | (push_cast; iring)))

/-- `|cos (π/2) − cos c| ≤ C E` from `|π/2 − c| ≤ E`, `c ∈ [0, 2]`. -/
theorem R.cos_piHalf_near {c E : Q} (hc0 : Q.Le 0 c) (hc2 : Q.Le c 2)
    (h : ∀ t, Q.Le (Q.abs (pzA t - c)) (E + pzW t)) :
    R.Le (R.abs (R.cos R.piHalf + -R.cos (R.ofQ c))) (R.ofQ (ofInt (Cbd (2 + 2) : Int) * E)) :=
  R.le_trans (R.cos_lip (M := 2) (by decide) (R.abs_ofQ_le (abs_le_two hc0 hc2)) R.piHalf_abs)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.piHalf_dist h)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (ofInt (Cbd (2 + 2) : Int))) (.const E))
      (e2 := .const (ofInt (Cbd (2 + 2) : Int) * E)) fun v => Q.eqv_refl _)))

/-- **`cos (π/2) = 0`**: at every level, `cos (π/2) ≤ cos b + 2Cw ≤ 2Cw` and
  `0 ≤ cos a ≤ cos (π/2) + Cw`. -/
theorem R.cos_piHalf : R.Eqv (R.cos R.piHalf) (R.ofQ 0) := by
  refine R.le_antisymm (R.le_of_le_add_small (c := 2 * Cbd (2 + 2)) fun n => ?_)
    (R.le_of_le_add_small (c := 2 * Cbd (2 + 2)) fun n => ?_)
  · obtain ⟨_, h2, _, h4⟩ := pzInv_all (2 * n)
    have w := pzW_nonneg (2 * n)
    have up := R.le_of_abs_add (R.cos_piHalf_near (Q.le_trans (pzA_nonneg _)
      (Q.le_add_of_nonneg_right w)) h2 (pz_abs_right (2 * n)))
    exact R.le_trans up (R.add_le_add h4 (R.ofQ_le (lip_err_le _ n (add_nonneg w w)
      (Q.add_le_add (pzW_two_le n) (pzW_two_le n)))))
  · obtain ⟨_, _, h3, _⟩ := pzInv_all (2 * n)
    have w := pzW_nonneg (2 * n)
    have lo := R.ge_of_abs_add (R.cos_piHalf_near (pzA_nonneg _) (pzA_le_two _)
      (fun t => pz_abs (2 * n) t))
    exact R.le_trans h3 (R.le_trans lo (R.add_le_add (R.le_refl _) (R.ofQ_le (lip_err_le _ n w
      (Q.le_trans (pzW_two_le n) (Q.le_add_of_nonneg_right (invSucc_nonneg n)))))))

/-! ## `π` -/

/-- **`π = 2 · (π/2)`.** -/
def R.pi : R := R.piHalf + R.piHalf

theorem R.two_le_pi : R.Le (R.ofQ 2) R.pi :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 2) (e2 := .add (.const 1) (.const 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add R.one_le_piHalf R.one_le_piHalf)

theorem R.pi_le_four : R.Le R.pi (R.ofQ 4) :=
  R.le_of_le_of_eqv (R.add_le_add R.piHalf_le_two R.piHalf_le_two)
    (RE.eqv [] (e1 := .add (.const 2) (.const 2)) (e2 := .const 4) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)

/-- **`cos π = −1`**, by `cos 2x = 2 cos² x − 1`. -/
theorem R.cos_pi : R.Eqv (R.cos R.pi) (-R.ofQ 1) :=
  R.eqv_trans (R.cos_two_cos _) (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
    (R.mul_respects R.cos_piHalf R.cos_piHalf)) (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.mul (.const 2) (.mul (.const 0) (.const 0))) (.neg (.const 1)))
      (e2 := .neg (.const 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))

/-- **`sin π = 0`**, by `sin 2x = 2 sin x cos x`. -/
theorem R.sin_pi : R.Eqv (R.sin R.pi) (R.ofQ 0) :=
  R.eqv_trans (R.sin_two _) (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) R.cos_piHalf))
    (RE.eqv [R.sin R.piHalf] (e1 := .mul (.const 2) (.mul (.var 0) (.const 0)))
      (e2 := .const 0) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (2 : Q).num = 2 from rfl, Int.mul_zero, Int.zero_mul]))

/-- **`sin (x + π) = −sin x`.** -/
theorem R.sin_add_pi (x : R) : R.Eqv (R.sin (x + R.pi)) (-R.sin x) :=
  R.eqv_trans (R.sin_add x R.pi) (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) R.cos_pi) (R.mul_respects (R.eqv_refl _) R.sin_pi))
    (RE.eqv [R.sin x, R.cos x] (e1 := .add (.mul (.var 0) (.neg (.const 1)))
      (.mul (.var 1) (.const 0))) (e2 := .neg (.var 0)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring))

/-- **`cos (x + π) = −cos x`.** -/
theorem R.cos_add_pi (x : R) : R.Eqv (R.cos (x + R.pi)) (-R.cos x) :=
  R.eqv_trans (R.cos_add x R.pi) (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) R.cos_pi)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) R.sin_pi)))
    (RE.eqv [R.sin x, R.cos x] (e1 := .add (.mul (.var 1) (.neg (.const 1)))
      (.neg (.mul (.var 0) (.const 0)))) (e2 := .neg (.var 1)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring))

theorem R.add_assoc_eqv (x a : R) : R.Eqv (x + (a + a)) ((x + a) + a) :=
  RE.eqv [x, a] (e1 := .add (.var 0) (.add (.var 1) (.var 1)))
    (e2 := .add (.add (.var 0) (.var 1)) (.var 1)) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem R.neg_neg_eqv (y : R) : R.Eqv (-(-y)) y :=
  RE.eqv [y] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [neg_num, neg_den, Int.neg_neg]

/-- **`sin` has period `2π`.** -/
theorem R.sin_periodic (x : R) : R.Eqv (R.sin (x + (R.pi + R.pi))) (R.sin x) :=
  R.eqv_trans (R.sin_respects (R.add_assoc_eqv x R.pi)) (R.eqv_trans (R.sin_add_pi _)
    (R.eqv_trans (R.neg_respects (R.sin_add_pi x)) (R.neg_neg_eqv _)))

/-- **`cos` has period `2π`.** -/
theorem R.cos_periodic (x : R) : R.Eqv (R.cos (x + (R.pi + R.pi))) (R.cos x) :=
  R.eqv_trans (R.cos_respects (R.add_assoc_eqv x R.pi)) (R.eqv_trans (R.cos_add_pi _)
    (R.eqv_trans (R.neg_respects (R.cos_add_pi x)) (R.neg_neg_eqv _)))

end TDLean.Constructive
