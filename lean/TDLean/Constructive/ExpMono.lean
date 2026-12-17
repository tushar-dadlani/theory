/-
  TDLean.Constructive.ExpMono -- `exp` is strictly increasing, with the witness computed.

  From `h : x < y` (an index `N` and a rational gap at `N`), compute a witness for
  `exp x < exp y`:

  * **gap**: with `m₀ = 6 · den(x_N + 2/(N+1)) · den(y_N)` (as in cotransitivity), every pair of
    readings past `m₀` has `x_p + 1/(m₀+1) ≤ y_q`;
  * **rational core**: at the product degree, `T(a) + d/(2C+1) ≤ T(a + d) + ε`, because
    `T(a)T(d) ≥ T(a)(1 + d) = T(a) + T(a) d` and `T(a) ≥ 1/(2C+1)`;
  * **witness**: at `n = 8(m₀+1)(2C+1)` the two tails, the product error and the `2/(n+1)` of
    `R.Lt` (five errors `1/(n+1)`) are strictly below `1/((m₀+1)(2C+1))`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ExpPos
import TDLean.Constructive.Order
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Rational helpers -/

theorem one_add_le_tay {d : Q} (hd : Le 0 d) : ∀ K, Le (1 + d) (tay d (K + 1))
  | 0 => le_of_le_of_eqv (Q.le_refl _) (Q.add_respects (Q.eqv_refl 1)
      (by change Eqv d (1 * d * invSucc 0)
          unfold Eqv; simp only [mul_num, mul_den, invSucc, Int.natCast_mul,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
  | K + 1 => Q.le_trans (one_add_le_tay hd K) (Q.le_add_of_nonneg_right (tm_nonneg_of hd _))

theorem le_sub_of_add_le {a b c : Q} (h : Le (a + c) b) : Le c (b - a) :=
  le_of_eqv_of_le (by unfold Eqv; simp only [add_num, add_den, neg_num, neg_den,
    Int.natCast_mul]; iring) (Q.add_le_add h (Q.le_refl (-a)))

theorem add_sub_cancel' (u v : Q) : Eqv (u + (v - u)) v := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- **The rational core**: at the product degree `K = pdeg M e`, for `|a|, |d| ≤ M` and
  `d ≥ 1/(g+1)`, `T(a) + 1/(g+1) · 1/(2C+1) ≤ T(a + d) + 1/(j+1)`. -/
theorem tay_core {a d : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hd : Le (abs d) (mq M))
    {g j e : Nat} (hd0 : Le (invSucc g) d) (he1 : pe M 1 ≤ e) (hej : pe M j ≤ e) :
    Le (tay a (pdeg M e) + invSucc g * invSucc (2 * Cbd M)) (tay (a + d) (pdeg M e) + invSucc j)
    := by
  have hd0' : Le 0 d := Q.le_trans (invSucc_nonneg g) hd0
  have low := tay_lower ha he1
  have ta0 : Le 0 (tay a (pdeg M e)) := Q.le_trans (invSucc_nonneg _) low
  have hK : pdeg M e = (pdeg M e - 1) + 1 := by
    have : 1 ≤ pe M 1 := Nat.le_add_left 1 _
    unfold pdeg; omega
  have td : Le (1 + d) (tay d (pdeg M e)) := by
    rw [hK]; exact one_add_le_tay hd0' _
  -- `T(a) + T(a) d ≈ T(a)(1 + d) ≤ T(a) T(d) ≤ T(a + d) + 1/(j+1)`
  have p1 := Q.mul_le_mul ta0 (Q.le_refl _) (add_nonneg one_nonneg hd0') td
  have p2 := le_add_of_abs_sub_le (tay_mul_close ha hd hej)
  have p3 : Le (tay a (pdeg M e) + invSucc g * invSucc (2 * Cbd M))
      (tay a (pdeg M e) * (1 + d)) :=
    le_of_le_of_eqv (Q.add_le_add (Q.le_refl _)
      (le_of_le_of_eqv (Q.mul_le_mul (invSucc_nonneg _) hd0 (invSucc_nonneg _) low)
        (Q.mul_comm _ _)))
      (by unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
  exact Q.le_trans p3 (Q.le_trans p1 p2)

/-! ## The gap -/

theorem three_le_six (m : Nat) : Le ((invSucc m + invSucc m) + invSucc m) (frac 6 m) := by
  unfold Le; simp only [add_num, add_den, invSucc, frac, Int.natCast_mul]
  push_cast
  have h : (0 : Int) ≤ (m : Int) + 1 := by omega
  have e1 : (((1 : Int) * ((m : Int) + 1) + 1 * ((m : Int) + 1)) * ((m : Int) + 1) +
      1 * (((m : Int) + 1) * ((m : Int) + 1))) * ((m : Int) + 1) =
      3 * (((m : Int) + 1) * ((m : Int) + 1) * ((m : Int) + 1)) := by iring
  have e2 : (6 : Int) * (((m : Int) + 1) * ((m : Int) + 1) * ((m : Int) + 1)) =
      6 * (((m : Int) + 1) * ((m : Int) + 1) * ((m : Int) + 1)) := rfl
  rw [e1]
  have : 0 ≤ ((m : Int) + 1) * ((m : Int) + 1) * ((m : Int) + 1) :=
    Int.mul_nonneg (Int.mul_nonneg h h) h
  omega

theorem gap_rearr (xN a b c iN : Q) :
    Eqv (((xN + (a + iN)) + c) + (iN + b)) ((xN + (iN + iN)) + ((a + c) + b)) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- The index past which the gap of `x < y` is visible as `1/(m₀+1)`. -/
def R.Lt.gapIdx {x y : R} (h : R.Lt x y) : Nat :=
  6 * (x.seq h.n + (invSucc h.n + invSucc h.n)).den * (y.seq h.n).den

/-- **The gap**: `x_p + 1/(m₀+1) ≤ y_q` for `p, q ≥ m₀`. -/
theorem R.Lt.gap {x y : R} (h : R.Lt x y) {p q : Nat} (hp : h.gapIdx ≤ p) (hq : h.gapIdx ≤ q) :
    Q.Le (x.seq p + invSucc h.gapIdx) (y.seq q) := by
  have g := Q.gap_frac h.witness
  have L1 := le_add_of_abs_sub_le (x.reg p h.n)
  have L2 := le_add_of_abs_sub_le (y.reg h.n q)
  have b : Q.Le ((invSucc p + invSucc h.gapIdx) + invSucc q) (frac 6 h.gapIdx) :=
    Q.le_trans (Q.add_le_add (Q.add_le_add (invSucc_anti hp) (Q.le_refl _)) (invSucc_anti hq))
      (three_le_six _)
  have s := le_of_eqv_of_le (Q.eqv_symm (gap_rearr _ _ _ _ _))
    (Q.add_le_add (Q.le_refl (x.seq h.n + (invSucc h.n + invSucc h.n))) b)
  have s1 := Q.add_le_add (Q.add_le_add L1 (Q.le_refl (invSucc h.gapIdx)))
    (Q.le_refl (invSucc h.n + invSucc q))
  exact le_of_add_le_add_right (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_trans s1 s)
    (Q.lt_of_lt_of_le g L2)))

/-! ## Combining the errors -/

theorem lin_rearr (P e : Q) : Eqv ((P + e) + (e + e) + (e + e)) (P + (e + (e + e) + e + e)) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem lin_rearr' (B e : Q) : Eqv ((B + e) + e) (B + (e + e)) := Q.add_assoc _ _ _

/-- `A ≤ P + ε`, `P + η ≤ V + ε`, `V ≤ B + ε` and `5ε < η` give `A + 2ε < B`. -/
theorem lin_combine {A B P V e η : Q} (h1 : Le A (P + e)) (h3 : Le (P + η) (V + e))
    (h2 : Le V (B + e)) (hη : Lt (e + (e + e) + e + e) η) : Lt (A + (e + e)) B := by
  have s1 := Q.add_le_add (Q.add_le_add h1 (Q.le_refl (e + e))) (Q.le_refl (e + e))
  have s2 : Lt (P + (e + (e + e) + e + e)) (P + η) :=
    Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _))
      (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le hη (Q.le_refl P)) (Q.le_of_eqv (Q.add_comm _ _)))
  have s3 := Q.le_trans h3 (Q.add_le_add h2 (Q.le_refl e))
  exact Q.lt_of_add_lt_add_right (Q.lt_of_le_of_lt (le_of_le_of_eqv s1 (lin_rearr _ _))
    (Q.lt_of_lt_of_le s2 (le_of_le_of_eqv s3 (lin_rearr' _ _))))

/-- Five errors `1/(n+1)` at `n = 8G` are below `1/(g+1) · 1/(2C+1)`, `G = (g+1)(2C+1)`. -/
theorem five_lt (g C : Nat) :
    Lt (invSucc (8 * ((g + 1) * (2 * C + 1))) + (invSucc (8 * ((g + 1) * (2 * C + 1))) +
        invSucc (8 * ((g + 1) * (2 * C + 1)))) + invSucc (8 * ((g + 1) * (2 * C + 1))) +
        invSucc (8 * ((g + 1) * (2 * C + 1))))
      (invSucc g * invSucc (2 * C)) := by
  have eL : Eqv (invSucc (8 * ((g + 1) * (2 * C + 1))) + (invSucc (8 * ((g + 1) * (2 * C + 1))) +
        invSucc (8 * ((g + 1) * (2 * C + 1)))) + invSucc (8 * ((g + 1) * (2 * C + 1))) +
        invSucc (8 * ((g + 1) * (2 * C + 1)))) (frac 5 (8 * ((g + 1) * (2 * C + 1)))) := by
    unfold Eqv; simp only [add_num, add_den, invSucc, frac, Int.natCast_mul]
    generalize 8 * ((g + 1) * (2 * C + 1)) = n
    first | iring | (push_cast; iring)
  refine Q.lt_of_le_of_lt (Q.le_of_eqv eL) ?_
  unfold Lt
  change (5 : Int) * (((g + 1) * (2 * C + 1) : Nat) : Int) <
    (1 * 1) * ((8 * ((g + 1) * (2 * C + 1)) + 1 : Nat) : Int)
  generalize (g + 1) * (2 * C + 1) = G
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]
  omega

/-! ## `exp` is strictly increasing -/

/-- The witness index for `exp x < exp y`: `8(m₀+1)(2C+1)`, `C = Cbd (bound x + bound y)`. -/
def R.Lt.expWit {x y : R} (h : R.Lt x y) : Nat :=
  8 * ((h.gapIdx + 1) * (2 * Cbd (R.bound x + R.bound y) + 1))

/-- **`exp` is strictly increasing**: from `x < y`, COMPUTE the witness of `exp x < exp y`. -/
def R.Lt.exp {x y : R} (h : R.Lt x y) : R.Lt (R.exp x) (R.exp y) where
  n := h.expWit
  witness := by
    change Q.Lt (tay (x.seq (expIdx (R.bound x) h.expWit)) (deg (R.bound x) h.expWit) +
      (invSucc h.expWit + invSucc h.expWit))
      (tay (y.seq (expIdx (R.bound y) h.expWit)) (deg (R.bound y) h.expWit))
    have hg : h.gapIdx ≤ h.expWit := by
      unfold R.Lt.expWit
      have := Nat.le_mul_of_pos_right (h.gapIdx + 1)
        (show 0 < 2 * Cbd (R.bound x + R.bound y) + 1 from Nat.succ_pos _)
      omega
    have hu := R.bound_spec x (expIdx (R.bound x) h.expWit)
    have hv := R.bound_spec y (expIdx (R.bound y) h.expWit)
    have huM : Q.Le (abs (x.seq (expIdx (R.bound x) h.expWit))) (mq (R.bound x + R.bound y)) :=
      Q.le_trans hu (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))
    -- the gap `d = v − u ≥ 1/(m₀+1)`, and `|d| ≤ M`
    have gp := h.gap (Nat.le_trans hg (le_expIdx (R.bound x) _))
      (Nat.le_trans hg (le_expIdx (R.bound y) _))
    have hd0 := le_sub_of_add_le gp
    have hdM : Q.Le
        (abs (y.seq (expIdx (R.bound y) h.expWit) - x.seq (expIdx (R.bound x) h.expWit)))
        (mq (R.bound x + R.bound y)) := by
      refine Q.le_trans (abs_sub_le_add _ _)
        (Q.le_trans (le_of_le_of_eqv (Q.add_le_add hv hu) (ofInt_add _ _)) (ofInt_le ?_))
      simp only [Int.natCast_add]; omega
    -- the common degree
    obtain ⟨e, he⟩ : ∃ e, e = pe (R.bound x + R.bound y) 1 +
        pe (R.bound x + R.bound y) h.expWit + deg (R.bound x) h.expWit +
        deg (R.bound y) h.expWit := ⟨_, rfl⟩
    have hK1 : deg (R.bound x) h.expWit ≤ pdeg (R.bound x + R.bound y) e := by unfold pdeg; omega
    have hK2 : deg (R.bound y) h.expWit ≤ pdeg (R.bound x + R.bound y) e := by unfold pdeg; omega
    have core := tay_core huM hdM hd0 (by omega : pe (R.bound x + R.bound y) 1 ≤ e)
      (by omega : pe (R.bound x + R.bound y) h.expWit ≤ e)
    have core' := le_of_le_of_eqv core
      (Q.add_respects (tay_respects (add_sub_cancel' _ _) _) (Q.eqv_refl _))
    -- the two tails
    have n2 : h.expWit ≤ 2 * h.expWit + 1 := by omega
    have h1 := le_add_of_abs_sub_le (Q.le_trans (Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hu (le_deg _ _) hK1)) (tm_deg_le _ _)) (invSucc_anti n2))
    have h2 := le_add_of_abs_sub_le (Q.le_trans (Q.le_trans
      (tay_close hv (le_deg _ _) hK2) (tm_deg_le _ _)) (invSucc_anti n2))
    exact lin_combine h1 core' h2 (five_lt h.gapIdx (Cbd (R.bound x + R.bound y)))

end TDLean.Constructive
