/-
  TDLean.Constructive.Log -- `log` as the inverse of `exp` on `x > 0`, computed by bisection.

  `log y` is defined for `y` with a lower bound (`R.PosBound`): with `B = bound y` and the lower
  bound `1/(c+1)`, `log y` lies in `[−A, A]`, `A = ⌊√(2B + 4c + 4)⌋` (at the ends `T(A) ≥ 1 + A >
  B` and
  `T(−A) ≤ 2/(A+1) ≤ 1/(c+1)`, by the Cauchy product). At level `k` a bisection over the grid
  `−A + i/D` finds `t` with `T_K(t) ≤ y_q < T_K(t + 1/D)`, every comparison a decidable rational
  one. Regularity: if two levels' outputs were `1/(m+1)` apart, the rise lemma `tay_core` would
  separate their `T`-values by more than all the errors together.

  Then `exp (log y) = y` from the construction, and `log (exp x) = x` from injectivity of `exp`
  (`¬ (y < x) → x ≤ y`, constructively, since each comparison is decidable). Nothing here uses
  `Classical.choice`.
-/
import TDLean.Constructive.ExpMono
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Bisection on indices -/

/-- One bisection step on `(lo, hi)`: keep the half where `P lo ∧ ¬ P hi` persists. -/
def bisStep (P : Nat → Bool) (s : Nat × Nat) : Nat × Nat :=
  match P ((s.1 + s.2) / 2) with
  | true => ((s.1 + s.2) / 2, s.2)
  | false => (s.1, (s.1 + s.2) / 2)

def bis (P : Nat → Bool) (lo hi : Nat) : Nat → Nat × Nat
  | 0 => (lo, hi)
  | s + 1 => bisStep P (bis P lo hi s)

/-- The bisection invariant: `P lo'`, `¬ P hi'`, `lo' < hi' ≤ hi`, and the gap halves. -/
theorem bis_inv {P : Nat → Bool} {lo hi : Nat} (h0 : P lo = true) (h1 : P hi = false)
    (hlt : lo < hi) : ∀ s, P (bis P lo hi s).1 = true ∧ P (bis P lo hi s).2 = false ∧
      (bis P lo hi s).1 < (bis P lo hi s).2 ∧ (bis P lo hi s).2 ≤ hi ∧
      ((bis P lo hi s).2 - (bis P lo hi s).1 - 1) * 2 ^ s ≤ hi - lo - 1
  | 0 => ⟨h0, h1, hlt, Nat.le_refl _, by rw [Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _⟩
  | s + 1 => by
    obtain ⟨a, b, c, d, g⟩ := bis_inv h0 h1 hlt s
    change P (bisStep P (bis P lo hi s)).1 = true ∧ P (bisStep P (bis P lo hi s)).2 = false ∧
      (bisStep P (bis P lo hi s)).1 < (bisStep P (bis P lo hi s)).2 ∧
      (bisStep P (bis P lo hi s)).2 ≤ hi ∧
      ((bisStep P (bis P lo hi s)).2 - (bisStep P (bis P lo hi s)).1 - 1) * 2 ^ (s + 1) ≤
        hi - lo - 1
    generalize bis P lo hi s = st at a b c d g
    obtain ⟨l, h⟩ := st
    dsimp only at a b c d g
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    unfold bisStep
    dsimp only
    cases hm : P ((l + h) / 2) with
    | true =>
      dsimp only
      have e : 2 * (h - (l + h) / 2 - 1) ≤ h - l - 1 := by omega
      refine ⟨hm, b, by omega, d, ?_⟩
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ e) g
    | false =>
      dsimp only
      have hne : (l + h) / 2 ≠ l := fun he => by rw [he, a] at hm; exact Bool.noConfusion hm
      have e : 2 * ((l + h) / 2 - l - 1) ≤ h - l - 1 := by omega
      refine ⟨a, hm, by omega, by omega, ?_⟩
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ e) g

/-- **The bisection result**: after `log₂ N + 1` steps, a bracket `P i ∧ ¬ P (i+1)`, `i < N`. -/
theorem bis_spec {P : Nat → Bool} {N : Nat} (h0 : P 0 = true) (h1 : P N = false) (hN : 0 < N) :
    P (bis P 0 N (Nat.log2 N + 1)).1 = true ∧ P ((bis P 0 N (Nat.log2 N + 1)).1 + 1) = false ∧
      (bis P 0 N (Nat.log2 N + 1)).1 < N := by
  obtain ⟨a, b, c, d, g⟩ := bis_inv h0 h1 hN (Nat.log2 N + 1)
  have hl := @Nat.lt_log2_self N
  generalize 2 ^ (Nat.log2 N + 1) = T at g hl
  generalize bis P 0 N (Nat.log2 N + 1) = st at a b c d g
  obtain ⟨l, h⟩ := st
  dsimp only at a b c d g ⊢
  have hT : 0 < T := by omega
  have h1' : h - l - 1 = 0 := by
    cases Nat.decEq (h - l - 1) 0 with
    | isTrue e => exact e
    | isFalse e =>
      exfalso
      have := Nat.le_mul_of_pos_left T (show 0 < h - l - 1 by omega)
      omega
  have : h = l + 1 := by omega
  subst this
  exact ⟨a, b, by omega⟩

/-! ## The grid -/

/-- The grid point `−A + i/(D+1)`. -/
def grid (A D i : Nat) : Q := ⟨(i : Int) - ((A * (D + 1) : Nat) : Int), D + 1, Nat.succ_pos _⟩

theorem grid_succ (A D i : Nat) : Eqv (grid A D (i + 1)) (grid A D i + invSucc D) := by
  unfold Eqv grid; simp only [add_num, add_den, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem grid_zero (A D : Nat) : Eqv (grid A D 0) (-(mq A)) := by
  unfold Eqv grid; simp only [neg_num, neg_den, mq, ofInt]
  first | iring | (push_cast; iring)

theorem grid_top (A D : Nat) : Eqv (grid A D (2 * A * (D + 1))) (mq A) := by
  unfold Eqv grid; simp only [mq, ofInt]
  first | iring | (push_cast; iring)

/-- `|a| ≤ k` from `−k·den ≤ num ≤ k·den`. -/
theorem abs_le_of_num {a : Q} {k : Nat} (h1 : a.num ≤ (k : Int) * a.den)
    (h2 : -((k : Int) * a.den) ≤ a.num) : Le (abs a) (mq k) := by
  unfold Le; change ((a.num.natAbs : Nat) : Int) * 1 ≤ (k : Int) * (a.den : Int)
  rw [Int.mul_one]
  cases Int.decLe 0 a.num with
  | isTrue h => rw [Int.natAbs_of_nonneg h]; exact h1
  | isFalse h => rw [Int.ofNat_natAbs_of_nonpos (by omega)]; omega

theorem abs_grid_le {A D i : Nat} (hi : i ≤ 2 * A * (D + 1)) : Le (abs (grid A D i)) (mq A) := by
  apply abs_le_of_num
  · change (i : Int) - ((A * (D + 1) : Nat) : Int) ≤ (A : Int) * ((D + 1 : Nat) : Int)
    have := Int.ofNat_le.2 hi
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at this ⊢
    have e : (2 : Int) * A * ((D : Int) + 1) = A * ((D : Int) + 1) + A * ((D : Int) + 1) := by iring
    omega
  · change -((A : Int) * ((D + 1 : Nat) : Int)) ≤ (i : Int) - ((A * (D + 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    omega

/-! ## The ends of the range -/

theorem one_add_mq_not_le {A B : Nat} (h : B ≤ A) : ¬ Le (1 + mq A) (ofInt (B : Int)) := by
  intro h'
  unfold Le at h'
  simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl] at h'
  simp only [Int.natCast_mul, Int.natCast_one] at h'
  omega

/-- At the top of the range, `T(A) ≥ 1 + A > B ≥ τ`. -/
theorem top_not_le {A B D K : Nat} {τ : Q} (hAB : B ≤ A) (hτ : Le τ (ofInt (B : Int))) :
    ¬ Le (tay (grid A D (2 * A * (D + 1))) (K + 1)) τ := fun h =>
  one_add_mq_not_le hAB (Q.le_trans (Q.le_trans (one_add_le_tay (ofInt_nonneg A) K)
    (Q.le_of_eqv (tay_respects (Q.eqv_symm (grid_top A D)) _))) (Q.le_trans h hτ))

/-- `t · w ≤ 2` with `w ≥ 1 + A` and `2(c+1) ≤ A + 1` give `t ≤ 1/(c+1)`. -/
theorem upper_of_mul {t w : Q} {A c : Nat} (hw : Le (1 + mq A) w)
    (h : Le (t * w) (1 + invSucc 0)) (hA : 2 * (c + 1) ≤ A + 1) : Le t (invSucc c) := by
  cases Q.instDecidableLe 0 t with
  | isFalse ht => exact Q.le_of_lt (Q.lt_of_lt_of_le (Q.lt_of_not_le ht) (invSucc_nonneg c))
  | isTrue ht =>
    have h1 : Le 0 (1 + mq A) := add_nonneg one_nonneg (ofInt_nonneg A)
    have h2 := Q.le_trans (Q.mul_le_mul ht (Q.le_refl t) h1 hw) h
    have ha := num_nonneg_of_le ht
    unfold Le at h2 ⊢
    simp only [mul_num, mul_den, add_num, add_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at h2 ⊢
    simp only [Int.natCast_add, Int.natCast_one, Int.mul_one,
      Int.one_mul, Nat.zero_add, Nat.mul_one] at h2 ⊢
    have hA' := Int.ofNat_le.2 hA
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at hA'
    have m := Int.mul_le_mul_of_nonneg_left hA' ha
    generalize t.num = a at ha h2 m ⊢
    generalize (t.den : Int) = b at h2 ⊢
    have e1 : a * (2 * ((c : Int) + 1)) = 2 * (a * ((c : Int) + 1)) := by iring
    have e2 : a * ((A : Int) + 1) = a * (1 + A) := by iring
    rw [e1, e2] at m
    omega

/-- At the bottom of the range, at the product degree, `T(−A) ≤ 2/(A+1) ≤ 1/(c+1)`. -/
theorem bottom_le {A D c e : Nat} (he : pe (2 * A) 0 ≤ e) (hA : 2 * (c + 1) ≤ A + 1) :
    Le (tay (grid A D 0) (pdeg (2 * A) e)) (invSucc c) := by
  have hA2 : Le (abs (mq A)) (mq (2 * A)) := by
    apply abs_le_of_num
    · change (A : Int) ≤ ((2 * A : Nat) : Int) * ((1 : Nat) : Int); push_cast; omega
    · change -(((2 * A : Nat) : Int) * ((1 : Nat) : Int)) ≤ (A : Int); push_cast; omega
  have pc := tay_mul_close (abs_neg_le hA2) hA2 he
  have hz : Eqv (tay (-(mq A) + mq A) (pdeg (2 * A) e)) 1 :=
    Q.eqv_trans (tay_respects (Q.eqv_trans (Q.add_comm _ _) (add_neg_self _)) _) (tay_zero _)
  have s := le_of_le_of_eqv (le_add_of_abs_sub_le pc) (Q.add_respects hz (Q.eqv_refl _))
  have hK : pdeg (2 * A) e = (pdeg (2 * A) e - 1) + 1 := by
    have : 1 ≤ pe (2 * A) 0 := Nat.le_add_left 1 _
    unfold pdeg; omega
  have hw : Le (1 + mq A) (tay (mq A) (pdeg (2 * A) e)) := by
    rw [hK]; exact one_add_le_tay (ofInt_nonneg A) _
  exact Q.le_trans (Q.le_of_eqv (tay_respects (grid_zero A D) _)) (upper_of_mul hw s hA)

/-! ## The sharper ends: `T(q) ≥ 1 + q + q²/2` -/

/-- For `q ≥ 0`, `T_{K+2}(q) ≥ 1 + q + q²/2`. -/
theorem quad_le_tay {q : Q} (hq : Le 0 q) :
    ∀ K, Le (1 + q + q * q * invSucc 1) (tay q (K + 2))
  | 0 => by
    change Le _ ((1 + 1 * q * invSucc 0) + 1 * q * invSucc 0 * q * invSucc 1)
    refine Q.le_of_eqv (by
      unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
      first | iring | (push_cast; iring))
  | K + 1 => Q.le_trans (quad_le_tay hq K) (Q.le_add_of_nonneg_right (tm_nonneg_of hq _))

theorem quad_eqv (A : Nat) :
    Eqv (1 + mq A + mq A * mq A * invSucc 1)
      (ofInt ((2 + 2 * A + A * A : Nat) : Int) * invSucc 1) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- At the top: `T(A) ≥ (2 + 2A + A²)/2 > B ≥ τ`. -/
theorem top_not_le2 {A B D K : Nat} {τ : Q} (hA : 2 * B < 2 + 2 * A + A * A)
    (hτ : Le τ (ofInt (B : Int))) : ¬ Le (tay (grid A D (2 * A * (D + 1))) (K + 2)) τ := fun h => by
  have s := Q.le_trans (Q.le_of_eqv_of_le (quad_eqv A) (quad_le_tay (ofInt_nonneg A) K))
    (Q.le_trans (Q.le_of_eqv (tay_respects (Q.eqv_symm (grid_top A D)) _)) (Q.le_trans h hτ))
  unfold Le at s
  change ((2 + 2 * A + A * A : Nat) : Int) * 1 * 1 ≤ (B : Int) * (1 * (1 + 1 : Nat)) at s
  have := Int.ofNat_lt.2 hA
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.natCast_one, Int.mul_one,
    Int.one_mul] at s this
  omega

/-- `t · w ≤ 2` with `w + w ≥ W` and `4(c+1) ≤ W` give `t ≤ 1/(c+1)`. -/
theorem upper_of_mul2 {t w : Q} {W c : Nat} (hw : Le (ofInt (W : Int)) (w + w))
    (h : Le (t * w) (1 + invSucc 0)) (hW : 4 * (c + 1) ≤ W) : Le t (invSucc c) := by
  cases Q.instDecidableLe 0 t with
  | isFalse ht => exact Q.le_of_lt (Q.lt_of_lt_of_le (Q.lt_of_not_le ht) (invSucc_nonneg c))
  | isTrue ht =>
    have s1 := Q.mul_le_mul ht (Q.le_refl t) (ofInt_nonneg W) hw
    have s2 := Q.le_trans s1 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.mul_add _ _ _)) (Q.add_le_add h h))
    have ha := num_nonneg_of_le ht
    unfold Le at s2 ⊢
    simp only [mul_num, mul_den, add_num, add_den, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at s2 ⊢
    simp only [Int.natCast_add, Int.natCast_one, Int.mul_one, Int.one_mul, Nat.zero_add,
      Nat.mul_one] at s2 ⊢
    have hW' := Int.ofNat_le.2 hW
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at hW'
    have m := Int.mul_le_mul_of_nonneg_left hW' ha
    generalize t.num = a at ha s2 m ⊢
    generalize (t.den : Int) = b at s2 ⊢
    have e1 : a * (4 * ((c : Int) + 1)) = 4 * (a * ((c : Int) + 1)) := by iring
    rw [e1] at m
    have e2 : a * (W : Int) * 1 = a * (W : Int) := Int.mul_one _
    omega

/-- At the bottom, at the product degree: `T(−A) ≤ 4/(2 + 2A + A²) ≤ 1/(c+1)`. -/
theorem bottom_le2 {A D c e : Nat} (he : pe (2 * A) 0 ≤ e)
    (hA : 4 * (c + 1) ≤ 2 + 2 * A + A * A) :
    Le (tay (grid A D 0) (pdeg (2 * A) e)) (invSucc c) := by
  have hA2 : Le (abs (mq A)) (mq (2 * A)) := by
    apply abs_le_of_num
    · change (A : Int) ≤ ((2 * A : Nat) : Int) * ((1 : Nat) : Int); push_cast; omega
    · change -(((2 * A : Nat) : Int) * ((1 : Nat) : Int)) ≤ (A : Int); push_cast; omega
  have pc := tay_mul_close (abs_neg_le hA2) hA2 he
  have hz : Eqv (tay (-(mq A) + mq A) (pdeg (2 * A) e)) 1 :=
    Q.eqv_trans (tay_respects (Q.eqv_trans (Q.add_comm _ _) (add_neg_self _)) _) (tay_zero _)
  have s := le_of_le_of_eqv (le_add_of_abs_sub_le pc) (Q.add_respects hz (Q.eqv_refl _))
  have hK : pdeg (2 * A) e = (pdeg (2 * A) e - 2) + 2 := by
    have : 1 ≤ pe (2 * A) 0 := Nat.le_add_left 1 _
    unfold pdeg; omega
  have hq : Le (ofInt ((2 + 2 * A + A * A : Nat) : Int) * invSucc 1)
      (tay (mq A) (pdeg (2 * A) e)) := by
    rw [hK]; exact Q.le_of_eqv_of_le (quad_eqv A) (quad_le_tay (ofInt_nonneg A) _)
  have hw : Le (ofInt ((2 + 2 * A + A * A : Nat) : Int))
      (tay (mq A) (pdeg (2 * A) e) + tay (mq A) (pdeg (2 * A) e)) :=
    Q.le_of_eqv_of_le (by unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)) (Q.add_le_add hq hq)
  exact Q.le_trans (Q.le_of_eqv (tay_respects (grid_zero A D) _)) (upper_of_mul2 hw s hA)

/-! ## The rise with the sharp constant -/

/-- **The rise lemma with the bound of `a` alone**: for `|a| ≤ A` and `|d| ≤ 2A`, at the degree
  `pdeg (2A) e = pdeg A (A + e)`, `T(a) + d/(2 Cbd A + 1) ≤ T(a + d) + ε` — the lower bound of
  `T(a)` only needs `|a| ≤ A`, so the constant is `Cbd A ≈ e^A`, not `Cbd (2A)`. -/
theorem tay_core2 {a d : Q} {A : Nat} (ha : Le (abs a) (mq A)) (hd : Le (abs d) (mq (2 * A)))
    {g j e : Nat} (hd0 : Le (invSucc g) d) (he1 : pe A 1 ≤ A + e) (hej : pe (2 * A) j ≤ e) :
    Le (tay a (pdeg (2 * A) e) + invSucc g * invSucc (2 * Cbd A))
      (tay (a + d) (pdeg (2 * A) e) + invSucc j) := by
  have hd0' : Le 0 d := Q.le_trans (invSucc_nonneg g) hd0
  have hpd : pdeg (2 * A) e = pdeg A (A + e) := by unfold pdeg; omega
  have low : Le (invSucc (2 * Cbd A)) (tay a (pdeg (2 * A) e)) := by
    rw [hpd]; exact tay_lower ha he1
  have ha2 : Le (abs a) (mq (2 * A)) := Q.le_trans ha (ofInt_le (Int.ofNat_le.2 (by omega)))
  have ta0 : Le 0 (tay a (pdeg (2 * A) e)) := Q.le_trans (invSucc_nonneg _) low
  have hK : pdeg (2 * A) e = (pdeg (2 * A) e - 1) + 1 := by
    have : 1 ≤ pe A 1 := Nat.le_add_left 1 _
    unfold pdeg; omega
  have td : Le (1 + d) (tay d (pdeg (2 * A) e)) := by
    rw [hK]; exact one_add_le_tay hd0' _
  have p1 := Q.mul_le_mul ta0 (Q.le_refl _) (add_nonneg one_nonneg hd0') td
  have p2 := le_add_of_abs_sub_le (tay_mul_close ha2 hd hej)
  have p3 : Le (tay a (pdeg (2 * A) e) + invSucc g * invSucc (2 * Cbd A))
      (tay a (pdeg (2 * A) e) * (1 + d)) :=
    le_of_le_of_eqv (Q.add_le_add (Q.le_refl _)
      (le_of_le_of_eqv (Q.mul_le_mul (invSucc_nonneg _) hd0 (invSucc_nonneg _) low)
        (Q.mul_comm _ _)))
      (by unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
  exact Q.le_trans p3 (Q.le_trans p1 p2)

/-! ## The parameters and one level of the search -/

/-- The range `[−A, A]`, `A = ⌊√(2B + 4c + 4)⌋`: then `2B < 2 + 2A + A²` (the top, by
  `T(A) ≥ 1 + A + A²/2`) and `4(c+1) ≤ 2 + 2A + A²` (the bottom). -/
def lgA (B c : Nat) : Nat := isqrt (2 * B + 4 * c + 4)

theorem lgA_spec (B c : Nat) :
    2 * B + 4 * c + 4 < (lgA B c + 1) * (lgA B c + 1) := (isqrt_spec _).2

theorem lgA_top (B c : Nat) : 2 * B < 2 + 2 * lgA B c + lgA B c * lgA B c := by
  have := lgA_spec B c
  have e : (lgA B c + 1) * (lgA B c + 1) = lgA B c * lgA B c + 2 * lgA B c + 1 := by iring
  omega

theorem lgA_bot (B c : Nat) : 4 * (c + 1) ≤ 2 + 2 * lgA B c + lgA B c * lgA B c := by
  have := lgA_spec B c
  have e : (lgA B c + 1) * (lgA B c + 1) = lgA B c * lgA B c + 2 * lgA B c + 1 := by iring
  omega

theorem lgA_pos (B c : Nat) : 1 ≤ lgA B c := by
  cases Nat.decEq (lgA B c) 0 with
  | isTrue h => have := lgA_spec B c; rw [h] at this; omega
  | isFalse h => omega

theorem lgA_mono {B B' : Nat} (c : Nat) (h : B ≤ B') : lgA B c ≤ lgA B' c := by
  cases Nat.decLe (lgA B c) (lgA B' c) with
  | isTrue h' => exact h'
  | isFalse h' =>
    exfalso
    have h1 := (isqrt_spec (2 * B + 4 * c + 4)).1
    have h2 := (isqrt_spec (2 * B' + 4 * c + 4)).2
    have := Nat.mul_self_le_mul_self (show isqrt (2 * B' + 4 * c + 4) + 1 ≤
      isqrt (2 * B + 4 * c + 4) by unfold lgA at h'; omega)
    omega

/-- The constant `C = Cbd A` (grid points lie in `[−A, A]`): both the Lipschitz constant on the
  grid and, through `tay_core2`, the inverse Lipschitz constant `2C + 1`. -/
def lgC (A : Nat) : Nat := Cbd A

/-- The error index at level `k`: every error is at most `1/(8(2C+1)(k+1) + 1)`. -/
def lgU (A k : Nat) : Nat := 8 * (2 * lgC A + 1) * (k + 1)

/-- The grid step `1/(D+1)`, `D = C(U + 1)`, so `C/(D+1) ≤ 1/(U+1)`. -/
def lgD (A k : Nat) : Nat := lgC A * (lgU A k + 1)

/-- The number of grid steps across `[−A, A]`. -/
def lgN (A k : Nat) : Nat := 2 * A * (lgD A k + 1)

/-- The Taylor degree at level `k` (of the product form, and past the tail threshold). -/
def lgK (A k : Nat) : Nat := pdeg (2 * A) (pe (2 * A) 0 + deg (2 * A) (lgU A k))

/-- The test at level `k`: is `T_K(grid i) ≤ τ`? -/
def lgP (A k : Nat) (τ : Q) (i : Nat) : Bool :=
  decide (Le (tay (grid A (lgD A k) i) (lgK A k)) τ)

/-- The bisection's result at level `k`. -/
def lgIdx (A k : Nat) (τ : Q) : Nat :=
  (bis (lgP A k τ) 0 (lgN A k) (Nat.log2 (lgN A k) + 1)).1

theorem sub_self_add (g I : Q) : Eqv ((g + I) - g) I := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- **One level of the search**: for `1/(c+1) ≤ τ ≤ B`, the result `t` has
  `T_K(t) ≤ τ ≤ T_K(t) + 1/(U+1)` and `|t| ≤ A`. -/
theorem lg_level {B c : Nat} (k : Nat) {τ : Q} (hlo : Le (invSucc c) τ)
    (hhi : Le τ (ofInt (B : Int))) :
    Le (tay (grid (lgA B c) (lgD (lgA B c) k) (lgIdx (lgA B c) k τ)) (lgK (lgA B c) k)) τ ∧
    Le τ (tay (grid (lgA B c) (lgD (lgA B c) k) (lgIdx (lgA B c) k τ)) (lgK (lgA B c) k) +
      invSucc (lgU (lgA B c) k)) ∧
    Le (abs (grid (lgA B c) (lgD (lgA B c) k) (lgIdx (lgA B c) k τ))) (mq (lgA B c)) := by
  have h0 : lgP (lgA B c) k τ 0 = true :=
    decide_eq_true (Q.le_trans (bottom_le2 (Nat.le_add_right _ _) (lgA_bot B c)) hlo)
  have hK : lgK (lgA B c) k = (lgK (lgA B c) k - 2) + 2 := by
    have : 1 ≤ pe (2 * lgA B c) 0 := Nat.le_add_left 1 _
    unfold lgK pdeg; omega
  have h1 : lgP (lgA B c) k τ (lgN (lgA B c) k) = false := by
    unfold lgP lgN
    rw [hK]
    exact decide_eq_false (top_not_le2 (lgA_top B c) hhi)
  have hN : 0 < lgN (lgA B c) k := by
    unfold lgN; exact Nat.mul_pos (Nat.mul_pos (by decide) (lgA_pos B c)) (Nat.succ_pos _)
  obtain ⟨a, b, hlt⟩ := bis_spec h0 h1 hN
  change lgP _ _ _ (lgIdx (lgA B c) k τ) = true at a
  change lgP _ _ _ (lgIdx (lgA B c) k τ + 1) = false at b
  change lgIdx (lgA B c) k τ < lgN (lgA B c) k at hlt
  generalize lgIdx (lgA B c) k τ = i at a b hlt ⊢
  have pa := of_decide_eq_true a
  have pb := Q.lt_of_not_le (of_decide_eq_false b)
  have hg : Le (abs (grid (lgA B c) (lgD (lgA B c) k) i)) (mq (lgA B c)) :=
    abs_grid_le (by unfold lgN at hlt; omega)
  have hg' : Le (abs (grid (lgA B c) (lgD (lgA B c) k) (i + 1))) (mq (lgA B c)) :=
    abs_grid_le (by unfold lgN at hlt; omega)
  -- `T(t + 1/(D+1)) ≤ T(t) + C/(D+1) ≤ T(t) + 1/(U+1)`
  have lip := tay_lip hg' hg (lgK (lgA B c) k)
  have step : Le (abs (grid (lgA B c) (lgD (lgA B c) k) (i + 1) -
      grid (lgA B c) (lgD (lgA B c) k) i)) (invSucc (lgD (lgA B c) k)) :=
    le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (Q.eqv_trans
      (Q.add_respects (grid_succ _ _ i) (Q.eqv_refl _)) (sub_self_add _ _))) (abs_invSucc _)))
      (Q.le_refl _)
  have lip' := Q.le_trans (Q.le_trans lip (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
    (abs_nonneg _) step)) (ofInt_mul_invSucc_le (Nat.le_succ _))
  exact ⟨pa, Q.le_trans (Q.le_of_lt pb) (le_add_of_abs_sub_le lip'), hg⟩

/-! ## Regularity of the search -/

theorem lgU_mono (A : Nat) {m k : Nat} (h : m ≤ k) : lgU A m ≤ lgU A k :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

/-- From the level-`k` degree on, the tail is below `1/(U_k + 1)`. -/
theorem lgK_tail (A k : Nat) {q : Q} (hq : Le (abs q) (mq (2 * A))) {L : Nat}
    (hL : lgK A k ≤ L) : Le (abs (tay q L - tay q (lgK A k))) (invSucc (lgU A k)) := by
  have h1 : deg (2 * A) (lgU A k) ≤ lgK A k := by unfold lgK pdeg; omega
  obtain ⟨d, hd⟩ : ∃ d, lgK A k = deg (2 * A) (lgU A k) + d := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
  have t := tay_close hq (by have := le_deg (2 * A) (lgU A k); omega) hL
  rw [hd] at t ⊢
  exact Q.le_trans (Q.le_trans t (tm_anti (le_deg _ _) d))
    (Q.le_trans (tm_deg_le _ _) (invSucc_anti (by omega)))

/-- Six errors `1/(8G(m+1) + 1)` are below `1/(m+1) · 1/(2C+1)`, `G = 2C + 1`. -/
theorem six_lt (m C : Nat) :
    Lt (invSucc (8 * (2 * C + 1) * (m + 1)) + invSucc (8 * (2 * C + 1) * (m + 1)) +
        (invSucc (8 * (2 * C + 1) * (m + 1)) + invSucc (8 * (2 * C + 1) * (m + 1))) +
        (invSucc (8 * (2 * C + 1) * (m + 1)) + invSucc (8 * (2 * C + 1) * (m + 1))))
      (invSucc m * invSucc (2 * C)) := by
  have eL : Eqv (invSucc (8 * (2 * C + 1) * (m + 1)) + invSucc (8 * (2 * C + 1) * (m + 1)) +
        (invSucc (8 * (2 * C + 1) * (m + 1)) + invSucc (8 * (2 * C + 1) * (m + 1))) +
        (invSucc (8 * (2 * C + 1) * (m + 1)) + invSucc (8 * (2 * C + 1) * (m + 1))))
      (frac 6 (8 * (2 * C + 1) * (m + 1))) := by
    unfold Eqv; simp only [add_num, add_den, invSucc, frac, Int.natCast_mul]
    generalize 8 * (2 * C + 1) * (m + 1) = n
    first | iring | (push_cast; iring)
  refine Q.lt_of_le_of_lt (Q.le_of_eqv eL) ?_
  unfold Lt
  change (6 : Int) * (((m + 1) * (2 * C + 1) : Nat) : Int) <
    (1 * 1) * ((8 * (2 * C + 1) * (m + 1) + 1 : Nat) : Int)
  have e : 8 * (2 * C + 1) * (m + 1) = 8 * ((m + 1) * (2 * C + 1)) := by iring
  rw [e]
  generalize (m + 1) * (2 * C + 1) = G
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]
  omega

theorem six_rearr (P e : Q) :
    Eqv ((((P + e) + e) + (e + e)) + e + e) (P + (e + e + (e + e) + (e + e))) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- The contradiction: `P + η` would be at most `P + 6e`. -/
theorem lin_contra {P Q1 X Y Z e η : Q} (h1 : Le (P + η) (Q1 + e)) (h2 : Le Q1 (X + e))
    (h3 : Le X (Y + (e + e))) (h4 : Le Y (Z + e)) (h5 : Le Z (P + e))
    (h6 : Lt (e + e + (e + e) + (e + e)) η) : False := by
  have s := Q.le_trans h1 (Q.add_le_add (Q.le_trans h2 (Q.add_le_add (Q.le_trans h3
    (Q.add_le_add (Q.le_trans h4 (Q.add_le_add h5 (Q.le_refl e))) (Q.le_refl _)))
    (Q.le_refl e))) (Q.le_refl e))
  have s' := le_of_le_of_eqv s (six_rearr P e)
  have c := le_of_add_le_add_right (le_of_eqv_of_le (Q.add_comm _ _)
    (le_of_le_of_eqv s' (Q.add_comm _ _)))
  exact Q.not_lt_of_le c h6

/-- **One side of regularity**: the level-`k` result is at most the level-`l` result plus
  `1/(m+1)`, for `m ≤ k, l`, if the two targets are within `2/(U_m + 1)`. -/
theorem lg_side {B c : Nat} {k l m : Nat} (hmk : m ≤ k) (hml : m ≤ l) {τk τl : Q}
    (hk1 : Le (invSucc c) τk) (hk2 : Le τk (ofInt (B : Int)))
    (hl1 : Le (invSucc c) τl) (hl2 : Le τl (ofInt (B : Int)))
    (hτ : Le (abs (τk - τl)) (invSucc (lgU (lgA B c) m) + invSucc (lgU (lgA B c) m))) :
    Le (grid (lgA B c) (lgD (lgA B c) k) (lgIdx (lgA B c) k τk))
      (grid (lgA B c) (lgD (lgA B c) l) (lgIdx (lgA B c) l τl) + invSucc m) := by
  obtain ⟨Pa, _, ha⟩ := lg_level (B := B) (c := c) k hk1 hk2
  obtain ⟨_, Pb, hb⟩ := lg_level (B := B) (c := c) l hl1 hl2
  generalize grid (lgA B c) (lgD (lgA B c) k) (lgIdx (lgA B c) k τk) = a at Pa ha ⊢
  generalize grid (lgA B c) (lgD (lgA B c) l) (lgIdx (lgA B c) l τl) = b at Pb hb ⊢
  generalize lgA B c = A at Pa ha Pb hb hτ ⊢
  cases Q.instDecidableLe a (b + invSucc m) with
  | isTrue h => exact h
  | isFalse h =>
    exfalso
    have hd0 := le_sub_of_add_le (Q.le_of_lt (Q.lt_of_not_le h))
    have up : ∀ {w : Q}, Le (abs w) (mq A) → Le (abs w) (mq (2 * A)) :=
      fun hw => Q.le_trans hw (ofInt_le (Int.ofNat_le.2 (by omega)))
    have hd : Le (abs (a - b)) (mq (2 * A)) :=
      Q.le_trans (abs_sub_le_add _ _) (le_of_le_of_eqv (Q.add_le_add ha hb)
        (Q.eqv_trans (ofInt_add _ _) (by unfold Eqv; simp only [ofInt]; first | iring | (push_cast; iring))))
    obtain ⟨e, he⟩ : ∃ e, e = pe A 1 + pe (2 * A) (lgU A m) + lgK A k + lgK A l :=
      ⟨_, rfl⟩
    have hLk : lgK A k ≤ pdeg (2 * A) e := by unfold pdeg; omega
    have hLl : lgK A l ≤ pdeg (2 * A) e := by unfold pdeg; omega
    have core := le_of_le_of_eqv (tay_core2 hb hd hd0 (by omega : pe A 1 ≤ A + e)
      (by omega : pe (2 * A) (lgU A m) ≤ e))
      (Q.add_respects (tay_respects (add_sub_cancel' b a) _) (Q.eqv_refl _))
    have em : ∀ {r : Nat}, m ≤ r → Le (invSucc (lgU A r)) (invSucc (lgU A m)) :=
      fun hr => invSucc_anti (lgU_mono A hr)
    have ta := Q.le_trans (Q.le_trans (le_add_of_abs_sub_le (lgK_tail A k (up ha) hLk))
      (Q.add_le_add Pa (em hmk))) (Q.le_refl _)
    have tb := Q.le_trans (le_add_of_abs_sub_le (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (lgK_tail A l (up hb) hLl))) (Q.add_le_add (Q.le_refl _) (em hml))
    have h4 := Q.le_trans Pb (Q.add_le_add (Q.le_refl _) (em hml))
    exact lin_contra core ta (le_add_of_abs_sub_le hτ) h4 tb (six_lt m (lgC A))

/-! ## `log` -/

/-- The level-`k` approximation of `log y`. -/
def R.logSeq (y : R) (hy : R.PosBound y) (k : Nat) : Q :=
  grid (lgA (R.bound y) hy.c) (lgD (lgA (R.bound y) hy.c) k)
    (lgIdx (lgA (R.bound y) hy.c) k (y.seq (hy.K + lgU (lgA (R.bound y) hy.c) k)))

theorem R.logSeq_side (y : R) (hy : R.PosBound y) {k l m : Nat} (hmk : m ≤ k) (hml : m ≤ l) :
    Q.Le (R.logSeq y hy k) (R.logSeq y hy l + invSucc m) := by
  have tgt : ∀ r, Q.Le (invSucc hy.c) (y.seq (hy.K + lgU (lgA (R.bound y) hy.c) r)) ∧
      Q.Le (y.seq (hy.K + lgU (lgA (R.bound y) hy.c) r)) (ofInt (R.bound y : Int)) := fun r =>
    ⟨hy.bound _ (Nat.le_add_right _ _), Q.le_trans (le_abs_self _) (R.bound_spec y _)⟩
  refine lg_side hmk hml (tgt k).1 (tgt k).2 (tgt l).1 (tgt l).2 ?_
  exact Q.le_trans (y.reg _ _) (Q.add_le_add
    (invSucc_anti (Nat.le_trans (lgU_mono _ hmk) (Nat.le_add_left _ _)))
    (invSucc_anti (Nat.le_trans (lgU_mono _ hml) (Nat.le_add_left _ _))))

/-- **`log y`** for `y` with a lower bound, as a regular sequence:
  `|t_k − t_l| ≤ 1/(min k l + 1)`. -/
def R.log (y : R) (hy : R.PosBound y) : R where
  seq := R.logSeq y hy
  reg k l := by
    cases Nat.decLe k l with
    | isTrue h =>
      exact Q.le_trans (abs_sub_le_of (R.logSeq_side y hy (Nat.le_refl k) h)
        (R.logSeq_side y hy h (Nat.le_refl k))) (Q.le_add_of_nonneg_right (invSucc_nonneg l))
    | isFalse h =>
      have h' : l ≤ k := Nat.le_of_lt (Nat.lt_of_not_le h)
      exact Q.le_trans (abs_sub_le_of (R.logSeq_side y hy h' (Nat.le_refl l))
        (R.logSeq_side y hy (Nat.le_refl l) h')) (le_add_of_nonneg_left (invSucc_nonneg k))

/-! ## `exp (log y) = y` -/

theorem three_small {u n : Nat} (h : 8 * (n + 1) ≤ u) :
    Le ((invSucc u + invSucc u) + invSucc u) (invSucc (2 * n + 1)) := by
  have e : Eqv ((invSucc u + invSucc u) + invSucc u) (frac 3 u) := by
    unfold Eqv; simp only [add_num, add_den, invSucc, frac, Int.natCast_mul]; first | iring | (push_cast; iring)
  refine Q.le_trans (Q.le_of_eqv e) ?_
  unfold Le; change (3 : Int) * ((2 * n + 1 + 1 : Nat) : Int) ≤ 1 * ((u + 1 : Nat) : Int)
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]
  have := Int.ofNat_le.2 h
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int] at this
  omega

theorem expLog_rearr (X e q n : Q) :
    Eqv (X + (e + (e + (q + n)))) ((X + ((e + e) + q)) + n) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- **`exp (log y) = y`**: at each `n`, through the level `p` that `exp` reads, a tail of `exp`,
  a tail of the search degree, the search error, and the regularity of `y`. -/
theorem R.exp_log (y : R) (hy : R.PosBound y) : R.Eqv (R.exp (R.log y hy)) y := fun n => by
  change Q.Le (abs (tay (R.logSeq y hy (expIdx (R.bound (R.log y hy)) n))
    (deg (R.bound (R.log y hy)) n) - y.seq n)) (invSucc n + invSucc n)
  have hp := le_expIdx (R.bound (R.log y hy)) n
  have ha := R.bound_spec (R.log y hy) (expIdx (R.bound (R.log y hy)) n)
  change Q.Le (abs (R.logSeq y hy (expIdx (R.bound (R.log y hy)) n))) _ at ha
  generalize expIdx (R.bound (R.log y hy)) n = p at hp ha ⊢
  generalize R.bound (R.log y hy) = M' at ha ⊢
  have hlo := hy.bound (hy.K + lgU (lgA (R.bound y) hy.c) p) (Nat.le_add_right _ _)
  have hhi := Q.le_trans (le_abs_self _) (R.bound_spec y (hy.K + lgU (lgA (R.bound y) hy.c) p))
  obtain ⟨P1, P2, hA⟩ := lg_level (B := R.bound y) (c := hy.c) p hlo hhi
  unfold R.logSeq at ha ⊢
  generalize grid (lgA (R.bound y) hy.c) (lgD (lgA (R.bound y) hy.c) p)
    (lgIdx (lgA (R.bound y) hy.c) p (y.seq (hy.K + lgU (lgA (R.bound y) hy.c) p))) = a
    at P1 P2 hA ha ⊢
  generalize lgA (R.bound y) hy.c = A at P1 P2 hA ⊢
  have hA2 : Q.Le (abs a) (mq (2 * A)) := Q.le_trans hA (ofInt_le (Int.ofNat_le.2 (by omega)))
  have t1 := Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (tay_close ha (le_deg M' n) (Nat.le_add_right (deg M' n) (lgK A p)))) (tm_deg_le M' n)
  have t2 := lgK_tail A p hA2 (Nat.le_add_left (lgK A p) (deg M' n))
  have t3 := abs_sub_le_of (Q.le_add_of_le P1 (invSucc_nonneg _)) P2
  have t4 := y.reg (hy.K + lgU A p) n
  have hu : 8 * (n + 1) ≤ lgU A p := by
    unfold lgU
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right 8 (Nat.succ_pos _)) (Nat.succ_le_succ hp)
  have tri := le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split4
      (tay a (deg M' n)) (tay a (deg M' n + lgK A p)) (tay a (lgK A p))
      (y.seq (hy.K + lgU A p)) (y.seq n))))
    (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))))
  have tot := Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2 (Q.add_le_add t3 t4)))
  have small := three_small hu
  have small' : Q.Le ((invSucc (lgU A p) + invSucc (lgU A p)) + invSucc (hy.K + lgU A p))
      (invSucc (2 * n + 1)) :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti (Nat.le_add_left _ _))) small
  exact Q.le_trans (le_of_le_of_eqv tot (expLog_rearr _ _ _ _))
    (Q.add_le_add (le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) small') (invSucc_double n))
      (Q.le_refl _))

/-! ## `log (exp x) = x`, through injectivity of `exp` -/

/-- **`¬ (y < x) → x ≤ y`**, constructively: each comparison `xₙ ≤ yₙ + 2/(n+1)` is decidable,
  and a failure at `n` is itself a witness of `y < x`. -/
theorem R.le_of_not_lt {x y : R} (h : R.Lt y x → False) : R.Le x y := fun n => by
  cases Q.instDecidableLe (x.seq n) (y.seq n + (invSucc n + invSucc n)) with
  | isTrue hn => exact hn
  | isFalse hn => exact (h ⟨n, Q.lt_of_not_le hn⟩).elim

/-- **`exp` is injective**: `exp a = exp b → a = b`. -/
theorem R.eqv_of_exp_eqv {a b : R} (h : R.Eqv (R.exp a) (R.exp b)) : R.Eqv a b :=
  R.le_antisymm (R.le_of_not_lt fun hl => R.apart_not_eqv (.inr hl.exp) h)
    (R.le_of_not_lt fun hl => R.apart_not_eqv (.inl hl.exp) h)

/-- **`log (exp x) = x`**. -/
theorem R.log_exp (x : R) : R.Eqv (R.log (R.exp x) (R.expPosBound x)) x :=
  R.eqv_of_exp_eqv (R.exp_log _ _)

/-- **`log` respects equality**, and does not depend on the lower bound chosen. -/
theorem R.log_respects {y y' : R} (hy : R.PosBound y) (hy' : R.PosBound y') (h : R.Eqv y y') :
    R.Eqv (R.log y hy) (R.log y' hy') :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log y hy) (R.eqv_trans h (R.eqv_symm (R.exp_log y' hy'))))

/-! ## `log (x y) = log x + log y` -/

theorem invSucc_mul_eqv (a b : Nat) :
    Eqv (invSucc a * invSucc b) (invSucc (a * b + a + b)) := by
  unfold Eqv; simp only [mul_num, mul_den, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **A product of positive reals is bounded below**: `(x y)ₘ ≥ 1/((c_x+1)(c_y+1))` once the
  product's read index is past both thresholds. -/
def R.PosBound.mul {x y : R} (hx : R.PosBound x) (hy : R.PosBound y) : R.PosBound (x * y) where
  K := hx.K + hy.K
  c := hx.c * hy.c + hx.c + hy.c
  bound m hm := by
    change Q.Le _ (x.seq (2 * (R.bound x + R.bound y) * m + 2 * (R.bound x + R.bound y) - 1) *
      y.seq (2 * (R.bound x + R.bound y) * m + 2 * (R.bound x + R.bound y) - 1))
    have hB : 1 ≤ R.bound x + R.bound y := by
      have : 2 ≤ R.bound x := Nat.le_add_left 2 _
      omega
    have hr := R.le_mul_idx m hB
    generalize 2 * (R.bound x + R.bound y) * m + 2 * (R.bound x + R.bound y) - 1 = r at hr ⊢
    exact le_of_eqv_of_le (invSucc_mul_eqv _ _)
      (Q.mul_le_mul (invSucc_nonneg _) (hx.bound r (by omega)) (invSucc_nonneg _)
        (hy.bound r (by omega)))

/-- **`log (x y) = log x + log y`**: both sides have `exp` equal to `x y` (`exp_log`, `exp_add`,
  `mul_respects`), and `exp` is injective. -/
theorem R.log_mul {x y : R} (hx : R.PosBound x) (hy : R.PosBound y) :
    R.Eqv (R.log (x * y) (hx.mul hy)) (R.log x hx + R.log y hy) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ _) (R.eqv_symm (R.eqv_trans
    (R.exp_add _ _) (R.mul_respects (R.exp_log x hx) (R.exp_log y hy)))))

/-- **`log 1 = 0`**, for any lower bound of `1`. -/
theorem R.log_one (h : R.PosBound (R.ofQ 1)) : R.Eqv (R.log (R.ofQ 1) h) (R.ofQ 0) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ _) (R.eqv_symm R.exp_zero))

end TDLean.Constructive
