/-
  TDLean.Constructive.CxTeleCert -- **W882: telescoping tail certificates for series of rationals**.

  * `tqsum t n = Σ_{k ≤ n} t k` (exact rationals).
  * **`tele_up`, `tele_lo`**: if `t(j+1) + T(j+1) ≤ T(j)` for every `j ≥ N`, then
    `tqsum t (N+d) + T(N+d) ≤ tqsum t N + T N` for every `d`, and the reverse with `≥`.  A certificate `T`
    is a rational function of `j`; the inequality at `j = N + m` is a polynomial inequality in `m`,
    proved by exhibiting the difference as a polynomial with natural coefficients (`le_of_sub_eq_nat`, `ring`).
  * **`TSer`**: nonnegative terms with the crude bound `t(j+1) ≤ 2/((j+1)(j+2))` define a real
    `TSer.toR` with `seq n = tqsum t (2n+1)` (regular: the tail past `2n+1` is at most `1/(n+1)`).
  * **`TSer.le_up`**: an upper certificate from `N` with `T ≥ 0` gives `x ≤ tqsum t N + T N`;
    **`TSer.le_lo`**: a lower certificate with `T(N+m) ≤ C/(m+1)` gives `tqsum t N + T N ≤ x`
    (the "eventually" step: compare with a late index and use regularity).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Order
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

macro "tlq" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc]; first | iring | (push_cast; iring)))

/-- `Σ_{k ≤ n} t k`. -/
def tqsum (t : Nat → Q) : Nat → Q
  | 0 => t 0
  | n + 1 => tqsum t n + t (n + 1)

/-- `X ≤ Y` from `Y − X = r` with `r` a natural number. -/
theorem le_of_sub_eq_nat {X Y : Int} (r : Nat) (h : Y - X = r) : X ≤ Y := by omega

theorem tqsum_step_le {t T : Nat → Q} {a : Nat} (h : Q.Le (t (a + 1) + T (a + 1)) (T a)) :
    Q.Le (tqsum t (a + 1) + T (a + 1)) (tqsum t a + T a) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.add_assoc (tqsum t a) (t (a + 1)) (T (a + 1))))
    (Q.add_le_add (Q.le_refl _) h)

theorem tqsum_step_ge {t T : Nat → Q} {a : Nat} (h : Q.Le (T a) (t (a + 1) + T (a + 1))) :
    Q.Le (tqsum t a + T a) (tqsum t (a + 1) + T (a + 1)) :=
  Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) h)
    (Q.eqv_symm (Q.add_assoc (tqsum t a) (t (a + 1)) (T (a + 1))))

/-- **Upper telescoping**: `t(j+1) + T(j+1) ≤ T(j)` for `j ≥ N` bounds every later partial sum. -/
theorem tele_up {t T : Nat → Q} {N : Nat} (h : ∀ m, Q.Le (t (N + m + 1) + T (N + m + 1)) (T (N + m))) :
    ∀ d, Q.Le (tqsum t (N + d) + T (N + d)) (tqsum t N + T N)
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (tqsum_step_le (h d)) (tele_up h d)

/-- **Lower telescoping**. -/
theorem tele_lo {t T : Nat → Q} {N : Nat} (h : ∀ m, Q.Le (T (N + m)) (t (N + m + 1) + T (N + m + 1))) :
    ∀ d, Q.Le (tqsum t N + T N) (tqsum t (N + d) + T (N + d))
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (tele_lo h d) (tqsum_step_ge (h d))

theorem tqsum_mono {t : Nat → Q} (h0 : ∀ k, Q.Le 0 (t k)) : ∀ a d, Q.Le (tqsum t a) (tqsum t (a + d))
  | _, 0 => Q.le_refl _
  | a, d + 1 => Q.le_trans (tqsum_mono h0 a d) (Q.le_add_of_nonneg_right (h0 _))

/-- `2/(j+1)`. -/
def wtw (j : Nat) : Q := ⟨2, j + 1, Nat.succ_pos j⟩

theorem wtw_nonneg (j : Nat) : Q.Le 0 (wtw j) := by
  unfold Q.Le wtw; show (0 : Int) * _ ≤ 2 * 1; omega

/-- A series of nonnegative rationals with `t(j+1) ≤ 2/(j+1) − 2/(j+2)`. -/
structure TSer where
  t : Nat → Q
  nonneg : ∀ k, Q.Le 0 (t k)
  crude : ∀ j, Q.Le (t (j + 1) + wtw (j + 1)) (wtw j)

theorem TSer.close (S : TSer) (m d : Nat) :
    Q.Le (tqsum S.t (2 * m + 1 + d)) (tqsum S.t (2 * m + 1) + invSucc m) := by
  have h1 := tele_up (N := 2 * m + 1) (t := S.t) (T := wtw) (fun e => S.crude _) d
  have h2 : Q.Eqv (wtw (2 * m + 1)) (invSucc m) := by unfold wtw; tlq
  exact Q.le_trans (Q.le_add_of_nonneg_right (wtw_nonneg _))
    (Q.le_trans h1 (Q.add_le_add (Q.le_refl _) (Q.le_of_le_of_eqv (Q.le_refl _) h2)))

theorem TSer.reg_le (S : TSer) {m n : Nat} (h : m ≤ n) :
    Q.Le (tqsum S.t (2 * m + 1)) (tqsum S.t (2 * n + 1)) ∧
    Q.Le (tqsum S.t (2 * n + 1)) (tqsum S.t (2 * m + 1) + invSucc m) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * n + 1 = 2 * m + 1 + d := ⟨2 * (n - m), by omega⟩
  rw [hd]; exact ⟨tqsum_mono S.nonneg _ _, S.close m d⟩

/-- **The sum** of a `TSer`, read at `tqsum t (2n+1)`. -/
def TSer.toR (S : TSer) : R where
  seq n := tqsum S.t (2 * n + 1)
  reg m n := by
    have hm := invSucc_nonneg m
    have hn := invSucc_nonneg n
    rcases Nat.le_total m n with h | h
    · obtain ⟨a, b⟩ := S.reg_le h
      exact Q.abs_sub_le_of (Q.le_add_of_le a (Q.add_nonneg hm hn))
        (Q.le_trans b (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right hn)))
    · obtain ⟨a, b⟩ := S.reg_le h
      exact Q.abs_sub_le_of
        (Q.le_trans b (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_left hm)))
        (Q.le_add_of_le a (Q.add_nonneg hm hn))

/-- **Upper enclosure** from an upper certificate at `N` with `T ≥ 0`. -/
theorem TSer.le_up (S : TSer) {N : Nat} {T : Nat → Q}
    (h : ∀ m, Q.Le (S.t (N + m + 1) + T (N + m + 1)) (T (N + m))) (h0 : ∀ m, Q.Le 0 (T (N + m))) :
    R.Le S.toR (R.ofQ (tqsum S.t N + T N)) := fun n => by
  have key : Q.Le (tqsum S.t (2 * n + 1)) (tqsum S.t N + T N) := by
    rcases Nat.le_total (2 * n + 1) N with hle | hle
    · obtain ⟨d, hd⟩ : ∃ d, N = 2 * n + 1 + d := ⟨N - (2 * n + 1), by omega⟩
      have hm := tqsum_mono S.nonneg (2 * n + 1) d
      rw [← hd] at hm
      exact Q.le_trans hm (Q.le_add_of_nonneg_right (h0 0))
    · obtain ⟨d, hd⟩ : ∃ d, 2 * n + 1 = N + d := ⟨2 * n + 1 - N, by omega⟩
      rw [hd]; exact Q.le_trans (Q.le_add_of_nonneg_right (h0 d)) (tele_up h d)
  exact Q.le_trans key (Q.le_add_of_nonneg_right (Q.add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem frac_le_inv {C e k : Nat} (h : C * (k + 1) ≤ e + 1) :
    Q.Le ⟨C, e + 1, Nat.succ_pos e⟩ (invSucc k) := by
  unfold Q.Le invSucc; show (C : Int) * ((k + 1 : Nat) : Int) ≤ 1 * ((e + 1 : Nat) : Int)
  rw [Int.one_mul, ← Int.natCast_mul]; exact Int.ofNat_le.2 h

theorem tail_arith (X a b c : Q) : Q.Eqv (X + (a + b) + c) (X + (b + (a + c))) := by tlq

/-- **Lower enclosure** from a lower certificate at `N` with `T(N+m) ≤ C/(m+1)`. -/
theorem TSer.le_lo (S : TSer) {N C : Nat} {T : Nat → Q}
    (h : ∀ m, Q.Le (T (N + m)) (S.t (N + m + 1) + T (N + m + 1)))
    (hs : ∀ m, Q.Le (T (N + m)) ⟨C, m + 1, Nat.succ_pos m⟩) :
    R.Le (R.ofQ (tqsum S.t N + T N)) S.toR := fun n => by
  obtain ⟨K, hK⟩ : ∃ K, C * (2 * n + 1 + 1) = K := ⟨_, rfl⟩
  have hp : 2 * (N + K + 2 * n + 1) + 1 = N + (N + 2 * K + 4 * n + 3) := by omega
  have h1 := tele_lo h (N + 2 * K + 4 * n + 3)
  have h2 : Q.Le (T (N + (N + 2 * K + 4 * n + 3))) (invSucc (2 * n + 1)) :=
    Q.le_trans (hs _) (frac_le_inv (by omega))
  -- `seq p` with `p = N + K + 2n + 1`
  have h3 : Q.Le (tqsum S.t N + T N) (S.toR.seq (N + K + 2 * n + 1) + invSucc (2 * n + 1)) := by
    show Q.Le _ (tqsum S.t (2 * (N + K + 2 * n + 1) + 1) + _)
    rw [hp]; exact Q.le_trans h1 (Q.add_le_add (Q.le_refl _) h2)
  have h4 := Q.le_add_of_abs_sub_le (S.toR.reg (N + K + 2 * n + 1) n)
  have h5 : Q.Le (invSucc (N + K + 2 * n + 1) + invSucc (2 * n + 1)) (invSucc n) :=
    Q.le_of_le_of_eqv (Q.add_le_add (invSucc_anti (by omega)) (Q.le_refl _)) (invSucc_double n)
  refine Q.le_trans h3 (Q.le_trans (Q.add_le_add h4 (Q.le_refl _)) ?_)
  exact Q.le_of_eqv_of_le (Q.eqv_symm (tail_arith _ _ _ _))
    (Q.add_le_add (Q.le_refl _) (Q.add_le_add (Q.le_refl _) h5))

/-! ## Cross-multiplication with explicit multipliers

  To compare `a + b` with `c` it suffices to compare `a.num g₁ + b.num g₂` with `c.num g₃` when
  `a.den g₁ = b.den g₂ = c.den g₃ = G > 0`; with `G` a common multiple the polynomial degree stays low. -/

theorem q3_le {a b c : Q} (G g1 g2 g3 : Nat) (hG : 0 < G) (e1 : a.den * g1 = G) (e2 : b.den * g2 = G)
    (e3 : c.den * g3 = G) (h : a.num * g1 + b.num * g2 ≤ c.num * g3) : Q.Le (a + b) c := by
  unfold Q.Le
  simp only [add_num, add_den]
  have e1' : (a.den : Int) * g1 = G := by exact_mod_cast e1
  have e2' : (b.den : Int) * g2 = G := by exact_mod_cast e2
  have e3' : (c.den : Int) * g3 = G := by exact_mod_cast e3
  have hD : (0 : Int) ≤ (a.den : Int) * b.den * c.den :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have h1 := Int.mul_le_mul_of_nonneg_right h hD
  have L : (a.num * g1 + b.num * g2) * (a.den * b.den * c.den) =
      (G : Int) * ((a.num * b.den + b.num * a.den) * c.den) := by
    rw [← e1']; calc _ = a.num * (a.den * g1) * b.den * c.den + b.num * a.den * c.den * (b.den * g2) := by iring
      _ = _ := by rw [e2', ← e1']; iring
  have Rr : c.num * g3 * (a.den * b.den * c.den) = (G : Int) * (c.num * ((a.den * b.den : Nat) : Int)) := by
    rw [← e3']; first | iring | (push_cast; iring)
  rw [L, Rr] at h1
  push_cast
  exact Int.le_of_mul_le_mul_left h1 (Int.ofNat_lt.2 hG)

theorem q3_ge {a b c : Q} (G g1 g2 g3 : Nat) (hG : 0 < G) (e1 : a.den * g1 = G) (e2 : b.den * g2 = G)
    (e3 : c.den * g3 = G) (h : c.num * g3 ≤ a.num * g1 + b.num * g2) : Q.Le c (a + b) := by
  unfold Q.Le
  simp only [add_num, add_den]
  have e1' : (a.den : Int) * g1 = G := by exact_mod_cast e1
  have e2' : (b.den : Int) * g2 = G := by exact_mod_cast e2
  have e3' : (c.den : Int) * g3 = G := by exact_mod_cast e3
  have hD : (0 : Int) ≤ (a.den : Int) * b.den * c.den :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have h1 := Int.mul_le_mul_of_nonneg_right h hD
  have L : (a.num * g1 + b.num * g2) * (a.den * b.den * c.den) =
      (G : Int) * ((a.num * b.den + b.num * a.den) * c.den) := by
    rw [← e1']; calc _ = a.num * (a.den * g1) * b.den * c.den + b.num * a.den * c.den * (b.den * g2) := by iring
      _ = _ := by rw [e2', ← e1']; iring
  have Rr : c.num * g3 * (a.den * b.den * c.den) = (G : Int) * (c.num * ((a.den * b.den : Nat) : Int)) := by
    rw [← e3']; first | iring | (push_cast; iring)
  rw [L, Rr] at h1
  push_cast
  exact Int.le_of_mul_le_mul_left h1 (Int.ofNat_lt.2 hG)

/-- `0 ≤ ⟨p, d⟩` from `0 ≤ p`. -/
theorem tq_nonneg_of {a : Q} (h : 0 ≤ a.num) : Q.Le 0 a := by
  unfold Q.Le; show (0 : Int) * _ ≤ a.num * 1; omega

/-- `a ≤ ⟨C, m+1⟩` from `a.num (m+1) ≤ C a.den`. -/
theorem q_le_frac {a : Q} {C m : Nat} (h : a.num * ((m + 1 : Nat) : Int) ≤ (C : Int) * a.den) :
    Q.Le a ⟨C, m + 1, Nat.succ_pos m⟩ := h

end TDLean.Constructive
