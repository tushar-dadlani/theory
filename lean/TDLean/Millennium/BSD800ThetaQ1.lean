import TDLean.Millennium.BSDThetaRegCx

/-!
# BSD-800: the coefficients of the χ₅-twisted theta series of `y² = x³ − x`, choice-free

Weighted versions of the coefficients of `BSDThetaReg`: for weights `p, q : ℕ → ℤ` (here `1`, `δ₀ mod 5`,
`χ₅`: `w8one`, `w8d`, `w8c`),

* `q8A p d = Σ_{c ≥ 1, 4c² = d} p(c)(−1)^c` (the `q^d` coefficient of `Σ_{c≥1} p(c)(−1)^c q^{4c²}`);
* `q8B q e = Σ_{k² = e} q(k) χ₄(k) k` (the `q^e` coefficient of `Σ_{k≥1} q(k)χ₄(k) k q^{k²}`);
* `q8C p q n = Σ_{d+e=n} q8A p d · q8B q e` (the Cauchy product), `q8T p q = p(0) q8B q + 2 q8C p q`
  (the coefficients of `(p(0) + 2Σ p(c)(−1)^c q^{4c²}) · Σ q(k)χ₄(k)k q^{k²}`);
* **`q8C_eq`**: the convolution is the weighted double sum `q8D` over `k² + 4c² = n`;
* `w8res`: `2χ₅(k² + 4c²) = −1 + 3δ(k) + 3δ(c) − 5δ(c)δ(k) + χ₅(c)χ₅(k)`;
* **`q8tot`**: `−T(1,1) + 3T(1,δ) + 3T(δ,1) − 5T(δ,δ) + T(χ,χ) = 2χ₅(n) c_n` (`c_n = thetaCoeff n`);
* the single-term evaluations (`q8A_at`, `q8B_at`, …) used for sparse reindexing, and coefficient bounds.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Constructive TDLean.Constructive.Cx

/-! ## Weights -/

/-- The weight `1`. -/
def w8one (_ : Nat) : Int := 1

/-- `δ₀(c mod 5)`. -/
def w8d (c : Nat) : Int := if c % 5 = 0 then 1 else 0

/-- `χ₅(c)`. -/
def w8c (c : Nat) : Int := chi5v (c % 5)

theorem w8one_bd (c : Nat) : (w8one c).natAbs ≤ 1 := Nat.le_refl _

theorem w8d_bd (c : Nat) : (w8d c).natAbs ≤ 1 := by
  unfold w8d; split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem chi5v_natAbs (r : Nat) : (chi5v r).natAbs ≤ 1 := by
  unfold chi5v; split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem w8c_bd (c : Nat) : (w8c c).natAbs ≤ 1 := chi5v_natAbs _

/-! ## The coefficients -/

/-- `Σ_{c ≥ 1, 4c² = d} p(c)(−1)^c`. -/
def q8A (p : Nat → Int) (d : Nat) : Int :=
  tcS (fun c => if 4 * c ^ 2 = d ∧ 0 < c then p c * (-1) ^ c else 0) (d + 1)

/-- `Σ_{k² = e} q(k) χ₄(k) k`. -/
def q8B (q : Nat → Int) (e : Nat) : Int :=
  tcS (fun k => if k ^ 2 = e then q k * (chi4N k * k) else 0) (e + 1)

/-- The Cauchy convolution `Σ_{d+e=n} q8A p d · q8B q e`. -/
def q8C (p q : Nat → Int) (n : Nat) : Int :=
  tcS (fun d => tcS (fun e => if d + e = n then q8A p d * q8B q e else 0) (n + 1)) (n + 1)

/-- The weighted double sum `Σ_{k² + 4c² = n, c ≥ 1} p(c) q(k) (−1)^c χ₄(k) k`. -/
def q8D (p q : Nat → Int) (n : Nat) : Int :=
  tcS (fun k => tcS (fun c => if k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c then
    (p c * q k) * ((-1) ^ c * (chi4N k * k)) else 0) (n + 1)) (n + 1)

/-- The coefficients of `(p(0) + 2Σ_{c≥1} p(c)(−1)^c q^{4c²}) · Σ_{k≥1} q(k)χ₄(k)k q^{k²}`. -/
def q8T (p q : Nat → Int) (n : Nat) : Int := p 0 * q8B q n + 2 * q8C p q n

theorem q8A_ext (p : Nat → Int) {d M : Nat} (hM : d + 1 ≤ M) :
    tcS (fun c => if 4 * c ^ 2 = d ∧ 0 < c then p c * (-1 : Int) ^ c else 0) M = q8A p d :=
  tcS_ext (fun c hc => if_neg fun ⟨h, _⟩ => by
    have := sq_ge_self c; omega) hM

theorem q8B_ext (q : Nat → Int) {e M : Nat} (hM : e + 1 ≤ M) :
    tcS (fun k => if k ^ 2 = e then q k * (chi4N k * k) else 0) M = q8B q e :=
  tcS_ext (fun k hk => if_neg fun h => by
    have := sq_ge_self k; omega) hM

theorem q8C_eq (p q : Nat → Int) (n : Nat) : q8C p q n = q8D p q n := by
  have e1 : q8C p q n = tcS (fun d => tcS (fun e => tcS (fun k => tcS (fun c =>
      if d + e = n then (if 4 * c ^ 2 = d ∧ 0 < c then p c * (-1 : ℤ) ^ c else 0) *
        (if k ^ 2 = e then q k * (chi4N k * k) else 0) else 0) (n + 1)) (n + 1)) (n + 1)) (n + 1) := by
    refine tcS_congr _ fun d hd => tcS_congr _ fun e he => ?_
    by_cases hde : d + e = n
    · rw [if_pos hde, ← q8A_ext p (M := n + 1) (by omega), ← q8B_ext q (M := n + 1) (by omega),
        Int.mul_comm, tcS_mul_tcS]
      exact tcS_congr _ fun k _ => tcS_congr _ fun c _ => by rw [if_pos hde, Int.mul_comm]
    · rw [if_neg hde]
      exact (tcS_zero _ fun k _ => tcS_zero _ fun c _ => if_neg hde).symm
  rw [e1, tcS_swap4]
  refine tcS_congr _ fun k hk => tcS_congr _ fun c hc => ?_
  by_cases hkc : k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c
  · rw [if_pos hkc]
    have h1 : 4 * c ^ 2 < n + 1 := by omega
    have h2 : k ^ 2 < n + 1 := by omega
    rw [tcS_one (i0 := 4 * c ^ 2) _ h1 (fun d _ hne => tcS_zero _ fun e _ => by
      rw [if_neg (show ¬ (4 * c ^ 2 = d ∧ 0 < c) from fun h => hne h.1.symm), Int.zero_mul]
      split <;> rfl)]
    rw [tcS_one (i0 := k ^ 2) _ h2 (fun e _ hne => by
      rw [if_neg (show ¬ (k ^ 2 = e) from fun h => hne h.symm), Int.mul_zero]
      split <;> rfl)]
    rw [if_pos (by omega), if_pos ⟨rfl, hkc.2⟩, if_pos rfl]
    ring
  · rw [if_neg hkc]
    refine tcS_zero _ fun d _ => tcS_zero _ fun e _ => ?_
    split
    · rename_i hde
      by_cases ha : 4 * c ^ 2 = d ∧ 0 < c
      · by_cases hb : k ^ 2 = e
        · exact absurd ⟨by omega, ha.2⟩ hkc
        · rw [if_neg hb, Int.mul_zero]
      · rw [if_neg ha, Int.zero_mul]
    · rfl

/-! ## The residue identity -/

theorem mod5_sq (k c : Nat) : (k ^ 2 + 4 * c ^ 2) % 5 = ((k % 5) ^ 2 + 4 * (c % 5) ^ 2) % 5 := by
  have hk := Nat.div_add_mod k 5
  have hc := Nat.div_add_mod c 5
  have e : k ^ 2 + 4 * c ^ 2 = 5 * (5 * (k / 5) ^ 2 + 2 * (k / 5) * (k % 5) + 20 * (c / 5) ^ 2 +
      8 * (c / 5) * (c % 5)) + ((k % 5) ^ 2 + 4 * (c % 5) ^ 2) := by
    generalize k / 5 = a at hk ⊢
    generalize k % 5 = r at hk ⊢
    generalize c / 5 = b at hc ⊢
    generalize c % 5 = s at hc ⊢
    subst hk hc
    ring
  rw [e, Nat.mul_add_mod]

/-- **`2χ₅(k² + 4c²) = −1 + 3δ(k) + 3δ(c) − 5δ(c)δ(k) + χ₅(c)χ₅(k)`**. -/
theorem w8res (k c : Nat) :
    -1 * (w8one c * w8one k) + 3 * (w8one c * w8d k) + 3 * (w8d c * w8one k) + (-5) * (w8d c * w8d k) +
      1 * (w8c c * w8c k) = 2 * w8c (k ^ 2 + 4 * c ^ 2) := by
  unfold w8one w8d w8c
  rw [mod5_sq]
  have hk := Nat.mod_lt k (show 0 < 5 by decide)
  have hc := Nat.mod_lt c (show 0 < 5 by decide)
  generalize k % 5 = r at hk ⊢
  generalize c % 5 = s at hc ⊢
  revert r; revert s; decide

/-! ## Linear combinations of finite sums -/

theorem tcS_lin5 (a1 a2 a3 a4 a5 : Int) (f1 f2 f3 f4 f5 : Nat → Int) : ∀ n,
    a1 * tcS f1 n + a2 * tcS f2 n + a3 * tcS f3 n + a4 * tcS f4 n + a5 * tcS f5 n =
      tcS (fun i => a1 * f1 i + a2 * f2 i + a3 * f3 i + a4 * f4 i + a5 * f5 i) n
  | 0 => by show a1 * 0 + a2 * 0 + a3 * 0 + a4 * 0 + a5 * 0 = (0 : Int); ring
  | n + 1 => by
    show a1 * (tcS f1 n + f1 n) + a2 * (tcS f2 n + f2 n) + a3 * (tcS f3 n + f3 n) + a4 * (tcS f4 n + f4 n) +
      a5 * (tcS f5 n + f5 n) = tcS _ n + (a1 * f1 n + a2 * f2 n + a3 * f3 n + a4 * f4 n + a5 * f5 n)
    rw [← tcS_lin5 a1 a2 a3 a4 a5 f1 f2 f3 f4 f5 n]; ring

theorem tot_B (n : Nat) :
    -1 * (w8one 0 * q8B w8one n) + 3 * (w8one 0 * q8B w8d n) + 3 * (w8d 0 * q8B w8one n) +
      (-5) * (w8d 0 * q8B w8d n) + 1 * (w8c 0 * q8B w8c n) = 2 * (w8c n * regB n) := by
  unfold q8B regB
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, tcS_lin5,
    ← tcS_mul, ← tcS_mul]
  refine tcS_congr _ fun k _ => ?_
  by_cases hk : k ^ 2 = n
  · simp only [if_pos hk]
    have h := w8res k 0
    rw [show k ^ 2 + 4 * 0 ^ 2 = n by rw [← hk]; ring] at h
    generalize chi4N k * (k : Int) = X
    linear_combination X * h
  · simp only [if_neg hk]; ring

theorem tot_D (n : Nat) :
    -1 * q8D w8one w8one n + 3 * q8D w8one w8d n + 3 * q8D w8d w8one n + (-5) * q8D w8d w8d n +
      1 * q8D w8c w8c n = 2 * (w8c n * regD n) := by
  unfold q8D regD
  rw [tcS_lin5, ← tcS_mul, ← tcS_mul]
  refine tcS_congr _ fun k _ => ?_
  rw [tcS_lin5, ← tcS_mul, ← tcS_mul]
  refine tcS_congr _ fun c _ => ?_
  by_cases hkc : k ^ 2 + 4 * c ^ 2 = n ∧ 0 < c
  · simp only [if_pos hkc]
    have h := w8res k c
    rw [hkc.1] at h
    generalize (-1 : Int) ^ c * (chi4N k * (k : Int)) = X
    linear_combination X * h
  · simp only [if_neg hkc]; ring

/-- The χ₅-twisted theta coefficients `χ₅(n) c_n`. -/
def c8 (n : Nat) : Int := w8c n * thetaCoeff n

/-- **The twisted coefficient identity**: `−T(1,1) + 3T(1,δ) + 3T(δ,1) − 5T(δ,δ) + T(χ,χ) = 2χ₅(n) c_n`. -/
theorem q8tot (n : Nat) :
    -1 * q8T w8one w8one n + 3 * q8T w8one w8d n + 3 * q8T w8d w8one n + (-5) * q8T w8d w8d n +
      1 * q8T w8c w8c n = 2 * c8 n := by
  have hB := tot_B n
  have hD := tot_D n
  unfold q8T c8
  rw [thetaCoeff_regD, q8C_eq, q8C_eq, q8C_eq, q8C_eq, q8C_eq]
  linear_combination hB + 2 * hD

/-! ## Single terms -/

theorem q8A_at (p : Nat → Int) {j : Nat} (hj : 0 < j) : q8A p (4 * j ^ 2) = p j * (-1) ^ j := by
  have hs := sq_ge_self j
  unfold q8A
  rw [tcS_one (i0 := j) _ (by omega) (fun c _ hne => if_neg fun h => hne (sq_inj (by omega)))]
  exact if_pos ⟨rfl, hj⟩

theorem q8A_zero_of (p : Nat → Int) {n : Nat} (h : ∀ c, 0 < c → 4 * c ^ 2 = n → p c = 0) : q8A p n = 0 :=
  tcS_zero _ fun c _ => by
    split
    · rename_i hc; rw [h c hc.2 hc.1, Int.zero_mul]
    · rfl

theorem q8B_at (q : Nat → Int) (j : Nat) : q8B q (j ^ 2) = q j * (chi4N j * j) := by
  have hs := sq_ge_self j
  unfold q8B
  rw [tcS_one (i0 := j) _ (by omega) (fun k _ hne => if_neg fun h => hne (sq_inj h))]
  exact if_pos rfl

theorem q8B_zero_of (q : Nat → Int) {n : Nat} (h : ∀ k, 0 < k → k ^ 2 = n → q k = 0) : q8B q n = 0 :=
  tcS_zero _ fun k _ => by
    split
    · rename_i hk
      rcases k with _ | k
      · show q 0 * (chi4N 0 * ((0 : Nat) : Int)) = 0
        rw [show ((0 : Nat) : Int) = 0 from rfl, Int.mul_zero, Int.mul_zero]
      · rw [h (k + 1) (Nat.succ_pos k) hk, Int.zero_mul]
    · rfl

theorem off4 {n : Nat} (hz : ∀ m, 4 * (m + 1) ^ 2 ≠ n) (c : Nat) (hc : 0 < c) (h : 4 * c ^ 2 = n) : False :=
  hz (c - 1) (by rw [show c - 1 + 1 = c by omega]; exact h)

theorem off1 {n : Nat} (hz : ∀ m, (m + 1) ^ 2 ≠ n) (k : Nat) (hk : 0 < k) (h : k ^ 2 = n) : False :=
  hz (k - 1) (by rw [show k - 1 + 1 = k by omega]; exact h)

theorem pow5_neg (m : Nat) : (-1 : Int) ^ (5 * (m + 1)) = (-1) ^ (m + 1) := by
  rw [_root_.pow_mul, show ((-1 : Int) ^ 5) = -1 by decide]

theorem q8A_one_at (m : Nat) : q8A w8one (4 * (m + 1) ^ 2) = (-1) ^ (m + 1) := by
  rw [q8A_at _ (Nat.succ_pos m)]; unfold w8one; rw [Int.one_mul]

theorem q8A_c_at (m : Nat) : q8A w8c (4 * (m + 1) ^ 2) = w8c (m + 1) * (-1) ^ (m + 1) :=
  q8A_at _ (Nat.succ_pos m)

theorem q8A_d_at (m : Nat) : q8A w8d (100 * (m + 1) ^ 2) = (-1) ^ (m + 1) := by
  rw [show 100 * (m + 1) ^ 2 = 4 * (5 * (m + 1)) ^ 2 by ring, q8A_at _ (by omega), pow5_neg]
  unfold w8d; rw [if_pos (by omega), Int.one_mul]

theorem q8A_off4 (p : Nat → Int) {n : Nat} (hz : ∀ m, 4 * (m + 1) ^ 2 ≠ n) : q8A p n = 0 :=
  q8A_zero_of p fun c hc h => absurd h fun h' => off4 hz c hc h'

theorem q8A_d_off {n : Nat} (hz : ∀ m, 100 * (m + 1) ^ 2 ≠ n) : q8A w8d n = 0 :=
  q8A_zero_of _ fun c hc h => by
    unfold w8d
    split
    · rename_i h5
      exfalso
      obtain ⟨a, rfl⟩ : ∃ a, c = 5 * a := ⟨c / 5, by omega⟩
      apply hz (a - 1)
      rw [show a - 1 + 1 = a by omega, ← h]
      ring
    · rfl

theorem q8B_one_at (m : Nat) : q8B w8one ((m + 1) ^ 2) = chi4N (m + 1) * ((m + 1 : Nat) : Int) := by
  rw [q8B_at]; unfold w8one; rw [Int.one_mul]

theorem q8B_c_at (m : Nat) :
    q8B w8c ((m + 1) ^ 2) = w8c (m + 1) * (chi4N (m + 1) * ((m + 1 : Nat) : Int)) := q8B_at _ _

theorem chi4N_5 (m : Nat) : chi4N (5 * m) = chi4N m := by
  unfold chi4N; rw [show 5 * m % 4 = m % 4 by omega]

theorem q8B_d_at (m : Nat) : q8B w8d (25 * (m + 1) ^ 2) = 5 * (chi4N (m + 1) * ((m + 1 : Nat) : Int)) := by
  rw [show 25 * (m + 1) ^ 2 = (5 * (m + 1)) ^ 2 by ring, q8B_at, chi4N_5]
  unfold w8d; rw [if_pos (by omega), Int.one_mul]
  push_cast; ring

theorem q8B_off1 (q : Nat → Int) {n : Nat} (hz : ∀ m, (m + 1) ^ 2 ≠ n) : q8B q n = 0 :=
  q8B_zero_of q fun k hk h => absurd h fun h' => off1 hz k hk h'

theorem q8B_d_off {n : Nat} (hz : ∀ m, 25 * (m + 1) ^ 2 ≠ n) : q8B w8d n = 0 :=
  q8B_zero_of _ fun k hk h => by
    unfold w8d
    split
    · rename_i h5
      exfalso
      obtain ⟨a, rfl⟩ : ∃ a, k = 5 * a := ⟨k / 5, by omega⟩
      apply hz (a - 1)
      rw [show a - 1 + 1 = a by omega, ← h]
      ring
    · rfl

/-! ## Values at `0` and bounds -/

theorem q8A_zero (p : Nat → Int) : q8A p 0 = 0 := rfl

theorem q8B_zero (q : Nat → Int) : q8B q 0 = 0 :=
  q8B_zero_of q fun k hk h => by
    exfalso; have := sq_ge_self k; omega

theorem q8C_zero (p q : Nat → Int) : q8C p q 0 = 0 := by
  show (0 : Int) + ((0 : Int) + (if 0 + 0 = 0 then q8A p 0 * q8B q 0 else 0)) = 0
  rw [if_pos rfl, q8A_zero, Int.zero_mul]; rfl

theorem q8T_zero (p q : Nat → Int) : q8T p q 0 = 0 := by
  unfold q8T; rw [q8B_zero, q8C_zero, Int.mul_zero]; rfl

theorem c8_zero : c8 0 = 0 := by unfold c8; rw [thetaCoeff_zero, Int.mul_zero]

theorem q8A_le (p : Nat → Int) (hp : ∀ c, (p c).natAbs ≤ 1) (d : Nat) : (q8A p d).natAbs ≤ d + 1 := by
  refine Nat.le_trans (tcS_natAbs _ 1 (d + 1) fun c _ => ?_) (by rw [Nat.mul_one])
  split
  · rw [Int.natAbs_mul, Int.natAbs_pow]
    show (p c).natAbs * (1 : Nat) ^ c ≤ 1
    rw [Nat.one_pow, Nat.mul_one]; exact hp c
  · exact Nat.zero_le _

theorem q8A_bd (p : Nat → Int) (hp : ∀ c, (p c).natAbs ≤ 1) (d : Nat) :
    (q8A p d).natAbs ≤ 1 * (d + 1) ^ 6 :=
  Nat.le_trans (q8A_le p hp d) (by rw [Nat.one_mul]; exact le_pow6 d)

theorem q8B_term (q : Nat → Int) (hq : ∀ k, (q k).natAbs ≤ 1) (e k : Nat) :
    (if k ^ 2 = e then q k * (chi4N k * k) else 0).natAbs ≤ e := by
  split
  · rename_i h
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have h1 := chi4N_natAbs k
    have h2 := hq k
    have hk : k ≤ e := by have := sq_ge_self k; omega
    show (q k).natAbs * ((chi4N k).natAbs * k) ≤ e
    calc (q k).natAbs * ((chi4N k).natAbs * k) ≤ 1 * (1 * k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ h1)
      _ ≤ e := by omega
  · exact Nat.zero_le _

theorem q8B_le (q : Nat → Int) (hq : ∀ k, (q k).natAbs ≤ 1) (e : Nat) : (q8B q e).natAbs ≤ (e + 1) * e :=
  tcS_natAbs _ e (e + 1) fun k _ => q8B_term q hq e k

theorem q8B_bd (q : Nat → Int) (hq : ∀ k, (q k).natAbs ≤ 1) (e : Nat) :
    (q8B q e).natAbs ≤ 1 * (e + 1) ^ 6 := by
  refine Nat.le_trans (q8B_le q hq e) ?_
  rw [Nat.one_mul]
  calc (e + 1) * e ≤ (e + 1) * (e + 1) := Nat.mul_le_mul_left _ (Nat.le_succ e)
    _ = (e + 1) ^ 2 := (Nat.pow_two _).symm
    _ ≤ (e + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos e) (by decide)

theorem q8C_bd (p q : Nat → Int) (hp : ∀ c, (p c).natAbs ≤ 1) (hq : ∀ k, (q k).natAbs ≤ 1) (n : Nat) :
    (q8C p q n).natAbs ≤ 1 * (n + 1) ^ 6 := by
  have hT : ∀ d, d < n + 1 → ∀ e, e < n + 1 →
      (if d + e = n then q8A p d * q8B q e else 0).natAbs ≤ (n + 1) * ((n + 1) * n) := by
    intro d hd e he
    split
    · rw [Int.natAbs_mul]
      have hA : (q8A p d).natAbs ≤ n + 1 := Nat.le_trans (q8A_le p hp d) (by omega)
      have hB : (q8B q e).natAbs ≤ (n + 1) * n := Nat.le_trans (q8B_le q hq e)
        (Nat.mul_le_mul (by omega) (by omega))
      exact Nat.mul_le_mul hA hB
    · exact Nat.zero_le _
  have h1 := tcS_natAbs _ ((n + 1) * ((n + 1) * ((n + 1) * n))) (n + 1) fun d hd =>
    tcS_natAbs _ ((n + 1) * ((n + 1) * n)) (n + 1) fun e he => hT d hd e he
  refine Nat.le_trans h1 ?_
  rw [Nat.one_mul]
  have : n ≤ n + 1 := Nat.le_succ n
  calc (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * n)))
      ≤ (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (n + 1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)))
    _ = (n + 1) ^ 5 := by ring
    _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)

theorem q8T_bd (p q : Nat → Int) (hp : ∀ c, (p c).natAbs ≤ 1) (hq : ∀ k, (q k).natAbs ≤ 1) (n : Nat) :
    (q8T p q n).natAbs ≤ 3 * (n + 1) ^ 6 := by
  unfold q8T
  have h1 := q8B_bd q hq n
  have h2 := q8C_bd p q hp hq n
  have h3 := Int.natAbs_add_le (p 0 * q8B q n) (2 * q8C p q n)
  have h4 : (p 0 * q8B q n).natAbs ≤ (q8B q n).natAbs := by
    rw [Int.natAbs_mul]
    calc (p 0).natAbs * (q8B q n).natAbs ≤ 1 * (q8B q n).natAbs := Nat.mul_le_mul_right _ (hp 0)
      _ = (q8B q n).natAbs := Nat.one_mul _
  have h5 : (2 * q8C p q n).natAbs = 2 * (q8C p q n).natAbs := by rw [Int.natAbs_mul]; rfl
  omega

theorem c8_bd (n : Nat) : (c8 n).natAbs ≤ 3 * (n + 1) ^ 6 := by
  unfold c8
  rw [Int.natAbs_mul]
  calc (w8c n).natAbs * (thetaCoeff n).natAbs ≤ 1 * (thetaCoeff n).natAbs :=
        Nat.mul_le_mul_right _ (w8c_bd n)
    _ ≤ 3 * (n + 1) ^ 6 := by rw [Nat.one_mul]; exact thetaCoeff_bd n

end TDLean.Millennium.BSD.CF
