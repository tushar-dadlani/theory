/-
  TDLean.Constructive.CxExpFix -- **a fixed-point evaluator for `exp`**: Taylor terms rounded down or up
  to the denominator `2^P` (`Cx.tmLo`, `Cx.tmHi`) give sums bracketing the exact Taylor sum
  (`Cx.tayLo_le`, `Cx.tayHi_ge`), hence certified enclosures of `e^x` for rational `x ≥ 0` whose sizes
  stay bounded (`Cx.exp_lo_pos`, `Cx.exp_hi_pos`); `e^{−y}` from any rationals `L, U` with
  `L·H ≤ 1 ≤ U·L₀` for `L₀ ≤ e^y ≤ H` (`Cx.exp_neg_lo`, `Cx.exp_neg_hi`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiZero0

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rounding to `k/2^P` -/

/-- Floor division by a positive natural, split on the sign so the kernel only divides naturals. -/
def fdiv (a : Int) (d : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (n / d)
  | .negSucc n => .negSucc (n / d)

theorem fdiv_eq (a : Int) {d : Nat} (hd : 0 < d) : fdiv a d = a / (d : Int) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  cases a <;> rfl

/-- Round down. -/
def rdn (P : Nat) (q : Q) : Q := ⟨fdiv (q.num * ((2 ^ P : Nat) : Int)) q.den, 2 ^ P, Nat.pow_pos (by decide)⟩
/-- Round up. -/
def rup (P : Nat) (q : Q) : Q := ⟨-(fdiv (-(q.num * ((2 ^ P : Nat) : Int))) q.den), 2 ^ P, Nat.pow_pos (by decide)⟩

theorem rdn_le (P : Nat) (q : Q) : Q.Le (rdn P q) q := by
  unfold Q.Le rdn
  rw [fdiv_eq _ q.den_pos]
  have hd : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
  exact Int.ediv_mul_le _ hd

theorem rup_ge (P : Nat) (q : Q) : Q.Le q (rup P q) := by
  show q.num * ((2 ^ P : Nat) : Int) ≤ -(fdiv (-(q.num * ((2 ^ P : Nat) : Int))) q.den) * (q.den : Int)
  rw [fdiv_eq _ q.den_pos]
  have hd : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
  have h := Int.ediv_mul_le (-(q.num * ((2 ^ P : Nat) : Int))) hd
  rw [Int.neg_mul]
  generalize (-(q.num * ((2 ^ P : Nat) : Int))) / (q.den : Int) * (q.den : Int) = Y at h ⊢
  omega

theorem rdn_nonneg (P : Nat) {q : Q} (hq : Q.Le 0 q) : Q.Le 0 (rdn P q) := by
  unfold Q.Le rdn at *
  rw [fdiv_eq _ q.den_pos]
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul] at *
  have hd : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have h1 : 0 ≤ q.num * ((2 ^ P : Nat) : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  have := Int.ediv_nonneg h1 (Int.le_of_lt hd)
  simpa using Int.mul_nonneg this (Int.natCast_nonneg 1)

/-! ## Rounded Taylor sums -/

def tmLo (P : Nat) (x : Q) : Nat → Q
  | 0 => 1
  | k + 1 => rdn P (tmLo P x k * x * invSucc k)

def tmHi (P : Nat) (x : Q) : Nat → Q
  | 0 => 1
  | k + 1 => rup P (tmHi P x k * x * invSucc k)

def tayLo (P : Nat) (x : Q) : Nat → Q
  | 0 => 1
  | K + 1 => rdn P (tayLo P x K + tmLo P x (K + 1))

def tayHi (P : Nat) (x : Q) : Nat → Q
  | 0 => 1
  | K + 1 => rup P (tayHi P x K + tmHi P x (K + 1))

theorem mul3_leQ {a b x c : Q} (_h0 : Q.Le 0 a) (hab : Q.Le a b) (hx : Q.Le 0 x) (hc : Q.Le 0 c) :
    Q.Le (a * x * c) (b * x * c) :=
  Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hc
    (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hx hab) (Q.mul_comm _ _))))
    (Q.mul_comm _ _))

theorem tmLo_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ k, Q.Le 0 (tmLo P x k) ∧ Q.Le (tmLo P x k) (tm x k)
  | 0 => ⟨one_nonneg, Q.le_refl _⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := tmLo_spec P hx k
    have hc := invSucc_nonneg k
    exact ⟨rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hx) hc),
      Q.le_trans (rdn_le P _) (mul3_leQ h0 h1 hx hc)⟩

theorem tm_nonneg' {x : Q} (hx : Q.Le 0 x) : ∀ k, Q.Le 0 (tm x k)
  | 0 => one_nonneg
  | k + 1 => Q.mul_nonneg (Q.mul_nonneg (tm_nonneg' hx k) hx) (invSucc_nonneg k)

theorem tmHi_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ k, Q.Le (tm x k) (tmHi P x k)
  | 0 => Q.le_refl _
  | k + 1 => Q.le_trans (mul3_leQ (tm_nonneg' hx k) (tmHi_spec P hx k) hx (invSucc_nonneg k)) (rup_ge P _)

theorem tayLo_le (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ K, Q.Le (tayLo P x K) (tay x K)
  | 0 => Q.le_refl _
  | K + 1 => Q.le_trans (rdn_le P _) (Q.add_le_add (tayLo_le P hx K) (tmLo_spec P hx (K + 1)).2)

theorem tayHi_ge (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ K, Q.Le (tay x K) (tayHi P x K)
  | 0 => Q.le_refl _
  | K + 1 => Q.le_trans (Q.add_le_add (tayHi_ge P hx K) (tmHi_spec P hx (K + 1))) (rup_ge P _)

/-! ## Enclosures of `exp` -/

/-- **`e^x ≥ tayLo − M^K/K!`** for `x ≥ 0`. -/
theorem exp_lo_pos {x : Q} (hx : Q.Le 0 x) (P : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) :
    R.Le (R.ofQ (tayLo P x K + -(tm (mq (R.bound (R.ofQ x))) K))) (R.exp (R.ofQ x)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (tayLo_le P hx K) (Q.le_refl _))) (R.exp_ofQ_ge x hK)

/-- **`e^x ≤ tayHi + M^K/K!`** for `x ≥ 0`. -/
theorem exp_hi_pos {x : Q} (hx : Q.Le 0 x) (P : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) :
    R.Le (R.exp (R.ofQ x)) (R.ofQ (tayHi P x K + tm (mq (R.bound (R.ofQ x))) K)) :=
  R.le_trans (R.exp_ofQ_le x hK) (R.ofQ_le (Q.add_le_add (tayHi_ge P hx K) (Q.le_refl _)))

theorem exp_inv (y : R) : R.Eqv (R.exp (-y) * R.exp y) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [y]
    (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by qr2)) R.exp_zero)

/-- **`e^{−y} ≥ L`** when `e^y ≤ H` and `L·H ≤ 1`, `L ≥ 0`. -/
theorem exp_neg_lo {y : R} {H L : Q} (hH : R.Le (R.exp y) (R.ofQ H)) (hLH : Q.Le (L * H) 1) (hL : Q.Le 0 L) :
    R.Le (R.ofQ L) (R.exp (-y)) := by
  have h1 : R.Le (R.ofQ L * R.exp y) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le hL) hH) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const L) (.const H)) (e2 := .const (L * H)) fun _ => Q.eqv_refl _)) (R.ofQ_le hLH))
  have h2 := R.mul_le_mul_left' (R.exp_nonneg (-y)) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv (RE.eqv [R.exp (-y)]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2)))
  exact R.eqv_trans (R.eqv_trans (RE.eqv [] (e1 := .const L) (e2 := .mul (.const L) (.const 1)) fun v => by qr2)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_inv y)))) (RE.eqv [R.exp (-y), R.exp y]
      (e1 := .mul (.const L) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.const L) (.var 1))) fun v => by qr2)

/-- **`e^{−y} ≤ U`** when `L₀ ≤ e^y` and `1 ≤ U·L₀`. -/
theorem exp_neg_hi {y : R} {L0 U : Q} (hL : R.Le (R.ofQ L0) (R.exp y)) (hUL : Q.Le 1 (U * L0)) (hU : Q.Le 0 U) :
    R.Le (R.exp (-y)) (R.ofQ U) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ U * R.exp y) :=
    R.le_trans (R.ofQ_le hUL) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (U * L0))
      (e2 := .mul (.const U) (.const L0)) fun _ => Q.eqv_refl _)) (R.mul_le_mul_left' (R.ofQ_le hU) hL))
  have h2 := R.mul_le_mul_left' (R.exp_nonneg (-y)) h1
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-y)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qr2)) (R.le_trans h2 (R.le_of_eqv ?_))
  exact R.eqv_trans (RE.eqv [R.exp (-y), R.exp y] (e1 := .mul (.var 0) (.mul (.const U) (.var 1)))
    (e2 := .mul (.const U) (.mul (.var 0) (.var 1))) fun v => by qr2)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (exp_inv y)) (RE.eqv [] (e1 := .mul (.const U) (.const 1))
      (e2 := .const U) fun v => by qr2))

/-! ## Single-pass versions (linear cost in the kernel) -/

/-- One step: the next rounded term and the rounded running sum. -/
def stepLoF (P : Nat) (x : Q) (k : Nat) (p : Q × Q) : Q × Q :=
  (fun t => (t, rdn P (p.2 + t))) (rdn P (p.1 * x * invSucc k))
def stepHiF (P : Nat) (x : Q) (k : Nat) (p : Q × Q) : Q × Q :=
  (fun t => (t, rup P (p.2 + t))) (rup P (p.1 * x * invSucc k))

/-- `(term_k, Σ_{j≤k} term_j)`, rounded down. -/
def stepLo (P : Nat) (x : Q) : Nat → Q × Q
  | 0 => (1, 1)
  | k + 1 => stepLoF P x k (stepLo P x k)
/-- The same, rounded up. -/
def stepHi (P : Nat) (x : Q) : Nat → Q × Q
  | 0 => (1, 1)
  | k + 1 => stepHiF P x k (stepHi P x k)

theorem stepLo_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ k,
    Q.Le 0 (stepLo P x k).1 ∧ Q.Le (stepLo P x k).1 (tm x k) ∧ Q.Le (stepLo P x k).2 (tay x k)
  | 0 => ⟨one_nonneg, Q.le_refl _, Q.le_refl _⟩
  | k + 1 => by
    obtain ⟨h0, h1, h2⟩ := stepLo_spec P hx k
    have hc := invSucc_nonneg k
    have ht0 := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hx) hc)
    have ht1 := Q.le_trans (rdn_le P _) (mul3_leQ h0 h1 hx hc)
    refine ⟨ht0, ht1, ?_⟩
    show Q.Le (rdn P ((stepLo P x k).2 + rdn P ((stepLo P x k).1 * x * invSucc k))) (tay x k + tm x (k + 1))
    exact Q.le_trans (rdn_le P _) (Q.add_le_add h2 ht1)

theorem stepHi_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ k,
    Q.Le (tm x k) (stepHi P x k).1 ∧ Q.Le (tay x k) (stepHi P x k).2
  | 0 => ⟨Q.le_refl _, Q.le_refl _⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := stepHi_spec P hx k
    have ht1 := Q.le_trans (mul3_leQ (tm_nonneg' hx k) h1 hx (invSucc_nonneg k)) (rup_ge P _)
    refine ⟨ht1, ?_⟩
    show Q.Le (tay x k + tm x (k + 1)) (rup P ((stepHi P x k).2 + rup P ((stepHi P x k).1 * x * invSucc k)))
    exact Q.le_trans (Q.add_le_add h2 ht1) (rup_ge P _)

/-- **`e^x ≥ Σlo − M^K/K!`**, single pass. -/
theorem exp_lo_step {x : Q} (hx : Q.Le 0 x) (P : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) :
    R.Le (R.ofQ ((stepLo P x K).2 + -(tm (mq (R.bound (R.ofQ x))) K))) (R.exp (R.ofQ x)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (stepLo_spec P hx K).2.2 (Q.le_refl _))) (R.exp_ofQ_ge x hK)

/-- **`e^x ≤ Σhi + M^K/K!`**, single pass. -/
theorem exp_hi_step {x : Q} (hx : Q.Le 0 x) (P : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) :
    R.Le (R.exp (R.ofQ x)) (R.ofQ ((stepHi P x K).2 + tm (mq (R.bound (R.ofQ x))) K)) :=
  R.le_trans (R.exp_ofQ_le x hK) (R.ofQ_le (Q.add_le_add (stepHi_spec P hx K).2 (Q.le_refl _)))

end Cx

end TDLean.Constructive
