/-
  TDLean.PureReal.CExpFix -- **H110: a fixed-point evaluator for `exp`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxExpFix` the RH chain uses): Taylor terms and sums rounded down or up to the denominator `2^P`
  (`C.rdn`, `C.rup`; `C.tmLo`, `C.tayLo`, the single-pass `C.stepLo`, `C.stepHi`) bracket the exact Taylor sums, so with
  the enclosure `R.exp_ofQ_ge`/`le` they give certified bounds `C.exp_lo_pos`, `C.exp_lo_step`, `C.exp_hi_step` of `e^x`
  for rational `x ≥ 0`, and `e^{−y}` from bounds of `e^y` (`C.exp_neg_lo`, `C.exp_neg_hi`).
  Changed from the original: the tower's rationals are never reduced, and the core lemmas on `Nat.div` depend on
  `propext`; so the rounding is **checked**: `C.rdnC`, `C.rupC` divide naturals (fast in the kernel), and `C.rdn`,
  `C.rup` keep the result only when the needed comparison with `q` is decided true (`q` itself otherwise). The fixed
  denominator `2^P` keeps the certificate arithmetic small, as the reduction `Q.normC` does in ZCertN. `fdiv`,
  `fdiv_eq` (Int floor division) are not needed.

  Guards: `TDLean/Audit/PureRealWave150.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPiCert

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Rounding to `k/2^P`, checked -/

theorem pow2_pos (P : Nat) : Z.Lt 0 (Z.ofNat (2 ^ P)) := one_le_pow' (Nat.le_add_left 1 1) P

/-- The candidate `⌊q·2^P⌋/2^P` (naturals divided, the sign split off). -/
def rdnC (P : Nat) (q : Q) : Q :=
  ⟨if q.num.n ≤ q.num.p then ⟨(Z.absN q.num * 2 ^ P) / Z.absN q.den, 0⟩
    else ⟨0, (Z.absN q.num * 2 ^ P + Z.absN q.den - 1) / Z.absN q.den⟩, Z.ofNat (2 ^ P), pow2_pos P⟩

/-- The candidate `⌈q·2^P⌉/2^P`. -/
def rupC (P : Nat) (q : Q) : Q :=
  ⟨if q.num.n ≤ q.num.p then ⟨(Z.absN q.num * 2 ^ P + Z.absN q.den - 1) / Z.absN q.den, 0⟩
    else ⟨0, (Z.absN q.num * 2 ^ P) / Z.absN q.den⟩, Z.ofNat (2 ^ P), pow2_pos P⟩

/-- **Round down**, checked (irreducible for the elaborator: unfolding its decided `if` on symbolic arguments
does not terminate in reasonable time; the kernel still evaluates it). -/
@[irreducible] def rdn (P : Nat) (q : Q) : Q :=
  if Q.Le (rdnC P q) q ∧ (Q.Le 0 q → Q.Le 0 (rdnC P q)) then rdnC P q else q

/-- **Round up**, checked. -/
@[irreducible] def rup (P : Nat) (q : Q) : Q := if Q.Le q (rupC P q) then rupC P q else q

theorem rdn_spec (P : Nat) (q : Q) : Q.Le (rdn P q) q ∧ (Q.Le 0 q → Q.Le 0 (rdn P q)) :=
  if h : Q.Le (rdnC P q) q ∧ (Q.Le 0 q → Q.Le 0 (rdnC P q)) then by
    unfold rdn; rw [if_pos h]; exact h
  else by
    unfold rdn; rw [if_neg h]; exact ⟨Q.le_refl _, id⟩

theorem rdn_le (P : Nat) (q : Q) : Q.Le (rdn P q) q := (rdn_spec P q).1

theorem rdn_nonneg (P : Nat) {q : Q} (hq : Q.Le 0 q) : Q.Le 0 (rdn P q) := (rdn_spec P q).2 hq

theorem rup_ge (P : Nat) (q : Q) : Q.Le q (rup P q) :=
  if h : Q.Le q (rupC P q) then by
    unfold rup; rw [if_pos h]; exact h
  else by
    unfold rup; rw [if_neg h]; exact Q.le_refl _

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

theorem mul3_leQ {a b x c : Q} (_h0 : Q.Le 0 a) (hab : Q.Le a b) (hx : Q.Le 0 x) (hc : Q.Le 0 c) :
    Q.Le (a * x * c) (b * x * c) :=
  Q.mul_le_mul (Q.mul_nonneg _h0 hx) (Q.mul_le_mul _h0 hab hx (Q.le_refl _)) hc (Q.le_refl _)

theorem tmLo_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ k, Q.Le 0 (tmLo P x k) ∧ Q.Le (tmLo P x k) (tm x k)
  | 0 => ⟨Q.one_nonneg, Q.le_refl _⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := tmLo_spec P hx k
    have hc := Q.invSucc_nonneg k
    exact ⟨rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hx) hc),
      Q.le_trans (rdn_le P _) (mul3_leQ h0 h1 hx hc)⟩

theorem tm_nonneg' {x : Q} (hx : Q.Le 0 x) : ∀ k, Q.Le 0 (tm x k)
  | 0 => Q.one_nonneg
  | k + 1 => Q.mul_nonneg (Q.mul_nonneg (tm_nonneg' hx k) hx) (Q.invSucc_nonneg k)

theorem tmHi_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ k, Q.Le (tm x k) (tmHi P x k)
  | 0 => Q.le_refl _
  | k + 1 => Q.le_trans (mul3_leQ (tm_nonneg' hx k) (tmHi_spec P hx k) hx (Q.invSucc_nonneg k)) (rup_ge P _)

theorem tayLo_le (P : Nat) {x : Q} (hx : Q.Le 0 x) : ∀ K, Q.Le (tayLo P x K) (tay x K)
  | 0 => Q.le_refl _
  | K + 1 => Q.le_trans (rdn_le P _) (Q.add_le_add (tayLo_le P hx K) (tmLo_spec P hx (K + 1)).2)

/-! ## Enclosures of `exp` -/

/-- **`e^x ≥ tayLo − M^K/K!`** for `x ≥ 0`. -/
theorem exp_lo_pos {x : Q} (hx : Q.Le 0 x) (P : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) :
    R.Le (R.ofQ (tayLo P x K + -(tm (qn (R.bound (R.ofQ x))) K))) (R.exp (R.ofQ x)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (tayLo_le P hx K) (Q.le_refl _))) (R.exp_ofQ_ge x hK)

theorem exp_inv (y : R) : R.Eqv (R.exp (-y) * R.exp y) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [y]
    (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (-v 0 + v 0) 0
      generalize v 0 = a; pring)) R.exp_zero)

theorem efix_alg1 (L x y : Q) : Q.Eqv (L * (x * y)) (x * (L * y)) := by pring

/-- **`e^{−y} ≥ L`** when `e^y ≤ H` and `L·H ≤ 1`, `L ≥ 0`. -/
theorem exp_neg_lo {y : R} {H L : Q} (hH : R.Le (R.exp y) (R.ofQ H)) (hLH : Q.Le (L * H) 1) (hL : Q.Le 0 L) :
    R.Le (R.ofQ L) (R.exp (-y)) := by
  have h1 : R.Le (R.ofQ L * R.exp y) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le hL) hH) (R.le_trans (R.le_of_eqv (R.ofQ_mulE L H)) (R.ofQ_le hLH))
  have h2 := R.mul_le_mul_left (R.exp_nonneg (-y)) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv (RE.eqv [R.exp (-y)]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * 1) (v 0)
      generalize v 0 = a; pring)))
  exact R.eqv_trans (R.eqv_trans (RE.eqv [] (e1 := .const L) (e2 := .mul (.const L) (.const 1)) fun _ =>
      show Q.Eqv L (L * 1) by pring)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_inv y)))) (RE.eqv [R.exp (-y), R.exp y]
      (e1 := .mul (.const L) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.const L) (.var 1))) fun v =>
        efix_alg1 L (v 0) (v 1))

/-- **`e^{−y} ≤ U`** when `L₀ ≤ e^y` and `1 ≤ U·L₀`. -/
theorem exp_neg_hi {y : R} {L0 U : Q} (hL : R.Le (R.ofQ L0) (R.exp y)) (hUL : Q.Le 1 (U * L0)) (hU : Q.Le 0 U) :
    R.Le (R.exp (-y)) (R.ofQ U) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ U * R.exp y) :=
    R.le_trans (R.ofQ_le hUL) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE U L0))) (R.mul_le_mul_left (R.ofQ_le hU) hL))
  have h2 := R.mul_le_mul_left (R.exp_nonneg (-y)) h1
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-y)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = a; pring)) (R.le_trans h2 (R.le_of_eqv ?_))
  exact R.eqv_trans (RE.eqv [R.exp (-y), R.exp y] (e1 := .mul (.var 0) (.mul (.const U) (.var 1)))
    (e2 := .mul (.const U) (.mul (.var 0) (.var 1))) fun v => Q.eqv_symm' (efix_alg1 U (v 0) (v 1)))
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (exp_inv y)) (RE.eqv [] (e1 := .mul (.const U) (.const 1))
      (e2 := .const U) fun _ => show Q.Eqv (U * 1) U by pring))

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

theorem stepLo_succ (P : Nat) (x : Q) (k : Nat) :
    stepLo P x (k + 1) = (rdn P ((stepLo P x k).1 * x * invSucc k),
      rdn P ((stepLo P x k).2 + rdn P ((stepLo P x k).1 * x * invSucc k))) := rfl

theorem stepHi_succ (P : Nat) (x : Q) (k : Nat) :
    stepHi P x (k + 1) = (rup P ((stepHi P x k).1 * x * invSucc k),
      rup P ((stepHi P x k).2 + rup P ((stepHi P x k).1 * x * invSucc k))) := rfl

theorem tay_succ (x : Q) (k : Nat) : tay x (k + 1) = tay x k + tm x (k + 1) := rfl

theorem tm_succ (x : Q) (k : Nat) : tm x (k + 1) = tm x k * x * invSucc k := rfl

theorem stepLo_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) (k : Nat) :
    Q.Le 0 (stepLo P x k).1 ∧ Q.Le (stepLo P x k).1 (tm x k) ∧ Q.Le (stepLo P x k).2 (tay x k) := by
  induction k with
  | zero => exact ⟨Q.one_nonneg, Q.le_refl _, Q.le_refl _⟩
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hc := Q.invSucc_nonneg k
    have ht0 : Q.Le 0 (rdn P ((stepLo P x k).1 * x * invSucc k)) := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hx) hc)
    have ht1 : Q.Le (rdn P ((stepLo P x k).1 * x * invSucc k)) (tm x (k + 1)) := by
      rw [tm_succ]; exact Q.le_trans (rdn_le P ((stepLo P x k).1 * x * invSucc k)) (mul3_leQ h0 h1 hx hc)
    have h3 : Q.Le (rdn P ((stepLo P x k).2 + rdn P ((stepLo P x k).1 * x * invSucc k))) (tay x k + tm x (k + 1)) :=
      Q.le_trans (rdn_le P ((stepLo P x k).2 + rdn P ((stepLo P x k).1 * x * invSucc k))) (Q.add_le_add h2 ht1)
    rw [stepLo_succ, tay_succ]
    exact ⟨ht0, ht1, h3⟩

theorem stepHi_spec (P : Nat) {x : Q} (hx : Q.Le 0 x) (k : Nat) :
    Q.Le (tm x k) (stepHi P x k).1 ∧ Q.Le (tay x k) (stepHi P x k).2 := by
  induction k with
  | zero => exact ⟨Q.le_refl _, Q.le_refl _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have ht1 : Q.Le (tm x (k + 1)) (rup P ((stepHi P x k).1 * x * invSucc k)) := by
      rw [tm_succ]; exact Q.le_trans (mul3_leQ (tm_nonneg' hx k) h1 hx (Q.invSucc_nonneg k))
        (rup_ge P ((stepHi P x k).1 * x * invSucc k))
    have h3 : Q.Le (tay x k + tm x (k + 1)) (rup P ((stepHi P x k).2 + rup P ((stepHi P x k).1 * x * invSucc k))) :=
      Q.le_trans (Q.add_le_add h2 ht1) (rup_ge P ((stepHi P x k).2 + rup P ((stepHi P x k).1 * x * invSucc k)))
    rw [stepHi_succ, tay_succ]
    exact ⟨ht1, h3⟩

/-- **`e^x ≥ Σlo − M^K/K!`**, single pass. -/
theorem exp_lo_step {x : Q} (hx : Q.Le 0 x) (P : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) :
    R.Le (R.ofQ ((stepLo P x K).2 + -(tm (qn (R.bound (R.ofQ x))) K))) (R.exp (R.ofQ x)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (stepLo_spec P hx K).2.2 (Q.le_refl _))) (R.exp_ofQ_ge x hK)

/-- **`e^x ≤ Σhi + M^K/K!`**, single pass. -/
theorem exp_hi_step {x : Q} (hx : Q.Le 0 x) (P : Nat) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) :
    R.Le (R.exp (R.ofQ x)) (R.ofQ ((stepHi P x K).2 + tm (qn (R.bound (R.ofQ x))) K)) :=
  R.le_trans (R.exp_ofQ_le x hK) (R.ofQ_le (Q.add_le_add (stepHi_spec P hx K).2 (Q.le_refl _)))

/-- A smoke test of the rounding in the kernel: `e^1 ≥ 2.718` from 30 rounded terms at `2^{-40}`. -/
theorem exp1_check : Q.Le (Q.frac (Z.ofNat 2718) 999) ((stepLo 40 1 30).2 + -(tm (qn 3) 30)) := by decide +kernel

end C

end TDLean.PureReal
