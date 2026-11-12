/-
  TDLean.PureReal.LogBits -- **L2: the binary logarithm from bit lengths, and every additive monotone
  functional on the factor lattice computed by it, with no axioms at all.**

  The only input is the order of the positive integers and their powers; no exponential series is used to
  *define* the number.

  * **`NLog.blen n`**, the floor of `log₂ n`, found by bounded search: `2^(blen n) ≤ n < 2^(blen n + 1)` for
    `n ≥ 1` (`NLog.blen_spec`);
  * the comparison of two bit lengths of powers (`NLog.blen_cross`): with `a_k = blen (n^(k+1))`,
    `a_j · (k+1) ≤ (a_k + 1) · (j+1)`, because `2^(a_j (k+1)) ≤ n^((j+1)(k+1)) < 2^((a_k+1)(j+1))`;
  * **`R.log2 n`**, the real number with rational approximations `a_k/(k+1)`. The comparison says
    `a_j/(j+1) ≤ a_k/(k+1) + 1/(k+1)` for all `j`, `k`, so the sequence is regular, every term is a lower
    bound (`R.log2_seq_le`), and every term plus `1/(k+1)` is an upper bound (`R.log2_le_seq`);
  * **the theorem** (`LogLike.log2_mul`): for every additive monotone `L` on factor graphs (`LogLike L`,
    module L1) and every `n ≥ 1`, `L(n) = log₂ n · L(2)`. The cuts `a_k · L(2) ≤ (k+1) · L(n) ≤ (a_k+1) · L(2)`
    are the images under `L` of `2^(a_k) ≤ n^(k+1) < 2^(a_k+1)`, and the Archimedean property closes the gap.
    So such an `L` is determined on the integers by the single number `L(2)`, and its values there are
    computed by counting bits;
  * for the log-height `ℓ` of C8: `log n = log₂ n · log 2` (`Chi.ell_log2`), and `log₂ 2 = 1` (`R.log2_two`).

  (Below `vmul`, `vone`, `vofNat`, `VEqv` are `TDLean.Factor.Pure.mul`, `.one`, `.ofNat`, `.Eqv`.)

  Scope: these are statements about functionals on the factor lattice (the positive integers under
  multiplication and their order). Nothing here concerns `ζ`.
-/
import TDLean.PureReal.LogOrder

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)
open TDLean.Factor.Pure (Vec eval evalFrom)
open TDLean.Factor.Pure renaming mul → vmul, one → vone, ofNat → vofNat, Eqv → VEqv

/-! ### Bit lengths of powers -/

namespace NLog

/-- The bit length minus one: the floor of `log₂ n` (and `0` at `n = 0`), by bounded search. -/
def blen (n : Nat) : Nat := flog 2 n

/-- `2^(blen n) ≤ n < 2^(blen n + 1)` for `n ≥ 1`. -/
theorem blen_spec {n : Nat} (hn : 0 < n) : 2 ^ blen n ≤ n ∧ n < 2 ^ (blen n + 1) :=
  flog_spec (Nat.le_refl 2) hn

theorem blen_zero_pow (j : Nat) : blen (0 ^ (j + 1)) = 0 := rfl

/-- `(a^j)^k = a^(j k)`. -/
theorem pow_pow (a j : Nat) : ∀ k, (a ^ j) ^ k = a ^ (j * k)
  | 0 => rfl
  | k + 1 => by
    show (a ^ j) ^ k * a ^ j = a ^ (j * k + j)
    rw [pow_pow a j k, TDLean.Factor.Pure.pow_add' a (j * k) j]

/-- Positive powers are strictly increasing in the base. -/
theorem pow_lt_pow_left {a b : Nat} (h : a < b) (k : Nat) : a ^ (k + 1) < b ^ (k + 1) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt h) k))
    (TDLean.Factor.Pure.mul_lt_mul_left' (TDLean.Factor.Pure.pow_pos' (Nat.lt_of_le_of_lt (Nat.zero_le a) h) k) h)

/-- From `2^a ≤ n^J` and `n^K < 2^(b+1)` with `J ≥ 1`: `a K < (b+1) J`. -/
theorem cross {n a b K : Nat} : ∀ {J : Nat}, 2 ^ a ≤ n ^ J → n ^ K < 2 ^ (b + 1) → 0 < J → a * K < (b + 1) * J
  | 0, _, _, hJ => absurd hJ (Nat.lt_irrefl 0)
  | J + 1, ha, hb, _ =>
    match Nat.lt_or_ge (a * K) ((b + 1) * (J + 1)) with
    | Or.inl h => h
    | Or.inr h => by
      have h1 : 2 ^ ((b + 1) * (J + 1)) ≤ 2 ^ (a * K) := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) h
      have h3 : (2 ^ a) ^ K ≤ (n ^ (J + 1)) ^ K := Nat.pow_le_pow_left ha K
      have h6 : (n ^ K) ^ (J + 1) < (2 ^ (b + 1)) ^ (J + 1) := pow_lt_pow_left hb J
      have h3' : 2 ^ (a * K) ≤ n ^ (K * (J + 1)) := by
        rw [Nat.mul_comm K (J + 1), ← pow_pow 2 a K, ← pow_pow n (J + 1) K]; exact h3
      have h6' : n ^ (K * (J + 1)) < 2 ^ ((b + 1) * (J + 1)) := by
        rw [← pow_pow n K (J + 1), ← pow_pow 2 (b + 1) (J + 1)]; exact h6
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 h3') h6') (Nat.lt_irrefl _)

/-- **Bit lengths of two powers of the same number**: `blen (n^(j+1)) · (k+1) ≤ (blen (n^(k+1)) + 1) · (j+1)`. -/
theorem blen_cross : ∀ n j k : Nat, blen (n ^ (j + 1)) * (k + 1) ≤ (blen (n ^ (k + 1)) + 1) * (j + 1)
  | 0, j, k => by rw [blen_zero_pow j, Nat.zero_mul]; exact Nat.zero_le _
  | n + 1, j, k =>
    Nat.le_of_lt (cross (blen_spec (TDLean.Factor.Pure.pow_pos' (Nat.succ_pos n) (j + 1))).1
      (blen_spec (TDLean.Factor.Pure.pow_pos' (Nat.succ_pos n) (k + 1))).2 (Nat.succ_pos j))

/-- The rational form of the comparison: `A/(j+1) ≤ B/(k+1) + 1/(k+1)`. -/
theorem seq_step {A B : Nat} (j k : Nat) (h : A * (k + 1) ≤ (B + 1) * (j + 1)) :
    Q.Le (qn A * invSucc j) (qn B * invSucc k + invSucc k) := by
  have h1 : Q.Le (qn (A * (k + 1))) (qn ((B + 1) * (j + 1))) := Q.ofZ_le (Z.ofNat_le h)
  have h0 : Q.Le 0 (invSucc j * invSucc k) := Q.mul_nonneg (Q.invSucc_nonneg j) (Q.invSucc_nonneg k)
  have h2 := Q.mul_le_mul (Q.ofNat_nonneg (A * (k + 1))) h1 h0 (Q.le_refl _)
  exact Q.le_of_le_of_eqv
    (Q.le_of_eqv_of_le (show Q.Eqv (qn (A * (k + 1)) * (invSucc j * invSucc k)) (qn A * invSucc j) by pring) h2)
    (show Q.Eqv (qn ((B + 1) * (j + 1)) * (invSucc j * invSucc k)) (qn B * invSucc k + invSucc k) by pring)

end NLog

/-! ### The binary logarithm as a real number -/

/-- **`log₂ n`** as a regular sequence of rationals: the `k`-th term is `blen (n^(k+1)) / (k+1)`, the bit
length of a power divided by the exponent. (At `n = 0` this is `0`.) -/
def R.log2 (n : Nat) : R where
  seq k := qn (NLog.blen (n ^ (k + 1))) * invSucc k
  reg j k := Q.abs_sub_le_of
    (Q.le_trans (NLog.seq_step j k (NLog.blen_cross n j k))
      (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_left (Q.invSucc_nonneg j))))
    (Q.le_trans (NLog.seq_step k j (NLog.blen_cross n k j))
      (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg k))))

/-- Every term of the sequence is a lower bound: `blen (n^(k+1)) / (k+1) ≤ log₂ n`. -/
theorem R.log2_seq_le (n k : Nat) : R.Le (R.ofQ (qn (NLog.blen (n ^ (k + 1))) * invSucc k)) (R.log2 n) := fun m =>
  Q.le_trans (NLog.seq_step k m (NLog.blen_cross n k m))
    (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_left (Q.invSucc_nonneg m)))

/-- Every term plus `1/(k+1)` is an upper bound: `log₂ n ≤ (blen (n^(k+1)) + 1) / (k+1)`. -/
theorem R.log2_le_seq (n k : Nat) :
    R.Le (R.log2 n) (R.ofQ (qn (NLog.blen (n ^ (k + 1))) * invSucc k + invSucc k)) := fun m =>
  Q.le_trans (NLog.seq_step m k (NLog.blen_cross n m k))
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m)))

/-! ### Every additive monotone functional is `log₂ n · L(2)` on the integers -/

namespace LogLike

/-- The upper cut, scaled: from `a/(k+1) ≤ λ` and `(k+1) x ≤ (a+1) t`: `(k+1) x ≤ (k+1) (λ t) + t`. -/
theorem log2_upper_aux {x t lam : R} {a k : Nat} (ht : R.Le (R.ofQ 0) t)
    (hd : R.Le (R.ofQ (qn a * invSucc k)) lam)
    (hc : R.Le (R.ofQ (qn (k + 1)) * x) (R.ofQ (qn (a + 1)) * t)) :
    R.Le (R.ofQ (qn (k + 1)) * x) (R.ofQ (qn (k + 1)) * (lam * t) + t) := by
  have m2 := R.mul_le_mul_ofQ (Q.ofNat_nonneg (k + 1)) (R.mul_le_mul_left ht hd)
  have e1 : R.Eqv (R.ofQ (qn (a + 1)) * t) (R.ofQ (qn (k + 1)) * (t * R.ofQ (qn a * invSucc k)) + t) :=
    RE.eqv [t] (e1 := .mul (.const (qn (a + 1))) (.var 0))
      (e2 := .add (.mul (.const (qn (k + 1))) (.mul (.var 0) (.const (qn a * invSucc k)))) (.var 0))
      fun v => show Q.Eqv (qn (a + 1) * v 0) (qn (k + 1) * (v 0 * (qn a * invSucc k)) + v 0) by pring
  have e2 : R.Eqv (R.ofQ (qn (k + 1)) * (t * lam) + t) (R.ofQ (qn (k + 1)) * (lam * t) + t) :=
    RE.eqv [t, lam] (e1 := .add (.mul (.const (qn (k + 1))) (.mul (.var 0) (.var 1))) (.var 0))
      (e2 := .add (.mul (.const (qn (k + 1))) (.mul (.var 1) (.var 0))) (.var 0))
      fun v => show Q.Eqv (qn (k + 1) * (v 0 * v 1) + v 0) (qn (k + 1) * (v 1 * v 0) + v 0) by pring
  exact R.le_trans hc
    (R.le_of_le_of_eqv (R.le_of_eqv_of_le e1 (R.add_le_add m2 (R.le_refl t))) e2)

/-- The lower cut, scaled: from `λ ≤ (a+1)/(k+1)` and `a t ≤ (k+1) x`: `(k+1) (λ t) ≤ (k+1) x + t`. -/
theorem log2_lower_aux {x t lam : R} {a k : Nat} (ht : R.Le (R.ofQ 0) t)
    (hu : R.Le lam (R.ofQ (qn a * invSucc k + invSucc k)))
    (hc : R.Le (R.ofQ (qn a) * t) (R.ofQ (qn (k + 1)) * x)) :
    R.Le (R.ofQ (qn (k + 1)) * (lam * t)) (R.ofQ (qn (k + 1)) * x + t) := by
  have m2 := R.mul_le_mul_ofQ (Q.ofNat_nonneg (k + 1)) (R.mul_le_mul_left ht hu)
  have e1 : R.Eqv (R.ofQ (qn (k + 1)) * (lam * t)) (R.ofQ (qn (k + 1)) * (t * lam)) :=
    RE.eqv [t, lam] (e1 := .mul (.const (qn (k + 1))) (.mul (.var 1) (.var 0)))
      (e2 := .mul (.const (qn (k + 1))) (.mul (.var 0) (.var 1)))
      fun v => show Q.Eqv (qn (k + 1) * (v 1 * v 0)) (qn (k + 1) * (v 0 * v 1)) by pring
  have e2 : R.Eqv (R.ofQ (qn (k + 1)) * (t * R.ofQ (qn a * invSucc k + invSucc k))) (R.ofQ (qn a) * t + t) :=
    RE.eqv [t] (e1 := .mul (.const (qn (k + 1))) (.mul (.var 0) (.const (qn a * invSucc k + invSucc k))))
      (e2 := .add (.mul (.const (qn a)) (.var 0)) (.var 0))
      fun v => show Q.Eqv (qn (k + 1) * (v 0 * (qn a * invSucc k + invSucc k))) (qn a * v 0 + v 0) by pring
  exact R.le_of_eqv_of_le e1
    (R.le_trans (R.le_of_le_of_eqv m2 e2) (R.add_le_add hc (R.le_refl t)))

/-- The theorem for any graphs `v`, `w` of `n` and of `2`. -/
theorem log2_mul_aux {L : Vec → R} (hL : LogLike L) {v w : Vec} {n : Nat} (hn : 0 < n) (hv : eval v = n)
    (hw : eval w = 2) : R.Eqv (L v) (R.log2 n * L w) := by
  refine R.le_antisymm (le_of_scaled (Z := L w) fun k => ?_) (le_of_scaled (Z := L w) fun k => ?_)
  · have sp := NLog.blen_spec (TDLean.Factor.Pure.pow_pos' hn (k + 1))
    exact log2_upper_aux (hL.nonneg w) (R.log2_seq_le n k)
      (hL.cut (v := w) (w := v) (by rw [hv, hw]; exact Nat.le_of_lt sp.2))
  · have sp := NLog.blen_spec (TDLean.Factor.Pure.pow_pos' hn (k + 1))
    exact log2_lower_aux (hL.nonneg w) (R.log2_le_seq n k)
      (hL.cut (v := v) (w := w) (by rw [hv, hw]; exact sp.1))

/-- **Every additive monotone functional on the factor lattice is computed by bit lengths**: for `n ≥ 1`,
`L(n) = log₂ n · L(2)`, where `log₂ n` is the limit of `blen (n^k) / k`. -/
theorem log2_mul {L : Vec → R} (hL : LogLike L) {n : Nat} (hn : 0 < n) :
    R.Eqv (L (vofNat n)) (R.log2 n * L (vofNat 2)) :=
  log2_mul_aux hL hn (TDLean.Factor.Pure.eval_ofNat hn) (TDLean.Factor.Pure.eval_ofNat (Nat.zero_lt_succ 1))

/-- `b = λ b` with `b` bounded below gives `λ = 1`. -/
theorem one_of_mul_self {b lam : R} (hb : R.PosBound b) (h : R.Eqv b (lam * b)) : R.Eqv lam (R.ofQ 1) :=
  mul_right_cancel hb (R.eqv_trans (R.eqv_symm h)
    (RE.eqv [b] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by pring))

end LogLike

namespace Chi

/-- **`log n = log₂ n · log 2`** for the log-height of C8: the logarithm of an integer is its bit-length
limit times `log 2`. -/
theorem ell_log2 {n : Nat} (hn : 0 < n) : R.Eqv (ell (vofNat n)) (R.log2 n * ell (vofNat 2)) :=
  LogLike.log2_mul ell_logLike hn

end Chi

/-- `log₂ 2 = 1`. -/
theorem R.log2_two : R.Eqv (R.log2 2) (R.ofQ 1) :=
  LogLike.one_of_mul_self Chi.ell_two_posBound (Chi.ell_log2 (Nat.zero_lt_succ 1))

end TDLean.PureReal
