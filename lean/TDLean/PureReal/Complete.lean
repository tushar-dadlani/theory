/-
  TDLean.PureReal.Complete -- **R5: limits with no axioms at all** (the port of
  `TDLean.Constructive.Complete`).

  * `R.Near k x y`: `x` and `y` within `1/(k+1)`;
  * `CauchySeq`: a sequence of reals with its modulus of convergence, both as data;
  * **`CauchySeq.lim`**: the limit, as a diagonal (no choice of a limit is needed);
  * **`lim_spec`**: `xᵢ` is within `1/(k+1)` of the limit for `i ≥ μ k`.

  Guards: `TDLean/Audit/PureRealWave5.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.RAlg

namespace TDLean.PureReal

open Q (invSucc)

/-- The three error terms of a limit at a common index `r`. -/
theorem Q.lim_bound (m n r : Nat) :
    Q.Le ((invSucc (2 * m + 1) + invSucc r) +
        ((invSucc (2 * m + 1) + invSucc (2 * n + 1) + (invSucc r + invSucc r)) +
          (invSucc r + invSucc (2 * n + 1))))
      ((invSucc m + invSucc n) + Q.frac 6 r) :=
  Q.le_of_eqv_of_le (show Q.Eqv ((invSucc m + invSucc n) + Q.frac 4 r) _ by pring)
    (Q.add_le_add (Q.le_refl _) (Q.frac_le_frac (Z.ofNat_le (by decide : 4 ≤ 6)) r))

theorem Q.lim_spec_bound (k n r : Nat) :
    Q.Le ((invSucc n + invSucc r) +
        ((invSucc k + invSucc (2 * n + 1) + (invSucc r + invSucc r)) +
          (invSucc r + invSucc (2 * n + 1))))
      ((invSucc k + (invSucc n + invSucc n)) + Q.frac 6 r) :=
  Q.le_of_eqv_of_le (show Q.Eqv ((invSucc k + (invSucc n + invSucc n)) + Q.frac 4 r) _ by pring)
    (Q.add_le_add (Q.le_refl _) (Q.frac_le_frac (Z.ofNat_le (by decide : 4 ≤ 6)) r))

/-- `x` and `y` are within `1/(k+1)`. -/
def R.Near (k : Nat) (x y : R) : Prop :=
  ∀ n, Q.Le (Q.abs (x.seq n - y.seq n)) (invSucc k + (invSucc n + invSucc n))

/-- **A Cauchy sequence of reals**, with its modulus of convergence, both as data. -/
structure CauchySeq where
  xs : Nat → R
  μ : Nat → Nat
  cauchy : ∀ k i j, μ k ≤ i → μ k ≤ j → R.Near k (xs i) (xs j)

namespace CauchySeq

/-- **The limit**, as a diagonal. -/
def lim (s : CauchySeq) : R where
  seq n := (s.xs (s.μ (2 * n + 1))).seq (2 * n + 1)
  reg m n := Q.le_of_forall_le_add_frac fun r => by
    have mid : Q.Le (Q.abs ((s.xs (s.μ (2 * m + 1))).seq r - (s.xs (s.μ (2 * n + 1))).seq r))
        (invSucc (2 * m + 1) + invSucc (2 * n + 1) + (invSucc r + invSucc r)) := by
      cases Nat.decLe (s.μ (2 * m + 1)) (s.μ (2 * n + 1)) with
      | isTrue h =>
        exact Q.le_trans (s.cauchy (2 * m + 1) _ _ (Nat.le_refl _) h r)
          (Q.add_le_add (Q.le_add_of_nonneg_right (Q.invSucc_nonneg _)) (Q.le_refl _))
      | isFalse h =>
        exact Q.le_trans
          (s.cauchy (2 * n + 1) _ _ (Nat.le_of_lt (Nat.lt_of_not_le h)) (Nat.le_refl _) r)
          (Q.add_le_add (Q.le_add_of_nonneg_left (Q.invSucc_nonneg _)) (Q.le_refl _))
    have h1 := (s.xs (s.μ (2 * m + 1))).reg (2 * m + 1) r
    have h3 := (s.xs (s.μ (2 * n + 1))).reg r (2 * n + 1)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3 ((s.xs (s.μ (2 * m + 1))).seq (2 * m + 1))
        ((s.xs (s.μ (2 * m + 1))).seq r) ((s.xs (s.μ (2 * n + 1))).seq r)
        ((s.xs (s.μ (2 * n + 1))).seq (2 * n + 1)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact Q.le_trans (Q.le_trans tri (Q.add_le_add h1 (Q.add_le_add mid h3))) (Q.lim_bound m n r)

/-- **The limit is the limit**: every `xᵢ` with `i ≥ μ k` is within `1/(k+1)` of `lim s`. -/
theorem lim_spec (s : CauchySeq) (k i : Nat) (hi : s.μ k ≤ i) : R.Near k (s.xs i) s.lim := fun n =>
  Q.le_of_forall_le_add_frac fun r => by
    have mid : Q.Le (Q.abs ((s.xs i).seq r - (s.xs (s.μ (2 * n + 1))).seq r))
        (invSucc k + invSucc (2 * n + 1) + (invSucc r + invSucc r)) := by
      cases Nat.decLe (s.μ k) (s.μ (2 * n + 1)) with
      | isTrue h =>
        exact Q.le_trans (s.cauchy k _ _ hi h r)
          (Q.add_le_add (Q.le_add_of_nonneg_right (Q.invSucc_nonneg _)) (Q.le_refl _))
      | isFalse h =>
        exact Q.le_trans
          (s.cauchy (2 * n + 1) _ _ (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_le h)) hi)
            (Nat.le_refl _) r)
          (Q.add_le_add (Q.le_add_of_nonneg_left (Q.invSucc_nonneg _)) (Q.le_refl _))
    have h1 := (s.xs i).reg n r
    have h3 := (s.xs (s.μ (2 * n + 1))).reg r (2 * n + 1)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3 ((s.xs i).seq n) ((s.xs i).seq r)
        ((s.xs (s.μ (2 * n + 1))).seq r) ((s.xs (s.μ (2 * n + 1))).seq (2 * n + 1)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact Q.le_trans (Q.le_trans tri (Q.add_le_add h1 (Q.add_le_add mid h3))) (Q.lim_spec_bound k n r)

end CauchySeq

end TDLean.PureReal
