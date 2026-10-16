/-
  TDLean.Constructive.Complete -- completeness: a Cauchy sequence of reals WITH its modulus has a
  limit, computed as a diagonal, no choice.

  Fourth rung of the constructive ladder. Classically, "a Cauchy sequence has a limit" needs the
  limit to be found; here the sequence comes with its modulus of convergence `μ` as data
  (`k ↦ μ k` such that indices `≥ μ k` are within `1/(k+1)` of each other), and the limit is the
  explicit diagonal

      (lim s)ₙ = (s.xs (μ (2n+1))).seq (2n+1).

  Its regularity is proved through a common index `r` and the Archimedean lemma
  (`Q.le_of_forall_le_add_frac`). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Real

namespace TDLean.Constructive

open Q

/-- `x` and `y` are within `1/(k+1)` (Bishop: `|xₙ − yₙ| ≤ 1/(k+1) + 2/(n+1)` for all `n`). -/
def R.Near (k : Nat) (x y : R) : Prop :=
  ∀ n, Le (abs (x.seq n - y.seq n)) (invSucc k + (invSucc n + invSucc n))

/-- A sequence of reals with a modulus of convergence, both as data. -/
structure CauchySeq where
  xs : Nat → R
  μ : Nat → Nat
  cauchy : ∀ k i j, μ k ≤ i → μ k ≤ j → R.Near k (xs i) (xs j)

namespace CauchySeq

/-- **The limit**, as a diagonal. -/
def lim (s : CauchySeq) : R where
  seq n := (s.xs (s.μ (2 * n + 1))).seq (2 * n + 1)
  reg m n := le_of_forall_le_add_frac fun r => by
    -- `|x_a(p) − x_b(q)| ≤ |x_a(p) − x_a(r)| + |x_a(r) − x_b(r)| + |x_b(r) − x_b(q)|`
    have mid : Le (abs ((s.xs (s.μ (2 * m + 1))).seq r - (s.xs (s.μ (2 * n + 1))).seq r))
        (invSucc (2 * m + 1) + invSucc (2 * n + 1) + (invSucc r + invSucc r)) := by
      cases Nat.decLe (s.μ (2 * m + 1)) (s.μ (2 * n + 1)) with
      | isTrue h =>
        exact Q.le_trans (s.cauchy (2 * m + 1) _ _ (Nat.le_refl _) h r)
          (Q.add_le_add (le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_refl _))
      | isFalse h =>
        exact Q.le_trans
          (s.cauchy (2 * n + 1) _ _ (Nat.le_of_lt (Nat.lt_of_not_le h)) (Nat.le_refl _) r)
          (Q.add_le_add (le_add_of_nonneg_left (invSucc_nonneg _)) (Q.le_refl _))
    have h1 := (s.xs (s.μ (2 * m + 1))).reg (2 * m + 1) r
    have h3 := (s.xs (s.μ (2 * n + 1))).reg r (2 * n + 1)
    have tri := le_of_eqv_of_le
      (Q.eqv_symm (abs_respects (sub_split3 ((s.xs (s.μ (2 * m + 1))).seq (2 * m + 1))
        ((s.xs (s.μ (2 * m + 1))).seq r) ((s.xs (s.μ (2 * n + 1))).seq r)
        ((s.xs (s.μ (2 * n + 1))).seq (2 * n + 1)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact Q.le_trans (Q.le_trans tri (Q.add_le_add h1 (Q.add_le_add mid h3))) (lim_bound m n r)

/-- **The limit is the limit**: every `xᵢ` with `i ≥ μ k` is within `1/(k+1)` of `lim s`. -/
theorem lim_spec (s : CauchySeq) (k i : Nat) (hi : s.μ k ≤ i) : R.Near k (s.xs i) s.lim := fun n =>
  le_of_forall_le_add_frac fun r => by
    -- through `r`: the middle term is bounded by `μ k` or by `μ (2n+1)`, whichever applies
    have mid : Le (abs ((s.xs i).seq r - (s.xs (s.μ (2 * n + 1))).seq r))
        (invSucc k + invSucc (2 * n + 1) + (invSucc r + invSucc r)) := by
      cases Nat.decLe (s.μ k) (s.μ (2 * n + 1)) with
      | isTrue h =>
        exact Q.le_trans (s.cauchy k _ _ hi h r)
          (Q.add_le_add (le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_refl _))
      | isFalse h =>
        exact Q.le_trans
          (s.cauchy (2 * n + 1) _ _ (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_le h)) hi)
            (Nat.le_refl _) r)
          (Q.add_le_add (le_add_of_nonneg_left (invSucc_nonneg _)) (Q.le_refl _))
    have h1 := (s.xs i).reg n r
    have h3 := (s.xs (s.μ (2 * n + 1))).reg r (2 * n + 1)
    have tri := le_of_eqv_of_le
      (Q.eqv_symm (abs_respects (sub_split3 ((s.xs i).seq n) ((s.xs i).seq r)
        ((s.xs (s.μ (2 * n + 1))).seq r) ((s.xs (s.μ (2 * n + 1))).seq (2 * n + 1)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact Q.le_trans (Q.le_trans tri (Q.add_le_add h1 (Q.add_le_add mid h3))) (lim_spec_bound k n r)

end CauchySeq

end TDLean.Constructive
