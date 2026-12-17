/-
  TDLean.Constructive.CxGaussSum -- **W1338: Gauss sums of character tables** (Dirichlet L-function layer, rung L2d).

  UNCONDITIONAL, finite. For a modulus `q = p + 1` and `e_q(n) = e(n/q)` (`Cx.eQ`):
  * `e_q` is `q`-periodic (`Cx.eQ_mod`) and `e(−n/q) = e_q(pn)` (`Cx.eQ_neg`);
  * **`Cx.esum_fiber`**: `Σ_{r<n} v(r) X(σ r) = Σ_{t<q} (Σ_{r<n, σ r = t} v r) X(t)` for integer weights — a finite
    sum regrouped by the fibres of `σ`, for any values `X`;
  * the Gauss sums `G(m) = Σ_{r<q} v(r) e_q(mr)` (`Cx.gaussG`), `τ = G(1)` (`Cx.tauGc`), and **`Cx.gauss_table`**:
    if the integer fibre sums of `r ↦ mr mod q` match `v(m)v(t)` for every `m, t < q` (finitely many decidable
    checks), then `G(m) = v(m mod q) τ` for every `m`. For a real primitive character this is the classical
    `Σ_r χ(r) e(mr/q) = χ(m) τ(χ)`; the hypothesis fails exactly when the table is not separable.
  * Instances by `decide`: the Legendre symbol mod 5 and the character `(2/·)` mod 8 (`Cx.chi5_gauss`,
    `Cx.chi8a_gauss`), and evenness tables (`Cx.chi5_even`, `Cx.chi8a_even`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLchChar
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Regrouping finite sums by fibres -/

theorem ofZ_zero_mul (X : Cx) : Eqv (ofZ 0 * X) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_symm ofZ_zero) (eqv_refl _)) (zero_mul_eqv _)

theorem esum_zeroN {f : Nat → Cx} : ∀ q, (∀ t, t < q → Eqv (f t) (ofR (R.ofQ 0))) →
    Eqv (esum f q) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | q + 1, h => eqv_trans (add_respects (esum_zeroN q fun t ht => h t (by omega)) (h q (by omega)))
      (eqv_symm (add_zero' _))

/-- `Σ_{t<q} [s = t] w X(t) = w X(s)` for `s < q`. -/
theorem esum_ofZ_delta (w : Int) (X : Nat → Cx) {s : Nat} : ∀ q, s < q →
    Eqv (esum (fun t => ofZ (if s = t then w else 0) * X t) q) (ofZ w * X s)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | q + 1, h => by
    change Eqv (esum _ q + ofZ (if s = q then w else 0) * X q) _
    by_cases hs : s = q
    · subst hs
      rw [if_pos rfl]
      exact eqv_trans (add_respects (esum_zeroN s fun t ht => by
        rw [if_neg (by omega)]; exact ofZ_zero_mul _) (eqv_refl _)) (zero_add' _)
    · rw [if_neg hs]
      exact eqv_trans (add_respects (esum_ofZ_delta w X q (by omega)) (ofZ_zero_mul _))
        (eqv_symm (add_zero' _))

/-- The fibre sums `Σ_{r<n, σ r = t} v r`. -/
def fibZ (v : Nat → Int) (σ : Nat → Nat) (n t : Nat) : Int := chIsum (fun r => if σ r = t then v r else 0) n

theorem esum_ofZ_add (a b : Nat → Int) (X : Nat → Cx) : ∀ q,
    Eqv (esum (fun t => ofZ (a t + b t) * X t) q)
      (esum (fun t => ofZ (a t) * X t) q + esum (fun t => ofZ (b t) * X t) q) := fun q =>
  eqv_trans (esum_respects' fun t _ => eqv_trans (mul_respects (eqv_symm (ofZ_add _ _)) (eqv_refl _))
    (rdist_alg _ _ _)) (esum_add2 _ _ q)

/-- **Regrouping by fibres**: `Σ_{r<n} v(r) X(σ r) = Σ_{t<q} fib(t) X(t)` when `σ` maps `[0, n)` into `[0, q)`. -/
theorem esum_fiber (v : Nat → Int) (σ : Nat → Nat) (X : Nat → Cx) (q : Nat) : ∀ n, (∀ r, r < n → σ r < q) →
    Eqv (esum (fun r => ofZ (v r) * X (σ r)) n) (esum (fun t => ofZ (fibZ v σ n t) * X t) q)
  | 0, _ => eqv_symm (esum_zeroN q fun t _ => ofZ_zero_mul _)
  | n + 1, h => by
    change Eqv (esum _ n + ofZ (v n) * X (σ n))
      (esum (fun t => ofZ (fibZ v σ n t + (if σ n = t then v n else 0)) * X t) q)
    exact eqv_trans (add_respects (esum_fiber v σ X q n fun r hr => h r (by omega))
      (eqv_symm (esum_ofZ_delta (v n) X q (h n (by omega))))) (eqv_symm (esum_ofZ_add _ _ X q))

/-! ## Roots of unity `e(n/q)` -/

section
variable (p : Nat)

/-- `e_q(n) = e(n/q)`, `q = p + 1`. -/
def eQ (n : Nat) : Cx := ee (R.ofQ (mq n * invSucc p))

theorem eQ_mod (n : Nat) : Eqv (eQ p n) (eQ p (n % (p + 1))) := by
  obtain ⟨k, t, ht, rfl⟩ : ∃ k t, t < p + 1 ∧ n = (p + 1) * k + t :=
    ⟨n / (p + 1), n % (p + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod n (p + 1)).symm⟩
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  unfold eQ
  refine eqv_trans (ee_respects (RE.eqv [] (e1 := .const (mq ((p + 1) * k + t) * invSucc p))
    (e2 := .add (.const (mq k)) (.const (mq t * invSucc p))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring))
    (ee_one_mul _ _ (ee_nat k))

/-- `e(−n/q) = e_q(pn)`. -/
theorem eQ_neg (n : Nat) : Eqv (ee (-R.ofQ (mq n * invSucc p))) (eQ p (p * n)) := by
  unfold eQ
  refine eqv_symm (eqv_trans (ee_respects (RE.eqv [] (e1 := .const (mq (p * n) * invSucc p))
    (e2 := .add (.const (mq n)) (.neg (.const (mq n * invSucc p)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
    (ee_one_mul _ _ (ee_nat n)))

/-- The Gauss sums `G(m) = Σ_{r<q} v(r) e_q(mr)`. -/
def gaussG (v : Nat → Int) (m : Nat) : Cx := esum (fun r => ofZ (v r) * eQ p (m * r)) (p + 1)

/-- `τ = Σ_{t<q} v(t) e_q(t)`. -/
def tauGc (v : Nat → Int) : Cx := esum (fun t => ofZ (v t) * eQ p t) (p + 1)

theorem mul_mod_red (m r : Nat) (hr : r < p + 1) : (m * r) % (p + 1) = ((m % (p + 1)) * r) % (p + 1) := by
  rw [Nat.mul_mod, Nat.mod_eq_of_lt hr]

/-- **Gauss sums of a separable table**: `G(m) = v(m mod q) τ` for every `m`. -/
theorem gauss_table (v : Nat → Int)
    (hfib : ∀ m, m < p + 1 → ∀ t, t < p + 1 → fibZ v (fun r => (m * r) % (p + 1)) (p + 1) t = v m * v t)
    (m : Nat) : Eqv (gaussG p v m) (ofZ (v (m % (p + 1))) * tauGc p v) := by
  have hm : m % (p + 1) < p + 1 := Nat.mod_lt _ (by omega)
  have e1 : Eqv (gaussG p v m)
      (esum (fun r => ofZ (v r) * eQ p ((fun r => ((m % (p + 1)) * r) % (p + 1)) r)) (p + 1)) :=
    esum_respects' fun r hr => mul_respects (eqv_refl _) (by
      change Eqv (eQ p (m * r)) (eQ p (((m % (p + 1)) * r) % (p + 1)))
      rw [← mul_mod_red p m r hr]; exact eQ_mod p _)
  have e2 := esum_fiber v (fun r => ((m % (p + 1)) * r) % (p + 1)) (eQ p) (p + 1) (p + 1)
    (fun r _ => Nat.mod_lt _ (by omega))
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (esum_respects' fun t ht => ?_) (eqv_symm (mul_esum' _ _ _))))
  rw [hfib _ hm t ht]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _)

end

/-! ## Instances -/

theorem chi5_gauss : ∀ m, m < 5 → ∀ t, t < 5 → fibZ chi5v (fun r => (m * r) % 5) 5 t = chi5v m * chi5v t := by
  decide

theorem chi5_even : ∀ m, m < 5 → chi5v ((4 * m) % 5) = chi5v m := by decide

theorem chi8a_gauss : ∀ m, m < 8 → ∀ t, t < 8 → fibZ chi8av (fun r => (m * r) % 8) 8 t = chi8av m * chi8av t := by
  decide

theorem chi8a_even : ∀ m, m < 8 → chi8av ((7 * m) % 8) = chi8av m := by decide

end Cx

end TDLean.Constructive
