/-
  TDLean.NumberTheory.CoqCover3 -- Phase 2 (unnamed Coq results), `number-systems/` part 3.

  Restatements, ports and refutations for results of sixteen `number-systems/` files that no
  Lean `ORACLE:` line named before. The per-result verdicts are in
  `docs/migration/dispositions/number-systems.tsv`.

  * `BezoutIdempotents.v` -- the CRT idempotents of `ℤ/pq`, restated from
    `NumberTheory.CRTIdempotents` (where Rocq's two assumed modular inverses are built).
  * `OneCompositionalRing.v` -- the CRT projections of `ℤ/pqr` are additive, and the
    prime-structured metrics are translation invariant. Rocq derives the latter from the
    Admitted, FALSE `cyclic_dist_shift_invariant`; here they are proved from its corrected,
    reduced-input form (`CyclicDistance.cyclic_dist_shift_invariant`), which is all they need.
    Rocq's `p_prime`/`q_prime`/`r_prime` (only `≥ 2`) and coprimality axioms are not needed.
  * `MetricInvariantRings.v` -- the torus metric's rotation invariance is FALSE as stated
    (truncated subtraction); true on reduced coordinates.
  * `tdfloat_ieee_resolution.v` -- `ieee_add_not_associative`, Admitted in Rocq, follows from
    the file's own two rounding axioms (here hypotheses on an arbitrary `fl`).
  * `BinarySearchOfMath.v` -- `midpoint_is_dyadic`, Aborted in Rocq, is proved.
  * `set_field_closure.v` -- the Fermat-number claims are FALSE at `n = 0`; true for `n ≥ 1`.
  * small exact ports of `CyclomaticIdempotents`, `UnitInvariantBound`, `tdfloat_dot_encoding`,
    `octree_canonical_encoding`, `GeometryInterval`, `NatInterval`, `IntervalEquiv`.
-/
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import TDLean.NumberTheory.CRTIdempotents
import TDLean.NumberTheory.CyclicDistance
import TDLean.Symbols.Primes
import TDLean.Symbols.Line

namespace TDLean.NumberTheory.CoqCover3

/-! ## `BezoutIdempotents.v`: the idempotents of `ℤ/pq`

Rocq fixes `Parameter p q` with `Axiom p_at_least_2, q_at_least_2, p_q_coprime` and assumes the
modular inverses (`Axiom inv_Np_correct, inv_Nq_correct`). Here `p, q` are variables with
hypotheses and `e_p, e_q` are `CRTIdempotents.e_p, e_q`, whose inverses are constructed. -/

namespace Bezout

/-- ORACLE: number-systems/BezoutIdempotents.v : N_p_coprime_to_p -/
theorem N_p_coprime_to_p {p q : ℕ} (hpq : Nat.Coprime p q) : Nat.gcd q p = 1 :=
  Nat.Coprime.symm hpq

/-- ORACLE: number-systems/BezoutIdempotents.v : N_q_coprime_to_q -/
theorem N_q_coprime_to_q {p q : ℕ} (hpq : Nat.Coprime p q) : Nat.gcd p q = 1 := hpq

/-- ORACLE: number-systems/BezoutIdempotents.v : N_p_divisible_by_q N_q_divisible_by_p -/
theorem N_divisible (m : ℕ) : m % m = 0 := Nat.mod_self m

/-- ORACLE: number-systems/BezoutIdempotents.v : mod_mod_divides -/
theorem mod_mod_divides (a m k : ℕ) (_hk : 0 < k) (_hm : 0 < m) : a % (m * k) % m = a % m :=
  Nat.mod_mul_right_mod a m k

/-- ORACLE: number-systems/BezoutIdempotents.v : e_p_mod_p -/
theorem e_p_mod_p {p q : ℕ} (hp : 2 ≤ p) (hpq : Nat.Coprime p q) :
    TDLean.NumberTheory.CRTIdempotents.e_p p q % p = 1 :=
  TDLean.NumberTheory.CRTIdempotents.e_p_mod_p hp hpq

/-- ORACLE: number-systems/BezoutIdempotents.v : e_p_mod_q -/
theorem e_p_mod_q {p q : ℕ} : TDLean.NumberTheory.CRTIdempotents.e_p p q % q = 0 :=
  TDLean.NumberTheory.CRTIdempotents.e_p_mod_q

/-- ORACLE: number-systems/BezoutIdempotents.v : e_q_mod_q -/
theorem e_q_mod_q {p q : ℕ} (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    TDLean.NumberTheory.CRTIdempotents.e_q p q % q = 1 :=
  TDLean.NumberTheory.CRTIdempotents.e_q_mod_q hq hpq

/-- ORACLE: number-systems/BezoutIdempotents.v : e_q_mod_p -/
theorem e_q_mod_p {p q : ℕ} : TDLean.NumberTheory.CRTIdempotents.e_q p q % p = 0 :=
  TDLean.NumberTheory.CRTIdempotents.e_q_mod_p

/-- ORACLE: number-systems/BezoutIdempotents.v : idempotents_sum_to_one_mod_p -/
theorem idempotents_sum_to_one_mod_p {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) :
    (TDLean.NumberTheory.CRTIdempotents.e_p p q + TDLean.NumberTheory.CRTIdempotents.e_q p q)
      % p = 1 :=
  (TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE hp hq hpq).2.2.2.2.1

/-- ORACLE: number-systems/BezoutIdempotents.v : idempotents_sum_to_one_mod_q -/
theorem idempotents_sum_to_one_mod_q {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) :
    (TDLean.NumberTheory.CRTIdempotents.e_p p q + TDLean.NumberTheory.CRTIdempotents.e_q p q)
      % q = 1 :=
  (TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE hp hq hpq).2.2.2.2.2.1

/-- ORACLE: number-systems/BezoutIdempotents.v : idempotents_orthogonal_mod_p -/
theorem idempotents_orthogonal_mod_p {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) :
    (TDLean.NumberTheory.CRTIdempotents.e_p p q * TDLean.NumberTheory.CRTIdempotents.e_q p q)
      % p = 0 :=
  (TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE hp hq hpq).2.2.2.2.2.2.1

/-- ORACLE: number-systems/BezoutIdempotents.v : idempotents_orthogonal_mod_q -/
theorem idempotents_orthogonal_mod_q {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) :
    (TDLean.NumberTheory.CRTIdempotents.e_p p q * TDLean.NumberTheory.CRTIdempotents.e_q p q)
      % q = 0 :=
  (TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE hp hq hpq).2.2.2.2.2.2.2.1

/-- ORACLE: number-systems/BezoutIdempotents.v : reconstruct_mod_p -/
theorem reconstruct_mod_p {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (r_p r_q : ℕ) (h₁ : r_p < p) (h₂ : r_q < q) :
    TDLean.NumberTheory.CRTIdempotents.crtReconstruct p q r_p r_q % p = r_p :=
  ((TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE hp hq hpq).2.2.2.2.2.2.2.2
    r_p r_q h₁ h₂).1

/-- ORACLE: number-systems/BezoutIdempotents.v : reconstruct_mod_q -/
theorem reconstruct_mod_q {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (r_p r_q : ℕ) (h₁ : r_p < p) (h₂ : r_q < q) :
    TDLean.NumberTheory.CRTIdempotents.crtReconstruct p q r_p r_q % q = r_q :=
  ((TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE hp hq hpq).2.2.2.2.2.2.2.2
    r_p r_q h₁ h₂).2

end Bezout

/-! ## `CyclomaticIdempotents.v`: the monoid `({1, −1, 0}, ×)`

No cyclotomic content: `Sym3` with `sym_op` is `{I, N, F} = {1, −1, 0}` under multiplication,
and "Frobenius", "cyclotomic coset", "spectral projector" name entries of that 3-element table. -/

namespace Cyclomatic

/-- ORACLE: number-systems/CyclomaticIdempotents.v : Sym3 -/
inductive CSym
  | I
  | N
  | F
  deriving DecidableEq

/-- ORACLE: number-systems/CyclomaticIdempotents.v : sym_op -/
def symOp : CSym → CSym → CSym
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- `is_idempotent`. -/
abbrev IsIdem (e : CSym) : Prop := symOp e e = e

/-- `is_primitive_idempotent`. -/
abbrev IsPrim (e : CSym) : Prop :=
  IsIdem e ∧ ∀ a b : CSym, IsIdem a → IsIdem b → symOp a b = e → a = e ∨ b = e

/-- `spectral_projector`: `k mod 2 = 0 ↦ F`, else `I`. -/
def spectralProjector (k : ℕ) : CSym := if k % 2 = 0 then .F else .I

/-- The whole table of the file in one statement.
  ORACLE: number-systems/CyclomaticIdempotents.v : F_is_idempotent I_is_idempotent N_not_idempotent F_is_primitive I_is_primitive frobenius_period_2 primitive_idempotents_orthogonal every_element_has_idempotent_decomp projector_is_idempotent -/
theorem sym3_idempotent_table :
    IsIdem .F ∧ IsIdem .I ∧ ¬ IsIdem .N ∧ IsPrim .F ∧ IsPrim .I ∧
    (∀ s, symOp .N (symOp .N s) = symOp .I s) ∧ symOp .I .F = .F ∧
    (∀ s, ∃ e, IsPrim e ∧ symOp e s = s) ∧ (∀ k : ℕ, IsIdem (spectralProjector k)) := by
  refine ⟨rfl, rfl, by decide, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_, rfl, ?_, ?_⟩
  · intro a b; cases a <;> cases b <;> decide
  · intro a b; cases a <;> cases b <;> decide
  · intro s; cases s <;> rfl
  · intro s
    exact ⟨.I, ⟨rfl, fun a b => by cases a <;> cases b <;> decide⟩, by cases s <;> rfl⟩
  · intro k; unfold spectralProjector; split <;> rfl

/-- ORACLE: number-systems/CyclomaticIdempotents.v : crt_decomp_period -/
theorem crt_decomp_period (a b : ℕ) : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2

end Cyclomatic

/-! ## `set_field_closure.v`: units of `ℤ/2 × ℤ/3`

The file calls `ℤ/2 × ℤ/3 ≅ ℤ/6` "the field F"; it is a ring, not a field. Its units ("the
diagonal") are the positions `1, 5 (mod 6)`. The three Fermat-number claims are false at
`n = 0` (`F₀ = 3`), as the file's own comments say; they hold for `n ≥ 1`. -/

namespace SetField

/-- ORACLE: number-systems/set_field_closure.v : FieldPoint -/
structure FieldPoint where
  gen : ℕ
  att : ℕ
  deriving DecidableEq

/-- `canonical`. -/
def canonical (p : FieldPoint) : FieldPoint := ⟨p.gen % 2, p.att % 3⟩

/-- `field_eq`. -/
abbrev fieldEq (p q : FieldPoint) : Prop := p.gen % 2 = q.gen % 2 ∧ p.att % 3 = q.att % 3

/-- `nat_to_field`. -/
def natToField (n : ℕ) : FieldPoint := ⟨n % 2, n % 3⟩

/-- `is_unit` (= `on_diagonal`). -/
abbrev isFieldUnit (p : FieldPoint) : Prop := p.gen % 2 ≠ 0 ∧ p.att % 3 ≠ 0

/-- `nat_is_unit`. -/
abbrev natIsUnit (n : ℕ) : Prop := isFieldUnit (natToField n)

/-- `field_mul`. -/
def fieldMul (p q : FieldPoint) : FieldPoint := ⟨p.gen * q.gen % 2, p.att * q.att % 3⟩

/-- `fermat_field_point`, with `fermat_number` = `Symbols.Primes.fermatNumber` (verbatim). -/
def fermatField (n : ℕ) : FieldPoint := natToField (TDLean.Symbols.Primes.fermatNumber n)

/-- ORACLE: number-systems/set_field_closure.v : nat_is_unit_iff -/
theorem nat_is_unit_iff (n : ℕ) : natIsUnit n ↔ n % 2 ≠ 0 ∧ n % 3 ≠ 0 := by
  show (n % 2 % 2 ≠ 0 ∧ n % 3 % 3 ≠ 0) ↔ _
  rw [Nat.mod_mod, Nat.mod_mod]

/-- ORACLE: number-systems/set_field_closure.v : pos1_on_diagonal pos5_on_diagonal zero_not_on_diagonal -/
theorem diagonal_points : isFieldUnit ⟨1, 1⟩ ∧ isFieldUnit ⟨1, 2⟩ ∧ ¬ isFieldUnit ⟨0, 0⟩ := by
  decide

theorem units_table : ∀ n, n < 6 → (n % 2 ≠ 0 ∧ n % 3 ≠ 0) → n = 1 ∨ n = 5 := by decide

/-- ORACLE: number-systems/set_field_closure.v : only_two_units -/
theorem only_two_units (n : ℕ) (h6 : n < 6) (hu : natIsUnit n) : n = 1 ∨ n = 5 :=
  units_table n h6 ((nat_is_unit_iff n).1 hu)

/-- ORACLE: number-systems/set_field_closure.v : units_are_positions -/
theorem units_are_positions (n : ℕ) (hu : natIsUnit n) : n % 6 = 1 ∨ n % 6 = 5 :=
  (TDLean.Symbols.Primes.resonant_iff_position n).1 ((nat_is_unit_iff n).1 hu)

/-- ORACLE: number-systems/set_field_closure.v : unit_of_mod6 -/
theorem unit_of_mod6 (x : ℕ) (h : x % 6 = 1 ∨ x % 6 = 5) : natIsUnit x :=
  (nat_is_unit_iff x).2 ((TDLean.Symbols.Primes.resonant_iff_position x).2 h)

/-- ORACLE: number-systems/set_field_closure.v : diagonal_generates_incomparability -/
theorem diagonal_generates_incomparability (x y : ℕ) :
    (natIsUnit x ∧ natIsUnit y) ↔ ((x % 6 = 1 ∨ x % 6 = 5) ∧ (y % 6 = 1 ∨ y % 6 = 5)) :=
  ⟨fun h => ⟨units_are_positions x h.1, units_are_positions y h.2⟩,
    fun h => ⟨unit_of_mod6 x h.1, unit_of_mod6 y h.2⟩⟩

/-- ORACLE: number-systems/set_field_closure.v : exp2_pos -/
theorem exp2_pos (n : ℕ) : 0 < TDLean.Symbols.Primes.exp2 n := by
  induction n with
  | zero => decide
  | succ k ih => show 0 < 2 * TDLean.Symbols.Primes.exp2 k; omega

/-- ORACLE: number-systems/set_field_closure.v : pow2_mod2 -/
theorem pow2_mod2 (k : ℕ) (hk : 0 < k) : 2 ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  exact Nat.mul_mod_left _ _

/-- ORACLE: number-systems/set_field_closure.v : fermat_maps_to_diagonal -- Admitted there, and
  false: `F₀ = 3 ↦ (1, 0)`. -/
theorem fermat_maps_to_diagonal_false : ¬ ∀ n, fermatField n = ⟨1, 2⟩ :=
  fun h => absurd (h 0) (by decide)

/-- ORACLE: number-systems/set_field_closure.v : fermat_is_unit -- Admitted there, and false. -/
theorem fermat_is_unit_false : ¬ ∀ n, natIsUnit (TDLean.Symbols.Primes.fermatNumber n) :=
  fun h => absurd (h 0) (by decide)

/-- ORACLE: number-systems/set_field_closure.v : fermat_permanently_diagonal -- Admitted, false. -/
theorem fermat_permanently_diagonal_false : ¬ ∀ n, isFieldUnit (fermatField n) :=
  fun h => absurd (h 0) (by decide)

/-- ORACLE: number-systems/set_field_closure.v : fermat_maps_to_diagonal -- corrected to
  `n ≥ 1`, from `Symbols.Primes.fermat_mod_six`. -/
theorem fermat_maps_to_diagonal_of_pos (n : ℕ) (hn : 1 ≤ n) : fermatField n = ⟨1, 2⟩ := by
  have h := TDLean.Symbols.Primes.fermat_mod_six n hn
  have h2 : TDLean.Symbols.Primes.fermatNumber n % 2 = 1 := by
    have := Nat.mod_mod_of_dvd (TDLean.Symbols.Primes.fermatNumber n) (by decide : 2 ∣ 6)
    omega
  have h3 : TDLean.Symbols.Primes.fermatNumber n % 3 = 2 := by
    have := Nat.mod_mod_of_dvd (TDLean.Symbols.Primes.fermatNumber n) (by decide : 3 ∣ 6)
    omega
  show (⟨TDLean.Symbols.Primes.fermatNumber n % 2, TDLean.Symbols.Primes.fermatNumber n % 3⟩ :
    FieldPoint) = ⟨1, 2⟩
  rw [h2, h3]

/-- ORACLE: number-systems/set_field_closure.v : fermat_is_unit fermat_permanently_diagonal --
  corrected to `n ≥ 1`. -/
theorem fermat_is_unit_of_pos (n : ℕ) (hn : 1 ≤ n) :
    natIsUnit (TDLean.Symbols.Primes.fermatNumber n) :=
  unit_of_mod6 _ (Or.inr (TDLean.Symbols.Primes.fermat_mod_six n hn))

theorem tab2 : ∀ r, r < 2 → ∀ s, s < 2 → r ≠ 0 → s ≠ 0 → r * s % 2 ≠ 0 := by decide

theorem tab3 : ∀ r, r < 3 → ∀ s, s < 3 → r ≠ 0 → s ≠ 0 → r * s % 3 ≠ 0 := by decide

/-- ORACLE: number-systems/set_field_closure.v : diagonal_closed_under_mul -/
theorem diagonal_closed_under_mul (p q : FieldPoint) (hp : isFieldUnit p) (hq : isFieldUnit q) :
    isFieldUnit (fieldMul p q) := by
  obtain ⟨hp2, hp3⟩ := hp
  obtain ⟨hq2, hq3⟩ := hq
  show p.gen * q.gen % 2 % 2 ≠ 0 ∧ p.att * q.att % 3 % 3 ≠ 0
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod p.gen q.gen 2, Nat.mul_mod p.att q.att 3]
  exact ⟨tab2 _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) hp2 hq2,
    tab3 _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) hp3 hq3⟩

/-- ORACLE: number-systems/set_field_closure.v : diagonal_identity -/
theorem diagonal_identity (p : FieldPoint) : fieldEq (fieldMul p ⟨1, 1⟩) (canonical p) := by
  show p.gen * 1 % 2 % 2 = p.gen % 2 % 2 ∧ p.att * 1 % 3 % 3 = p.att % 3 % 3
  exact ⟨by rw [Nat.mul_one], by rw [Nat.mul_one]⟩

end SetField

/-! ## `MetricInvariantRings.v`: the cyclic and torus distances

`cyclic_dist` is `CyclicDistance.cyclicDist` (verbatim). Its rotation invariance is false for
unreduced inputs (`CyclicDistance.cyclic_dist_shift_invariant_false`), and so are the torus
version and the capstone, which take it as their first conjunct. -/

namespace Metric

/-- ORACLE: number-systems/MetricInvariantRings.v : cyclic_dist_rotation_invariant -- Admitted
  there, and false (`n = 2, a = 0, b = 3`). -/
theorem cyclic_dist_rotation_invariant_false :
    ¬ ∀ n k a b : ℕ, n > 0 →
      TDLean.NumberTheory.CyclicDistance.cyclicDist n ((a + k) % n) ((b + k) % n) =
        TDLean.NumberTheory.CyclicDistance.cyclicDist n a b :=
  TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant_false

/-- ORACLE: number-systems/MetricInvariantRings.v : cyclic_dist_symmetric -/
theorem cyclic_dist_symmetric (n a b : ℕ) :
    TDLean.NumberTheory.CyclicDistance.cyclicDist n a b =
      TDLean.NumberTheory.CyclicDistance.cyclicDist n b a := by
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have hab : a = b := Nat.le_antisymm h1 h2
      rw [hab]
    · simp only [TDLean.NumberTheory.CyclicDistance.cyclicDist, h1, h2, ↓reduceIte]
  · have h2 : b ≤ a := by omega
    simp only [TDLean.NumberTheory.CyclicDistance.cyclicDist, h1, h2, ↓reduceIte]

/-- ORACLE: number-systems/MetricInvariantRings.v : cyclic_dist_zero_iff_equal -/
theorem cyclic_dist_zero_iff_equal (n a b : ℕ) (ha : a < n) (hb : b < n) :
    TDLean.NumberTheory.CyclicDistance.cyclicDist n a b = 0 ↔ a = b := by
  by_cases h1 : a ≤ b
  · by_cases h3 : b - a ≤ n - (b - a) <;>
      simp only [TDLean.NumberTheory.CyclicDistance.cyclicDist, h1, h3, ↓reduceIte] <;>
      constructor <;> intro h <;> omega
  · by_cases h3 : a - b ≤ n - (a - b) <;>
      simp only [TDLean.NumberTheory.CyclicDistance.cyclicDist, h1, h3, ↓reduceIte] <;>
      constructor <;> intro h <;> omega

/-- ORACLE: number-systems/MetricInvariantRings.v : torus_dist -- the L∞ product of three
  cyclic distances, on uncurried coordinates. -/
def torusDist (n a1 b1 c1 a2 b2 c2 : ℕ) : ℕ :=
  max (TDLean.NumberTheory.CyclicDistance.cyclicDist n a1 a2)
    (max (TDLean.NumberTheory.CyclicDistance.cyclicDist n b1 b2)
      (TDLean.NumberTheory.CyclicDistance.cyclicDist n c1 c2))

/-- ORACLE: number-systems/MetricInvariantRings.v : torus_dist_rotation_invariant -- false:
  `n = 2`, shift `0`, points `(0,0,0)`, `(3,0,0)`. -/
theorem torus_dist_rotation_invariant_false :
    ¬ ∀ n k1 k2 k3 a1 b1 c1 a2 b2 c2 : ℕ, n > 0 →
      torusDist n ((a1 + k1) % n) ((b1 + k2) % n) ((c1 + k3) % n)
        ((a2 + k1) % n) ((b2 + k2) % n) ((c2 + k3) % n) = torusDist n a1 b1 c1 a2 b2 c2 :=
  fun h => by have := h 2 0 0 0 0 0 0 3 0 0 (by decide); revert this; decide

/-- ORACLE: number-systems/MetricInvariantRings.v : torus_dist_rotation_invariant -- corrected
  to reduced coordinates. -/
theorem torus_dist_rotation_invariant (n k1 k2 k3 a1 b1 c1 a2 b2 c2 : ℕ) (hn : 0 < n)
    (ha1 : a1 < n) (hb1 : b1 < n) (hc1 : c1 < n) (ha2 : a2 < n) (hb2 : b2 < n) (hc2 : c2 < n) :
    torusDist n ((a1 + k1) % n) ((b1 + k2) % n) ((c1 + k3) % n)
      ((a2 + k1) % n) ((b2 + k2) % n) ((c2 + k3) % n) = torusDist n a1 b1 c1 a2 b2 c2 := by
  unfold torusDist
  rw [TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant k1 a1 a2 hn ha1 ha2,
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant k2 b1 b2 hn hb1 hb2,
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant k3 c1 c2 hn hc1 hc2]

/-- ORACLE: number-systems/MetricInvariantRings.v : torus_dist_symmetric -/
theorem torus_dist_symmetric (n a1 b1 c1 a2 b2 c2 : ℕ) :
    torusDist n a1 b1 c1 a2 b2 c2 = torusDist n a2 b2 c2 a1 b1 c1 := by
  unfold torusDist
  rw [cyclic_dist_symmetric n a1 a2, cyclic_dist_symmetric n b1 b2, cyclic_dist_symmetric n c1 c2]

private theorem max_eq_zero_iff' {a b : ℕ} : max a b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h => ⟨Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left a b),
    Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_right a b)⟩, fun ⟨ha, hb⟩ => by rw [ha, hb]; rfl⟩

/-- ORACLE: number-systems/MetricInvariantRings.v : torus_dist_zero_iff_equal -/
theorem torus_dist_zero_iff_equal (n a1 b1 c1 a2 b2 c2 : ℕ) (ha1 : a1 < n) (hb1 : b1 < n)
    (hc1 : c1 < n) (ha2 : a2 < n) (hb2 : b2 < n) (hc2 : c2 < n) :
    torusDist n a1 b1 c1 a2 b2 c2 = 0 ↔ (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := by
  unfold torusDist
  rw [max_eq_zero_iff', max_eq_zero_iff', cyclic_dist_zero_iff_equal n a1 a2 ha1 ha2,
    cyclic_dist_zero_iff_equal n b1 b2 hb1 hb2, cyclic_dist_zero_iff_equal n c1 c2 hc1 hc2]

/-- ORACLE: number-systems/MetricInvariantRings.v : METRIC_INVARIANT_THREE_RINGS_MODEL_SPHERE --
  false: its first conjunct is the false rotation invariance, whatever the rest says. -/
theorem METRIC_INVARIANT_THREE_RINGS_MODEL_SPHERE_false (X : Prop) :
    ¬ ((∀ n k a b : ℕ, n > 0 →
        TDLean.NumberTheory.CyclicDistance.cyclicDist n ((a + k) % n) ((b + k) % n) =
          TDLean.NumberTheory.CyclicDistance.cyclicDist n a b) ∧ X) :=
  fun h => cyclic_dist_rotation_invariant_false h.1

end Metric

/-! ## `OneCompositionalRing.v`: `ℤ/pqr` and its prime-structured metrics

Rocq: `Parameter p q r` with `Axiom p_prime : p >= 2` (not primality) and pairwise coprimality.
None of that is needed: the projections are additive for all `p, q, r`, and the metrics are
translation invariant for all positive `p, q, r`. -/

namespace OneRing

/-- ORACLE: number-systems/OneCompositionalRing.v : ring_add -/
def ringAdd (p q r x y : ℕ) : ℕ := (x + y) % (p * q * r)

/-- `prime_dist` (sum of squares of the three cyclic distances). -/
def primeDist (p q r x y : ℕ) : ℕ :=
  TDLean.NumberTheory.CyclicDistance.cyclicDist p (x % p) (y % p) *
      TDLean.NumberTheory.CyclicDistance.cyclicDist p (x % p) (y % p) +
    TDLean.NumberTheory.CyclicDistance.cyclicDist q (x % q) (y % q) *
      TDLean.NumberTheory.CyclicDistance.cyclicDist q (x % q) (y % q) +
    TDLean.NumberTheory.CyclicDistance.cyclicDist r (x % r) (y % r) *
      TDLean.NumberTheory.CyclicDistance.cyclicDist r (x % r) (y % r)

/-- `prime_dist_max` (L∞ version). -/
def primeDistMax (p q r x y : ℕ) : ℕ :=
  max (TDLean.NumberTheory.CyclicDistance.cyclicDist p (x % p) (y % p))
    (max (TDLean.NumberTheory.CyclicDistance.cyclicDist q (x % q) (y % q))
      (TDLean.NumberTheory.CyclicDistance.cyclicDist r (x % r) (y % r)))

theorem proj_add_of_dvd {m N : ℕ} (x y : ℕ) (h : m ∣ N) : (x + y) % N % m = (x % m + y % m) % m := by
  rw [Nat.mod_mod_of_dvd _ h, Nat.add_mod x y m]

/-- ORACLE: number-systems/OneCompositionalRing.v : project_p_add -/
theorem project_p_add (p q r x y : ℕ) : (x + y) % (p * q * r) % p = (x % p + y % p) % p :=
  proj_add_of_dvd x y (Nat.dvd_trans (Nat.dvd_mul_right p q) (Nat.dvd_mul_right (p * q) r))

/-- ORACLE: number-systems/OneCompositionalRing.v : project_q_add -/
theorem project_q_add (p q r x y : ℕ) : (x + y) % (p * q * r) % q = (x % q + y % q) % q :=
  proj_add_of_dvd x y (Nat.dvd_trans (Nat.dvd_mul_left q p) (Nat.dvd_mul_right (p * q) r))

/-- ORACLE: number-systems/OneCompositionalRing.v : project_r_add -/
theorem project_r_add (p q r x y : ℕ) : (x + y) % (p * q * r) % r = (x % r + y % r) % r :=
  proj_add_of_dvd x y (Nat.dvd_mul_left r (p * q))

/-- ORACLE: number-systems/OneCompositionalRing.v : CRT_decomposes_addition -/
theorem CRT_decomposes_addition (p q r x y : ℕ) :
    ringAdd p q r x y % p = (x % p + y % p) % p ∧ ringAdd p q r x y % q = (x % q + y % q) % q ∧
      ringAdd p q r x y % r = (x % r + y % r) % r :=
  ⟨project_p_add p q r x y, project_q_add p q r x y, project_r_add p q r x y⟩

/-- ORACLE: number-systems/OneCompositionalRing.v : prime_dist_translation_invariant -- Rocq's
  proof goes through the false `cyclic_dist_shift_invariant`, but only at reduced inputs. -/
theorem prime_dist_translation_invariant (p q r k x y : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) : primeDist p q r (ringAdd p q r x k) (ringAdd p q r y k) = primeDist p q r x y := by
  unfold primeDist ringAdd
  rw [project_p_add p q r x k, project_p_add p q r y k, project_q_add p q r x k,
    project_q_add p q r y k, project_r_add p q r x k, project_r_add p q r y k,
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant (k % p) (x % p) (y % p) hp
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp),
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant (k % q) (x % q) (y % q) hq
      (Nat.mod_lt _ hq) (Nat.mod_lt _ hq),
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant (k % r) (x % r) (y % r) hr
      (Nat.mod_lt _ hr) (Nat.mod_lt _ hr)]

/-- ORACLE: number-systems/OneCompositionalRing.v : prime_dist_max_translation_invariant -/
theorem prime_dist_max_translation_invariant (p q r k x y : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) :
    primeDistMax p q r (ringAdd p q r x k) (ringAdd p q r y k) = primeDistMax p q r x y := by
  unfold primeDistMax ringAdd
  rw [project_p_add p q r x k, project_p_add p q r y k, project_q_add p q r x k,
    project_q_add p q r y k, project_r_add p q r x k, project_r_add p q r y k,
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant (k % p) (x % p) (y % p) hp
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp),
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant (k % q) (x % q) (y % q) hq
      (Nat.mod_lt _ hq) (Nat.mod_lt _ hq),
    TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant (k % r) (x % r) (y % r) hr
      (Nat.mod_lt _ hr) (Nat.mod_lt _ hr)]

/-- ORACLE: number-systems/OneCompositionalRing.v : ONE_RING_PRIME_METRIC -- true, with no
  axiom about `p, q, r` beyond positivity. -/
theorem ONE_RING_PRIME_METRIC (p q r : ℕ) :
    (∀ x y, 0 < p → 0 < q → 0 < r → ringAdd p q r x y % p = (x % p + y % p) % p) ∧
    (∀ k x y, 0 < p → 0 < q → 0 < r →
      primeDist p q r (ringAdd p q r x k) (ringAdd p q r y k) = primeDist p q r x y) ∧
    (∀ k x y, 0 < p → 0 < q → 0 < r →
      primeDistMax p q r (ringAdd p q r x k) (ringAdd p q r y k) = primeDistMax p q r x y) :=
  ⟨fun x y _ _ _ => project_p_add p q r x y,
    fun k x y hp hq hr => prime_dist_translation_invariant p q r k x y hp hq hr,
    fun k x y hp hq hr => prime_dist_max_translation_invariant p q r k x y hp hq hr⟩

end OneRing

/-! ## `UnitInvariantBound.v`: `‖·‖∞² ≤ ‖·‖₂² ≤ 3‖·‖∞²` on `ℕ³` -/

namespace UnitBound

/-- `linf_sq`. -/
def linfSq (d1 d2 d3 : ℕ) : ℕ := max d1 (max d2 d3) * max d1 (max d2 d3)

/-- `l2_sq`. -/
def l2Sq (d1 d2 d3 : ℕ) : ℕ := d1 * d1 + d2 * d2 + d3 * d3

/-- ORACLE: number-systems/UnitInvariantBound.v : linf_sq_le_l2_sq -/
theorem linf_sq_le_l2_sq (d1 d2 d3 : ℕ) : linfSq d1 d2 d3 ≤ l2Sq d1 d2 d3 := by
  unfold linfSq l2Sq
  rcases Nat.le_total d2 d3 with h23 | h23
  · rw [Nat.max_eq_right h23]
    rcases Nat.le_total d1 d3 with h13 | h13
    · rw [Nat.max_eq_right h13]; exact Nat.le_add_left _ _
    · rw [Nat.max_eq_left h13]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · rw [Nat.max_eq_left h23]
    rcases Nat.le_total d1 d2 with h12 | h12
    · rw [Nat.max_eq_right h12]
      exact Nat.le_trans (Nat.le_add_left (d2 * d2) (d1 * d1)) (Nat.le_add_right _ _)
    · rw [Nat.max_eq_left h12]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- ORACLE: number-systems/UnitInvariantBound.v : l2_sq_le_3_linf_sq -/
theorem l2_sq_le_3_linf_sq (d1 d2 d3 : ℕ) : l2Sq d1 d2 d3 ≤ 3 * linfSq d1 d2 d3 := by
  unfold l2Sq linfSq
  have h1 : d1 ≤ max d1 (max d2 d3) := Nat.le_max_left _ _
  have h2 : d2 ≤ max d1 (max d2 d3) :=
    Nat.le_trans (Nat.le_max_left d2 d3) (Nat.le_max_right _ _)
  have h3 : d3 ≤ max d1 (max d2 d3) :=
    Nat.le_trans (Nat.le_max_right d2 d3) (Nat.le_max_right _ _)
  generalize max d1 (max d2 d3) = m at *
  calc d1 * d1 + d2 * d2 + d3 * d3 ≤ m * m + m * m + m * m :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h1 h1) (Nat.mul_le_mul h2 h2))
          (Nat.mul_le_mul h3 h3)
    _ = 3 * (m * m) := by ring

/-- ORACLE: number-systems/UnitInvariantBound.v : lower_bound_tight upper_bound_tight -/
theorem bounds_tight : linfSq 5 0 0 = l2Sq 5 0 0 ∧ l2Sq 5 5 5 = 3 * linfSq 5 5 5 := by decide

/-- ORACLE: number-systems/UnitInvariantBound.v : linf_sq_scales -/
theorem linf_sq_scales (d1 d2 d3 k : ℕ) :
    linfSq (k * d1) (k * d2) (k * d3) = k * k * linfSq d1 d2 d3 := by
  unfold linfSq
  rw [Nat.mul_max_mul_left, Nat.mul_max_mul_left]
  ring

/-- ORACLE: number-systems/UnitInvariantBound.v : l2_sq_scales -/
theorem l2_sq_scales (d1 d2 d3 k : ℕ) : l2Sq (k * d1) (k * d2) (k * d3) = k * k * l2Sq d1 d2 d3 := by
  unfold l2Sq; ring

/-- ORACLE: number-systems/UnitInvariantBound.v : bound_is_scale_invariant -- both sides of
  each `↔` hold unconditionally, so the "invariance" is immediate. -/
theorem bound_is_scale_invariant (d1 d2 d3 k : ℕ) (_hk : 0 < k) :
    (linfSq d1 d2 d3 ≤ l2Sq d1 d2 d3 ↔ linfSq (k * d1) (k * d2) (k * d3) ≤ l2Sq (k * d1) (k * d2) (k * d3)) ∧
    (l2Sq d1 d2 d3 ≤ 3 * linfSq d1 d2 d3 ↔
      l2Sq (k * d1) (k * d2) (k * d3) ≤ 3 * linfSq (k * d1) (k * d2) (k * d3)) :=
  ⟨⟨fun _ => linf_sq_le_l2_sq _ _ _, fun _ => linf_sq_le_l2_sq _ _ _⟩,
    ⟨fun _ => l2_sq_le_3_linf_sq _ _ _, fun _ => l2_sq_le_3_linf_sq _ _ _⟩⟩

/-- ORACLE: number-systems/UnitInvariantBound.v : UNIT_INVARIANT_BOUND -/
theorem UNIT_INVARIANT_BOUND :
    (∀ d1 d2 d3, linfSq d1 d2 d3 ≤ l2Sq d1 d2 d3) ∧
    (∀ d1 d2 d3, l2Sq d1 d2 d3 ≤ 3 * linfSq d1 d2 d3) ∧
    linfSq 5 0 0 = l2Sq 5 0 0 ∧ l2Sq 5 5 5 = 3 * linfSq 5 5 5 ∧
    (∀ d1 d2 d3 k, 0 < k → (linfSq d1 d2 d3 ≤ l2Sq d1 d2 d3 ↔
      linfSq (k * d1) (k * d2) (k * d3) ≤ l2Sq (k * d1) (k * d2) (k * d3))) :=
  ⟨linf_sq_le_l2_sq, l2_sq_le_3_linf_sq, bounds_tight.1, bounds_tight.2,
    fun d1 d2 d3 k hk => (bound_is_scale_invariant d1 d2 d3 k hk).1⟩

end UnitBound

/-! ## `tdfloat_dot_encoding.v` and `octree_canonical_encoding.v`: the position `2r + i`

`encode_symbol` / `encode1D` are `Symbols.Line.encode` (verbatim). -/

namespace DotEnc

/-- ORACLE: number-systems/tdfloat_dot_encoding.v : TDKind -/
inductive TDKind
  | integer
  | fractional
  deriving DecidableEq

/-- `kind_to_info_bit`. -/
def infoBit : TDKind → ℕ
  | .integer => 0
  | .fractional => 1

/-- `has_dot`. -/
def hasDot : TDKind → Bool
  | .integer => false
  | .fractional => true

/-- ORACLE: number-systems/tdfloat_dot_encoding.v : kind_info_bit_bounded -/
theorem kind_info_bit_bounded (k : TDKind) : infoBit k ≤ 1 := by cases k <;> decide

/-- ORACLE: number-systems/tdfloat_dot_encoding.v : integer_fractional_perpendicular -/
theorem integer_fractional_perpendicular (rank : ℕ) :
    TDLean.Symbols.Line.encode rank (infoBit .integer) ≠
      TDLean.Symbols.Line.encode rank (infoBit .fractional) := by
  show 2 * rank + 0 ≠ 2 * rank + 1; omega

/-- ORACLE: number-systems/tdfloat_dot_encoding.v : integer_fractional_never_collide -/
theorem integer_fractional_never_collide (r1 r2 : ℕ) :
    TDLean.Symbols.Line.encode r1 (infoBit .integer) ≠
      TDLean.Symbols.Line.encode r2 (infoBit .fractional) := by
  show 2 * r1 + 0 ≠ 2 * r2 + 1; omega

/-- ORACLE: number-systems/tdfloat_dot_encoding.v : dot_is_info_bit no_dot_is_integer_axis dot_uniquely_determines_axis -/
theorem dot_table :
    (∀ k, hasDot k = true ↔ infoBit k = 1) ∧ (∀ k, hasDot k = false ↔ infoBit k = 0) ∧
    (∀ k1 k2, hasDot k1 = hasDot k2 → k1 = k2) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k1 k2 => ?_⟩
  · cases k <;> decide
  · cases k <;> decide
  · cases k1 <;> cases k2 <;> decide

/-- ORACLE: number-systems/tdfloat_dot_encoding.v : tdfloat_integer_decode_perfect tdfloat_fractional_decode_perfect -/
theorem tdfloat_decode_perfect (k : TDKind) (rank : ℕ) :
    TDLean.Symbols.Line.encode rank (infoBit k) / 2 = rank ∧
      TDLean.Symbols.Line.encode rank (infoBit k) % 2 = infoBit k :=
  TDLean.Symbols.Line.halfstep_encoding_perfect rank _ (kind_info_bit_bounded k)

/-- ORACLE: number-systems/tdfloat_dot_encoding.v : tdfloat_encoding_injective -/
theorem tdfloat_encoding_injective (r1 r2 : ℕ) (k1 k2 : TDKind)
    (h : TDLean.Symbols.Line.encode r1 (infoBit k1) = TDLean.Symbols.Line.encode r2 (infoBit k2)) :
    r1 = r2 ∧ k1 = k2 := by
  obtain ⟨hr, hi⟩ := TDLean.Symbols.Line.encode_injective r1 r2 _ _ (kind_info_bit_bounded k1)
    (kind_info_bit_bounded k2) h
  refine ⟨hr, ?_⟩
  revert hi
  cases k1 <;> cases k2 <;> decide

/-- ORACLE: number-systems/octree_canonical_encoding.v : encode1D_injective -/
theorem encode1D_injective (r1 r2 i1 i2 : ℕ) (h1 : i1 ≤ 1) (h2 : i2 ≤ 1)
    (h : TDLean.Symbols.Line.encode r1 i1 = TDLean.Symbols.Line.encode r2 i2) :
    r1 = r2 ∧ i1 = i2 :=
  TDLean.Symbols.Line.encode_injective r1 r2 i1 i2 h1 h2 h

/-- ORACLE: number-systems/octree_canonical_encoding.v : halving_is_info_bit -/
theorem halving_is_info_bit (rank ib : ℕ) (h : ib ≤ 1) :
    TDLean.Symbols.Line.encode rank ib % 2 = ib :=
  (TDLean.Symbols.Line.halfstep_encoding_perfect rank ib h).2

/-- ORACLE: number-systems/octree_canonical_encoding.v : rank_is_tree_depth -/
theorem rank_is_tree_depth (rank ib : ℕ) (h : ib ≤ 1) :
    TDLean.Symbols.Line.encode rank ib / 2 = rank :=
  (TDLean.Symbols.Line.halfstep_encoding_perfect rank ib h).1

end DotEnc

/-! ## `BinarySearchOfMath.v`: bisection of `[0, 1]` over `ℚ` -/

namespace BinSearch

/-- ORACLE: number-systems/BinarySearchOfMath.v : Interval -/
structure QInterval where
  lo : ℚ
  hi : ℚ

/-- `mid`. -/
def mid (i : QInterval) : ℚ := (i.lo + i.hi) / 2

/-- `width`. -/
def width (i : QInterval) : ℚ := i.hi - i.lo

/-- `unit_I`. -/
def unitI : QInterval := ⟨0, 1⟩

/-- `Direction`. -/
inductive Direction
  | goLeft
  | goRight

/-- `bisect`. -/
def bisect (i : QInterval) : Direction → QInterval
  | .goLeft => ⟨i.lo, mid i⟩
  | .goRight => ⟨mid i, i.hi⟩

/-- `bisect_n`. -/
def bisectN : QInterval → List Direction → QInterval
  | i, [] => i
  | i, d :: rest => bisectN (bisect i d) rest

/-- `pow2_Q`. -/
def pow2Q : ℕ → ℚ
  | 0 => 1
  | n + 1 => 2 * pow2Q n

/-- ORACLE: number-systems/BinarySearchOfMath.v : unit_midpoint_is_half -/
theorem unit_midpoint_is_half : mid unitI = 1 / 2 := by norm_num [mid, unitI]

/-- ORACLE: number-systems/BinarySearchOfMath.v : unit_width -/
theorem unit_width : width unitI = 1 := by norm_num [width, unitI]

/-- ORACLE: number-systems/BinarySearchOfMath.v : bisect_halves_width -/
theorem bisect_halves_width (i : QInterval) (d : Direction) : width (bisect i d) = width i / 2 := by
  cases d <;> simp only [bisect, width, mid] <;> ring

/-- ORACLE: number-systems/BinarySearchOfMath.v : pow2_Q_pos -/
theorem pow2_Q_pos (n : ℕ) : 0 < pow2Q n := by
  induction n with
  | zero => show (0 : ℚ) < 1; norm_num
  | succ k ih => show (0 : ℚ) < 2 * pow2Q k; exact mul_pos (by norm_num) ih

/-- ORACLE: number-systems/BinarySearchOfMath.v : bisect_n_width -/
theorem bisect_n_width (path : List Direction) :
    ∀ i, width (bisectN i path) = width i / pow2Q path.length := by
  induction path with
  | nil => intro i; simp [bisectN, pow2Q]
  | cons d rest ih =>
    intro i
    rw [show bisectN i (d :: rest) = bisectN (bisect i d) rest from rfl, ih, bisect_halves_width,
      List.length_cons, show pow2Q (rest.length + 1) = 2 * pow2Q rest.length from rfl, div_div]

/-- ORACLE: number-systems/BinarySearchOfMath.v : unit_bisection_width absorption_is_bisection -/
theorem unit_bisection_width (path : List Direction) :
    width (bisectN unitI path) = 1 / pow2Q path.length := by
  rw [bisect_n_width, unit_width]

/-- ORACLE: number-systems/BinarySearchOfMath.v : binary_search_of_mathematics -/
theorem binary_search_of_mathematics :
    width unitI = 1 ∧ mid unitI = 1 / 2 ∧ (∀ i d, width (bisect i d) = width i / 2) ∧
      ∀ path, width (bisectN unitI path) = 1 / pow2Q path.length :=
  ⟨unit_width, unit_midpoint_is_half, bisect_halves_width, unit_bisection_width⟩

/-- Every bisection of a dyadic cell `[a/2ᵐ, (a+1)/2ᵐ]` is a dyadic cell. -/
theorem bisectN_dyadic (path : List Direction) : ∀ a m : ℕ, ∃ k n : ℕ,
    bisectN ⟨(a : ℚ) / pow2Q m, ((a : ℚ) + 1) / pow2Q m⟩ path =
      ⟨(k : ℚ) / pow2Q n, ((k : ℚ) + 1) / pow2Q n⟩ := by
  induction path with
  | nil => intro a m; exact ⟨a, m, rfl⟩
  | cons d rest ih =>
    intro a m
    have hP : pow2Q m ≠ 0 := ne_of_gt (pow2_Q_pos m)
    cases d with
    | goLeft =>
      obtain ⟨k, n, h⟩ := ih (2 * a) (m + 1)
      refine ⟨k, n, ?_⟩
      rw [← h]
      show bisectN (bisect _ .goLeft) rest = _
      congr 1
      simp only [bisect, mid, pow2Q, QInterval.mk.injEq]
      push_cast
      constructor <;> field_simp <;> ring
    | goRight =>
      obtain ⟨k, n, h⟩ := ih (2 * a + 1) (m + 1)
      refine ⟨k, n, ?_⟩
      rw [← h]
      show bisectN (bisect _ .goRight) rest = _
      congr 1
      simp only [bisect, mid, pow2Q, QInterval.mk.injEq]
      push_cast
      constructor <;> field_simp <;> ring

/-- ORACLE: number-systems/BinarySearchOfMath.v : midpoint_is_dyadic -- `Abort`ed there
  (the attempted witness `k = n = 1` only fits the empty path). -/
theorem midpoint_is_dyadic (path : List Direction) :
    ∃ k n : ℕ, mid (bisectN unitI path) = (k : ℚ) / pow2Q n := by
  obtain ⟨k, n, h⟩ := bisectN_dyadic path 0 0
  have hu : unitI = ⟨((0 : ℕ) : ℚ) / pow2Q 0, (((0 : ℕ) : ℚ) + 1) / pow2Q 0⟩ := by
    norm_num [unitI, pow2Q]
  refine ⟨2 * k + 1, n + 1, ?_⟩
  rw [hu, h]
  have hP : pow2Q n ≠ 0 := ne_of_gt (pow2_Q_pos n)
  simp only [mid, pow2Q]
  push_cast
  field_simp <;> ring

end BinSearch

/-! ## `tdfloat_ieee_resolution.v`: exact rationals vs. a rounding `fl`

TDFloat arithmetic is `ℚ` arithmetic, so its "theorems" are the field laws of `ℚ`. The IEEE
side is modelled by `Parameter fl` with two axioms; here `fl` is any function satisfying them. -/

namespace IEEE

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : Q_addition_associative tdfloat_addition_associative -/
theorem Q_addition_associative (a b c : ℚ) : a + b + c = a + (b + c) := add_assoc a b c

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : Q_multiplication_associative tdfloat_multiplication_associative -/
theorem Q_multiplication_associative (a b c : ℚ) : a * b * c = a * (b * c) := mul_assoc a b c

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : Q_addition_commutative -/
theorem Q_addition_commutative (a b : ℚ) : a + b = b + a := add_comm a b

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : tdfloat_distributive -/
theorem tdfloat_distributive (a b c : ℚ) : a * (b + c) = a * b + a * c := mul_add a b c

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : tdfloat_all_groupings_equal -/
theorem tdfloat_all_groupings_equal (a b c : ℚ) : a + b + c = a + (b + c) ∧ a + b + c = a + c + b :=
  ⟨add_assoc a b c, add_right_comm a b c⟩

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : one_tenth_plus_two_tenths_exact decimal_sum_left_assoc decimal_sum_right_assoc decimal_associativity_exact tdfloat_zero_point_one_plus_zero_point_two -/
theorem decimal_sums :
    (1 / 10 : ℚ) + 2 / 10 = 3 / 10 ∧ ((1 / 10 : ℚ) + 2 / 10) + 3 / 10 = 6 / 10 ∧
      (1 / 10 : ℚ) + (2 / 10 + 3 / 10) = 6 / 10 ∧
      ((1 / 10 : ℚ) + 2 / 10) + 3 / 10 = 1 / 10 + (2 / 10 + 3 / 10) := by
  norm_num

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : ieee_add_not_associative -- Admitted
  there; it follows from the file's two axioms on `fl` (identity on dyadics, moves `1/10`). If
  `fl`-addition were associative, `fl` would be periodic with period `e = fl(1/10) − 1/10 ≠ 0`,
  hence with the nonzero integer period `e.den · e = e.num`, contradicting `fl n = n ≠ fl 0`. -/
theorem ieee_add_not_associative (fl : ℚ → ℚ)
    (hD : ∀ x, TDLean.NumberTheory.CyclicDistance.IsDyadic x → fl x = x)
    (h10 : fl (1 / 10) ≠ 1 / 10) :
    ∃ a b c : ℚ, fl (fl (a + b) + c) ≠ fl (a + fl (b + c)) := by
  by_contra hne
  push_neg at hne
  have hdy : ∀ z : ℤ, fl z = z := fun z => hD z ⟨z, 0, by simp⟩
  have h0 : fl 0 = 0 := by simpa using hdy 0
  have idem : ∀ y, fl (fl y) = fl y := by
    intro y
    have := hne y 0 0
    simp only [add_zero, h0] at this
    exact this
  have key : ∀ b c, fl (fl b + c) = fl (b + c) := by
    intro b c
    have := hne 0 b c
    simp only [zero_add] at this
    rw [this, idem]
  have per : ∀ x, fl (x + (fl (1 / 10) - 1 / 10)) = fl x := by
    intro x
    have h := key (1 / 10) (x - 1 / 10)
    have e1 : fl (1 / 10) + (x - 1 / 10) = x + (fl (1 / 10) - 1 / 10) := by ring
    have e2 : (1 / 10 : ℚ) + (x - 1 / 10) = x := by ring
    rw [e1, e2] at h
    exact h
  have perN : ∀ n : ℕ, ∀ x, fl (x + n * (fl (1 / 10) - 1 / 10)) = fl x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have e : x + ((k + 1 : ℕ) : ℚ) * (fl (1 / 10) - 1 / 10) =
          (x + (k : ℚ) * (fl (1 / 10) - 1 / 10)) + (fl (1 / 10) - 1 / 10) := by
        push_cast; ring
      rw [e, per, ih]
  have hne0 : fl (1 / 10) - 1 / 10 ≠ 0 := sub_ne_zero.2 h10
  have hE := perN (fl (1 / 10) - 1 / 10).den 0
  have hnum : ((fl (1 / 10) - 1 / 10).den : ℚ) * (fl (1 / 10) - 1 / 10) =
      (fl (1 / 10) - 1 / 10).num := by
    rw [mul_comm]; exact Rat.mul_den_eq_num _
  rw [zero_add, hnum, hdy, h0] at hE
  have : (fl (1 / 10) - 1 / 10).num = 0 := by exact_mod_cast hE
  exact Rat.num_ne_zero.2 hne0 this

/-- ORACLE: number-systems/tdfloat_ieee_resolution.v : ieee_vs_tdfloat_structural_difference --
  the IEEE conjunct is the unfolding of `ieee_add` (reflexivity); the other is `add_assoc`. -/
theorem ieee_vs_tdfloat_structural_difference (fl : ℚ → ℚ) :
    (∀ a b c : ℚ, fl (fl (a + b) + c) = fl (fl (a + b) + c)) ∧
      ∀ a b c : ℚ, a + b + c = a + (b + c) :=
  ⟨fun _ _ _ => rfl, add_assoc⟩

end IEEE

/-! ## `GeometryInterval.v`: `(0, 1]` and `[0, 1]` in `ℝ`

The "contradiction" and "parallel lines meet" are the difference between `<` and `≤` at `0`. -/

namespace Geometry

/-- ORACLE: number-systems/GeometryInterval.v : affine_interval -/
abbrev affineInterval (x : ℝ) : Prop := 0 < x ∧ x ≤ 1

/-- ORACLE: number-systems/GeometryInterval.v : projective_interval -/
abbrev projectiveInterval (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- `parallel_family`. -/
abbrev parallelFamily (f : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → affineInterval (f n)) ∧ ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → f n < eps

/-- ORACLE: number-systems/GeometryInterval.v : affine_no_witness -/
theorem affine_no_witness : ¬ affineInterval 0 := fun h => lt_irrefl 0 h.1

/-- ORACLE: number-systems/GeometryInterval.v : affine_approach -/
theorem affine_approach (n : ℕ) (hn : 1 ≤ n) : affineInterval ((n : ℝ)⁻¹) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨inv_pos.2 (lt_of_lt_of_le zero_lt_one h1), inv_le_one_of_one_le₀ h1⟩

/-- ORACLE: number-systems/GeometryInterval.v : approach_vanishing -/
theorem approach_vanishing (eps : ℝ) (he : 0 < eps) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ)⁻¹ < eps ∧ affineInterval ((n : ℝ)⁻¹) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  refine ⟨n + 1, by omega, ?_, affine_approach (n + 1) (by omega)⟩
  calc ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) := by push_cast; ring
    _ < eps := hn

/-- ORACLE: number-systems/GeometryInterval.v : projective_witness_exists projective_inf_attained -/
theorem projective_witness_exists : projectiveInterval 0 := ⟨le_refl 0, zero_le_one⟩

/-- ORACLE: number-systems/GeometryInterval.v : affine_subset_projective -/
theorem affine_subset_projective (x : ℝ) (h : affineInterval x) : projectiveInterval x :=
  ⟨le_of_lt h.1, h.2⟩

/-- ORACLE: number-systems/GeometryInterval.v : projective_extension -/
theorem projective_extension (x : ℝ) : projectiveInterval x ↔ affineInterval x ∨ x = 0 := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h.1 with h0 | h0
    · exact Or.inr h0.symm
    · exact Or.inl ⟨h0, h.2⟩
  · rintro (h | rfl)
    · exact affine_subset_projective x h
    · exact projective_witness_exists

/-- ORACLE: number-systems/GeometryInterval.v : contradiction_both_hold -/
theorem contradiction_both_hold : ¬ affineInterval 0 ∧ projectiveInterval 0 :=
  ⟨affine_no_witness, projective_witness_exists⟩

/-- ORACLE: number-systems/GeometryInterval.v : affine_neq_projective -/
theorem affine_neq_projective : affineInterval ≠ projectiveInterval := fun h =>
  affine_no_witness (by rw [h]; exact projective_witness_exists)

/-- ORACLE: number-systems/GeometryInterval.v : agree_except_vanishing -/
theorem agree_except_vanishing (x : ℝ) (hx : x ≠ 0) : affineInterval x ↔ projectiveInterval x :=
  ⟨affine_subset_projective x, fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩⟩

/-- ORACLE: number-systems/GeometryInterval.v : projective_sup_attained -/
theorem projective_sup_attained : projectiveInterval 1 := ⟨zero_le_one, le_refl 1⟩

/-- ORACLE: number-systems/GeometryInterval.v : affine_one_witness_missing -/
theorem affine_one_witness_missing : affineInterval 1 ∧ ¬ affineInterval 0 :=
  ⟨⟨zero_lt_one, le_refl 1⟩, affine_no_witness⟩

/-- ORACLE: number-systems/GeometryInterval.v : projective_symmetric_witnesses -/
theorem projective_symmetric_witnesses : projectiveInterval 0 ∧ projectiveInterval 1 :=
  ⟨projective_witness_exists, projective_sup_attained⟩

/-- ORACLE: number-systems/GeometryInterval.v : projective_lub -/
theorem projective_lub : IsLUB (Set.Icc (0 : ℝ) 1) 1 := isLUB_Icc zero_le_one

/-- ORACLE: number-systems/GeometryInterval.v : projective_glb -/
theorem projective_glb :
    (∀ x, projectiveInterval x → 0 ≤ x) ∧
      (∀ lb : ℝ, (∀ x, projectiveInterval x → lb ≤ x) → lb ≤ 0) ∧ projectiveInterval 0 :=
  ⟨fun _ h => h.1, fun _ h => h 0 projective_witness_exists, projective_witness_exists⟩

/-- ORACLE: number-systems/GeometryInterval.v : closure_is_projective -/
theorem closure_is_projective : (fun x => affineInterval x ∨ x = 0) = projectiveInterval :=
  funext fun x => propext (projective_extension x).symm

/-- ORACLE: number-systems/GeometryInterval.v : unique_vanishing_point -/
theorem unique_vanishing_point (p : ℝ) (h : (fun x => affineInterval x ∨ x = p) = projectiveInterval) :
    p = 0 := by
  have h0 : affineInterval 0 ∨ (0 : ℝ) = p := cast (congrFun h 0).symm projective_witness_exists
  rcases h0 with h0 | h0
  · exact absurd h0 affine_no_witness
  · exact h0.symm

/-- ORACLE: number-systems/GeometryInterval.v : inv_nat_parallel -/
theorem inv_nat_parallel : parallelFamily (fun n => (n : ℝ)⁻¹) := by
  refine ⟨fun n hn => affine_approach n hn, fun eps he => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
  refine ⟨m + 1, fun n hn => ?_⟩
  have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc (n : ℝ)⁻¹ = 1 / (n : ℝ) := by ring
    _ ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le h2 h1
    _ < eps := hm

/-- ORACLE: number-systems/GeometryInterval.v : affine_parallels_dont_meet -/
theorem affine_parallels_dont_meet (f : ℕ → ℝ) (hf : parallelFamily f) :
    ¬ ∃ p, affineInterval p ∧ ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → |f n - p| < eps := by
  rintro ⟨p, hp, hlim⟩
  obtain ⟨N1, hN1⟩ := hlim (p / 2) (by linarith [hp.1])
  obtain ⟨N2, hN2⟩ := hf.2 (p / 2) (by linarith [hp.1])
  have h1 := hN1 (max N1 N2) (le_max_left _ _)
  have h2 := hN2 (max N1 N2) (le_max_right _ _)
  rw [abs_lt] at h1
  linarith [h1.1]

/-- ORACLE: number-systems/GeometryInterval.v : projective_parallels_meet -/
theorem projective_parallels_meet (f : ℕ → ℝ) (hf : parallelFamily f) :
    ∃ p, projectiveInterval p ∧ ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → |f n - p| < eps := by
  refine ⟨0, projective_witness_exists, fun eps he => ?_⟩
  obtain ⟨N, hN⟩ := hf.2 eps he
  refine ⟨max N 1, fun n hn => ?_⟩
  have hpos := (hf.1 n (le_trans (le_max_right _ _) hn)).1
  rw [sub_zero, abs_of_pos hpos]
  exact hN n (le_trans (le_max_left _ _) hn)

end Geometry

/-! ## `NatInterval.v` and `IntervalEquiv.v`

Rocq's `Axiom classic_nat` (excluded middle) and `IntervalEquiv.v`'s `Axiom
predicate_extensionality` are, in Lean, `Classical.em` and `funext` + `propext`. -/

namespace NatInterval

/-- ORACLE: number-systems/NatInterval.v : nat_in_interval -/
abbrev natInInterval (n : ℕ) : Prop := 0 < (n : ℝ) ∧ (n : ℝ) ≤ 1

/-- ORACLE: number-systems/NatInterval.v : INR_lt_1 -/
theorem INR_lt_1 (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) > 1 := Nat.one_lt_cast.2 (by omega)

/-- ORACLE: number-systems/NatInterval.v : zero_not_in_interval -/
theorem zero_not_in_interval : ¬ natInInterval 0 := by
  rintro ⟨h, -⟩
  simp at h

/-- ORACLE: number-systems/NatInterval.v : one_in_interval -/
theorem one_in_interval : natInInterval 1 := ⟨by norm_num, by norm_num⟩

/-- ORACLE: number-systems/NatInterval.v : ge2_not_in_interval -/
theorem ge2_not_in_interval (n : ℕ) (hn : 2 ≤ n) : ¬ natInInterval n :=
  fun h => not_le.2 (INR_lt_1 n hn) h.2

/-- ORACLE: number-systems/NatInterval.v : nat_in_interval_iff_one nat_real_interval_agree -/
theorem nat_in_interval_iff_one : ∀ n : ℕ, natInInterval n ↔ n = 1
  | 0 => ⟨fun h => absurd h zero_not_in_interval, fun h => absurd h (by decide)⟩
  | 1 => ⟨fun _ => rfl, fun _ => one_in_interval⟩
  | n + 2 => ⟨fun h => absurd h (ge2_not_in_interval (n + 2) (by omega)),
      fun h => absurd h (by omega)⟩

/-- ORACLE: number-systems/NatInterval.v : nat_pred_extensionality -/
theorem nat_pred_extensionality (P Q : ℕ → Prop) (h : ∀ n, P n ↔ Q n) : P = Q :=
  funext fun n => propext (h n)

/-- `nat_pred_empty`. -/
abbrev predEmpty : ℕ → Prop := fun _ => False
/-- `nat_pred_full`. -/
abbrev predFull : ℕ → Prop := fun _ => True
/-- `nat_pred_complement`. -/
abbrev predCompl (P : ℕ → Prop) : ℕ → Prop := fun n => ¬ P n
/-- `nat_pred_inter`. -/
abbrev predInter (P Q : ℕ → Prop) : ℕ → Prop := fun n => P n ∧ Q n
/-- `nat_pred_union`. -/
abbrev predUnion (P Q : ℕ → Prop) : ℕ → Prop := fun n => P n ∨ Q n

/-- The Boolean-algebra identities of the file, for all predicates on `ℕ`.
  ORACLE: number-systems/NatInterval.v : nat_inter_idempotent nat_union_idempotent nat_inter_full_r nat_union_empty_r nat_inter_empty_r nat_union_full_r nat_union_complement nat_inter_complement nat_inter_comm nat_union_comm -/
theorem nat_pred_algebra (P Q : ℕ → Prop) :
    predInter P P = P ∧ predUnion P P = P ∧ predInter P predFull = P ∧
    predUnion P predEmpty = P ∧ predInter P predEmpty = predEmpty ∧
    predUnion P predFull = predFull ∧ predUnion P (predCompl P) = predFull ∧
    predInter P (predCompl P) = predEmpty ∧ predInter P Q = predInter Q P ∧
    predUnion P Q = predUnion Q P :=
  ⟨funext fun _ => propext ⟨fun h => And.left h, fun h => And.intro h h⟩,
    funext fun _ => propext ⟨fun h => Or.elim h id id, fun h => Or.inl h⟩,
    funext fun _ => propext ⟨fun h => And.left h, fun h => And.intro h trivial⟩,
    funext fun _ => propext ⟨fun h => Or.elim h id False.elim, fun h => Or.inl h⟩,
    funext fun _ => propext ⟨fun h => And.right h, fun h => False.elim h⟩,
    funext fun _ => propext ⟨fun _ => trivial, fun _ => Or.inr trivial⟩,
    funext fun n => propext ⟨fun _ => trivial, fun _ => Classical.em (P n)⟩,
    funext fun _ => propext ⟨fun h => (And.right h) (And.left h), fun h => False.elim h⟩,
    funext fun _ => propext ⟨fun h => And.intro (And.right h) (And.left h),
      fun h => And.intro (And.right h) (And.left h)⟩,
    funext fun _ => propext ⟨fun h => Or.symm h, fun h => Or.symm h⟩⟩

/-- ORACLE: number-systems/NatInterval.v : nat_interval_equiv -/
theorem nat_interval_equiv (n : ℕ) : (1 ≤ n ∧ n ≤ 1) ↔ n = 1 :=
  ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩

/-- ORACLE: number-systems/NatInterval.v : nat_interval_eq_pred -/
theorem nat_interval_eq_pred : (fun n : ℕ => 1 ≤ n ∧ n ≤ 1) = (fun n => n = 1) :=
  funext fun n => propext (nat_interval_equiv n)

/-- ORACLE: number-systems/IntervalEquiv.v : interval_predicates_equiv -/
theorem interval_predicates_equiv (x : ℝ) : (0 < x ∧ x ≤ 1) ↔ (¬ x ≤ 0 ∧ x ≤ 1) :=
  ⟨fun h => ⟨not_le.2 h.1, h.2⟩, fun h => ⟨not_le.1 h.1, h.2⟩⟩

/-- ORACLE: number-systems/IntervalEquiv.v : interval_predicates_eq -- Rocq uses `Axiom
  predicate_extensionality`; here `funext` and `propext`. -/
theorem interval_predicates_eq : (fun x : ℝ => 0 < x ∧ x ≤ 1) = (fun x => ¬ x ≤ 0 ∧ x ≤ 1) :=
  funext fun x => propext (interval_predicates_equiv x)

end NatInterval

end TDLean.NumberTheory.CoqCover3
