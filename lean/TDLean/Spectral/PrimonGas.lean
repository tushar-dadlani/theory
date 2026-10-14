/-
  TDLean.Spectral.PrimonGas

  ORACLE: spectral-theory/PrimonGas.v

  What the Rocq file proves (over `Q`, with setoid equality `==`). With `qpow x k = x^k`,
  `qsum`/`qprod` the sum/product of a list, `psum x K = ∑_{k<K} x^k`,
  `weight xs ks = ∏ᵢ xsᵢ^ksᵢ` and `gstates xs K` the list of all occupation vectors
  `ks ∈ {0,…,K-1}^{|xs|}`:
  * `euler_product`: `∑_{ks ∈ gstates xs K} weight xs ks = ∏_{x ∈ xs} psum x K`
    (distributivity of a finite product over finite sums);
  * `geom_closed`: `(1 - x) · psum x K = 1 - x^K`;
  * `qpow_add`, `energy_additive` (the weighted sum `∑ eᵢ kᵢ` is additive in `k`),
    `euler_two_modes` (the case `|xs| = 2`), and list-sum bookkeeping lemmas.
  Everything is a finite algebraic identity over `ℚ`; it holds verbatim over any
  commutative semiring (`euler_product_comm` below states it for every `CommSemiring`).

  mathlib identifications.
  * `qpow_eq_pow`, `qpow_eq_powersHom`: `qpow x` is the monoid hom `powersHom ℚ x`
    (`Multiplicative ℕ →* ℚ`), which is what `qpow_add` says.
  * `qsum_eq_sum`, `qprod_eq_prod`: `List.sum` / `List.prod`.
  * `psum_eq_geom_sum`: `psum x K = ∑ i ∈ range K, x ^ i`; `geom_closed` is
    `mul_neg_geom_sum`.
  * `euler_product_piFinset`: the same identity in mathlib's form, `Finset.prod_univ_sum`
    over `Fintype.piFinset`; `card_gstates` counts the states (`K ^ |xs|`).
  * `energyHom e : (Fin n → ℕ) →+ ℚ` and `energy_ofFn`: `energy` is this additive map
    read on lists, so `energy_additive` is `map_add`.

  Findings.
  * Correct as stated. Nothing in the file involves primes, `p^{-s}` or ζ: the fugacities
    `xs` are arbitrary rationals. The "Euler product for ζ" reading is interpretation; the
    content is the finite distributive law.
  * Axioms: the Rocq file is "Closed under the global context". The Lean statements over
    `ℚ` report `propext`/`Classical.choice`/`Quot.sound` (mathlib's field structure on `ℚ`),
    i.e. tier L1 of LEDGER.md §2 — weaker on axioms than the Rocq original.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.PrimonGas

open Finset

/-! ## 1. Rational powers and list sums/products -/

/-- ORACLE: spectral-theory/PrimonGas.v : qpow. -/
def qpow (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => x * qpow x k

theorem qpow_eq_pow (x : ℚ) (k : ℕ) : qpow x k = x ^ k := by
  induction k with
  | zero => simp [qpow]
  | succ k ih => simp [qpow, ih, pow_succ, mul_comm]

/-- `qpow x` is the monoid hom `powersHom ℚ x : Multiplicative ℕ →* ℚ`. -/
theorem qpow_eq_powersHom (x : ℚ) (k : ℕ) :
    qpow x k = powersHom ℚ x (Multiplicative.ofAdd k) := by
  simp [qpow_eq_pow]

/-- ORACLE: spectral-theory/PrimonGas.v : qpow_add. `x^(a+b) = x^a · x^b`. -/
theorem qpow_add (x : ℚ) (a b : ℕ) : qpow x (a + b) = qpow x a * qpow x b := by
  simp [qpow_eq_pow, pow_add]

/-- ORACLE: spectral-theory/PrimonGas.v : qsum. -/
def qsum : List ℚ → ℚ
  | [] => 0
  | a :: r => a + qsum r

/-- ORACLE: spectral-theory/PrimonGas.v : qprod. -/
def qprod : List ℚ → ℚ
  | [] => 1
  | a :: r => a * qprod r

theorem qsum_eq_sum (l : List ℚ) : qsum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [qsum, ih]

theorem qprod_eq_prod (l : List ℚ) : qprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [qprod, ih]

/-- ORACLE: spectral-theory/PrimonGas.v : qsum_app. -/
theorem qsum_app (l1 l2 : List ℚ) : qsum (l1 ++ l2) = qsum l1 + qsum l2 := by
  simp [qsum_eq_sum]

/-- ORACLE: spectral-theory/PrimonGas.v : qsum_map_scale_l. -/
theorem qsum_map_scale_l {A : Type*} (c : ℚ) (f : A → ℚ) (l : List A) :
    qsum (l.map fun a => c * f a) = c * qsum (l.map f) := by
  induction l with
  | nil => simp [qsum]
  | cons a l ih => simp only [List.map_cons, qsum, ih]; ring

/-- ORACLE: spectral-theory/PrimonGas.v : qsum_map_scale_r. -/
theorem qsum_map_scale_r {A : Type*} (c : ℚ) (f : A → ℚ) (l : List A) :
    qsum (l.map fun a => f a * c) = qsum (l.map f) * c := by
  induction l with
  | nil => simp [qsum]
  | cons a l ih => simp only [List.map_cons, qsum, ih]; ring

/-- ORACLE: spectral-theory/PrimonGas.v : qsum_map_ext. (Over Lean's `ℚ` the setoid
equality `==` is `=`, so this is congruence.) -/
theorem qsum_map_ext {A : Type*} (f g : A → ℚ) (l : List A) (H : ∀ a, f a = g a) :
    qsum (l.map f) = qsum (l.map g) := by
  rw [funext H]

/-- ORACLE: spectral-theory/PrimonGas.v : qsum_map_flat_map. -/
theorem qsum_map_flat_map {A B : Type*} (g : B → ℚ) (h : A → List B) (L : List A) :
    qsum ((L.flatMap h).map g) = qsum (L.map fun a => qsum ((h a).map g)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, qsum_app, ih,
      List.map_cons, qsum]

/-! ## 2. Single-mode partition function -/

/-- ORACLE: spectral-theory/PrimonGas.v : psum. (`seq 0 K` is `List.range K`.) -/
def psum (x : ℚ) (K : ℕ) : ℚ := qsum ((List.range K).map (qpow x))

theorem psum_eq_geom_sum (x : ℚ) (K : ℕ) : psum x K = ∑ i ∈ range K, x ^ i := by
  simp only [psum, qsum_eq_sum, funext (qpow_eq_pow x)]
  induction K with
  | zero => simp
  | succ K ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- ORACLE: spectral-theory/PrimonGas.v : psum_rec. -/
theorem psum_rec (x : ℚ) (K : ℕ) : psum x (K + 1) = psum x K + qpow x K := by
  simp [psum_eq_geom_sum, Finset.sum_range_succ, qpow_eq_pow]

/-- ORACLE: spectral-theory/PrimonGas.v : geom_closed. `(1 - x) · ∑_{k<K} x^k = 1 - x^K`;
this is mathlib's `mul_neg_geom_sum`. -/
theorem geom_closed (x : ℚ) (K : ℕ) : (1 - x) * psum x K = 1 - qpow x K := by
  rw [psum_eq_geom_sum, qpow_eq_pow, mul_neg_geom_sum]

/-! ## 3. Occupation states and the Boltzmann weight -/

/-- ORACLE: spectral-theory/PrimonGas.v : weight. -/
def weight : List ℚ → List ℕ → ℚ
  | x :: xs', k :: ks' => qpow x k * weight xs' ks'
  | _, _ => 1

/-- ORACLE: spectral-theory/PrimonGas.v : gstates. -/
def gstates : List ℚ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | _ :: xs', K => (List.range K).flatMap fun k => (gstates xs' K).map (List.cons k)

/-- There are `K ^ |xs|` occupation states. -/
theorem card_gstates (xs : List ℚ) (K : ℕ) : (gstates xs K).length = K ^ xs.length := by
  induction xs with
  | nil => simp [gstates]
  | cons x xs ih =>
    simp [gstates, List.length_flatMap, ih, pow_succ, mul_comm]

/-- ORACLE: spectral-theory/PrimonGas.v : inner_factor. -/
theorem inner_factor (x : ℚ) (xs' : List ℚ) (K k : ℕ) :
    qsum (((gstates xs' K).map (List.cons k)).map (weight (x :: xs')))
      = qpow x k * qsum ((gstates xs' K).map (weight xs')) := by
  rw [List.map_map, ← qsum_map_scale_l]
  rfl

/-! ## 4. The Euler product -/

/-- ORACLE: spectral-theory/PrimonGas.v : euler_product. Sum over all occupation states
of the weight = product over modes of the single-mode partition functions. -/
theorem euler_product (xs : List ℚ) (K : ℕ) :
    qsum ((gstates xs K).map (weight xs)) = qprod (xs.map fun x => psum x K) := by
  induction xs with
  | nil => simp [gstates, weight, qsum, qprod]
  | cons x xs' ih =>
    simp only [gstates]
    rw [qsum_map_flat_map, qsum_map_ext _ _ _ (fun k => inner_factor x xs' K k),
      qsum_map_scale_r]
    simp only [List.map_cons, qprod, ← ih]
    rfl

/-- The same identity in mathlib's form (`Finset.prod_univ_sum` over `Fintype.piFinset`):
for fugacities `x : Fin n → ℚ`, the sum over `k ∈ {0,…,K-1}^n` of `∏ᵢ xᵢ^{kᵢ}` is
`∏ᵢ ∑_{k<K} xᵢ^k`. -/
theorem euler_product_piFinset {n : ℕ} (x : Fin n → ℚ) (K : ℕ) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin n => range K), ∏ i, x i ^ k i
      = ∏ i, psum (x i) K := by
  simp only [psum_eq_geom_sum]
  exact (Finset.prod_univ_sum (fun _ => range K) (fun i k => x i ^ k)).symm

/-- The Euler-product identity holds in every commutative semiring (nothing about `ℚ`
is used). -/
theorem euler_product_comm {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) (K : ℕ) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin n => range K), ∏ i, x i ^ k i
      = ∏ i, ∑ j ∈ range K, x i ^ j :=
  (Finset.prod_univ_sum (fun _ => range K) (fun i k => x i ^ k)).symm

/-! ## 5. The energy side is linear -/

/-- ORACLE: spectral-theory/PrimonGas.v : ladd. -/
def ladd : List ℕ → List ℕ → List ℕ
  | k :: r, k' :: r' => (k + k') :: ladd r r'
  | _, _ => []

/-- ORACLE: spectral-theory/PrimonGas.v : energy. -/
def energy : List ℚ → List ℕ → ℚ
  | e :: es', k :: ks' => e * (k : ℚ) + energy es' ks'
  | _, _ => 0

/-- ORACLE: spectral-theory/PrimonGas.v : energy_additive. -/
theorem energy_additive (es : List ℚ) (ks ks' : List ℕ) (Hk : ks.length = es.length)
    (Hk' : ks'.length = es.length) :
    energy es (ladd ks ks') = energy es ks + energy es ks' := by
  induction es generalizing ks ks' with
  | nil => cases ks <;> cases ks' <;> simp [energy]
  | cons e es' ih =>
    match ks, ks' with
    | k :: r, k' :: r' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at Hk Hk'
      simp only [ladd, energy, ih r r' Hk Hk']
      push_cast; ring

/-- The energy as an additive map `(Fin n → ℕ) →+ ℚ`, `k ↦ ∑ᵢ eᵢ kᵢ`. -/
def energyHom {n : ℕ} (e : Fin n → ℚ) : (Fin n → ℕ) →+ ℚ where
  toFun k := ∑ i, e i * (k i : ℚ)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

/-- `energy` on lists of equal length is `energyHom` (so `energy_additive` is `map_add`). -/
theorem energy_ofFn {n : ℕ} (e : Fin n → ℚ) (k : Fin n → ℕ) :
    energy (List.ofFn e) (List.ofFn k) = energyHom e k := by
  induction n with
  | zero => simp [energy, energyHom]
  | succ n ih =>
    simp only [List.ofFn_succ, energy, ih]
    simp [energyHom, Fin.sum_univ_succ]

/-! ## 6. Two modes -/

/-- ORACLE: spectral-theory/PrimonGas.v : euler_two_modes. -/
theorem euler_two_modes (x y : ℚ) (K : ℕ) :
    qsum ((gstates [x, y] K).map (weight [x, y])) = psum x K * psum y K := by
  rw [euler_product]; simp [qprod]

/-- ORACLE: spectral-theory/PrimonGas.v : primon_gas. The conjunction of the five results
above. -/
theorem primon_gas :
    (∀ xs K, qsum ((gstates xs K).map (weight xs)) = qprod (xs.map fun x => psum x K)) ∧
    (∀ x K, (1 - x) * psum x K = 1 - qpow x K) ∧
    (∀ x a b, qpow x (a + b) = qpow x a * qpow x b) ∧
    (∀ es ks ks', List.length ks = List.length es → List.length ks' = List.length es →
        energy es (ladd ks ks') = energy es ks + energy es ks') ∧
    (∀ x y K, qsum ((gstates [x, y] K).map (weight [x, y])) = psum x K * psum y K) :=
  ⟨euler_product, geom_closed, qpow_add, energy_additive, euler_two_modes⟩

end TDLean.Spectral.PrimonGas
