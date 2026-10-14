/-
  TDLean.Omega.DirectSum -- block-diagonal (direct sum) algorithms and substitution.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  The asymptotic sum inequality is about algorithms that compute SEVERAL independent
  matrix products at once, sharing their multiplications. Here such an algorithm is an
  approximate algorithm on block formats `(S × I, S × J, S × L)` that is correct on
  BLOCK-DIAGONAL inputs and outputs (`ApproxValidBD`): copy `c ∈ S` multiplies the `c`-th
  diagonal blocks.

  * `ApproxValidBD.restrictBD` -- restrict copies and inner formats along injections;
  * `kronBD`, `ApproxValidBD.kronBD` -- the Kronecker product of two direct-sum algorithms
    is one, for the product copy set and product format (error degrees add);
  * `unitBD a` -- `a` independent scalar products with `a` multiplications;
  * `exists_powBD` -- Kronecker powers: s^N copies of ⟨n^N⟩ with r^N products;
  * `subst`, `ApproxValidBD.subst` -- SUBSTITUTION: run an exact algorithm for ⟨q⟩ whose
    |ι| products are block products, computing those |ι| block products with one
    direct-sum algorithm whose copies are indexed by ι.
-/
import TDLean.Omega.Border

namespace TDLean.Omega

open Finset Function Polynomial

variable {K : Type*} [CommRing K]

/-- `(X^h d + X^(h+1) q)(X^h' d' + X^(h'+1) q') = X^(h+h') d d' + X^(h+h'+1)(…)`. -/
theorem approxForm_mul (h h' : ℕ) (d d' q q' : K[X]) :
    (X ^ h * d + X ^ (h + 1) * q) * (X ^ h' * d' + X ^ (h' + 1) * q') =
      X ^ (h + h') * (d * d') + X ^ (h + h' + 1) * (d * q' + q * d' + X * q * q') := by
  ring

namespace Alg

variable {S S' I J L I' J' L' σ σ' : Type*} [Fintype σ] [Fintype σ']
variable [DecidableEq S] [DecidableEq S'] [DecidableEq I] [DecidableEq J] [DecidableEq L]
variable [DecidableEq I'] [DecidableEq J'] [DecidableEq L']

/-- A direct-sum algorithm: correct (to order ε^h) on block-diagonal entries. -/
def ApproxValidBD (D : Alg K[X] (S × I) (S × J) (S × L) σ) (h : ℕ) : Prop :=
  ∀ (i : S × I) (j j' : S × J) (l : S × L) (a : S × I) (b : S × L),
    i.1 = j.1 → j'.1 = l.1 → a.1 = b.1 →
    ∃ q : K[X], D.bsum i j j' l a b =
      X ^ h * (if j = j' ∧ i = a ∧ l = b then 1 else 0) + X ^ (h + 1) * q

/-- Restrict a direct-sum algorithm along injections of the copies and inner formats. -/
def restrictBD (fS : S' → S) (fI : I' → I) (fJ : J' → J) (fL : L' → L)
    (D : Alg K[X] (S × I) (S × J) (S × L) σ) : Alg K[X] (S' × I') (S' × J') (S' × L') σ :=
  D.restrict (Prod.map fS fI) (Prod.map fS fJ) (Prod.map fS fL)

theorem ApproxValidBD.restrictBD {D : Alg K[X] (S × I) (S × J) (S × L) σ} {h : ℕ}
    (hD : D.ApproxValidBD h) {fS : S' → S} {fI : I' → I} {fJ : J' → J} {fL : L' → L}
    (hS : Injective fS) (hI : Injective fI) (hJ : Injective fJ) (hL : Injective fL) :
    (D.restrictBD fS fI fJ fL).ApproxValidBD h := by
  intro i j j' l a b h1 h2 h3
  obtain ⟨q, hq⟩ := hD (Prod.map fS fI i) (Prod.map fS fJ j) (Prod.map fS fJ j')
    (Prod.map fS fL l) (Prod.map fS fI a) (Prod.map fS fL b)
    (by simp [h1]) (by simp [h2]) (by simp [h3])
  refine ⟨q, ?_⟩
  have e1 := (hS.prodMap hI).eq_iff (a := i) (b := a)
  have e2 := (hS.prodMap hJ).eq_iff (a := j) (b := j')
  have e3 := (hS.prodMap hL).eq_iff (a := l) (b := b)
  simpa only [restrictBD, e1, e2, e3] using hq

/-- The Kronecker product of two direct-sum algorithms, rearranged so that copies pair with
    copies and inner indices with inner indices. -/
noncomputable def kronBD (D : Alg K[X] (S × I) (S × J) (S × L) σ)
    (E : Alg K[X] (S' × I') (S' × J') (S' × L') σ') :
    Alg K[X] ((S × S') × (I × I')) ((S × S') × (J × J')) ((S × S') × (L × L')) (σ × σ') :=
  (D.kron E).restrict (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))) (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))

theorem ApproxValidBD.kronBD {D : Alg K[X] (S × I) (S × J) (S × L) σ}
    {E : Alg K[X] (S' × I') (S' × J') (S' × L') σ'} {h h' : ℕ}
    (hD : D.ApproxValidBD h) (hE : E.ApproxValidBD h') :
    (D.kronBD E).ApproxValidBD (h + h') := by
  rintro ⟨⟨c1, c1'⟩, i, i'⟩ ⟨⟨c2, c2'⟩, j, j'⟩ ⟨⟨c3, c3'⟩, k, k'⟩ ⟨⟨c4, c4'⟩, l, l'⟩
    ⟨⟨c5, c5'⟩, a, a'⟩ ⟨⟨c6, c6'⟩, b, b'⟩ h1 h2 h3
  simp only [Prod.mk.injEq] at h1 h2 h3
  obtain ⟨q, hq⟩ := hD (c1, i) (c2, j) (c3, k) (c4, l) (c5, a) (c6, b) h1.1 h2.1 h3.1
  obtain ⟨q', hq'⟩ := hE (c1', i') (c2', j') (c3', k') (c4', l') (c5', a') (c6', b')
    h1.2 h2.2 h3.2
  set d : K[X] := if (c2, j) = (c3, k) ∧ (c1, i) = (c5, a) ∧ (c4, l) = (c6, b) then 1 else 0
  set d' : K[X] := if (c2', j') = (c3', k') ∧ (c1', i') = (c5', a') ∧ (c4', l') = (c6', b')
    then 1 else 0
  have hdd : (if ((c2, c2'), j, j') = ((c3, c3'), k, k') ∧ ((c1, c1'), i, i') = ((c5, c5'), a, a') ∧
      ((c4, c4'), l, l') = ((c6, c6'), b, b') then (1 : K[X]) else 0) = d * d' := by
    simp only [d, d', Prod.mk.injEq]
    split_ifs <;> simp_all
  refine ⟨d * q' + q * d' + X * q * q', ?_⟩
  have hk : (D.kronBD E).bsum ((c1, c1'), i, i') ((c2, c2'), j, j') ((c3, c3'), k, k')
      ((c4, c4'), l, l') ((c5, c5'), a, a') ((c6, c6'), b, b') =
      D.bsum (c1, i) (c2, j) (c3, k) (c4, l) (c5, a) (c6, b) *
        E.bsum (c1', i') (c2', j') (c3', k') (c4', l') (c5', a') (c6', b') :=
    bsum_kron D E _ _ _ _ _ _ _ _ _ _ _ _
  rw [hk, hq, hq', approxForm_mul, hdd]

/-- `a` independent scalar products, `a` multiplications: copy `c` is product `c`. -/
noncomputable def unitBD (a : ℕ) :
    Alg K[X] (Fin a × Fin 1) (Fin a × Fin 1) (Fin a × Fin 1) (Fin a) :=
  ⟨fun t i j => if i.1 = t ∧ j.1 = t then 1 else 0,
   fun t j l => if j.1 = t ∧ l.1 = t then 1 else 0,
   fun t x y => if x.1 = t ∧ y.1 = t then 1 else 0⟩

theorem unitBD_valid (a : ℕ) : (unitBD (K := K) a).ApproxValidBD 0 := by
  rintro ⟨c1, i⟩ ⟨c2, j⟩ ⟨c3, k⟩ ⟨c4, l⟩ ⟨c5, x⟩ ⟨c6, y⟩ h1 h2 h3
  simp only at h1 h2 h3
  subst h1 h2 h3
  refine ⟨0, ?_⟩
  simp only [bsum, unitBD, Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k, Fin.eq_zero l,
    Fin.eq_zero x, Fin.eq_zero y, and_self, Prod.mk.injEq, and_true, pow_zero,
    mul_zero, add_zero, mul_ite, mul_one]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> simp_all

/-! ## Substitution -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Run the exact algorithm `A` (terms ι) on blocks, computing its |ι| block products with
    the direct-sum algorithm `E` whose copies are indexed by ι. -/
noncomputable def subst (A : Alg K I J L ι) (E : Alg K[X] (ι × I') (ι × J') (ι × L') σ) :
    Alg K[X] (I × I') (J × J') (L × L') σ :=
  ⟨fun s i j => ∑ t, C (A.U t i.1 j.1) * E.U s (t, i.2) (t, j.2),
   fun s j l => ∑ t, C (A.V t j.1 l.1) * E.V s (t, j.2) (t, l.2),
   fun s a b => ∑ t, C (A.W t a.1 b.1) * E.W s (t, a.2) (t, b.2)⟩

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq I'] [DecidableEq J']
  [DecidableEq L'] [DecidableEq ι] in
theorem bsum_subst (A : Alg K I J L ι) (E : Alg K[X] (ι × I') (ι × J') (ι × L') σ)
    (i : I × I') (j j' : J × J') (l : L × L') (a : I × I') (b : L × L') :
    (A.subst E).bsum i j j' l a b =
      ∑ t'', ∑ t', ∑ t, C (A.U t i.1 j.1 * A.V t' j'.1 l.1 * A.W t'' a.1 b.1) *
        E.bsum (t, i.2) (t, j.2) (t', j'.2) (t', l.2) (t'', a.2) (t'', b.2) := by
  simp only [bsum, subst, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t'' _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul]
  ring

omit [Fintype ι] in
/-- The block-diagonal delta factors: same copy everywhere, then the inner delta. -/
theorem delta_blocks {R : Type*} [Semiring R] (t t' t'' : ι) (x c : I') (y y' : J') (z d : L') :
    (if (t, y) = (t', y') ∧ (t, x) = (t'', c) ∧ (t', z) = (t'', d) then (1 : R) else 0) =
      if t' = t then (if t'' = t then (if y = y' ∧ x = c ∧ z = d then 1 else 0) else 0) else 0 := by
  by_cases h1 : t' = t
  · subst h1
    by_cases h2 : t'' = t'
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- **Substitution.** An exact algorithm for (I, J, L) with terms ι, and a direct-sum
    algorithm with copies ι for (I', J', L'), give an approximate algorithm for the
    product format (I×I', J×J', L×L') with the direct-sum algorithm's products. -/
theorem ApproxValidBD.subst {A : Alg K I J L ι} (hA : A.Valid)
    {E : Alg K[X] (ι × I') (ι × J') (ι × L') σ} {h : ℕ} (hE : E.ApproxValidBD h) :
    (A.subst E).ApproxValid h := by
  rintro ⟨i, x⟩ ⟨j, y⟩ ⟨j', y'⟩ ⟨l, z⟩ ⟨a, c⟩ ⟨b, d⟩
  choose qE hqE using hE
  have hq : ∀ t t' t'' : ι, E.bsum (t, x) (t, y) (t', y') (t', z) (t'', c) (t'', d) =
      X ^ h * (if t' = t then (if t'' = t then
        (if y = y' ∧ x = c ∧ z = d then 1 else 0) else 0) else 0) +
      X ^ (h + 1) * qE (t, x) (t, y) (t', y') (t', z) (t'', c) (t'', d) rfl rfl rfl := by
    intro t t' t''
    rw [hqE (t, x) (t, y) (t', y') (t', z) (t'', c) (t'', d) rfl rfl rfl, delta_blocks]
  refine ⟨∑ t'', ∑ t', ∑ t, C (A.U t i j * A.V t' j' l * A.W t'' a b) *
    qE (t, x) (t, y) (t', y') (t', z) (t'', c) (t'', d) rfl rfl rfl, ?_⟩
  rw [bsum_subst]
  simp only [hq, mul_add, Finset.sum_add_distrib]
  congr 1
  · -- the leading term collapses to t = t' = t''
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hAv : ∑ t, A.U t i j * A.V t j' l * A.W t a b =
        if j = j' ∧ i = a ∧ l = b then 1 else 0 := hA i j j' l a b
    by_cases hi : y = y' ∧ x = c ∧ z = d
    · simp only [hi, and_self, if_true, mul_one]
      rw [← Finset.sum_mul, ← map_sum, hAv]
      obtain ⟨rfl, rfl, rfl⟩ := hi
      by_cases ho : j = j' ∧ i = a ∧ l = b
      · rw [if_pos ho, if_pos (by simp [ho])]; simp
      · rw [if_neg ho, if_neg (by simp only [Prod.mk.injEq]; tauto)]; simp
    · simp only [hi, if_false, Finset.sum_const_zero]
      rw [if_neg (by simp only [Prod.mk.injEq]; tauto)]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun t' _ =>
      Finset.sum_congr rfl fun t _ => by ring

end Alg

end TDLean.Omega
