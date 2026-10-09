/-
  TDLean.Omega.Border -- approximate algorithms, border rank, and Bini's theorem (L4, part 1).

  NOT a cross-verification file and NOT imported by TDLean.lean.

  An APPROXIMATE algorithm has coefficients that are polynomials in a formal ε (here `X`
  in `K[X]`) and computes the product only up to a power of ε:

      Σ_t U_t V_t W_t  =  ε^h · δ  +  ε^(h+1) · (anything)        (`ApproxValid A h`)

  Its number of products is a BORDER RANK bound. Bini, Capovani, Lotti and Romani (1979)
  found such algorithms with fewer products than any exact one; Bini (1980) proved they
  bound ω all the same. This file proves that, for every field K:

  * approximate validity survives reindexing, restriction, rotation (`cyc`) and the
    Kronecker product, where the error degrees ADD (`ApproxValid.kron`);
  * `degen`: reading off the coefficient of ε^h turns an approximate algorithm with r
    products and error degree h into an exact one with r·(h+1)² products;
  * **Bini's theorem** (`omega_le_logb_approx`): an approximate algorithm with r products
    for k×k gives ω ≤ log_k r. Kronecker powers have r^N products and error degree N·h,
    so `R(k^N) ≤ r^N·(Nh+1)²`, and the polynomial overhead vanishes as N → ∞.
-/
import TDLean.Omega.Symmetry
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin

namespace TDLean.Omega

open Finset Function Polynomial Filter Topology

/-! ## Two coefficient formulas -/

section Coeff

variable {K : Type*} [CommRing K]

/-- Summing over `Fin (N+1)` with the guard `a ≤ m` is summing over `range (m+1)`. -/
theorem sum_fin_guard {M : Type*} [AddCommMonoid M] {m N : ℕ} (hm : m ≤ N) (g : ℕ → M) :
    ∑ a : Fin (N + 1), (if (a : ℕ) ≤ m then g a else 0) = ∑ a ∈ range (m + 1), g a := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ m then g a else 0), ← Finset.sum_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- `(p q)_m = Σ_{a ≤ m} p_a q_(m-a)`, as a sum over `Fin (N+1)` for any `N ≥ m`. -/
theorem coeff_mul_fin (p q : K[X]) {m N : ℕ} (hm : m ≤ N) :
    (p * q).coeff m =
      ∑ a : Fin (N + 1), (if (a : ℕ) ≤ m then p.coeff a * q.coeff (m - a) else 0) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  exact (sum_fin_guard hm (fun a => p.coeff a * q.coeff (m - a))).symm

/-- `(p q r)_h = Σ_{a, m ≤ h} p_a · [a ≤ m] q_(m-a) · r_(h-m)`. -/
theorem coeff_mul_mul_fin (p q r : K[X]) (h : ℕ) :
    (p * q * r).coeff h =
      ∑ a : Fin (h + 1), ∑ m : Fin (h + 1),
        p.coeff a * (if (a : ℕ) ≤ m then q.coeff (m - a) else 0) * r.coeff (h - m) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (p * q).coeff i * r.coeff j), ← Fin.sum_univ_eq_sum_range
      (fun i => (p * q).coeff i * r.coeff (h - i))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_mul_fin p q (Nat.lt_succ_iff.mp m.isLt), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

end Coeff

namespace Alg

variable {K : Type*} [CommRing K]
variable {I J L I' J' L' ι ι' : Type*} [Fintype ι] [Fintype ι']
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]
variable [DecidableEq I'] [DecidableEq J'] [DecidableEq L']

/-! ## Brent sums under the basic constructions -/

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem bsum_reindex {ι' : Type*} [Fintype ι'] (A : Alg K I J L ι) (e : ι ≃ ι')
    (i : I) (j j' : J) (l : L) (a : I) (b : L) :
    (A.reindex e).bsum i j j' l a b = A.bsum i j j' l a b :=
  (Fintype.sum_equiv e.symm _ _ fun _ => rfl)

omit [DecidableEq I] [DecidableEq J] [DecidableEq L]
  [DecidableEq I'] [DecidableEq J'] [DecidableEq L'] in
theorem bsum_kron (A : Alg K I J L ι) (B : Alg K I' J' L' ι') (i : I) (i' : I')
    (j : J) (j' : J') (k : J) (k' : J') (l : L) (l' : L') (a : I) (a' : I') (b : L) (b' : L') :
    (A.kron B).bsum (i, i') (j, j') (k, k') (l, l') (a, a') (b, b') =
      A.bsum i j k l a b * B.bsum i' j' k' l' a' b' := by
  simp only [bsum, kron, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## Approximate algorithms -/

/-- `A` computes ε^h times the matrix product, up to terms of order ε^(h+1). -/
def ApproxValid (A : Alg K[X] I J L ι) (h : ℕ) : Prop :=
  ∀ i j j' l a b, ∃ q : K[X],
    A.bsum i j j' l a b = X ^ h * (if j = j' ∧ i = a ∧ l = b then 1 else 0) + X ^ (h + 1) * q

/-- An exact algorithm is an approximate one with error degree 0. -/
theorem Valid.toApprox {A : Alg K I J L ι} (hA : A.Valid) : (A.map C).ApproxValid 0 := by
  intro i j j' l a b
  refine ⟨0, ?_⟩
  have : (A.map C).bsum i j j' l a b = C (A.bsum i j j' l a b) := by
    simp [bsum, Alg.map, map_sum, map_mul]
  rw [this, show A.bsum i j j' l a b = _ from hA i j j' l a b]
  split_ifs <;> simp

theorem ApproxValid.reindex {A : Alg K[X] I J L ι} {h : ℕ} (hA : A.ApproxValid h)
    (e : ι ≃ ι') : (A.reindex e).ApproxValid h := by
  intro i j j' l a b
  simpa only [bsum_reindex] using hA i j j' l a b

theorem ApproxValid.restrict {A : Alg K[X] I J L ι} {h : ℕ} (hA : A.ApproxValid h)
    {fI : I' → I} {fJ : J' → J} {fL : L' → L}
    (hI : Injective fI) (hJ : Injective fJ) (hL : Injective fL) :
    (A.restrict fI fJ fL).ApproxValid h := by
  intro i j j' l a b
  obtain ⟨q, hq⟩ := hA (fI i) (fJ j) (fJ j') (fL l) (fI a) (fL b)
  exact ⟨q, by simpa only [hI.eq_iff, hJ.eq_iff, hL.eq_iff] using hq⟩

theorem ApproxValid.cyc {A : Alg K[X] I J L ι} {h : ℕ} (hA : A.ApproxValid h) :
    A.cyc.ApproxValid h := by
  intro x y y' z a b
  obtain ⟨q, hq⟩ := hA b a x y z y'
  refine ⟨q, ?_⟩
  rw [bsum_cyc, hq]
  congr 2
  by_cases h1 : y = y' <;> by_cases h2 : x = a <;> by_cases h3 : z = b <;>
    simp [h1, h2, h3, eq_comm]

/-- **Kronecker product of approximate algorithms: the error degrees add.** -/
theorem ApproxValid.kron {A : Alg K[X] I J L ι} {B : Alg K[X] I' J' L' ι'} {h h' : ℕ}
    (hA : A.ApproxValid h) (hB : B.ApproxValid h') : (A.kron B).ApproxValid (h + h') := by
  rintro ⟨i, i'⟩ ⟨j, j'⟩ ⟨k, k'⟩ ⟨l, l'⟩ ⟨a, a'⟩ ⟨b, b'⟩
  obtain ⟨q, hq⟩ := hA i j k l a b
  obtain ⟨q', hq'⟩ := hB i' j' k' l' a' b'
  set d : K[X] := if j = k ∧ i = a ∧ l = b then 1 else 0
  set d' : K[X] := if j' = k' ∧ i' = a' ∧ l' = b' then 1 else 0
  have hd : (if (j, j') = (k, k') ∧ (i, i') = (a, a') ∧ (l, l') = (b, b') then (1 : K[X]) else 0)
      = d * d' := by
    simp only [d, d', Prod.mk.injEq]
    split_ifs <;> simp_all
  refine ⟨d * q' + q * d' + X * q * q', ?_⟩
  rw [bsum_kron, hq, hq', hd]
  ring

/-! ## Degeneration: from an approximate algorithm to an exact one -/

/-- Read off the coefficient of ε^h: terms `(t, a, m)` with `a, m ≤ h`. -/
noncomputable def degen (A : Alg K[X] I J L ι) (h : ℕ) :
    Alg K I J L (ι × Fin (h + 1) × Fin (h + 1)) :=
  ⟨fun s i j => (A.U s.1 i j).coeff s.2.1,
   fun s j l => if (s.2.1 : ℕ) ≤ s.2.2 then (A.V s.1 j l).coeff (s.2.2 - s.2.1) else 0,
   fun s a b => (A.W s.1 a b).coeff (h - s.2.2)⟩

theorem ApproxValid.degen {A : Alg K[X] I J L ι} {h : ℕ} (hA : A.ApproxValid h) :
    (A.degen h).Valid := by
  intro i j j' l a b
  obtain ⟨q, hq⟩ := hA i j j' l a b
  have key : (A.bsum i j j' l a b).coeff h = if j = j' ∧ i = a ∧ l = b then 1 else 0 := by
    rw [hq, coeff_add, coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs <;> simp_all
  rw [← key, bsum, finset_sum_coeff]
  simp only [Alg.degen, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_mul_mul_fin]

end Alg

/-! ## Border rank -/

section BorderRank

set_option linter.unusedFintypeInType false

variable (K : Type*) [CommRing K]
variable (I J L : Type*) [Fintype I] [Fintype J] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- Border rank: the least number of products in an approximate algorithm. -/
noncomputable def brk : ℕ :=
  sInf {r : ℕ | ∃ h, ∃ A : Alg K[X] I J L (Fin r), A.ApproxValid h}

variable {K I J L}

omit [Fintype I] [Fintype J] [Fintype L] in
theorem brk_le {ι : Type*} [Fintype ι] {A : Alg K[X] I J L ι} {h : ℕ} (hA : A.ApproxValid h) :
    brk K I J L ≤ Fintype.card ι :=
  Nat.sInf_le ⟨h, _, hA.reindex (Fintype.equivFin ι)⟩

/-- Border rank never exceeds rank. -/
theorem brk_le_rk : brk K I J L ≤ rk K I J L := by
  obtain ⟨A, hA⟩ := exists_valid_rk (K := K) (I := I) (J := J) (L := L)
  simpa using brk_le hA.toApprox

omit [Fintype I] [Fintype J] [Fintype L] in
/-- An approximate algorithm with error degree h bounds the rank: `rk ≤ (h+1)²·r`. -/
theorem rk_le_of_approx {ι : Type*} [Fintype ι] {A : Alg K[X] I J L ι} {h : ℕ}
    (hA : A.ApproxValid h) : rk K I J L ≤ Fintype.card ι * (h + 1) ^ 2 := by
  simpa [Fintype.card_prod, sq, mul_assoc] using rk_le _ hA.degen

end BorderRank

/-! ## Bini's theorem -/

section Bini

variable {K : Type*} [Field K]

/-- Kronecker powers of an approximate algorithm for k×k: `r^N` products, error degree N·h. -/
theorem exists_approx_pow {k r h : ℕ} {A : Alg K[X] (Fin k) (Fin k) (Fin k) (Fin r)}
    (hA : A.ApproxValid h) (N : ℕ) :
    ∃ B : Alg K[X] (Fin (k ^ N)) (Fin (k ^ N)) (Fin (k ^ N)) (Fin (r ^ N)),
      B.ApproxValid (N * h) := by
  induction N with
  | zero =>
    refine ⟨(Alg.naive K (Fin 1) (Fin 1) (Fin 1)).map C |>.reindex
      (Fintype.equivFinOfCardEq (by simp)), ?_⟩
    simpa using (Alg.naive_valid (K := K) (I := Fin 1) (J := Fin 1) (L := Fin 1)).toApprox.reindex
      (Fintype.equivFinOfCardEq (by simp))
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    have e : Fin (k ^ (N + 1)) ≃ Fin (k ^ N) × Fin k :=
      (finCongr (pow_succ k N)).trans finProdFinEquiv.symm
    have f : Fin (r ^ N) × Fin r ≃ Fin (r ^ (N + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ r N).symm)
    refine ⟨((B.kron A).reindex f).restrict e e e, ?_⟩
    have := ((hB.kron hA).reindex f).restrict e.injective e.injective e.injective
    simpa [Nat.succ_mul] using this

/-- `log(N c + 1) / N → 0`. -/
theorem tendsto_log_lin_div (c : ℕ) :
    Tendsto (fun N : ℕ => Real.log (N * c + 1) / N) atTop (𝓝 0) := by
  -- 0 ≤ log(Nc+1)/N ≤ (log(c+1) + log N)/N for N ≥ 1.
  have hlog : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa using this
  have hconst : Tendsto (fun N : ℕ => Real.log (c + 1) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hup := hconst.add hlog
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : (1 : ℝ) ≤ N * c + 1 := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    exact div_nonneg (Real.log_nonneg this) (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hle : (N : ℝ) * c + 1 ≤ (c + 1) * N := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have hpos : (0 : ℝ) < N * c + 1 := by positivity
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos hle) (by positivity)

/-- **Bini's theorem.** An approximate algorithm with `r` products for `k×k` matrix
    multiplication (any error degree) gives `ω ≤ log_k r`. So ω is bounded by border rank. -/
theorem omega_le_logb_approx {k r h : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    {A : Alg K[X] (Fin k) (Fin k) (Fin k) (Fin r)} (hA : A.ApproxValid h) :
    omega K ≤ Real.logb k r := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlk : 0 < Real.log k := Real.log_pos hk1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  -- For every N ≥ 1: ω ≤ log_k r + 2·log(Nh+1)/(N·log k).
  have bound : ∀ N : ℕ, 1 ≤ N →
      omega K ≤ Real.logb k r + 2 / Real.log k * (Real.log (N * h + 1) / N) := by
    intro N hN
    obtain ⟨B, hB⟩ := exists_approx_pow hA N
    have hR : R K (k ^ N) ≤ r ^ N * (N * h + 1) ^ 2 := by
      simpa using rk_le_of_approx hB
    have hkN : 2 ≤ k ^ N := le_trans hk (Nat.le_self_pow (by omega) k)
    have hpos : 1 ≤ r ^ N * (N * h + 1) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hω := omega_le_logb (K := K) hkN hpos hR
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hNh : (0 : ℝ) < N * h + 1 := by positivity
    refine hω.trans_eq ?_
    push_cast
    rw [Real.logb, Real.logb, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow]
    field_simp
    ring
  -- Let N → ∞.
  have hlim : Tendsto (fun N : ℕ => Real.logb k r + 2 / Real.log k * (Real.log (N * h + 1) / N))
      atTop (𝓝 (Real.logb k r)) := by
    have := (tendsto_log_lin_div h).const_mul (2 / Real.log k)
    rw [mul_zero] at this
    simpa using tendsto_const_nhds.add this
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, bound⟩)

end Bini

end TDLean.Omega
