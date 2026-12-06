import TDLean.Millennium.HeckeC3PolyQuot
import TDLean.Millennium.HeckeC3OddLoc

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L0.3 (rest): `pinv_of_values`, and `ℤ₍₂₎[i]` is a domain with `c = (1+i)^e·u`

`docs/paircong_consolidation.md` §3, §8 (L0.3). Choice-free; no determinants, no Cayley–Hamilton, no
`Mathlib.Polynomial`.

* **`dep`** (linear dependence over a domain): over a commutative ring with decidable equality and no zero
  divisors, any `n + 1` vectors of length `n` satisfy a nontrivial linear relation (Gaussian elimination
  on the last coordinate, by induction on `n`).
* **`pinv_of_rel`**: a nontrivial relation `Σ_j a_j z^j = 0` with `z` cancellable gives `z·V = a_{j₀}`,
  `a_{j₀} ≠ 0` (strip the leading powers of `z`).
* **`pinv`**, **`pinv_of_values`**: in `A = R[T]/F` (`HeckeC3PolyQuot.AF`, free of rank `m + 1` with basis
  `T^k`), the `m + 2` powers `1, z, …, z^{m+1}` are dependent; hence **if the values of `z` at the roots are
  invertible, then `z·V = c` for some `V ∈ A` and `0 ≠ c ∈ R`**.
* **`OLF.dom`** (`ℤ₍₂₎[i]` has no zero divisors, via the norm) and **`OLF.decomp`**: every `c ≠ 0` is
  `(1 + i)^e·u` with `u` a unit (descent on the norm of the numerator), the shape
  `HeckeC3Frob.integral_of_root` asks for.
-/

namespace TDLean.Millennium.HeckeC3PseudoInv

open TDLean.TorsorAlg (vsum vsum_succ vsum_zero vsum_succ' vsum_congr vsum_add vsum_mul_left vsum_eq_zero vev)
open TDLean.Millennium.HeckeC3PolyQuot (QD AF vsum_map fin_choice)

/-! ## 1. Sums -/

section sums

variable {S : Type} [CommRing S]

theorem vsum_swap (g : ℕ → ℕ → S) (n : ℕ) :
    ∀ N, vsum (fun j => vsum (fun i => g j i) n) N = vsum (fun i => vsum (fun j => g j i) N) n
  | 0 => by rw [vsum_zero]; exact (vsum_eq_zero n fun _ _ => vsum_zero _).symm
  | N + 1 => by
    rw [vsum_succ, vsum_swap g n N, ← vsum_add]
    exact vsum_congr n fun i _ => (vsum_succ _ _).symm

/-- removing index `j₀` from a sum of `N + 1` terms -/
theorem vsum_split (g : ℕ → S) (j0 : ℕ) :
    ∀ N, j0 ≤ N → vsum g (N + 1) = vsum (fun j => g (if j < j0 then j else j + 1)) N + g j0
  | 0, h => by
    obtain rfl : j0 = 0 := Nat.le_zero.mp h
    rw [vsum_succ, vsum_zero, vsum_zero]
  | N + 1, h => by
    rcases Nat.lt_or_ge N j0 with hl | hl
    · obtain rfl : j0 = N + 1 := by omega
      rw [vsum_succ (g := g) (N + 1)]
      congr 1
      exact vsum_congr _ fun k hk => by rw [if_pos hk]
    · rw [vsum_succ (g := g) (N + 1), vsum_split g j0 N hl, vsum_succ, if_neg (Nat.not_lt.mpr hl)]
      ring

theorem vsum_lin (b x y : ℕ → S) (α c : S) :
    ∀ N, vsum (fun j => b j * (α * x j - y j * c)) N
      = α * vsum (fun j => b j * x j) N - vsum (fun j => b j * y j) N * c
  | 0 => by simp only [vsum_zero]; ring
  | N + 1 => by simp only [vsum_succ, vsum_lin b x y α c N]; ring

theorem vsum_mul_right (g : ℕ → S) (c : S) (N : ℕ) : vsum (fun k => g k * c) N = vsum g N * c := by
  rw [mul_comm, ← vsum_mul_left]; exact vsum_congr N fun k _ => mul_comm _ _

end sums

/-- bounded search: a decidable property failing somewhere below `N` fails at an explicit index -/
theorem exists_of_not_all {p : ℕ → Prop} [DecidablePred p] :
    ∀ N, ¬ (∀ k, k < N → p k) → ∃ k, k < N ∧ ¬ p k
  | 0, h => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) h
  | N + 1, h => by
    by_cases hN : p N
    · obtain ⟨k, hk, hpk⟩ := exists_of_not_all N fun hall => h fun k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact hall k hk
        · rw [hk]; exact hN
      exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩
    · exact ⟨N, Nat.lt_succ_self N, hN⟩

/-! ## 2. Linear dependence over a domain -/

section dep

variable {R : Type} [CommRing R] [DecidableEq R]

/-- **`n + 1` vectors of length `n` are dependent** (`v j i` = coordinate `i` of vector `j`). -/
theorem dep (h1 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) :
    ∀ (n : ℕ) (v : ℕ → ℕ → R), ∃ a : ℕ → R, (∃ j, j < n + 1 ∧ a j ≠ 0) ∧
      ∀ i, i < n → vsum (fun j => a j * v j i) (n + 1) = 0
  | 0, _ => ⟨fun _ => 1, ⟨0, Nat.zero_lt_one, h1⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, v => by
    by_cases hz : ∀ j, j < n + 2 → v j n = 0
    · obtain ⟨a, ⟨j, hj, haj⟩, ha⟩ := dep h1 hdom n v
      refine ⟨fun k => if k < n + 1 then a k else 0, ⟨j, Nat.lt_succ_of_lt hj, by beta_reduce; rw [if_pos hj]; exact haj⟩,
        fun i hi => ?_⟩
      beta_reduce
      rw [vsum_succ, if_neg (Nat.lt_irrefl _), zero_mul, add_zero]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [← ha i hi]; exact vsum_congr _ fun k hk => by rw [if_pos hk]
      · rw [hi]; exact vsum_eq_zero _ fun k hk => by rw [hz k (Nat.lt_succ_of_lt hk), mul_zero]
    · obtain ⟨j0, hj0, hα⟩ := exists_of_not_all (p := fun j => v j n = 0) (n + 2) hz
      obtain ⟨b, ⟨j1, hj1, hb⟩, hbw⟩ := dep h1 hdom n
        (fun j i => v j0 n * v (if j < j0 then j else j + 1) i - v (if j < j0 then j else j + 1) n * v j0 i)
      refine ⟨fun k => if k < j0 then v j0 n * b k else if k = j0 then
          -vsum (fun j => b j * v (if j < j0 then j else j + 1) n) (n + 1) else v j0 n * b (k - 1),
        ⟨if j1 < j0 then j1 else j1 + 1, ?_, ?_⟩, fun i hi => ?_⟩
      · by_cases h : j1 < j0
        · rw [if_pos h]; omega
        · rw [if_neg h]; omega
      · have hne : v j0 n * b j1 ≠ 0 := fun h0 => by
          rcases hdom _ _ h0 with h0 | h0
          · exact hα h0
          · exact hb h0
        by_cases h : j1 < j0
        · simp only [if_pos h]; exact hne
        · simp only [if_neg h, if_neg (show ¬ j1 + 1 < j0 by omega), if_neg (show j1 + 1 ≠ j0 by omega),
            Nat.add_sub_cancel]
          exact hne
      · have hσ : ∀ j, (if (if j < j0 then j else j + 1) < j0 then v j0 n * b (if j < j0 then j else j + 1)
            else if (if j < j0 then j else j + 1) = j0 then
              -vsum (fun j => b j * v (if j < j0 then j else j + 1) n) (n + 1)
            else v j0 n * b ((if j < j0 then j else j + 1) - 1)) = v j0 n * b j := by
          intro j
          by_cases h : j < j0
          · simp only [if_pos h]
          · simp only [if_neg h, if_neg (show ¬ j + 1 < j0 by omega), if_neg (show j + 1 ≠ j0 by omega),
              Nat.add_sub_cancel]
        rw [vsum_split _ j0 (n + 1) (by omega)]
        simp only [hσ, Nat.lt_irrefl, if_false, if_true]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · have h := hbw i hi
          rw [vsum_lin] at h
          rw [← h]
          have e := vsum_mul_left (v j0 n) (fun j => b j * v (if j < j0 then j else j + 1) i) (n + 1)
          simp only [← mul_assoc] at e
          rw [show (fun j => v j0 n * b j * v (if j < j0 then j else j + 1) i)
              = (fun j => v j0 n * b j * v (if j < j0 then j else j + 1) i) from rfl] at e
          rw [e]; ring
        · rw [hi]
          have e := vsum_mul_left (v j0 n) (fun j => b j * v (if j < j0 then j else j + 1) n) (n + 1)
          simp only [← mul_assoc] at e
          rw [e]; ring

end dep

/-! ## 3. Pseudo-inverse from a relation -/

section rel

variable {R A : Type} [CommRing R] [CommRing A] [DecidableEq R] (κ : R →+* A)

theorem vsum_pow_succ (a : ℕ → R) (z : A) (N : ℕ) :
    vsum (fun k => κ (a (k + 1)) * z ^ (k + 1)) N = z * vsum (fun k => κ (a (k + 1)) * z ^ k) N := by
  rw [← vsum_mul_left]; exact vsum_congr N fun k _ => by rw [pow_succ]; ring

/-- **a nontrivial relation `Σ a_j z^j = 0`, `z` cancellable ⟹ `z·V = κ c`, `c ≠ 0`** -/
theorem pinv_of_rel (z : A) (hz : ∀ x : A, z * x = 0 → x = 0) :
    ∀ (N : ℕ) (a : ℕ → R), (∃ j, j < N ∧ a j ≠ 0) → vsum (fun j => κ (a j) * z ^ j) N = 0 →
      ∃ V c, c ≠ 0 ∧ z * V = κ c
  | 0, _, ⟨j, hj, _⟩, _ => absurd hj (Nat.not_lt_zero j)
  | N + 1, a, ⟨j, hj, haj⟩, h => by
    rw [vsum_succ', pow_zero, mul_one, vsum_pow_succ] at h
    by_cases h0 : a 0 = 0
    · have hj0 : j ≠ 0 := fun e => haj (by rw [e]; exact h0)
      rw [h0, map_zero, zero_add] at h
      exact pinv_of_rel z hz N (fun k => a (k + 1)) ⟨j - 1, by omega, by
        show a (j - 1 + 1) ≠ 0
        rw [show j - 1 + 1 = j by omega]; exact haj⟩ (hz _ h)
    · exact ⟨-vsum (fun k => κ (a (k + 1)) * z ^ k) N, a 0, h0, by linear_combination -h⟩

end rel

/-! ## 4. `pinv` in `A = R[T]/F` -/

section af

variable {R C : Type} [CommRing R] [CommRing C] [DecidableEq R] {Q : QD R C}

theorem coords (x : AF Q) : ∃ v : ℕ → R, x = vev AF.of AF.T v (Q.m + 1) := by
  obtain ⟨P, rfl⟩ := AF.exists_mk x
  exact ⟨Q.rd P, by rw [AF.mk_eq_tl, AF.mk_tl]⟩

/-- **pseudo-inverse of a cancellable element**: `z·V = c`, `0 ≠ c ∈ R` -/
theorem pinv (h1 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) (z : AF Q)
    (hz : ∀ x : AF Q, z * x = 0 → x = 0) : ∃ V c, c ≠ 0 ∧ z * V = AF.of c := by
  obtain ⟨cf, hcf⟩ := fin_choice (p := fun j (v : ℕ → R) => z ^ j = vev AF.of AF.T v (Q.m + 1)) (Q.m + 2)
    (fun j _ => coords (z ^ j))
  obtain ⟨a, ha0, ha⟩ := dep h1 hdom (Q.m + 1) cf
  refine pinv_of_rel AF.of z hz (Q.m + 2) a ha0 ?_
  calc vsum (fun j => AF.of (a j) * z ^ j) (Q.m + 2)
      = vsum (fun j => vsum (fun i => AF.of (a j * cf j i) * AF.T ^ i) (Q.m + 1)) (Q.m + 2) :=
        vsum_congr _ fun j hj => by
          rw [hcf j hj]; unfold vev; rw [← vsum_mul_left]
          exact vsum_congr _ fun i _ => by rw [map_mul]; ring
    _ = vsum (fun i => vsum (fun j => AF.of (a j * cf j i) * AF.T ^ i) (Q.m + 2)) (Q.m + 1) := vsum_swap _ _ _
    _ = vsum (fun i => AF.of (vsum (fun j => a j * cf j i) (Q.m + 2)) * AF.T ^ i) (Q.m + 1) :=
        vsum_congr _ fun i _ => by rw [vsum_mul_right, vsum_map]
    _ = 0 := vsum_eq_zero _ fun i hi => by rw [ha i hi, map_zero, zero_mul]

/-- **`pinv_of_values`**: values of `z` invertible at every root ⟹ `z·V = c`, `0 ≠ c ∈ R` -/
theorem pinv_of_values (h1 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) (z : AF Q)
    (hz : ∀ j (hj : j < Q.m + 1), ∃ w, AF.val j hj z * w = 1) : ∃ V c, c ≠ 0 ∧ z * V = AF.of c := by
  refine pinv h1 hdom z fun x hx => AF.eq_of_val fun j hj => ?_
  obtain ⟨w, hw⟩ := hz j hj
  have h := congrArg (AF.val j hj) hx
  rw [map_mul, map_zero] at h
  rw [map_zero]
  linear_combination (-(AF.val j hj x)) * hw + w * h

end af

end TDLean.Millennium.HeckeC3PseudoInv

/-! ## 5. `ℤ₍₂₎[i]`: no zero divisors, `c = (1 + i)^e·u` -/

namespace TDLean.Millennium.HeckeC3PseudoInv.OLF

open TDLean.Millennium.HeckeC3OddLoc
open TDLean.Millennium.HeckeC3OddLoc.OL (mk exists_mk sound zero_def mk_mul one_add_iR gi_apply mem1i_iff Mem1i odd_isUnit iR)
open TDLean.Millennium.HeckeC3OddLoc.Fr (rel ofG)
open TDLean.Millennium.HeckeC3TorsorRoots (gI)

theorem sq_nonneg' (x : ℤ) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem gnorm_nonneg (z : GaussianInt) : 0 ≤ gnorm z := by
  unfold gnorm
  have h1 := sq_nonneg' z.re
  have h2 := sq_nonneg' z.im
  generalize z.re * z.re = A at *
  generalize z.im * z.im = B at *
  omega

theorem gnorm_eq_zero {z : GaussianInt} (h : gnorm z = 0) : z = 0 := by
  unfold gnorm at h
  have h1 := sq_nonneg' z.re
  have h2 := sq_nonneg' z.im
  have e1 : z.re * z.re = 0 := by
    generalize z.re * z.re = A at *; generalize z.im * z.im = B at *; omega
  have e2 : z.im * z.im = 0 := by
    generalize z.re * z.re = A at *; generalize z.im * z.im = B at *; omega
  refine Zsqrtd.ext ?_ ?_
  · rcases Int.mul_eq_zero.mp e1 with h | h <;> exact h
  · rcases Int.mul_eq_zero.mp e2 with h | h <;> exact h

theorem mk_eq_zero {a : Fr} (h : mk a = 0) : a.num = 0 := by
  have h' := OL.exact (h.trans zero_def)
  unfold rel ofG at h'
  simp only [Int.cast_one, mul_zero] at h'
  exact (one_mul _).symm.trans h'

theorem mk_zero_of {a : Fr} (h : a.num = 0) : mk a = 0 := by
  rw [zero_def]; exact sound (by unfold rel ofG; rw [h]; simp only [Int.cast_one, mul_zero])

/-- **`ℤ₍₂₎[i]` has no zero divisors** -/
theorem dom (x y : OL) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  obtain ⟨a, rfl⟩ := exists_mk x
  obtain ⟨b, rfl⟩ := exists_mk y
  by_cases hx : mk a = 0
  · exact Or.inl hx
  · refine Or.inr (mk_zero_of ?_)
    have hab : a.num * b.num = 0 := mk_eq_zero (a := Fr.mul a b) h
    have hn : gnorm a.num ≠ 0 := fun h0 => hx (mk_zero_of (gnorm_eq_zero h0))
    refine int_cancel hn ?_
    rw [← mul_gconj]
    linear_combination (gconj a.num) * hab

theorem one_ne_zero' : (1 : OL) ≠ 0 := fun h => by
  have := mk_eq_zero (a := ofG 1) h
  exact absurd (congrArg Zsqrtd.re this) (by decide)

/-- one descent step: `(1 + i) ∣ c ≠ 0` ⟹ `c = (1 + i)·c'` with a smaller norm -/
theorem decomp_step (a : Fr) (hm : Mem1i (mk a)) (ha : a.num ≠ 0) :
    ∃ a' : Fr, mk a = (1 + iR) * mk a' ∧ a'.num ≠ 0 ∧ (gnorm a'.num).natAbs < (gnorm a.num).natAbs := by
  have h := (mem1i_iff a).1 hm
  have hq : a.num.re + a.num.im = 2 * ((a.num.re + a.num.im) / 2) := by unfold par at h; omega
  let w : GaussianInt := ⟨(a.num.re + a.num.im) / 2, (a.num.re + a.num.im) / 2 - a.num.re⟩
  have hw : a.num = (1 + gI) * w := by
    refine Zsqrtd.ext ?_ ?_
    · simp only [w, gI, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one]
      generalize (a.num.re + a.num.im) / 2 = q at hq ⊢
      omega
    · simp only [w, gI, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one]
      generalize (a.num.re + a.num.im) / 2 = q at hq ⊢
      omega
  have hnorm : gnorm a.num = 2 * gnorm w := by
    rw [hw]; unfold gnorm
    simp only [gI, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one,
      Zsqrtd.im_one]
    ring
  have hw0 : w ≠ 0 := fun h0 => ha (by rw [hw, h0, mul_zero])
  have hpos : 0 < gnorm w := by
    rcases Int.lt_or_le 0 (gnorm w) with h | h
    · exact h
    · exact absurd (gnorm_eq_zero (Int.le_antisymm h (gnorm_nonneg w))) hw0
  refine ⟨⟨w, a.den, a.odd⟩, ?_, hw0,
    Int.natAbs_lt_natAbs_of_nonneg_of_lt (gnorm_nonneg w) (by show gnorm w < gnorm a.num; rw [hnorm]; omega)⟩
  rw [one_add_iR, gi_apply, mk_mul]
  refine sound ?_
  unfold rel Fr.mul ofG
  simp only [one_mul]
  rw [hw]

/-- descent: `c = (1 + i)^e·u` for a representative of norm `≤ N` -/
theorem decomp_aux (N : ℕ) : ∀ (a : Fr), (gnorm a.num).natAbs ≤ N → a.num ≠ 0 →
    ∃ (e : ℕ) (u u' : OL), mk a = (1 + iR) ^ e * u ∧ u * u' = 1 := by
  induction N with
  | zero =>
    intro a hN ha
    by_cases hm : Mem1i (mk a)
    · obtain ⟨a', -, -, hlt⟩ := decomp_step a hm ha
      exact absurd (Nat.lt_of_lt_of_le hlt hN) (Nat.not_lt_zero _)
    · obtain ⟨y, hy⟩ := odd_isUnit (mk a) hm
      exact ⟨0, mk a, y, by rw [pow_zero, one_mul], hy⟩
  | succ N ih =>
    intro a hN ha
    by_cases hm : Mem1i (mk a)
    · obtain ⟨a', he1, ha', hlt⟩ := decomp_step a hm ha
      obtain ⟨e, u, u', he, hu⟩ := ih a' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) ha'
      refine ⟨e + 1, u, u', ?_, hu⟩
      rw [he1, he, pow_succ]; ring
    · obtain ⟨y, hy⟩ := odd_isUnit (mk a) hm
      exact ⟨0, mk a, y, by rw [pow_zero, one_mul], hy⟩

/-- **every `c ≠ 0` in `ℤ₍₂₎[i]` is `(1 + i)^e·u`, `u` a unit** -/
theorem decomp (c : OL) (hc : c ≠ 0) : ∃ (e : ℕ) (u u' : OL), c = (1 + iR) ^ e * u ∧ u * u' = 1 := by
  obtain ⟨a, rfl⟩ := exists_mk c
  exact decomp_aux _ a (Nat.le_refl _) fun h => hc (mk_zero_of h)

end TDLean.Millennium.HeckeC3PseudoInv.OLF

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3PseudoInv

/-- info: 'TDLean.Millennium.HeckeC3PseudoInv.dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dep

/-- info: 'TDLean.Millennium.HeckeC3PseudoInv.pinv_of_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinv_of_rel

/-- info: 'TDLean.Millennium.HeckeC3PseudoInv.pinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinv

/-- info: 'TDLean.Millennium.HeckeC3PseudoInv.pinv_of_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinv_of_values

/-- info: 'TDLean.Millennium.HeckeC3PseudoInv.OLF.dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OLF.dom

/-- info: 'TDLean.Millennium.HeckeC3PseudoInv.OLF.decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OLF.decomp
