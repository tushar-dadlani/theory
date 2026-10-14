/-
  TDLean.Spectral.QProd

  ORACLE: spectral-theory/QProd.v

  WHAT IS PROVED. For a list `l` of indices, `qprod l = ∏_{d ∈ l} emb(Φ_d)`, the product (as a
  rational coefficient list, `QPoly.qmul` folded from `[1]`) of the embedded cyclotomic
  polynomials (`Cyclotomic.Phi`, `QPolyEmbed.emb`). The file proves: evaluation splits over
  `cons` and `nil` (`qeval_qprod_cons`, `qeval_qprod_nil`) and over `++` (`qeval_qprod_app`);
  the value is invariant under permutation (`qprod_perm`); every listed factor divides the
  product (`qdivides_qprod_in`); removing one element of a duplicate-free list factors it out
  (`remove_app_mid`, `qprod_remove`, `nodup_remove_fn`); and the product over a duplicate-free
  sublist divides the product over a duplicate-free superlist (`qdivides_qprod_incl`). All 9
  Rocq results and the definition `qprod` are ported.

  TRANSCRIPTION. Rocq `remove Nat.eq_dec d l` (delete every occurrence) is
  `l.filter (· ≠ d)` (`remove` below); `In` is `∈`, `incl` is `⊆`, `NoDup` is `List.Nodup`,
  `Permutation` is `List.Perm`; `qdivides` is wave 3's `QPolyGcd.qdivides`.

  MATHLIB IDENTIFICATIONS (`QPoly.toPoly : List ℚ → ℚ[X]`).
  * `toPoly_qprod`: `toPoly (qprod l) = (l.map (cyclotomic · ℚ)).prod` — through wave 5's
    `Cyclotomic.toPoly_Phi` (`Phi d` is `cyclotomic d ℤ`), wave 8's `QPolyEmbed.toPoly_emb` and
    mathlib's `map_cyclotomic_int`. For duplicate-free `l` it is the `Finset.prod`
    `∏ d ∈ l.toFinset, cyclotomic d ℚ` (`toPoly_qprod_finset`).
  * `qprod_perm` is `List.Perm.prod_eq`; `qeval_qprod_app` is `List.prod_append`;
    `qdivides_qprod_in` is `List.dvd_prod`; `qdivides_qprod_incl` is
    `Multiset.prod_dvd_prod_of_le` through `List.subperm_of_subset` (in `ℚ[X]`, via
    `QPolyGcd.qdivides_iff_dvd`).
  * Beyond Rocq (the "coprimality of the cyclotomic factors of `Xⁿ − 1`" the header names as the
    goal): for `n ≥ 1` and a duplicate-free list of divisors of `n`, `qprod l ∣ Xⁿ − 1`
    (`qprod_dvd_X_pow_sub_one`, mathlib `prod_cyclotomic_eq_X_pow_sub_one`).

  FINDINGS. All true as stated; nothing vacuous. `qdivides_qprod_incl`'s hypothesis
  `NoDup l2` is unnecessary (`qdivides_qprod_incl'`); `NoDup l1` is necessary
  (`qdivides_qprod_incl_needs_nodup`: `Φ₁² ∤ Φ₁`). Rocq "axiom-free"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPolyGcd
import TDLean.Spectral.QPolyEmbed
import TDLean.Spectral.Cyclotomic

namespace TDLean.Spectral.QProd

open Polynomial TDLean.Spectral.QPoly TDLean.Spectral.QPolyGcd TDLean.Spectral.QPolyEmbed
open TDLean.Spectral.Cyclotomic (Phi)

/-- ORACLE: spectral-theory/QProd.v : qprod. `∏_{d ∈ l} emb(Φ_d)` as a coefficient list. -/
def qprod (l : List ℕ) : qpoly :=
  l.foldr (fun d acc => qmul (emb (Phi d)) acc) [1]

/-- ORACLE: spectral-theory/QProd.v : qeval_qprod_cons. -/
theorem qeval_qprod_cons (d : ℕ) (l : List ℕ) (x : ℚ) :
    qeval (qprod (d :: l)) x = qeval (emb (Phi d)) x * qeval (qprod l) x := by
  simp only [qprod, List.foldr_cons]; exact qeval_mul _ _ x

/-- ORACLE: spectral-theory/QProd.v : qeval_qprod_nil. -/
theorem qeval_qprod_nil (x : ℚ) : qeval (qprod []) x = 1 := by
  simp [qprod, qeval]

/-- `qeval (qprod l)` is the list product of the factor values. -/
theorem qeval_qprod (l : List ℕ) (x : ℚ) :
    qeval (qprod l) x = (l.map fun d => qeval (emb (Phi d)) x).prod := by
  induction l with
  | nil => exact qeval_qprod_nil x
  | cons d l ih => rw [qeval_qprod_cons, ih, List.map_cons, List.prod_cons]

/-- ORACLE: spectral-theory/QProd.v : qprod_perm. -/
theorem qprod_perm (l1 l2 : List ℕ) (hp : l1.Perm l2) (x : ℚ) :
    qeval (qprod l1) x = qeval (qprod l2) x := by
  rw [qeval_qprod, qeval_qprod]; exact (hp.map _).prod_eq

/-- ORACLE: spectral-theory/QProd.v : qeval_qprod_app. -/
theorem qeval_qprod_app (l1 l2 : List ℕ) (x : ℚ) :
    qeval (qprod (l1 ++ l2)) x = qeval (qprod l1) x * qeval (qprod l2) x := by
  rw [qeval_qprod, qeval_qprod, qeval_qprod, List.map_append, List.prod_append]

/-! ## The bridge to `ℚ[X]` -/

/-- `emb (Φ_d)` denotes `cyclotomic d ℚ`. -/
theorem toPoly_emb_Phi (d : ℕ) : toPoly (emb (Phi d)) = cyclotomic d ℚ := by
  rw [toPoly_emb, Cyclotomic.toPoly_Phi, map_cyclotomic_int]

/-- **`qprod l` denotes `∏_{d ∈ l} Φ_d` in `ℚ[X]`.** -/
theorem toPoly_qprod (l : List ℕ) : toPoly (qprod l) = (l.map fun d => cyclotomic d ℚ).prod := by
  induction l with
  | nil => simp [qprod, toPoly]
  | cons d l ih =>
    simp only [qprod, List.foldr_cons] at ih ⊢
    rw [toPoly_qmul, ih, toPoly_emb_Phi, List.map_cons, List.prod_cons]

/-- For a duplicate-free list, `qprod l` denotes the `Finset.prod` `∏ d ∈ l.toFinset, Φ_d`. -/
theorem toPoly_qprod_finset (l : List ℕ) (hl : l.Nodup) :
    toPoly (qprod l) = ∏ d ∈ l.toFinset, cyclotomic d ℚ := by
  rw [toPoly_qprod, List.prod_toFinset _ hl]

/-- ORACLE: spectral-theory/QProd.v : qdivides_qprod_in. -/
theorem qdivides_qprod_in (d : ℕ) (l : List ℕ) (hin : d ∈ l) :
    qdivides (emb (Phi d)) (qprod l) := by
  rw [qdivides_iff_dvd, toPoly_qprod, toPoly_emb_Phi]
  exact List.dvd_prod (List.mem_map.2 ⟨d, hin, rfl⟩)

/-! ## Removing one factor -/

/-- Rocq `remove Nat.eq_dec d l`: delete every occurrence of `d`. -/
def remove (d : ℕ) (l : List ℕ) : List ℕ := l.filter fun x => x ≠ d

/-- ORACLE: spectral-theory/QProd.v : remove_app_mid. -/
theorem remove_app_mid (d : ℕ) (l1 l2 : List ℕ) (h1 : d ∉ l1) (h2 : d ∉ l2) :
    remove d (l1 ++ d :: l2) = l1 ++ l2 := by
  simp only [remove, List.filter_append, List.filter_cons, ne_eq, not_true_eq_false,
    decide_false, Bool.false_eq_true, if_false]
  congr 1
  · exact List.filter_eq_self.2 fun x hx => by
      simp only [decide_eq_true_eq]; rintro rfl; exact h1 hx
  · exact List.filter_eq_self.2 fun x hx => by
      simp only [decide_eq_true_eq]; rintro rfl; exact h2 hx

/-- ORACLE: spectral-theory/QProd.v : qprod_remove. -/
theorem qprod_remove (d : ℕ) (l : List ℕ) (hin : d ∈ l) (hnd : l.Nodup) (x : ℚ) :
    qeval (qprod l) x = qeval (emb (Phi d)) x * qeval (qprod (remove d l)) x := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hin
  have hnd' := List.nodup_middle.1 hnd
  have hni : d ∉ l1 ++ l2 := (List.nodup_cons.1 hnd').1
  rw [qprod_perm _ _ List.perm_middle x, qeval_qprod_cons,
    remove_app_mid d l1 l2 (fun h => hni (List.mem_append_left _ h))
      (fun h => hni (List.mem_append_right _ h))]

/-- ORACLE: spectral-theory/QProd.v : nodup_remove_fn. -/
theorem nodup_remove_fn (a : ℕ) (l : List ℕ) (h : l.Nodup) : (remove a l).Nodup :=
  h.filter _

/-! ## Product over a sublist divides -/

/-- ORACLE: spectral-theory/QProd.v : qdivides_qprod_incl.
The product over a duplicate-free sublist divides the product over the superlist. -/
theorem qdivides_qprod_incl (l1 l2 : List ℕ) (hincl : l1 ⊆ l2) (hnd1 : l1.Nodup)
    (_hnd2 : l2.Nodup) : qdivides (qprod l1) (qprod l2) := by
  rw [qdivides_iff_dvd, toPoly_qprod, toPoly_qprod]
  have h : (l1 : Multiset ℕ) ≤ l2 := Multiset.coe_le.2 (List.subperm_of_subset hnd1 hincl)
  simpa using Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f := fun d => cyclotomic d ℚ) h)

/-- `qdivides_qprod_incl` without the hypothesis `NoDup l2`. -/
theorem qdivides_qprod_incl' (l1 l2 : List ℕ) (hincl : l1 ⊆ l2) (hnd1 : l1.Nodup) :
    qdivides (qprod l1) (qprod l2) := by
  rw [qdivides_iff_dvd, toPoly_qprod, toPoly_qprod]
  have h : (l1 : Multiset ℕ) ≤ l2 := Multiset.coe_le.2 (List.subperm_of_subset hnd1 hincl)
  simpa using Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f := fun d => cyclotomic d ℚ) h)

/-- `NoDup l1` is necessary: `[1, 1] ⊆ [1]` but `Φ₁² ∤ Φ₁`. -/
theorem qdivides_qprod_incl_needs_nodup : ¬ qdivides (qprod [1, 1]) (qprod [1]) := by
  rw [qdivides_iff_dvd, toPoly_qprod, toPoly_qprod]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    cyclotomic_one]
  rw [show (X - 1 : ℚ[X]) = X - C 1 by simp]
  intro h
  have h0 : (X - C 1 : ℚ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have := natDegree_le_of_dvd h h0
  rw [natDegree_mul h0 h0, natDegree_X_sub_C] at this
  omega

/-- Beyond Rocq: for `n ≥ 1` and a duplicate-free list of divisors of `n`, the product
`∏_{d ∈ l} Φ_d` divides `Xⁿ − 1` (mathlib `prod_cyclotomic_eq_X_pow_sub_one`). -/
theorem qprod_dvd_X_pow_sub_one (n : ℕ) (hn : 0 < n) (l : List ℕ) (hl : l.Nodup)
    (hdiv : ∀ d ∈ l, d ∣ n) : toPoly (qprod l) ∣ (X ^ n - 1 : ℚ[X]) := by
  rw [toPoly_qprod_finset l hl, ← prod_cyclotomic_eq_X_pow_sub_one hn]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun d hd => ?_
  rw [List.mem_toFinset] at hd
  exact Nat.mem_divisors.2 ⟨hdiv d hd, hn.ne'⟩

end TDLean.Spectral.QProd
