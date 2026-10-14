/-
  TDLean.Spectral.CEisensteinUFD

  ORACLE: spectral-theory/CEisensteinUFD.v

  What the Rocq file proves. In `ℤ[ω]` (`CEisenstein.Eis`): no zero divisors
  (`emul_eq_zero`, from `N(a)N(b) = N(ab)`) and cancellation (`emul_cancel`); list products
  `prodl` with `prodl_app`; a nonzero nonunit has norm `≥ 2` (`nonunit_nonzero_norm`); every
  nonzero nonunit is a product of irreducibles (`exists_factorization`, by strong induction on
  the norm in `factor_aux`); an irreducible dividing a product divides a factor
  (`irred_dvd_prodl`). Uniqueness of the factorization is not stated in Rocq.

  mathlib identifications (through `CEisenstein.toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`,
  a Euclidean domain by `CEisensteinDiv.instEuclideanDomain`).
  * `emul_eq_zero` is `mul_eq_zero` (`IsDomain`), `emul_cancel` is `mul_left_cancel₀`.
  * `prodl l` is `List.prod` (`toQA_prodl`).
  * `exists_factorization` is mathlib's
    `WfDvdMonoid.not_unit_iff_exists_factors_eq` (the proof here goes through it;
    `eirred` is `Irreducible`, `CEisensteinGcd.eirred_iff_irreducible`).
  * `irred_dvd_prodl` is `Prime.dvd_prod_iff` (irreducible = prime in a UFD).
  * Beyond Rocq, uniqueness: two irreducible factorizations of the same element agree up to
    order and units (`factorization_unique`, from `UniqueFactorizationMonoid.factors_unique`).

  Findings. All true as stated. The Rocq header's remark that `exists_factorization` is the
  first file of its tower to use `classic` (to decide irreducibility) has no Lean counterpart:
  every Lean result here reports `[propext, Classical.choice, Quot.sound]` (LEDGER §2).
  The bound `N z ≤ k` of `factor_aux` is only the induction device; the conclusion holds for
  every `k` (proved from `exists_factorization`).
-/
import TDLean.Spectral.CEisensteinGcd
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.List.Prime

namespace TDLean.Spectral.CEisensteinUFD

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinUnits
  TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd

theorem toQA_eq_zero (z : Eis) : toQA z = 0 ↔ z = ezero := by
  rw [← toQA_ezero]; exact toQA.injective.eq_iff

/-! ## A. `ℤ[ω]` is an integral domain -/

/-- ORACLE: spectral-theory/CEisensteinUFD.v : emul_eq_zero. -/
theorem emul_eq_zero (a b : Eis) (h : emul a b = ezero) : a = ezero ∨ b = ezero := by
  rw [← toQA_eq_zero, toQA_emul] at h
  simpa [toQA_eq_zero] using mul_eq_zero.1 h

/-- ORACLE: spectral-theory/CEisensteinUFD.v : emul_cancel. -/
theorem emul_cancel (z x y : Eis) (hz : z ≠ ezero) (h : emul z x = emul z y) : x = y := by
  apply toQA.injective
  have h' := congrArg toQA h
  rw [toQA_emul, toQA_emul] at h'
  exact mul_left_cancel₀ (fun h0 => hz ((toQA_eq_zero z).1 h0)) h'

/-! ## B. products over lists -/

/-- ORACLE: spectral-theory/CEisensteinUFD.v : prodl. -/
def prodl : List Eis → Eis
  | [] => eone
  | x :: t => emul x (prodl t)

/-- `prodl` is mathlib's `List.prod`. -/
theorem toQA_prodl (l : List Eis) : toQA (prodl l) = (l.map toQA).prod := by
  induction l with
  | nil => rfl
  | cons x t ih => rw [prodl, toQA_emul, ih, List.map_cons, List.prod_cons]

/-- ORACLE: spectral-theory/CEisensteinUFD.v : prodl_app. -/
theorem prodl_app (l1 l2 : List Eis) : prodl (l1 ++ l2) = emul (prodl l1) (prodl l2) := by
  apply toQA.injective
  rw [toQA_emul, toQA_prodl, toQA_prodl, toQA_prodl, List.map_append, List.prod_append]

/-! ## C. existence of a factorization -/

/-- ORACLE: spectral-theory/CEisensteinUFD.v : nonunit_nonzero_norm. -/
theorem nonunit_nonzero_norm (z : Eis) (hz : z ≠ ezero) (hu : ¬ eunit z) :
    2 ≤ CEisenstein.enorm z := by
  have h0 := enorm_nonneg z
  have h1 : CEisenstein.enorm z ≠ 0 := fun h => hz ((enorm_zero z).1 h)
  have h2 : CEisenstein.enorm z ≠ 1 := fun h => hu (norm_eunit z h)
  omega

/-- ORACLE: spectral-theory/CEisensteinUFD.v : exists_factorization.
Every nonzero nonunit of `ℤ[ω]` is a product of irreducibles (via mathlib's
`WfDvdMonoid.not_unit_iff_exists_factors_eq`). -/
theorem exists_factorization (z : Eis) (hz : z ≠ ezero) (hu : ¬ eunit z) :
    ∃ l : List Eis, (∀ x ∈ l, eirred x) ∧ z = prodl l := by
  have hz' : toQA z ≠ 0 := fun h => hz ((toQA_eq_zero z).1 h)
  have hu' : ¬ IsUnit (toQA z) := fun h => hu ((eunit_iff_isUnit z).2 h)
  obtain ⟨f, hirr, hprod, -⟩ :=
    (WfDvdMonoid.not_unit_iff_exists_factors_eq _ hz').1 hu'
  refine ⟨f.toList.map toQA.symm, fun x hx => ?_, toQA.injective ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [eirred_iff_irreducible, RingEquiv.apply_symm_apply]
    exact hirr y (Multiset.mem_toList.1 hy)
  · rw [toQA_prodl, List.map_map]
    simp only [Function.comp_def, RingEquiv.apply_symm_apply, List.map_id']
    rw [← Multiset.prod_toList] at hprod; exact hprod.symm

/-- ORACLE: spectral-theory/CEisensteinUFD.v : factor_aux. The bound `N z ≤ k` is only the
Rocq induction device. -/
theorem factor_aux (k : ℕ) (z : Eis) (_hk : (CEisenstein.enorm z).toNat ≤ k)
    (hz : z ≠ ezero) (hu : ¬ eunit z) :
    ∃ l : List Eis, (∀ x ∈ l, eirred x) ∧ z = prodl l :=
  exists_factorization z hz hu

/-! ## D. Euclid's lemma over a list -/

/-- ORACLE: spectral-theory/CEisensteinUFD.v : irred_dvd_prodl. -/
theorem irred_dvd_prodl (π : Eis) (l : List Eis) (hπ : eirred π) (h : edvd π (prodl l)) :
    ∃ x ∈ l, edvd π x := by
  rw [edvd_iff_dvd, toQA_prodl] at h
  obtain ⟨y, hy, hdy⟩ := ((eirred_iff_prime π).1 hπ).dvd_prod_iff.1 h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨x, hx, (edvd_iff_dvd _ _).2 hdy⟩

/-! ## Beyond Rocq: uniqueness -/

/-- Two irreducible factorizations of the same element of `ℤ[ω]` agree up to order and
units (mathlib's `UniqueFactorizationMonoid.factors_unique`). -/
theorem factorization_unique (l1 l2 : List Eis) (h1 : ∀ x ∈ l1, eirred x)
    (h2 : ∀ x ∈ l2, eirred x) (h : prodl l1 = prodl l2) :
    Multiset.Rel Associated ((l1.map toQA : List EisQA) : Multiset EisQA)
      ((l2.map toQA : List EisQA) : Multiset EisQA) := by
  refine UniqueFactorizationMonoid.factors_unique ?_ ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact (eirred_iff_irreducible y).1 (h1 y hy)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact (eirred_iff_irreducible y).1 (h2 y hy)
  · rw [Multiset.prod_coe, Multiset.prod_coe, ← toQA_prodl, ← toQA_prodl, h]

end TDLean.Spectral.CEisensteinUFD
