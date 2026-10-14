/-
  TDLean.Spectral.CEisensteinUnique

  ORACLE: spectral-theory/CEisensteinUnique.v

  What the Rocq file proves. In `ℤ[ω]` (`CEisenstein.Eis`):
  * unit bookkeeping: `eunit_one`, `eunit_inv_unit`, `eunit_mul`, `edvd_unit_unit`;
  * `eassoc x y := ∃ u, eunit u ∧ y = x u` with `eassoc_refl`;
  * `aperm`: permutation with the cons rule relaxed to `eassoc`; `aperm_refl`, `perm_aperm`;
  * `prodl_perm`: products respect permutation; `prodl_unit_nil`: a product of irreducibles
    that is a unit is the empty product;
  * `unique_aux`: `u · ∏ l₁ = ∏ l₂` with `u` a unit and irreducible lists gives `aperm l₁ l₂`;
  * `unique_factorization`: two irreducible factorizations of the same element are `aperm`.

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`, a UFD).
  * `eunit` is `IsUnit` (`CEisensteinUnits.eunit_iff_isUnit`), `eassoc` is `Associated`
    (`eassoc_iff_associated`).
  * `aperm l₁ l₂` is exactly `Multiset.Rel Associated` of the images (`aperm_iff_rel`), the
    relation in mathlib's `UniqueFactorizationMonoid.factors_unique`. So `unique_aux` and
    `unique_factorization` are `factors_unique` (proved that way here), and agree with the
    wave-7 `CEisensteinUFD.factorization_unique` (`unique_factorization_iff_mathlib`).
  * `prodl_perm` is `List.Perm.prod_eq`; `eunit_mul` is `IsUnit.mul`; `edvd_unit_unit` is
    `isUnit_of_dvd_unit`.

  Findings. All true as stated, not vacuous. The unit `u` of `unique_aux` (the Rocq header's
  "strengthened induction") is absorbed by `Associated` in mathlib's statement: the
  hypothesis there is `∏ l₁ ~ᵤ ∏ l₂`. Axioms: Rocq closed for the uniqueness argument; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinUFD

namespace TDLean.Spectral.CEisensteinUnique

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinUFD
open TDLean.Spectral.CEisensteinUnits (eunit edvd eunit_iff_isUnit edvd_iff_dvd)

/-! ## A. units and associates -/

/-- ORACLE: spectral-theory/CEisensteinUnique.v : eunit_one. -/
theorem eunit_one : eunit eone := ⟨eone, by decide⟩

/-- ORACLE: spectral-theory/CEisensteinUnique.v : eunit_inv_unit. -/
theorem eunit_inv_unit (u v : Eis) (h : emul u v = eone) : eunit v :=
  ⟨u, by rw [emul_comm]; exact h⟩

/-- ORACLE: spectral-theory/CEisensteinUnique.v : eunit_mul. -/
theorem eunit_mul (a b : Eis) (ha : eunit a) (hb : eunit b) : eunit (emul a b) := by
  rw [eunit_iff_isUnit, toQA_emul] at *; exact ha.mul hb

/-- ORACLE: spectral-theory/CEisensteinUnique.v : edvd_unit_unit. -/
theorem edvd_unit_unit (y u : Eis) (hu : eunit u) (h : edvd y u) : eunit y := by
  rw [eunit_iff_isUnit] at *; rw [edvd_iff_dvd] at h; exact isUnit_of_dvd_unit h hu

/-- ORACLE: spectral-theory/CEisensteinUnique.v : eassoc. -/
def eassoc (x y : Eis) : Prop := ∃ u, eunit u ∧ y = emul x u

/-- ORACLE: spectral-theory/CEisensteinUnique.v : eassoc_refl. -/
theorem eassoc_refl (x : Eis) : eassoc x x :=
  ⟨eone, eunit_one, by rw [emul_comm, emul_1]⟩

/-- `eassoc` is mathlib's `Associated`. -/
theorem eassoc_iff_associated (x y : Eis) : eassoc x y ↔ Associated (toQA x) (toQA y) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨U, hU⟩ := (eunit_iff_isUnit u).1 hu
    exact ⟨U, by rw [hU, toQA_emul]⟩
  · rintro ⟨U, hU⟩
    refine ⟨toQA.symm U, (eunit_iff_isUnit _).2 (by simp), toQA.injective ?_⟩
    rw [toQA_emul, RingEquiv.apply_symm_apply, hU]

/-! ## B. permutation up to associates -/

/-- ORACLE: spectral-theory/CEisensteinUnique.v : aperm. -/
inductive aperm : List Eis → List Eis → Prop
  | nil : aperm [] []
  | cons (x y : Eis) (l1 l2 : List Eis) : eassoc x y → aperm l1 l2 → aperm (x :: l1) (y :: l2)
  | swap (x y : Eis) (l : List Eis) : aperm (x :: y :: l) (y :: x :: l)
  | trans (l1 l2 l3 : List Eis) : aperm l1 l2 → aperm l2 l3 → aperm l1 l3

/-- ORACLE: spectral-theory/CEisensteinUnique.v : aperm_refl. -/
theorem aperm_refl (l : List Eis) : aperm l l := by
  induction l with
  | nil => exact .nil
  | cons x t ih => exact .cons _ _ _ _ (eassoc_refl x) ih

/-- ORACLE: spectral-theory/CEisensteinUnique.v : perm_aperm. -/
theorem perm_aperm (l1 l2 : List Eis) (h : l1.Perm l2) : aperm l1 l2 := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons _ _ _ _ (eassoc_refl x) ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- `aperm` is mathlib's `Multiset.Rel Associated` (permutation up to associates). -/
theorem aperm_iff_rel (l1 l2 : List Eis) :
    aperm l1 l2 ↔ Multiset.Rel Associated ((l1.map toQA : List EisQA) : Multiset EisQA)
      ((l2.map toQA : List EisQA) : Multiset EisQA) := by
  constructor
  · intro h
    induction h with
    | nil => exact Multiset.Rel.zero
    | cons x y l1 l2 hxy _ ih =>
      simpa using Multiset.Rel.cons ((eassoc_iff_associated x y).1 hxy) ih
    | swap x y l =>
      simp only [List.map_cons]
      rw [Multiset.coe_eq_coe.2 (List.Perm.swap (toQA x) (toQA y) (l.map toQA))]
      exact Multiset.rel_refl_of_refl_on fun _ _ => Associated.refl _
    | trans _ _ _ _ _ ih1 ih2 => exact Multiset.Rel.trans _ ih1 ih2
  · intro h
    induction l1 generalizing l2 with
    | nil =>
      have := Multiset.rel_zero_left.1 h
      simp only [Multiset.coe_eq_zero, List.map_eq_nil_iff] at this
      subst this; exact .nil
    | cons a l1 ih =>
      simp only [List.map_cons, ← Multiset.cons_coe, Multiset.rel_cons_left] at h
      obtain ⟨b, bs, hab, hrel, hl2⟩ := h
      induction bs using Quotient.inductionOn with
      | h L =>
      set L'' := L.map toQA.symm
      have hL : L''.map toQA = L := by simp [L'', Function.comp_def]
      have hperm : l2.Perm (toQA.symm b :: L'') := by
        have h1 : (l2.map toQA).Perm (b :: L) := Multiset.coe_eq_coe.1 (by simpa using hl2)
        have h2 := h1.map toQA.symm
        simpa [L'', Function.comp_def] using h2
      refine .trans _ (toQA.symm b :: L'') _ (.cons _ _ _ _ ?_ (ih L'' ?_))
        (perm_aperm _ _ hperm.symm)
      · rw [eassoc_iff_associated, RingEquiv.apply_symm_apply]; exact hab
      · rw [hL]; exact hrel

/-! ## C. products respect permutation -/

/-- ORACLE: spectral-theory/CEisensteinUnique.v : prodl_perm. -/
theorem prodl_perm (l1 l2 : List Eis) (h : l1.Perm l2) : prodl l1 = prodl l2 :=
  toQA.injective (by rw [toQA_prodl, toQA_prodl]; exact (h.map toQA).prod_eq)

/-- ORACLE: spectral-theory/CEisensteinUnique.v : prodl_unit_nil.
A product of irreducibles that is a unit is empty. -/
theorem prodl_unit_nil (l : List Eis) (hl : ∀ x ∈ l, eirred x) (hu : eunit (prodl l)) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons y r =>
    exfalso
    apply (hl y (by simp)).1
    exact edvd_unit_unit y _ hu ⟨prodl r, rfl⟩

/-! ## D. uniqueness -/

/-- ORACLE: spectral-theory/CEisensteinUnique.v : unique_aux.
`u · ∏ l₁ = ∏ l₂` with `u` a unit forces `aperm l₁ l₂` (via `factors_unique`). -/
theorem unique_aux (l1 l2 : List Eis) (u : Eis) (hu : eunit u) (hl1 : ∀ x ∈ l1, eirred x)
    (hl2 : ∀ x ∈ l2, eirred x) (h : emul u (prodl l1) = prodl l2) : aperm l1 l2 := by
  rw [aperm_iff_rel]
  refine UniqueFactorizationMonoid.factors_unique ?_ ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact (eirred_iff_irreducible y).1 (hl1 y hy)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact (eirred_iff_irreducible y).1 (hl2 y hy)
  · rw [Multiset.prod_coe, Multiset.prod_coe, ← toQA_prodl, ← toQA_prodl, ← h, toQA_emul]
    exact (associated_unit_mul_left _ _ ((eunit_iff_isUnit u).1 hu)).symm

/-- ORACLE: spectral-theory/CEisensteinUnique.v : unique_factorization.
Two irreducible factorizations of the same element agree up to order and units. -/
theorem unique_factorization (l1 l2 : List Eis) (hl1 : ∀ x ∈ l1, eirred x)
    (hl2 : ∀ x ∈ l2, eirred x) (h : prodl l1 = prodl l2) : aperm l1 l2 :=
  unique_aux l1 l2 eone eunit_one hl1 hl2 (by rw [emul_1, h])

/-- `unique_factorization` is the wave-7 mathlib statement `CEisensteinUFD.factorization_unique`
read through `aperm_iff_rel`. -/
theorem unique_factorization_iff_mathlib (l1 l2 : List Eis) (hl1 : ∀ x ∈ l1, eirred x)
    (hl2 : ∀ x ∈ l2, eirred x) (h : prodl l1 = prodl l2) :
    (aperm_iff_rel l1 l2).1 (unique_factorization l1 l2 hl1 hl2 h) =
      factorization_unique l1 l2 hl1 hl2 h := rfl

end TDLean.Spectral.CEisensteinUnique
