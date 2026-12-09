import TDLean.Audit.BridgeBSDp5Count

/-!
# Rank `≤ 1` from a `3`-cover (classical group theory)

**`rank_le_one_of_cover3`**: a finitely generated abelian group `A` with an element `S` such that
every `R ∈ A` satisfies `R + kS ∈ 3A` for some `k ∈ {0, 1, 2}` (`|A/3A| ≤ 3`) has
`Module.rank ℤ A ≤ 1`. By the structure theorem `A ≅ ℤⁿ × (finite)`; if `n ≥ 2`, the nine elements
`a e₁ + b e₂` (`a, b ∈ {0, 1, 2}`) fall into three classes, and two of them differ by a triple,
which the free coordinates mod `3` forbid. No hypothesis on torsion is needed.

**`rank_eq_one_of_cover3`**: with one element of infinite order, `rank A = 1`.

Classical.
-/

namespace TDLean.Audit.BridgeBSDCubeR1Alg

open DirectSum TDLean.Audit.BridgeBSDp5

theorem rank_le_one_of_cover3 {A : Type} [AddCommGroup A] [AddGroup.FG A] (S : A)
    (hcov : ∀ R : A, ∃ k : Fin 3, ∃ Q : A, R + (k : ℕ) • S = Q + Q + Q) :
    Module.rank ℤ A ≤ 1 := by
  classical
  choose k Q hQ using hcov
  obtain ⟨n, ι, _, q, hq, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have hrank : Module.rank ℤ A ≤ n := by
    rw [φ.toIntLinearEquiv.rank_eq]
    exact rank_prod_torsion_le q e fun i => pow_ne_zero _ (hq i).ne_zero
  by_contra hn
  have hn2 : 2 ≤ n := by
    by_contra h'
    exact hn (hrank.trans (by exact_mod_cast (show n ≤ 1 by omega)))
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let e0 : A := φ.symm (Finsupp.single i0 1, 0)
  let e1 : A := φ.symm (Finsupp.single i1 1, 0)
  let v : Fin 3 × Fin 3 → A := fun x => ((x.1 : ℕ) : ℤ) • e0 + ((x.2 : ℕ) : ℤ) • e1
  let f : Fin 3 × Fin 3 → Fin 3 := fun x => k (v x)
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hQx := hQ (v x)
  have hQy := hQ (v y)
  have hk' : k (v x) = k (v y) := hf
  set Qx := Q (v x)
  set Qy := Q (v y)
  rw [hk'] at hQx
  have hdiff : v x - v y = (Qx - Qy) + (Qx - Qy) + (Qx - Qy) := by
    have := congrArg₂ (· - ·) hQx hQy
    simp only at this
    rw [show Qx - Qy + (Qx - Qy) + (Qx - Qy) = Qx + Qx + Qx - (Qy + Qy + Qy) by abel, ← this]
    abel
  have hfree := congrArg (fun z => (φ z).1) hdiff
  simp only [map_sub, map_add, Prod.fst_sub, Prod.fst_add, v] at hfree
  simp only [map_zsmul, Prod.smul_fst, e0, e1, AddEquiv.apply_symm_apply] at hfree
  have c0 := congrArg (fun g => g i0) hfree
  have c1 := congrArg (fun g => g i1) hfree
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  simp [h01, h01.symm] at c0 c1
  have hx1 := x.1.isLt; have hy1 := y.1.isLt; have hx2 := x.2.isLt; have hy2 := y.2.isLt
  have ha : (x.1 : ℕ) = y.1 := by omega
  have hb : (x.2 : ℕ) = y.2 := by omega
  exact hxy (Prod.ext (Fin.ext ha) (Fin.ext hb))

/-- **`rank A = 1`** from a `3`-cover and one element of infinite order. -/
theorem rank_eq_one_of_cover3 {A : Type} [AddCommGroup A] [AddGroup.FG A] (S : A)
    (hcov : ∀ R : A, ∃ k : Fin 3, ∃ Q : A, R + (k : ℕ) • S = Q + Q + Q)
    (h1 : 1 ≤ Module.rank ℤ A) : Module.rank ℤ A = 1 :=
  le_antisymm (rank_le_one_of_cover3 S hcov) h1

end TDLean.Audit.BridgeBSDCubeR1Alg

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.rank_le_one_of_cover3' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.rank_le_one_of_cover3
