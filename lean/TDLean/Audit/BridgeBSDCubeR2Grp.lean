import TDLean.Audit.BridgeBSDCubeR1Group

/-!
# Rank two from a descent homomorphism to `(ℤ/3)²` (classical group theory)

Let `f : A →+ (ℤ/3)²` be a homomorphism whose kernel lies in `3A` (a `3`-descent map).

* **`rank_le_two_of_hom`**: if `A` is finitely generated, `Module.rank ℤ A ≤ 2`. By the structure
  theorem `A ≅ ℤⁿ × (finite)`; if `n ≥ 3`, the `27` elements `a e₀ + b e₁ + c e₂`
  (`a, b, c ∈ {0, 1, 2}`) have only `9` images, so two of them differ by an element of the kernel,
  hence by a triple, which the free coordinates mod `3` forbid.
* **`rank_ge_two_of_hom`**: if `A` has no `3`-torsion and `f P₁`, `f P₂` are independent over
  `ℤ/3`, then `P₁, P₂` are `ℤ`-independent, so `2 ≤ Module.rank ℤ A`. (A relation
  `m₁P₁ + m₂P₂ = 0` maps to `m₁ f P₁ + m₂ f P₂ = 0`, so `3 ∣ m₁, m₂`; without `3`-torsion
  `(m₁/3) P₁ + (m₂/3) P₂ = 0`, and descent on `|m₁| + |m₂|` gives `m₁ = m₂ = 0`. No height is
  needed.)

Classical.
-/

namespace TDLean.Audit.BridgeBSDCubeR2

open DirectSum TDLean.Audit.BridgeBSDp5

theorem rank_le_two_of_hom {A : Type} [AddCommGroup A] [AddGroup.FG A] (f : A →+ ZMod 3 × ZMod 3)
    (hker : ∀ R : A, f R = 0 → ∃ Q : A, R = Q + Q + Q) : Module.rank ℤ A ≤ 2 := by
  classical
  obtain ⟨n, ι, _, q, hq, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have hrank : Module.rank ℤ A ≤ n := by
    rw [φ.toIntLinearEquiv.rank_eq]
    exact rank_prod_torsion_le q e fun i => pow_ne_zero _ (hq i).ne_zero
  by_contra hn
  have hn3 : 3 ≤ n := by
    by_contra h'
    exact hn (hrank.trans (by exact_mod_cast (show n ≤ 2 by omega)))
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let e0 : A := φ.symm (Finsupp.single i0 1, 0)
  let e1 : A := φ.symm (Finsupp.single i1 1, 0)
  let e2 : A := φ.symm (Finsupp.single i2 1, 0)
  let v : Fin 3 × Fin 3 × Fin 3 → A := fun x =>
    ((x.1 : ℕ) : ℤ) • e0 + ((x.2.1 : ℕ) : ℤ) • e1 + ((x.2.2 : ℕ) : ℤ) • e2
  let g : Fin 3 × Fin 3 × Fin 3 → ZMod 3 × ZMod 3 := fun x => f (v x)
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  obtain ⟨Q, hQ⟩ := hker (v x - v y) (by rw [map_sub]; exact sub_eq_zero.mpr hf)
  have hfree := congrArg (fun z => (φ z).1) hQ
  simp only [map_sub, map_add, Prod.fst_sub, Prod.fst_add, v] at hfree
  simp only [map_zsmul, Prod.smul_fst, e0, e1, e2, AddEquiv.apply_symm_apply] at hfree
  have c0 := congrArg (fun g => g i0) hfree
  have c1 := congrArg (fun g => g i1) hfree
  have c2 := congrArg (fun g => g i2) hfree
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  simp [h01, h01.symm, h02, h02.symm, h12, h12.symm] at c0 c1 c2
  have hx1 := x.1.isLt; have hy1 := y.1.isLt; have hx2 := x.2.1.isLt; have hy2 := y.2.1.isLt
  have hx3 := x.2.2.isLt; have hy3 := y.2.2.isLt
  have ha : (x.1 : ℕ) = y.1 := by omega
  have hb : (x.2.1 : ℕ) = y.2.1 := by omega
  have hc : (x.2.2 : ℕ) = y.2.2 := by omega
  exact hxy (Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc)))

theorem zsmul_three_mul {A : Type} [AddCommGroup A] (k : ℤ) (P : A) :
    (3 * k) • P = k • P + k • P + k • P := by
  rw [show (3 : ℤ) * k = k + k + k by ring, add_zsmul, add_zsmul]

theorem rank_ge_two_of_hom {A : Type} [AddCommGroup A] (f : A →+ ZMod 3 × ZMod 3)
    (h3 : ∀ T : A, T + T + T = 0 → T = 0) (P1 P2 : A)
    (hind : ∀ a b : ZMod 3, a • f P1 + b • f P2 = 0 → a = 0 ∧ b = 0) :
    2 ≤ Module.rank ℤ A := by
  have key : ∀ N : ℕ, ∀ m1 m2 : ℤ, m1.natAbs + m2.natAbs = N → m1 • P1 + m2 • P2 = 0 →
      m1 = 0 ∧ m2 = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro m1 m2 hN h
      have hf := congrArg f h
      rw [map_add, map_zsmul, map_zsmul, map_zero, ← Int.cast_smul_eq_zsmul (ZMod 3) m1,
        ← Int.cast_smul_eq_zsmul (ZMod 3) m2] at hf
      obtain ⟨h1, h2⟩ := hind _ _ hf
      obtain ⟨k1, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m1 3).1 h1
      obtain ⟨k2, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m2 3).1 h2
      simp only [Nat.cast_ofNat] at h hN
      have hT : (k1 • P1 + k2 • P2) + (k1 • P1 + k2 • P2) + (k1 • P1 + k2 • P2) = 0 := by
        rw [← h, zsmul_three_mul, zsmul_three_mul]; abel
      by_cases h0 : k1 = 0 ∧ k2 = 0
      · exact ⟨by simp [h0.1], by simp [h0.2]⟩
      · have hlt : k1.natAbs + k2.natAbs < N := by
          have a1 : (3 * k1).natAbs = 3 * k1.natAbs := by rw [Int.natAbs_mul]; rfl
          have a2 : (3 * k2).natAbs = 3 * k2.natAbs := by rw [Int.natAbs_mul]; rfl
          rw [← hN, a1, a2]
          have : 0 < k1.natAbs + k2.natAbs := by
            rcases not_and_or.mp h0 with h' | h'
            · have := Int.natAbs_pos.mpr h'; omega
            · have := Int.natAbs_pos.mpr h'; omega
          omega
        obtain ⟨r1, r2⟩ := ih _ hlt k1 k2 rfl (h3 _ hT)
        exact ⟨by simp [r1], by simp [r2]⟩
  have li : LinearIndependent ℤ ![P1, P2] :=
    LinearIndependent.pair_iff.mpr fun s t hst => key _ s t rfl hst
  have := li.cardinal_le_rank
  simpa using this

end TDLean.Audit.BridgeBSDCubeR2

/-- info: 'TDLean.Audit.BridgeBSDCubeR2.rank_le_two_of_hom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR2.rank_le_two_of_hom

/-- info: 'TDLean.Audit.BridgeBSDCubeR2.rank_ge_two_of_hom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR2.rank_ge_two_of_hom
