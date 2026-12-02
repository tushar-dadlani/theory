import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Data.Fintype.Card

/-!
# Rank from a weak Mordell–Weil cover (classical group theory)

**`rank_le_one_of_cover`**: let `A` be a finitely generated abelian group with four elements
`T₀, …, T₃` of order dividing `2` whose pairwise differences are not doubles, and an element `S`,
such that every `R ∈ A` satisfies `R + Tₖ + εS ∈ 2A` for some `k < 4`, `ε ∈ {0, 1}`
(`|A/2A| ≤ 8`). Then `Module.rank ℤ A ≤ 1`.

Proof: by the structure theorem `A ≅ ℤⁿ × (finite)`, and `rank A = n`. If `n ≥ 2`, the sixteen
elements `a e₁ + b e₂ + Tᵢ` (`a, b ∈ {0, 1}`) would land in eight classes, so two of them differ
by a double; reading the free coordinates mod `2` forces `a = a'`, `b = b'`, and then `Tᵢ − Tᵢ'`
is a double.

Classical.
-/

namespace TDLean.Audit.BridgeBSDp5

open DirectSum

theorem torsion_kill {ι : Type} [Fintype ι] (q e : ι → ℕ) (hq0 : ∀ i, q i ^ e i ≠ 0)
    (x : ⨁ i : ι, ZMod (q i ^ e i)) : (∏ i, ((q i ^ e i : ℕ) : ℤ)) • x = 0 := by
  classical
  ext i
  erw [DFinsupp.smul_apply, DFinsupp.zero_apply]
  rw [zsmul_eq_mul]
  have hd : ((q i ^ e i : ℕ) : ℤ) ∣ ∏ j, ((q j ^ e j : ℕ) : ℤ) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have : ((∏ j, ((q j ^ e j : ℕ) : ℤ) : ℤ) : ZMod (q i ^ e i)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [this, zero_mul]

/-- `rank (ℤⁿ × torsion) ≤ n`. -/
theorem rank_prod_torsion_le {n : ℕ} {ι : Type} [Fintype ι] (q e : ι → ℕ)
    (hq0 : ∀ i, q i ^ e i ≠ 0) :
    Module.rank ℤ ((Fin n →₀ ℤ) × ⨁ i : ι, ZMod (q i ^ e i)) ≤ n := by
  classical
  set f := LinearMap.fst ℤ (Fin n →₀ ℤ) (⨁ i : ι, ZMod (q i ^ e i))
  have hN : LinearMap.ker f ≤ Submodule.torsion ℤ _ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_torsion_iff]
    have hne : (∏ i, ((q i ^ e i : ℕ) : ℤ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast hq0 i
    refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
    rw [Submonoid.smul_def]
    have hx' : x.1 = 0 := hx
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, hx', smul_zero]; rfl
    · rw [Prod.smul_snd]; exact torsion_kill q e hq0 x.2
  rw [← rank_quotient_eq_of_le_torsion hN, f.quotKerEquivRange.rank_eq]
  refine (Submodule.rank_le _).trans ?_
  rw [rank_finsupp_self', Cardinal.mk_fin]

theorem free_coord_two_tors {n : ℕ} {w : Fin n →₀ ℤ} (h : w + w = 0) : w = 0 := by
  ext i
  have := congrArg (fun f => f i) h
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem rank_le_one_of_cover {A : Type} [AddCommGroup A] [AddGroup.FG A] (S : A) (T : ℕ → A)
    (hT2 : ∀ i, T i + T i = 0)
    (hT : ∀ i j, i < 4 → j < 4 → i ≠ j → ∀ c, T i - T j ≠ c + c)
    (hcov : ∀ R : A, ∃ k, k < 4 ∧ ∃ ε : Bool, ∃ Q : A, R + T k + (if ε then S else 0) = Q + Q) :
    Module.rank ℤ A ≤ 1 := by
  classical
  choose k hk ε Q hQ using hcov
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
  let v : Fin 2 × Fin 2 × Fin 4 → A := fun x =>
    ((x.1 : ℕ) : ℤ) • e0 + ((x.2.1 : ℕ) : ℤ) • e1 + T x.2.2
  let f : Fin 2 × Fin 2 × Fin 4 → Fin 4 × Bool := fun x =>
    (⟨k (v x), hk (v x)⟩, ε (v x))
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hk' : k (v x) = k (v y) := congrArg (fun z => (z.1 : ℕ)) hf
  have he : ε (v x) = ε (v y) := congrArg Prod.snd hf
  have hQx := hQ (v x)
  have hQy := hQ (v y)
  set Qx := Q (v x)
  set Qy := Q (v y)
  rw [hk', he] at hQx
  have hdiff : v x - v y = (Qx - Qy) + (Qx - Qy) := by
    have := congrArg₂ (· - ·) hQx hQy
    simp only at this
    rw [show Qx - Qy + (Qx - Qy) = Qx + Qx - (Qy + Qy) by abel, ← this]
    abel
  -- the free coordinates
  have hfree := congrArg (fun z => (φ z).1) hdiff
  simp only [map_sub, map_add, Prod.fst_sub, Prod.fst_add, v] at hfree
  have hTf : ∀ i, (φ (T i)).1 = 0 := fun i => by
    apply free_coord_two_tors
    have := congrArg (fun z => (φ z).1) (hT2 i)
    simpa only [map_add, Prod.fst_add, map_zero, Prod.fst_zero] using this
  simp only [map_zsmul, Prod.smul_fst, e0, e1, AddEquiv.apply_symm_apply, hTf, add_zero] at hfree
  have c0 := congrArg (fun g => g i0) hfree
  have c1 := congrArg (fun g => g i1) hfree
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  simp [h01, h01.symm] at c0 c1
  have hx1 := x.1.isLt; have hy1 := y.1.isLt; have hx2 := x.2.1.isLt; have hy2 := y.2.1.isLt
  have ha : (x.1 : ℕ) = y.1 := by omega
  have hb : (x.2.1 : ℕ) = y.2.1 := by omega
  have hi : x.2.2 ≠ y.2.2 := by
    intro h; apply hxy
    exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) h)
  apply hT x.2.2 y.2.2 x.2.2.isLt y.2.2.isLt (fun h => hi (Fin.ext h)) (Qx - Qy)
  rw [← hdiff]
  simp only [v, ha, hb]
  abel

end TDLean.Audit.BridgeBSDp5
