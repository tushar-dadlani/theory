/-
  TDLean.Audit.RVZWeier1 -- **route T, M2, piece 1: Liouville for elliptic functions** (Classical, Audit only).

  For a Mathlib `PeriodPair L`:

  * `PeriodPair.eq_of_periodic_differentiable`: an entire `L`-periodic function is constant
    (bounded on the compact image of a fundamental domain, then Liouville);
  * `PeriodPair.RemAt f x`: `f` agrees on a punctured neighbourhood of `x` with a function analytic at `x`
    (a removable singularity, values at `x` itself are ignored);
  * `PeriodPair.exists_const_of_periodic_remAt`: if `f` is analytic off a discrete set `S`, periodic
    (off `S`), and has removable singularities at the points of `S`, then `f` is constant off `S`
    (and eventually constant on every punctured neighbourhood);
  * small tools: translation/reflection of `RemAt`, `RemAt.eq_of_eventually` (the constant is the value
    of the analytic extension), `PeriodPair.countable_lattice`, `exists_notMem_countable`,
    the removable-at-zero factorisation `eq_mul_dslope_of_eq_zero` / `analyticAt_dslope`.
-/
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

open Filter Topology Set

noncomputable section

namespace PeriodPair

variable (L : PeriodPair)

lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have := countable_of_Lindelof_of_discrete (X := L.lattice)
  simpa using (Set.countable_univ (α := L.lattice)).image Subtype.val

lemma one_lt_rank_complex : 1 < Module.rank ℝ ℂ := by simp

/-- A countable subset of `ℂ` misses a point. -/
lemma exists_notMem_countable {s : Set ℂ} (hs : s.Countable) : ∃ z, z ∉ s := by
  obtain ⟨z, hz⟩ := (hs.isConnected_compl_of_one_lt_rank one_lt_rank_complex).nonempty
  exact ⟨z, hz⟩

/-- **Liouville for elliptic functions.** An entire `L`-periodic function is constant. -/
theorem eq_of_periodic_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) (z w : ℂ) : f z = f w :=
  hf.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous hper).isBounded z w

/-- `f` has a removable singularity at `x`: on a punctured neighbourhood it agrees with a function analytic
at `x`. -/
def RemAt (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝[≠] x, f y = g y

lemma RemAt.of_analyticAt {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) : RemAt f x :=
  ⟨f, hf, .of_forall fun _ ↦ rfl⟩

lemma RemAt.congr {f f' : ℂ → ℂ} {x : ℂ} (h : RemAt f x) (he : ∀ᶠ y in 𝓝[≠] x, f' y = f y) :
    RemAt f' x := by
  obtain ⟨g, hg, hfg⟩ := h
  exact ⟨g, hg, (he.and hfg).mono fun y hy ↦ hy.1.trans hy.2⟩

lemma tendsto_add_const_punctured (x a : ℂ) :
    Tendsto (fun y ↦ y + a) (𝓝[≠] x) (𝓝[≠] (x + a)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_add_const a).tendsto x).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun y hy ↦ by simpa using hy)

lemma tendsto_const_sub_punctured (x a : ℂ) :
    Tendsto (fun y ↦ a - y) (𝓝[≠] x) (𝓝[≠] (a - x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.sub continuous_id).tendsto x).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun y hy ↦ by
      simp only [mem_compl_iff, mem_singleton_iff, sub_right_inj] at hy ⊢; exact hy)

/-- Translating a removable singularity. -/
lemma RemAt.comp_add {f : ℂ → ℂ} {x a : ℂ} (h : RemAt f (x + a)) : RemAt (fun y ↦ f (y + a)) x := by
  obtain ⟨g, hg, hfg⟩ := h
  refine ⟨fun y ↦ g (y + a), ?_, (tendsto_add_const_punctured x a).eventually hfg⟩
  exact AnalyticAt.comp (f := fun y ↦ y + a) (g := g) hg (by fun_prop)

/-- Reflecting a removable singularity. -/
lemma RemAt.comp_const_sub {f : ℂ → ℂ} {x a : ℂ} (h : RemAt f (a - x)) :
    RemAt (fun y ↦ f (a - y)) x := by
  obtain ⟨g, hg, hfg⟩ := h
  refine ⟨fun y ↦ g (a - y), ?_, (tendsto_const_sub_punctured x a).eventually hfg⟩
  exact AnalyticAt.comp (f := fun y ↦ a - y) (g := g) hg (by fun_prop)

/-- If `f` has a removable singularity at `x` (extension `g`) and is eventually `c` near `x`, then `c = g x`. -/
lemma eq_of_eventually_of_analyticAt {f g : ℂ → ℂ} {x c : ℂ} (hg : ContinuousAt g x)
    (hfg : ∀ᶠ y in 𝓝[≠] x, f y = g y) (hc : ∀ᶠ y in 𝓝[≠] x, f y = c) : c = g x := by
  have h1 : Tendsto f (𝓝[≠] x) (𝓝 (g x)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hfg.mono fun _ h ↦ h.symm)
  have h2 : Tendsto f (𝓝[≠] x) (𝓝 c) := tendsto_const_nhds.congr' (hc.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique h2 h1

/-- If `f` is analytic at `x` with `f x = 0`, then `f y = (y - x) * dslope f x y`. -/
lemma eq_mul_dslope_of_eq_zero {f : ℂ → ℂ} {x : ℂ} (h0 : f x = 0) (y : ℂ) :
    f y = (y - x) * dslope f x y := by
  have := sub_smul_dslope f x y
  rw [smul_eq_mul, h0, sub_zero] at this
  exact this.symm

lemma analyticAt_dslope {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (dslope f x) x := by
  obtain ⟨s, hs, hfs⟩ : ∃ s ∈ 𝓝 x, DifferentiableOn ℂ f s := by
    obtain ⟨t, ht, hft⟩ := (hf.eventually_analyticAt).exists_mem
    exact ⟨t, ht, fun y hy ↦ (hft y hy).differentiableAt.differentiableWithinAt⟩
  exact ((Complex.differentiableOn_dslope hs).2 hfs).analyticAt hs

/-- **Liouville with removable singularities.** Let `S` be a set with no accumulation point, `f` analytic off
`S`, periodic off `S`, with a removable singularity at every point of `S`. Then `f` is constant off `S`,
and eventually equal to that constant on every punctured neighbourhood. -/
theorem exists_const_of_periodic_remAt (f : ℂ → ℂ) (S : Set ℂ)
    (hS : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S)
    (hper : ∀ z, z ∉ S → ∀ l ∈ L.lattice, z + l ∉ S ∧ f (z + l) = f z)
    (hreg : ∀ x, x ∉ S → AnalyticAt ℂ f x)
    (hsing : ∀ x ∈ S, RemAt f x) :
    ∃ c, (∀ z, z ∉ S → f z = c) ∧ ∀ x, ∀ᶠ y in 𝓝[≠] x, f y = c := by
  classical
  have hloc : ∀ x, RemAt f x := fun x ↦ by
    by_cases hx : x ∈ S
    · exact hsing x hx
    · exact RemAt.of_analyticAt (hreg x hx)
  set F : ℂ → ℂ := fun x ↦ limUnder (𝓝[≠] x) f with hFdef
  -- the limit along punctured neighbourhoods is the value of any analytic extension
  have hFg : ∀ x g, ContinuousAt g x → (∀ᶠ y in 𝓝[≠] x, f y = g y) → F x = g x := by
    intro x g hg hfg
    exact Tendsto.limUnder_eq
      ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hfg.mono fun _ h ↦ h.symm))
  have hFan : ∀ x, ∃ g, AnalyticAt ℂ g x ∧ (∀ᶠ y in 𝓝[≠] x, f y = g y) ∧ F =ᶠ[𝓝 x] g := by
    intro x
    obtain ⟨g, hg, hfg⟩ := hloc x
    refine ⟨g, hg, hfg, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 x, ∀ᶠ y' in 𝓝 y, y' ≠ x → f y' = g y' :=
      eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 hfg)
    filter_upwards [h1, hg.eventually_analyticAt] with y hy hgy
    by_cases hyx : y = x
    · subst hyx; exact hFg y g hg.continuousAt hfg
    · refine hFg y g hgy.continuousAt ?_
      refine (eventually_nhdsWithin_iff.2 ?_)
      filter_upwards [hy, isOpen_ne.mem_nhds hyx] with y' h1 h2 _ using h1 h2
  have hFd : Differentiable ℂ F := fun x ↦ by
    obtain ⟨g, hg, -, hFg'⟩ := hFan x
    exact (hg.differentiableAt).congr_of_eventuallyEq hFg'
  have hFper : ∀ z, ∀ l ∈ L.lattice, F (z + l) = F z := by
    intro z l hl
    obtain ⟨g, hg, hfg, -⟩ := hFan z
    have hgz : F z = g z := hFg z g hg.continuousAt hfg
    rw [hgz]
    have hzl : g z = (fun y ↦ g (y - l)) (z + l) := by simp
    rw [hzl]
    refine hFg (z + l) (fun y ↦ g (y - l)) ?_ ?_
    · simpa using (hg.continuousAt.comp_of_eq ((continuous_sub_right l).continuousAt) (by simp))
    · have h1 : Tendsto (fun y ↦ y + -l) (𝓝[≠] (z + l)) (𝓝[≠] z) := by
        simpa using tendsto_add_const_punctured (z + l) (-l)
      have h2 := h1.eventually (hfg.and (hS z))
      have h3 := hS (z + l)
      filter_upwards [h2, h3] with y hy hy'
      obtain ⟨hy1, hy2⟩ := hy
      have := (hper (y + -l) hy2 l hl).2
      simp only [neg_add_cancel_right] at this
      rw [this, hy1, sub_eq_add_neg]
  refine ⟨F 0, fun z hz ↦ ?_, fun x ↦ ?_⟩
  · rw [← L.eq_of_periodic_differentiable hFd hFper z 0]
    exact (hFg z f (hreg z hz).continuousAt (.of_forall fun _ ↦ rfl)).symm
  · obtain ⟨g, -, hfg, hFg'⟩ := hFan x
    have := (nhdsWithin_le_nhds (s := {x}ᶜ)) hFg'
    filter_upwards [hfg, this] with y h1 h2
    rw [h1, ← h2, L.eq_of_periodic_differentiable hFd hFper y 0]

end PeriodPair
