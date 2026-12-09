/-
  TDLean.Audit.RVZWeier2 -- **route T, M2, piece 2: the Weierstrass `ζ`-function of a `PeriodPair`**
  (Classical, Audit only).

  `ζ_L(z) = Σ_{l ∈ L} (1/(z − l) + 1/l + z/l²)` (with Lean's `1/0 = 0` the `l = 0` term is `1/z`), so
  `ζ_L(z) = 1/z + Σ'_{l ≠ 0} (1/(z − l) + 1/l + z/l²)`.

  * `hasSumLocallyUniformly_weierstrassZeta`, `differentiableOn_weierstrassZeta` (on `ℂ ∖ L`);
  * `deriv_weierstrassZeta : z ∉ L → deriv ζ z = -℘ z`;
  * `weierstrassZeta_neg : ζ(-z) = -ζ(z)`;
  * `weierstrassZeta_add_coe : z ∉ L → ζ(z + l) = ζ(z) + η(l)` with the quasi-period map
    `weierstrassEtaHom : L →+ ℂ` (additive, hence `ℤ`-linear: `weierstrassEtaLin`);
  * `weierstrassEta_eq_two_mul : l/2 ∉ L → η(l) = 2 ζ(l/2)`;
  * local structure at `0`: `ζ z = 1/z + ζ_{L∖0}(z)` with `ζ_{L∖0}` analytic at `0`, `ζ_{L∖0}(0) = 0`,
    `(ζ_{L∖0})'(0) = 0`; `℘ z = 1/z² + ℘_{L∖0}(z)`, `℘' z = -2/z³ + ℘'_{L∖0}(z)`.
-/
import TDLean.Audit.RVZWeier1

open Filter Topology Set

noncomputable section

namespace PeriodPair

variable (L : PeriodPair)

lemma weierstrassZeta_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖1 / (s - l) + 1 / l + s / l ^ 2‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith [norm_nonneg s]
  have hl0 : l ≠ 0 := norm_pos_iff.mp hl
  have hsl : s - l ≠ 0 := by
    intro e; rw [sub_eq_zero] at e; subst e; linarith
  have hnorm : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]; have := norm_sub_norm_le l s; linarith
  have key : 1 / (s - l) + 1 / l + s / l ^ 2 = s ^ 2 / (l ^ 2 * (s - l)) := by
    field_simp; ring
  have hr3 : ‖l‖ ^ (-3 : ℝ) = (‖l‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hl.le]; norm_cast
  rw [key, hr3, norm_div, norm_mul, norm_pow, norm_pow]
  have hs2 : ‖s‖ ^ 2 ≤ r ^ 2 := by
    have := norm_nonneg s; nlinarith
  calc ‖s‖ ^ 2 / (‖l‖ ^ 2 * ‖s - l‖) ≤ r ^ 2 / (‖l‖ ^ 2 * (‖l‖ / 2)) := by
        apply div_le_div₀ (by positivity) hs2 (by positivity)
        exact mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ := by field_simp

section weierstrassZetaExcept

/-- The Weierstrass `ζ` function with the `l₀`-term missing. -/
def weierstrassZetaExcept (l₀ : ℂ) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l.1 = l₀ then 0 else (1 / (z - l) + 1 / l + z / l ^ 2)

set_option backward.isDefEq.respectTransparency false in
lemma hasSumLocallyUniformly_weierstrassZetaExcept (l₀ : ℂ) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) (z : ℂ) ↦ if l.1 = l₀ then 0 else (1 / (z - l) + 1 / l + z / l ^ 2))
      (L.weierstrassZetaExcept l₀) := by
  refine L.hasSumLocallyUniformly_aux (u := (2 * · ^ 2 * ‖·‖ ^ (-3 : ℝ))) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · simpa using show 0 ≤ 2 * r ^ 2 * (‖(l : ℂ)‖ ^ 3)⁻¹ by positivity
  · exact weierstrassZeta_bound r hr s hs l h

lemma hasSum_weierstrassZetaExcept (l₀ : ℂ) (z : ℂ) :
    HasSum (fun l : L.lattice ↦ if l.1 = l₀ then 0 else (1 / (z - l) + 1 / l + z / l ^ 2))
      (L.weierstrassZetaExcept l₀ z) :=
  (L.hasSumLocallyUniformly_weierstrassZetaExcept l₀).hasSum

lemma differentiableOn_weierstrassZetaExcept (l₀ : ℂ) :
    DifferentiableOn ℂ (L.weierstrassZetaExcept l₀) (L.lattice \ {l₀})ᶜ := by
  refine (L.hasSumLocallyUniformly_weierstrassZetaExcept l₀).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_diff
  split_ifs with hi
  · simp
  · refine .add (.add (.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)) (by fun_prop)
    intro x hx
    have : x ≠ i := by rintro rfl; simp_all
    simpa [sub_eq_zero]

lemma hasDerivAt_zetaSummand (l₀ : ℂ) (l : L.lattice) {z : ℂ} (hz : z ∉ (L.lattice \ {l₀} : Set ℂ)) :
    HasDerivAt (fun z ↦ if l.1 = l₀ then 0 else (1 / (z - l.1) + 1 / l.1 + z / l.1 ^ 2))
      (-(if l.1 = l₀ then 0 else (1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2))) z := by
  split_ifs with hl
  · simpa using hasDerivAt_const z (0 : ℂ)
  · have hzl : z - l ≠ 0 := by
      intro e; rw [sub_eq_zero] at e; subst e; exact hz ⟨l.2, hl⟩
    have h1 := ((hasDerivAt_id z).sub_const (l : ℂ)).inv hzl
    have h2 := (hasDerivAt_id z).div_const ((l : ℂ) ^ 2)
    convert (h1.add_const (1 / (l : ℂ))).add h2 using 1
    · ext y; simp [one_div]
    · simp only [id, one_div]; ring

lemma eqOn_deriv_weierstrassZetaExcept (l₀ : ℂ) :
    Set.EqOn (deriv (L.weierstrassZetaExcept l₀)) (fun z ↦ -℘[L - l₀] z) (L.lattice \ {l₀})ᶜ := by
  intro z hz
  have hT := ((L.hasSumLocallyUniformly_weierstrassZetaExcept l₀).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ fun y hy ↦
      (L.hasDerivAt_zetaSummand l₀ i hy).differentiableAt.differentiableWithinAt)
    L.isOpen_compl_lattice_diff).tendsto_at hz
  refine tendsto_nhds_unique hT ?_
  have h2 : Tendsto (fun s : Finset L.lattice ↦ ∑ l ∈ s,
      -(if l.1 = l₀ then 0 else (1 / (z - l) ^ 2 - 1 / l ^ 2))) atTop (𝓝 (-℘[L - l₀] z)) :=
    (L.hasSum_weierstrassPExcept l₀ z).neg
  refine h2.congr fun s ↦ ?_
  simp only [Function.comp_apply]
  exact ((HasDerivAt.fun_sum fun i _ ↦ L.hasDerivAt_zetaSummand l₀ i hz).deriv).symm

lemma weierstrassZetaExcept_neg (l₀ : ℂ) (z : ℂ) :
    L.weierstrassZetaExcept l₀ (-z) = -L.weierstrassZetaExcept (-l₀) z := by
  simp only [weierstrassZetaExcept]
  rw [← (Equiv.neg L.lattice).tsum_eq, ← tsum_neg]
  congr 1
  funext l
  simp only [Equiv.neg_apply, NegMemClass.coe_neg]
  by_cases h : (l : ℂ) = -l₀
  · rw [if_pos (by rw [h, neg_neg]), if_pos h, neg_zero]
  · rw [if_neg (by intro e; apply h; rw [← e, neg_neg]), if_neg h]
    rw [show -z - -(l : ℂ) = -(z - l) by ring]
    simp only [one_div, inv_neg, neg_sq, neg_div]
    ring

@[simp] lemma weierstrassZetaExcept_zero (l₀ : ℂ) : L.weierstrassZetaExcept l₀ 0 = 0 := by
  simp [weierstrassZetaExcept]

end weierstrassZetaExcept

section weierstrassZeta

/-- The Weierstrass `ζ` function `ζ(z) = Σ_l (1/(z - l) + 1/l + z/l²)` (the `l = 0` term is `1/z`). -/
def weierstrassZeta (z : ℂ) : ℂ := ∑' l : L.lattice, (1 / (z - l) + 1 / l + z / l ^ 2)

lemma weierstrassZetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    L.weierstrassZetaExcept l₀ z + (1 / (z - l₀.1) + 1 / l₀.1 + z / l₀.1 ^ 2) =
      L.weierstrassZeta z := by
  trans L.weierstrassZetaExcept l₀ z +
    ∑' i : L.lattice, if i.1 = l₀.1 then (1 / (z - l₀.1) + 1 / l₀.1 + z / l₀.1 ^ 2) else 0
  · simp
  rw [weierstrassZetaExcept, ← Summable.tsum_add]
  · unfold weierstrassZeta
    congr with w; split_ifs with h <;> simp only [zero_add, add_zero, h]
  · exact ⟨_, L.hasSum_weierstrassZetaExcept _ _⟩
  · exact summable_of_hasFiniteSupport ((Set.finite_singleton l₀).subset (by simp))

lemma weierstrassZetaExcept_of_notMem (l₀ : ℂ) (hl : l₀ ∉ L.lattice) :
    L.weierstrassZetaExcept l₀ = L.weierstrassZeta := by
  delta weierstrassZetaExcept weierstrassZeta
  congr! 3 with z l
  have : l.1 ≠ l₀ := by rintro rfl; simp at hl
  simp [this]

lemma hasSumLocallyUniformly_weierstrassZeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ 1 / (z - l) + 1 / l + z / l ^ 2)
      L.weierstrassZeta := by
  convert L.hasSumLocallyUniformly_weierstrassZetaExcept (L.ω₁ / 2) using 3 with l
  · rw [if_neg]; exact fun e ↦ L.ω₁_div_two_notMem_lattice (e ▸ l.2)
  · rw [L.weierstrassZetaExcept_of_notMem _ L.ω₁_div_two_notMem_lattice]

lemma hasSum_weierstrassZeta (z : ℂ) :
    HasSum (fun l : L.lattice ↦ 1 / (z - l) + 1 / l + z / l ^ 2) (L.weierstrassZeta z) :=
  L.hasSumLocallyUniformly_weierstrassZeta.hasSum

lemma differentiableOn_weierstrassZeta : DifferentiableOn ℂ L.weierstrassZeta L.latticeᶜ := by
  rw [← L.weierstrassZetaExcept_of_notMem _ L.ω₁_div_two_notMem_lattice]
  convert L.differentiableOn_weierstrassZetaExcept _
  simp [L.ω₁_div_two_notMem_lattice]

lemma analyticAt_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ L.weierstrassZeta z :=
  L.differentiableOn_weierstrassZeta.analyticAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)

lemma analyticAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

lemma analyticAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

/-- `ζ' = -℘` off the lattice. -/
lemma deriv_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.weierstrassZeta z = -℘[L] z := by
  rw [← L.weierstrassZetaExcept_of_notMem _ L.ω₁_div_two_notMem_lattice,
    ← L.weierstrassPExcept_of_notMem _ L.ω₁_div_two_notMem_lattice]
  exact L.eqOn_deriv_weierstrassZetaExcept (L.ω₁ / 2) (by simp [hz])

lemma hasDerivAt_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassZeta (-℘[L] z) z := by
  rw [← L.deriv_weierstrassZeta hz]
  exact (L.analyticAt_weierstrassZeta hz).differentiableAt.hasDerivAt

/-- `ζ` is odd. -/
@[simp] lemma weierstrassZeta_neg (z : ℂ) : L.weierstrassZeta (-z) = -L.weierstrassZeta z := by
  simp only [weierstrassZeta]
  rw [← (Equiv.neg L.lattice).tsum_eq, ← tsum_neg]
  congr with l
  simp only [Equiv.neg_apply, NegMemClass.coe_neg]
  rw [show -z - -(l : ℂ) = -(z - l) by ring]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring

lemma weierstrassZeta_eq_inv_add (z : ℂ) :
    L.weierstrassZeta z = 1 / z + L.weierstrassZetaExcept 0 z := by
  rw [← L.weierstrassZetaExcept_add 0 z]
  simp [add_comm]

end weierstrassZeta

section Periodicity

lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  (L.countable_lattice.isConnected_compl_of_one_lt_rank one_lt_rank_complex).isPreconnected

lemma add_coe_notMem {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) : z + l ∉ L.lattice := fun h ↦
  hz (by simpa using sub_mem h l.2)

lemma weierstrassZeta_add_coe_aux (l : L.lattice) (x₀ : ℂ) (hx₀ : x₀ ∉ L.lattice) :
    Set.EqOn (fun z ↦ L.weierstrassZeta (z + l))
      (fun z ↦ L.weierstrassZeta z + (L.weierstrassZeta (x₀ + l) - L.weierstrassZeta x₀))
      (L.lattice : Set ℂ)ᶜ := by
  apply IsOpen.eqOn_of_deriv_eq (𝕜 := ℂ) L.isClosed_lattice.isOpen_compl
    L.isPreconnected_compl_lattice ?_ ?_ ?_ (x := x₀) hx₀ (by ring)
  · exact L.differentiableOn_weierstrassZeta.comp (f := (· + l.1)) (by fun_prop)
      fun z hz ↦ L.add_coe_notMem hz l
  · exact L.differentiableOn_weierstrassZeta.add_const _
  · intro z hz
    simp only [deriv_add_const', deriv_comp_add_const]
    rw [L.deriv_weierstrassZeta hz, L.deriv_weierstrassZeta (L.add_coe_notMem hz l),
      weierstrassP_add_coe]

/-- The quasi-period `η(l) = ζ(z + l) - ζ(z)` (independent of `z ∉ L`). -/
def weierstrassEta (l : L.lattice) : ℂ :=
  L.weierstrassZeta (L.ω₁ / 2 + l) - L.weierstrassZeta (L.ω₁ / 2)

/-- **Quasi-periodicity** of `ζ`. -/
lemma weierstrassZeta_add_coe {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    L.weierstrassZeta (z + l) = L.weierstrassZeta z + L.weierstrassEta l :=
  L.weierstrassZeta_add_coe_aux l _ L.ω₁_div_two_notMem_lattice hz

lemma weierstrassZeta_sub_coe {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    L.weierstrassZeta (z - l) = L.weierstrassZeta z - L.weierstrassEta l := by
  have h : z - l ∉ L.lattice := fun h ↦ hz (by simpa using add_mem h l.2)
  have := L.weierstrassZeta_add_coe h l
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma weierstrassEta_add (l l' : L.lattice) :
    L.weierstrassEta (l + l') = L.weierstrassEta l + L.weierstrassEta l' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := L.weierstrassZeta_add_coe (L.add_coe_notMem h0 l) l'
  unfold weierstrassEta at *
  rw [Submodule.coe_add, ← add_assoc, h1]
  ring

/-- `η` as an additive map `L → ℂ`. -/
def weierstrassEtaHom : L.lattice →+ ℂ where
  toFun := L.weierstrassEta
  map_zero' := by simp [weierstrassEta]
  map_add' := L.weierstrassEta_add

/-- `η` as a `ℤ`-linear map `L → ℂ`. -/
def weierstrassEtaLin : L.lattice →ₗ[ℤ] ℂ := L.weierstrassEtaHom.toIntLinearMap

@[simp] lemma weierstrassEtaLin_apply (l : L.lattice) :
    L.weierstrassEtaLin l = L.weierstrassEta l := rfl

lemma weierstrassEta_zsmul (n : ℤ) (l : L.lattice) :
    L.weierstrassEta (n • l) = n * L.weierstrassEta l := by
  have := map_zsmul L.weierstrassEtaHom n l
  simpa [weierstrassEtaHom] using this

/-- `η(l) = 2 ζ(l / 2)` when `l / 2 ∉ L` (by oddness). -/
lemma weierstrassEta_eq_two_mul (l : L.lattice) (hl : (l : ℂ) / 2 ∉ L.lattice) :
    L.weierstrassEta l = 2 * L.weierstrassZeta ((l : ℂ) / 2) := by
  have hl' : -((l : ℂ) / 2) ∉ L.lattice := fun h ↦ hl (by simpa using neg_mem h)
  have := L.weierstrassZeta_add_coe hl' l
  rw [show -((l : ℂ) / 2) + l = (l : ℂ) / 2 by ring, weierstrassZeta_neg] at this
  linear_combination -this

end Periodicity

section Local

/-- `℘(z) = 1/z² + ℘_{L∖0}(z)`. -/
lemma weierstrassP_eq_inv_sq_add (z : ℂ) :
    L.weierstrassP z = 1 / z ^ 2 + L.weierstrassPExcept 0 z := by
  have := L.weierstrassPExcept_add 0 z
  simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero] at this
  rw [← this]; ring

/-- `℘'(z) = -2/z³ + ℘'_{L∖0}(z)`. -/
lemma derivWeierstrassP_eq (z : ℂ) :
    L.derivWeierstrassP z = -2 / z ^ 3 + L.derivWeierstrassPExcept 0 z := by
  have := L.derivWeierstrassPExcept_def 0 z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this, neg_div]; ring

lemma analyticAt_weierstrassZetaExcept_zero : AnalyticAt ℂ (L.weierstrassZetaExcept 0) 0 :=
  (L.differentiableOn_weierstrassZetaExcept 0).analyticAt
    (L.compl_lattice_diff_singleton_mem_nhds 0)

lemma deriv_weierstrassZetaExcept_zero : deriv (L.weierstrassZetaExcept 0) 0 = 0 := by
  rw [L.eqOn_deriv_weierstrassZetaExcept 0 (by simp)]
  simp

lemma analyticAt_weierstrassPExcept_zero : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := by
  fun_prop

lemma analyticAt_derivWeierstrassPExcept_zero : AnalyticAt ℂ (L.derivWeierstrassPExcept 0) 0 := by
  fun_prop

end Local

end PeriodPair
