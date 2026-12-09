/-
  TDLean.Audit.RVZWeier4 -- **route T, M2, piece 4a: value distribution of `℘`** (Classical, Audit only).

  * `not_remAt_weierstrassP_zero`, `not_remAt_weierstrassZeta_zero`: the poles at `0` are not removable;
  * `weierstrassP_eq_imp` (**P**): for `z, w ∉ L`, `℘ z = ℘ w → z - w ∈ L ∨ z + w ∈ L`
    (no argument principle: if `℘, ℘'` agree at `z ≢ w`, the addition theorem makes `z - w` a period of `℘`
    on an open set, the identity theorem on the connected set `ℂ ∖ (L ∪ (L - p))` spreads it, and `℘` would
    be bounded near `0`);
  * `add_self_mem_of_derivWeierstrassP_eq_zero` (**Q**): `z ∉ L`, `℘' z = 0 → 2z ∈ L`;
  * `twelve_mul_sq_ne_g₂`: `z ∉ L`, `℘' z = 0 → 12 ℘(z)² ≠ g₂` (an order count on `℘ - ℘ z`), i.e. the point
    `(℘ z, ℘' z / 2)` is a nonsingular point of `y² = x³ - (g₂/4) x - g₃/4`;
  * `deriv_derivWeierstrassP`: `℘' z ≠ 0 → ℘''(z) = 6 ℘(z)² - g₂/2`;
  * `two_mul_zetaAdd_self`: `z, 2z ∉ L → 2 A(z,z) ℘'(z) = ℘''(z)` (doubling).
-/
import TDLean.Audit.RVZWeier3

open Filter Topology Set

noncomputable section

namespace PeriodPair

variable (L : PeriodPair)

lemma not_remAt_weierstrassP_zero : ¬ RemAt L.weierstrassP 0 := by
  rintro ⟨g, hg, hfg⟩
  have h1 := meromorphicOrderAt_congr hfg
  rw [L.order_weierstrassP 0 (zero_mem _)] at h1
  have h2 := hg.meromorphicOrderAt_nonneg
  rw [← h1] at h2
  exact absurd h2 (by decide)

lemma not_remAt_weierstrassZeta_zero : ¬ RemAt L.weierstrassZeta 0 := by
  rintro ⟨g, hg, hfg⟩
  have h1 : Tendsto (fun v ↦ v * L.weierstrassZeta v) (𝓝[≠] 0) (𝓝 (0 * g 0)) := by
    have : Tendsto (fun v ↦ v * g v) (𝓝[≠] 0) (𝓝 (0 * g 0)) :=
      ((continuousAt_id.mul hg.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
    exact this.congr' (hfg.mono fun v hv ↦ by simp only [hv])
  have h2 : Tendsto (fun v ↦ v * L.weierstrassZeta v) (𝓝[≠] 0)
      (𝓝 (1 + 0 * L.weierstrassZetaExcept 0 0)) := by
    have : Tendsto (fun v ↦ 1 + v * L.weierstrassZetaExcept 0 v) (𝓝[≠] 0)
        (𝓝 (1 + 0 * L.weierstrassZetaExcept 0 0)) :=
      ((continuousAt_const.add (continuousAt_id.mul
        L.analyticAt_weierstrassZetaExcept_zero.continuousAt)).tendsto).mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : v ≠ 0 := hv
    rw [L.weierstrassZeta_eq_inv_add v]
    field_simp
  have := tendsto_nhds_unique h1 h2
  simp at this

/-- `℘` is not constant near a non-lattice point. -/
lemma weierstrassP_not_eventually_const {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) {c : ℂ}
    (h : ∀ᶠ u in 𝓝 z₀, L.weierstrassP u = c) : False := by
  have heq : Set.EqOn L.weierstrassP (fun _ ↦ c) (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      L.isPreconnected_compl_lattice hz₀ h
  apply L.not_remAt_weierstrassP_zero
  refine ⟨fun _ ↦ c, analyticAt_const, ?_⟩
  filter_upwards [L.eventually_notMem_punctured 0] with v hv using heq hv

/-- If `℘(u + p) = ℘(u)` near some `u₀` (with `u₀, u₀ + p ∉ L`) then `p ∈ L`. -/
lemma mem_of_weierstrassP_shift {p u₀ : ℂ} (hu₀ : u₀ ∉ L.lattice) (hu₀p : u₀ + p ∉ L.lattice)
    (h : ∀ᶠ u in 𝓝 u₀, L.weierstrassP (u + p) = L.weierstrassP u) : p ∈ L.lattice := by
  by_contra hp
  set Ω : Set ℂ := ((L.lattice : Set ℂ) ∪ (· + p) ⁻¹' (L.lattice : Set ℂ))ᶜ with hΩ
  have hΩc : IsPreconnected Ω :=
    ((L.countable_lattice.union (L.countable_lattice.preimage (add_left_injective p))
      ).isConnected_compl_of_one_lt_rank one_lt_rank_complex).isPreconnected
  have hmem : ∀ {u}, u ∈ Ω ↔ u ∉ L.lattice ∧ u + p ∉ L.lattice := by
    intro u; simp [hΩ]
  have han1 : AnalyticOnNhd ℂ (fun u ↦ L.weierstrassP (u + p)) Ω := fun u hu ↦
    AnalyticAt.comp (f := fun u ↦ u + p) (g := L.weierstrassP)
      (L.analyticAt_weierstrassP (hmem.1 hu).2) (by fun_prop)
  have han2 : AnalyticOnNhd ℂ L.weierstrassP Ω := fun u hu ↦ L.analyticAt_weierstrassP (hmem.1 hu).1
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 hΩc (hmem.2 ⟨hu₀, hu₀p⟩) h
  apply L.not_remAt_weierstrassP_zero
  refine ⟨fun v ↦ L.weierstrassP (v + p), ?_, ?_⟩
  · exact AnalyticAt.comp (f := fun u ↦ u + p) (g := L.weierstrassP)
      (L.analyticAt_weierstrassP (by simpa using hp)) (by fun_prop)
  · filter_upwards [L.eventually_notMem_punctured 0, L.eventually_add_notMem_punctured 0 p]
      with v h1 h2
    exact (heq (hmem.2 ⟨h1, h2⟩)).symm

/-- Core of **P**: `℘` and `℘'` cannot agree at two points `z ≢ w`. -/
lemma sub_mem_of_eq_of_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w) (hP' : L.derivWeierstrassP z = L.derivWeierstrassP w) :
    z - w ∈ L.lattice := by
  by_contra hzw
  -- a point `u₀` where everything is regular and `℘ u₀ ≠ ℘ z`
  obtain ⟨u₀, hu₀, hu₀z, hu₀w, hne⟩ : ∃ u₀, u₀ ∉ L.lattice ∧ u₀ + z ∉ L.lattice ∧
      u₀ + w ∉ L.lattice ∧ L.weierstrassP u₀ ≠ L.weierstrassP z := by
    by_contra! H
    apply L.not_remAt_weierstrassP_zero
    refine ⟨fun _ ↦ L.weierstrassP z, analyticAt_const, ?_⟩
    filter_upwards [L.eventually_notMem_punctured 0, L.eventually_add_notMem_punctured 0 z,
      L.eventually_add_notMem_punctured 0 w] with v h1 h2 h3 using H v h1 h2 h3
  have hev : ∀ᶠ u in 𝓝 u₀, L.weierstrassP (u + z) = L.weierstrassP (u + w) := by
    have o1 := L.isClosed_lattice.isOpen_compl.mem_nhds hu₀
    have o2 : ∀ᶠ u in 𝓝 u₀, u + z ∉ L.lattice :=
      ((continuous_add_const z).tendsto u₀).eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hu₀z)
    have o3 : ∀ᶠ u in 𝓝 u₀, u + w ∉ L.lattice :=
      ((continuous_add_const w).tendsto u₀).eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hu₀w)
    have o4 : ∀ᶠ u in 𝓝 u₀, L.weierstrassP u ≠ L.weierstrassP z :=
      (L.analyticAt_weierstrassP hu₀).continuousAt.eventually_ne hne
    filter_upwards [o1, o2, o3, o4] with u h1 h2 h3 h4
    rw [L.weierstrassP_add_formula h1 hz h2 h4, L.weierstrassP_add_formula h1 hw h3 (hP ▸ h4), hP, hP']
  -- reparametrise `u ↦ u + w`
  have hev' : ∀ᶠ u in 𝓝 (u₀ + w), L.weierstrassP (u + (z - w)) = L.weierstrassP u := by
    have := ((continuous_add_const (-w)).tendsto (u₀ + w)).eventually
      (by simpa using hev : ∀ᶠ u in 𝓝 (u₀ + w + -w), L.weierstrassP (u + z) = L.weierstrassP (u + w))
    filter_upwards [this] with u hu
    rw [show u + (z - w) = u + -w + z by ring, hu, neg_add_cancel_right]
  exact hzw (L.mem_of_weierstrassP_shift hu₀w (by rwa [show u₀ + w + (z - w) = u₀ + z by ring]) hev')

/-- **P**: for `z, w ∉ L`, `℘ z = ℘ w` forces `z ≡ ±w (mod L)`. -/
theorem weierstrassP_eq_imp {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w) : z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  have hsq : L.derivWeierstrassP z ^ 2 = L.derivWeierstrassP w ^ 2 := by
    rw [L.derivWeierstrassP_sq z hz, L.derivWeierstrassP_sq w hw, hP]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact .inl (L.sub_mem_of_eq_of_eq hz hw hP h)
  · have hw' : -w ∉ L.lattice := fun h ↦ hw (by simpa using neg_mem h)
    have := L.sub_mem_of_eq_of_eq hz hw' (by rw [weierstrassP_neg, hP])
      (by rw [derivWeierstrassP_neg, h])
    exact .inr (by simpa using this)

/-- **Q**: `℘'` vanishes only at half-periods. -/
theorem add_self_mem_of_derivWeierstrassP_eq_zero {z : ℂ} (hz : z ∉ L.lattice)
    (hd : L.derivWeierstrassP z = 0) : z + z ∈ L.lattice := by
  by_contra h2
  have hnz : -z ∉ L.lattice := fun h ↦ hz (by simpa using neg_mem h)
  -- on a punctured neighbourhood of `z`: `ζ(u - z) = ζ(u + z) - 2 ζ(z)`
  have hev : ∀ᶠ u in 𝓝[≠] z,
      L.weierstrassZeta (u + -z) = L.weierstrassZeta (u + z) - 2 * L.weierstrassZeta z := by
    have o1 : ∀ᶠ u in 𝓝[≠] z, u ∉ L.lattice :=
      nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have o2 : ∀ᶠ u in 𝓝[≠] z, u + z ∉ L.lattice := nhdsWithin_le_nhds
      (((continuous_add_const z).tendsto z).eventually (L.isClosed_lattice.isOpen_compl.mem_nhds h2))
    filter_upwards [o1, o2, L.eventually_add_notMem_punctured z (-z)] with u h1 h2 h3
    have e1 := L.two_mul_zetaAdd_mul h1 hz h2
    have e2 := L.two_mul_zetaAdd_mul h1 hnz h3
    rw [weierstrassP_neg, derivWeierstrassP_neg, hd, neg_zero] at e2
    rw [hd] at e1
    have hne : L.weierstrassP u - L.weierstrassP z ≠ 0 := by
      intro e
      rcases L.weierstrassP_eq_imp h1 hz (sub_eq_zero.1 e) with h | h
      · exact h3 (by simpa [sub_eq_add_neg] using h)
      · exact h2 h
    have : L.zetaAdd u (-z) = L.zetaAdd u z := by
      have := sub_eq_zero.2 (e2.trans e1.symm)
      have h' : 2 * (L.zetaAdd u (-z) - L.zetaAdd u z) * (L.weierstrassP u - L.weierstrassP z) = 0 := by
        rw [← this]; ring
      rcases mul_eq_zero.1 h' with h'' | h''
      · rcases mul_eq_zero.1 h'' with h''' | h'''
        · norm_num at h'''
        · exact sub_eq_zero.1 h'''
      · exact absurd h'' hne
    unfold zetaAdd at this
    rw [weierstrassZeta_neg] at this
    linear_combination this
  apply L.not_remAt_weierstrassZeta_zero
  refine ⟨fun v ↦ L.weierstrassZeta (v + (z + z)) - 2 * L.weierstrassZeta z, ?_, ?_⟩
  · exact (AnalyticAt.comp (f := fun v ↦ v + (z + z)) (g := L.weierstrassZeta)
      (L.analyticAt_weierstrassZeta (by simpa using h2)) (by fun_prop)).sub analyticAt_const
  · have := (tendsto_add_const_punctured 0 z).eventually (by simpa using hev)
    filter_upwards [this] with v hv
    simp only [add_neg_cancel_right] at hv
    rw [hv, add_assoc]

/-! ### Derivatives -/

lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.analyticAt_weierstrassP hz).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at this

lemma hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.analyticAt_derivWeierstrassP hz).differentiableAt.hasDerivAt

/-- `2 ℘' ℘'' = (12 ℘² - g₂) ℘'`. -/
lemma two_mul_deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    2 * L.derivWeierstrassP z * deriv L.derivWeierstrassP z =
      (12 * L.weierstrassP z ^ 2 - L.g₂) * L.derivWeierstrassP z := by
  have h1 := (L.hasDerivAt_derivWeierstrassP hz).pow 2
  have h2 := (((L.hasDerivAt_weierstrassP hz).pow 3).const_mul 4).sub
    ((L.hasDerivAt_weierstrassP hz).const_mul L.g₂) |>.sub_const L.g₃
  have heq : (fun u ↦ L.derivWeierstrassP u ^ 2) =ᶠ[𝓝 z]
      (fun u ↦ 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    exact L.derivWeierstrassP_sq u hu
  have := (h1.congr_of_eventuallyEq heq.symm).unique h2
  simp only [Nat.cast_ofNat] at this
  linear_combination this

/-- `℘'' = 6 ℘² - g₂/2` where `℘' ≠ 0`. -/
lemma deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) (hd : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have := L.two_mul_deriv_derivWeierstrassP hz
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hd)
  linear_combination this

/-- **Doubling**: `2 A(z,z) ℘'(z) = ℘''(z)` for `z, 2z ∉ L`. -/
lemma two_mul_zetaAdd_self {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    2 * L.zetaAdd z z * L.derivWeierstrassP z = deriv L.derivWeierstrassP z := by
  have hA := (L.analyticAt_zetaAdd hz hz h2).differentiableAt.hasDerivAt
  have hF := ((hA.const_mul 2).mul ((L.hasDerivAt_weierstrassP hz).sub_const (L.weierstrassP z))).sub
    ((L.hasDerivAt_derivWeierstrassP hz).sub_const (L.derivWeierstrassP z))
  have heq : (fun u ↦ 2 * L.zetaAdd u z * (L.weierstrassP u - L.weierstrassP z) -
      (L.derivWeierstrassP u - L.derivWeierstrassP z)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    have o2 : ∀ᶠ u in 𝓝 z, u + z ∉ L.lattice :=
      ((continuous_add_const z).tendsto z).eventually (L.isClosed_lattice.isOpen_compl.mem_nhds h2)
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz, o2] with u h1 h2
    rw [L.two_mul_zetaAdd_mul h1 hz h2]; ring
  have := (hF.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const z (0 : ℂ))
  simp only [sub_self, mul_zero, zero_add] at this
  linear_combination this

/-! ### Nonsingularity -/

/-- At a zero of `℘'`, `℘` is not a double root of `4x³ - g₂x - g₃`: `12 ℘(z)² ≠ g₂`. -/
theorem twelve_mul_sq_ne_g₂ {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) (hd : L.derivWeierstrassP z₀ = 0) :
    12 * L.weierstrassP z₀ ^ 2 ≠ L.g₂ := by
  intro hg2
  set e := L.weierstrassP z₀ with he
  have hg3 : L.g₃ = -8 * e ^ 3 := by
    have := L.derivWeierstrassP_sq z₀ hz₀
    rw [hd, ← he, ← hg2] at this
    linear_combination this
  have hrel : ∀ u, u ∉ L.lattice →
      L.derivWeierstrassP u ^ 2 = 4 * (L.weierstrassP u - e) ^ 2 * ((L.weierstrassP u - e) + 3 * e) := by
    intro u hu
    rw [L.derivWeierstrassP_sq u hu, hg3, ← hg2]; ring
  set h : ℂ → ℂ := fun u ↦ L.weierstrassP u - e with hh
  have han : AnalyticAt ℂ h z₀ := (L.analyticAt_weierstrassP hz₀).sub analyticAt_const
  have h0 : h z₀ = 0 := by simp [hh, he]
  cases hord : analyticOrderAt h z₀ with
  | top =>
    have := analyticOrderAt_eq_top.mp hord
    exact L.weierstrassP_not_eventually_const hz₀ (c := e)
      (this.mono fun u hu ↦ by simpa [hh, sub_eq_zero] using hu)
  | coe n =>
    obtain ⟨k, hk, hk0, hhk⟩ := han.analyticOrderAt_eq_natCast.mp hord
    simp only [smul_eq_mul] at hhk
    have hn : n ≠ 0 := by
      rintro rfl
      apply hk0
      have := hhk.self_of_nhds
      simp only [pow_zero, one_mul] at this
      rw [← this, h0]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
    have hder : ∀ᶠ u in 𝓝 z₀, L.derivWeierstrassP u =
        ((m : ℂ) + 1) * (u - z₀) ^ m * k u + (u - z₀) ^ (m + 1) * deriv k u := by
      filter_upwards [eventually_eventually_nhds.2 hhk, hk.eventually_analyticAt,
        L.isClosed_lattice.isOpen_compl.mem_nhds hz₀] with u hu hku huL
      have h1 : HasDerivAt (fun u ↦ (u - z₀) ^ (m + 1) * k u)
          (((m + 1 : ℕ) : ℂ) * (u - z₀) ^ m * k u + (u - z₀) ^ (m + 1) * deriv k u) u := by
        have hp := ((hasDerivAt_id u).sub_const z₀).pow (m + 1)
        have := hp.mul hku.differentiableAt.hasDerivAt
        convert this using 1
        simp
      have h2 : HasDerivAt h (L.derivWeierstrassP u) u :=
        (L.hasDerivAt_weierstrassP huL).sub_const e
      rw [(h1.congr_of_eventuallyEq (hu : h =ᶠ[𝓝 u] fun y ↦ (y - z₀) ^ (m + 1) * k y)).unique h2
        |>.symm]
      push_cast; ring
    -- `B(u) = ((m+1) k + (u - z₀) k')² - (u - z₀)² 4 k² (h + 3e)` vanishes near `z₀`, but `B(z₀) ≠ 0`
    set B : ℂ → ℂ := fun u ↦ (((m : ℂ) + 1) * k u + (u - z₀) * deriv k u) ^ 2 -
      (u - z₀) ^ 2 * (4 * k u ^ 2 * (h u + 3 * e)) with hB
    have hBc : ContinuousAt B z₀ := by
      have := hk.deriv
      have := han
      have := hk
      refine AnalyticAt.continuousAt (𝕜 := ℂ) ?_
      fun_prop (disch := assumption)
    have hBev : ∀ᶠ u in 𝓝[≠] z₀, B u = 0 := by
      filter_upwards [nhdsWithin_le_nhds hder, nhdsWithin_le_nhds hhk,
        nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz₀), self_mem_nhdsWithin]
        with u h1 h2 h3 h4
      have hu0 : u - z₀ ≠ 0 := sub_ne_zero.2 h4
      have key := hrel u h3
      rw [h1] at key
      change L.weierstrassP u - e = _ at h2
      rw [h2] at key
      have : (u - z₀) ^ (2 * m) * B u = 0 := by
        simp only [hB]
        have h2' : h u = (u - z₀) ^ (m + 1) * k u := h2
        rw [h2']
        linear_combination key
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (pow_ne_zero _ hu0)
      · exact h
    have hB0 : B z₀ = 0 := (eq_of_eventually_of_analyticAt (f := B) hBc
      (.of_forall fun _ ↦ rfl) hBev).symm
    simp only [hB, sub_self, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_eq_zero, pow_eq_zero_iff, sub_zero] at hB0
    rcases hB0 with h | h
    · have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact this h
    · exact hk0 h

end PeriodPair
