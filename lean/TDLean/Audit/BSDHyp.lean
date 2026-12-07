import TDLean.Millennium.BSD
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# BSD split into named hypotheses (classical)

The Clay statement `BirchSwinnertonDyer` (`Millennium/BSD.lean`) asks, for each elliptic curve
`E/ℚ`, for a global minimal model `W` such that `L W` has an entire continuation whose order of
vanishing at `1` is `rank E(ℚ)`. This file splits that into two named hypotheses:

* `ContinuationHyp E`: some global minimal model `W` of `E` has `ContAt W`: an entire `F` with
  `F = L W` on `Re s > 3/2` (true by modularity; the analytic half).
* `BSDRankHyp E`: for **every** global minimal model `W` and **every** entire `F` agreeing with
  `L W` on `Re s > 3/2`, `analyticOrderAt F 1 = rank E(ℚ)` (the arithmetic half). It says nothing
  about whether such `F` exists, so it is independent of `ContinuationHyp` in form.

The split is exact:

* per model, `bsdAt_iff_contAt_rankAt : BSDAt W E ↔ ContAt W ∧ RankAt W E`, since two entire
  functions agreeing on the open half-plane are equal (identity theorem,
  `AnalyticOnNhd.eq_of_eventuallyEq`; `entire_eq_of_agree`);
* per curve, **`bsdAt_iff_hyps`**: for `E` elliptic,
  `(∃ W, IsMinimalModel W E ∧ BSDAt W E) ↔ ContinuationHyp E ∧ BSDRankHyp E`. The `←` direction
  needs no hypothesis (`hyps_imp_bsd`). The `→` direction needs that all global minimal models
  have the same `L`-series: **`L_eq_of_minimal`**. Two global minimal models differ by a change of
  variables `(u, r, s, t)` over `ℚ`; minimality at every prime forces `|Δ| = |Δ'|`, so `u = ±1`;
  then `4r, 3r` are roots of monic integer polynomials (from `b₆`, `b₈`), so `r ∈ ℤ`, and then
  `s, t ∈ ℤ` (from `a₂`, `a₆`) (`minimal_change_data`). An integral change with `u = ±1` is a
  bijection of affine points mod every `n ≠ 0` (`pointCount_eq_of_change`), and fixes `Δ`, so
  `aₙ` and `L` agree.
* **`BSD_iff_hyps : BirchSwinnertonDyer ↔ ∀ E, E.IsElliptic → ContinuationHyp E ∧ BSDRankHyp E`**.
-/

namespace TDLean.Audit.BSDHyp

open TDLean.Millennium.BSD WeierstrassCurve

/-! ## Per-model split -/

/-- `L W` has an entire continuation from `Re s > 3/2`. -/
def ContAt (W : WeierstrassCurve ℤ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 3 / 2 < s.re → F s = L W s

/-- Every entire continuation of `L W` vanishes at `1` to order `rank E(ℚ)`. -/
def RankAt (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) →
    ∃ r : ℕ, Module.rank ℤ E.toAffine.Point = r ∧ analyticOrderAt F 1 = r

/-- Two entire functions that agree on `Re s > 3/2` are equal. -/
theorem entire_eq_of_agree {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 3 / 2 < s.re → F s = G s) : F = G := by
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
    change (3 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ => hF.analyticAt z)
    (fun z _ => hG.analyticAt z) (z₀ := 2) ?_
  filter_upwards [hopen.mem_nhds h2] with s hs using h s hs

/-- **Per-model split (exact).** -/
theorem bsdAt_iff_contAt_rankAt (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) :
    BSDAt W E ↔ ContAt W ∧ RankAt W E := by
  constructor
  · rintro ⟨F, hF, hag, r, hr, ho⟩
    refine ⟨⟨F, hF, hag⟩, fun G hG hagG => ?_⟩
    have : G = F := entire_eq_of_agree hG hF fun s hs => (hagG s hs).trans (hag s hs).symm
    subst this
    exact ⟨r, hr, ho⟩
  · rintro ⟨⟨F, hF, hag⟩, hR⟩
    exact ⟨F, hF, hag, hR F hF hag⟩

/-! ## Curve-level hypotheses -/

/-- **Continuation hypothesis** (analytic half of BSD): some global minimal model of `E` has an
`L`-series with an entire continuation. -/
def ContinuationHyp (E : WeierstrassCurve ℚ) : Prop :=
  ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E ∧ ContAt W

/-- **Rank hypothesis** (arithmetic half of BSD): at every global minimal model, every entire
continuation of the `L`-series vanishes at `1` to order exactly `rank E(ℚ)`. -/
def BSDRankHyp (E : WeierstrassCurve ℚ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, IsMinimalModel W E → RankAt W E

/-- The two hypotheses give BSD at `E` (no ellipticity needed). -/
theorem hyps_imp_bsd {E : WeierstrassCurve ℚ} (hC : ContinuationHyp E) (hR : BSDRankHyp E) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E ∧ BSDAt W E := by
  obtain ⟨W, hm, hc⟩ := hC
  exact ⟨W, hm, (bsdAt_iff_contAt_rankAt W E).2 ⟨hc, hR W hm⟩⟩

/-! ## Rational roots of monic integer polynomials -/

theorem rat_eq_num_of_den_dvd (q : ℚ) (k : ℕ) (h : (q.den : ℤ) ∣ q.num ^ k) :
    q = (q.num : ℚ) := by
  have h1 : q.den ∣ q.num.natAbs ^ k := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  have hc : Nat.Coprime q.den (q.num.natAbs ^ k) := Nat.Coprime.pow_right k q.reduced.symm
  exact ((Rat.den_eq_one_iff q).mp (Nat.Coprime.eq_one_of_dvd hc h1)).symm

theorem rat_num_eq (q : ℚ) : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm

theorem int_of_monic2 (q : ℚ) (a b : ℤ) (h : q ^ 2 + a * q + b = 0) : ∃ n : ℤ, q = n := by
  have hz : ((q.num ^ 2 + a * q.num * q.den + b * q.den ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast; rw [rat_num_eq]; linear_combination (q.den : ℚ) ^ 2 * h
  have hz' := Int.cast_eq_zero.mp hz
  exact ⟨q.num, rat_eq_num_of_den_dvd q 2 ⟨-(a * q.num + b * q.den), by linear_combination hz'⟩⟩

theorem int_of_monic3 (q : ℚ) (a b c : ℤ) (h : q ^ 3 + a * q ^ 2 + b * q + c = 0) :
    ∃ n : ℤ, q = n := by
  have hz : ((q.num ^ 3 + a * q.num ^ 2 * q.den + b * q.num * q.den ^ 2 + c * q.den ^ 3 : ℤ) :
      ℚ) = 0 := by
    push_cast; rw [rat_num_eq]; linear_combination (q.den : ℚ) ^ 3 * h
  have hz' := Int.cast_eq_zero.mp hz
  exact ⟨q.num, rat_eq_num_of_den_dvd q 3
    ⟨-(a * q.num ^ 2 + b * q.num * q.den + c * q.den ^ 2), by linear_combination hz'⟩⟩

theorem int_of_monic4 (q : ℚ) (a b c d : ℤ)
    (h : q ^ 4 + a * q ^ 3 + b * q ^ 2 + c * q + d = 0) : ∃ n : ℤ, q = n := by
  have hz : ((q.num ^ 4 + a * q.num ^ 3 * q.den + b * q.num ^ 2 * q.den ^ 2
      + c * q.num * q.den ^ 3 + d * q.den ^ 4 : ℤ) : ℚ) = 0 := by
    push_cast; rw [rat_num_eq]; linear_combination (q.den : ℚ) ^ 4 * h
  have hz' := Int.cast_eq_zero.mp hz
  exact ⟨q.num, rat_eq_num_of_den_dvd q 4
    ⟨-(a * q.num ^ 3 + b * q.num ^ 2 * q.den + c * q.num * q.den ^ 2 + d * q.den ^ 3),
      by linear_combination hz'⟩⟩

/-! ## Integral changes of variables with `u = ±1` preserve `L` -/

section Change

variable {W W' : WeierstrassCurve ℤ} {u r s t : ℤ}

/-- The relations `W' = (u, r, s, t) • W` with `u = ±1` (so `u⁻¹ = u`, `u² = 1`). -/
structure IntChange (W W' : WeierstrassCurve ℤ) (u r s t : ℤ) : Prop where
  hu : u = 1 ∨ u = -1
  h1 : W'.a₁ = u * (W.a₁ + 2 * s)
  h2 : W'.a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2
  h3 : W'.a₃ = u * (W.a₃ + r * W.a₁ + 2 * t)
  h4 : W'.a₄ = W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t
  h6 : W'.a₆ = W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁
  hΔ : W'.Δ = W.Δ

theorem IntChange.eqn_iff (hc : IntChange W W' u r s t) (p : ℕ) (x y : ZMod p) :
    EqnModP W' p (x, y) ↔ EqnModP W p (x + r, u * y + s * x + t) := by
  obtain ⟨hu, h1, h2, h3, h4, h6, -⟩ := hc
  simp only [EqnModP]
  rw [h1, h2, h3, h4, h6]
  rcases hu with rfl | rfl <;> push_cast <;> constructor <;> intro h <;> linear_combination h

theorem IntChange.u_sq (hc : IntChange W W' u r s t) (p : ℕ) : ((u : ZMod p)) * u = 1 := by
  rcases hc.hu with rfl | rfl <;> push_cast <;> ring

theorem pointCount_eq_of_change (hc : IntChange W W' u r s t) (p : ℕ) [NeZero p] :
    pointCount W' p = pointCount W p := by
  unfold pointCount
  congr 1
  have hu2 := hc.u_sq p
  refine Finset.card_nbij' (fun xy => (xy.1 + r, u * xy.2 + s * xy.1 + t))
    (fun xy => (xy.1 - r, u * (xy.2 - s * (xy.1 - r) - t))) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
    exact (hc.eqn_iff p x y).1 h
  · rintro ⟨x, y⟩ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
    refine (hc.eqn_iff p _ _).2 ?_
    convert h using 2
    · ring
    · linear_combination (y - s * (x - r) - t) * hu2
  · rintro ⟨x, y⟩ _
    simp only [Prod.mk.injEq]
    constructor
    · ring
    · linear_combination (y) * hu2
  · rintro ⟨x, y⟩ _
    simp only [Prod.mk.injEq]
    constructor
    · ring
    · linear_combination (y - s * (x - r) - t) * hu2

theorem apk_one_eq_of_change (hc : IntChange W W' u r s t) (p : ℕ) :
    apk W' p 1 = apk W p 1 := by
  simp only [apk]
  split_ifs with h
  · rfl
  · haveI : NeZero p := ⟨h⟩
    simp only [ap, pointCount_eq_of_change hc p]

theorem apk_eq_of_change (hc : IntChange W W' u r s t) (p : ℕ) :
    ∀ k, apk W' p k = apk W p k
  | 0 => by simp only [apk]
  | 1 => apk_one_eq_of_change hc p
  | k + 2 => by
    have hg : goodIndicator W' p = goodIndicator W p := by simp only [goodIndicator, hc.hΔ]
    have h1 := apk_one_eq_of_change hc p
    simp only [apk] at h1 ⊢
    rw [h1, apk_eq_of_change hc p (k + 1), apk_eq_of_change hc p k, hg]

theorem L_eq_of_change (hc : IntChange W W' u r s t) : L W' = L W := by
  have han : (fun n => (an W' n : ℂ)) = fun n => (an W n : ℂ) := by
    funext n
    simp only [an, apk_eq_of_change hc]
  funext z
  simp only [L, han]

end Change

/-! ## Two global minimal models differ by an integral change with `u = ±1` -/

theorem baseChange_Δ_ne {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : WeierstrassCurve ℤ}
    {C : VariableChange ℚ} (hC : C • E = W.baseChange ℚ) : W.Δ ≠ 0 := by
  intro h0
  have := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, map_Δ, h0, map_zero] at this
  have hE : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  exact hE (by simpa using this)

theorem natAbs_Δ_eq_of_minimal {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {W W' : WeierstrassCurve ℤ} (hW : IsMinimalModel W E) (hW' : IsMinimalModel W' E) :
    W.Δ.natAbs = W'.Δ.natAbs := by
  obtain ⟨⟨C, hC⟩, hmin⟩ := hW
  obtain ⟨⟨C', hC'⟩, hmin'⟩ := hW'
  have h0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (baseChange_Δ_ne hC)
  have h0' : W'.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (baseChange_Δ_ne hC')
  refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact le_antisymm (hmin W' ⟨C', hC'⟩ p hp) (hmin' W ⟨C, hC⟩ p hp)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem minimal_change_data {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {W W' : WeierstrassCurve ℤ} (hW : IsMinimalModel W E) (hW' : IsMinimalModel W' E) :
    ∃ u r s t : ℤ, IntChange W W' u r s t := by
  have hnat := natAbs_Δ_eq_of_minimal hW hW'
  obtain ⟨⟨C, hC⟩, -⟩ := hW
  obtain ⟨⟨C', hC'⟩, -⟩ := hW'
  have hWΔ : W.Δ ≠ 0 := baseChange_Δ_ne hC
  set D : VariableChange ℚ := C' * C⁻¹ with hDdef
  have hD : D • W.baseChange ℚ = W'.baseChange ℚ := by
    rw [← hC, ← hC', hDdef, mul_smul, inv_smul_smul]
  -- `u⁻¹ = ±1`
  have hDΔ := congrArg WeierstrassCurve.Δ hD
  rw [variableChange_Δ, map_Δ, map_Δ] at hDΔ
  simp only [algebraMap_int_eq, eq_intCast] at hDΔ
  set v : ℚ := ((D.u⁻¹ : ℚˣ) : ℚ) with hv
  have hv12 : v ^ 12 = 1 := by
    rcases Int.natAbs_eq_natAbs_iff.mp hnat with h | h
    · rw [← h] at hDΔ
      have hWq : (W.Δ : ℚ) ≠ 0 := by exact_mod_cast hWΔ
      have : (v ^ 12 - 1) * W.Δ = 0 := by linear_combination hDΔ
      rcases mul_eq_zero.mp this with h' | h'
      · linear_combination h'
      · exact absurd h' hWq
    · exfalso
      rw [h] at hDΔ
      push_cast at hDΔ
      have hW'0 : W'.Δ ≠ 0 := fun h0 => hWΔ (by rw [h, h0, neg_zero])
      have hWq : (W'.Δ : ℚ) ≠ 0 := by exact_mod_cast hW'0
      have : (v ^ 12 + 1) * W'.Δ = 0 := by linear_combination -hDΔ
      rcases mul_eq_zero.mp this with h' | h'
      · have : 0 ≤ v ^ 12 := by positivity
        linarith
      · exact hWq h'
  have hvpm : ∃ ui : ℤ, (ui = 1 ∨ ui = -1) ∧ v = ui := by
    have habs : |v| = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (abs_nonneg v) (by norm_num : (12 : ℕ) ≠ 0), pow_abs, hv12,
        abs_one]
    rcases abs_eq (zero_le_one) |>.mp habs with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  obtain ⟨ui, hui, hvu⟩ := hvpm
  have hu2 : (ui : ℚ) ^ 2 = 1 := by rcases hui with rfl | rfl <;> norm_num
  have hu4 : (ui : ℚ) ^ 4 = 1 := by rcases hui with rfl | rfl <;> norm_num
  have hu6 : (ui : ℚ) ^ 6 = 1 := by rcases hui with rfl | rfl <;> norm_num
  have hu8 : (ui : ℚ) ^ 8 = 1 := by rcases hui with rfl | rfl <;> norm_num
  -- coefficient relations over `ℚ`
  have e1 := congrArg WeierstrassCurve.a₁ hD
  have e2 := congrArg WeierstrassCurve.a₂ hD
  have e3 := congrArg WeierstrassCurve.a₃ hD
  have e4 := congrArg WeierstrassCurve.a₄ hD
  have e6 := congrArg WeierstrassCurve.a₆ hD
  have e8 := congrArg WeierstrassCurve.b₈ hD
  have e66 := congrArg WeierstrassCurve.b₆ hD
  rw [variableChange_a₁] at e1
  rw [variableChange_a₂] at e2
  rw [variableChange_a₃] at e3
  rw [variableChange_a₄] at e4
  rw [variableChange_a₆] at e6
  rw [variableChange_b₈, map_b₈, map_b₆, map_b₄, map_b₂, map_b₈] at e8
  rw [variableChange_b₆, map_b₆, map_b₄, map_b₂, map_b₆] at e66
  simp only [map_a₁, map_a₂, map_a₃, algebraMap_int_eq, eq_intCast] at e1 e2 e3
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, algebraMap_int_eq, eq_intCast] at e4 e6 e8 e66
  rw [← hv, hvu] at e1 e2 e3 e4 e6 e8 e66
  rw [hu2, one_mul] at e2
  rw [hu4, one_mul] at e4
  rw [hu6, one_mul] at e6 e66
  rw [hu8, one_mul] at e8
  rw [show (ui : ℚ) ^ 3 = ui by rcases hui with rfl | rfl <;> norm_num] at e3
  -- `r ∈ ℤ`
  obtain ⟨n4, hn4⟩ := int_of_monic3 (4 * D.r) W.b₂ (8 * W.b₄) (16 * (W.b₆ - W'.b₆)) (by
    push_cast; linear_combination 16 * e66)
  obtain ⟨n3, hn3⟩ := int_of_monic4 (3 * D.r) W.b₂ (9 * W.b₄) (27 * W.b₆) (27 * (W.b₈ - W'.b₈))
    (by push_cast; linear_combination 27 * e8)
  have hr : D.r = ((n4 - n3 : ℤ) : ℚ) := by push_cast; linear_combination hn4 - hn3
  set ri : ℤ := n4 - n3
  -- `s ∈ ℤ`
  obtain ⟨si, hs⟩ := int_of_monic2 D.s W.a₁ (W'.a₂ - W.a₂ - 3 * ri) (by
    push_cast; rw [← hr]; linear_combination -e2)
  -- `t ∈ ℤ`
  obtain ⟨ti, ht⟩ := int_of_monic2 D.t (W.a₃ + ri * W.a₁)
    (W'.a₆ - W.a₆ - ri * W.a₄ - ri ^ 2 * W.a₂ - ri ^ 3) (by
    push_cast; rw [← hr]; linear_combination -e6)
  simp only [hr, hs, ht] at e1 e2 e3 e4 e6
  refine ⟨ui, ri, si, ti, hui, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast e1.symm
  · exact_mod_cast e2.symm
  · exact_mod_cast e3.symm
  · exact_mod_cast e4.symm
  · exact_mod_cast e6.symm
  · rcases Int.natAbs_eq_natAbs_iff.mp hnat with h | h
    · exact h.symm
    · exfalso
      rw [hvu, show (ui : ℚ) ^ 12 = 1 by rcases hui with rfl | rfl <;> norm_num, one_mul, h]
        at hDΔ
      push_cast at hDΔ
      have h0 : (W'.Δ : ℚ) = 0 := by linear_combination -hDΔ / 2
      have h0' : W'.Δ = 0 := by exact_mod_cast h0
      exact hWΔ (by rw [h, h0', neg_zero])

/-- **All global minimal models of an elliptic curve have the same `L`-series.** -/
theorem L_eq_of_minimal {E : WeierstrassCurve ℚ} [E.IsElliptic] {W W' : WeierstrassCurve ℤ}
    (hW : IsMinimalModel W E) (hW' : IsMinimalModel W' E) : L W' = L W := by
  obtain ⟨u, r, s, t, hc⟩ := minimal_change_data hW hW'
  exact L_eq_of_change hc

/-! ## The exact split -/

/-- **BSD at `E` is exactly `ContinuationHyp E ∧ BSDRankHyp E`** (for `E` elliptic). -/
theorem bsdAt_iff_hyps (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∃ W : WeierstrassCurve ℤ, IsMinimalModel W E ∧ BSDAt W E) ↔
      ContinuationHyp E ∧ BSDRankHyp E := by
  constructor
  · rintro ⟨W, hm, hb⟩
    obtain ⟨hc, hr⟩ := (bsdAt_iff_contAt_rankAt W E).1 hb
    refine ⟨⟨W, hm, hc⟩, fun W' hm' F hF hag => hr F hF fun s hs => ?_⟩
    rw [hag s hs, L_eq_of_minimal hm hm']
  · rintro ⟨hC, hR⟩
    exact hyps_imp_bsd hC hR

/-- **The Birch and Swinnerton-Dyer conjecture is exactly the conjunction of the two named
hypotheses over all elliptic curves over `ℚ`.** -/
theorem BSD_iff_hyps :
    BirchSwinnertonDyer ↔
      ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ContinuationHyp E ∧ BSDRankHyp E := by
  constructor
  · intro h E hE
    exact (bsdAt_iff_hyps E).1 (h E hE)
  · intro h E hE
    exact (bsdAt_iff_hyps E).2 (h E hE)

end TDLean.Audit.BSDHyp

/-- info: 'TDLean.Audit.BSDHyp.bsdAt_iff_contAt_rankAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDHyp.bsdAt_iff_contAt_rankAt

/-- info: 'TDLean.Audit.BSDHyp.L_eq_of_minimal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDHyp.L_eq_of_minimal

/-- info: 'TDLean.Audit.BSDHyp.bsdAt_iff_hyps' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDHyp.bsdAt_iff_hyps

/-- info: 'TDLean.Audit.BSDHyp.BSD_iff_hyps' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDHyp.BSD_iff_hyps
