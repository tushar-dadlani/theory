/-
  TDLean.Spectral.XiFiniteFactor

  ORACLE: spectral-theory/XiFiniteFactor.v

  WHAT THE ROCQ FILE PROVES. One theorem, `xi_finite_factor`, in a section with hypotheses
  `0 < R0` and `Hall : ∀ z, ξ z = 0 → |z| < R0` ("every zero of `ξ` lies in one disc"):
  `ξ = prodfac l · G` with `G` entire, continuous and zero-free on all of `ℂ`, `|ρ| < R0` on
  `l`. Proof: the cofactor of `XiPeelComplete.xi_peel_complete` is entire (it is
  `ξ / prodfac l` off the disc), and `G z = 0` forces `ξ z = 0`, hence `|z| < R0` by `Hall`,
  where the peel already makes `G ≠ 0`. Ported with the same statement (`is_Cderiv` is
  `HasDerivAt`, `ptcont` is `CZeroListFactor.ptcont`).

  FINDING: VACUOUS. The hypothesis `Hall` is FALSE for every `R0`: `ξ` has infinitely many
  zeros. Proved here (`xi_zeros_unbounded`, `not_Hall`, `xi_zeros_infinite`), from this file's
  own conclusion: `ξ = P · G` with `P` a polynomial and `G` entire, zero-free, `log ‖G‖ ≤
  4(r + 2) log(r + 2) + O(1) = o(r²)` (off the disc `‖P‖ ≥ 1`, `XiGrowthBound.XiC_order1_bound`)
  forces `G = A e^{bz}` (`COrderOne.order_one_mathlib`, Borel–Carathéodory), so `‖ξ(2N)‖ ≤
  K E^N` for constants `K, E`, contradicting `XiRealGrowth.xi_even_superexponential`
  (`ξ(2N) ≥ (N − 1)!/π^N`). So the theorem is true only because its hypothesis never holds;
  the "step previously recorded as blocked" is not unblocked for `ξ`. The header's correction
  to `XiPeelComplete` (the per-radius cofactor is entire) is right and was already proved:
  `XiPeelComplete.xi_peel_entire`, the honest version (zero-free only on the disc).

  BEYOND ROCQ. `xi_ne_poly_mul_zeroFree`: there is NO list `l` and entire zero-free `G` with
  `ξ = prodfac l · G` (`ξ` is not a polynomial times a zero-free entire function); this is
  the content of `not_Hall`. Nothing here concerns where the zeros lie (no RH content).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiPeelComplete
import TDLean.Spectral.XiRealGrowth
import TDLean.Spectral.COrderOne
import TDLean.Spectral.XiGrowthBound

namespace TDLean.Spectral.XiFiniteFactor

open Complex Filter Topology Asymptotics
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)

/-- ORACLE: spectral-theory/XiFiniteFactor.v : xi_finite_factor.
IF every zero of `ξ` has `|z| < R0` (`Hall`, false: `not_Hall`), then `ξ = prodfac l · G`
with `G` entire, continuous and zero-free, `|ρ| < R0` on `l`. -/
theorem xi_finite_factor (R0 : ℝ) (HR0 : 0 < R0) (Hall : ∀ z, XiC z = 0 → ‖z‖ < R0) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧
      (∀ z, ∃ d, HasDerivAt G d z) ∧ ptcont G ∧ (∀ z, G z ≠ 0) ∧ (∀ w ∈ l, ‖w‖ < R0) := by
  obtain ⟨l, G, Hid, Hent, Hsm, Hne0, -⟩ := XiPeelComplete.xi_peel_entire R0 HR0
  refine ⟨l, G, Hid, fun z => ⟨_, (Hent z).hasDerivAt⟩, (ptcont_iff G).2 Hent.continuous,
    fun z hz => Hne0 z (Hall z (by rw [Hid z, hz, mul_zero])) hz, Hsm⟩

/-! ## Beyond Rocq: the hypothesis `Hall` is false -/

theorem norm_le_sum (l : List ℂ) : ∀ w ∈ l, ‖w‖ ≤ (l.map (‖·‖)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro w hw
    have h0 : 0 ≤ (l.map (‖·‖)).sum := List.sum_nonneg (by simp)
    rcases List.mem_cons.1 hw with rfl | hw
    · simp; linarith
    · simp; linarith [ih w hw, norm_nonneg a]

/-- `‖prodfac l z‖ ≥ 1` when every factor has `‖z − w‖ ≥ 1`. -/
theorem one_le_norm_prodfac (l : List ℂ) (z : ℂ) (h : ∀ w ∈ l, 1 ≤ ‖z - w‖) :
    1 ≤ ‖prodfac l z‖ := by
  induction l with
  | nil => simp [prodfac]
  | cons w l ih =>
    simp only [prodfac, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h w (by simp))
      (ih fun w' hw' => h w' (by simp [hw']))

/-- `‖prodfac l z‖ ≤ exp(#l (‖z‖ + R))` when `‖w‖ ≤ R` on `l`. -/
theorem norm_prodfac_le (l : List ℂ) (R : ℝ) (z : ℂ) (h : ∀ w ∈ l, ‖w‖ ≤ R) :
    ‖prodfac l z‖ ≤ Real.exp (l.length * (‖z‖ + R)) := by
  induction l with
  | nil => simp [prodfac]
  | cons w l ih =>
    simp only [prodfac, norm_mul, List.length_cons]
    have h1 : ‖z - w‖ ≤ Real.exp (‖z‖ + R) := by
      have := norm_sub_le z w
      have := h w (by simp)
      linarith [Real.add_one_le_exp (‖z‖ + R)]
    have h2 := ih fun w' hw' => h w' (by simp [hw'])
    calc ‖z - w‖ * ‖prodfac l z‖ ≤ Real.exp (‖z‖ + R) * Real.exp (l.length * (‖z‖ + R)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; push_cast; ring_nf

/-- An entire zero-free `G` with `‖G z‖ ≤ exp(4(‖z‖ + 2) log(‖z‖ + 2))` for `‖z‖ ≥ R`
satisfies `COrderOne.SubQuadLog`. -/
theorem subQuadLog_of_far_bound (G : ℂ → ℂ) (hG : Continuous G) (hne : ∀ z, G z ≠ 0) (R : ℝ)
    (hfar : ∀ z, R ≤ ‖z‖ → ‖G z‖ ≤ Real.exp (4 * (‖z‖ + 2) * Real.log (‖z‖ + 2))) :
    COrderOne.SubQuadLog G := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hG.continuousOn
  set K := max C 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  set φ : ℝ → ℝ := fun r => 4 * (max r 0 + 2) * Real.log (max r 0 + 2) with hφ
  have hφ0 : ∀ r, 0 ≤ φ r := fun r => by
    have : (0 : ℝ) ≤ max r 0 := le_max_right _ _
    have : 0 ≤ Real.log (max r 0 + 2) := Real.log_nonneg (by linarith)
    simp only [hφ]; positivity
  refine ⟨fun r => Real.log K + φ r, fun r1 r2 h => ?_, fun z => ?_, fun ε hε => ?_⟩
  · have ha : (0 : ℝ) ≤ max r1 0 := le_max_right _ _
    have hab : max r1 0 ≤ max r2 0 := max_le_max h le_rfl
    have hla : 0 ≤ Real.log (max r1 0 + 2) := Real.log_nonneg (by linarith)
    have hl : Real.log (max r1 0 + 2) ≤ Real.log (max r2 0 + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    simp only [hφ]
    have := mul_le_mul (show 4 * (max r1 0 + 2) ≤ 4 * (max r2 0 + 2) by linarith) hl hla
      (by linarith)
    linarith
  · have hpos : 0 < ‖G z‖ := norm_pos_iff.2 (hne z)
    by_cases hz : ‖z‖ ≤ R
    · have : ‖G z‖ ≤ K := (hC z (by simpa using hz)).trans (le_max_left _ _)
      have := Real.log_le_log hpos this
      linarith [hφ0 ‖z‖]
    · have h := Real.log_le_log hpos (hfar z (by linarith))
      rw [Real.log_exp] at h
      have : φ ‖z‖ = 4 * (‖z‖ + 2) * Real.log (‖z‖ + 2) := by
        simp only [hφ, max_eq_left (norm_nonneg z)]
      linarith
  · -- `log K + 4 (r + 2) log (r + 2) = o(r²)`
    have hlog : (fun r : ℝ => Real.log (r + 2)) =o[atTop] fun r => r + 2 :=
      Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right _ 2 tendsto_id)
    have hO : (fun r : ℝ => r + 2) =O[atTop] fun r => r := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop 2] with r hr
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]; linarith
    have hprod : (fun r : ℝ => (r + 2) * Real.log (r + 2)) =o[atTop] fun r => r * r :=
      hO.mul_isLittleO (hlog.trans_isBigO hO)
    have hc : (fun _ : ℝ => Real.log K) =o[atTop] fun r => r * r := by
      refine isLittleO_const_left.2 (Or.inr ?_)
      have : Tendsto (fun r : ℝ => r * r) atTop atTop := tendsto_id.atTop_mul_atTop₀ tendsto_id
      exact tendsto_norm_atTop_atTop.comp this
    have hsum : (fun r => Real.log K + φ r) =o[atTop] fun r => r * r := by
      refine (hc.add (hprod.const_mul_left 4)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 0] with r hr
      simp only [hφ, max_eq_left hr]; ring
    obtain ⟨R', hR'⟩ := eventually_atTop.1 (hsum.def hε)
    refine ⟨max R' 1, by positivity, fun r hr => ?_⟩
    have h := hR' r (le_trans (le_max_left _ _) hr)
    have hr0 : 0 ≤ r := le_trans zero_le_one (le_trans (le_max_right _ _) hr)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hr0 hr0)] at h
    nlinarith [le_abs_self (Real.log K + φ r)]

/-- **`ξ` is not a polynomial times a zero-free entire function**: there is no list `l` and
entire zero-free `G` with `ξ = prodfac l · G`. -/
theorem xi_ne_poly_mul_zeroFree (l : List ℂ) (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hne : ∀ z, G z ≠ 0) (hid : ∀ z, XiC z = prodfac l z * G z) : False := by
  set R1 := (l.map (‖·‖)).sum
  have hR1 := norm_le_sum l
  have hR10 : 0 ≤ R1 := List.sum_nonneg (by simp)
  -- `G` has order-one growth off the disc `‖z‖ < R1 + 1`
  have hfar : ∀ z, R1 + 1 ≤ ‖z‖ →
      ‖G z‖ ≤ Real.exp (4 * (‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
    intro z hz
    have hP : 1 ≤ ‖prodfac l z‖ := one_le_norm_prodfac l z fun w hw => by
      have := norm_sub_norm_le z w
      linarith [hR1 w hw]
    have hX := XiGrowthBound.XiC_order1_bound z
    rw [hid z, norm_mul] at hX
    nlinarith [norm_nonneg (G z)]
  obtain ⟨A, b, hA, hGe⟩ := COrderOne.order_one_mathlib hG hne
    (subQuadLog_of_far_bound G hG.continuous hne (R1 + 1) hfar)
  -- hence `‖ξ(2N)‖ ≤ K · E^M` along `2N = 2(M + 1)`
  set n : ℝ := (l.length : ℝ)
  set c : ℝ := n + ‖b‖
  have hc0 : 0 ≤ c := by positivity
  set E := Real.exp (2 * c)
  set K := ‖A‖ * Real.exp (n * R1) * E
  have hK : 0 < K := by have := norm_pos_iff.2 hA; positivity
  have hE : 0 < E := Real.exp_pos _
  have hub : ∀ M : ℕ, ‖TDLean.FE.xi (XiRealGrowth.s M : ℂ)‖ ≤ K * E ^ M := by
    intro M
    rw [← RiemannXiEntire.XiC_eq_xi, hid, hGe, norm_mul, norm_mul, Complex.norm_exp]
    set x : ℝ := XiRealGrowth.s M with hx
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
    have h1 := norm_prodfac_le l R1 (x : ℂ) hR1
    rw [hxn] at h1
    have h2 : (b * (x : ℂ)).re ≤ ‖b‖ * x := by
      have := Complex.re_le_norm (b * (x : ℂ))
      rwa [norm_mul, hxn] at this
    have hxM : x = 2 * (M : ℝ) + 2 := by rw [hx]; simp [XiRealGrowth.s, XiRealGrowth.N]; ring
    have hEM : K * E ^ M = ‖A‖ * Real.exp (n * (x + R1) + ‖b‖ * x) := by
      simp only [K, E]
      rw [← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, hxM]
      congr 2; simp only [c]; ring
    rw [hEM]
    calc ‖prodfac l x‖ * (‖A‖ * Real.exp (b * (x : ℂ)).re)
        ≤ Real.exp (n * (x + R1)) * (‖A‖ * Real.exp (‖b‖ * x)) := by
          gcongr
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]
  -- contradiction with super-exponential growth along the even integers
  have hlim := XiRealGrowth.xi_even_superexponential (2 * E) (by positivity)
  obtain ⟨M, hM⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds (inv_pos.2 hK)))).imp
    fun M h => h M le_rfl
  have hxpos : 0 < ‖TDLean.FE.xi (XiRealGrowth.s M : ℂ)‖ := by
    rw [← RiemannXiEntire.XiC_eq_xi]
    refine lt_of_lt_of_le ?_ (XiRealGrowth.xi_even_value_ge M)
    have := Nat.factorial_pos M
    positivity
  have hlow : K⁻¹ ≤ (2 * E) ^ M / ‖TDLean.FE.xi (XiRealGrowth.s M : ℂ)‖ := by
    calc K⁻¹ ≤ 2 ^ M / K := by
          rw [div_eq_mul_inv]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = (2 * E) ^ M / (K * E ^ M) := by
          rw [mul_pow]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hxpos (hub M)
  linarith

/-- **The zeros of `ξ` are unbounded**: for every `R0` some zero has `‖z‖ ≥ R0`. -/
theorem xi_zeros_unbounded (R0 : ℝ) : ∃ z, XiC z = 0 ∧ R0 ≤ ‖z‖ := by
  by_contra h
  push_neg at h
  set R1 := max R0 1
  obtain ⟨l, G, Hid, Hhol, -, Hfree, -⟩ := xi_finite_factor R1 (by positivity)
    fun z hz => lt_of_lt_of_le (h z hz) (le_max_left _ _)
  exact xi_ne_poly_mul_zeroFree l G (fun z => (Hhol z).choose_spec.differentiableAt) Hfree Hid

/-- **`Hall` is false**: the hypothesis of `xi_finite_factor` fails for every `R0`, so the
Rocq theorem is vacuous. -/
theorem not_Hall (R0 : ℝ) : ¬ ∀ z, XiC z = 0 → ‖z‖ < R0 := fun h => by
  obtain ⟨z, hz, hR⟩ := xi_zeros_unbounded R0
  exact absurd (h z hz) (not_lt.2 hR)

/-- **`ξ` has infinitely many zeros.** -/
theorem xi_zeros_infinite : {z : ℂ | XiC z = 0}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image (‖·‖)).bddAbove
  obtain ⟨z, hz, hR⟩ := xi_zeros_unbounded (B + 1)
  have := hB ⟨z, hz, rfl⟩
  linarith

/-- The same for the repository's `ξ = TDLean.FE.xi`. -/
theorem FE_xi_zeros_infinite : {z : ℂ | TDLean.FE.xi z = 0}.Infinite := by
  rw [← RiemannXiEntire.XiC_eq_xi]; exact xi_zeros_infinite

end TDLean.Spectral.XiFiniteFactor
