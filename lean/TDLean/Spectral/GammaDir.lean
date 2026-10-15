/-
  TDLean.Spectral.GammaDir

  ORACLE: spectral-theory/GammaDir.v

  WHAT THE ROCQ FILE PROVES (all 21 results and the 6 definitions ported with their names).
  With the Weierstrass factor `wcf z k = (1 + z/k) e^{−z/k}` (`GammaCWeierstrass.wcf`) and,
  for `Re z > 0`, the angle `wang z k = arctan (Im z/k / (1 + Re z/k)) − Im z/k` (`wang z 0 = 0`):
  * `atan_sandwich`: `0 ≤ u − arctan u ≤ u³` for `u ≥ 0`;
  * `dir_wcf`, `dir_Pprod`: `wcf z k` points in direction `wang z k`, the partial product
    `∏_{k≤N} wcf z k` in direction `wangsum z N = Σ_{k≤N} wang z k` (`CPolarDir.PosDir`);
  * for `Im z ≥ 0`: `0 ≤ −wang z (m+1) ≤ Kang z/(m+1)²`, `Kang z = Re z·Im z + Im z³`
    (`wang_bound`), so `wangsum z N → Wangl z` (`negwang_growing`, `negwang_ub`, `Wangl_cv`);
  * `dir_Wc`, `dir_Pc`: if `Wc z ≠ 0` then `Wc z` points in direction `Wangl z` and
    `Pc z = z e^{γz} Wc z` in direction `Pang z = arctan (Im z/Re z) + γ Im z + Wangl z`;
  * tail bounds `|Wangl z − wangsum z N| ≤ Kang z/N` (`Wangl_tail`) and the sharp
    `≤ Re z Im z/N + Im z³/(2N²)` (`Wangl_tail2`), with the helpers `div_nonneg`,
    `Kang_nonneg`, `sum_scal_l`, `sum_le_termwise`, `wangsum_neg`, `dir_self`,
    `negwang_mono`, `negwang_step`, `wang_bound2`, `negwang_step2`.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `INR` the cast, `atan` is `Real.arctan`,
  `sum_f_R0 f N` is `Σ_{k ∈ range (N+1)}`, `Un_cv` is `Tendsto … atTop (𝓝 ·)`, `Un_growing` is
  the step inequality, `has_ub` is `BddAbove (range ·)`. Rocq's `Wangl` is `−proj1_sig` of
  `growing_cv`; here it is `−⨆ n, negwang z n` (the same limit) under the same guard
  `0 < Re z ∧ 0 ≤ Im z` (else `0`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Wc_ne0`: `Wc z ≠ 0` for `Re z > 0` (`Pc = 1/Γ`, `GammaCWeierstrass.Pc_eq_inv_Gamma`), so
    the hypothesis of `dir_Wc`, `dir_Pc` is always met: `dir_Wc'`, `dir_Pc'`.
  * **`Pang_eq_neg_arg_Gamma`**: `(Pang z : Real.Angle) = −arg Γ(z)` (mathlib's
    `Complex.Gamma`, `Complex.arg`) for `Re z > 0`, `Im z ≥ 0`: the arctan series computes the
    argument of `Γ` modulo `2π`.
  * `hasSum_wang`: `HasSum (wang z) (Wangl z)` (mathlib's unconditional sum).

  FINDINGS. All true as stated, none vacuous. The hypothesis `Wc z ≠ 0` of `dir_Wc`, `dir_Pc`
  is redundant on `Re z > 0` (`Wc_ne0`).
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CSeries
import TDLean.Spectral.CInfProd
import TDLean.Spectral.CPolarDir
import TDLean.Spectral.GammaC
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.EulerMascheroni

namespace TDLean.Spectral.GammaDir

open Filter Topology Finset
open TDLean.Spectral.CPolarDir (PosDir PosDir_C1 PosDir_mul dir_atan dir_Cexpf PosDir_lim
  PosDir_iff_arg)
open TDLean.Spectral.CInfProd (Pprod Pprod_S)
open TDLean.Spectral.GammaCWeierstrass (wcf Wc Pc Wc_tendsto Pc_eq_inv_Gamma invsq_bound)
open TDLean.Spectral.EulerMascheroni (gamma)

/-! ## `0 ≤ u − arctan u ≤ u³` -/

/-- ORACLE: spectral-theory/GammaDir.v : atan_sandwich. `0 ≤ u − arctan u ≤ u³` for `u ≥ 0`. -/
theorem atan_sandwich (u : ℝ) (Hu : 0 ≤ u) : 0 ≤ u - Real.arctan u ∧ u - Real.arctan u ≤ u ^ 3 := by
  rcases Hu.lt_or_eq with Hpos | Heq
  · have hd : ∀ x ∈ Set.Ioo 0 u, HasDerivAt (fun x => x - Real.arctan x)
        (1 - 1 / (1 + x ^ 2)) x := fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
    have hc : ContinuousOn (fun x => x - Real.arctan x) (Set.Icc 0 u) :=
      (continuous_id.sub Real.continuous_arctan).continuousOn
    obtain ⟨c, ⟨hc0, hcu⟩, hfc⟩ := exists_hasDerivAt_eq_slope _ _ Hpos hc hd
    simp only [Real.arctan_zero, sub_zero] at hfc
    have hf : u - Real.arctan u = (1 - 1 / (1 + c ^ 2)) * u := by
      rw [hfc]; field_simp
    have hden : 0 < 1 + c ^ 2 := by positivity
    have hlo : 0 ≤ 1 - 1 / (1 + c ^ 2) := by
      rw [sub_nonneg, div_le_one hden]; nlinarith
    have hhi : 1 - 1 / (1 + c ^ 2) ≤ u ^ 2 := by
      have : 1 - 1 / (1 + c ^ 2) = c ^ 2 / (1 + c ^ 2) := by field_simp; ring
      rw [this, div_le_iff₀ hden]; nlinarith
    rw [hf]
    exact ⟨mul_nonneg hlo Hpos.le, by nlinarith⟩
  · subst Heq; simp

/-! ## The angle of the `k`-th Weierstrass factor -/

/-- ORACLE (definition): spectral-theory/GammaDir.v : wang.
`arctan (Im z/k / (1 + Re z/k)) − Im z/k`, `wang z 0 = 0`. -/
noncomputable def wang (z : ℂ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => Real.arctan (z.im / ((m + 1 : ℕ) : ℝ) / (1 + z.re / ((m + 1 : ℕ) : ℝ)))
      - z.im / ((m + 1 : ℕ) : ℝ)

/-- ORACLE: spectral-theory/GammaDir.v : dir_wcf. `wcf z k` points in direction `wang z k`. -/
theorem dir_wcf (z : ℂ) (k : ℕ) (Hz : 0 < z.re) : PosDir (wang z k) (wcf z k) := by
  rcases k with _ | m
  · exact PosDir_C1
  · set K : ℝ := ((m + 1 : ℕ) : ℝ) with hK
    have hKpos : 0 < K := by positivity
    have E1 : (1 + z / ((m + 1 : ℕ) : ℂ)) = (⟨1 + z.re / K, z.im / K⟩ : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.one_re, Complex.div_natCast_re, hK]
      · simp only [Complex.add_im, Complex.one_im, Complex.div_natCast_im, hK, zero_add]
    have h := PosDir_mul (dir_atan (1 + z.re / K) (z.im / K) (by positivity))
      (dir_Cexpf (-(z / ((m + 1 : ℕ) : ℂ))))
    rw [← E1] at h
    convert h using 1
    simp only [wang, Complex.neg_im, Complex.div_natCast_im, hK]
    ring

/-- ORACLE (definition): spectral-theory/GammaDir.v : wangsum. `Σ_{k≤N} wang z k`. -/
noncomputable def wangsum (z : ℂ) (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), wang z k

/-- ORACLE: spectral-theory/GammaDir.v : dir_Pprod.
The partial product `∏_{k≤N} wcf z k` points in direction `wangsum z N`. -/
theorem dir_Pprod (z : ℂ) (N : ℕ) (Hz : 0 < z.re) : PosDir (wangsum z N) (Pprod (wcf z) N) := by
  induction N with
  | zero => simpa [wangsum, Pprod] using dir_wcf z 0 Hz
  | succ N ih =>
    rw [Pprod_S, wangsum, sum_range_succ]
    exact PosDir_mul ih (dir_wcf z (N + 1) Hz)

/-! ## Convergence of the angle series -/

/-- ORACLE: spectral-theory/GammaDir.v : div_nonneg. -/
theorem div_nonneg (a b : ℝ) (Ha : 0 ≤ a) (Hb : 0 < b) : 0 ≤ a / b :=
  _root_.div_nonneg Ha Hb.le

/-- ORACLE (definition): spectral-theory/GammaDir.v : Kang. `Re z · Im z + Im z³`. -/
noncomputable def Kang (z : ℂ) : ℝ := z.re * z.im + z.im ^ 3

/-- ORACLE: spectral-theory/GammaDir.v : Kang_nonneg. -/
theorem Kang_nonneg (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) : 0 ≤ Kang z := by
  unfold Kang; positivity

/-- The two pieces of `−wang z (m+1) = (v − u) + (u − arctan u)`, `v = y/k`, `u = v/(1+x/k)`:
`0 ≤ v − u ≤ xy/k²` and `0 ≤ u − arctan u ≤ y³/k³`. -/
theorem wang_pieces (z : ℂ) (m : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) :
    ∃ a b : ℝ, -wang z (m + 1) = a + b ∧ 0 ≤ a ∧ a ≤ z.re * z.im / ((m + 1 : ℕ) : ℝ) ^ 2 ∧
      0 ≤ b ∧ b ≤ z.im ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 3 := by
  set k : ℝ := ((m + 1 : ℕ) : ℝ) with hk
  have hk1 : 1 ≤ k := by rw [hk]; exact_mod_cast Nat.succ_pos m
  have hk0 : 0 < k := by linarith
  set x := z.re
  set y := z.im
  set v := y / k with hv
  set d := 1 + x / k with hd
  set u := v / d with hu
  have hxk : 0 < x / k := _root_.div_pos Hx hk0
  have hd0 : 0 < d := by rw [hd]; linarith
  have hv0 : 0 ≤ v := _root_.div_nonneg Hy hk0.le
  have hu0 : 0 ≤ u := _root_.div_nonneg hv0 hd0.le
  have hud : u * d = v := by rw [hu]; field_simp
  have huv : u ≤ v := by nlinarith
  obtain ⟨hs0, hs1⟩ := atan_sandwich u hu0
  refine ⟨v - u, u - Real.arctan u, ?_, ?_, ?_, hs0, ?_⟩
  · simp only [wang, ← hk]; ring
  · linarith
  · have h1 : v - u = u * (x / k) := by rw [← hud, hd]; ring
    have h2 : v * (x / k) = x * y / k ^ 2 := by rw [hv]; field_simp
    rw [h1, ← h2]; exact mul_le_mul_of_nonneg_right huv hxk.le
  · have h3 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hu0 huv 3
    have h4 : v ^ 3 = y ^ 3 / k ^ 3 := by rw [hv, div_pow]
    linarith

/-- ORACLE: spectral-theory/GammaDir.v : wang_bound.
`0 ≤ −wang z (m+1) ≤ Kang z/(m+1)²` for `Re z > 0`, `Im z ≥ 0`. -/
theorem wang_bound (z : ℂ) (m : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) :
    0 ≤ -wang z (m + 1) ∧ -wang z (m + 1) ≤ Kang z / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨a, b, he, ha0, ha1, hb0, hb1⟩ := wang_pieces z m Hx Hy
  set k : ℝ := ((m + 1 : ℕ) : ℝ) with hk
  have hk1 : 1 ≤ k := by rw [hk]; exact_mod_cast Nat.succ_pos m
  have hy3 : 0 ≤ z.im ^ 3 := pow_nonneg Hy 3
  have h3 : z.im ^ 3 / k ^ 3 ≤ z.im ^ 3 / k ^ 2 :=
    div_le_div_of_nonneg_left hy3 (by positivity) (pow_le_pow_right₀ hk1 (by norm_num))
  refine ⟨by linarith, ?_⟩
  have : Kang z / k ^ 2 = z.re * z.im / k ^ 2 + z.im ^ 3 / k ^ 2 := by rw [Kang, add_div]
  linarith

/-! ## Summation helpers -/

/-- ORACLE: spectral-theory/GammaDir.v : sum_scal_l. -/
theorem sum_scal_l (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), c * f k = c * ∑ k ∈ range (N + 1), f k :=
  (mul_sum _ _ _).symm

/-- ORACLE: spectral-theory/GammaDir.v : sum_le_termwise. -/
theorem sum_le_termwise (f g : ℕ → ℝ) (N : ℕ) (H : ∀ k, f k ≤ g k) :
    ∑ k ∈ range (N + 1), f k ≤ ∑ k ∈ range (N + 1), g k :=
  sum_le_sum fun k _ => H k

/-- ORACLE (definition): spectral-theory/GammaDir.v : negwang. `Σ_{k≤N} −wang z k`. -/
noncomputable def negwang (z : ℂ) (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), -wang z k

/-- ORACLE: spectral-theory/GammaDir.v : wangsum_neg. -/
theorem wangsum_neg (z : ℂ) (N : ℕ) : wangsum z N = -negwang z N := by
  rw [wangsum, negwang, sum_neg_distrib, neg_neg]

/-- ORACLE: spectral-theory/GammaDir.v : negwang_growing.
(Rocq's `Un_growing`: `negwang z n ≤ negwang z (n+1)`.) -/
theorem negwang_growing (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (n : ℕ) :
    negwang z n ≤ negwang z (n + 1) := by
  rw [negwang, negwang, sum_range_succ _ (n + 1)]
  linarith [(wang_bound z n Hx Hy).1]

theorem negwang_monotone (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) : Monotone (negwang z) :=
  monotone_nat_of_le_succ (negwang_growing z Hx Hy)

/-- `−wang z k ≤ Kang z / k²` for every `k` (`k = 0`: both sides `0`). -/
theorem negwang_term (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (k : ℕ) :
    -wang z k ≤ Kang z * ((k : ℝ) ^ 2)⁻¹ := by
  rcases k with _ | m
  · simp [wang]
  · rw [← div_eq_mul_inv]; exact (wang_bound z m Hx Hy).2

/-- The explicit bound behind `negwang_ub`: `negwang z n ≤ 2 Kang z`. -/
theorem negwang_le (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (n : ℕ) :
    negwang z n ≤ 2 * Kang z := by
  calc negwang z n ≤ ∑ k ∈ range (n + 1), Kang z * ((k : ℝ) ^ 2)⁻¹ :=
        sum_le_termwise _ _ n (negwang_term z Hx Hy)
    _ = Kang z * ∑ k ∈ range (n + 1), ((k : ℝ) ^ 2)⁻¹ := sum_scal_l _ _ n
    _ ≤ Kang z * 2 := mul_le_mul_of_nonneg_left (invsq_bound n) (Kang_nonneg z Hx Hy)
    _ = 2 * Kang z := mul_comm _ _

/-- ORACLE: spectral-theory/GammaDir.v : negwang_ub. (Rocq's `has_ub`; bound `2 Kang z`.) -/
theorem negwang_ub (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) : BddAbove (Set.range (negwang z)) :=
  ⟨2 * Kang z, by rintro _ ⟨n, rfl⟩; exact negwang_le z Hx Hy n⟩

/-- ORACLE (definition): spectral-theory/GammaDir.v : Wangl.
The limiting angle `−lim negwang z` (Rocq: `−proj1_sig growing_cv`); `0` off the domain. -/
noncomputable def Wangl (z : ℂ) : ℝ := if 0 < z.re ∧ 0 ≤ z.im then -(⨆ n, negwang z n) else 0

theorem negwang_tendsto (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) :
    Tendsto (negwang z) atTop (𝓝 (-Wangl z)) := by
  rw [Wangl, if_pos ⟨Hx, Hy⟩, neg_neg]
  exact tendsto_atTop_ciSup (negwang_monotone z Hx Hy) (negwang_ub z Hx Hy)

/-- ORACLE: spectral-theory/GammaDir.v : Wangl_cv. `wangsum z N → Wangl z`. -/
theorem Wangl_cv (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) :
    Tendsto (wangsum z) atTop (𝓝 (Wangl z)) := by
  have := (negwang_tendsto z Hx Hy).neg
  rw [neg_neg] at this
  exact this.congr fun N => (wangsum_neg z N).symm

/-! ## Directions -/

/-- ORACLE: spectral-theory/GammaDir.v : dir_self. `z` points in direction `arctan (Im z/Re z)`. -/
theorem dir_self (z : ℂ) (Hz : 0 < z.re) : PosDir (Real.arctan (z.im / z.re)) z := by
  simpa using dir_atan z.re z.im Hz

/-- ORACLE: spectral-theory/GammaDir.v : dir_Wc.
If `Wc z ≠ 0`, the Weierstrass product `Wc z` points in direction `Wangl z`. -/
theorem dir_Wc (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (Hne : Wc z ≠ 0) :
    PosDir (Wangl z) (Wc z) :=
  PosDir_lim (Wc_tendsto z) (Wangl_cv z Hx Hy) (fun N => dir_Pprod z N Hx) Hne

/-- ORACLE (definition): spectral-theory/GammaDir.v : Pang.
`arctan (Im z/Re z) + γ Im z + Wangl z`. -/
noncomputable def Pang (z : ℂ) : ℝ := Real.arctan (z.im / z.re) + gamma * z.im + Wangl z

/-- ORACLE: spectral-theory/GammaDir.v : dir_Pc.
If `Wc z ≠ 0`, `Pc z = z e^{γz} Wc z` points in direction `Pang z`. -/
theorem dir_Pc (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (Hne : Wc z ≠ 0) :
    PosDir (Pang z) (Pc z) := by
  have he : PosDir (gamma * z.im) (Complex.exp ((gamma : ℂ) * z)) := by
    simpa [Complex.mul_im] using dir_Cexpf ((gamma : ℂ) * z)
  exact PosDir_mul (PosDir_mul (dir_self z Hx) he) (dir_Wc z Hx Hy Hne)

/-! ## The tail bound `Kang z / N` -/

/-- ORACLE: spectral-theory/GammaDir.v : negwang_mono. -/
theorem negwang_mono (z : ℂ) (n m : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (Hnm : n ≤ m) :
    negwang z n ≤ negwang z m :=
  negwang_monotone z Hx Hy Hnm

theorem negwang_succ (z : ℂ) (n : ℕ) : negwang z (n + 1) = negwang z n + -wang z (n + 1) := by
  rw [negwang, negwang, sum_range_succ _ (n + 1)]

/-- ORACLE: spectral-theory/GammaDir.v : negwang_step.
`negwang z (N+j) ≤ negwang z N + Kang z (1/N − 1/(N+j))` for `N ≥ 1`. -/
theorem negwang_step (z : ℂ) (N j : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (HN : 1 ≤ N) :
    negwang z (N + j) ≤ negwang z N + Kang z * ((N : ℝ)⁻¹ - ((N + j : ℕ) : ℝ)⁻¹) := by
  have HK := Kang_nonneg z Hx Hy
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, negwang_succ]
    have hb := (wang_bound z (N + j) Hx Hy).2
    have hm : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + j by omega)
    set m : ℝ := ((N + j : ℕ) : ℝ)
    have hS : ((N + j + 1 : ℕ) : ℝ) = m + 1 := by push_cast [m]; ring
    rw [hS] at hb ⊢
    have htel : 1 / (m + 1) ^ 2 ≤ m⁻¹ - (m + 1)⁻¹ := by
      rw [inv_sub_inv (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    have : Kang z / (m + 1) ^ 2 ≤ Kang z * (m⁻¹ - (m + 1)⁻¹) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htel HK
    nlinarith

/-- If every partial sum is below `negwang z N + B`, the remainder is at most `B`. -/
theorem tail_of_bound (z : ℂ) (N : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (B : ℝ)
    (H : ∀ n, negwang z n ≤ negwang z N + B) : |Wangl z - wangsum z N| ≤ B := by
  have hlim := negwang_tendsto z Hx Hy
  have hle : -Wangl z ≤ negwang z N + B := le_of_tendsto' hlim H
  have hge : negwang z N ≤ -Wangl z := (negwang_monotone z Hx Hy).ge_of_tendsto hlim N
  rw [wangsum_neg, abs_le]
  constructor <;> linarith

/-- ORACLE: spectral-theory/GammaDir.v : Wangl_tail.
`|Wangl z − wangsum z N| ≤ Kang z / N` for `N ≥ 1`. -/
theorem Wangl_tail (z : ℂ) (N : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (HN : 1 ≤ N) :
    |Wangl z - wangsum z N| ≤ Kang z / N := by
  have HK := Kang_nonneg z Hx Hy
  have hN : (0 : ℝ) < N := by exact_mod_cast HN
  refine tail_of_bound z N Hx Hy _ fun n => ?_
  rcases le_or_gt n N with h | h
  · have := negwang_mono z n N Hx Hy h
    have : 0 ≤ Kang z / N := _root_.div_nonneg HK hN.le
    linarith
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hs := negwang_step z N j Hx Hy HN
    have : Kang z * ((N : ℝ)⁻¹ - ((N + j : ℕ) : ℝ)⁻¹) ≤ Kang z / N := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by have : (0 : ℝ) ≤ ((N + j : ℕ) : ℝ)⁻¹ := by positivity
                                          linarith) HK
    linarith

/-! ## The sharp tail bound -/

/-- ORACLE: spectral-theory/GammaDir.v : wang_bound2.
`−wang z (m+1) ≤ Re z Im z/(m+1)² + Im z³/(m+1)³`. -/
theorem wang_bound2 (z : ℂ) (m : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) :
    -wang z (m + 1) ≤ z.re * z.im / ((m + 1 : ℕ) : ℝ) ^ 2 + z.im ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 3 := by
  obtain ⟨a, b, he, -, ha1, -, hb1⟩ := wang_pieces z m Hx Hy
  linarith

/-- ORACLE: spectral-theory/GammaDir.v : negwang_step2.
`negwang z (N+j) ≤ negwang z N + Re z Im z (1/N − 1/(N+j)) + Im z³/2 (1/N² − 1/(N+j)²)`. -/
theorem negwang_step2 (z : ℂ) (N j : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (HN : 1 ≤ N) :
    negwang z (N + j) ≤ negwang z N
      + z.re * z.im * ((N : ℝ)⁻¹ - ((N + j : ℕ) : ℝ)⁻¹)
      + z.im ^ 3 / 2 * (((N : ℝ) ^ 2)⁻¹ - (((N + j : ℕ) : ℝ) ^ 2)⁻¹) := by
  have Hxy : 0 ≤ z.re * z.im := mul_nonneg Hx.le Hy
  have Hy3 : 0 ≤ z.im ^ 3 := pow_nonneg Hy 3
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, negwang_succ]
    have hb := wang_bound2 z (N + j) Hx Hy
    have hm : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + j by omega)
    set m : ℝ := ((N + j : ℕ) : ℝ)
    have hS : ((N + j + 1 : ℕ) : ℝ) = m + 1 := by push_cast [m]; ring
    rw [hS] at hb ⊢
    have T1 : 1 / (m + 1) ^ 2 ≤ m⁻¹ - (m + 1)⁻¹ := by
      rw [inv_sub_inv (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    have T2 : 1 / (m + 1) ^ 3 ≤ (m ^ 2)⁻¹ / 2 - ((m + 1) ^ 2)⁻¹ / 2 := by
      have e : (m ^ 2)⁻¹ / 2 - ((m + 1) ^ 2)⁻¹ / 2 = (2 * m + 1) / (2 * m ^ 2 * (m + 1) ^ 2) := by
        field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have P1 : z.re * z.im / (m + 1) ^ 2 ≤ z.re * z.im * (m⁻¹ - (m + 1)⁻¹) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left T1 Hxy
    have P2 : z.im ^ 3 / (m + 1) ^ 3 ≤ z.im ^ 3 / 2 * ((m ^ 2)⁻¹ - ((m + 1) ^ 2)⁻¹) := by
      rw [div_eq_mul_one_div]
      calc z.im ^ 3 * (1 / (m + 1) ^ 3)
          ≤ z.im ^ 3 * ((m ^ 2)⁻¹ / 2 - ((m + 1) ^ 2)⁻¹ / 2) :=
            mul_le_mul_of_nonneg_left T2 Hy3
        _ = _ := by ring
    linarith

/-- ORACLE: spectral-theory/GammaDir.v : Wangl_tail2. The sharp tail bound
`|Wangl z − wangsum z N| ≤ Re z Im z/N + Im z³/(2N²)` for `N ≥ 1`. -/
theorem Wangl_tail2 (z : ℂ) (N : ℕ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) (HN : 1 ≤ N) :
    |Wangl z - wangsum z N| ≤ z.re * z.im / N + z.im ^ 3 / 2 / (N : ℝ) ^ 2 := by
  have Hxy : 0 ≤ z.re * z.im := mul_nonneg Hx.le Hy
  have Hy3 : 0 ≤ z.im ^ 3 := pow_nonneg Hy 3
  have hN : (0 : ℝ) < N := by exact_mod_cast HN
  have hB : 0 ≤ z.re * z.im / N + z.im ^ 3 / 2 / (N : ℝ) ^ 2 := by positivity
  refine tail_of_bound z N Hx Hy _ fun n => ?_
  rcases le_or_gt n N with h | h
  · have := negwang_mono z n N Hx Hy h
    linarith
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hs := negwang_step2 z N j Hx Hy HN
    have ha : (0 : ℝ) ≤ ((N + j : ℕ) : ℝ)⁻¹ := by positivity
    have hb : (0 : ℝ) ≤ (((N + j : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    have Q1 : z.re * z.im * ((N : ℝ)⁻¹ - ((N + j : ℕ) : ℝ)⁻¹) ≤ z.re * z.im / N := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by linarith) Hxy
    have Q2 : z.im ^ 3 / 2 * (((N : ℝ) ^ 2)⁻¹ - (((N + j : ℕ) : ℝ) ^ 2)⁻¹)
        ≤ z.im ^ 3 / 2 / (N : ℝ) ^ 2 := by
      rw [div_eq_mul_inv (z.im ^ 3 / 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-! ## Beyond Rocq: the hypothesis `Wc z ≠ 0` is automatic; `Pang z ≡ −arg Γ(z)` -/

/-- `Wc z ≠ 0` for `Re z > 0`: `z e^{γz} Wc z = Pc z = 1/Γ(z) ≠ 0`. -/
theorem Wc_ne0 (z : ℂ) (Hz : 0 < z.re) : Wc z ≠ 0 := by
  intro h
  have hP : Pc z = 0 := by rw [GammaCWeierstrass.Pc, h, mul_zero]
  rw [Pc_eq_inv_Gamma, inv_eq_zero] at hP
  exact Complex.Gamma_ne_zero_of_re_pos Hz hP

/-- `dir_Wc` without the redundant hypothesis. -/
theorem dir_Wc' (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) : PosDir (Wangl z) (Wc z) :=
  dir_Wc z Hx Hy (Wc_ne0 z Hx)

/-- `dir_Pc` without the redundant hypothesis. -/
theorem dir_Pc' (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) : PosDir (Pang z) (Pc z) :=
  dir_Pc z Hx Hy (Wc_ne0 z Hx)

/-- **The arctan series computes `arg Γ`**: for `Re z > 0`, `Im z ≥ 0`,
`arctan (Im z/Re z) + γ Im z + Wangl z ≡ −arg Γ(z) (mod 2π)` (mathlib's `Complex.Gamma`). -/
theorem Pang_eq_neg_arg_Gamma (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) :
    (Pang z : Real.Angle) = -(Complex.arg (Complex.Gamma z) : Real.Angle) := by
  rw [(PosDir_iff_arg _ _).1 (dir_Pc' z Hx Hy) |>.2, Pc_eq_inv_Gamma,
    Complex.arg_inv_coe_angle]

/-- `HasSum (wang z) (Wangl z)`: the angle series converges unconditionally (mathlib). -/
theorem hasSum_wang (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) : HasSum (wang z) (Wangl z) := by
  have hnn : ∀ k, 0 ≤ -wang z k := fun k => by
    rcases k with _ | m
    · simp [wang]
    · exact (wang_bound z m Hx Hy).1
  have ht : Tendsto (fun n => ∑ k ∈ range n, -wang z k) atTop (𝓝 (-Wangl z)) :=
    (tendsto_add_atTop_iff_nat 1).1 (negwang_tendsto z Hx Hy)
  have := ((hasSum_iff_tendsto_nat_of_nonneg hnn _).2 ht).neg
  simpa using this

end TDLean.Spectral.GammaDir
