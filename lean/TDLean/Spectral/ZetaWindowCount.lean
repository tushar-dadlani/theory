/-
  TDLean.Spectral.ZetaWindowCount

  ORACLE: spectral-theory/ZetaWindowCount.v

  WHAT THE ROCQ FILE PROVES. An UPPER bound on the number of zeros of ζ in a window of height
  `1.1`: for `tj ≥ 3`, every duplicate-free list of zeros `z` of `zF` with `0 < Re z < 1` and
  `|Im z − tj| ≤ 11/20` has length `≤ 2·Wbnd tj` (`zeta_window_count`), where
  `Wbnd tj = (log (2 Mcirc tj) − Lcen tj)/log (11/9)`, `Mcirc tj` a polynomial bound for
  `|Bfn1| = |(s − 1)ζ(s)|` on the circle of radius `37/20` about `cw tj = 11/10 + i tj`
  (`Bfn1_circle_bound`) and `Lcen tj` a lower bound for `log |Bfn1 (cw tj)|`
  (`Bfn1_centre_log_lb`, from `ZetaLowerBound.zeta_lower_log`). The engine is the peel count
  `CPeelAtCentre.peel_count_at_centre` (α = 9/20, λ = 1/53, R = 1961/20, R₂ = 100, rh = 2).
  * Zeros with `Re ≥ ½` lie in the count disk (`window_in_disk`) and are counted directly
    (`zeta_window_halfcount`); the rest are mapped there by the reflection
    `refl1 z = 1 − conj z`, which preserves zeros of ζ in the strip and `Im`
    (`zF_zero_refl1`), and the count doubles (`halve_count`, `halve_count_R`).
  * Helpers: `Re_refl1`, `Im_refl1`, `refl1_invol`, `refl1_inj`, `strip_ne1`, `zF_zero_XiC`,
    `XiC_zero_zF`, `NoDup_map_injective`, `filter_split_length`, `refl1_zero_in_strip`,
    `Cmod_lt_of_sq`, `cw_mod_ub`, `cw_sub1_lb`, `disk_re_lb`, `disk_ne1`, `cw_dom`,
    `zF_cw_pos`, `Bfn1_centre_ne0`, `Bfn1_ptcont_disk`, `Mcirc_pos`; and the Example
    `first_zero_in_count_disk` (the point `½ + 14.13 i` lies in the count disk at `tj = 14`).
  All 29 results and the definitions `refl1`, `rhalf`, `cw`, `Mcirc`, `Lcen`, `Wbnd` are ported
  with their names (`NoDup` is `List.Nodup`, `INR (length L)` is `(L.length : ℝ)`, `ln` is
  `Real.log` at positive arguments).

  BEYOND ROCQ.
  * `refl1_eq`: `refl1 z = 1 − conj z` (mathlib's `starRingEnd`).
  * **`window_finite_ncard`**: with `ζ = TDLean.Zeta.zetaCont`, the zero set
    `{z | ζ z = 0, 0 < Re z < 1, |Im z − tj| ≤ 11/20}` is finite and its `Set.ncard` is
    `≤ 2·Wbnd tj` (`tj ≥ 3`).
  * **`window_14_15_nonempty`**: the window at `tj = 29/2` contains a zero of ζ (the
    kernel-checked zero in `(14, 15)`, `XirSignChange.zetaCont_zero_14_15`), so
    `1 ≤ ncard ≤ 2·Wbnd (29/2)`: the count theorem is not vacuous.

  FINDINGS. All true, none vacuous. What is proved is only an UPPER bound, and a weak one:
  `Wbnd` grows like `log tj` (numerically `Wbnd (29/2) ≈ 51`, not certified here), so the
  bound is about a hundred zeros per window where there is in fact one. It is not `N(T)`,
  not an exact count, and it says nothing about where in the strip the zeros are (no RH
  content). The lower bound `≥ 1` comes from the separate sign-change certificate.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaOpenStrip
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.ZetaZeroPairing
import TDLean.Spectral.ZetaZeroQuadruple
import TDLean.Spectral.ZetaEMExtHolo
import TDLean.Spectral.ZetaStripBound
import TDLean.Spectral.ZetaLowerBound
import TDLean.Spectral.CPeelBoundGen
import TDLean.Spectral.CPeelAtCentre
import TDLean.Spectral.XirSignChange

namespace TDLean.Spectral.ZetaWindowCount

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.ZetaFn (zF)
open TDLean.Spectral.ZetaEMExt (Bfn1)
open TDLean.Spectral.ZetaEM (Kh Kh_nonneg)
open TDLean.Spectral.CPathIntegral (arc)
open TDLean.Spectral.CPeelAtCentre (ptcont_at ptcont_at_iff peel_count_at_centre)
open TDLean.Spectral.CPeelBoundGen (qpeel)

/-! ## 1. The reflection `z ↦ 1 − conj z` -/

/-- ORACLE (definition): spectral-theory/ZetaWindowCount.v : refl1. `1 − conj z`. -/
noncomputable def refl1 (z : ℂ) : ℂ := 1 - (starRingEnd ℂ) z

/-- `refl1 z = 1 − conj z` (definitional; mathlib's `starRingEnd ℂ`). -/
theorem refl1_eq (z : ℂ) : refl1 z = 1 - (starRingEnd ℂ) z := rfl

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Re_refl1. -/
theorem Re_refl1 (z : ℂ) : (refl1 z).re = 1 - z.re := by simp [refl1]

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Im_refl1. -/
theorem Im_refl1 (z : ℂ) : (refl1 z).im = z.im := by simp [refl1]

/-- ORACLE: spectral-theory/ZetaWindowCount.v : refl1_invol. -/
theorem refl1_invol (z : ℂ) : refl1 (refl1 z) = z := by
  apply Complex.ext <;> simp [Re_refl1, Im_refl1]

/-- ORACLE: spectral-theory/ZetaWindowCount.v : refl1_inj. -/
theorem refl1_inj (z w : ℂ) (H : refl1 z = refl1 w) : z = w := by
  rw [← refl1_invol z, ← refl1_invol w, H]

/-! ## 2. It maps zeros of `zF` in the strip to zeros -/

/-- ORACLE: spectral-theory/ZetaWindowCount.v : strip_ne1. -/
theorem strip_ne1 (z : ℂ) (_H0 : 0 < z.re) (H1 : z.re < 1) : 1 - z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this; linarith

/-- ORACLE: spectral-theory/ZetaWindowCount.v : zF_zero_XiC. -/
theorem zF_zero_XiC (z : ℂ) (H0 : 0 < z.re) (H1 : z.re < 1) (Hz : zF z = 0) : XiC z = 0 := by
  have Hne := strip_ne1 z H0 H1
  exact (GammaCNe0.XiC_zero_iff_zetaC_zero_final z H0 Hne H1).2 (by rwa [← ZetaFn.zF_eq])

/-- ORACLE: spectral-theory/ZetaWindowCount.v : XiC_zero_zF. -/
theorem XiC_zero_zF (z : ℂ) (H0 : 0 < z.re) (H1 : z.re < 1) (Hz : XiC z = 0) : zF z = 0 := by
  have Hne := strip_ne1 z H0 H1
  rw [ZetaFn.zF_eq z H0 Hne]
  exact (GammaCNe0.XiC_zero_iff_zetaC_zero_final z H0 Hne H1).1 Hz

/-- ORACLE: spectral-theory/ZetaWindowCount.v : zF_zero_refl1. -/
theorem zF_zero_refl1 (z : ℂ) (H0 : 0 < z.re) (H1 : z.re < 1) (Hz : zF z = 0) :
    zF (refl1 z) = 0 := by
  have HX := zF_zero_XiC z H0 H1 Hz
  have HR : XiC (refl1 z) = 0 :=
    ZetaZeroPairing.XiC_zero_reflect _ (ZetaZeroPairing.XiC_zero_conj HX)
  exact XiC_zero_zF _ (by rw [Re_refl1]; linarith) (by rw [Re_refl1]; linarith) HR

/-! ## 3. The halving, at the level of lists -/

/-- ORACLE (definition): spectral-theory/ZetaWindowCount.v : rhalf. `Re z ≥ ½` as a boolean. -/
noncomputable def rhalf (z : ℂ) : Bool := if (2⁻¹ : ℝ) ≤ z.re then true else false

theorem rhalf_iff (z : ℂ) : rhalf z = true ↔ (2⁻¹ : ℝ) ≤ z.re := by
  unfold rhalf; split_ifs with h <;> simp [h]

/-- ORACLE: spectral-theory/ZetaWindowCount.v : NoDup_map_injective. -/
theorem NoDup_map_injective {A B : Type*} (f : A → B) (l : List A)
    (Hinj : ∀ x y, f x = f y → x = y) (Hnd : l.Nodup) : (l.map f).Nodup :=
  Hnd.map (fun x y h => Hinj x y h)

/-- ORACLE: spectral-theory/ZetaWindowCount.v : filter_split_length. -/
theorem filter_split_length {A : Type*} (f : A → Bool) (l : List A) :
    (l.filter f).length + (l.filter fun x => !f x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l IH =>
    cases h : f a <;> simp [h] <;> omega

/-- ORACLE: spectral-theory/ZetaWindowCount.v : refl1_zero_in_strip. -/
theorem refl1_zero_in_strip (z : ℂ) (H0 : 0 < z.re) (H1 : z.re < 1) (Hz : zF z = 0) :
    zF (refl1 z) = 0 ∧ 0 < (refl1 z).re ∧ (refl1 z).re < 1 ∧ (refl1 z).im = z.im := by
  refine ⟨zF_zero_refl1 z H0 H1 Hz, ?_, ?_, Im_refl1 z⟩ <;> rw [Re_refl1] <;> linarith

/-- Zeros in the strip window. -/
def InWin (tj : ℝ) (z : ℂ) : Prop :=
  zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20

/-- Zeros in the right half of the strip window. -/
def InHalfWin (tj : ℝ) (z : ℂ) : Prop :=
  zF z = 0 ∧ 2⁻¹ ≤ z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20

/-- The split: a list of window zeros is two lists of right-half window zeros. -/
theorem halve_split (tj : ℝ) (L : List ℂ) (Hnd : L.Nodup) (Hz : ∀ z ∈ L, InWin tj z) :
    ∃ M1 M2 : List ℂ, M1.Nodup ∧ M2.Nodup ∧ (∀ z ∈ M1, InHalfWin tj z) ∧
      (∀ z ∈ M2, InHalfWin tj z) ∧ M1.length + M2.length = L.length := by
  refine ⟨L.filter rhalf, (L.filter fun x => !rhalf x).map refl1, Hnd.filter _,
    NoDup_map_injective _ _ refl1_inj (Hnd.filter _), ?_, ?_, ?_⟩
  · intro z hz
    rw [List.mem_filter] at hz
    obtain ⟨h0, h1, h2, h3⟩ := Hz z hz.1
    exact ⟨h0, (rhalf_iff z).1 hz.2, h2, h3⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    rw [List.mem_filter] at hw
    obtain ⟨h0, h1, h2, h3⟩ := Hz w hw.1
    have hlt : w.re < 2⁻¹ := by
      by_contra hc
      have := (rhalf_iff w).2 (not_lt.1 hc)
      simp [this] at hw
    obtain ⟨a, _, c, d⟩ := refl1_zero_in_strip w h1 h2 h0
    exact ⟨a, by rw [Re_refl1]; linarith, c, by rw [d]; exact h3⟩
  · rw [List.length_map]; exact filter_split_length _ _

/-- ORACLE: spectral-theory/ZetaWindowCount.v : halve_count.
If every duplicate-free list of window zeros with `Re ≥ ½` has length `≤ N`, every
duplicate-free list of window zeros in the strip has length `≤ 2N`. -/
theorem halve_count (tj : ℝ) (N : ℕ) (L : List ℂ) (Hnd : L.Nodup)
    (Hz : ∀ z ∈ L, zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20)
    (Hbd : ∀ M : List ℂ, M.Nodup →
      (∀ z ∈ M, zF z = 0 ∧ 2⁻¹ ≤ z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20) → M.length ≤ N) :
    L.length ≤ 2 * N := by
  obtain ⟨M1, M2, n1, n2, h1, h2, hl⟩ := halve_split tj L Hnd Hz
  have := Hbd M1 n1 h1
  have := Hbd M2 n2 h2
  omega

/-- ORACLE: spectral-theory/ZetaWindowCount.v : halve_count_R. `halve_count` with a real bound. -/
theorem halve_count_R (tj B : ℝ) (L : List ℂ) (Hnd : L.Nodup)
    (Hz : ∀ z ∈ L, zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20)
    (Hbd : ∀ M : List ℂ, M.Nodup →
      (∀ z ∈ M, zF z = 0 ∧ 2⁻¹ ≤ z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20) →
        (M.length : ℝ) ≤ B) :
    (L.length : ℝ) ≤ 2 * B := by
  obtain ⟨M1, M2, n1, n2, h1, h2, hl⟩ := halve_split tj L Hnd Hz
  have e1 := Hbd M1 n1 h1
  have e2 := Hbd M2 n2 h2
  rw [← hl]; push_cast; linarith

/-! ## 4. The geometry: the window sits inside the count disk -/

/-- ORACLE (definition): spectral-theory/ZetaWindowCount.v : cw. The centre `11/10 + i tj`. -/
noncomputable def cw (tj : ℝ) : ℂ := ⟨11 / 10, tj⟩

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Cmod_lt_of_sq. -/
theorem Cmod_lt_of_sq (z : ℂ) (r : ℝ) (Hr : 0 < r) (H : z.re * z.re + z.im * z.im < r * r) :
    ‖z‖ < r := by
  refine lt_of_pow_lt_pow_left₀ 2 Hr.le ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith

/-- ORACLE: spectral-theory/ZetaWindowCount.v : window_in_disk.
`½ ≤ Re z < 1`, `|Im z − tj| ≤ 11/20` ⟹ `|z − cw tj| < 333/400`. -/
theorem window_in_disk (tj : ℝ) (z : ℂ) (H1 : 2⁻¹ ≤ z.re) (H2 : z.re < 1)
    (H3 : |z.im - tj| ≤ 11 / 20) : ‖z - cw tj‖ < 333 / 400 := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 H3
  apply Cmod_lt_of_sq _ _ (by norm_num)
  simp only [sub_re, sub_im, cw]
  nlinarith

/-! ## 5. The two analytic inputs at the centre -/

/-- ORACLE: spectral-theory/ZetaWindowCount.v : cw_mod_ub. -/
theorem cw_mod_ub (tj : ℝ) (Ht : 0 ≤ tj) : ‖cw tj‖ ≤ tj + 11 / 10 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [cw]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 10), abs_of_nonneg Ht]; linarith

/-- ORACLE: spectral-theory/ZetaWindowCount.v : cw_sub1_lb. -/
theorem cw_sub1_lb (tj : ℝ) (Ht : 0 ≤ tj) : tj ≤ ‖cw tj - 1‖ := by
  have h := Complex.abs_im_le_norm (cw tj - 1)
  simp only [sub_im, cw, one_im, sub_zero] at h
  rwa [abs_of_nonneg Ht] at h

/-- ORACLE: spectral-theory/ZetaWindowCount.v : disk_re_lb. -/
theorem disk_re_lb (tj : ℝ) (s : ℂ) (_Ht : 3 ≤ tj) (Hd : ‖s - cw tj‖ ≤ 2) : -1 < s.re := by
  have h := (Complex.abs_re_le_norm (s - cw tj)).trans Hd
  simp only [sub_re, cw] at h
  linarith [(abs_le.1 h).1]

/-- ORACLE: spectral-theory/ZetaWindowCount.v : disk_ne1. -/
theorem disk_ne1 (tj : ℝ) (s : ℂ) (Ht : 3 ≤ tj) (Hd : ‖s - cw tj‖ ≤ 2) : 1 - s ≠ 0 := by
  have h := (Complex.abs_im_le_norm (s - cw tj)).trans Hd
  simp only [sub_im, cw] at h
  intro hs
  have := congrArg Complex.im hs
  simp at this
  linarith [(abs_le.1 h).1]

/-- ORACLE (definition): spectral-theory/ZetaWindowCount.v : Mcirc.
The bound for `|Bfn1|` on the circle of radius `37/20` about `cw tj`. -/
noncomputable def Mcirc (tj : ℝ) : ℝ :=
  1 + (tj + 79 / 20) * (2⁻¹ + 6⁻¹ * ((tj + 59 / 20) * (tj + 79 / 20)) * 5)

theorem norm_arc (r u : ℝ) (hr : 0 ≤ r) : ‖arc r u‖ = r := by
  rw [CPathIntegral.arc_eq_circleMap]; exact CPathIntegral.Cmod_arc r u hr

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Bfn1_circle_bound.
`|Bfn1| ≤ Mcirc tj` on the circle `|s − cw tj| = 37/20` (`tj ≥ 3`). -/
theorem Bfn1_circle_bound (tj u : ℝ) (Ht : 3 ≤ tj) :
    ‖Bfn1 (cw tj + arc (37 / 20) u)‖ ≤ Mcirc tj := by
  set s := cw tj + arc (37 / 20) u with hsdef
  have harc := norm_arc (37 / 20) u (by norm_num)
  have Hd : ‖s - cw tj‖ ≤ 2 := by rw [hsdef, add_sub_cancel_left, harc]; norm_num
  have Hre := disk_re_lb tj s Ht Hd
  have Hne := disk_ne1 tj s Ht Hd
  have Hre4 : -(3 / 4) ≤ s.re := by
    have : s.re = 11 / 10 + 37 / 20 * Real.cos u := by
      simp [hsdef, cw, CPathIntegral.arc]
    rw [this]; nlinarith [Real.neg_one_le_cos u]
  have Hmod : ‖s‖ ≤ tj + 59 / 20 := by
    refine (norm_add_le _ _).trans ?_
    rw [harc]; linarith [cw_mod_ub tj (by linarith)]
  have Hmod1 : ‖s + 1‖ ≤ tj + 79 / 20 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  have Hmodm1 : ‖s - 1‖ ≤ tj + 79 / 20 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  have HKh : Kh s ≤ 6⁻¹ * ((tj + 59 / 20) * (tj + 79 / 20)) := by
    unfold Kh
    have := norm_nonneg s
    have := norm_nonneg (s + 1)
    gcongr
  have Hinv : 1 + (s.re + 1)⁻¹ ≤ 5 := by
    have : (s.re + 1)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have HB := ZetaEMExt.Bfn1_bound s Hre Hne
  have HK0 := Kh_nonneg s
  have Hinvpos : 0 < (s.re + 1)⁻¹ := inv_pos.2 (by linarith)
  have H1 : Kh s * (1 + (s.re + 1)⁻¹) ≤ 6⁻¹ * ((tj + 59 / 20) * (tj + 79 / 20)) * 5 :=
    mul_le_mul HKh Hinv (by linarith) (by positivity)
  have H3 : ‖s - 1‖ * (2⁻¹ + Kh s * (1 + (s.re + 1)⁻¹)) ≤
      (tj + 79 / 20) * (2⁻¹ + 6⁻¹ * ((tj + 59 / 20) * (tj + 79 / 20)) * 5) :=
    mul_le_mul Hmodm1 (by linarith) (by positivity) (by linarith)
  unfold Mcirc; linarith

/-- ORACLE (definition): spectral-theory/ZetaWindowCount.v : Lcen.
`log tj + (−log 1000 − log (343 (log (2 tj) + 10)))/4`. -/
noncomputable def Lcen (tj : ℝ) : ℝ :=
  Real.log tj + (-Real.log 1000 - Real.log (343 * (Real.log (2 * tj) + 10))) / 4

/-- ORACLE: spectral-theory/ZetaWindowCount.v : cw_dom. -/
theorem cw_dom (tj : ℝ) (Ht : 3 ≤ tj) : 0 < (cw tj).re ∧ 1 - cw tj ≠ 0 :=
  ⟨by simp [cw], disk_ne1 tj _ Ht (by simp)⟩

/-- ORACLE: spectral-theory/ZetaWindowCount.v : zF_cw_pos. -/
theorem zF_cw_pos (tj : ℝ) (Ht : 3 ≤ tj) : 0 < ‖zF (cw tj)‖ := by
  have HZ := ZetaLowerBound.zeta_lower_log (11 / 10) tj (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  rcases (norm_nonneg (zF (cw tj))).lt_or_eq with h | h
  · exact h
  · exfalso
    have hc : (⟨11 / 10, tj⟩ : ℂ) = cw tj := rfl
    rw [hc, ← h] at HZ
    norm_num at HZ

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Bfn1_centre_ne0. -/
theorem Bfn1_centre_ne0 (tj : ℝ) (Ht : 3 ≤ tj) : Bfn1 (cw tj) ≠ 0 := by
  obtain ⟨H0, H1⟩ := cw_dom tj Ht
  intro hc
  have := (ZetaEMExt.Bfn1_zero_iff _ H0 H1).1 hc
  have hp := zF_cw_pos tj Ht
  rw [this, norm_zero] at hp
  exact lt_irrefl _ hp

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Bfn1_centre_log_lb.
`Lcen tj ≤ log |Bfn1 (cw tj)|` for `tj ≥ 3`. -/
theorem Bfn1_centre_log_lb (tj : ℝ) (Ht : 3 ≤ tj) : Lcen tj ≤ Real.log ‖Bfn1 (cw tj)‖ := by
  obtain ⟨H0c, H1c⟩ := cw_dom tj Ht
  set Y := ‖zF (cw tj)‖ with hY
  have HY : 0 < Y := zF_cw_pos tj Ht
  have HlnK : 0 ≤ Real.log (2 * tj) := Real.log_nonneg (by linarith)
  set K := 343 * (Real.log (2 * tj) + 10) with hK
  have HKpos : 0 < K := by rw [hK]; positivity
  have HZ := ZetaLowerBound.zeta_lower_log (11 / 10) tj (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ tj)] at HZ
  change (11 / 10 - 1 : ℝ) ^ 3 ≤ K * Y ^ 4 at HZ
  have HY4 : 0 < Y ^ 4 := by positivity
  have Hln := Real.log_le_log (by norm_num) HZ
  rw [Real.log_mul HKpos.ne' HY4.ne'] at Hln
  have h1000 : Real.log ((11 / 10 - 1 : ℝ) ^ 3) = -Real.log 1000 := by
    rw [← Real.log_inv]; norm_num
  have hp4 : Real.log (Y ^ 4) = 4 * Real.log Y := by rw [Real.log_pow]; push_cast; ring
  rw [h1000, hp4] at Hln
  set D := ‖cw tj - 1‖ with hD
  have HD : tj ≤ D := cw_sub1_lb tj (by linarith)
  have HBmod : ‖Bfn1 (cw tj)‖ = D * Y := by
    rw [ZetaEMExt.Bfn1_eq _ H0c H1c, norm_mul, hD, hY, ZetaFn.zF_eq _ H0c H1c]
  rw [HBmod, Real.log_mul (by linarith) HY.ne']
  have HlnD : Real.log tj ≤ Real.log D := Real.log_le_log (by linarith) HD
  unfold Lcen
  rw [← hK]
  linarith

/-! ## 6. The window count -/

/-- ORACLE (definition): spectral-theory/ZetaWindowCount.v : Wbnd.
`(log (2 Mcirc tj) − Lcen tj)/log (11/9)`. -/
noncomputable def Wbnd (tj : ℝ) : ℝ := (Real.log (2 * Mcirc tj) - Lcen tj) / Real.log (11 / 9)

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Bfn1_ptcont_disk. -/
theorem Bfn1_ptcont_disk (tj : ℝ) (z : ℂ) (Ht : 3 ≤ tj) (Hd : ‖z - cw tj‖ < 2) :
    ptcont_at Bfn1 z := by
  rw [ptcont_at_iff]
  obtain ⟨d, hd⟩ := ZetaEMExtHolo.Bfn1_holo z (disk_re_lb tj z Ht Hd.le) (disk_ne1 tj z Ht Hd.le)
  exact hd.continuousAt

/-- ORACLE: spectral-theory/ZetaWindowCount.v : Mcirc_pos. -/
theorem Mcirc_pos (tj : ℝ) (Ht : 3 ≤ tj) : 0 < Mcirc tj := by
  unfold Mcirc; have : 0 < tj := by linarith
  positivity

/-- ORACLE: spectral-theory/ZetaWindowCount.v : zeta_window_halfcount.
For `tj ≥ 3`, a duplicate-free list of zeros of ζ with `½ ≤ Re < 1`, `|Im − tj| ≤ 11/20`
has length `≤ Wbnd tj`. -/
theorem zeta_window_halfcount (tj : ℝ) (M : List ℂ) (Ht : 3 ≤ tj) (Hnd : M.Nodup)
    (Hz : ∀ z ∈ M, zF z = 0 ∧ 2⁻¹ ≤ z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20) :
    (M.length : ℝ) ≤ Wbnd tj := by
  have Hrad : (53⁻¹ : ℝ) * (1961 / 20) = 37 / 20 := by norm_num
  have Hcirc : ∀ u, ‖Bfn1 (cw tj + arc (53⁻¹ * (1961 / 20)) u)‖ ≤ Mcirc tj := by
    intro u; rw [Hrad]; exact Bfn1_circle_bound tj u Ht
  obtain ⟨l, Hl1, Hl2, Hl3⟩ := peel_count_at_centre (alpha := 9 / 20) (by norm_num) Bfn1
    (cw tj) 53⁻¹ (1961 / 20) 100 2 (Mcirc tj) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun z hz => ZetaEMExtHolo.Bfn1_holo z (disk_re_lb tj z Ht hz.le) (disk_ne1 tj z Ht hz.le))
    (fun z hz => Bfn1_ptcont_disk tj z Ht hz) (Bfn1_centre_ne0 tj Ht) Hcirc
  have Hincl : M ⊆ l := by
    intro z hzM
    obtain ⟨hz0, hr1, hr2, hw⟩ := Hz z hzM
    have H0 : 0 < z.re := by linarith
    have H1 := strip_ne1 z H0 hr2
    apply Hl2
    · rw [Hrad, show (9 / 20 : ℝ) * (37 / 20) = 333 / 400 by norm_num]
      exact window_in_disk tj z hr1 hr2 hw
    · exact (ZetaEMExt.Bfn1_zero_iff z H0 H1).2 hz0
  have Hlen : (M.length : ℝ) ≤ l.length := by exact_mod_cast (Hnd.subperm Hincl).length_le
  have Hq : qpeel (9 / 20) = 11 / 9 := by unfold qpeel; norm_num
  rw [Hq] at Hl3
  have Hlnq : 0 < Real.log (11 / 9) := Real.log_pos (by norm_num)
  have HB : 0 < ‖Bfn1 (cw tj)‖ := norm_pos_iff.2 (Bfn1_centre_ne0 tj Ht)
  have HM2 : 0 < 2 * Mcirc tj := by linarith [Mcirc_pos tj Ht]
  rw [Real.log_div HM2.ne' HB.ne'] at Hl3
  have Hlb := Bfn1_centre_log_lb tj Ht
  unfold Wbnd
  refine Hlen.trans (Hl3.trans ?_)
  exact div_le_div_of_nonneg_right (by linarith) Hlnq.le

/-- ORACLE: spectral-theory/ZetaWindowCount.v : zeta_window_count.
**For `tj ≥ 3`, a duplicate-free list of zeros of ζ in the strip with `|Im − tj| ≤ 11/20`
has length `≤ 2·Wbnd tj`** (an upper bound only). -/
theorem zeta_window_count (tj : ℝ) (L : List ℂ) (Ht : 3 ≤ tj) (Hnd : L.Nodup)
    (Hz : ∀ z ∈ L, zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20) :
    (L.length : ℝ) ≤ 2 * Wbnd tj :=
  halve_count_R tj (Wbnd tj) L Hnd Hz fun M HndM HzM => zeta_window_halfcount tj M Ht HndM HzM

/-! ## 7. Non-vacuity -/

/-- ORACLE: spectral-theory/ZetaWindowCount.v : first_zero_in_count_disk.
`|(½ + 14.13 i) − cw 14| < 333/400`. -/
theorem first_zero_in_count_disk :
    ‖(⟨2⁻¹, 1413 / 100⟩ : ℂ) - cw 14‖ < 333 / 400 :=
  window_in_disk 14 _ (by norm_num) (by norm_num) (by norm_num [abs_of_pos])

/-! ## Beyond Rocq: the zero set, finiteness, and a genuine zero in a window -/

/-- The zeros of `ζ = TDLean.Zeta.zetaCont` in the strip window at height `tj`. -/
def winSet (tj : ℝ) : Set ℂ :=
  {z | TDLean.Zeta.zetaCont z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20}

theorem mem_winSet_iff (tj : ℝ) (z : ℂ) :
    z ∈ winSet tj ↔ zF z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im - tj| ≤ 11 / 20 := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by rwa [ZetaFn.zF_eq_zetaCont ⟨h1, strip_ne1 z h1 h2⟩], h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by rwa [← ZetaFn.zF_eq_zetaCont ⟨h1, strip_ne1 z h1 h2⟩], h1, h2, h3⟩

/-- Every finite subset of the window has at most `2·Wbnd tj` elements (`tj ≥ 3`). -/
theorem finset_card_le (tj : ℝ) (Ht : 3 ≤ tj) (s : Finset ℂ) (hs : ↑s ⊆ winSet tj) :
    (s.card : ℝ) ≤ 2 * Wbnd tj := by
  have h := zeta_window_count tj s.toList Ht s.nodup_toList fun z hz =>
    (mem_winSet_iff tj z).1 (hs (Finset.mem_toList.1 hz))
  rwa [Finset.length_toList] at h

/-- **The window's zero set is finite, with `Set.ncard ≤ 2·Wbnd tj`** (`tj ≥ 3`,
`ζ = TDLean.Zeta.zetaCont`). -/
theorem window_finite_ncard (tj : ℝ) (Ht : 3 ≤ tj) :
    (winSet tj).Finite ∧ ((winSet tj).ncard : ℝ) ≤ 2 * Wbnd tj := by
  have hfin : (winSet tj).Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * Wbnd tj)
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have := finset_card_le tj Ht s hs
    rw [hc] at this; linarith
  refine ⟨hfin, ?_⟩
  have h := finset_card_le tj Ht hfin.toFinset (by simp)
  rwa [← Set.ncard_eq_toFinset_card _ hfin] at h

/-- **Non-vacuity**: the window at `tj = 29/2` contains a zero of ζ on the critical line
(the kernel-checked zero in `(14, 15)`), so `1 ≤ ncard ≤ 2·Wbnd (29/2)`. -/
theorem window_14_15_nonempty :
    (∃ t ∈ Set.Ioo (14 : ℝ) 15, (1 / 2 + t * I : ℂ) ∈ winSet (29 / 2)) ∧
      1 ≤ (winSet (29 / 2)).ncard ∧ ((winSet (29 / 2)).ncard : ℝ) ≤ 2 * Wbnd (29 / 2) := by
  obtain ⟨t, ht, hz⟩ := XirSignChange.zetaCont_zero_14_15
  have hmem : (1 / 2 + t * I : ℂ) ∈ winSet (29 / 2) := by
    refine ⟨hz, by simp, by norm_num, ?_⟩
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hfin, hle⟩ := window_finite_ncard (29 / 2) (by norm_num)
  refine ⟨⟨t, ht, hmem⟩, ?_, hle⟩
  exact Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos hfin).2 ⟨_, hmem⟩).ne'

end TDLean.Spectral.ZetaWindowCount
