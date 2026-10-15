/-
  TDLean.Spectral.XiZeroCount

  ORACLE: spectral-theory/XiZeroCount.v

  WHAT THE ROCQ FILE PROVES. `JensenCountComplete.jensen_count_complete` specialised to
  `F = XiC` (`= TDLean.FE.xi`, Riemann's `ξ`), with `R_B = R_c + 2` and
  `M = XiM R_c = ½ + (R_c + 1)² Tgb (R_c + 1)`:
  * `XiC_holo`, `XiC_disk_holo`, `XiC_ptcont`: `XiC` is entire, holomorphic on every disc,
    continuous; `XiC_circle_bound`: `‖XiC‖ ≤ XiM R_c` on `|z| = R_c`
    (`XiGrowthBound.XiC_growth`); `Cmod_XiC_C0`: `‖XiC 0‖ = ½`;
  * `xi_zero_count`: for `R_c > 0` a list `l` and `R_j ∈ [R_c/8, R_c/4)` with `l` listing
    (one direction each) the zeros of `ξ` in `|z| < R_j`, all nonzero;
    `#l ≤ ln(4 XiM R_c)/ln 3`; and the Jensen count for `#{ρ ∈ l : |ρ| ≤ R_j/2}`.
  All 6 Rocq lemmas/theorems and the definition `XiM` are ported with the same statements.

  BEYOND ROCQ.
  * `xi_zeros_ncard_le`: no existential radius: for `R > 0` the zeros of `ξ` in `|z| < R` form
    a finite set with `ncard ≤ (log 4 + 4(8R + 2) log(8R + 2))/log 3` — an explicit
    `n(R) = O(R log R)`, from `XiGrowthBound.XiC_order1_bound` instead of `XiM`.
  * `xi_six_zeros`: six distinct zeros of `ξ` with `|ρ| < 27`, namely `½ ± itₖ` for the three
    kernel-checked zeros `14 < t₁ < 15 < t₂ < 22 < t₃ < 26` of
    `ThirdZeroChk26.three_zeros_critical_line` and their conjugates (`ZetaZeroPairing.XiC_conj`).
  * `xi_zero_count_ge_six`: for `R_c ≥ 216` the Rocq list has `6 ≤ #l` (so it is not empty);
    `xi_zeros_ncard_bounds`: for `R ≥ 27`, `6 ≤ n(R) ≤ (log 4 + 4(8R + 2) log(8R + 2))/log 3`.

  FINDINGS. True and not vacuous, but it is an UPPER bound only: the Rocq file exhibits no
  zero of `ξ`, and for small `R_c` the list may be empty (every nontrivial zero has
  `|Im| > 14`; not proved here). The "Hadamard keystone" of the header is the finite count
  `n(r) = O(r log r)` (`xi_zeros_ncard_le` makes the `O` explicit); no Hadamard product and no
  `N(T)` (zeros by height) asymptotic is proved. The lower bound `6 ≤ n(R)` uses the
  repository's numerics, not this file. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CHoloCcontC
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CSegInt
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.JensenCount
import TDLean.Spectral.CZeroListFactor
import TDLean.Spectral.JensenCountComplete
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.XiNonzero
import TDLean.Spectral.XiGrowthBound
import TDLean.Spectral.ZetaZeroPairing
import TDLean.Spectral.ThirdZeroChk26

namespace TDLean.Spectral.XiZeroCount

open Complex Real TDLean.Spectral.CPathIntegral TDLean.Spectral.RiemannInt
  TDLean.Spectral.JensenCount
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiGrowthBound (Tgb)

/-- ORACLE: spectral-theory/XiZeroCount.v : XiC_holo. `XiC` has a derivative at every `z`. -/
theorem XiC_holo (z : ℂ) : ∃ d, HasDerivAt XiC d z :=
  ⟨_, (differentiable_XiC z).hasDerivAt⟩

/-- ORACLE: spectral-theory/XiZeroCount.v : XiC_disk_holo. Holomorphic on every disc. -/
theorem XiC_disk_holo (R : ℝ) : disk_holo XiC R := fun z _ => XiC_holo z

/-- ORACLE: spectral-theory/XiZeroCount.v : XiC_ptcont. `XiC` is (ε–δ) continuous. -/
theorem XiC_ptcont : ptcont XiC := (ptcont_iff XiC).2 differentiable_XiC.continuous

/-- ORACLE (definition): spectral-theory/XiZeroCount.v : XiM.
The circle bound `½ + (R_c + 1)² Tgb (R_c + 1)`. -/
noncomputable def XiM (Rc : ℝ) : ℝ := 2⁻¹ + (Rc + 1) ^ 2 * Tgb (Rc + 1)

theorem norm_arc (Rc u : ℝ) (hRc : 0 ≤ Rc) : ‖arc Rc u‖ = Rc := by
  rw [arc_eq_circleMap]; exact Cmod_arc Rc u hRc

/-- ORACLE: spectral-theory/XiZeroCount.v : XiC_circle_bound.
`‖XiC‖ ≤ XiM R_c` on the circle `|z| = R_c`. -/
theorem XiC_circle_bound (Rc : ℝ) (HRc : 0 < Rc) (u : ℝ) : ‖XiC (arc Rc u)‖ ≤ XiM Rc := by
  have h := XiGrowthBound.XiC_growth (arc Rc u)
  rwa [norm_arc Rc u HRc.le] at h

/-- ORACLE: spectral-theory/XiZeroCount.v : Cmod_XiC_C0. `‖XiC 0‖ = ½`. -/
theorem Cmod_XiC_C0 : ‖XiC 0‖ = 2⁻¹ := by
  rw [XiNonzero.XiC_C0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- ORACLE: spectral-theory/XiZeroCount.v : xi_zero_count.
For `R_c > 0`: a list `l` and `R_j ∈ [R_c/8, R_c/4)` with every `ρ ∈ l` a zero of `ξ`,
`0 < |ρ| < R_j`; every zero of `ξ` in `|z| < R_j` in `l`; `#l ≤ ln(4 XiM R_c)/ln 3`; and
`#{ρ ∈ l : |ρ| ≤ R_j/2} · ln 2 ≤ RiemannInt pr/(2π) − ln|ξ(0)|` for every witness `pr`. -/
theorem xi_zero_count (Rc : ℝ) (HRc : 0 < Rc) :
    ∃ (l : List ℂ) (Rj : ℝ),
      0 < Rj ∧ Rj < Rc / 4 ∧ Rc / 8 ≤ Rj ∧
      (∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rj) ∧
      (∀ rho ∈ l, XiC rho = 0) ∧
      (∀ z, ‖z‖ < Rj → XiC z = 0 → z ∈ l) ∧
      (l.length : ℝ) ≤ Real.log (4 * XiM Rc) / Real.log 3 ∧
      ∀ pr : Riemann_integrable (fun t => Real.log ‖XiC (arc Rj t)‖) 0 (2 * π),
        (count_le (Rj / 2) l : ℝ) * Real.log 2
          ≤ RiemannInt pr / (2 * π) - Real.log ‖XiC 0‖ := by
  obtain ⟨l, Rj, H1, H2, H3, H4, H5, H6, H7, H8⟩ :=
    JensenCountComplete.jensen_count_complete XiC (Rc + 2) Rc (XiM Rc) HRc (by linarith)
      XiNonzero.XiC_ne0_at0 XiC_ptcont (XiC_disk_holo (Rc + 2)) (XiC_circle_bound Rc HRc)
  refine ⟨l, Rj, H1, H2, H3, H4, H5, H6, ?_, H8⟩
  rw [Cmod_XiC_C0, show 2 * XiM Rc / 2⁻¹ = 4 * XiM Rc by ring] at H7
  exact H7

/-! ## Beyond Rocq -/

/-- The explicit order-one circle bound `‖ξ‖ ≤ exp (4(R + 2) log(R + 2))` on `|z| = R`. -/
theorem XiC_circle_order1 (Rc : ℝ) (HRc : 0 < Rc) (u : ℝ) :
    ‖XiC (arc Rc u)‖ ≤ Real.exp (4 * (Rc + 2) * Real.log (Rc + 2)) := by
  have h := XiGrowthBound.XiC_order1_bound (arc Rc u)
  rwa [norm_arc Rc u HRc.le] at h

/-- **`n(R) = O(R log R)`, explicitly.** For `R > 0` the zeros of `ξ` in `|z| < R` form a
finite set with at most `(log 4 + 4(8R + 2) log(8R + 2))/log 3` elements. -/
theorem xi_zeros_ncard_le (R : ℝ) (hR : 0 < R) :
    {z : ℂ | ‖z‖ < R ∧ XiC z = 0}.Finite ∧
      ({z : ℂ | ‖z‖ < R ∧ XiC z = 0}.ncard : ℝ)
        ≤ (Real.log 4 + 4 * (8 * R + 2) * Real.log (8 * R + 2)) / Real.log 3 := by
  have h := JensenCountComplete.zeros_ncard_le XiC (8 * R + 2) (8 * R) _ (by linarith)
    (by linarith) XiNonzero.XiC_ne0_at0 XiC_ptcont (XiC_disk_holo _)
    (XiC_circle_order1 (8 * R) (by linarith))
  rw [show 8 * R / 8 = R by ring, Cmod_XiC_C0] at h
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [show 2 * Real.exp (4 * (8 * R + 2) * Real.log (8 * R + 2)) / 2⁻¹
      = 4 * Real.exp (4 * (8 * R + 2) * Real.log (8 * R + 2)) by ring,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

/-- A zero `½ + it` of `ζ` (`TDLean.Zeta.zetaCont`) is a zero of `ξ`. -/
theorem XiC_zero_of_zeta (t : ℝ) (h : TDLean.Zeta.zetaCont (1 / 2 + t * Complex.I) = 0) :
    XiC (1 / 2 + t * Complex.I) = 0 := by
  have hre : (1 / 2 + t * Complex.I : ℂ).re = 1 / 2 := by simp
  have h0 : (1 / 2 + t * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  have h1 : (1 / 2 + t * Complex.I : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  rw [RiemannXiEntire.XiC_eq_zero_iff h0 h1]
  exact (TDLean.FE.completedZeta_eq_zero_iff (by rw [hre]; norm_num) h1).2 h

theorem norm_half_add (t : ℝ) (ht : |t| < 26) : ‖(1 / 2 + t * Complex.I : ℂ)‖ < 27 := by
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]; linarith

/-- **Six distinct zeros of `ξ` in `|z| < 27`**: `½ ± itₖ` for the kernel-checked zeros
`14 < t₁ < 15 < t₂ < 22 < t₃ < 26` of `ζ(½ + it)` (`ThirdZeroChk26`). -/
theorem xi_six_zeros :
    ∃ l : List ℂ, l.length = 6 ∧ l.Nodup ∧ ∀ z ∈ l, ‖z‖ < 27 ∧ XiC z = 0 := by
  obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, z₁, z₂, z₃⟩ := ThirdZeroChk26.three_zeros_critical_line
  let w : ℝ → ℂ := fun t => 1 / 2 + t * Complex.I
  have hconj : ∀ t : ℝ, (starRingEnd ℂ) (w t) = w (-t) := fun t => by
    simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one,
      map_ofNat, Complex.ofReal_neg]; ring
  have hz : ∀ t : ℝ, TDLean.Zeta.zetaCont (w t) = 0 → XiC (w t) = 0 ∧ XiC (w (-t)) = 0 :=
    fun t h => by
      have h0 := XiC_zero_of_zeta t h
      refine ⟨h0, ?_⟩
      rw [← hconj, ZetaZeroPairing.XiC_conj, h0, map_zero]
  have him : ∀ t : ℝ, (w t).im = t := fun t => by simp [w]
  refine ⟨[w (-t₃), w (-t₂), w (-t₁), w t₁, w t₂, w t₃], rfl, ?_, ?_⟩
  · refine List.Nodup.of_map Complex.im ?_
    simp only [List.map_cons, List.map_nil, him]
    refine List.Pairwise.imp ne_of_lt ?_
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    obtain ⟨_, _⟩ := h₁; obtain ⟨_, _⟩ := h₂; obtain ⟨_, _⟩ := h₃
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ h => h.elim⟩
      <;> linarith
  · have hn : ∀ t : ℝ, |t| < 26 → ‖w t‖ < 27 := norm_half_add
    have a1 : |t₁| < 26 := abs_lt.2 ⟨by linarith, by linarith⟩
    have a2 : |t₂| < 26 := abs_lt.2 ⟨by linarith, by linarith⟩
    have a3 : |t₃| < 26 := abs_lt.2 ⟨by linarith, by linarith⟩
    have b1 : |-t₁| < 26 := by rwa [abs_neg]
    have b2 : |-t₂| < 26 := by rwa [abs_neg]
    have b3 : |-t₃| < 26 := by rwa [abs_neg]
    intro z hzl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hzl
    rcases hzl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hn _ b3, (hz t₃ z₃).2⟩
    · exact ⟨hn _ b2, (hz t₂ z₂).2⟩
    · exact ⟨hn _ b1, (hz t₁ z₁).2⟩
    · exact ⟨hn _ a1, (hz t₁ z₁).1⟩
    · exact ⟨hn _ a2, (hz t₂ z₂).1⟩
    · exact ⟨hn _ a3, (hz t₃ z₃).1⟩

/-- **The Rocq list is not empty for `R_c ≥ 216`**: the list of `xi_zero_count` has
`#l ≥ 6` (it contains the six zeros of `xi_six_zeros`, since `R_j ≥ R_c/8 ≥ 27`). -/
theorem xi_zero_count_ge_six (Rc : ℝ) (HRc : 216 ≤ Rc) :
    ∃ (l : List ℂ) (Rj : ℝ),
      0 < Rj ∧ Rj < Rc / 4 ∧ Rc / 8 ≤ Rj ∧
      (∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rj) ∧
      (∀ rho ∈ l, XiC rho = 0) ∧
      (∀ z, ‖z‖ < Rj → XiC z = 0 → z ∈ l) ∧
      6 ≤ l.length ∧ (l.length : ℝ) ≤ Real.log (4 * XiM Rc) / Real.log 3 := by
  obtain ⟨l, Rj, H1, H2, H3, H4, H5, H6, H7, -⟩ := xi_zero_count Rc (by linarith)
  obtain ⟨l6, hlen, hnd, h6⟩ := xi_six_zeros
  refine ⟨l, Rj, H1, H2, H3, H4, H5, H6, ?_, H7⟩
  have hsub : l6 ⊆ l := fun z hz => H6 z (by linarith [(h6 z hz).1]) (h6 z hz).2
  rw [← hlen]
  exact (hnd.subperm hsub).length_le

/-- **`6 ≤ n(R) ≤ (log 4 + 4(8R + 2) log(8R + 2))/log 3` for `R ≥ 27`**, where
`n(R) = #{z : |z| < R, ξ(z) = 0}` (a finite set). -/
theorem xi_zeros_ncard_bounds (R : ℝ) (hR : 27 ≤ R) :
    {z : ℂ | ‖z‖ < R ∧ XiC z = 0}.Finite ∧
      6 ≤ {z : ℂ | ‖z‖ < R ∧ XiC z = 0}.ncard ∧
      ({z : ℂ | ‖z‖ < R ∧ XiC z = 0}.ncard : ℝ)
        ≤ (Real.log 4 + 4 * (8 * R + 2) * Real.log (8 * R + 2)) / Real.log 3 := by
  obtain ⟨hfin, hle⟩ := xi_zeros_ncard_le R (by linarith)
  obtain ⟨l6, hlen, hnd, h6⟩ := xi_six_zeros
  refine ⟨hfin, ?_, hle⟩
  have hsub : (↑l6.toFinset : Set ℂ) ⊆ {z : ℂ | ‖z‖ < R ∧ XiC z = 0} := fun z hz => by
    rw [Finset.mem_coe, List.mem_toFinset] at hz
    exact ⟨by linarith [(h6 z hz).1], (h6 z hz).2⟩
  have h := Set.ncard_le_ncard hsub hfin
  rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, hlen] at h

end TDLean.Spectral.XiZeroCount
