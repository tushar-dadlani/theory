/-
  TDLean.Spectral.ZeroCountSandwich

  ORACLE: spectral-theory/ZeroCountSandwich.v

  WHAT THE ROCQ FILE PROVES. Both sides of the count of zeros of `XiC` in the disc `|z| < 50`,
  with the gap left open. `zero_count_sandwich`: there is a duplicate-free list of 9 points, each
  a zero of `XiC` with `Re = ½` and `|ρ| < 50` (from `NineZeros.nine_zeros`), and every
  duplicate-free list of zeros of `XiC` in `|z| < 50` has length `≤ XiZeroDensity.Bxi 50` (from
  `XiZeroDensity.xi_count_below`). Helpers: `spec_to_zero` (`spec Bxi t` is `XiC (crit t) = 0`),
  `crit_inj`, `Re_crit`, `Cmod_crit_lt50` (`|t| < 49 → |½ + it| < 50`).

  PORT. All five ported with their names, all confirmed, unconditional. Both name collisions
  noted by the Rocq file carry over: `BerryKeatingDilation.Bxi : ℝ → ℂ` (`XiC ∘ crit`) and
  `XiZeroDensity.Bxi : ℝ → ℝ` (the Jensen counting majorant); they are always written qualified.

  WHAT THE SANDWICH IS NOT. "RH up to height T" would be the EQUALITY `N₀(T) = N(T)` (all zeros
  below `T` on the line). Neither side here is that: the lower side counts certified zeros on
  the line; the upper side is a Jensen majorant, many times the true count. Nothing about RH.

  BEYOND ROCQ.
  * `zero_count_sandwich_18`: the lower side doubled. `Ξ` is even (`xir_neg`), so each zero
    `½ + it` has its mirror `½ − it`; the 9 zeros and their 9 mirrors are 18 distinct zeros of
    `XiC` on the line in `|z| < 50`. With the upper side this gives `18 ≤ Bxi 50`.
  * `Bxi_50_le : Bxi 50 ≤ 11482`, an explicit number for the upper side (from
    `XiZeroDensity.Bxi_le`, `log 410 ≤ 7`, `log 3 ≥ 1`). So, as proved theorems:
    `18 ≤ (any duplicate-free list of zeros in |z|<50 that contains them) ≤ Bxi 50 ≤ 11482`.
  * Which object: `XiC = TDLean.FE.xi` (`RiemannXiEntire.XiC_eq_xi`), so these are zeros of the
    repository's Riemann ξ, i.e. nontrivial zeros of `TDLean.Zeta.zetaCont` (and of mathlib's
    `riemannZeta`, `Audit/SpectralZerosMathlib.lean`).

  FINDINGS. The two statements are true. Two pieces of the Rocq header prose are not theorems
  and one is wrong: "Bxi 50 ~ 731" is an unproved estimate (Lean proves only `≤ 11482`); and
  "the true count (18 in this disk)" undercounts: the ordinates below 50 are 14.13, 21.02,
  25.01, 30.42, 32.94, 37.59, 40.92, 43.33, 48.01 and 49.77, and `|½ ± 49.77i| < 50`, so the disc
  holds 20 zeros, not 18 (numerical fact, not formalised; the ninth sign point `49` lies below
  49.77, which is why the certified list stops at 18). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NineZeros
import TDLean.Spectral.XiZeroDensity

namespace TDLean.Spectral.ZeroCountSandwich

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.BerryKeatingDilation (spec)

/-- ORACLE: spectral-theory/ZeroCountSandwich.v : spec_to_zero.
`spec Bxi t` is `XiC (crit t) = 0`. -/
theorem spec_to_zero (t : ℝ) (H : spec BerryKeatingDilation.Bxi t) : XiC (crit t) = 0 := H

/-- ORACLE: spectral-theory/ZeroCountSandwich.v : crit_inj. -/
theorem crit_inj (a b : ℝ) (H : crit a = crit b) : a = b := congrArg Complex.im H

/-- ORACLE: spectral-theory/ZeroCountSandwich.v : Re_crit. `Re (crit t) = ½`. -/
theorem Re_crit (t : ℝ) : (crit t).re = 2⁻¹ := rfl

/-- ORACLE: spectral-theory/ZeroCountSandwich.v : Cmod_crit_lt50. -/
theorem Cmod_crit_lt50 (t : ℝ) (Ht : -49 < t ∧ t < 49) : ‖crit t‖ < 50 := by
  have h := Complex.norm_le_abs_re_add_abs_im (crit t)
  have hre : (crit t).re = 2⁻¹ := rfl
  have him : (crit t).im = t := rfl
  rw [hre, him] at h
  have : |t| < 49 := abs_lt.2 Ht
  have : |(2⁻¹ : ℝ)| = 2⁻¹ := abs_of_pos (by norm_num)
  linarith

/-- A list of increasing ordinates of zeros, `|t| < 49`, maps under `crit` to a duplicate-free
list of zeros of `XiC` on the line in `|z| < 50`. -/
theorem crit_list (ts : List ℝ) (hnd : ts.Nodup)
    (hall : ∀ t ∈ ts, (-49 < t ∧ t < 49) ∧ XiC (crit t) = 0) :
    (ts.map crit).Nodup ∧ ∀ rho ∈ ts.map crit, XiC rho = 0 ∧ rho.re = 2⁻¹ ∧ ‖rho‖ < 50 := by
  refine ⟨hnd.map (fun a b h => crit_inj a b h), ?_⟩
  intro rho hrho
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hrho
  exact ⟨(hall t ht).2, Re_crit t, Cmod_crit_lt50 t (hall t ht).1⟩

/-- The nine certified ordinates, increasing, with their brackets. -/
theorem nine_ordinates :
    ∃ ts : List ℝ, ts.length = 9 ∧ ts.Pairwise (· < ·) ∧
      ∀ t ∈ ts, (10 < t ∧ t < 49) ∧ XiC (crit t) = 0 := by
  obtain ⟨⟨t0, h0, s0⟩, Hgaps⟩ := NineZeros.nine_zeros
  obtain ⟨t1, h1, s1⟩ := Hgaps 0 (by norm_num)
  obtain ⟨t2, h2, s2⟩ := Hgaps 1 (by norm_num)
  obtain ⟨t3, h3, s3⟩ := Hgaps 2 (by norm_num)
  obtain ⟨t4, h4, s4⟩ := Hgaps 3 (by norm_num)
  obtain ⟨t5, h5, s5⟩ := Hgaps 4 (by norm_num)
  obtain ⟨t6, h6, s6⟩ := Hgaps 5 (by norm_num)
  obtain ⟨t7, h7, s7⟩ := Hgaps 6 (by norm_num)
  obtain ⟨t8, h8, s8⟩ := Hgaps 7 (by norm_num)
  simp only [NineZeros.sq] at h1 h2 h3 h4 h5 h6 h7 h8
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨[t0, t1, t2, t3, t4, t5, t6, t7, t8], rfl, ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    constructorm* _ ∧ _
    all_goals first
      | trivial
      | linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
          h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨h0.1, by linarith [h0.2]⟩, spec_to_zero _ s0⟩
    · exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, spec_to_zero _ s1⟩
    · exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, spec_to_zero _ s2⟩
    · exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, spec_to_zero _ s3⟩
    · exact ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, spec_to_zero _ s4⟩
    · exact ⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, spec_to_zero _ s5⟩
    · exact ⟨⟨by linarith [h6.1], by linarith [h6.2]⟩, spec_to_zero _ s6⟩
    · exact ⟨⟨by linarith [h7.1], by linarith [h7.2]⟩, spec_to_zero _ s7⟩
    · exact ⟨⟨by linarith [h8.1], h8.2⟩, spec_to_zero _ s8⟩

/-- ORACLE: spectral-theory/ZeroCountSandwich.v : zero_count_sandwich.
Nine distinct zeros of `XiC` on the critical line in `|z| < 50`, and every duplicate-free list
of zeros of `XiC` in `|z| < 50` has length `≤ XiZeroDensity.Bxi 50`. -/
theorem zero_count_sandwich :
    ∃ l : List ℂ, l.Nodup ∧ l.length = 9 ∧
      (∀ rho ∈ l, XiC rho = 0 ∧ rho.re = 2⁻¹ ∧ ‖rho‖ < 50) ∧
      (∀ s : List ℂ, s.Nodup → (∀ rho ∈ s, XiC rho = 0) → (∀ rho ∈ s, ‖rho‖ < 50) →
        (s.length : ℝ) ≤ XiZeroDensity.Bxi 50) := by
  obtain ⟨ts, hlen, hP, hall⟩ := nine_ordinates
  obtain ⟨hnd, hz⟩ := crit_list ts (hP.imp ne_of_lt)
    (fun t ht => ⟨⟨by linarith [(hall t ht).1.1], (hall t ht).1.2⟩, (hall t ht).2⟩)
  refine ⟨ts.map crit, hnd, by rw [List.length_map, hlen], hz, ?_⟩
  intro s Hnd Hz Hsm
  exact XiZeroDensity.xi_count_below 50 s (by norm_num) Hnd Hz Hsm

/-- Beyond Rocq. `Bxi 50 ≤ 11482` (the Jensen majorant at radius 50, made explicit). -/
theorem Bxi_50_le : XiZeroDensity.Bxi 50 ≤ 11482 := by
  have h := XiZeroDensity.Bxi_le 50 (by norm_num)
  have e : (8 * (50 : ℝ) + 10) = 410 := by norm_num
  rw [e] at h
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact (Real.exp_one_lt_d9).le.trans (by norm_num)
  have hl4 : Real.log 4 ≤ 2 := by
    have hl2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have h410 : Real.log 410 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have hp : (27 / 10 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
    have e7 : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e7]
    linarith [show (410 : ℝ) ≤ (27 / 10) ^ 7 by norm_num]
  have h0 : 0 ≤ Real.log 4 + 4 * 410 * Real.log 410 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 410 := Real.log_nonneg (by norm_num)
    positivity
  have hd : (Real.log 4 + 4 * 410 * Real.log 410) / Real.log 3
      ≤ Real.log 4 + 4 * 410 * Real.log 410 := div_le_self h0 hl3
  linarith

/-- Beyond Rocq. **The sandwich with the mirror zeros**: 18 distinct zeros of `XiC` on the
critical line in `|z| < 50` (the nine certified ones and their reflections `½ − it`), hence
`18 ≤ Bxi 50`, and `Bxi 50 ≤ 11482`. -/
theorem zero_count_sandwich_18 :
    ∃ l : List ℂ, l.Nodup ∧ l.length = 18 ∧
      (∀ rho ∈ l, XiC rho = 0 ∧ rho.re = 2⁻¹ ∧ ‖rho‖ < 50) ∧
      (18 : ℝ) ≤ XiZeroDensity.Bxi 50 ∧ XiZeroDensity.Bxi 50 ≤ 11482 := by
  obtain ⟨ts, hlen, hP, hall⟩ := nine_ordinates
  have hnd1 : ts.Nodup := hP.imp ne_of_lt
  have hnd2 : (ts.map (fun t => -t)).Nodup := hnd1.map (fun a b h => neg_injective h)
  have hnd : (ts ++ ts.map (fun t => -t)).Nodup := by
    refine List.nodup_append.2 ⟨hnd1, hnd2, ?_⟩
    intro a ha b hb hab
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    linarith [(hall a ha).1.1, (hall c hc).1.1]
  have hall' : ∀ t ∈ ts ++ ts.map (fun t => -t), (-49 < t ∧ t < 49) ∧ XiC (crit t) = 0 := by
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact ⟨⟨by linarith [(hall t ht).1.1], (hall t ht).1.2⟩, (hall t ht).2⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      refine ⟨⟨by linarith [(hall c hc).1.2], by linarith [(hall c hc).1.1]⟩, ?_⟩
      have h1 := CoherenceSingularity.XiC_crit_eq c
      have h2 := CoherenceSingularity.XiC_crit_eq (-c)
      rw [CoherenceSingularity.xir_neg, ← h1] at h2
      rw [h2]; exact (hall c hc).2
  obtain ⟨hndc, hz⟩ := crit_list _ hnd hall'
  have hlen' : ((ts ++ ts.map (fun t => -t)).map crit).length = 18 := by
    rw [List.length_map, List.length_append, List.length_map, hlen]
  refine ⟨_, hndc, hlen', hz, ?_, Bxi_50_le⟩
  have := XiZeroDensity.xi_count_below 50 _ (by norm_num) hndc
    (fun rho h => (hz rho h).1) (fun rho h => (hz rho h).2.2)
  rw [hlen'] at this
  exact_mod_cast this

end TDLean.Spectral.ZeroCountSandwich
