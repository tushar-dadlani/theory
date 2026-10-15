/-
  TDLean.Spectral.CPeelBoundGen

  ORACLE: spectral-theory/CPeelBoundGen.v

  What the Rocq file proves. `CPeelBound` with the peel radius `R/4` replaced by `α R` for a
  parameter `0 < α < 1/2`, and the per-factor gain `3` by `qpeel = (1 − α)/α > 1`. For
  `F = prodfac l · G`, all `|ρ| ≤ α R`, `G` continuous and holomorphic on `|z| < R + 1`,
  `|F| ≤ M` on `|z| = R`:
  * `prodfac_circle_lb_gen`: `((1 − α) R)^n ≤ |prodfac l z|` on `|z| = R`;
  * `prodfac_centre_ub_gen`: `|prodfac l 0| ≤ (α R)^n`;
  * `peel_decay_gen`: `|F(0)| ≤ 2M/qpeel^n`;
  * `peel_length_bound_gen`: if `F(0) ≠ 0`, one `N` bounds every admissible `length l`;
  * `peel_count_explicit_gen`: if `F(0) ≠ 0`, `n ≤ log(2M/|F(0)|)/log qpeel`;
  * helpers `alpha_pos`, `one_minus_alpha_pos`, `qpeel_gt1`, `qpeel_pos`, `ln_qpeel_pos`,
    `ln_mono_gen`, and the definition `qpeel`.

  Transcription. As in `CPeelBound`. The section variable `alpha` and hypothesis
  `Halpha : 0 < α < /2` are explicit arguments; `qpeel` takes `alpha`.

  Beyond Rocq. Sharp versions with constant `1` instead of `2` and `G` only in
  `DiffContOnCl ℂ G (ball 0 R)` (`peel_decay_gen_sharp`, `peel_count_gen_sharp`), via
  `CCentreBound.centre_bound_diffContOnCl`. At `α = 1/4`, `qpeel = 3` (`qpeel_quarter`) and
  the file specialises to `CPeelBound` (`peel_decay_quarter`).

  Findings. All true as stated, none vacuous. The decay argument itself works for any
  `0 < α < 1` (only `1 − α > 0` and `α > 0` enter); `α < 1/2` (i.e. `qpeel > 1`) is what makes
  the length and counting bounds non-trivial, as the Rocq header says.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPeelBound

namespace TDLean.Spectral.CPeelBoundGen

open Complex Metric TDLean.Spectral.CPathIntegral
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo)

/-- ORACLE: spectral-theory/CPeelBoundGen.v : qpeel. The per-factor gain `(1 − α)/α`. -/
noncomputable def qpeel (alpha : ℝ) : ℝ := (1 - alpha) / alpha

section PeelGen

variable {alpha : ℝ}

/-- ORACLE: spectral-theory/CPeelBoundGen.v : alpha_pos. -/
theorem alpha_pos (Halpha : 0 < alpha ∧ alpha < 1 / 2) : 0 < alpha := Halpha.1

/-- ORACLE: spectral-theory/CPeelBoundGen.v : one_minus_alpha_pos. -/
theorem one_minus_alpha_pos (Halpha : 0 < alpha ∧ alpha < 1 / 2) : 0 < 1 - alpha := by
  linarith [Halpha.2]

/-- ORACLE: spectral-theory/CPeelBoundGen.v : qpeel_gt1. -/
theorem qpeel_gt1 (Halpha : 0 < alpha ∧ alpha < 1 / 2) : 1 < qpeel alpha := by
  rw [qpeel, lt_div_iff₀ Halpha.1]; linarith [Halpha.2]

/-- ORACLE: spectral-theory/CPeelBoundGen.v : qpeel_pos. -/
theorem qpeel_pos (Halpha : 0 < alpha ∧ alpha < 1 / 2) : 0 < qpeel alpha :=
  zero_lt_one.trans (qpeel_gt1 Halpha)

/-- ORACLE: spectral-theory/CPeelBoundGen.v : ln_qpeel_pos. -/
theorem ln_qpeel_pos (Halpha : 0 < alpha ∧ alpha < 1 / 2) : 0 < Real.log (qpeel alpha) :=
  Real.log_pos (qpeel_gt1 Halpha)

/-- `qpeel (1/4) = 3`. -/
theorem qpeel_quarter : qpeel (1 / 4) = 3 := by norm_num [qpeel]

/-! ## A. The peeled product: big on the circle, small at the centre -/

/-- ORACLE: spectral-theory/CPeelBoundGen.v : prodfac_circle_lb_gen.
On `|z| = R`, `|prodfac l z| ≥ ((1 − α) R)^n` when all `|ρ| ≤ α R`. -/
theorem prodfac_circle_lb_gen (Halpha : 0 < alpha ∧ alpha < 1 / 2) (l : List ℂ) (Rr t : ℝ)
    (HR : 0 < Rr) (Hsm : ∀ w ∈ l, ‖w‖ ≤ alpha * Rr) :
    ((1 - alpha) * Rr) ^ l.length ≤ ‖prodfac l (arc Rr t)‖ := by
  have hm := one_minus_alpha_pos Halpha
  induction l with
  | nil => simp [prodfac]
  | cons w l ih =>
    rw [prodfac, norm_mul, List.length_cons, pow_succ']
    have hw := Hsm w (List.mem_cons_self ..)
    have hT : ‖arc Rr t‖ - ‖w‖ ≤ ‖arc Rr t - w‖ := norm_sub_norm_le _ _
    rw [CWindingOffCenter.norm_arc HR] at hT
    exact mul_le_mul (by linarith) (ih fun r hr => Hsm r (List.mem_cons_of_mem _ hr))
      (by positivity) (norm_nonneg _)

/-- ORACLE: spectral-theory/CPeelBoundGen.v : prodfac_centre_ub_gen.
`|prodfac l 0| ≤ (α R)^n` when all `|ρ| ≤ α R`. -/
theorem prodfac_centre_ub_gen (l : List ℂ) (Rr : ℝ) (_HR : 0 ≤ Rr)
    (Hsm : ∀ w ∈ l, ‖w‖ ≤ alpha * Rr) : ‖prodfac l 0‖ ≤ (alpha * Rr) ^ l.length := by
  induction l with
  | nil => simp [prodfac]
  | cons w l ih =>
    rw [prodfac, norm_mul, List.length_cons, pow_succ', zero_sub, norm_neg]
    exact mul_le_mul (Hsm w (List.mem_cons_self ..))
      (ih fun r hr => Hsm r (List.mem_cons_of_mem _ hr)) (norm_nonneg _)
      ((norm_nonneg w).trans (Hsm w (List.mem_cons_self ..)))

/-! ## B. Each peeled factor costs the cofactor a factor `1/qpeel` -/

/-- Core: if the centre bound for `G` holds with constant `C`, `|F(0)| ≤ C·M/qpeel^n`. -/
theorem peel_decay_gen_core (Halpha : 0 < alpha ∧ alpha < 1 / 2) (F G : ℂ → ℂ)
    (Rr M C : ℝ) (l : List ℂ) (HR : 0 < Rr) (Hid : ∀ z, F z = prodfac l z * G z)
    (Hcentre : ∀ M', (∀ u, ‖G (arc Rr u)‖ ≤ M') → ‖G 0‖ ≤ C * M')
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) (Hsm : ∀ w ∈ l, ‖w‖ ≤ alpha * Rr) :
    ‖F 0‖ ≤ C * M / qpeel alpha ^ l.length := by
  have ha := alpha_pos Halpha
  have hm := one_minus_alpha_pos Halpha
  set n := l.length
  set A := (alpha * Rr) ^ n
  set P := ((1 - alpha) * Rr) ^ n
  have HA : 0 < A := by positivity
  have HP : 0 < P := by positivity
  have HPA : P = qpeel alpha ^ n * A := by
    simp only [P, A, qpeel]; rw [← mul_pow]; congr 1; field_simp
  have HGcirc : ∀ u, ‖G (arc Rr u)‖ ≤ M / P := by
    intro u
    rw [le_div_iff₀ HP]
    have hlb := prodfac_circle_lb_gen Halpha l Rr u HR Hsm
    have h := HM u
    rw [Hid, norm_mul] at h
    nlinarith [norm_nonneg (G (arc Rr u))]
  have HG0 := Hcentre _ HGcirc
  have Hub := prodfac_centre_ub_gen l Rr HR.le Hsm
  have hq : qpeel alpha ^ n ≠ 0 := (pow_pos (qpeel_pos Halpha) n).ne'
  rw [Hid, norm_mul]
  calc ‖prodfac l 0‖ * ‖G 0‖ ≤ A * (C * (M / P)) :=
        mul_le_mul Hub HG0 (norm_nonneg _) HA.le
    _ = C * M / qpeel alpha ^ n := by rw [HPA]; field_simp

/-- ORACLE: spectral-theory/CPeelBoundGen.v : peel_decay_gen.
`F = prodfac l · G`, all `|ρ| ≤ α R`, `|F| ≤ M` on `|z| = R` give `|F(0)| ≤ 2M/qpeel^n`. -/
theorem peel_decay_gen (Halpha : 0 < alpha ∧ alpha < 1 / 2) (F G : ℂ → ℂ) (Rr M : ℝ)
    (l : List ℂ) (HR : 0 < Rr) (Hid : ∀ z, F z = prodfac l z * G z) (Hptc : ptcont G)
    (Hhol : disk_holo G (Rr + 1)) (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M)
    (Hsm : ∀ w ∈ l, ‖w‖ ≤ alpha * Rr) : ‖F 0‖ ≤ 2 * M / qpeel alpha ^ l.length :=
  peel_decay_gen_core Halpha F G Rr M 2 l HR Hid
    (fun M' h => CCentreBound.centre_bound G Rr M' HR Hptc Hhol h) HM Hsm

/-- Sharp `peel_decay_gen` (beyond Rocq): `|F(0)| ≤ M/qpeel^n` for `G ∈ DiffContOnCl`. -/
theorem peel_decay_gen_sharp (Halpha : 0 < alpha ∧ alpha < 1 / 2) (F G : ℂ → ℂ) (Rr M : ℝ)
    (l : List ℂ) (HR : 0 < Rr) (Hid : ∀ z, F z = prodfac l z * G z)
    (hG : DiffContOnCl ℂ G (ball 0 Rr)) (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M)
    (Hsm : ∀ w ∈ l, ‖w‖ ≤ alpha * Rr) : ‖F 0‖ ≤ M / qpeel alpha ^ l.length := by
  have := peel_decay_gen_core Halpha F G Rr M 1 l HR Hid
    (fun M' h => by rw [one_mul]; exact CCentreBound.centre_bound_diffContOnCl HR hG h) HM Hsm
  rwa [one_mul] at this

/-- At `α = 1/4` the general decay bound is `CPeelBound.peel_decay`. -/
theorem peel_decay_quarter (F G : ℂ → ℂ) (Rr M : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (Hid : ∀ z, F z = prodfac l z * G z) (Hptc : ptcont G) (Hhol : disk_holo G (Rr + 1))
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) :
    ‖F 0‖ ≤ 2 * M / 3 ^ l.length := by
  have h := peel_decay_gen (alpha := 1 / 4) (by norm_num) F G Rr M l HR Hid Hptc Hhol HM
    fun w hw => by rw [one_div_mul_eq_div]; exact Hsm w hw
  rwa [qpeel_quarter] at h

/-! ## C. So the list length is bounded outright -/

/-- ORACLE: spectral-theory/CPeelBoundGen.v : peel_length_bound_gen.
If `F(0) ≠ 0`, one `N` bounds the length of every admissible peel list. -/
theorem peel_length_bound_gen (Halpha : 0 < alpha ∧ alpha < 1 / 2) (F : ℂ → ℂ) (Rr M : ℝ)
    (HR : 0 < Rr) (HF0 : F 0 ≠ 0) (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) :
    ∃ N : ℕ, ∀ (G : ℂ → ℂ) (l : List ℂ), (∀ z, F z = prodfac l z * G z) → ptcont G →
      disk_holo G (Rr + 1) → (∀ w ∈ l, ‖w‖ ≤ alpha * Rr) → l.length ≤ N := by
  have hc : 0 < ‖F 0‖ := norm_pos_iff.2 HF0
  have hq1 := qpeel_gt1 Halpha
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * M / ‖F 0‖) hq1
  refine ⟨N, fun G l Hid Hptc Hhol Hsm => ?_⟩
  by_contra hlt
  have hdec := peel_decay_gen Halpha F G Rr M l HR Hid Hptc Hhol HM Hsm
  have h3 : (0 : ℝ) < qpeel alpha ^ l.length := pow_pos (qpeel_pos Halpha) _
  have hle : qpeel alpha ^ N ≤ qpeel alpha ^ l.length :=
    pow_le_pow_right₀ hq1.le (by omega)
  rw [le_div_iff₀ h3] at hdec
  rw [div_lt_iff₀ hc] at hN
  nlinarith

/-! ## D. The same inequality read as a counting bound -/

/-- ORACLE: spectral-theory/CPeelBoundGen.v : ln_mono_gen. (`Real.log_le_log`.) -/
theorem ln_mono_gen (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- From `|F(0)| ≤ K/q^n`, `q > 1`, `F(0) ≠ 0`: `n ≤ log(K/|F(0)|)/log q`. -/
theorem count_of_decay_gen (F : ℂ → ℂ) (K q : ℝ) (hq : 1 < q) (n : ℕ) (HF0 : F 0 ≠ 0)
    (hdec : ‖F 0‖ ≤ K / q ^ n) : (n : ℝ) ≤ Real.log (K / ‖F 0‖) / Real.log q := by
  have hc : 0 < ‖F 0‖ := norm_pos_iff.2 HF0
  have h3 : (0 : ℝ) < q ^ n := pow_pos (zero_lt_one.trans hq) n
  have hpow : q ^ n ≤ K / ‖F 0‖ := by
    rw [le_div_iff₀ hc]; rw [le_div_iff₀ h3] at hdec; linarith
  have hl := ln_mono_gen _ _ h3 hpow
  rw [Real.log_pow] at hl
  rw [le_div_iff₀ (Real.log_pos hq)]
  exact hl

/-- ORACLE: spectral-theory/CPeelBoundGen.v : peel_count_explicit_gen.
If `F(0) ≠ 0`, every admissible peel list has `n ≤ log(2M/|F(0)|)/log qpeel`. -/
theorem peel_count_explicit_gen (Halpha : 0 < alpha ∧ alpha < 1 / 2) (F G : ℂ → ℂ)
    (Rr M : ℝ) (l : List ℂ) (HR : 0 < Rr) (HF0 : F 0 ≠ 0)
    (Hid : ∀ z, F z = prodfac l z * G z) (Hptc : ptcont G) (Hhol : disk_holo G (Rr + 1))
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) (Hsm : ∀ w ∈ l, ‖w‖ ≤ alpha * Rr) :
    (l.length : ℝ) ≤ Real.log (2 * M / ‖F 0‖) / Real.log (qpeel alpha) :=
  count_of_decay_gen F _ _ (qpeel_gt1 Halpha) _ HF0
    (peel_decay_gen Halpha F G Rr M l HR Hid Hptc Hhol HM Hsm)

/-- Sharp counting bound (beyond Rocq): `n ≤ log(M/|F(0)|)/log qpeel`. -/
theorem peel_count_gen_sharp (Halpha : 0 < alpha ∧ alpha < 1 / 2) (F G : ℂ → ℂ) (Rr M : ℝ)
    (l : List ℂ) (HR : 0 < Rr) (HF0 : F 0 ≠ 0) (Hid : ∀ z, F z = prodfac l z * G z)
    (hG : DiffContOnCl ℂ G (ball 0 Rr)) (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M)
    (Hsm : ∀ w ∈ l, ‖w‖ ≤ alpha * Rr) :
    (l.length : ℝ) ≤ Real.log (M / ‖F 0‖) / Real.log (qpeel alpha) :=
  count_of_decay_gen F _ _ (qpeel_gt1 Halpha) _ HF0
    (peel_decay_gen_sharp Halpha F G Rr M l HR Hid hG HM Hsm)

end PeelGen

end TDLean.Spectral.CPeelBoundGen
