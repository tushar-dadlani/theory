/-
  TDLean.Spectral.CPeelBound

  ORACLE: spectral-theory/CPeelBound.v

  What the Rocq file proves. For `F = prodfac l · G` (`prodfac l z = ∏_{ρ ∈ l} (z − ρ)`) with
  every `ρ ∈ l` of modulus `≤ R/4`, `G` continuous (`ptcont`) and holomorphic on `|z| < R + 1`
  (`disk_holo`), and `|F| ≤ M` on the circle `|z| = R` (`R > 0`):
  * `prodfac_circle_lb`: `(3R/4)^n ≤ |prodfac l z|` on `|z| = R` (`n = length l`);
  * `prodfac_centre_ub`: `|prodfac l 0| ≤ (R/4)^n`;
  * `peel_decay`: `|F(0)| ≤ 2M/3^n` (`CCentreBound.centre_bound` applied to `G`);
  * `peel_length_bound`: if `F(0) ≠ 0`, one `N` bounds the length of every such `l`;
  * `peel_count_explicit`: if `F(0) ≠ 0`, `n ≤ log(2M/|F(0)|)/log 3`;
  * helper `ln_mono` (`Real.log_le_log`).

  Transcription. `Cmod` is `‖·‖`, `In` is `∈`, `length` is `List.length`, `ln` is
  `Real.log`, `arc` is `CPathIntegral.arc`; `prodfac` is `JensenMultiZero.prodfac`
  (`= (l.map (z − ·)).prod`), `ptcont`/`disk_holo` are `CZeroListFactor`'s (`= Continuous`,
  `DifferentiableOn ℂ · (ball 0 (R+1))`: `ptcont_iff`, `disk_holo_iff`).

  Mathlib identifications / sharper versions (beyond Rocq). The factor `2` is the Re/Im
  artefact of `centre_bound`; with the sharp maximum-modulus bound
  (`CCentreBound.centre_bound_diffContOnCl`), `|F(0)| ≤ M/3^n` for `G` merely in
  `DiffContOnCl ℂ G (ball 0 R)` (`peel_decay_sharp`), and then `n ≤ log(M/|F(0)|)/log 3`
  (`peel_count_sharp`). `prodfac_centre_norm`: `|prodfac l 0| = ∏ |ρ|`.

  Findings. All true as stated, none vacuous (`l = []`, `G = F` satisfies the hypotheses).
  The zeros of `l` are automatically zeros of `F` (from the factorisation). The statements
  bound lists of zeros counted with multiplicity *as factored out*, i.e. they are counting
  bounds only in combination with a factorisation theorem (`CZeroListFactor.DivBy_*`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCentreBound
import TDLean.Spectral.CZeroListFactor

namespace TDLean.Spectral.CPeelBound

open Complex Metric TDLean.Spectral.CPathIntegral
open TDLean.Spectral.JensenMultiZero (prodfac prodfac_eq_prod)
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo)

/-! ## A. The peeled product: big on the circle, small at the centre -/

/-- ORACLE: spectral-theory/CPeelBound.v : prodfac_circle_lb.
On `|z| = R`, `|prodfac l z| ≥ (3R/4)^n` when all `|ρ| ≤ R/4`. -/
theorem prodfac_circle_lb (l : List ℂ) (Rr t : ℝ) (HR : 0 < Rr)
    (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) : (3 * Rr / 4) ^ l.length ≤ ‖prodfac l (arc Rr t)‖ := by
  induction l with
  | nil => simp [prodfac]
  | cons w l ih =>
    rw [prodfac, norm_mul, List.length_cons, pow_succ']
    have hw := Hsm w (List.mem_cons_self ..)
    have hT : ‖arc Rr t‖ - ‖w‖ ≤ ‖arc Rr t - w‖ := norm_sub_norm_le _ _
    rw [CWindingOffCenter.norm_arc HR] at hT
    exact mul_le_mul (by linarith) (ih fun r hr => Hsm r (List.mem_cons_of_mem _ hr))
      (by positivity) (norm_nonneg _)

/-- ORACLE: spectral-theory/CPeelBound.v : prodfac_centre_ub.
`|prodfac l 0| ≤ (R/4)^n` when all `|ρ| ≤ R/4`. -/
theorem prodfac_centre_ub (l : List ℂ) (Rr : ℝ) (_HR : 0 ≤ Rr)
    (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) : ‖prodfac l 0‖ ≤ (Rr / 4) ^ l.length := by
  induction l with
  | nil => simp [prodfac]
  | cons w l ih =>
    rw [prodfac, norm_mul, List.length_cons, pow_succ', zero_sub, norm_neg]
    exact mul_le_mul (Hsm w (List.mem_cons_self ..))
      (ih fun r hr => Hsm r (List.mem_cons_of_mem _ hr)) (norm_nonneg _)
      ((norm_nonneg w).trans (Hsm w (List.mem_cons_self ..)))

/-- `|prodfac l 0| = ∏_{ρ ∈ l} |ρ|`. -/
theorem prodfac_centre_norm (l : List ℂ) : ‖prodfac l 0‖ = (l.map fun ρ => ‖ρ‖).prod := by
  induction l with
  | nil => simp [prodfac]
  | cons w l ih => rw [prodfac, norm_mul, zero_sub, norm_neg, ih, List.map_cons, List.prod_cons]

/-! ## B. Each peeled factor costs the cofactor a factor `1/3` -/

/-- Core: if the centre bound for `G` holds with constant `C`, then `|F(0)| ≤ C·M/3^n`. -/
theorem peel_decay_core (F G : ℂ → ℂ) (Rr M C : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (Hid : ∀ z, F z = prodfac l z * G z)
    (Hcentre : ∀ M', (∀ u, ‖G (arc Rr u)‖ ≤ M') → ‖G 0‖ ≤ C * M')
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) :
    ‖F 0‖ ≤ C * M / 3 ^ l.length := by
  set n := l.length
  set A := (Rr / 4) ^ n
  set P := (3 * Rr / 4) ^ n
  have HA : 0 < A := by positivity
  have HP : 0 < P := by positivity
  have HPA : P = 3 ^ n * A := by
    simp only [P, A]; rw [← mul_pow]; ring_nf
  have HGcirc : ∀ u, ‖G (arc Rr u)‖ ≤ M / P := by
    intro u
    rw [le_div_iff₀ HP]
    have hlb := prodfac_circle_lb l Rr u HR Hsm
    have h := HM u
    rw [Hid, norm_mul] at h
    nlinarith [norm_nonneg (G (arc Rr u))]
  have HG0 := Hcentre _ HGcirc
  have Hub := prodfac_centre_ub l Rr HR.le Hsm
  rw [Hid, norm_mul]
  calc ‖prodfac l 0‖ * ‖G 0‖ ≤ A * (C * (M / P)) :=
        mul_le_mul Hub HG0 (norm_nonneg _) HA.le
    _ = C * M / 3 ^ n := by rw [HPA]; field_simp

/-- ORACLE: spectral-theory/CPeelBound.v : peel_decay.
`F = prodfac l · G`, all `|ρ| ≤ R/4`, `|F| ≤ M` on `|z| = R` give `|F(0)| ≤ 2M/3^n`. -/
theorem peel_decay (F G : ℂ → ℂ) (Rr M : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (Hid : ∀ z, F z = prodfac l z * G z) (Hptc : ptcont G) (Hhol : disk_holo G (Rr + 1))
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) :
    ‖F 0‖ ≤ 2 * M / 3 ^ l.length :=
  peel_decay_core F G Rr M 2 l HR Hid
    (fun M' h => CCentreBound.centre_bound G Rr M' HR Hptc Hhol h) HM Hsm

/-- Sharp `peel_decay` (beyond Rocq): `|F(0)| ≤ M/3^n`, with `G` only holomorphic on the open
disc `|z| < R` and continuous on its closure. -/
theorem peel_decay_sharp (F G : ℂ → ℂ) (Rr M : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (Hid : ∀ z, F z = prodfac l z * G z) (hG : DiffContOnCl ℂ G (ball 0 Rr))
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) :
    ‖F 0‖ ≤ M / 3 ^ l.length := by
  have := peel_decay_core F G Rr M 1 l HR Hid
    (fun M' h => by rw [one_mul]; exact CCentreBound.centre_bound_diffContOnCl HR hG h) HM Hsm
  rwa [one_mul] at this

/-! ## C. So the list length is bounded outright -/

/-- ORACLE: spectral-theory/CPeelBound.v : peel_length_bound.
If `F(0) ≠ 0`, one `N` bounds the length of every admissible peel list. -/
theorem peel_length_bound (F : ℂ → ℂ) (Rr M : ℝ) (HR : 0 < Rr) (HF0 : F 0 ≠ 0)
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) :
    ∃ N : ℕ, ∀ (G : ℂ → ℂ) (l : List ℂ), (∀ z, F z = prodfac l z * G z) → ptcont G →
      disk_holo G (Rr + 1) → (∀ w ∈ l, ‖w‖ ≤ Rr / 4) → l.length ≤ N := by
  have hc : 0 < ‖F 0‖ := norm_pos_iff.2 HF0
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * M / ‖F 0‖) (by norm_num : (1 : ℝ) < 3)
  refine ⟨N, fun G l Hid Hptc Hhol Hsm => ?_⟩
  by_contra hlt
  have hdec := peel_decay F G Rr M l HR Hid Hptc Hhol HM Hsm
  have h3 : (0 : ℝ) < 3 ^ l.length := by positivity
  have hle : (3 : ℝ) ^ N ≤ 3 ^ l.length := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [le_div_iff₀ h3] at hdec
  rw [div_lt_iff₀ hc] at hN
  nlinarith

/-! ## D. The same inequality read as a counting bound -/

/-- ORACLE: spectral-theory/CPeelBound.v : ln_mono. (`Real.log_le_log`.) -/
theorem ln_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- From `|F(0)| ≤ K/3^n` with `F(0) ≠ 0`: `n ≤ log(K/|F(0)|)/log 3`. -/
theorem count_of_decay (F : ℂ → ℂ) (K : ℝ) (n : ℕ) (HF0 : F 0 ≠ 0)
    (hdec : ‖F 0‖ ≤ K / 3 ^ n) : (n : ℝ) ≤ Real.log (K / ‖F 0‖) / Real.log 3 := by
  have hc : 0 < ‖F 0‖ := norm_pos_iff.2 HF0
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hpow : (3 : ℝ) ^ n ≤ K / ‖F 0‖ := by
    rw [le_div_iff₀ hc]; rw [le_div_iff₀ h3] at hdec; linarith
  have hl := ln_mono _ _ h3 hpow
  rw [Real.log_pow] at hl
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact hl

/-- ORACLE: spectral-theory/CPeelBound.v : peel_count_explicit.
If `F(0) ≠ 0`, every admissible peel list has `n ≤ log(2M/|F(0)|)/log 3`. -/
theorem peel_count_explicit (F G : ℂ → ℂ) (Rr M : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (HF0 : F 0 ≠ 0) (Hid : ∀ z, F z = prodfac l z * G z) (Hptc : ptcont G)
    (Hhol : disk_holo G (Rr + 1)) (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M)
    (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) :
    (l.length : ℝ) ≤ Real.log (2 * M / ‖F 0‖) / Real.log 3 :=
  count_of_decay F _ _ HF0 (peel_decay F G Rr M l HR Hid Hptc Hhol HM Hsm)

/-- Sharp counting bound (beyond Rocq): `n ≤ log(M/|F(0)|)/log 3`. -/
theorem peel_count_sharp (F G : ℂ → ℂ) (Rr M : ℝ) (l : List ℂ) (HR : 0 < Rr)
    (HF0 : F 0 ≠ 0) (Hid : ∀ z, F z = prodfac l z * G z) (hG : DiffContOnCl ℂ G (ball 0 Rr))
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) (Hsm : ∀ w ∈ l, ‖w‖ ≤ Rr / 4) :
    (l.length : ℝ) ≤ Real.log (M / ‖F 0‖) / Real.log 3 :=
  count_of_decay F _ _ HF0 (peel_decay_sharp F G Rr M l HR Hid hG HM Hsm)

end TDLean.Spectral.CPeelBound
