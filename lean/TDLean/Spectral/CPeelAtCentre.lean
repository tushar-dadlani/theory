/-
  TDLean.Spectral.CPeelAtCentre

  ORACLE: spectral-theory/CPeelAtCentre.v

  WHAT THE ROCQ FILE PROVES. The peel/count engine of `CZeroFreeGen` / `CPeelBoundGen` moved
  to an arbitrary centre `c` and freed of its global hypotheses (`peel_count_at_centre`): for
  `0 < α < 1/2`, `F` holomorphic and continuous only on `|z − c| < rh`, `F c ≠ 0`,
  `|F| ≤ M` on the circle `|z − c| = λR`, and parameters `0 < λ`, `0 < R`, `R + 1 < R₂`,
  `λ(R₂ + 1) < rh`, there is a list `l` that is exactly the zero set of `F` in the disc
  `|z − c| < αλR` (every member is a zero there; every zero there is a member) with
  `length l ≤ log(2M/|F c|)/log qpeel`. Proof: run the engine on
  `G w = F(c + λ·clampw(w))`, the radial clamp making `G` total and globally continuous.
  Helpers: `ptcont_at` (pointwise ε–δ continuity), `Cmod_scal_diff`, `Cmod_shift_scal`,
  `scal_arc`, `prodfac_C0_of_In`.

  TRANSCRIPTION (`DICTIONARY.md`). `Cmod` is `‖·‖`, `is_Cderiv F z d` is `HasDerivAt F d z`,
  `In` is `∈`, `map` is `List.map`, `arc` is `CPathIntegral.arc`, `prodfac`, `qpeel` and
  `clampw` are the repository's. The section variable `alpha` and `Halpha : 0 < α < /2` are
  explicit arguments. `ln` is `Real.log`.

  BEYOND ROCQ. `ptcont_at_iff : ptcont_at F z ↔ ContinuousAt F z`. `peel_count_at_centre'`:
  the same conclusion from `DifferentiableOn ℂ F (ball c rh)` alone, with a membership `iff`.

  FINDINGS. True and not vacuous (`F = 1`, or `F z = z − ρ` with `|ρ − c|` small, are
  instances). The continuity hypothesis is redundant: it follows from the derivative
  hypothesis (`peel_count_at_centre'`). Despite the "for zeta" motivation, it is a
  zero-counting lemma for an abstract `F`, nothing about `ζ`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZeroFreeGen
import TDLean.Spectral.CClampCont
import TDLean.Spectral.PerronRemovable

namespace TDLean.Spectral.CPeelAtCentre

open Complex Metric TDLean.Spectral.CPathIntegral
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff)
open TDLean.Spectral.CPeelBoundGen (qpeel)
open TDLean.Spectral.CCauchyAnalytic (clampw rho)

/-- ORACLE: spectral-theory/CPeelAtCentre.v : ptcont_at. Continuity of `F` at one point. -/
def ptcont_at (F : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps

/-- Bridge (exact): `ptcont_at F z ↔ ContinuousAt F z`. -/
theorem ptcont_at_iff (F : ℂ → ℂ) (z : ℂ) : ptcont_at F z ↔ ContinuousAt F z := by
  rw [Metric.continuousAt_iff]
  simp only [ptcont_at, dist_eq_norm]

/-- ORACLE: spectral-theory/CPeelAtCentre.v : Cmod_scal_diff. -/
theorem Cmod_scal_diff (lam : ℝ) (A B : ℂ) (Hl : 0 ≤ lam) :
    ‖(0 + (lam : ℂ) * A) - (0 + (lam : ℂ) * B)‖ = lam * ‖A - B‖ := by
  rw [zero_add, zero_add, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Hl]

/-- ORACLE: spectral-theory/CPeelAtCentre.v : Cmod_shift_scal. -/
theorem Cmod_shift_scal (c : ℂ) (lam : ℝ) (A B : ℂ) (Hl : 0 ≤ lam) :
    ‖(c + (lam : ℂ) * A) - (c + (lam : ℂ) * B)‖ = lam * ‖A - B‖ := by
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Hl]

/-- ORACLE: spectral-theory/CPeelAtCentre.v : scal_arc. `λ · arc R u = arc (λR) u`. -/
theorem scal_arc (lam Rr u : ℝ) : (lam : ℂ) * arc Rr u = arc (lam * Rr) u := by
  apply Complex.ext <;> simp [arc] <;> ring

/-- ORACLE: spectral-theory/CPeelAtCentre.v : prodfac_C0_of_In. -/
theorem prodfac_C0_of_In (l : List ℂ) (w : ℂ) (Hin : w ∈ l) : prodfac l w = 0 :=
  (CZeroFree.prodfac_eq_zero_iff l w).2 Hin

/-- The common core: from local differentiability on `|z − c| < rh`. -/
theorem peel_core {alpha : ℝ} (Halpha : 0 < alpha ∧ alpha < 1 / 2) (F : ℂ → ℂ) (c : ℂ)
    (lam Rr R2 rh M : ℝ) (Hlam : 0 < lam) (HRr : 0 < Rr) (HRrR2 : Rr + 1 < R2)
    (Hreach : lam * (R2 + 1) < rh)
    (Hhol : ∀ z, ‖z - c‖ < rh → ∃ d, HasDerivAt F d z) (HFc : F c ≠ 0)
    (HM : ∀ u, ‖F (c + arc (lam * Rr) u)‖ ≤ M) :
    ∃ l : List ℂ,
      (∀ z, ‖z - c‖ < alpha * (lam * Rr) → (F z = 0 ↔ z ∈ l)) ∧
      (∀ w ∈ l, ‖w - c‖ < alpha * (lam * Rr)) ∧
      (l.length : ℝ) ≤ Real.log (2 * M / ‖F c‖) / Real.log (qpeel alpha) := by
  obtain ⟨Ha0, Ha2⟩ := Halpha
  set r : ℝ := R2 + 1 with hr_def
  have Hr : 0 < r := by linarith
  have H2r : 0 < 2 * r := by linarith
  have HrhoR : rho (2 * r) 0 = r := by simp [rho]
  have Hcid : ∀ w : ℂ, ‖w‖ < r → clampw (2 * r) 0 w = w := fun w hw =>
    CCauchyAnalytic.clampw_id w (by simpa using hw)
  have Hcmod : ∀ w, ‖clampw (2 * r) 0 w‖ ≤ r := fun w => by
    simpa [HrhoR] using CCauchyAnalytic.clampw_mod (w0 := (0 : ℂ)) H2r w
  set G : ℂ → ℂ := fun w => F (c + (lam : ℂ) * clampw (2 * r) 0 w) with hG
  have Hnl : ∀ v : ℂ, ‖(lam : ℂ) * v‖ = lam * ‖v‖ := fun v => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Hlam]
  have Hin : ∀ w, ‖(c + (lam : ℂ) * clampw (2 * r) 0 w) - c‖ < rh := fun w => by
    rw [add_sub_cancel_left, Hnl]
    have := Hcmod w
    nlinarith
  have HG0 : G 0 = F c := by
    simp only [hG]; rw [Hcid 0 (by simpa using Hr)]; simp
  -- G is continuous
  have HGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro w
    obtain ⟨d, hd⟩ := Hhol _ (Hin w)
    have hcl : Continuous fun v : ℂ => c + (lam : ℂ) * clampw (2 * r) 0 v :=
      continuous_const.add (continuous_const.mul (CClampCont.continuous_clampw _ _ H2r))
    exact ContinuousAt.comp (f := fun v : ℂ => c + (lam : ℂ) * clampw (2 * r) 0 v)
      hd.continuousAt hcl.continuousAt
  have HGptc : ptcont G := (ptcont_iff G).2 HGc
  -- G is holomorphic on |w| < R2
  have HGhol : disk_holo G R2 := by
    intro w hw
    have hwr : ‖w‖ < r := by linarith
    obtain ⟨d, hd⟩ := Hhol ((lam : ℂ) * w + c) (by
      rw [add_sub_cancel_right, Hnl]; nlinarith [norm_nonneg w])
    refine ⟨(lam : ℂ) * d, PerronRemovable.is_Cderiv_congr G
      (fun w' => F ((lam : ℂ) * w' + c)) w _ (r - ‖w‖) (by linarith) (fun w' hw' => ?_)
      (Holomorphic.Cderiv_comp_affine hd)⟩
    have : ‖w'‖ < r := by
      have := norm_le_insert' w' w
      linarith [norm_sub_rev w w']
    simp only [hG]; rw [Hcid w' this, add_comm]
  -- the circle bound transports
  have HGM : ∀ u, ‖G (arc Rr u)‖ ≤ M := fun u => by
    simp only [hG]
    rw [Hcid _ (by rw [JensenMultiZero.norm_arc Rr u HRr]; linarith), scal_arc]
    exact HM u
  have HGne : G 0 ≠ 0 := by rw [HG0]; exact HFc
  obtain ⟨l, Gc, Hid, Hchol, Hcptc, Hsm, Hne0⟩ :=
    CZeroFreeGen.cofactor_zero_free_gen ⟨Ha0, Ha2⟩ G R2 Rr M HRr HRrR2 HGne HGptc HGhol HGM
  have Hcount := CPeelBoundGen.peel_count_explicit_gen ⟨Ha0, Ha2⟩ G Gc Rr M l HRr HGne Hid
    Hcptc (fun z hz => Hchol z (by linarith)) HGM (fun w hw => (Hsm w hw).le)
  rw [HG0] at Hcount
  have HaR : alpha * Rr < Rr := by nlinarith
  set phi : ℂ → ℂ := fun w => c + (lam : ℂ) * w with hphi
  have Hphi : ∀ w : ℂ, ‖w‖ < r → F (phi w) = G w := fun w hw => by
    simp only [hG, hphi]; rw [Hcid w hw]
  have Hlamne : (lam : ℂ) ≠ 0 := by exact_mod_cast Hlam.ne'
  refine ⟨l.map phi, fun z hz => ?_, fun z hz => ?_, by rw [List.length_map]; exact Hcount⟩
  · set w : ℂ := (z - c) / (lam : ℂ) with hw
    have Hpw : phi w = z := by simp only [hphi, hw]; field_simp; ring
    have Hwmod : ‖w‖ = ‖z - c‖ / lam := by
      rw [hw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Hlam]
    have Hwsm : ‖w‖ < alpha * Rr := by
      rw [Hwmod, div_lt_iff₀ Hlam]; linarith
    have Hwr : ‖w‖ < r := by linarith
    constructor
    · intro HFz
      have HGw : G w = 0 := by rw [← Hphi w Hwr, Hpw]; exact HFz
      rw [Hid w] at HGw
      have hp : prodfac l w = 0 := (mul_eq_zero.1 HGw).resolve_right (Hne0 w Hwsm)
      rw [← Hpw]
      exact List.mem_map_of_mem ((CZeroFree.prodfac_eq_zero_iff l w).1 hp)
    · intro hzl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hzl
      have Hvr : ‖v‖ < r := by linarith [Hsm v hv]
      rw [Hphi v Hvr, Hid v, prodfac_C0_of_In l v hv, zero_mul]
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
    simp only [hphi]
    rw [add_sub_cancel_left, Hnl]
    have := Hsm v hv
    nlinarith

/-- ORACLE: spectral-theory/CPeelAtCentre.v : peel_count_at_centre.
For `0 < α < 1/2` and `F` regular on `|z − c| < rh` with `F c ≠ 0` and `|F| ≤ M` on
`|z − c| = λR`: a list `l` that is exactly the zero set of `F` in `|z − c| < αλR`, with
`length l ≤ log(2M/|F c|)/log qpeel`. -/
theorem peel_count_at_centre {alpha : ℝ} (Halpha : 0 < alpha ∧ alpha < 1 / 2)
    (F : ℂ → ℂ) (c : ℂ) (lam Rr R2 rh M : ℝ) (Hlam : 0 < lam) (HRr : 0 < Rr)
    (HRrR2 : Rr + 1 < R2) (Hreach : lam * (R2 + 1) < rh)
    (Hhol : ∀ z, ‖z - c‖ < rh → ∃ d, HasDerivAt F d z)
    (_Hptc : ∀ z, ‖z - c‖ < rh → ptcont_at F z) (HFc : F c ≠ 0)
    (HM : ∀ u, ‖F (c + arc (lam * Rr) u)‖ ≤ M) :
    ∃ l : List ℂ,
      (∀ w ∈ l, F w = 0 ∧ ‖w - c‖ < alpha * (lam * Rr)) ∧
      (∀ z, ‖z - c‖ < alpha * (lam * Rr) → F z = 0 → z ∈ l) ∧
      (l.length : ℝ) ≤ Real.log (2 * M / ‖F c‖) / Real.log (qpeel alpha) := by
  obtain ⟨l, Hiff, Hsm, Hcount⟩ :=
    peel_core Halpha F c lam Rr R2 rh M Hlam HRr HRrR2 Hreach Hhol HFc HM
  exact ⟨l, fun w hw => ⟨(Hiff w (Hsm w hw)).2 hw, Hsm w hw⟩,
    fun z hz hFz => (Hiff z hz).1 hFz, Hcount⟩

/-- Beyond Rocq: `peel_count_at_centre` from `DifferentiableOn ℂ F (ball c rh)` alone (the
continuity hypothesis is redundant), with the zero set as an `iff`. -/
theorem peel_count_at_centre' {alpha : ℝ} (Halpha : 0 < alpha ∧ alpha < 1 / 2)
    (F : ℂ → ℂ) (c : ℂ) (lam Rr R2 rh M : ℝ) (Hlam : 0 < lam) (HRr : 0 < Rr)
    (HRrR2 : Rr + 1 < R2) (Hreach : lam * (R2 + 1) < rh)
    (hF : DifferentiableOn ℂ F (ball c rh)) (HFc : F c ≠ 0)
    (HM : ∀ u, ‖F (c + arc (lam * Rr) u)‖ ≤ M) :
    ∃ l : List ℂ,
      (∀ z, ‖z - c‖ < alpha * (lam * Rr) → (F z = 0 ↔ z ∈ l)) ∧
      (∀ w ∈ l, ‖w - c‖ < alpha * (lam * Rr)) ∧
      (l.length : ℝ) ≤ Real.log (2 * M / ‖F c‖) / Real.log (qpeel alpha) := by
  refine peel_core Halpha F c lam Rr R2 rh M Hlam HRr HRrR2 Hreach (fun z hz => ?_) HFc HM
  have hz' : z ∈ ball c rh := by rwa [mem_ball, dist_eq_norm]
  exact ⟨_, ((hF z hz').differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt⟩

end TDLean.Spectral.CPeelAtCentre
