/-
  TDLean.Spectral.CLHolo3

  ORACLE: spectral-theory/CLHolo3.v

  WHAT THE ROCQ FILE PROVES. For `χ = dchar p g A` non-principal mod a prime `p`,
  `L(s, χ) = CLHolo1.LFun` has a complex derivative at every `s` with `Re s > 0` (`LFun_holo`).
  The Morera/Weierstrass assembly at a fixed centre `s0` (section `Weier`, `Re s0 > 0`):
  * the clamped chart `shwL w = s0 + λ·clampw 8 0 w`, `λ = Re s0 / 16`, stays within
    `Re s0 / 4` of `s0` (`shwL_near`), in `Re ≥ 3 Re s0 / 4` (`shwL_re`, `shwL_re_pos`), in
    `‖·‖ ≤ ‖s0‖ + Re s0 / 4` (`shwL_mod`), and is `2λ`-Lipschitz (`shwL_lip`);
  * the partial sums `fnwL n = Lpart n ∘ shwL` are continuous (`fnwL_ptcont`, `fnwL_CcontC`)
    and converge uniformly in `w` to `gwL = LFun ∘ shwL` (`unifL`, from `CLHolo2`), so `gwL` is
    continuous (`gwL_ptcont`, `gwL_CcontC`);
  * inside `‖w‖ < 4` the clamp is the identity, so `fnwL n` agrees with the entire
    `afnL n w = Lpart n (s0 + λw)` (`afnL_holo`, `fnwL_eq_afnL`, `fnwL_holo_disk`);
  * `CMoreraDisk.unif_limit_holo_disk` gives `gwL` holomorphic at `0` (`gwL_holo0`), and the
    affine chart back gives `LFun_holo_at`.
  All 18 Rocq results and the definitions `lamL`, `sig0L`, `MboxL`, `shwL`, `fnwL`, `gwL`,
  `afnL` are ported with the same statements, along the Rocq route.

  TRANSCRIPTION. `is_Cderiv F z d` is `HasDerivAt F d z`; `Cmod` is `‖·‖`; `ptcont`
  (`CZeroListFactor`) and `CcontC` (`CSegInt`) are the bridged continuity notions;
  `clampw` is `CCauchyAnalytic.clampw`. The section variables become explicit arguments;
  Lean's `LFun` carries no proof arguments, so the hypotheses on `p, g, A` enter only where a
  statement uses the convergence of the `L`-series.

  BEYOND ROCQ. `LFun_differentiableOn_of_holo`: the pointwise result is mathlib's
  `DifferentiableOn ℂ LFun {Re s > 0}`, and `LFun_analyticOnNhd'`: `L(·, χ)` is analytic there
  — obtained here along the Rocq (Morera) route, independently of
  `CLHolo2.LFun_differentiableOn` (mathlib's Weierstrass route), with which it agrees.

  FINDINGS. All true as stated, none vacuous. `LFun_holo` was already available in Lean as
  `CLHolo2.LFun_differentiableOn`; `CLDeriv.Ldterm_series_deriv` further identifies the
  derivative with the termwise-differentiated series on all of `Re s > 0`. The
  `CcontC`/`ptcont` hypotheses of `unif_limit_holo_disk` are not needed by the Lean proof of
  that lemma (holomorphy of the approximants and uniform convergence suffice).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLHolo2
import TDLean.Spectral.CMoreraDisk
import TDLean.Spectral.CPeelAtCentre

namespace TDLean.Spectral.CLHolo3

open Filter Topology
open TDLean.Spectral.CoqReals (Un_cv Un_cv_iff)
open TDLean.Spectral.CLHolo1 (LFun Lpart)
open TDLean.Spectral.CZeroListFactor (ptcont)
open TDLean.Spectral.CPeelAtCentre (ptcont_at ptcont_at_iff)
open TDLean.Spectral.CCauchyAnalytic (clampw)
open TDLean.Spectral.CSegInt (CcontC)
open TDLean.Spectral.ZmodOrder (ord)
open TDLean.Spectral.ZetaEMExtHolo (clamp8_mod clamp8_id)

section Weier

variable (p g A : ℕ) (s0 : ℂ)

/-- ORACLE (definition): spectral-theory/CLHolo3.v : lamL. `Re s0 / 16`. -/
noncomputable def lamL : ℝ := s0.re / 16

/-- ORACLE (definition): spectral-theory/CLHolo3.v : sig0L. `3 Re s0 / 4`. -/
noncomputable def sig0L : ℝ := 3 * s0.re / 4

/-- ORACLE (definition): spectral-theory/CLHolo3.v : MboxL. `‖s0‖ + Re s0 / 4`. -/
noncomputable def MboxL : ℝ := ‖s0‖ + s0.re / 4

/-- ORACLE (definition): spectral-theory/CLHolo3.v : shwL. `s0 + λ · clampw 8 0 w`. -/
noncomputable def shwL (w : ℂ) : ℂ := s0 + (lamL s0 : ℂ) * clampw 8 0 w

/-- ORACLE: spectral-theory/CLHolo3.v : lamL_pos. -/
theorem lamL_pos (Hs0 : 0 < s0.re) : 0 < lamL s0 := by unfold lamL; linarith

/-- ORACLE: spectral-theory/CLHolo3.v : sig0L_pos. -/
theorem sig0L_pos (Hs0 : 0 < s0.re) : 0 < sig0L s0 := by unfold sig0L; linarith

/-- ORACLE: spectral-theory/CLHolo3.v : shwL_near. -/
theorem shwL_near (Hs0 : 0 < s0.re) (w : ℂ) : ‖shwL s0 w - s0‖ ≤ s0.re / 4 := by
  have hl := lamL_pos s0 Hs0
  rw [shwL, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  calc lamL s0 * ‖clampw 8 0 w‖ ≤ lamL s0 * 4 := mul_le_mul_of_nonneg_left (clamp8_mod w) hl.le
    _ = s0.re / 4 := by unfold lamL; ring

/-- ORACLE: spectral-theory/CLHolo3.v : shwL_re. -/
theorem shwL_re (Hs0 : 0 < s0.re) (w : ℂ) : sig0L s0 ≤ (shwL s0 w).re := by
  have h := (Complex.abs_re_le_norm _).trans (shwL_near s0 Hs0 w)
  rw [Complex.sub_re] at h
  unfold sig0L
  linarith [neg_abs_le ((shwL s0 w).re - s0.re)]

/-- ORACLE: spectral-theory/CLHolo3.v : shwL_mod. -/
theorem shwL_mod (Hs0 : 0 < s0.re) (w : ℂ) : ‖shwL s0 w‖ ≤ MboxL s0 := by
  have h := shwL_near s0 Hs0 w
  have hT := norm_add_le (shwL s0 w - s0) s0
  rw [sub_add_cancel] at hT
  unfold MboxL; linarith

/-- ORACLE: spectral-theory/CLHolo3.v : shwL_re_pos. -/
theorem shwL_re_pos (Hs0 : 0 < s0.re) (w : ℂ) : 0 < (shwL s0 w).re :=
  (sig0L_pos s0 Hs0).trans_le (shwL_re s0 Hs0 w)

/-- ORACLE: spectral-theory/CLHolo3.v : shwL_lip. -/
theorem shwL_lip (Hs0 : 0 < s0.re) (w1 w2 : ℂ) :
    ‖shwL s0 w1 - shwL s0 w2‖ ≤ 2 * lamL s0 * ‖w1 - w2‖ := by
  have hl := lamL_pos s0 Hs0
  unfold shwL
  rw [CPeelAtCentre.Cmod_shift_scal s0 (lamL s0) _ _ hl.le]
  have := CClampCont.clampw_lipschitz 8 0 w1 w2 (by norm_num)
  nlinarith

/-- ORACLE (definition): spectral-theory/CLHolo3.v : fnwL. `Lpart n ∘ shwL`. -/
noncomputable def fnwL (n : ℕ) (w : ℂ) : ℂ := Lpart p g A n (shwL s0 w)

/-- ORACLE (definition): spectral-theory/CLHolo3.v : gwL. `LFun ∘ shwL`. -/
noncomputable def gwL (w : ℂ) : ℂ := LFun p g A (shwL s0 w)

/-- ORACLE: spectral-theory/CLHolo3.v : fnwL_ptcont. -/
theorem fnwL_ptcont (Hs0 : 0 < s0.re) (n : ℕ) : ptcont (fnwL p g A s0 n) := fun z =>
  ZetaEMExtHolo.ptcont_at_comp_lip (Lpart p g A n) (shwL s0) (2 * lamL s0) z
    (by linarith [lamL_pos s0 Hs0]) (shwL_lip s0 Hs0)
    ((ptcont_at_iff _ _).2 (CLHolo1.Lpart_differentiable p g A n _).continuousAt)

/-- ORACLE: spectral-theory/CLHolo3.v : fnwL_CcontC. -/
theorem fnwL_CcontC (Hs0 : 0 < s0.re) (n : ℕ) : CcontC (fnwL p g A s0 n) :=
  PerronRemovable.ptcont_CcontC _ (fnwL_ptcont p g A s0 Hs0 n)

/-- ORACLE: spectral-theory/CLHolo3.v : unifL. The uniform estimate in the `w`-chart. -/
theorem unifL {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (s0 : ℂ) (Hs0 : 0 < s0.re) (eps : ℝ) (Heps : 0 < eps) :
    ∃ N, ∀ n, N ≤ n → ∀ w, ‖fnwL p g A s0 n w - gwL p g A s0 w‖ ≤ eps := by
  have Hs := sig0L_pos s0 Hs0
  obtain ⟨N0, HN0⟩ := CLHolo2.Ebound_cv0 (p : ℝ) (sig0L s0) (MboxL s0) Hs
    (by exact_mod_cast Hp.pos) eps Heps
  refine ⟨N0 + 1, fun n hn w => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine (CLHolo2.L_unif_tail Hp Hg Hord HA (sig0L s0) (MboxL s0) Hs (shwL s0 w)
    (shwL_re s0 Hs0 w) (shwL_mod s0 Hs0 w) m).trans ?_
  have := HN0 m (by omega)
  rw [sub_zero] at this
  exact (le_abs_self _).trans this.le

/-- ORACLE: spectral-theory/CLHolo3.v : gwL_ptcont. -/
theorem gwL_ptcont {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s0 : ℂ) (Hs0 : 0 < s0.re) :
    ptcont (gwL p g A s0) :=
  CMorera.unif_limit_ptcont (fnwL p g A s0) (gwL p g A s0)
    (fun n => fnwL_ptcont p g A s0 Hs0 n)
    fun _ => ⟨1, one_pos, fun eps heps => by
      obtain ⟨N, hN⟩ := unifL Hp Hg Hord HA s0 Hs0 eps heps
      exact ⟨N, fun n hn w _ => hN n hn w⟩⟩

/-- ORACLE: spectral-theory/CLHolo3.v : gwL_CcontC. -/
theorem gwL_CcontC {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s0 : ℂ) (Hs0 : 0 < s0.re) :
    CcontC (gwL p g A s0) :=
  PerronRemovable.ptcont_CcontC _ (gwL_ptcont Hp Hg Hord HA s0 Hs0)

/-- ORACLE (definition): spectral-theory/CLHolo3.v : afnL. Unclamped `Lpart n (s0 + λw)`. -/
noncomputable def afnL (n : ℕ) (w : ℂ) : ℂ := Lpart p g A n (s0 + (lamL s0 : ℂ) * w)

/-- ORACLE: spectral-theory/CLHolo3.v : afnL_holo. -/
theorem afnL_holo (n : ℕ) (w : ℂ) : ∃ d, HasDerivAt (afnL p g A s0 n) d w := by
  obtain ⟨d, hd⟩ := CLHolo1.Lpart_holo_ex p g A n ((lamL s0 : ℂ) * w + s0)
  refine ⟨(lamL s0 : ℂ) * d, ?_⟩
  have h := Holomorphic.Cderiv_comp_affine (a := (lamL s0 : ℂ)) (b := s0) (z := w) hd
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  simp only [afnL, add_comm]

/-- ORACLE: spectral-theory/CLHolo3.v : fnwL_eq_afnL. -/
theorem fnwL_eq_afnL (n : ℕ) (w : ℂ) (Hw : ‖w‖ < 4) : fnwL p g A s0 n w = afnL p g A s0 n w := by
  simp only [fnwL, afnL, shwL, clamp8_id w Hw]

/-- ORACLE: spectral-theory/CLHolo3.v : fnwL_holo_disk. -/
theorem fnwL_holo_disk (n : ℕ) (z : ℂ) (Hz : ‖z‖ < 3) :
    ∃ d, HasDerivAt (fnwL p g A s0 n) d z := by
  obtain ⟨d, hd⟩ := afnL_holo p g A s0 n z
  refine ⟨d, PerronRemovable.is_Cderiv_congr _ _ z d 1 one_pos (fun z' hz' => ?_) hd⟩
  apply fnwL_eq_afnL
  have := norm_le_insert' z' z
  linarith

/-- ORACLE: spectral-theory/CLHolo3.v : gwL_holo0. Weierstrass at the centre. -/
theorem gwL_holo0 {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s0 : ℂ) (Hs0 : 0 < s0.re) :
    ∃ d, HasDerivAt (gwL p g A s0) d 0 :=
  CMoreraDisk.unif_limit_holo_disk (fnwL p g A s0) (gwL p g A s0) 3 (by norm_num)
    (fnwL_CcontC p g A s0 Hs0) (fun n z hz => fnwL_holo_disk p g A s0 n z hz)
    (gwL_CcontC Hp Hg Hord HA s0 Hs0) (gwL_ptcont Hp Hg Hord HA s0 Hs0)
    (fun eps heps => by
      obtain ⟨N, hN⟩ := unifL Hp Hg Hord HA s0 Hs0 eps heps
      exact ⟨N, fun n hn w _ => hN n hn w⟩) 0 (by norm_num)

/-- ORACLE: spectral-theory/CLHolo3.v : LFun_holo_at. -/
theorem LFun_holo_at {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s0 : ℂ) (Hs0 : 0 < s0.re) :
    ∃ d, HasDerivAt (LFun p g A) d s0 := by
  have hl := lamL_pos s0 Hs0
  have hli : (lamL s0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  obtain ⟨d, hd⟩ := gwL_holo0 Hp Hg Hord HA s0 Hs0
  set aa : ℂ := (((lamL s0)⁻¹ : ℝ) : ℂ)
  set bb : ℂ := -((((lamL s0)⁻¹ : ℝ) : ℂ) * s0)
  have hz0 : aa * s0 + bb = 0 := by simp only [aa, bb]; ring
  have haff : HasDerivAt (fun v => gwL p g A s0 (aa * v + bb)) (aa * d) s0 :=
    Holomorphic.Cderiv_comp_affine (by rw [hz0]; exact hd)
  refine ⟨aa * d, PerronRemovable.is_Cderiv_congr _ _ s0 _ (4 * lamL s0) (by linarith)
    (fun s' hs' => ?_) haff⟩
  have hE : aa * s' + bb = (((lamL s0)⁻¹ : ℝ) : ℂ) * (s' - s0) := by simp only [aa, bb]; ring
  have hmod : ‖aa * s' + bb‖ < 4 := by
    rw [hE, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
    rw [inv_mul_lt_iff₀ hl]; linarith
  simp only [gwL, shwL, clamp8_id _ hmod]
  congr 1
  rw [hE]; push_cast
  field_simp
  ring

end Weier

/-- ORACLE: spectral-theory/CLHolo3.v : LFun_holo.
**`L(s, χ)` has a complex derivative at every `s` with `Re s > 0`.** -/
theorem LFun_holo {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (s : ℂ) (Hs : 0 < s.re) :
    ∃ d, HasDerivAt (LFun p g A) d s :=
  LFun_holo_at Hp Hg Hord HA s Hs

/-! ## Beyond Rocq -/

/-- `LFun_holo` in mathlib's language: `L(·, χ)` is holomorphic on `Re s > 0`
(Rocq's Morera route, independent of `CLHolo2.LFun_differentiableOn`). -/
theorem LFun_differentiableOn_of_holo {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) :
    DifferentiableOn ℂ (LFun p g A) {s : ℂ | 0 < s.re} := fun s hs =>
  (LFun_holo Hp Hg Hord HA s hs).choose_spec.differentiableAt.differentiableWithinAt

/-- `L(·, χ)` is analytic on `Re s > 0` (via the Rocq route). -/
theorem LFun_analyticOnNhd' {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) :
    AnalyticOnNhd ℂ (LFun p g A) {s : ℂ | 0 < s.re} :=
  (LFun_differentiableOn_of_holo Hp Hg Hord HA).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

end TDLean.Spectral.CLHolo3
