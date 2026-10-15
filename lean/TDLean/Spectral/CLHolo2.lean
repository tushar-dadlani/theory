/-
  TDLean.Spectral.CLHolo2

  ORACLE: spectral-theory/CLHolo2.v

  WHAT THE ROCQ FILE PROVES. For a non-principal character `χ = dchar p g A` mod a prime `p`,
  the partial sums of `L(s, χ) = Σ χ(n) n^{−s}` converge to `LFun s` (`CLHolo1.LFun`)
  uniformly on every box `σ₀ ≤ Re s`, `|s| ≤ M` (`σ₀ > 0`), with an explicit `s`-free bound:
  `‖Σ_{k ≤ N+1} χ(k+1)(k+1)^{−s} − L(s, χ)‖ ≤ Ebound p σ₀ M N` (`L_unif_tail`), where
  `Ebound = p (N+2)^{−σ₀} + (Tmaj − Σ_{k ≤ N} bmaj k)` → 0 (`Ebound_cv0`) and
  `bmaj k = p · 2M · (k+1)^{−(σ₀+1)}` is a summable majorant (`bmaj_cv`) of the Abel correction
  terms. Helpers: the Abel identity (`abel_id`) and `LFun = 0 − T` for the Abel tail sum `T`
  (`LFun_eq_minus_T`). All 5 Rocq results and the definitions `bmaj`, `Tmaj`, `Ebound` are ported.

  TRANSCRIPTION. `Un_cv`, `sum_f_R0`, `Cpsum`, `Cseries_cv` are the bridged `CoqReals`/`CSeries`
  notions; `Rpower (INR (S k)) y` is `((k : ℝ) + 1) ^ y`, `INR (S (S N))` is `(N : ℝ) + 2`.
  Rocq's `Tmaj := proj1_sig (bmaj_cv …)` depends on the proof of `0 < σ₀`; here
  `Tmaj := ∑' k, bmaj k` (the same number when `σ₀ > 0`, limits being unique), so `Tmaj` and
  `Ebound` take no proof argument. The section hypotheses become explicit arguments.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `L_tendstoUniformlyOn_box`: `TendstoUniformlyOn (Lpart …) LFun atTop {σ₀ ≤ Re s, ‖s‖ ≤ M}`.
  * **`LFun_differentiableOn`: `L(s, χ)` is holomorphic on `Re s > 0`**, and
    `LFun_analyticOnNhd`: analytic there — the step the Rocq header announces (the input to
    `CMoreraDisk.unif_limit_holo_disk`), done by mathlib's
    `TendstoLocallyUniformlyOn.differentiableOn` (Weierstrass) from the uniform bound.

  FINDINGS. All true as stated, none vacuous. `abel_id` does not use `0 < Re s` (it is the
  finite Abel summation). The factor `2` in `bmaj` is inherited from `CLContinue.gC_diff_bound`
  (not sharp, harmless).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLHolo1
import TDLean.Spectral.ZetaEMExtHolo
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace TDLean.Spectral.CLHolo2

open Filter Topology Finset
open TDLean.Spectral.CoqReals (Un_cv Un_cv_iff sum_f_R0 sum_f_R0_eq)
open TDLean.Spectral.CSeries (Cpsum Cseries_cv Cseries_cv_iff CUn_cv Un_cv_sum_f_R0_iff)
open TDLean.Spectral.CLSeries (Lterm)
open TDLean.Spectral.CLContinue (ac cc ac_psum_bound cc_diff_bound abel_tail_ex abel_head_cv
  Cpsum_ext CUn_cv_minus CUn_cv_unshift gC_eq_cpow)
open TDLean.Spectral.CLHolo1 (LFun Lpart)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## 1. the `s`-free majorant of the Abel correction series -/

/-- ORACLE (definition): spectral-theory/CLHolo2.v : bmaj. `P · 2M · (k+1)^{−(σ₀+1)}`. -/
noncomputable def bmaj (P sig0 M : ℝ) (k : ℕ) : ℝ := P * (2 * M) * ((k : ℝ) + 1) ^ (-(sig0 + 1))

theorem summable_bmaj (P sig0 M : ℝ) (Hs : 0 < sig0) : Summable (bmaj P sig0 M) := by
  have := (CLSeries.summable_majorant (sig := sig0 + 1) (by linarith)).mul_left (P * (2 * M))
  refine this.congr fun k => ?_
  simp only [bmaj]; push_cast; rfl

/-- ORACLE: spectral-theory/CLHolo2.v : bmaj_cv. The majorant series converges. -/
theorem bmaj_cv (P sig0 M : ℝ) (Hs : 0 < sig0) : ∃ T, Un_cv (sum_f_R0 (bmaj P sig0 M)) T :=
  ⟨_, (Un_cv_sum_f_R0_iff _ _).2 (summable_bmaj P sig0 M Hs).hasSum.tendsto_sum_nat⟩

/-- ORACLE (definition): spectral-theory/CLHolo2.v : Tmaj. The sum of the majorant. -/
noncomputable def Tmaj (P sig0 M : ℝ) : ℝ := ∑' k, bmaj P sig0 M k

theorem Tmaj_spec (P sig0 M : ℝ) (Hs : 0 < sig0) :
    Un_cv (sum_f_R0 (bmaj P sig0 M)) (Tmaj P sig0 M) :=
  (Un_cv_sum_f_R0_iff _ _).2 (summable_bmaj P sig0 M Hs).hasSum.tendsto_sum_nat

/-- ORACLE (definition): spectral-theory/CLHolo2.v : Ebound.
`P (N+2)^{−σ₀} + (Tmaj − Σ_{k ≤ N} bmaj k)`. -/
noncomputable def Ebound (P sig0 M : ℝ) (N : ℕ) : ℝ :=
  P * ((N : ℝ) + 2) ^ (-sig0) + (Tmaj P sig0 M - sum_f_R0 (bmaj P sig0 M) N)

/-- ORACLE: spectral-theory/CLHolo2.v : Ebound_cv0. `Ebound → 0`. -/
theorem Ebound_cv0 (P sig0 M : ℝ) (H : 0 < sig0) (_HP : 0 < P) : Un_cv (Ebound P sig0 M) 0 := by
  rw [Un_cv_iff]
  have h1 : Tendsto (fun N : ℕ => P * ((N : ℝ) + 2) ^ (-sig0)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop H).comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using h.const_mul P
  have h2 : Tendsto (fun N => Tmaj P sig0 M - sum_f_R0 (bmaj P sig0 M) N) atTop (𝓝 0) := by
    have := (Un_cv_iff _ _).1 (Tmaj_spec P sig0 M H)
    simpa using (tendsto_const_nhds (x := Tmaj P sig0 M)).sub this
  simpa using h1.add h2

/-! ## 2. the section: the uniform estimate -/

section Unif

variable {p g A : ℕ}

/-- ORACLE: spectral-theory/CLHolo2.v : abel_id. The Abel identity (`0 < Re s` is unused). -/
theorem abel_id (s : ℂ) (_Hs : 0 < s.re) (N : ℕ) :
    Cpsum (Lterm p g A s) (N + 1) = Cpsum (ac p g A) (N + 1) * cc s (N + 1) -
      Cpsum (fun k => Cpsum (ac p g A) k * (cc s (k + 1) - cc s k)) N := by
  rw [Cpsum_ext _ (fun k => ac p g A k * cc s k) _ CLContinue.Lterm_eq]
  exact CAbelSummation.Cabel_summation_Cpsum _ _ N

/-- ORACLE: spectral-theory/CLHolo2.v : LFun_eq_minus_T.
If `T` is the sum of the Abel correction series, `L(s, χ) = 0 − T`. -/
theorem LFun_eq_minus_T (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (s : ℂ) (Hs : 0 < s.re) (T : ℂ)
    (HT : Cseries_cv (fun k => Cpsum (ac p g A) k * (cc s (k + 1) - cc s k)) T) :
    LFun p g A s = 0 - T := by
  symm
  refine CLHolo1.LFun_unique Hp Hg Hord HA s _ Hs (CUn_cv_unshift _ _ ?_)
  simp only [abel_id s Hs]
  exact CUn_cv_minus _ _ _ _ (abel_head_cv Hp Hg Hord HA Hs) HT

/-- `‖(k+1)^{−s}‖ = (k+1)^{−Re s}`. -/
theorem norm_cc (s : ℂ) (k : ℕ) : ‖cc s k‖ = ((k : ℝ) + 1) ^ (-s.re) := by
  rw [cc, gC_eq_cpow (by positivity), Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

/-- ORACLE: spectral-theory/CLHolo2.v : L_unif_tail. **The uniform estimate**: on the box
`σ₀ ≤ Re s`, `‖s‖ ≤ M`, `‖Σ_{k ≤ N+1} χ(k+1)(k+1)^{−s} − L(s, χ)‖ ≤ Ebound p σ₀ M N`. -/
theorem L_unif_tail (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (sig0 M : ℝ) (H : 0 < sig0) (s : ℂ) (Hsig : sig0 ≤ s.re)
    (HM : ‖s‖ ≤ M) (N : ℕ) :
    ‖Cpsum (Lterm p g A s) (N + 1) - LFun p g A s‖ ≤ Ebound p sig0 M N := by
  have Hs : 0 < s.re := by linarith
  obtain ⟨T, HT⟩ := abel_tail_ex Hp Hg Hord HA Hs
  rw [LFun_eq_minus_T Hp Hg Hord HA s Hs T HT, abel_id s Hs N]
  set C := Cpsum (fun k => Cpsum (ac p g A) k * (cc s (k + 1) - cc s k)) N
  have e : Cpsum (ac p g A) (N + 1) * cc s (N + 1) - C - (0 - T) =
      Cpsum (ac p g A) (N + 1) * cc s (N + 1) + (T - C) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the head
    rw [norm_mul, norm_cc]
    have hx : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [N.cast_nonneg (α := ℝ)]
    have hmono : (((N + 1 : ℕ) : ℝ) + 1) ^ (-s.re) ≤ ((N : ℝ) + 2) ^ (-sig0) := by
      have := Real.rpow_le_rpow_of_exponent_le hx (show -s.re ≤ -sig0 by linarith)
      convert this using 2; push_cast; ring
    exact mul_le_mul (ac_psum_bound Hp Hg Hord HA _) hmono (by positivity) (by positivity)
  · -- the correction tail
    refine ZetaEMExtHolo.Cseries_tail_bound _ (bmaj p sig0 M) T (Tmaj p sig0 M) (fun k => ?_)
      HT (Tmaj_spec _ _ _ H) N
    rw [norm_mul, bmaj, mul_assoc]
    have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have hd : ‖cc s (k + 1) - cc s k‖ ≤ 2 * M * ((k : ℝ) + 1) ^ (-(sig0 + 1)) := by
      refine (cc_diff_bound Hs.le k).trans ?_
      have h1 := Real.rpow_le_rpow_of_exponent_le hx (show -s.re - 1 ≤ -(sig0 + 1) by linarith)
      have h0 : 0 ≤ ((k : ℝ) + 1) ^ (-s.re - 1) := by positivity
      calc 2 * ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) ≤ 2 * M * ((k : ℝ) + 1) ^ (-s.re - 1) := by
            gcongr
        _ ≤ 2 * M * ((k : ℝ) + 1) ^ (-(sig0 + 1)) := by
            have : 0 ≤ M := (norm_nonneg s).trans HM
            gcongr
    exact mul_le_mul (ac_psum_bound Hp Hg Hord HA k) hd (norm_nonneg _) (Nat.cast_nonneg _)

/-! ## Beyond Rocq: uniform convergence and holomorphy of `L(s, χ)` on `Re s > 0` -/

/-- **Uniform convergence on boxes**: the partial sums `Lpart N` tend to `L(·, χ)` uniformly
on `{σ₀ ≤ Re s, ‖s‖ ≤ M}`, `σ₀ > 0`. -/
theorem L_tendstoUniformlyOn_box (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (sig0 M : ℝ) (H : 0 < sig0) :
    TendstoUniformlyOn (fun N s => Lpart p g A N s) (LFun p g A) atTop
      {s : ℂ | sig0 ≤ s.re ∧ ‖s‖ ≤ M} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hE := (Un_cv_iff _ _).1 (Ebound_cv0 (p : ℝ) sig0 M H (by exact_mod_cast Hp.pos))
  have hev := (hE.eventually (gt_mem_nhds hε))
  rw [eventually_atTop] at hev ⊢
  obtain ⟨N0, hN0⟩ := hev
  refine ⟨N0 + 1, fun n hn s hs => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [dist_comm, dist_eq_norm]
  exact (L_unif_tail Hp Hg Hord HA sig0 M H s hs.1 hs.2 N).trans_lt (hN0 N (by omega))

/-- **`L(s, χ)` is holomorphic on the half-plane `Re s > 0`** (`χ` non-principal mod `p`). -/
theorem LFun_differentiableOn (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) :
    DifferentiableOn ℂ (LFun p g A) {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) (F := fun N s => Lpart p g A N s)
    (tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_)
    (Eventually.of_forall fun N => (CLHolo1.Lpart_differentiable p g A N).differentiableOn) hU
  have hx : 0 < x.re := hx
  refine ⟨{s : ℂ | x.re / 2 ≤ s.re ∧ ‖s‖ ≤ ‖x‖ + 1}, ?_,
    L_tendstoUniformlyOn_box Hp Hg Hord HA (x.re / 2) (‖x‖ + 1) (by linarith)⟩
  apply mem_nhdsWithin_of_mem_nhds
  have h1 : ∀ᶠ y in 𝓝 x, x.re / 2 < y.re :=
    (Complex.continuous_re.tendsto x).eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    (continuous_norm.tendsto x).eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2] with y hy1 hy2
  exact ⟨hy1.le, hy2.le⟩

/-- `L(s, χ)` is analytic on `Re s > 0`. -/
theorem LFun_analyticOnNhd (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) :
    AnalyticOnNhd ℂ (LFun p g A) {s : ℂ | 0 < s.re} :=
  (LFun_differentiableOn Hp Hg Hord HA).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

end Unif

end TDLean.Spectral.CLHolo2
