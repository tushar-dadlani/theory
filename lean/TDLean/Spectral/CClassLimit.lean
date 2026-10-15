/-
  TDLean.Spectral.CClassLimit

  ORACLE: spectral-theory/CClassLimit.v

  WHAT THE ROCQ FILE PROVES. For `p` prime, `g` a primitive root (`ord p g = p − 1`), `p ∤ m`
  and real `σ` with `1 < σ`: with `Ftot σ = Σ_{a<p−1} χ_a(m) Phi(σ, χ_a)` and
  `Cinf σ = Re (Ftot σ)/(p − 1)`,
  * `class_cv`: the real class partial sums `Σ_{k ≤ N} Ares p m σ k` converge to `Cinf σ`
    (from `CClassPartial.class_partial_identity` and `Phichi_spec`; `Ftot_cv`);
  * `class_lower`: if `‖Phi(σ, χ_A)‖ ≤ K` for every non-principal `A`, then
    `Re Phi(σ, χ₀) − (p − 2) K ≤ (p − 1) Cinf σ` (the `a = 0` term has `χ₀(m) = 1`).
  Helpers `Un_cv_scal`, `Csum_peel0`, `Cmod_Csum_bound`, `Hp2`, `INRp1_pos`. All 8 Rocq
  results are ported with their names; `Ftot`, `Cinf` are definitions.

  TRANSCRIPTION. `Csum` is `RootsOfUnity.Csum`, `Cpsum` is `CSeries.Cpsum`; `Un_cv`/`CUn_cv`
  are `Tendsto … atTop (𝓝 ·)`; `sum_f_R0 f N` is `∑ k ∈ range (N+1), f k`; `INR (p − 1)` is
  `((p − 1 : ℕ) : ℝ)`; `sc σ = (σ : ℂ)`. `Phichi` has no proof argument in Lean, so the
  hypothesis `Hs : 1 < Re (sc σ)` is an explicit argument wherever Rocq uses it.

  BEYOND ROCQ. `Cinf_eq_classVal`: `Cinf σ = Re (CClassPartial.classVal σ)`; `class_hasSum`:
  `HasSum (Ares p m σ) (Cinf σ)` and `Cinf_eq_tsum`; **`Cinf_tendsto_atTop`**: for `p ∤ m`,
  `Cinf σ → +∞` as `σ → 1⁺` (the divergence that the Rocq header announces but this file does
  not prove; from `CClassPartial.classVal_re_tendsto_atTop`); `class_lower_uniform`: with
  `CLPhiUniform.Phi_bounded_uniform`, one `K`, `δ` give the lower bound for all `σ ∈ (1, 1+δ)`.

  FINDINGS. Both main results true as stated, none vacuous. `class_lower` is a lower bound
  only; the divergence of `Cinf` (hence of the class sum) needs `Re Phi(σ, χ₀) → ∞`, which is
  not in the Rocq file. The section hypothesis `Hm : p ∤ m` is used only by `class_lower`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CClassPartial
import TDLean.Spectral.CLPhiUniform
import TDLean.Spectral.CharModulus

namespace TDLean.Spectral.CClassLimit

open Complex Finset Filter Topology
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq)
open TDLean.Spectral.RootsOfUnity (Csum Csum_eq)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.CVonMangoldtChi (pchi Phichi Phichi_hasSum)
open TDLean.Spectral.ZmodOrder (ord)
open TDLean.Spectral.CClassPartial (sc classVal class_partial_identity)

/-! ## A. Generic -/

/-- ORACLE: spectral-theory/CClassLimit.v : Un_cv_scal. -/
theorem Un_cv_scal (u : ℕ → ℝ) (l c : ℝ) (H : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => c * u n) atTop (𝓝 (c * l)) := H.const_mul c

/-- ORACLE: spectral-theory/CClassLimit.v : Csum_peel0. -/
theorem Csum_peel0 (f : ℕ → ℂ) (M : ℕ) : Csum f (M + 1) = f 0 + Csum (fun a => f (a + 1)) M := by
  rw [Csum_eq, Csum_eq, sum_range_succ', add_comm]

/-- ORACLE: spectral-theory/CClassLimit.v : Cmod_Csum_bound. -/
theorem Cmod_Csum_bound (f : ℕ → ℂ) (M : ℕ) (B : ℝ) (H : ∀ a, a < M → ‖f a‖ ≤ B)
    (HB : 0 ≤ B) : ‖Csum f M‖ ≤ (M : ℝ) * B := by
  have _ := HB
  rw [Csum_eq]
  calc ‖∑ a ∈ range M, f a‖ ≤ ∑ a ∈ range M, ‖f a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ range M, B := sum_le_sum fun a ha => H a (mem_range.1 ha)
    _ = (M : ℝ) * B := by simp

/-! ## B. The limit -/

section CL

variable {p g m : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (Hm : m % p ≠ 0)

include Hp in
/-- ORACLE: spectral-theory/CClassLimit.v : Hp2. -/
theorem Hp2 : 2 ≤ p := Hp.two_le

/-- ORACLE (definition): spectral-theory/CClassLimit.v : Ftot.
`Σ_{a<p−1} χ_a(m) Phi(σ, χ_a)`. -/
noncomputable def Ftot (p g m : ℕ) (sig : ℝ) : ℂ :=
  Csum (fun a => dchar p g a m * Phichi p g a (sc sig)) (p - 1)

/-- ORACLE: spectral-theory/CClassLimit.v : Ftot_cv. -/
theorem Ftot_cv (sig : ℝ) (Hs : 1 < (sc sig).re) :
    Tendsto (fun N => Csum (fun a => dchar p g a m * Cpsum (pchi p g a (sc sig)) N) (p - 1))
      atTop (𝓝 (Ftot p g m sig)) := by
  simp only [Ftot, Csum_eq, Cpsum_eq]
  refine tendsto_finset_sum _ fun a _ => (Tendsto.const_mul _ ?_)
  have h := (Phichi_hasSum p g a (sc sig) Hs).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using h

/-- ORACLE (definition): spectral-theory/CClassLimit.v : Cinf. `Re (Ftot σ)/(p − 1)`. -/
noncomputable def Cinf (p g m : ℕ) (sig : ℝ) : ℝ := (Ftot p g m sig).re / ((p - 1 : ℕ) : ℝ)

include Hp in
/-- ORACLE: spectral-theory/CClassLimit.v : INRp1_pos. -/
theorem INRp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
  have := Hp.two_le
  exact_mod_cast (show 0 < p - 1 by omega)

include Hp Hg Hord in
/-- ORACLE: spectral-theory/CClassLimit.v : class_cv.
The real class partial sums `Σ_{k ≤ N} Ares p m σ k` converge to `Cinf σ`. -/
theorem class_cv (sig : ℝ) (Hs : 1 < (sc sig).re) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), CDirichletClass.Ares p m sig k) atTop
      (𝓝 (Cinf p g m sig)) := by
  have Hc : Tendsto (fun N => ((((p - 1 : ℕ) : ℝ) *
      ∑ k ∈ range (N + 1), CDirichletClass.Ares p m sig k : ℝ) : ℂ)) atTop
      (𝓝 (Ftot p g m sig)) :=
    (Ftot_cv sig Hs).congr fun N => class_partial_identity Hp Hg Hord m sig N
  have HRe := (Complex.continuous_re.tendsto _).comp Hc
  simp only [Function.comp_def, Complex.ofReal_re] at HRe
  have Hpos := INRp1_pos Hp
  have := Un_cv_scal _ _ (((p - 1 : ℕ) : ℝ))⁻¹ HRe
  refine (this.congr fun N => ?_).trans_eq ?_
  · field_simp
  · rw [Cinf]; field_simp

include Hp Hm in
/-- ORACLE: spectral-theory/CClassLimit.v : class_lower.
If `‖Phi(σ, χ_A)‖ ≤ K` for all `0 < A < p − 1`, then
`Re Phi(σ, χ₀) − (p − 2) K ≤ (p − 1) Cinf σ`. -/
theorem class_lower (K : ℝ) (HK : 0 ≤ K) (sig : ℝ) (Hs : 1 < (sc sig).re)
    (HB : ∀ A, (0 < A ∧ A < p - 1) → ‖Phichi p g A (sc sig)‖ ≤ K) :
    (Phichi p g 0 (sc sig)).re - ((p - 2 : ℕ) : ℝ) * K ≤ ((p - 1 : ℕ) : ℝ) * Cinf p g m sig := by
  have _ := Hs
  have Hpos := INRp1_pos Hp
  have Hp2' := Hp.two_le
  have Heq : ((p - 1 : ℕ) : ℝ) * Cinf p g m sig = (Ftot p g m sig).re := by
    rw [Cinf]; field_simp
  rw [Heq, Ftot, show p - 1 = (p - 2) + 1 by omega, Csum_peel0]
  have Hd0 : dchar p g 0 m = 1 := by rw [CLPrincipal.dchar0_val, if_neg Hm]
  rw [Hd0, one_mul]
  set T := Csum (fun a => dchar p g (a + 1) m * Phichi p g (a + 1) (sc sig)) (p - 2)
  have HT : ‖T‖ ≤ ((p - 2 : ℕ) : ℝ) * K := by
    refine Cmod_Csum_bound _ _ _ (fun a ha => ?_) HK
    rw [norm_mul]
    calc ‖dchar p g (a + 1) m‖ * ‖Phichi p g (a + 1) (sc sig)‖
        ≤ 1 * ‖Phichi p g (a + 1) (sc sig)‖ :=
          mul_le_mul_of_nonneg_right (CharModulus.Cmod_dchar_le _ _ _ _) (norm_nonneg _)
      _ ≤ K := by rw [one_mul]; exact HB _ ⟨Nat.succ_pos a, by omega⟩
  have HReT : -‖T‖ ≤ T.re := by
    have := Complex.abs_re_le_norm T
    linarith [neg_abs_le T.re]
  rw [Complex.add_re]
  linarith

/-! ## Beyond Rocq -/

include Hp in
/-- `Cinf σ` is the real part of the class value `CClassPartial.classVal`. -/
theorem Cinf_eq_classVal (sig : ℝ) : Cinf p g m sig = (classVal p g m (sc sig)).re := by
  have Hpos := INRp1_pos Hp
  rw [Cinf, Ftot, classVal, Csum_eq,
    show (((p - 1 : ℕ) : ℂ))⁻¹ = ((((p - 1 : ℕ) : ℝ))⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul, div_eq_inv_mul]

include Hp Hg Hord in
/-- `HasSum (Ares p m σ) (Cinf σ)` for real `σ > 1`. -/
theorem class_hasSum (sig : ℝ) (Hs : 1 < sig) :
    HasSum (CDirichletClass.Ares p m sig) (Cinf p g m sig) := by
  rw [Cinf_eq_classVal Hp]
  exact CClassPartial.class_hasSum Hp Hg Hord m sig Hs

include Hp Hg Hord in
/-- `Cinf σ = Σ' k, Ares p m σ k` for real `σ > 1`. -/
theorem Cinf_eq_tsum (sig : ℝ) (Hs : 1 < sig) :
    Cinf p g m sig = ∑' k, CDirichletClass.Ares p m sig k :=
  (class_hasSum Hp Hg Hord sig Hs).tsum_eq.symm

include Hp Hg Hord in
/-- **The class limit diverges**: for `p ∤ m`, `Cinf σ → +∞` as `σ → 1⁺`. -/
theorem Cinf_tendsto_atTop (hm : ¬ p ∣ m) :
    Tendsto (fun sig => Cinf p g m sig) (𝓝[>] 1) atTop := by
  refine (CClassPartial.classVal_re_tendsto_atTop Hp Hg Hord m hm).congr fun sig => ?_
  exact (Cinf_eq_classVal Hp sig).symm

include Hp Hg Hord Hm in
/-- `class_lower` with the hypothesis discharged by `CLPhiUniform.Phi_bounded_uniform`: there
are `K ≥ 0`, `δ > 0` with the bound for every real `σ ∈ (1, 1 + δ)`. -/
theorem class_lower_uniform : ∃ K del : ℝ, 0 ≤ K ∧ 0 < del ∧
    ∀ sig : ℝ, 1 < sig → sig < 1 + del →
      (Phichi p g 0 (sc sig)).re - ((p - 2 : ℕ) : ℝ) * K
        ≤ ((p - 1 : ℕ) : ℝ) * Cinf p g m sig := by
  obtain ⟨K, del, hd, H⟩ := CLPhiUniform.Phi_bounded_uniform Hp Hg Hord
  refine ⟨max K 0, del, le_max_right _ _, hd, fun sig hs hs2 => ?_⟩
  have Hs : 1 < (sc sig).re := by simpa [sc] using hs
  exact class_lower Hp Hm (max K 0) (le_max_right _ _) sig Hs fun A hA =>
    (H A hA sig (by simpa [CLPhiBounded.sc] using hs) hs2).trans (le_max_left _ _)

end CL

end TDLean.Spectral.CClassLimit
