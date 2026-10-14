/-
  TDLean.Spectral.CZetaRegular

  ORACLE: spectral-theory/CZetaRegular.v

  WHAT IS PROVED. All Rocq results. With
  `bterm s n = (s-1)(n+1)^{-s} + (n+2)^{1-s} - (n+1)^{1-s}` (Rocq `Cpw`):
  the derivatives of `w ↦ c^{-w}` and `w ↦ c^{1-w}` for `c > 0` (`cpw_neg_holo`,
  `cpw_1minus_holo`); `0 < n + 1` (`INR_S_pos`); every `bterm · n` is entire
  (`bterm_holo`); `bterm s n = (s-1) gtermC s n` for `s ≠ 1` (`bterm_eq`); `c^0 = 1`
  (`Cpw_C0`); `bterm 1 n = 0` (`bterm_at1`); `Cseries_cv` is extensional
  (`Cseries_cv_ext`); decidable equality on `ℂ` (`Ceq_dec`, classical); `∑ bterm s n`
  converges for `Re s > 0` (`bterm_cv`); its sum `Bsum`, `Bfn = 1 + Bsum` and
  `Bsum_series`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Cpw c w = (c : ℂ)^w` for `c > 0`; `Cseries_cv`
  as in `CSeries`. The regular part is named with the repository's ζ:
  * `bterm s n = (s - 1) · TDLean.Zeta.zetaDiff s n` for **every** `s` (`bterm_eq_zetaDiff`;
    at `s = 1` both sides vanish);
  * hence `Bsum s = (s - 1) · TDLean.Zeta.zetaDiffSum s` on `Re s > 0` (`Bsum_eq`), and
    `Bfn s = (s - 1) · TDLean.Zeta.zetaCont s` for `s ≠ 1` (`Bfn_eq`), `Bfn 1 = 1`
    (`Bfn_at1`);
  * `Bfn` (as `Breg`) is holomorphic on `Re s > 0`, **including `s = 1`** (`differentiableAt_Breg`,
    from `TDLean.Zeta.differentiableAt_zetaDiffSum`) — the Rocq file defers this to
    `CZetaRegular2`; here it is immediate. Consequently `(s - 1) ζ(s) → 1` as `s → 1`
    (`tendsto_sub_one_mul_zetaCont`).

  FINDINGS. All true as stated. Rocq's `Bsum s Hs` is the `proj1_sig` of a
  convergence witness; here it is the `tsum`, equal to Rocq's limit by
  `Bsum_series` (partial-sum limits are unique). `Cpw_C0` holds for every real base.
  Axioms: the standard three.
-/
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CPower
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CSeriesLin

namespace TDLean.Spectral.CZetaRegular

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CZetaTerm
  TDLean.Spectral.CSeries

/-- ORACLE: spectral-theory/CZetaRegular.v : cpw_neg_holo. -/
theorem cpw_neg_holo (c : ℝ) (hc : 0 < c) (s : ℂ) :
    HasDerivAt (fun w => Cpw c (-w)) (-1 * ((Real.log c : ℂ) * Cpw c (-s))) s := by
  have := (CPower.Cpw_deriv c (-s) hc).comp s (hasDerivAt_id s).neg
  simpa [Function.comp_def, mul_comm] using this

/-- ORACLE: spectral-theory/CZetaRegular.v : cpw_1minus_holo. -/
theorem cpw_1minus_holo (c : ℝ) (hc : 0 < c) (s : ℂ) :
    HasDerivAt (fun w => Cpw c (1 - w)) (-1 * ((Real.log c : ℂ) * Cpw c (1 - s))) s := by
  have := (CPower.Cpw_deriv c (1 - s) hc).comp s ((hasDerivAt_id s).const_sub 1)
  simpa [Function.comp_def, mul_comm] using this

/-- ORACLE: spectral-theory/CZetaRegular.v : bterm.
    `(s-1)(n+1)^{-s} + ((n+2)^{1-s} - (n+1)^{1-s})`. -/
noncomputable def bterm (s : ℂ) (n : ℕ) : ℂ :=
  (s - 1) * Cpw ((n : ℝ) + 1) (-s) + (Cpw ((n : ℝ) + 2) (1 - s) - Cpw ((n : ℝ) + 1) (1 - s))

/-- ORACLE: spectral-theory/CZetaRegular.v : INR_S_pos. -/
theorem INR_S_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

/-- ORACLE: spectral-theory/CZetaRegular.v : bterm_holo. Every term is entire. -/
theorem bterm_holo (n : ℕ) (s : ℂ) : ∃ d, HasDerivAt (fun w => bterm w n) d s := by
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact ⟨_, (((hasDerivAt_id s).sub_const 1).mul (cpw_neg_holo _ (INR_S_pos n) s)).add
    ((cpw_1minus_holo _ h2 s).sub (cpw_1minus_holo _ (INR_S_pos n) s))⟩

/-- ORACLE: spectral-theory/CZetaRegular.v : bterm_eq. -/
theorem bterm_eq (s : ℂ) (n : ℕ) (h1 : 1 - s ≠ 0) : bterm s n = (s - 1) * gtermC s n := by
  unfold bterm gtermC gC GC
  field_simp
  ring

/-- ORACLE: spectral-theory/CZetaRegular.v : Cpw_C0. (Every real base.) -/
theorem Cpw_C0 (c : ℝ) : Cpw c 0 = 1 := by simp [Cpw, Cexpf_eq]

/-- ORACLE: spectral-theory/CZetaRegular.v : bterm_at1. -/
theorem bterm_at1 (n : ℕ) : bterm 1 n = 0 := by simp [bterm, Cpw_C0]

/-- `bterm s n = (s - 1) · zetaDiff s n` for every `s` (the repository's ζ term). -/
theorem bterm_eq_zetaDiff (s : ℂ) (n : ℕ) : bterm s n = (s - 1) * TDLean.Zeta.zetaDiff s n := by
  rcases eq_or_ne s 1 with rfl | hs
  · simp [bterm_at1]
  · rw [bterm_eq s n (sub_ne_zero.2 (Ne.symm hs)), gtermC_eq_zetaDiff s hs]

/-- ORACLE: spectral-theory/CZetaRegular.v : Cseries_cv_ext. -/
theorem Cseries_cv_ext (a b : ℕ → ℂ) (S : ℂ) (hab : ∀ n, a n = b n) (ha : Cseries_cv a S) :
    Cseries_cv b S := by
  rwa [show b = a from funext fun n => (hab n).symm]

/-- ORACLE: spectral-theory/CZetaRegular.v : Ceq_dec. (Classical decidability on `ℂ`.) -/
noncomputable def Ceq_dec (a b : ℂ) : Decidable (a = b) := Classical.dec _

/-- `bterm s` sums to `(s - 1) · zetaDiffSum s` on `Re s > 0`. -/
theorem bterm_hasSum (s : ℂ) (hs : 0 < s.re) :
    HasSum (bterm s) ((s - 1) * TDLean.Zeta.zetaDiffSum s) := by
  rw [show bterm s = fun n => (s - 1) * TDLean.Zeta.zetaDiff s n from
    funext (bterm_eq_zetaDiff s)]
  exact (TDLean.Zeta.summable_zetaDiff hs).hasSum.mul_left (s - 1)

/-- ORACLE: spectral-theory/CZetaRegular.v : bterm_cv. -/
theorem bterm_cv (s : ℂ) (hs : 0 < s.re) : ∃ B, Cseries_cv (bterm s) B :=
  ⟨_, Cseries_cv_of_hasSum (bterm_hasSum s hs)⟩

/-- ORACLE: spectral-theory/CZetaRegular.v : Bsum. (The sum; Rocq takes `Re s > 0`.) -/
noncomputable def Bsum (s : ℂ) (_hs : 0 < s.re) : ℂ := ∑' n, bterm s n

/-- ORACLE: spectral-theory/CZetaRegular.v : Bfn. `1 + Bsum`. -/
noncomputable def Bfn (s : ℂ) (hs : 0 < s.re) : ℂ := 1 + Bsum s hs

/-- `Bsum s = (s - 1) · zetaDiffSum s`. -/
theorem Bsum_eq (s : ℂ) (hs : 0 < s.re) : Bsum s hs = (s - 1) * TDLean.Zeta.zetaDiffSum s :=
  (bterm_hasSum s hs).tsum_eq

/-- ORACLE: spectral-theory/CZetaRegular.v : Bsum_series. -/
theorem Bsum_series (s : ℂ) (hs : 0 < s.re) : Cseries_cv (bterm s) (Bsum s hs) := by
  rw [Bsum_eq]; exact Cseries_cv_of_hasSum (bterm_hasSum s hs)

/-- `Bfn s = (s - 1) ζ(s)` off the pole, with ζ the repository's `zetaCont`. -/
theorem Bfn_eq (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Bfn s hs = (s - 1) * TDLean.Zeta.zetaCont s := by
  have : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [Bfn, Bsum_eq, TDLean.Zeta.zetaCont]; field_simp

/-- `Bfn 1 = 1`. -/
theorem Bfn_at1 (h : 0 < (1 : ℂ).re) : Bfn 1 h = 1 := by
  rw [Bfn, Bsum_eq]; simp

/-- The regular function `s ↦ 1 + (s - 1) zetaDiffSum s` (= `Bfn` on `Re s > 0`). -/
noncomputable def Breg (s : ℂ) : ℂ := 1 + (s - 1) * TDLean.Zeta.zetaDiffSum s

theorem Bfn_eq_Breg (s : ℂ) (hs : 0 < s.re) : Bfn s hs = Breg s := by rw [Bfn, Bsum_eq, Breg]

/-- `Bfn` is holomorphic on `Re s > 0`, **including `s = 1`**. -/
theorem differentiableAt_Breg {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Breg s :=
  (differentiableAt_const _).add
    ((differentiableAt_id.sub (differentiableAt_const _)).mul
      (TDLean.Zeta.differentiableAt_zetaDiffSum hs))

/-- `(s - 1) ζ(s) → 1` as `s → 1`, `s ≠ 1` (the residue of the repository's ζ is `1`). -/
theorem tendsto_sub_one_mul_zetaCont :
    Tendsto (fun s => (s - 1) * TDLean.Zeta.zetaCont s) (𝓝[≠] 1) (𝓝 1) := by
  have hc : Tendsto Breg (𝓝[≠] 1) (𝓝 (Breg 1)) :=
    (differentiableAt_Breg (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [show Breg 1 = 1 by simp [Breg]] at hc
  refine hc.congr' ?_
  have hre : ∀ᶠ s in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    nhdsWithin_le_nhds ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp))
  filter_upwards [hre, self_mem_nhdsWithin] with s hs hs1
  rw [← Bfn_eq_Breg s hs, Bfn_eq s hs hs1]

end TDLean.Spectral.CZetaRegular
