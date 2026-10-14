/-
  TDLean.Spectral.ZetaFn

  ORACLE: spectral-theory/ZetaFn.v

  WHAT IS PROVED. Rocq's `CZeta.zetaC s H0 H1` carries the domain proofs `H0 : 0 < Re s`,
  `H1 : 1 − s ≠ 0`. The file packages it as a total function `zF : ℂ → ℂ`, equal to `zetaC`
  on `inDom = {Re s > 0, s ≠ 1}` and `0` elsewhere, shows the value of `zetaC` does not depend
  on the proofs (`zetaC_irrel`), that `zF` agrees with `zetaC` on the domain (`zF_eq`), and
  that `zF` is complex-differentiable at every point of the domain (`zF_holo`,
  `zF_holomorphic`). Plus the classical decision of equality in `ℂ` (`Ceq_dec2`). All 5 Rocq
  results and the definitions `inDom`, `zF` are ported.

  TRANSCRIPTION. `C` is `ℂ`, `Cminus C1 s ≠ C0` is `1 − s ≠ 0`, `Re` is `.re`; `is_Cderiv` and
  `HolomorphicOn` are wave 1's `Holomorphic.is_Cderiv`, `Holomorphic.HolomorphicOn`. The
  `match` on `Rlt_dec`/`Ceq_dec2` is a `dite` on classical decidability.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `zF s = TDLean.Zeta.zetaCont s` on the domain (`zF_eq_zetaCont`, through wave 8's
    `CZeta.zetaC_eq_zetaCont`); `zF = indicator inDomSet zetaCont` (`zF_eq_indicator`).
  * `zF_holo` is `HasDerivAt zF (deriv zetaCont z) z` (`zF_hasDerivAt`), from the repository's
    `differentiableAt_zetaCont`, because `zF` and `zetaCont` agree on the open set `inDomSet`.
  * `zF_holomorphic` is `DifferentiableOn ℂ zF inDomSet` (`zF_differentiableOn`, via
    `Holomorphic.HolomorphicOn_iff_differentiableOn`; `inDomSet` is open, `isOpen_inDomSet`).

  FINDINGS. All true as stated. `zetaC_irrel` is immediate in Lean (proof irrelevance is
  definitional), so it is `rfl`; Rocq needs limit uniqueness. `zF` is not ζ off the domain:
  `zF 1 = 0` while the repository's `zetaCont 1 = 1/0 + zetaDiffSum 1 = γ` by Lean's `1/0 = 0`
  (`zF_one`), and `zF = 0` on `Re s ≤ 0`; `zF` is discontinuous at `1` (`zF_not_continuousAt_one`,
  from the pole). Nothing about zeros. Rocq axioms: closed; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaHolo
import TDLean.Spectral.CZetaRegular
import TDLean.Spectral.CZetaRegular3
import TDLean.Spectral.Holomorphic

namespace TDLean.Spectral.ZetaFn

open Complex Filter Topology Set TDLean.Spectral.CZeta TDLean.Spectral.Holomorphic

/-- ORACLE: spectral-theory/ZetaFn.v : Ceq_dec2.
Equality in `ℂ` is (classically) decidable. -/
noncomputable def Ceq_dec2 (a b : ℂ) : Decidable (a = b) := Classical.dec _

/-- ORACLE: spectral-theory/ZetaFn.v : inDom. `0 < Re s` and `1 − s ≠ 0`. -/
def inDom (s : ℂ) : Prop := 0 < s.re ∧ 1 - s ≠ 0

/-- ORACLE: spectral-theory/ZetaFn.v : zF.
`zetaC` on the domain, `0` elsewhere. -/
noncomputable def zF (s : ℂ) : ℂ :=
  open Classical in
  if h0 : 0 < s.re then (if h1 : 1 - s = 0 then 0 else zetaC s h0 h1) else 0

/-- ORACLE: spectral-theory/ZetaFn.v : zetaC_irrel.
The value of `zetaC` does not depend on the domain proofs (definitional in Lean). -/
theorem zetaC_irrel (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H0' : 0 < s.re)
    (H1' : 1 - s ≠ 0) : zetaC s H0 H1 = zetaC s H0' H1' := rfl

/-- ORACLE: spectral-theory/ZetaFn.v : zF_eq. -/
theorem zF_eq (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : zF s = zetaC s H0 H1 := by
  simp only [zF, dif_pos H0, dif_neg H1]

/-! ## The repository's ζ -/

/-- The domain as a set: `{s | Re s > 0} \ {1}`. -/
def inDomSet : Set ℂ := {s | inDom s}

theorem inDom_iff (s : ℂ) : inDom s ↔ 0 < s.re ∧ s ≠ 1 :=
  and_congr_right fun _ => not_congr (sub_eq_zero.trans eq_comm)

theorem isOpen_inDomSet : IsOpen inDomSet := by
  have : inDomSet = {s : ℂ | 0 < s.re} ∩ {1}ᶜ := by
    ext s; simp [inDomSet, inDom_iff]
  rw [this]
  exact (continuous_re.isOpen_preimage _ isOpen_Ioi).inter isOpen_compl_singleton

/-- On the domain, `zF` is the repository's ζ, `TDLean.Zeta.zetaCont`. -/
theorem zF_eq_zetaCont {s : ℂ} (hs : inDom s) : zF s = TDLean.Zeta.zetaCont s := by
  rw [zF_eq s hs.1 hs.2, zetaC_eq_zetaCont]

/-- `zF` is `zetaCont` restricted (by `0`) to the domain. -/
theorem zF_eq_indicator : zF = inDomSet.indicator TDLean.Zeta.zetaCont := by
  funext s
  by_cases hs : inDom s
  · rw [indicator_of_mem (show s ∈ inDomSet from hs), zF_eq_zetaCont hs]
  · rw [indicator_of_notMem (show s ∉ inDomSet from hs)]
    simp only [zF]
    split_ifs with h0 h1
    · rfl
    · exact absurd ⟨h0, h1⟩ hs
    · rfl

/-- `zF` has derivative `ζ'(z)` at every `z` of the domain. -/
theorem zF_hasDerivAt {z : ℂ} (hz : inDom z) :
    HasDerivAt zF (deriv TDLean.Zeta.zetaCont z) z := by
  have hd : DifferentiableAt ℂ TDLean.Zeta.zetaCont z :=
    zetaC_differentiableAt z hz.1 hz.2
  refine hd.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_inDomSet.mem_nhds (show z ∈ inDomSet from hz)] with s hs
  exact zF_eq_zetaCont hs

/-- ORACLE: spectral-theory/ZetaFn.v : zF_holo.
`zF` is complex-differentiable (Rocq's ε–δ `is_Cderiv`) at every point of the domain. -/
theorem zF_holo (z : ℂ) (hz : inDom z) : ∃ d, is_Cderiv zF z d :=
  ⟨_, (is_Cderiv_iff_hasDerivAt _ _ _).2 (zF_hasDerivAt hz)⟩

/-- ORACLE: spectral-theory/ZetaFn.v : zF_holomorphic. -/
theorem zF_holomorphic : HolomorphicOn zF inDom := zF_holo

/-- `zF_holomorphic` in mathlib's form. -/
theorem zF_differentiableOn : DifferentiableOn ℂ zF inDomSet :=
  (HolomorphicOn_iff_differentiableOn zF isOpen_inDomSet).1 zF_holomorphic

/-! ## Off the domain `zF` is not ζ -/

/-- `zF 1 = 0`, while the repository's `zetaCont 1 = γ` (Lean's `1/0 = 0` convention). -/
theorem zF_one : zF 1 = 0 ∧ TDLean.Zeta.zetaCont 1 = Real.eulerMascheroniConstant := by
  refine ⟨by simp [zF], ?_⟩
  rw [TDLean.Zeta.zetaCont, sub_self, div_zero, zero_add,
    CZetaRegular3.zetaDiffSum_one_eq_eulerMascheroni]

/-- `zF` is discontinuous at the pole `s = 1`: `(s − 1)·zF(s) → 1` on the punctured
neighbourhood, which a function continuous at `1` cannot do. -/
theorem zF_not_continuousAt_one : ¬ ContinuousAt zF 1 := by
  intro hc
  have hlim : Tendsto (fun s => (s - 1) * zF s) (𝓝[≠] 1) (𝓝 ((1 - 1) * zF 1)) :=
    (((continuous_id.sub continuous_const).continuousAt).mul hc).tendsto.mono_left
      nhdsWithin_le_nhds
  have hre : ∀ᶠ s in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    nhdsWithin_le_nhds ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp))
  have h1 : Tendsto (fun s => (s - 1) * zF s) (𝓝[≠] 1) (𝓝 1) := by
    refine CZetaRegular.tendsto_sub_one_mul_zetaCont.congr' ?_
    filter_upwards [hre, self_mem_nhdsWithin] with s hs hs1
    rw [zF_eq_zetaCont ((inDom_iff s).2 ⟨hs, hs1⟩)]
  have := tendsto_nhds_unique hlim h1
  simp at this

end TDLean.Spectral.ZetaFn
