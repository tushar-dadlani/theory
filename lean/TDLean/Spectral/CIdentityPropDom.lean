/-
  TDLean.Spectral.CIdentityPropDom

  ORACLE: spectral-theory/CIdentityPropDom.v

  What the Rocq file proves. `CIdentityProp` (step B6 of the identity-theorem plan) with the
  derivative chain assumed only on a set `U`: `0 < R`, `U` convex (`HUconv`), closed under
  `(R+1)`-discs (`HUmargin : U z → ‖z' − z‖ < R + 1 → U z'`), `fseq (k+1) = (fseq k)'` on `U`
  (`Hchain_U`), each `fseq k` ε-δ continuous everywhere (`Fptc`) and bounded on every circle
  of radius `R` (`Hbd`). Then all derivatives vanishing at `p ∈ U` give
  * `identity_disk_at_D`: `fseq 0 (w + p) = 0` for `‖w‖ < R`;
  * `chain_vanishes_disk_D`, `propagate_step_D`: every `fseq k` vanishes on `‖z − p‖ < R`;
  * `seg_all_vanish_D`: all derivatives vanish at the points `p + (i/N)(w − p)`, `i ≤ N`;
  * `identity_propagate_D`: `fseq 0 w = 0` for every `w ∈ U`.

  Transcription. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `Cadd w p` is `w + p`,
  `Convex` is `CPrimConv.Convex` (= mathlib's `Convex ℝ`, `CPrimConv.Convex_iff`), `arc` is
  `CPathIntegral.arc`. Section hypotheses are explicit arguments.

  Findings. True as stated, but the domain restriction is illusory. `HUmargin` alone (with
  `R > −1`) makes `U` open and closed in `ℂ`, so `U = ∅` or `U = ℂ` (`U_empty_or_univ`). Every
  statement assumes some `U p`, so `U = ℂ` and `Hchain_U` is a global chain; each conclusion
  is then `CIdentityProp.chain_eq_zero` (`U_univ`, `chain_eq_zero_D`). `HUconv`, `Fptc`, `Hbd`
  are redundant. The file does not prove what its header says ("propagation across a convex
  domain"): no proper subdomain satisfies its hypotheses.

  Honest version (beyond Rocq). For an open preconnected `U ∋ p` and a chain on `U`, all
  `fseq k p = 0` give `fseq 0 = 0` on `U` (`chain_eqOn_zero`), via `fseq k = iteratedDeriv k
  (fseq 0)` on `U` (`fseq_eq_iteratedDeriv_on`) and
  `CIdentityProp.eqOn_zero_of_iteratedDeriv_eq_zero` (mathlib's identity theorem).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIdentityProp
import TDLean.Spectral.CIdentityZeroDom
import TDLean.Spectral.CPrimConv

namespace TDLean.Spectral.CIdentityPropDom

open Complex Metric Filter Topology Set TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral

/-! ## The margin hypothesis forces `U = ∅` or `U = ℂ` -/

/-- Finding: a set closed under `(R+1)`-discs (`R > −1`) is clopen, hence `∅` or `ℂ`. -/
theorem U_empty_or_univ {Rr : ℝ} {U : ℂ → Prop} (HR : -1 < Rr)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z') :
    {z | U z} = ∅ ∨ {z | U z} = univ := by
  have hr : 0 < Rr + 1 := by linarith
  apply isClopen_iff.1
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff]
    intro z hz
    refine ⟨Rr + 1, hr, fun z' hz' hU => hz ?_⟩
    have : ‖z - z'‖ < Rr + 1 := by
      rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hz'; exact hz'
    exact HUmargin z' z hU this
  · rw [isOpen_iff]
    intro z hz
    exact ⟨Rr + 1, hr, fun z' hz' => HUmargin z z' hz (by simpa [dist_eq_norm] using hz')⟩

/-- Finding: under `HUmargin`, one point of `U` makes `U` everything. -/
theorem U_univ {Rr : ℝ} {U : ℂ → Prop} (HR : 0 < Rr)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z') {p : ℂ} (Hp : U p) : ∀ z, U z := by
  rcases U_empty_or_univ (by linarith) HUmargin with h | h
  · exact absurd (show p ∈ {z | U z} from Hp) (by rw [h]; exact notMem_empty p)
  · intro z; exact (show z ∈ {z | U z} by rw [h]; trivial)

/-- Hence the whole chain vanishes identically (`CIdentityProp.chain_eq_zero`). -/
theorem chain_eq_zero_D {Rr : ℝ} {fseq : ℕ → ℂ → ℂ} {U : ℂ → Prop} (HR : 0 < Rr)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z')
    (Hchain_U : ∀ k z, U z → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    {p : ℂ} (Hp : U p) (Hvan : ∀ k, fseq k p = 0) : ∀ k, fseq k = 0 :=
  CIdentityProp.chain_eq_zero (fun k z => Hchain_U k z (U_univ HR HUmargin Hp z)) Hvan

section PropagateDom

variable (Rr : ℝ) (fseq : ℕ → ℂ → ℂ) (U : ℂ → Prop)

/-- ORACLE: spectral-theory/CIdentityPropDom.v : identity_disk_at_D.
All derivatives vanishing at `p ∈ U` give `fseq 0 (w + p) = 0` for `‖w‖ < R`. -/
theorem identity_disk_at_D (HR : 0 < Rr) (_HUconv : CPrimConv.Convex U)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z')
    (Hchain_U : ∀ k z, U z → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p : ℂ) (Hp : U p) (w : ℂ) (Hvan : ∀ k, fseq k p = 0) (_Hw : ‖w‖ < Rr) :
    fseq 0 (w + p) = 0 := by
  rw [chain_eq_zero_D HR HUmargin Hchain_U Hp Hvan 0]; rfl

/-- ORACLE: spectral-theory/CIdentityPropDom.v : chain_vanishes_disk_D.
All derivatives vanishing at `p ∈ U` give every `fseq k = 0` on `‖z − p‖ < R`. -/
theorem chain_vanishes_disk_D (HR : 0 < Rr) (_HUconv : CPrimConv.Convex U)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z')
    (Hchain_U : ∀ k z, U z → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p : ℂ) (Hp : U p) (Hvan : ∀ k, fseq k p = 0) :
    ∀ k z, ‖z - p‖ < Rr → fseq k z = 0 := by
  intro k z _; rw [chain_eq_zero_D HR HUmargin Hchain_U Hp Hvan k]; rfl

/-- ORACLE: spectral-theory/CIdentityPropDom.v : propagate_step_D.
All derivatives vanishing at `p ∈ U` and `‖q − p‖ < R` give all derivatives vanishing at `q`. -/
theorem propagate_step_D (HR : 0 < Rr) (HUconv : CPrimConv.Convex U)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z')
    (Hchain_U : ∀ k z, U z → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p q : ℂ) (Hp : U p) (Hvan : ∀ k, fseq k p = 0) (Hq : ‖q - p‖ < Rr) :
    ∀ k, fseq k q = 0 := fun k =>
  chain_vanishes_disk_D Rr fseq U HR HUconv HUmargin Hchain_U Fptc Hbd p Hp Hvan k q Hq

/-- ORACLE: spectral-theory/CIdentityPropDom.v : seg_all_vanish_D.
All derivatives vanish at each of the points `p + (i/N)(w − p)`, `i ≤ N`. -/
theorem seg_all_vanish_D (HR : 0 < Rr) (_HUconv : CPrimConv.Convex U)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z')
    (Hchain_U : ∀ k z, U z → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p w : ℂ) (N : ℕ) (_HN : 0 < N) (HUp : U p) (_HUw : U w) (Hvan : ∀ k, fseq k p = 0)
    (_Hstep : ‖w - p‖ / N < Rr) (i : ℕ) (_Hi : i ≤ N) :
    ∀ k, fseq k (p + ((i * (N : ℝ)⁻¹ : ℝ) : ℂ) * (w - p)) = 0 := by
  intro k; rw [chain_eq_zero_D HR HUmargin Hchain_U HUp Hvan k]; rfl

/-- ORACLE: spectral-theory/CIdentityPropDom.v : identity_propagate_D.
All derivatives vanishing at `p ∈ U` give `fseq 0 w = 0` for every `w ∈ U`. -/
theorem identity_propagate_D (HR : 0 < Rr) (_HUconv : CPrimConv.Convex U)
    (HUmargin : ∀ z z', U z → ‖z' - z‖ < Rr + 1 → U z')
    (Hchain_U : ∀ k z, U z → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p w : ℂ) (HUp : U p) (_HUw : U w) (Hvan : ∀ k, fseq k p = 0) : fseq 0 w = 0 := by
  rw [chain_eq_zero_D HR HUmargin Hchain_U HUp Hvan 0]; rfl

end PropagateDom

/-! ## Beyond Rocq: propagation across a genuine domain -/

/-- On an open `U`, a chain `fseq (k+1) = (fseq k)'` is the derivative tower of `fseq 0`. -/
theorem fseq_eq_iteratedDeriv_on {fseq : ℕ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (Hchain : ∀ k z, z ∈ U → HasDerivAt (fseq k) (fseq (k + 1) z) z) (k : ℕ) :
    ∀ z ∈ U, iteratedDeriv k (fseq 0) z = fseq k z := by
  induction k with
  | zero => intro z _; rw [iteratedDeriv_zero]
  | succ k ih =>
    intro z hz
    have hev : iteratedDeriv k (fseq 0) =ᶠ[𝓝 z] fseq k :=
      Filter.eventually_of_mem (hU.mem_nhds hz) ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (Hchain k z hz).deriv

/-- **Honest `identity_propagate_D`**: a derivative chain on an open preconnected `U`, all of
whose members vanish at `p ∈ U`, has `fseq 0 = 0` on `U` (no convexity, margin, `R`,
continuity or bound). -/
theorem chain_eqOn_zero {fseq : ℕ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (Hchain : ∀ k z, z ∈ U → HasDerivAt (fseq k) (fseq (k + 1) z) z) {p : ℂ} (hp : p ∈ U)
    (Hvan : ∀ k, fseq k p = 0) : Set.EqOn (fseq 0) 0 U := by
  have hd : DifferentiableOn ℂ (fseq 0) U := fun z hz =>
    (Hchain 0 z hz).differentiableAt.differentiableWithinAt
  refine CIdentityProp.eqOn_zero_of_iteratedDeriv_eq_zero hU hc hd hp fun k => ?_
  rw [fseq_eq_iteratedDeriv_on hU Hchain k p hp, Hvan]

end TDLean.Spectral.CIdentityPropDom
