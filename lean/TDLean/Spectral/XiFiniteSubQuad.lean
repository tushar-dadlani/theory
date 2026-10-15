/-
  TDLean.Spectral.XiFiniteSubQuad

  ORACLE: spectral-theory/XiFiniteSubQuad.v

  WHAT THE ROCQ FILE PROVES.
  * `Lgen Cc r = Lxi (4 (max r 0 + Cc))` (`XiLxiMajor.Lsh` with the shift `80` freed);
    `Lgen_monoR`, `Lgen_subquad` for `80 ≤ Cc`.
  * `Cmod_C1_is1`; `prodfac_lower`: `(‖z‖ − b)^{#l} ≤ ‖prodfac l z‖` when `‖w‖ ≤ b ≤ ‖z‖`
    on `l`.
  * `xi_finite_subquadlog`, in a section with `0 < R0` and `Hall : ∀ z, ξ z = 0 → ‖z‖ < R0`:
    `ξ = prodfac l · G` with `G` entire, continuous, zero-free, `‖w‖ ≤ R0` on `l`, and
    `COrderOne.SubQuadLog G`.
  All five results and the definition are ported with their names and statements.

  FINDING: VACUOUS, exactly as `XiFiniteFactor`. `Hall` is false for every `R0`
  (`XiFiniteFactor.not_Hall`: `ξ` has infinitely many zeros), and the conclusion of
  `xi_finite_subquadlog` is itself false (`not_xi_finite_subquadlog_conclusion`, from
  `XiFiniteFactor.xi_ne_poly_mul_zeroFree`). The proof of the Rocq theorem is nevertheless
  sound and its analytic content does not use `Hall`.

  HONEST VERSION (`cofactor_subQuadLog`): for ANY list `l` with `‖w‖ ≤ R0` on `l` and ANY
  entire `G` with `ξ = prodfac l · G` (no zero-freeness), `SubQuadLog G`, via the same proof
  (circle bound off the disc, `CCauchyEstimate.disk_value_bound`, `XiLnBound.XiM_ln_bound`).
  Non-vacuous: `l = []` gives `xi_subQuadLog` (`SubQuadLog ξ`). Nothing about where the
  zeros of `ξ` lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiFiniteFactor
import TDLean.Spectral.XiLxiMajor
import TDLean.Spectral.CCauchyEstimate

namespace TDLean.Spectral.XiFiniteSubQuad

open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiLnBound (Lxi)
open TDLean.Spectral.XiZeroCount (XiM)
open TDLean.Spectral.XiHgrow (M0)
open TDLean.Spectral.CPathIntegral (arc)
open TDLean.Spectral.RSubQuad (SubQuad MonoR SubQuad_le SubQuad_plus SubQuad_const
  SubQuad_scal SubQuad_rln2)

/-! ## A. `Lsh` with the shift freed -/

/-- ORACLE (definition): spectral-theory/XiFiniteSubQuad.v : Lgen. `Lxi (4 (max r 0 + Cc))`. -/
noncomputable def Lgen (Cc r : ℝ) : ℝ := Lxi (4 * (max r 0 + Cc))

/-- ORACLE: spectral-theory/XiFiniteSubQuad.v : Lgen_monoR. -/
theorem Lgen_monoR (Cc : ℝ) (HCc : 80 ≤ Cc) : MonoR (Lgen Cc) := by
  intro a b hab
  have hm : max a 0 ≤ max b 0 := max_le_max hab le_rfl
  have h0 : 0 ≤ max a 0 := le_max_right _ _
  exact XiLxiMajor.Lxi_mono _ _ (by linarith) (by linarith)

/-- ORACLE: spectral-theory/XiFiniteSubQuad.v : Lgen_subquad. `Lgen Cc` is eventually `≤ ε r²`
(the proof of `XiLxiMajor.Lsh_subquad` with `80` replaced by `Cc`). -/
theorem Lgen_subquad (Cc : ℝ) (HCc : 80 ≤ Cc) : SubQuad (Lgen Cc) := by
  refine SubQuad_le (Lgen Cc) (fun r => Real.log M0 + 40 * (r * (Real.log r) ^ 2))
    (SubQuad_plus _ _ (SubQuad_const _) (SubQuad_scal 40 _ (by norm_num) SubQuad_rln2))
    ⟨Cc, fun r hr => ?_⟩
  have hmax : max r 0 = r := max_eq_left (by linarith)
  unfold Lgen
  rw [hmax]
  have hlnr := XiLxiMajor.ln_ge1 r (by linarith)
  have HL := XiLxiMajor.Lxi_le (4 * (r + Cc)) (by linarith)
  have Hln8 : Real.log (4 * (r + Cc)) ≤ 2 * Real.log r :=
    (Real.log_le_log (by linarith) (by linarith : 4 * (r + Cc) ≤ 8 * r)).trans
      (XiLxiMajor.ln_scal_le 8 r (by norm_num) (by linarith))
  have Hln0 : 0 ≤ Real.log (4 * (r + Cc)) := Real.log_nonneg (by linarith)
  have Hpr : 4 * (r + Cc) * Real.log (4 * (r + Cc)) ≤ 8 * r * (2 * Real.log r) :=
    mul_le_mul (by linarith) Hln8 Hln0 (by linarith)
  have Hs1 : Real.log r ≤ r * (Real.log r) ^ 2 := by nlinarith
  have Hs2 : r * Real.log r ≤ r * (Real.log r) ^ 2 := by nlinarith
  linarith

/-! ## B. A finite product is large far from its zeros -/

/-- ORACLE: spectral-theory/XiFiniteSubQuad.v : Cmod_C1_is1. -/
theorem Cmod_C1_is1 : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/XiFiniteSubQuad.v : prodfac_lower.
`(‖z‖ − b)^{#l} ≤ ‖prodfac l z‖` when every `w ∈ l` has `‖w‖ ≤ b ≤ ‖z‖`. -/
theorem prodfac_lower (l : List ℂ) (b : ℝ) (z : ℂ) (_Hb0 : 0 ≤ b) (Hb : ∀ w ∈ l, ‖w‖ ≤ b)
    (Hbz : b ≤ ‖z‖) : (‖z‖ - b) ^ l.length ≤ ‖prodfac l z‖ := by
  induction l with
  | nil => simp [prodfac]
  | cons a l ih =>
    simp only [prodfac, norm_mul, List.length_cons, pow_succ]
    have hfac : ‖z‖ - b ≤ ‖z - a‖ := by
      have := norm_sub_norm_le z a
      linarith [Hb a (by simp)]
    have hrest := ih fun w hw => Hb w (by simp [hw])
    rw [mul_comm]
    exact mul_le_mul hfac hrest (pow_nonneg (by linarith) _) (norm_nonneg _)

/-! ## C. `SubQuadLog` for a polynomial cofactor (honest version) -/

/-- **Honest version.** For any list `l` with `‖w‖ ≤ R0` on `l` and any entire `G` with
`ξ = prodfac l · G`, `log ‖G z‖ ≤ log 4 + Lgen (R0 + 80) ‖z‖`; in particular
`SubQuadLog G`. No zero-freeness, no hypothesis on the zeros of `ξ`. -/
theorem cofactor_subQuadLog (l : List ℂ) (G : ℂ → ℂ) (R0 : ℝ) (HR0 : 0 ≤ R0)
    (hG : Differentiable ℂ G) (hid : ∀ z, XiC z = prodfac l z * G z)
    (hl : ∀ w ∈ l, ‖w‖ ≤ R0) : COrderOne.SubQuadLog G := by
  set Cc := R0 + 80
  have HCc : 80 ≤ Cc := by simp only [Cc]; linarith
  -- the circle bound
  have Hcirc : ∀ Rr, 4 * Cc ≤ Rr → ∀ u, ‖G (arc Rr u)‖ ≤ XiM Rr := by
    intro Rr HRr u
    have Harc : ‖arc Rr u‖ = Rr := XiZeroCount.norm_arc Rr u (by linarith)
    have Hprod : 1 ≤ ‖prodfac l (arc Rr u)‖ := by
      refine le_trans ?_ (prodfac_lower l R0 _ HR0 hl (by rw [Harc]; linarith))
      exact one_le_pow₀ (by rw [Harc]; linarith)
    have HX := XiZeroCount.XiC_circle_bound Rr (by linarith) u
    rw [hid, norm_mul] at HX
    nlinarith [norm_nonneg (G (arc Rr u))]
  refine ⟨fun t => Real.log 4 + Lgen Cc t, fun r1 r2 h => ?_, fun z => ?_, ?_⟩
  · have := Lgen_monoR Cc HCc r1 r2 h; linarith
  · set Rr := 4 * (‖z‖ + Cc)
    have Hz0 := norm_nonneg z
    have HRr4 : 4 * Cc ≤ Rr := by simp only [Rr]; linarith
    have Hval : ‖G z‖ ≤ 4 * XiM Rr :=
      CCauchyEstimate.disk_value_bound G Rr (XiM Rr) z (by linarith)
        ((ptcont_iff G).2 hG.continuous) (Hcirc Rr HRr4) (by simp only [Rr]; linarith)
        fun w _ => ⟨_, (hG w).hasDerivAt⟩
    have HXM : 0 < XiM Rr := XiLnBound.XiM_pos Rr (by linarith)
    have HL : Real.log (XiM Rr) ≤ Lxi Rr := XiLnBound.XiM_ln_bound Rr (by linarith)
    have HLg : Lgen Cc ‖z‖ = Lxi Rr := by
      simp only [Lgen, Rr, max_eq_left Hz0]
    change Real.log ‖G z‖ ≤ Real.log 4 + Lgen Cc ‖z‖
    rw [HLg]
    have hL0 : 0 ≤ Lxi Rr := XiLnBound.Lxi_nonneg Rr (by linarith)
    have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rcases eq_or_lt_of_le (norm_nonneg (G z)) with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · have := Real.log_le_log hpos Hval
      rw [Real.log_mul (by norm_num) HXM.ne'] at this
      linarith
  · intro ε hε
    obtain ⟨R1, hR1, h⟩ := SubQuad_plus (fun _ => Real.log 4) (Lgen Cc) (SubQuad_const _)
      (Lgen_subquad Cc HCc) ε hε
    exact ⟨R1, hR1, h⟩

/-- Non-vacuity of the honest version: `SubQuadLog ξ` (`l = []`). -/
theorem xi_subQuadLog : COrderOne.SubQuadLog XiC :=
  cofactor_subQuadLog [] XiC 0 le_rfl differentiable_XiC (fun z => by simp [prodfac])
    (by simp)

/-! ## D. The Rocq theorem (vacuous) -/

/-- ORACLE: spectral-theory/XiFiniteSubQuad.v : xi_finite_subquadlog.
IF every zero of `ξ` has `‖z‖ < R0` (`Hall`, false: `XiFiniteFactor.not_Hall`), then
`ξ = prodfac l · G` with `G` entire, continuous, zero-free, `‖w‖ ≤ R0` on `l`, and
`SubQuadLog G`. Vacuous; the honest content is `cofactor_subQuadLog`. -/
theorem xi_finite_subquadlog (R0 : ℝ) (HR0 : 0 < R0) (Hall : ∀ z, XiC z = 0 → ‖z‖ < R0) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧
      (∀ z, ∃ d, HasDerivAt G d z) ∧ ptcont G ∧ (∀ z, G z ≠ 0) ∧
      (∀ w ∈ l, ‖w‖ ≤ R0) ∧ COrderOne.SubQuadLog G := by
  obtain ⟨l, G, Hid, Hent, Hptc, Hfree, Hsm⟩ := XiFiniteFactor.xi_finite_factor R0 HR0 Hall
  have Hsm' : ∀ w ∈ l, ‖w‖ ≤ R0 := fun w hw => (Hsm w hw).le
  exact ⟨l, G, Hid, Hent, Hptc, Hfree, Hsm',
    cofactor_subQuadLog l G R0 HR0.le (fun z => (Hent z).choose_spec.differentiableAt) Hid
      Hsm'⟩

/-- **The conclusion of `xi_finite_subquadlog` is false** (for every `R0`): `ξ` is not a
polynomial times a zero-free entire function. -/
theorem not_xi_finite_subquadlog_conclusion (R0 : ℝ) :
    ¬ ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧
      (∀ z, ∃ d, HasDerivAt G d z) ∧ ptcont G ∧ (∀ z, G z ≠ 0) ∧
      (∀ w ∈ l, ‖w‖ ≤ R0) ∧ COrderOne.SubQuadLog G := by
  rintro ⟨l, G, Hid, Hent, -, Hfree, -, -⟩
  exact XiFiniteFactor.xi_ne_poly_mul_zeroFree l G
    (fun z => (Hent z).choose_spec.differentiableAt) Hfree Hid

/-- The hypothesis of `xi_finite_subquadlog` is never satisfied. -/
theorem xi_finite_subquadlog_vacuous (R0 : ℝ) : ¬ ∀ z, XiC z = 0 → ‖z‖ < R0 :=
  XiFiniteFactor.not_Hall R0

end TDLean.Spectral.XiFiniteSubQuad
