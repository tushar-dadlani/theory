/-
  TDLean.Spectral.PNTUnconditional

  ORACLE: spectral-theory/PNTUnconditional.v

  WHAT THE ROCQ FILE PROVES. One theorem, and despite the file name it is CONDITIONAL:
  * `pnt_of_self_improve`: `(∀ L, is_limsup Vrem L → 0 < L → False) →
    π(N)/(N/ln N) → 1`, with `Vrem n = |ψ(n) − n|/n`. Proof: `limsup Vrem` exists
    (`0 ≤ Vrem ≤ Kup − 1`), is `≥ 0`, the hypothesis excludes `> 0`, so it is `0`; then
    `PsiAsymp.Vrem_cv0`, `psi_asymp_cv` and `PNTConditional.pi_asymp_of_psi`.
  Ported with the same statement (`Un_cv` read as `Tendsto`, `CoqReals.Un_cv_iff`, exact;
  `pnt_of_self_improve_coq` is the literal form).

  FINDINGS. The theorem is true and NOT vacuous: its hypothesis ("the single research lemma
  `self_improve`", `SelbergSelfImprove.v`, which Rocq does not prove) is TRUE
  (`self_improve_hyp`, from `limsup Vrem = 0`, i.e. the repository's PNT). But it is no
  reduction of PNT to something weaker: the hypothesis is EQUIVALENT to `ψ(N)/N → 1`
  (`self_improve_hyp_iff_psi`), so the file restates PNT in `limsup` form. Unlike
  `PsiAsymp`'s `avg_below` hypothesis (false) this one is consistent. The name
  "Unconditional" is inherited: the Rocq file proves PNT only modulo that hypothesis.

  THE CONCLUSION IS A THEOREM HERE. `pnt`: `π(N)/(N/ln N) → 1` with no hypothesis, by the
  file's own route fed `self_improve_hyp`; `pnt_PNT` is the same limit for the repository's
  `TDLean.PNT.piCount`, read off directly from `TDLean.PNT.tendsto_piCount`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PsiAsymp
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.RealMobius

namespace TDLean.Spectral.PNTUnconditional

open Filter Topology
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg)
open TDLean.Spectral.LimSup (is_limsup limsup_exists is_limsup_nonneg is_limsup_unique)
open TDLean.Spectral.PrimePowerReindex (pi_count pi_count_eq_piCount)

/-- ORACLE: spectral-theory/PNTUnconditional.v : pnt_of_self_improve.
If no `L > 0` is `limsup Vrem`, then `π(N)/(N/ln N) → 1`. The hypothesis is true
(`self_improve_hyp`) and equivalent to `ψ(N)/N → 1` (`self_improve_hyp_iff_psi`). -/
theorem pnt_of_self_improve (Hself : ∀ L, is_limsup Vrem L → 0 < L → False) :
    Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) := by
  have Hlb : ∃ m, ∀ n, m ≤ Vrem n := ⟨0, Vrem_nonneg⟩
  have Hub : ∃ M, ∀ n, Vrem n ≤ M := ⟨Kup - 1, PsiAsymp.Vrem_bound_all⟩
  obtain ⟨L, HL⟩ := limsup_exists Vrem Hlb Hub
  have HL0 : 0 ≤ L := is_limsup_nonneg Vrem L HL Vrem_nonneg
  have Heq : L = 0 := by
    rcases HL0.lt_or_eq with Hpos | Heq0
    · exact (Hself L HL Hpos).elim
    · exact Heq0.symm
  subst Heq
  exact PNTConditional.pi_asymp_of_psi (PsiAsymp.psi_asymp_cv (PsiAsymp.Vrem_cv0 HL))

/-- `pnt_of_self_improve` with Rocq's literal `Un_cv`. -/
theorem pnt_of_self_improve_coq (Hself : ∀ L, is_limsup Vrem L → 0 < L → False) :
    CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (pnt_of_self_improve Hself)

/-! ## The hypothesis is true, and it is PNT itself -/

/-- **Finding.** The self-improvement hypothesis holds: `limsup Vrem = 0` (the repository's
PNT, `PsiAsymp.Vrem_is_limsup_zero`), so no `L > 0` is a `limsup`. -/
theorem self_improve_hyp : ∀ L, is_limsup Vrem L → 0 < L → False := fun L HL hL => by
  have := is_limsup_unique Vrem L 0 HL PsiAsymp.Vrem_is_limsup_zero
  linarith

/-- **Finding.** The hypothesis is equivalent to `ψ(N)/N → 1`: `pnt_of_self_improve` restates
PNT, it does not reduce it to a weaker lemma. -/
theorem self_improve_hyp_iff_psi :
    (∀ L, is_limsup Vrem L → 0 < L → False) ↔
      Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1) := by
  constructor
  · intro Hself
    have Hlb : ∃ m, ∀ n, m ≤ Vrem n := ⟨0, Vrem_nonneg⟩
    have Hub : ∃ M, ∀ n, Vrem n ≤ M := ⟨Kup - 1, PsiAsymp.Vrem_bound_all⟩
    obtain ⟨L, HL⟩ := limsup_exists Vrem Hlb Hub
    have HL0 : 0 ≤ L := is_limsup_nonneg Vrem L HL Vrem_nonneg
    have Heq : L = 0 := by
      rcases HL0.lt_or_eq with Hpos | Heq0
      · exact (Hself L HL Hpos).elim
      · exact Heq0.symm
    subst Heq
    exact PsiAsymp.psi_asymp_cv (PsiAsymp.Vrem_cv0 HL)
  · intro Hpsi L HL hL
    have H0 : is_limsup Vrem 0 :=
      PsiAsymp.Vrem_cv0_iff.2 (PsiAsymp.psi_asymp_iff.2 Hpsi)
    have := is_limsup_unique Vrem L 0 HL H0
    linarith

/-- **The prime number theorem** `π(N)/(N/ln N) → 1`, no hypothesis: the file's route fed
the true `self_improve_hyp`. -/
theorem pnt : Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  pnt_of_self_improve self_improve_hyp

/-- `pnt` with Rocq's literal `Un_cv`. -/
theorem pnt_coq : CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  pnt_of_self_improve_coq self_improve_hyp

/-- The same limit for the repository's `TDLean.PNT.piCount`, directly from
`TDLean.PNT.tendsto_piCount` (`π(x) log x / x → 1`) along the integers. -/
theorem pnt_PNT :
    Tendsto (fun N : ℕ => TDLean.PNT.piCount N / (N / Real.log N)) atTop (𝓝 1) := by
  refine (TDLean.PNT.tendsto_piCount.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
  simp only [Function.comp, div_div_eq_mul_div]

/-- The Rocq conclusion and the repository's PNT are the same sequence. -/
theorem pnt_eq_PNT :
    (fun N : ℕ => pi_count N / (N / Real.log N)) =
      fun N : ℕ => TDLean.PNT.piCount N / (N / Real.log N) := by
  funext N; rw [pi_count_eq_piCount]

end TDLean.Spectral.PNTUnconditional
