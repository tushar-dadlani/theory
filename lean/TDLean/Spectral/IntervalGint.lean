/-
  TDLean.Spectral.IntervalGint

  ORACLE: spectral-theory/IntervalGint.v

  WHAT IS PROVED. A guarded interval evaluation of the integrand
  `gint t x = ψ(eˣ) e^{x/4} cos(tx/2)` (`IntegrandLip.gint`, `ψ = RiemannPsi.Psi`) at rational
  `t, x`: `Igint … tq xq = some i → Icontains i (gint tq xq)` for `0 ≤ xq` (`Igint_sound`).
  The pieces: `Ipi` encloses `π` (`Ipi_sound`, from `CertifiedPi`); the guards `inrange`,
  `inrangec` are boolean range checks on `q / 2^m`; the guarded `Iexp_ptc`, `Iexp_itvc`,
  `Icos_ptc` return `none` when the check fails and are then sound unconditionally
  (`Iexp_ptc_sound`, `Iexp_itvc_sound`, `Icos_ptc_sound`); `IPsi_x` encloses `ψ(eˣ)` through
  `PsiXSpace.Psi_simple` (`IPsi_x_sound`). All 11 Rocq results and the 8 definitions are
  ported with their names.

  TRANSCRIPTION. Rocq's `Q` is Lean's `ℚ` and `Q2R` the cast `ℚ → ℝ` (as in `IntervalArith`);
  `z # 1` is `(z : ℚ)`; `Qle_bool a b` is `decide (a ≤ b)`; `option` is `Option`; `PI` is
  `Real.pi`.

  BEYOND ROCQ.
  * `Icos_ptc_some`, `Icos_ptc_sound'`: the cosine guard is not needed for soundness
    (`IntervalCos.Icos_pt_sound'` is unconditional), only the exponential guard's upper half.
  * `Igint_eval`, `gint_enclosure`: the evaluator runs in the kernel (`decide +kernel`, no
    `native_decide`): `gint 14 (1/2) ∈ [−0.0060, −0.0059]`, a theorem about `Real.exp`,
    `Real.cos` and Jacobi's `θ`.

  FINDINGS. True as stated, none vacuous. As the Rocq header says, soundness is unconditional
  on the computed intervals; `0 ≤ x` is used only to place `eˣ ≥ 1` in `Psi_simple`'s range.
  The cosine guard `|q/2^m| ≤ 1.57` and the lower half `−1 ≤ q/2^m` of `inrange` are
  redundant for soundness (they mirror hypotheses of the Rocq soundness lemmas that the Lean
  ports showed unnecessary). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.IntervalCos
import TDLean.Spectral.IntervalLn
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.PsiXSpace
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.IntegrandLip

namespace TDLean.Spectral.IntervalGint

open Real TDLean.Spectral.IntervalArith TDLean.Spectral.IntervalArithFun
  TDLean.Spectral.IntervalCos TDLean.Spectral.IntervalLn
open TDLean.Spectral.RiemannPsi (Psi)
open TDLean.Spectral.IntegrandLip (gint Qe Ct)
open TDLean.Spectral.PsiXDeriv (GPsi)

/-! ## A. small `ℚ → ℝ` facts -/

/-- ORACLE: spectral-theory/IntervalGint.v : Q2R_lit. -/
theorem Q2R_lit (z : ℤ) : (((z : ℚ)) : ℝ) = (z : ℝ) := Rat.cast_intCast z

/-- ORACLE: spectral-theory/IntervalGint.v : Qle_R. -/
theorem Qle_R (a b : ℚ) (H : decide (a ≤ b) = true) : (a : ℝ) ≤ (b : ℝ) := by
  exact_mod_cast of_decide_eq_true H

/-- ORACLE: spectral-theory/IntervalGint.v : Q2R_half_scale. -/
theorem Q2R_half_scale (m : ℕ) (q : ℚ) :
    (((q / Qp2 m : ℚ)) : ℝ) = (q : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
  rw [Rat.cast_div, Q2R_Qp2]

/-! ## B. `π` as an interval -/

/-- ORACLE (definition): spectral-theory/IntervalGint.v : Ipi. `[3.1415926533, 3.1415926546]`. -/
def Ipi : Itv := ⟨31415926533 / 10000000000, 31415926546 / 10000000000⟩

/-- ORACLE: spectral-theory/IntervalGint.v : Ipi_sound. -/
theorem Ipi_sound : Icontains Ipi π := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ CertifiedPi.PI_lower; simp only [Ipi]; norm_num
  · refine le_trans CertifiedPi.PI_upper ?_; simp only [Ipi]; norm_num

/-! ## C. guarded transcendentals -/

/-- ORACLE (definition): spectral-theory/IntervalGint.v : inrange. `−1 ≤ q/2^m ≤ 1/2`. -/
def inrange (m : ℕ) (q : ℚ) : Bool :=
  decide (-1 ≤ q / Qp2 m) && decide (q / Qp2 m ≤ 1 / 2)

/-- ORACLE: spectral-theory/IntervalGint.v : inrange_ok. -/
theorem inrange_ok (m : ℕ) (q : ℚ) (H : inrange m q = true) :
    -1 ≤ (q : ℝ) / ((2 ^ m : ℕ) : ℝ) ∧ (q : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1 := by
  simp only [inrange, Bool.and_eq_true] at H
  have H1 := Qle_R _ _ H.1
  have H2 := Qle_R _ _ H.2
  rw [Q2R_half_scale] at H1 H2
  push_cast at H1 H2 ⊢
  constructor <;> linarith

/-- ORACLE (definition): spectral-theory/IntervalGint.v : Iexp_ptc. -/
def Iexp_ptc (p m : ℕ) (q : ℚ) : Option Itv :=
  if inrange m q then some (Iexp_pt p m q) else none

/-- ORACLE: spectral-theory/IntervalGint.v : Iexp_ptc_sound. -/
theorem Iexp_ptc_sound (p m : ℕ) (q : ℚ) (i : Itv) (H : Iexp_ptc p m q = some i) :
    Icontains i (Real.exp (q : ℝ)) := by
  unfold Iexp_ptc at H
  split_ifs at H with Hg
  cases H
  obtain ⟨H1, H2⟩ := inrange_ok m q Hg
  exact Iexp_pt_sound p m q H1 H2

/-- ORACLE (definition): spectral-theory/IntervalGint.v : Iexp_itvc. -/
def Iexp_itvc (p m : ℕ) (j : Itv) : Option Itv :=
  if inrange m j.ilo && inrange m j.ihi then some (Iexp_itv p m j) else none

/-- ORACLE: spectral-theory/IntervalGint.v : Iexp_itvc_sound. -/
theorem Iexp_itvc_sound (p m : ℕ) (j i : Itv) (x : ℝ) (H : Iexp_itvc p m j = some i)
    (Hx : Icontains j x) : Icontains i (Real.exp x) := by
  unfold Iexp_itvc at H
  split_ifs at H with Hg
  cases H
  rw [Bool.and_eq_true] at Hg
  obtain ⟨A1, A2⟩ := inrange_ok m _ Hg.1
  obtain ⟨B1, B2⟩ := inrange_ok m _ Hg.2
  exact Iexp_itv_sound p m j x A1 A2 B1 B2 Hx

/-- ORACLE (definition): spectral-theory/IntervalGint.v : inrangec. `|q/2^m| ≤ 1.57`. -/
def inrangec (m : ℕ) (q : ℚ) : Bool :=
  decide (-(157 / 100) ≤ q / Qp2 m) && decide (q / Qp2 m ≤ 157 / 100)

/-- ORACLE (definition): spectral-theory/IntervalGint.v : Icos_ptc. -/
def Icos_ptc (p m n : ℕ) (q : ℚ) : Option Itv :=
  if inrangec m q then some (Icos_pt p m n q) else none

/-- ORACLE: spectral-theory/IntervalGint.v : Icos_ptc_sound.
(Proved through the Rocq route: the guard gives `|q/2^m| ≤ 1.57 ≤ π/2`.) -/
theorem Icos_ptc_sound (p m n : ℕ) (q : ℚ) (i : Itv) (H : Icos_ptc p m n q = some i) :
    Icontains i (Real.cos (q : ℝ)) := by
  unfold Icos_ptc at H
  split_ifs at H with Hg
  cases H
  simp only [inrangec, Bool.and_eq_true] at Hg
  have H1 := Qle_R _ _ Hg.1
  have H2 := Qle_R _ _ Hg.2
  rw [Q2R_half_scale] at H1 H2
  push_cast at H1 H2
  have HP := CertifiedPi.PI_lower
  refine Icos_pt_sound p m n q ?_ ?_ <;> push_cast <;> linarith

/-- The cosine guard is unnecessary: the unguarded `Icos_pt` is sound at every rational. -/
theorem Icos_ptc_sound' (p m n : ℕ) (q : ℚ) : Icontains (Icos_pt p m n q) (Real.cos (q : ℝ)) :=
  Icos_pt_sound' p m n q

/-- `Icos_ptc` is `Icos_pt` exactly when the guard passes. -/
theorem Icos_ptc_some (p m n : ℕ) (q : ℚ) (h : inrangec m q = true) :
    Icos_ptc p m n q = some (Icos_pt p m n q) := by
  simp [Icos_ptc, h]

/-! ## D. `ψ(eˣ)` -/

/-- ORACLE: spectral-theory/IntervalGint.v : Icontains_mk. -/
theorem Icontains_mk (i j : Itv) (x : ℝ) (H1 : (i.ilo : ℝ) ≤ x) (H2 : x ≤ (j.ihi : ℝ)) :
    Icontains ⟨i.ilo, j.ihi⟩ x := ⟨H1, H2⟩

/-- ORACLE (definition): spectral-theory/IntervalGint.v : IPsi_x.
Encloses `ψ(eˣ)` by `[lo(E1 + E2), hi(E1 + E2 + 2·E3)]`, `E_k ∋ e^{−k²π eˣ}`. -/
def IPsi_x (p m p2 m2 p3 m3 : ℕ) (xq : ℚ) : Option Itv :=
  match Iexp_ptc p m xq with
  | none => none
  | some Ex =>
      let A1 := Imul (Ineg Ipi) Ex
      match Iexp_itvc p m A1, Iexp_itvc p2 m2 (Imul (Iconst 4) A1),
        Iexp_itvc p3 m3 (Imul (Iconst 9) A1) with
      | some E1, some E2, some E3 =>
          some ⟨(Iadd E1 E2).ilo, (Iadd (Iadd E1 E2) (Imul (Iconst 2) E3)).ihi⟩
      | _, _, _ => none

/-- ORACLE: spectral-theory/IntervalGint.v : IPsi_x_sound. -/
theorem IPsi_x_sound (p m p2 m2 p3 m3 : ℕ) (xq : ℚ) (i : Itv) (Hx : 0 ≤ (xq : ℝ))
    (H : IPsi_x p m p2 m2 p3 m3 xq = some i) : Icontains i (Psi (Real.exp (xq : ℝ))) := by
  unfold IPsi_x at H
  rcases HE : Iexp_ptc p m xq with _ | Ex
  · rw [HE] at H; cases H
  rw [HE] at H
  have HEx := Iexp_ptc_sound p m xq Ex HE
  set u := Real.exp (xq : ℝ) with hu_def
  have Hu : 1 ≤ u := Real.one_le_exp Hx
  have HA1 : Icontains (Imul (Ineg Ipi) Ex) (-π * u) :=
    Imul_sound _ _ _ _ (Ineg_sound _ _ Ipi_sound) HEx
  have H4 : Icontains (Imul (Iconst 4) (Imul (Ineg Ipi) Ex)) (4 * (-π * u)) := by
    have := Imul_sound _ _ _ _ (Iconst_sound 4) HA1
    simpa using this
  have H9 : Icontains (Imul (Iconst 9) (Imul (Ineg Ipi) Ex)) (9 * (-π * u)) := by
    have := Imul_sound _ _ _ _ (Iconst_sound 9) HA1
    simpa using this
  simp only at H
  rcases HE1 : Iexp_itvc p m (Imul (Ineg Ipi) Ex) with _ | E1 <;> rw [HE1] at H
  · cases H
  rcases HE2 : Iexp_itvc p2 m2 (Imul (Iconst 4) (Imul (Ineg Ipi) Ex)) with _ | E2 <;>
    rw [HE2] at H
  · cases H
  rcases HE3 : Iexp_itvc p3 m3 (Imul (Iconst 9) (Imul (Ineg Ipi) Ex)) with _ | E3 <;>
    rw [HE3] at H
  · cases H
  cases H
  have G1 := Iexp_itvc_sound p m _ E1 _ HE1 HA1
  have G2 := Iexp_itvc_sound p2 m2 _ E2 _ HE2 H4
  have G3 := Iexp_itvc_sound p3 m3 _ E3 _ HE3 H9
  rw [show -π * u = -(π * u) by ring] at G1
  rw [show 4 * (-π * u) = -(π * 4 * u) by ring] at G2
  rw [show 9 * (-π * u) = -(9 * (π * u)) by ring] at G3
  have H2E3 : Icontains (Imul (Iconst 2) E3) (2 * Real.exp (-(9 * (π * u)))) := by
    have := Imul_sound _ _ _ _ (Iconst_sound 2) G3
    simpa using this
  have Hsum := Iadd_sound _ _ _ _ G1 G2
  have Hsum3 := Iadd_sound _ _ _ _ Hsum H2E3
  obtain ⟨Plo, Phi⟩ := PsiXSpace.Psi_simple u Hu
  exact ⟨Hsum.1.trans Plo, Phi.trans Hsum3.2⟩

/-! ## E. the whole integrand -/

/-- ORACLE (definition): spectral-theory/IntervalGint.v : Igint. -/
def Igint (p m p2 m2 p3 m3 pc mc nc : ℕ) (tq xq : ℚ) : Option Itv :=
  match IPsi_x p m p2 m2 p3 m3 xq, Iexp_ptc p m (xq / 4), Icos_ptc pc mc nc (tq / 2 * xq) with
  | some P, some E, some C => some (Imul (Imul P E) C)
  | _, _, _ => none

/-- ORACLE: spectral-theory/IntervalGint.v : Igint_sound.
If the guarded evaluation returns `some i`, then `i ∋ gint tq xq = ψ(e^x) e^{x/4} cos(tx/2)`
(`0 ≤ xq`). -/
theorem Igint_sound (p m p2 m2 p3 m3 pc mc nc : ℕ) (tq xq : ℚ) (i : Itv) (Hx : 0 ≤ (xq : ℝ))
    (H : Igint p m p2 m2 p3 m3 pc mc nc tq xq = some i) :
    Icontains i (gint (tq : ℝ) (xq : ℝ)) := by
  unfold Igint at H
  rcases HP : IPsi_x p m p2 m2 p3 m3 xq with _ | P <;> rw [HP] at H
  · cases H
  rcases HE : Iexp_ptc p m (xq / 4) with _ | E <;> rw [HE] at H
  · cases H
  rcases HC : Icos_ptc pc mc nc (tq / 2 * xq) with _ | C <;> rw [HC] at H
  · cases H
  cases H
  have GP := IPsi_x_sound p m p2 m2 p3 m3 xq P Hx HP
  have GE := Iexp_ptc_sound p m (xq / 4) E HE
  have GC := Icos_ptc_sound pc mc nc (tq / 2 * xq) C HC
  have E4 : (((xq / 4 : ℚ)) : ℝ) = 4⁻¹ * (xq : ℝ) := by push_cast; ring
  have Ec : (((tq / 2 * xq : ℚ)) : ℝ) = (tq : ℝ) / 2 * (xq : ℝ) := by push_cast; ring
  rw [E4] at GE
  rw [Ec] at GC
  exact Imul_sound _ _ _ _ (Imul_sound _ _ _ _ GP GE) GC

/-! ## F. the evaluator runs in the kernel -/

/-- Kernel-evaluated (`decide +kernel`): at `t = 14`, `x = 1/2` every guard passes and the
enclosure lies in `[−0.0060, −0.0059]`. -/
theorem Igint_eval_bool :
    (Igint 30 12 20 10 20 10 30 6 4 14 (1 / 2)).any
      (fun i => decide ((-60 / 10000 : ℚ) ≤ i.ilo) && decide (i.ihi ≤ -59 / 10000)) = true := by
  decide +kernel

/-- `Igint_eval_bool` unpacked: the evaluation returns `some i` with `i ⊆ [−0.0060, −0.0059]`. -/
theorem Igint_eval :
    ∃ i, Igint 30 12 20 10 20 10 30 6 4 14 (1 / 2) = some i ∧
      (-60 / 10000 : ℚ) ≤ i.ilo ∧ i.ihi ≤ -59 / 10000 := by
  obtain ⟨i, hi, hp⟩ := (Option.any_eq_true _ _).1 Igint_eval_bool
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨i, hi, hp⟩

/-- `gint 14 (1/2) = ψ(e^{1/2}) e^{1/8} cos 3.5 ∈ [−0.0060, −0.0059]`. -/
theorem gint_enclosure : (-60 / 10000 : ℝ) ≤ gint 14 (1 / 2) ∧
    gint 14 (1 / 2) ≤ -59 / 10000 := by
  obtain ⟨i, hi, hlo, hhi⟩ := Igint_eval
  have H := Igint_sound 30 12 20 10 20 10 30 6 4 14 (1 / 2) i (by norm_num) hi
  have hlo' : ((-60 / 10000 : ℚ) : ℝ) ≤ (i.ilo : ℝ) := by exact_mod_cast hlo
  have hhi' : (i.ihi : ℝ) ≤ ((-59 / 10000 : ℚ) : ℝ) := by exact_mod_cast hhi
  have e1 : (((14 : ℚ)) : ℝ) = 14 := by norm_num
  have e2 : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [e1, e2] at H
  push_cast at hlo' hhi'
  exact ⟨hlo'.trans H.1, H.2.trans hhi'⟩

end TDLean.Spectral.IntervalGint
