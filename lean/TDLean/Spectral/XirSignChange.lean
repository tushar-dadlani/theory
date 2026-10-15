/-
  TDLean.Spectral.XirSignChange

  ORACLE: spectral-theory/XirSignChange.v

  WHAT THE ROCQ FILE PROVES. Interval accumulation of the composite midpoint and Simpson sums of
  the integrand `gint t x = ψ(eˣ) e^{x/4} cos(tx/2)` (`IntegrandLip.gint`), and the algebra
  turning an enclosure into a sign of `Ξ(t) = xir t`:
  * rational nodes (`Inode`, `Inodek`, `Inodem`, `Q2R_*`, `*_nonneg`); the accumulated
    sums `Imsum`, `Issum` (each step rounded by `Iround`) are sound:
    `Imsum … n = some i → msum (gint t) 0 h n ∈ i` (`Imsum_sound`), likewise `Issum_sound`
    for `ssum` (`SimpsonQuad`);
  * `ReTC_enclosed`: `|Re TC(½ + it) − msum| ≤ EM L³/(24n²) + ET` given `Mfin t L ≤ EM` and a
    bound `ET` on the truncation (`ReTCQuad.ReTC_quadrature`);
  * `xir_pos_of`, `xir_neg_of` (midpoint) and `xir_pos_of_gen`, `xir_neg_of_gen` (any `S`,
    `err` with `|Re TC − S| ≤ err`): `S + err < 1/(2(¼ + t²)) → Ξ(t) > 0` and
    `1/(2(¼ + t²)) < S − err → Ξ(t) < 0` (`XirIntegralReduction.xir_reduction'`).
  All 13 Rocq results and the 5 definitions are ported with their names.

  WHAT THE ROCQ FILE DOES NOT PROVE. No sign of `Ξ` at any point, and no zero. Every sign
  theorem is CONDITIONAL on numeric hypotheses (an enclosure of the sum and bounds `EM`, `ET`)
  that the file does not establish; the computations are in later Rocq files
  (`FirstZeroChk*`, `FirstZeroT*`). The hypothesis `0 < ¼ + t²` is always true.

  BEYOND ROCQ: A KERNEL-CHECKED ZERO OF `ζ` ON THE CRITICAL LINE (section G).
  * `xir_15_neg : xir 15 < 0` and `xir_14_pos : 0 < xir 14`. Method: the integrand is
    enclosed at the 129 nodes `j · 13/1024` (`j ≤ 128`) by `IntervalGint.Igint` (exact `ℚ`
    interval arithmetic, `Igint_sound`), each node a separate `decide +kernel` check of a
    rational bound written in this file (`tbl15`, `tbl14`, in units of `10⁻¹²`); the bounds
    are summed with the composite Simpson weights (`ssum_ge_of_nodes`, `ssum_le_of_nodes`);
    the error is `ReTCSimpson.ReTC_simpson` at `L = 13/8`, `n = 64` with
    `M4fin 15 ≤ 718`, `M4fin 14 ≤ 604` (`M4fin_15`, `M4fin_14`, from `XirConstants.A_ub`) and
    truncation `≤ 6·10⁻⁸` (`XirConstants.ET_ub`); then `xir_neg_of_gen` / `xir_pos_of_gen`.
    No floating point enters any proof: the tables are checked, not trusted.
  * `xir_zero_14_15 : ∃ t ∈ (14, 15), Ξ(t) = 0` (IVT), hence
    `zetaCont_zero_14_15 : ∃ t ∈ (14, 15), ζ(½ + it) = 0` for the repository's continued `ζ`
    (`TDLean.Zeta.zetaCont`), and `ξ(½ + it) = 0` (`TDLean.FE.xi`). This is the first
    nontrivial zero `14.1347…`, located to `(14, 15)`; nothing is said about its simplicity,
    about other zeros, or about RH.
  * Consequences for earlier placeholders: `BerryKeatingDilation.hilbert_polya_target` and
    `SelfAdjointExtension.hp_target_via_extension` (each equivalent to "Ξ has a real zero")
    now hold (`hilbert_polya_target_holds`, `hp_target_via_extension_holds`). This is a
    statement about one zero, not a Hilbert–Pólya operator.

  FINDINGS. All Rocq statements true as stated; all sign statements conditional. The Rocq
  `Imsum`/`Issum` style (one accumulated fold) is a poor fit for Lean's kernel (the cost
  doubles per step), hence the per-node checks of section G.
  Axioms: `[propext, Classical.choice, Quot.sound]` (no `native_decide`).
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.IntervalCos
import TDLean.Spectral.IntervalLn
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.XirIntegralReduction
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.PsiXSpace
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.IntegrandLip
import TDLean.Spectral.CompositeQuad
import TDLean.Spectral.ReTCTailBound
import TDLean.Spectral.ReTCQuad
import TDLean.Spectral.IntervalGint
import TDLean.Spectral.SimpsonQuad
import TDLean.Spectral.ReTCSimpson
import TDLean.Spectral.XirConstants
import TDLean.Spectral.ZeroCounting
import TDLean.Spectral.SelfAdjointExtension
import TDLean.FE.Transfer

namespace TDLean.Spectral.XirSignChange

open Real Set
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.IntervalArithFun (Iround Iround_sound)
open TDLean.Spectral.IntervalGint (Igint Igint_sound)
open TDLean.Spectral.ThetaTailEntire (TC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.IntegrandLip (gint Mfin Tt)
open TDLean.Spectral.CompositeQuad (msum)
open TDLean.Spectral.SimpsonQuad (ssum)
open TDLean.Spectral.ReTCTailBound (Cc)
open TDLean.Spectral.IntegrandLip4 (M4fin A0 A1 A2 A3 A4)

/-! ## A. The midpoint nodes, as rationals -/

/-- ORACLE (definition): spectral-theory/XirSignChange.v : Inode. `(k + ½) h`. -/
def Inode (hq : ℚ) (k : ℕ) : ℚ := (2 * (k : ℚ) + 1) / 2 * hq

/-- ORACLE: spectral-theory/XirSignChange.v : Q2R_Inode. -/
theorem Q2R_Inode (hq : ℚ) (k : ℕ) : ((Inode hq k : ℚ) : ℝ) = ((k : ℝ) + 2⁻¹) * (hq : ℝ) := by
  simp only [Inode]; push_cast; ring

/-- ORACLE: spectral-theory/XirSignChange.v : Inode_nonneg. -/
theorem Inode_nonneg (hq : ℚ) (k : ℕ) (Hh : 0 ≤ (hq : ℝ)) : 0 ≤ ((Inode hq k : ℚ) : ℝ) := by
  rw [Q2R_Inode]; positivity

/-! ## B. The accumulated midpoint sum -/

/-- ORACLE (definition): spectral-theory/XirSignChange.v : Imsum.
`Σ_{k<n} h · Igint(t, (k + ½)h)`, rounded by `Iround pr` after every step. -/
def Imsum (p m p2 m2 p3 m3 pc mc nc pr : ℕ) (tq hq : ℚ) : ℕ → Option Itv
  | 0 => some (Iconst 0)
  | k + 1 =>
      match Imsum p m p2 m2 p3 m3 pc mc nc pr tq hq k,
          Igint p m p2 m2 p3 m3 pc mc nc tq (Inode hq k) with
      | some acc, some v => some (Iround pr (Iadd acc (Imul (Iconst hq) v)))
      | _, _ => none

/-- ORACLE: spectral-theory/XirSignChange.v : Imsum_sound.
`Imsum … n = some i → msum (gint t) 0 h n ∈ i` (`0 ≤ h`). -/
theorem Imsum_sound (p m p2 m2 p3 m3 pc mc nc pr : ℕ) (tq hq : ℚ) (n : ℕ) (i : Itv)
    (Hh : 0 ≤ (hq : ℝ)) (H : Imsum p m p2 m2 p3 m3 pc mc nc pr tq hq n = some i) :
    Icontains i (msum (gint tq) 0 hq n) := by
  induction n generalizing i with
  | zero =>
    simp only [Imsum, Option.some.injEq] at H
    subst H; simpa [msum] using Iconst_sound 0
  | succ k ih =>
    simp only [Imsum] at H
    split at H
    · rename_i acc v hacc hv
      cases H
      have Hacc := ih acc hacc
      have Hgv := Igint_sound _ _ _ _ _ _ _ _ _ _ _ v (Inode_nonneg hq k Hh) hv
      rw [Q2R_Inode] at Hgv
      simp only [msum, zero_add]
      exact Iround_sound _ _ _ (Iadd_sound _ _ _ _ Hacc
        (Imul_sound _ _ _ _ (Iconst_sound hq) Hgv))
    · cases H

/-! ## C. From an enclosure of `msum` to the sign of `xir` -/

/-- ORACLE: spectral-theory/XirSignChange.v : ReTC_enclosed.
`|Re TC(½ + it) − msum (gint t) 0 (L/n) n| ≤ EM L³/(24 n²) + ET`, given `Mfin t L ≤ EM` and a
bound `ET` on the truncation term. -/
theorem ReTC_enclosed (t L : ℝ) (n : ℕ) (EM ET : ℝ) (Hn : 0 < n) (HL : 0 ≤ L)
    (HEM : Mfin t L ≤ EM) (HET : Cc * Real.exp (-(π * Real.exp L)) / π ≤ ET) :
    |(TC (crit t)).re - msum (gint t) 0 (L / n) n| ≤ EM * L ^ 3 / (24 * (n : ℝ) ^ 2) + ET := by
  have H := ReTCQuad.ReTC_quadrature t L n Hn HL
  have Hn0 : (0 : ℝ) < n := by exact_mod_cast Hn
  have HQ : Mfin t L * L ^ 3 / (24 * (n : ℝ) ^ 2) ≤ EM * L ^ 3 / (24 * (n : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right HEM (pow_nonneg HL 3)
  linarith

/-- ORACLE: spectral-theory/XirSignChange.v : xir_pos_of_gen.
`|Re TC − S| ≤ err`, `S + err < 1/(2(¼ + t²))` ⟹ `Ξ(t) > 0`. -/
theorem xir_pos_of_gen (t S err : ℝ) (HE : |(TC (crit t)).re - S| ≤ err)
    (Hlt : S + err < (2 * (4⁻¹ + t ^ 2))⁻¹) (Hq : 0 < 4⁻¹ + t ^ 2) : 0 < xir t := by
  rw [XirIntegralReduction.xir_reduction']
  have Hup : (TC (crit t)).re ≤ S + err := by
    have := le_abs_self ((TC (crit t)).re - S); linarith
  have Hkey : (TC (crit t)).re < (2 * (4⁻¹ + t ^ 2))⁻¹ := by linarith
  have e : (4⁻¹ + t ^ 2) * (2 * (4⁻¹ + t ^ 2))⁻¹ = 2⁻¹ := by field_simp
  have : (4⁻¹ + t ^ 2) * (TC (crit t)).re < 2⁻¹ := by
    have := mul_lt_mul_of_pos_left Hkey Hq
    rwa [e] at this
  linarith

/-- ORACLE: spectral-theory/XirSignChange.v : xir_neg_of_gen.
`|Re TC − S| ≤ err`, `1/(2(¼ + t²)) < S − err` ⟹ `Ξ(t) < 0`. -/
theorem xir_neg_of_gen (t S err : ℝ) (HE : |(TC (crit t)).re - S| ≤ err)
    (Hlt : (2 * (4⁻¹ + t ^ 2))⁻¹ < S - err) (Hq : 0 < 4⁻¹ + t ^ 2) : xir t < 0 := by
  rw [XirIntegralReduction.xir_reduction']
  have Hlo : S - err ≤ (TC (crit t)).re := by
    have := neg_abs_le ((TC (crit t)).re - S); linarith
  have Hkey : (2 * (4⁻¹ + t ^ 2))⁻¹ < (TC (crit t)).re := by linarith
  have e : (4⁻¹ + t ^ 2) * (2 * (4⁻¹ + t ^ 2))⁻¹ = 2⁻¹ := by field_simp
  have : 2⁻¹ < (4⁻¹ + t ^ 2) * (TC (crit t)).re := by
    have := mul_lt_mul_of_pos_left Hkey Hq
    rwa [e] at this
  linarith

/-- ORACLE: spectral-theory/XirSignChange.v : xir_pos_of.
The midpoint instance: `msum ≤ S`, `S + EM L³/(24n²) + ET < 1/(2(¼ + t²))` ⟹ `Ξ(t) > 0`.
(Conditional on the numeric hypotheses; the file proves no sign.) -/
theorem xir_pos_of (t L : ℝ) (n : ℕ) (EM ET : ℝ) (Hn : 0 < n) (HL : 0 ≤ L)
    (HEM : Mfin t L ≤ EM) (HET : Cc * Real.exp (-(π * Real.exp L)) / π ≤ ET) (S : ℝ)
    (HS : msum (gint t) 0 (L / n) n ≤ S)
    (Hlt : S + (EM * L ^ 3 / (24 * (n : ℝ) ^ 2) + ET) < (2 * (4⁻¹ + t ^ 2))⁻¹)
    (Hq : 0 < 4⁻¹ + t ^ 2) : 0 < xir t := by
  have HE := ReTC_enclosed t L n EM ET Hn HL HEM HET
  have := le_abs_self ((TC (crit t)).re - msum (gint t) 0 (L / n) n)
  exact xir_pos_of_gen t (msum (gint t) 0 (L / n) n) _ HE (by linarith) Hq

/-- ORACLE: spectral-theory/XirSignChange.v : xir_neg_of.
The midpoint instance: `S ≤ msum`, `1/(2(¼ + t²)) < S − (EM L³/(24n²) + ET)` ⟹ `Ξ(t) < 0`.
(Conditional on the numeric hypotheses; the file proves no sign.) -/
theorem xir_neg_of (t L : ℝ) (n : ℕ) (EM ET : ℝ) (Hn : 0 < n) (HL : 0 ≤ L)
    (HEM : Mfin t L ≤ EM) (HET : Cc * Real.exp (-(π * Real.exp L)) / π ≤ ET) (S : ℝ)
    (HS : S ≤ msum (gint t) 0 (L / n) n)
    (Hlt : (2 * (4⁻¹ + t ^ 2))⁻¹ < S - (EM * L ^ 3 / (24 * (n : ℝ) ^ 2) + ET))
    (Hq : 0 < 4⁻¹ + t ^ 2) : xir t < 0 := by
  have HE := ReTC_enclosed t L n EM ET Hn HL HEM HET
  exact xir_neg_of_gen t (msum (gint t) 0 (L / n) n) _ HE (by linarith) Hq

/-! ## E. The interval Simpson sum -/

/-- ORACLE (definition): spectral-theory/XirSignChange.v : Inodek. `k h`. -/
def Inodek (hq : ℚ) (k : ℕ) : ℚ := (k : ℚ) * hq

/-- ORACLE (definition): spectral-theory/XirSignChange.v : Inodem. `(k + ½) h`. -/
def Inodem (hq : ℚ) (k : ℕ) : ℚ := (2 * (k : ℚ) + 1) / 2 * hq

/-- ORACLE: spectral-theory/XirSignChange.v : Q2R_Inodek. -/
theorem Q2R_Inodek (hq : ℚ) (k : ℕ) : ((Inodek hq k : ℚ) : ℝ) = (k : ℝ) * (hq : ℝ) := by
  simp only [Inodek]; push_cast; ring

/-- ORACLE: spectral-theory/XirSignChange.v : Q2R_Inodem. -/
theorem Q2R_Inodem (hq : ℚ) (k : ℕ) :
    ((Inodem hq k : ℚ) : ℝ) = ((k : ℝ) + 2⁻¹) * (hq : ℝ) := by
  simp only [Inodem]; push_cast; ring

/-- ORACLE: spectral-theory/XirSignChange.v : Inodek_nonneg. -/
theorem Inodek_nonneg (hq : ℚ) (k : ℕ) (Hh : 0 ≤ (hq : ℝ)) : 0 ≤ ((Inodek hq k : ℚ) : ℝ) := by
  rw [Q2R_Inodek]; positivity

/-- ORACLE: spectral-theory/XirSignChange.v : Inodem_nonneg. -/
theorem Inodem_nonneg (hq : ℚ) (k : ℕ) (Hh : 0 ≤ (hq : ℝ)) : 0 ≤ ((Inodem hq k : ℚ) : ℝ) := by
  rw [Q2R_Inodem]; positivity

/-- ORACLE (definition): spectral-theory/XirSignChange.v : Issum.
`Σ_{k<n} (h/6)(f(kh) + 4 f((k+½)h) + f((k+1)h))` with `f = Igint t`, rounded every step. -/
def Issum (p m p2 m2 p3 m3 pc mc nc pr : ℕ) (tq hq : ℚ) : ℕ → Option Itv
  | 0 => some (Iconst 0)
  | k + 1 =>
      match Issum p m p2 m2 p3 m3 pc mc nc pr tq hq k,
          Igint p m p2 m2 p3 m3 pc mc nc tq (Inodek hq k),
          Igint p m p2 m2 p3 m3 pc mc nc tq (Inodem hq k),
          Igint p m p2 m2 p3 m3 pc mc nc tq (Inodek hq (k + 1)) with
      | some acc, some vl, some vm, some vr =>
          some (Iround pr (Iadd acc
            (Imul (Iconst (hq / 6)) (Iadd (Iadd vl (Imul (Iconst 4) vm)) vr))))
      | _, _, _, _ => none

/-- ORACLE: spectral-theory/XirSignChange.v : Issum_sound.
`Issum … n = some i → ssum (gint t) 0 h n ∈ i` (`0 ≤ h`). -/
theorem Issum_sound (p m p2 m2 p3 m3 pc mc nc pr : ℕ) (tq hq : ℚ) (n : ℕ) (i : Itv)
    (Hh : 0 ≤ (hq : ℝ)) (H : Issum p m p2 m2 p3 m3 pc mc nc pr tq hq n = some i) :
    Icontains i (ssum (gint tq) 0 hq n) := by
  induction n generalizing i with
  | zero =>
    simp only [Issum, Option.some.injEq] at H
    subst H; simpa [ssum] using Iconst_sound 0
  | succ k ih =>
    simp only [Issum] at H
    split at H
    · rename_i acc vl vm vr hacc hl hm hr
      cases H
      have Hacc := ih acc hacc
      have Gl := Igint_sound _ _ _ _ _ _ _ _ _ _ _ vl (Inodek_nonneg hq k Hh) hl
      have Gm := Igint_sound _ _ _ _ _ _ _ _ _ _ _ vm (Inodem_nonneg hq k Hh) hm
      have Gr := Igint_sound _ _ _ _ _ _ _ _ _ _ _ vr (Inodek_nonneg hq (k + 1) Hh) hr
      rw [Q2R_Inodek] at Gl Gr
      rw [Q2R_Inodem] at Gm
      have H6 := Iconst_sound (hq / 6)
      have H4 := Iconst_sound 4
      push_cast at H6 H4 Gr
      simp only [ssum, zero_add]
      exact Iround_sound _ _ _ (Iadd_sound _ _ _ _ Hacc (Imul_sound _ _ _ _ H6
        (Iadd_sound _ _ _ _ (Iadd_sound _ _ _ _ Gl (Imul_sound _ _ _ _ H4 Gm)) Gr)))
    · cases H

/-! ## F. Beyond Rocq: node-wise enclosures and the Simpson weights -/

/-- The evaluator at the precision of the Rocq certificates (`FirstZeroChk*`). -/
def Gq (tq xq : ℚ) : Option Itv := Igint 46 25 32 14 32 12 30 5 4 tq xq

/-- `z · 10⁻¹² ≤ gint t (j g)` is certified at node `j`. -/
def okLo (tq g : ℚ) (j : ℕ) (z : ℤ) : Bool :=
  (Gq tq ((j : ℚ) * g)).any fun i => decide ((z : ℚ) / 10 ^ 12 ≤ i.ilo)

/-- `gint t (j g) ≤ z · 10⁻¹²` is certified at node `j`. -/
def okHi (tq g : ℚ) (j : ℕ) (z : ℤ) : Bool :=
  (Gq tq ((j : ℚ) * g)).any fun i => decide (i.ihi ≤ (z : ℚ) / 10 ^ 12)

theorem okLo_sound (tq g : ℚ) (j : ℕ) (z : ℤ) (hg : 0 ≤ g) (H : okLo tq g j z = true) :
    ((z : ℚ) / 10 ^ 12 : ℚ) ≤ gint tq ((j : ℝ) * g) := by
  obtain ⟨i, hi, hd⟩ := (Option.any_eq_true _ _).1 H
  have hx : (0 : ℝ) ≤ (((j : ℚ) * g : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (j : ℚ) * g := mul_nonneg (Nat.cast_nonneg j) hg
    exact_mod_cast this
  have S := Igint_sound _ _ _ _ _ _ _ _ _ _ _ i hx hi
  have h1 : (((z : ℚ) / 10 ^ 12 : ℚ) : ℝ) ≤ (i.ilo : ℝ) := by
    exact_mod_cast of_decide_eq_true hd
  push_cast at S h1 ⊢
  exact h1.trans S.1

theorem okHi_sound (tq g : ℚ) (j : ℕ) (z : ℤ) (hg : 0 ≤ g) (H : okHi tq g j z = true) :
    gint tq ((j : ℝ) * g) ≤ ((z : ℚ) / 10 ^ 12 : ℚ) := by
  obtain ⟨i, hi, hd⟩ := (Option.any_eq_true _ _).1 H
  have hx : (0 : ℝ) ≤ (((j : ℚ) * g : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (j : ℚ) * g := mul_nonneg (Nat.cast_nonneg j) hg
    exact_mod_cast this
  have S := Igint_sound _ _ _ _ _ _ _ _ _ _ _ i hx hi
  have h1 : (i.ihi : ℝ) ≤ (((z : ℚ) / 10 ^ 12 : ℚ) : ℝ) := by
    exact_mod_cast of_decide_eq_true hd
  push_cast at S h1 ⊢
  exact S.2.trans h1

/-- The table entry `j`, in units of `10⁻¹²`. -/
def tv (tbl : List ℤ) (j : ℕ) : ℚ := (tbl.getD j 0 : ℚ) / 10 ^ 12

/-- `Σ_{k<n} (v(2k) + 4 v(2k+1) + v(2k+2))`. -/
def S3 (v : ℕ → ℚ) (n : ℕ) : ℚ :=
  ((List.range n).map fun k => v (2 * k) + 4 * v (2 * k + 1) + v (2 * k + 2)).sum

theorem S3_zero (v : ℕ → ℚ) : S3 v 0 = 0 := rfl

theorem S3_succ (v : ℕ → ℚ) (n : ℕ) :
    S3 v (n + 1) = S3 v n + (v (2 * n) + 4 * v (2 * n + 1) + v (2 * n + 2)) := by
  simp [S3, List.range_succ]

/-- Composite Simpson from node lower bounds: if `v j ≤ f (j h/2)` for `j ≤ 2n`, then
`(h/6) Σ (v(2k) + 4v(2k+1) + v(2k+2)) ≤ ssum f 0 h n`. -/
theorem ssum_ge_of_nodes (f : ℝ → ℝ) (hq : ℚ) (hh : 0 ≤ hq) (v : ℕ → ℚ) (n : ℕ)
    (H : ∀ j, j ≤ 2 * n → (v j : ℝ) ≤ f ((j : ℝ) * ((hq : ℝ) / 2))) :
    ((hq / 6 * S3 v n : ℚ) : ℝ) ≤ ssum f 0 hq n := by
  induction n with
  | zero => simp [S3_zero, ssum]
  | succ n ih =>
    have IH := ih fun j hj => H j (by omega)
    have h0 := H (2 * n) (by omega)
    have h1 := H (2 * n + 1) (by omega)
    have h2 := H (2 * n + 2) (by omega)
    have e0 : ((2 * n : ℕ) : ℝ) * ((hq : ℝ) / 2) = 0 + (n : ℝ) * hq := by push_cast; ring
    have e1 : ((2 * n + 1 : ℕ) : ℝ) * ((hq : ℝ) / 2) = 0 + ((n : ℝ) + 2⁻¹) * hq := by
      push_cast; ring
    have e2 : ((2 * n + 2 : ℕ) : ℝ) * ((hq : ℝ) / 2) = 0 + ((n : ℝ) + 1) * hq := by
      push_cast; ring
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have hh' : (0 : ℝ) ≤ hq := by exact_mod_cast hh
    rw [S3_succ, ssum]
    push_cast at IH ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show (v (2 * n) : ℝ) + 4 * v (2 * n + 1)
      + v (2 * n + 2) ≤ f (0 + n * hq) + 4 * f (0 + (n + 2⁻¹) * hq) + f (0 + (n + 1) * hq)
      by linarith) (show (0 : ℝ) ≤ hq / 6 by positivity)]

/-- Composite Simpson from node upper bounds. -/
theorem ssum_le_of_nodes (f : ℝ → ℝ) (hq : ℚ) (hh : 0 ≤ hq) (v : ℕ → ℚ) (n : ℕ)
    (H : ∀ j, j ≤ 2 * n → f ((j : ℝ) * ((hq : ℝ) / 2)) ≤ (v j : ℝ)) :
    ssum f 0 hq n ≤ ((hq / 6 * S3 v n : ℚ) : ℝ) := by
  induction n with
  | zero => simp [S3_zero, ssum]
  | succ n ih =>
    have IH := ih fun j hj => H j (by omega)
    have h0 := H (2 * n) (by omega)
    have h1 := H (2 * n + 1) (by omega)
    have h2 := H (2 * n + 2) (by omega)
    have e0 : ((2 * n : ℕ) : ℝ) * ((hq : ℝ) / 2) = 0 + (n : ℝ) * hq := by push_cast; ring
    have e1 : ((2 * n + 1 : ℕ) : ℝ) * ((hq : ℝ) / 2) = 0 + ((n : ℝ) + 2⁻¹) * hq := by
      push_cast; ring
    have e2 : ((2 * n + 2 : ℕ) : ℝ) * ((hq : ℝ) / 2) = 0 + ((n : ℝ) + 1) * hq := by
      push_cast; ring
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have hh' : (0 : ℝ) ≤ hq := by exact_mod_cast hh
    rw [S3_succ, ssum]
    push_cast at IH ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show f (0 + n * hq) + 4 * f (0 + (n + 2⁻¹) * hq)
      + f (0 + (n + 1) * hq) ≤ (v (2 * n) : ℝ) + 4 * v (2 * n + 1) + v (2 * n + 2)
      by linarith) (show (0 : ℝ) ≤ hq / 6 by positivity)]

/-- All nodes `a, …, a + len − 1` certified (lower bounds). -/
def chkLo (tq g : ℚ) (tbl : List ℤ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => okLo tq g a (tbl.getD a 0) && chkLo tq g tbl (a + 1) len

/-- All nodes `a, …, a + len − 1` certified (upper bounds). -/
def chkHi (tq g : ℚ) (tbl : List ℤ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => okHi tq g a (tbl.getD a 0) && chkHi tq g tbl (a + 1) len

theorem chkLo_cons (tq g : ℚ) (tbl : List ℤ) (a len : ℕ)
    (h1 : okLo tq g a (tbl.getD a 0) = true) (h2 : chkLo tq g tbl (a + 1) len = true) :
    chkLo tq g tbl a (len + 1) = true := by
  simp only [chkLo, Bool.and_eq_true]; exact ⟨h1, h2⟩

theorem chkHi_cons (tq g : ℚ) (tbl : List ℤ) (a len : ℕ)
    (h1 : okHi tq g a (tbl.getD a 0) = true) (h2 : chkHi tq g tbl (a + 1) len = true) :
    chkHi tq g tbl a (len + 1) = true := by
  simp only [chkHi, Bool.and_eq_true]; exact ⟨h1, h2⟩

theorem chkLo_sound (tq g : ℚ) (tbl : List ℤ) (hg : 0 ≤ g) (a len : ℕ)
    (H : chkLo tq g tbl a len = true) (j : ℕ) (hj1 : a ≤ j) (hj2 : j < a + len) :
    (tv tbl j : ℝ) ≤ gint tq ((j : ℝ) * g) := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    simp only [chkLo, Bool.and_eq_true] at H
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
    · exact okLo_sound tq g a _ hg H.1
    · exact ih (a + 1) H.2 (by omega) (by omega)

theorem chkHi_sound (tq g : ℚ) (tbl : List ℤ) (hg : 0 ≤ g) (a len : ℕ)
    (H : chkHi tq g tbl a len = true) (j : ℕ) (hj1 : a ≤ j) (hj2 : j < a + len) :
    gint tq ((j : ℝ) * g) ≤ (tv tbl j : ℝ) := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    simp only [chkHi, Bool.and_eq_true] at H
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
    · exact okHi_sound tq g a _ hg H.1
    · exact ih (a + 1) H.2 (by omega) (by omega)

/-- `M4fin 15 ≤ 718` (from `XirConstants.A_ub`). -/
theorem M4fin_15 : M4fin 15 ≤ 718 := by
  obtain ⟨H0, H1, H2, H3, H4⟩ := XirConstants.A_ub
  rw [IntegrandLip4.M4fin, XirConstants.Tt_val 15 (by norm_num)]; norm_num; linarith

/-- `M4fin 14 ≤ 604` (from `XirConstants.A_ub`). -/
theorem M4fin_14 : M4fin 14 ≤ 604 := by
  obtain ⟨H0, H1, H2, H3, H4⟩ := XirConstants.A_ub
  rw [IntegrandLip4.M4fin, XirConstants.Tt_val 14 (by norm_num)]; norm_num; linarith

/-- The Simpson error at `L = 13/8`, `n = 64` given `M4fin t ≤ B`. -/
theorem ReTC_simpson_64 (t B : ℝ) (HB : M4fin t ≤ B) :
    |(TC (crit t)).re - ssum (gint t) 0 ((13 / 512 : ℚ) : ℝ) 64|
      ≤ B * (13 / 8) ^ 5 / (720 * 64 ^ 4) + 6 / 100000000 := by
  have H := ReTCSimpson.ReTC_simpson t (13 / 8) 64 (by norm_num) (by norm_num)
  have e : (13 / 8 : ℝ) / ((64 : ℕ) : ℝ) = ((13 / 512 : ℚ) : ℝ) := by push_cast; norm_num
  rw [e] at H
  have hT := XirConstants.ET_ub
  have hM : M4fin t * (13 / 8) ^ 5 / (720 * ((64 : ℕ) : ℝ) ^ 4)
      ≤ B * (13 / 8) ^ 5 / (720 * 64 ^ 4) := by
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right HB (by norm_num)
  linarith

/-! ## G. Beyond Rocq: the certificate tables -/

/-- Lower bounds (units `10⁻¹²`) for `gint 15` at the nodes `j · 13/1024`, `j ≤ 128`. -/
def tbl15 : List ℤ :=
  [43217365859, 41459952327, 39391115819, 37055468346, 34497937563, 31763189592, 28895049432,
    25935983601, 22926661748, 19905566498, 16908604981, 13968831870, 11116250362, 8377555510,
    5776084032, 3331697741, 1060783046, -1023720309, -2912234143, -4598421829, -6079049137,
    -7353779289, -8424955432, -9297373542, -9978016165, -10475781466, -10801214432, -10966216638,
    -10983784022, -10867717654, -10632366030, -10292382977, -9862485506, -9357239742, -8790866775,
    -8177059949, -7528849447, -6858457757, -6177203873, -5495421074, -4822392236, -4166320557,
    -3534307517, -2932353187, -2365379109, -1837260673, -1350878273, -908172037, -510212301,
    -157277369, 151066548, 415881291, 638770698, 821792204, 967372961, 1078228554, 1157283548,
    1207601015, 1232313052, 1234560627, 1217440749, 1183958572, 1136987065, 1079235801,
    1013223879, 941260933, 865434330, 787601931, 709388996, 632191460, 557182527, 485320996,
    417365142, 353886931, 295288399, 241818600, 193592038, 150606429, 112760506, 79871216,
    51690261, 27919018, 8222705, -7757064, -20390972, -30052295, -37108901, -41916355, -44812438,
    -46113023, -46109150, -45065000, -43216930, -40773271, -37914828, -34795860, -31545572,
    -28269894, -25053536, -21962045, -19044132, -16333777, -13852472, -11611196, -9612366,
    -7851550, -6319083, -5001420, -3882359, -2944064, -2167914, -1535200, -1027660, -627907,
    -319705, -88181, 80020, 196795, 272586, 316340, 335646, 336841, 325130, 304712, 278909,
    250289, 220783, 191792, 164288]

/-- Upper bounds (units `10⁻¹²`) for `gint 14` at the nodes `j · 13/1024`, `j ≤ 128`. -/
def tbl14 : List ℤ :=
  [43217441537, 41484418590, 39484492606, 37256106094, 34837633852, 32267037982, 29581423658,
    26816659958, 24007100195, 21185200294, 18381320456, 15623509732, 12937273496, 10345503261,
    7868359526, 5523200314, 3324608199, 1284379049, -588413181, -2287321579, -3808424930,
    -5150182746, -6313272215, -7300417748, -8116199099, -8766843068, -9260021507, -9604637923,
    -9810617190, -9888689071, -9850189375, -9706862333, -9470672061, -9153628712, -8767626497,
    -8324300613, -7834887084, -7310123260, -6760135604, -6194374060, -5621530270, -5049508361,
    -4485382372, -3935379177, -3404882626, -2898433804, -2419762245, -1971806491, -1556761197,
    -1176119934, -830731970, -520855024, -246218742, -6086561, 200683144, 375570434, 520335797,
    636960388, 727589778, 794481304, 839955452, 866352991, 875994502, 871146666, 853993277,
    826610110, 790945853, 748806461, 701844738, 651553084, 599261030, 546134792, 493179691,
    441246782, 391039222, 343121791, 297930991, 255786745, 216903548, 181402956, 149325982,
    120644114, 95271316, 73074859, 53885119, 37505100, 23718659, 12298000, 3010115, -4377544,
    -10092665, -14354185, -17369285, -19331209, -20417762, -20790356, -20593618, -19955378,
    -18987144, -17784691, -16429068, -14987614, -13515227, -12055554, -10642327, -9300589,
    -8047960, -6895758, -5850111, -4912929, -4082795, -3355756, -2725998, -2186448, -1729240,
    -1346131, -1028825, -769215, -559574, -392687, -261938, -161357, -85634, -30117, 9241, 35914,
    52721, 62058, 65885]

/-! Each node is one kernel evaluation of `Igint` (`decide +kernel`). -/

theorem lo15_0 : okLo 15 (13 / 1024) 0 (tbl15.getD 0 0) = true := by decide +kernel
theorem lo15_1 : okLo 15 (13 / 1024) 1 (tbl15.getD 1 0) = true := by decide +kernel
theorem lo15_2 : okLo 15 (13 / 1024) 2 (tbl15.getD 2 0) = true := by decide +kernel
theorem lo15_3 : okLo 15 (13 / 1024) 3 (tbl15.getD 3 0) = true := by decide +kernel
theorem lo15_4 : okLo 15 (13 / 1024) 4 (tbl15.getD 4 0) = true := by decide +kernel
theorem lo15_5 : okLo 15 (13 / 1024) 5 (tbl15.getD 5 0) = true := by decide +kernel
theorem lo15_6 : okLo 15 (13 / 1024) 6 (tbl15.getD 6 0) = true := by decide +kernel
theorem lo15_7 : okLo 15 (13 / 1024) 7 (tbl15.getD 7 0) = true := by decide +kernel
theorem lo15_8 : okLo 15 (13 / 1024) 8 (tbl15.getD 8 0) = true := by decide +kernel
theorem lo15_9 : okLo 15 (13 / 1024) 9 (tbl15.getD 9 0) = true := by decide +kernel
theorem lo15_10 : okLo 15 (13 / 1024) 10 (tbl15.getD 10 0) = true := by decide +kernel
theorem lo15_11 : okLo 15 (13 / 1024) 11 (tbl15.getD 11 0) = true := by decide +kernel
theorem lo15_12 : okLo 15 (13 / 1024) 12 (tbl15.getD 12 0) = true := by decide +kernel
theorem lo15_13 : okLo 15 (13 / 1024) 13 (tbl15.getD 13 0) = true := by decide +kernel
theorem lo15_14 : okLo 15 (13 / 1024) 14 (tbl15.getD 14 0) = true := by decide +kernel
theorem lo15_15 : okLo 15 (13 / 1024) 15 (tbl15.getD 15 0) = true := by decide +kernel
theorem lo15_16 : okLo 15 (13 / 1024) 16 (tbl15.getD 16 0) = true := by decide +kernel
theorem lo15_17 : okLo 15 (13 / 1024) 17 (tbl15.getD 17 0) = true := by decide +kernel
theorem lo15_18 : okLo 15 (13 / 1024) 18 (tbl15.getD 18 0) = true := by decide +kernel
theorem lo15_19 : okLo 15 (13 / 1024) 19 (tbl15.getD 19 0) = true := by decide +kernel
theorem lo15_20 : okLo 15 (13 / 1024) 20 (tbl15.getD 20 0) = true := by decide +kernel
theorem lo15_21 : okLo 15 (13 / 1024) 21 (tbl15.getD 21 0) = true := by decide +kernel
theorem lo15_22 : okLo 15 (13 / 1024) 22 (tbl15.getD 22 0) = true := by decide +kernel
theorem lo15_23 : okLo 15 (13 / 1024) 23 (tbl15.getD 23 0) = true := by decide +kernel
theorem lo15_24 : okLo 15 (13 / 1024) 24 (tbl15.getD 24 0) = true := by decide +kernel
theorem lo15_25 : okLo 15 (13 / 1024) 25 (tbl15.getD 25 0) = true := by decide +kernel
theorem lo15_26 : okLo 15 (13 / 1024) 26 (tbl15.getD 26 0) = true := by decide +kernel
theorem lo15_27 : okLo 15 (13 / 1024) 27 (tbl15.getD 27 0) = true := by decide +kernel
theorem lo15_28 : okLo 15 (13 / 1024) 28 (tbl15.getD 28 0) = true := by decide +kernel
theorem lo15_29 : okLo 15 (13 / 1024) 29 (tbl15.getD 29 0) = true := by decide +kernel
theorem lo15_30 : okLo 15 (13 / 1024) 30 (tbl15.getD 30 0) = true := by decide +kernel
theorem lo15_31 : okLo 15 (13 / 1024) 31 (tbl15.getD 31 0) = true := by decide +kernel
theorem lo15_32 : okLo 15 (13 / 1024) 32 (tbl15.getD 32 0) = true := by decide +kernel
theorem lo15_33 : okLo 15 (13 / 1024) 33 (tbl15.getD 33 0) = true := by decide +kernel
theorem lo15_34 : okLo 15 (13 / 1024) 34 (tbl15.getD 34 0) = true := by decide +kernel
theorem lo15_35 : okLo 15 (13 / 1024) 35 (tbl15.getD 35 0) = true := by decide +kernel
theorem lo15_36 : okLo 15 (13 / 1024) 36 (tbl15.getD 36 0) = true := by decide +kernel
theorem lo15_37 : okLo 15 (13 / 1024) 37 (tbl15.getD 37 0) = true := by decide +kernel
theorem lo15_38 : okLo 15 (13 / 1024) 38 (tbl15.getD 38 0) = true := by decide +kernel
theorem lo15_39 : okLo 15 (13 / 1024) 39 (tbl15.getD 39 0) = true := by decide +kernel
theorem lo15_40 : okLo 15 (13 / 1024) 40 (tbl15.getD 40 0) = true := by decide +kernel
theorem lo15_41 : okLo 15 (13 / 1024) 41 (tbl15.getD 41 0) = true := by decide +kernel
theorem lo15_42 : okLo 15 (13 / 1024) 42 (tbl15.getD 42 0) = true := by decide +kernel
theorem lo15_43 : okLo 15 (13 / 1024) 43 (tbl15.getD 43 0) = true := by decide +kernel
theorem lo15_44 : okLo 15 (13 / 1024) 44 (tbl15.getD 44 0) = true := by decide +kernel
theorem lo15_45 : okLo 15 (13 / 1024) 45 (tbl15.getD 45 0) = true := by decide +kernel
theorem lo15_46 : okLo 15 (13 / 1024) 46 (tbl15.getD 46 0) = true := by decide +kernel
theorem lo15_47 : okLo 15 (13 / 1024) 47 (tbl15.getD 47 0) = true := by decide +kernel
theorem lo15_48 : okLo 15 (13 / 1024) 48 (tbl15.getD 48 0) = true := by decide +kernel
theorem lo15_49 : okLo 15 (13 / 1024) 49 (tbl15.getD 49 0) = true := by decide +kernel
theorem lo15_50 : okLo 15 (13 / 1024) 50 (tbl15.getD 50 0) = true := by decide +kernel
theorem lo15_51 : okLo 15 (13 / 1024) 51 (tbl15.getD 51 0) = true := by decide +kernel
theorem lo15_52 : okLo 15 (13 / 1024) 52 (tbl15.getD 52 0) = true := by decide +kernel
theorem lo15_53 : okLo 15 (13 / 1024) 53 (tbl15.getD 53 0) = true := by decide +kernel
theorem lo15_54 : okLo 15 (13 / 1024) 54 (tbl15.getD 54 0) = true := by decide +kernel
theorem lo15_55 : okLo 15 (13 / 1024) 55 (tbl15.getD 55 0) = true := by decide +kernel
theorem lo15_56 : okLo 15 (13 / 1024) 56 (tbl15.getD 56 0) = true := by decide +kernel
theorem lo15_57 : okLo 15 (13 / 1024) 57 (tbl15.getD 57 0) = true := by decide +kernel
theorem lo15_58 : okLo 15 (13 / 1024) 58 (tbl15.getD 58 0) = true := by decide +kernel
theorem lo15_59 : okLo 15 (13 / 1024) 59 (tbl15.getD 59 0) = true := by decide +kernel
theorem lo15_60 : okLo 15 (13 / 1024) 60 (tbl15.getD 60 0) = true := by decide +kernel
theorem lo15_61 : okLo 15 (13 / 1024) 61 (tbl15.getD 61 0) = true := by decide +kernel
theorem lo15_62 : okLo 15 (13 / 1024) 62 (tbl15.getD 62 0) = true := by decide +kernel
theorem lo15_63 : okLo 15 (13 / 1024) 63 (tbl15.getD 63 0) = true := by decide +kernel
theorem lo15_64 : okLo 15 (13 / 1024) 64 (tbl15.getD 64 0) = true := by decide +kernel
theorem lo15_65 : okLo 15 (13 / 1024) 65 (tbl15.getD 65 0) = true := by decide +kernel
theorem lo15_66 : okLo 15 (13 / 1024) 66 (tbl15.getD 66 0) = true := by decide +kernel
theorem lo15_67 : okLo 15 (13 / 1024) 67 (tbl15.getD 67 0) = true := by decide +kernel
theorem lo15_68 : okLo 15 (13 / 1024) 68 (tbl15.getD 68 0) = true := by decide +kernel
theorem lo15_69 : okLo 15 (13 / 1024) 69 (tbl15.getD 69 0) = true := by decide +kernel
theorem lo15_70 : okLo 15 (13 / 1024) 70 (tbl15.getD 70 0) = true := by decide +kernel
theorem lo15_71 : okLo 15 (13 / 1024) 71 (tbl15.getD 71 0) = true := by decide +kernel
theorem lo15_72 : okLo 15 (13 / 1024) 72 (tbl15.getD 72 0) = true := by decide +kernel
theorem lo15_73 : okLo 15 (13 / 1024) 73 (tbl15.getD 73 0) = true := by decide +kernel
theorem lo15_74 : okLo 15 (13 / 1024) 74 (tbl15.getD 74 0) = true := by decide +kernel
theorem lo15_75 : okLo 15 (13 / 1024) 75 (tbl15.getD 75 0) = true := by decide +kernel
theorem lo15_76 : okLo 15 (13 / 1024) 76 (tbl15.getD 76 0) = true := by decide +kernel
theorem lo15_77 : okLo 15 (13 / 1024) 77 (tbl15.getD 77 0) = true := by decide +kernel
theorem lo15_78 : okLo 15 (13 / 1024) 78 (tbl15.getD 78 0) = true := by decide +kernel
theorem lo15_79 : okLo 15 (13 / 1024) 79 (tbl15.getD 79 0) = true := by decide +kernel
theorem lo15_80 : okLo 15 (13 / 1024) 80 (tbl15.getD 80 0) = true := by decide +kernel
theorem lo15_81 : okLo 15 (13 / 1024) 81 (tbl15.getD 81 0) = true := by decide +kernel
theorem lo15_82 : okLo 15 (13 / 1024) 82 (tbl15.getD 82 0) = true := by decide +kernel
theorem lo15_83 : okLo 15 (13 / 1024) 83 (tbl15.getD 83 0) = true := by decide +kernel
theorem lo15_84 : okLo 15 (13 / 1024) 84 (tbl15.getD 84 0) = true := by decide +kernel
theorem lo15_85 : okLo 15 (13 / 1024) 85 (tbl15.getD 85 0) = true := by decide +kernel
theorem lo15_86 : okLo 15 (13 / 1024) 86 (tbl15.getD 86 0) = true := by decide +kernel
theorem lo15_87 : okLo 15 (13 / 1024) 87 (tbl15.getD 87 0) = true := by decide +kernel
theorem lo15_88 : okLo 15 (13 / 1024) 88 (tbl15.getD 88 0) = true := by decide +kernel
theorem lo15_89 : okLo 15 (13 / 1024) 89 (tbl15.getD 89 0) = true := by decide +kernel
theorem lo15_90 : okLo 15 (13 / 1024) 90 (tbl15.getD 90 0) = true := by decide +kernel
theorem lo15_91 : okLo 15 (13 / 1024) 91 (tbl15.getD 91 0) = true := by decide +kernel
theorem lo15_92 : okLo 15 (13 / 1024) 92 (tbl15.getD 92 0) = true := by decide +kernel
theorem lo15_93 : okLo 15 (13 / 1024) 93 (tbl15.getD 93 0) = true := by decide +kernel
theorem lo15_94 : okLo 15 (13 / 1024) 94 (tbl15.getD 94 0) = true := by decide +kernel
theorem lo15_95 : okLo 15 (13 / 1024) 95 (tbl15.getD 95 0) = true := by decide +kernel
theorem lo15_96 : okLo 15 (13 / 1024) 96 (tbl15.getD 96 0) = true := by decide +kernel
theorem lo15_97 : okLo 15 (13 / 1024) 97 (tbl15.getD 97 0) = true := by decide +kernel
theorem lo15_98 : okLo 15 (13 / 1024) 98 (tbl15.getD 98 0) = true := by decide +kernel
theorem lo15_99 : okLo 15 (13 / 1024) 99 (tbl15.getD 99 0) = true := by decide +kernel
theorem lo15_100 : okLo 15 (13 / 1024) 100 (tbl15.getD 100 0) = true := by decide +kernel
theorem lo15_101 : okLo 15 (13 / 1024) 101 (tbl15.getD 101 0) = true := by decide +kernel
theorem lo15_102 : okLo 15 (13 / 1024) 102 (tbl15.getD 102 0) = true := by decide +kernel
theorem lo15_103 : okLo 15 (13 / 1024) 103 (tbl15.getD 103 0) = true := by decide +kernel
theorem lo15_104 : okLo 15 (13 / 1024) 104 (tbl15.getD 104 0) = true := by decide +kernel
theorem lo15_105 : okLo 15 (13 / 1024) 105 (tbl15.getD 105 0) = true := by decide +kernel
theorem lo15_106 : okLo 15 (13 / 1024) 106 (tbl15.getD 106 0) = true := by decide +kernel
theorem lo15_107 : okLo 15 (13 / 1024) 107 (tbl15.getD 107 0) = true := by decide +kernel
theorem lo15_108 : okLo 15 (13 / 1024) 108 (tbl15.getD 108 0) = true := by decide +kernel
theorem lo15_109 : okLo 15 (13 / 1024) 109 (tbl15.getD 109 0) = true := by decide +kernel
theorem lo15_110 : okLo 15 (13 / 1024) 110 (tbl15.getD 110 0) = true := by decide +kernel
theorem lo15_111 : okLo 15 (13 / 1024) 111 (tbl15.getD 111 0) = true := by decide +kernel
theorem lo15_112 : okLo 15 (13 / 1024) 112 (tbl15.getD 112 0) = true := by decide +kernel
theorem lo15_113 : okLo 15 (13 / 1024) 113 (tbl15.getD 113 0) = true := by decide +kernel
theorem lo15_114 : okLo 15 (13 / 1024) 114 (tbl15.getD 114 0) = true := by decide +kernel
theorem lo15_115 : okLo 15 (13 / 1024) 115 (tbl15.getD 115 0) = true := by decide +kernel
theorem lo15_116 : okLo 15 (13 / 1024) 116 (tbl15.getD 116 0) = true := by decide +kernel
theorem lo15_117 : okLo 15 (13 / 1024) 117 (tbl15.getD 117 0) = true := by decide +kernel
theorem lo15_118 : okLo 15 (13 / 1024) 118 (tbl15.getD 118 0) = true := by decide +kernel
theorem lo15_119 : okLo 15 (13 / 1024) 119 (tbl15.getD 119 0) = true := by decide +kernel
theorem lo15_120 : okLo 15 (13 / 1024) 120 (tbl15.getD 120 0) = true := by decide +kernel
theorem lo15_121 : okLo 15 (13 / 1024) 121 (tbl15.getD 121 0) = true := by decide +kernel
theorem lo15_122 : okLo 15 (13 / 1024) 122 (tbl15.getD 122 0) = true := by decide +kernel
theorem lo15_123 : okLo 15 (13 / 1024) 123 (tbl15.getD 123 0) = true := by decide +kernel
theorem lo15_124 : okLo 15 (13 / 1024) 124 (tbl15.getD 124 0) = true := by decide +kernel
theorem lo15_125 : okLo 15 (13 / 1024) 125 (tbl15.getD 125 0) = true := by decide +kernel
theorem lo15_126 : okLo 15 (13 / 1024) 126 (tbl15.getD 126 0) = true := by decide +kernel
theorem lo15_127 : okLo 15 (13 / 1024) 127 (tbl15.getD 127 0) = true := by decide +kernel
theorem lo15_128 : okLo 15 (13 / 1024) 128 (tbl15.getD 128 0) = true := by decide +kernel

theorem hi14_0 : okHi 14 (13 / 1024) 0 (tbl14.getD 0 0) = true := by decide +kernel
theorem hi14_1 : okHi 14 (13 / 1024) 1 (tbl14.getD 1 0) = true := by decide +kernel
theorem hi14_2 : okHi 14 (13 / 1024) 2 (tbl14.getD 2 0) = true := by decide +kernel
theorem hi14_3 : okHi 14 (13 / 1024) 3 (tbl14.getD 3 0) = true := by decide +kernel
theorem hi14_4 : okHi 14 (13 / 1024) 4 (tbl14.getD 4 0) = true := by decide +kernel
theorem hi14_5 : okHi 14 (13 / 1024) 5 (tbl14.getD 5 0) = true := by decide +kernel
theorem hi14_6 : okHi 14 (13 / 1024) 6 (tbl14.getD 6 0) = true := by decide +kernel
theorem hi14_7 : okHi 14 (13 / 1024) 7 (tbl14.getD 7 0) = true := by decide +kernel
theorem hi14_8 : okHi 14 (13 / 1024) 8 (tbl14.getD 8 0) = true := by decide +kernel
theorem hi14_9 : okHi 14 (13 / 1024) 9 (tbl14.getD 9 0) = true := by decide +kernel
theorem hi14_10 : okHi 14 (13 / 1024) 10 (tbl14.getD 10 0) = true := by decide +kernel
theorem hi14_11 : okHi 14 (13 / 1024) 11 (tbl14.getD 11 0) = true := by decide +kernel
theorem hi14_12 : okHi 14 (13 / 1024) 12 (tbl14.getD 12 0) = true := by decide +kernel
theorem hi14_13 : okHi 14 (13 / 1024) 13 (tbl14.getD 13 0) = true := by decide +kernel
theorem hi14_14 : okHi 14 (13 / 1024) 14 (tbl14.getD 14 0) = true := by decide +kernel
theorem hi14_15 : okHi 14 (13 / 1024) 15 (tbl14.getD 15 0) = true := by decide +kernel
theorem hi14_16 : okHi 14 (13 / 1024) 16 (tbl14.getD 16 0) = true := by decide +kernel
theorem hi14_17 : okHi 14 (13 / 1024) 17 (tbl14.getD 17 0) = true := by decide +kernel
theorem hi14_18 : okHi 14 (13 / 1024) 18 (tbl14.getD 18 0) = true := by decide +kernel
theorem hi14_19 : okHi 14 (13 / 1024) 19 (tbl14.getD 19 0) = true := by decide +kernel
theorem hi14_20 : okHi 14 (13 / 1024) 20 (tbl14.getD 20 0) = true := by decide +kernel
theorem hi14_21 : okHi 14 (13 / 1024) 21 (tbl14.getD 21 0) = true := by decide +kernel
theorem hi14_22 : okHi 14 (13 / 1024) 22 (tbl14.getD 22 0) = true := by decide +kernel
theorem hi14_23 : okHi 14 (13 / 1024) 23 (tbl14.getD 23 0) = true := by decide +kernel
theorem hi14_24 : okHi 14 (13 / 1024) 24 (tbl14.getD 24 0) = true := by decide +kernel
theorem hi14_25 : okHi 14 (13 / 1024) 25 (tbl14.getD 25 0) = true := by decide +kernel
theorem hi14_26 : okHi 14 (13 / 1024) 26 (tbl14.getD 26 0) = true := by decide +kernel
theorem hi14_27 : okHi 14 (13 / 1024) 27 (tbl14.getD 27 0) = true := by decide +kernel
theorem hi14_28 : okHi 14 (13 / 1024) 28 (tbl14.getD 28 0) = true := by decide +kernel
theorem hi14_29 : okHi 14 (13 / 1024) 29 (tbl14.getD 29 0) = true := by decide +kernel
theorem hi14_30 : okHi 14 (13 / 1024) 30 (tbl14.getD 30 0) = true := by decide +kernel
theorem hi14_31 : okHi 14 (13 / 1024) 31 (tbl14.getD 31 0) = true := by decide +kernel
theorem hi14_32 : okHi 14 (13 / 1024) 32 (tbl14.getD 32 0) = true := by decide +kernel
theorem hi14_33 : okHi 14 (13 / 1024) 33 (tbl14.getD 33 0) = true := by decide +kernel
theorem hi14_34 : okHi 14 (13 / 1024) 34 (tbl14.getD 34 0) = true := by decide +kernel
theorem hi14_35 : okHi 14 (13 / 1024) 35 (tbl14.getD 35 0) = true := by decide +kernel
theorem hi14_36 : okHi 14 (13 / 1024) 36 (tbl14.getD 36 0) = true := by decide +kernel
theorem hi14_37 : okHi 14 (13 / 1024) 37 (tbl14.getD 37 0) = true := by decide +kernel
theorem hi14_38 : okHi 14 (13 / 1024) 38 (tbl14.getD 38 0) = true := by decide +kernel
theorem hi14_39 : okHi 14 (13 / 1024) 39 (tbl14.getD 39 0) = true := by decide +kernel
theorem hi14_40 : okHi 14 (13 / 1024) 40 (tbl14.getD 40 0) = true := by decide +kernel
theorem hi14_41 : okHi 14 (13 / 1024) 41 (tbl14.getD 41 0) = true := by decide +kernel
theorem hi14_42 : okHi 14 (13 / 1024) 42 (tbl14.getD 42 0) = true := by decide +kernel
theorem hi14_43 : okHi 14 (13 / 1024) 43 (tbl14.getD 43 0) = true := by decide +kernel
theorem hi14_44 : okHi 14 (13 / 1024) 44 (tbl14.getD 44 0) = true := by decide +kernel
theorem hi14_45 : okHi 14 (13 / 1024) 45 (tbl14.getD 45 0) = true := by decide +kernel
theorem hi14_46 : okHi 14 (13 / 1024) 46 (tbl14.getD 46 0) = true := by decide +kernel
theorem hi14_47 : okHi 14 (13 / 1024) 47 (tbl14.getD 47 0) = true := by decide +kernel
theorem hi14_48 : okHi 14 (13 / 1024) 48 (tbl14.getD 48 0) = true := by decide +kernel
theorem hi14_49 : okHi 14 (13 / 1024) 49 (tbl14.getD 49 0) = true := by decide +kernel
theorem hi14_50 : okHi 14 (13 / 1024) 50 (tbl14.getD 50 0) = true := by decide +kernel
theorem hi14_51 : okHi 14 (13 / 1024) 51 (tbl14.getD 51 0) = true := by decide +kernel
theorem hi14_52 : okHi 14 (13 / 1024) 52 (tbl14.getD 52 0) = true := by decide +kernel
theorem hi14_53 : okHi 14 (13 / 1024) 53 (tbl14.getD 53 0) = true := by decide +kernel
theorem hi14_54 : okHi 14 (13 / 1024) 54 (tbl14.getD 54 0) = true := by decide +kernel
theorem hi14_55 : okHi 14 (13 / 1024) 55 (tbl14.getD 55 0) = true := by decide +kernel
theorem hi14_56 : okHi 14 (13 / 1024) 56 (tbl14.getD 56 0) = true := by decide +kernel
theorem hi14_57 : okHi 14 (13 / 1024) 57 (tbl14.getD 57 0) = true := by decide +kernel
theorem hi14_58 : okHi 14 (13 / 1024) 58 (tbl14.getD 58 0) = true := by decide +kernel
theorem hi14_59 : okHi 14 (13 / 1024) 59 (tbl14.getD 59 0) = true := by decide +kernel
theorem hi14_60 : okHi 14 (13 / 1024) 60 (tbl14.getD 60 0) = true := by decide +kernel
theorem hi14_61 : okHi 14 (13 / 1024) 61 (tbl14.getD 61 0) = true := by decide +kernel
theorem hi14_62 : okHi 14 (13 / 1024) 62 (tbl14.getD 62 0) = true := by decide +kernel
theorem hi14_63 : okHi 14 (13 / 1024) 63 (tbl14.getD 63 0) = true := by decide +kernel
theorem hi14_64 : okHi 14 (13 / 1024) 64 (tbl14.getD 64 0) = true := by decide +kernel
theorem hi14_65 : okHi 14 (13 / 1024) 65 (tbl14.getD 65 0) = true := by decide +kernel
theorem hi14_66 : okHi 14 (13 / 1024) 66 (tbl14.getD 66 0) = true := by decide +kernel
theorem hi14_67 : okHi 14 (13 / 1024) 67 (tbl14.getD 67 0) = true := by decide +kernel
theorem hi14_68 : okHi 14 (13 / 1024) 68 (tbl14.getD 68 0) = true := by decide +kernel
theorem hi14_69 : okHi 14 (13 / 1024) 69 (tbl14.getD 69 0) = true := by decide +kernel
theorem hi14_70 : okHi 14 (13 / 1024) 70 (tbl14.getD 70 0) = true := by decide +kernel
theorem hi14_71 : okHi 14 (13 / 1024) 71 (tbl14.getD 71 0) = true := by decide +kernel
theorem hi14_72 : okHi 14 (13 / 1024) 72 (tbl14.getD 72 0) = true := by decide +kernel
theorem hi14_73 : okHi 14 (13 / 1024) 73 (tbl14.getD 73 0) = true := by decide +kernel
theorem hi14_74 : okHi 14 (13 / 1024) 74 (tbl14.getD 74 0) = true := by decide +kernel
theorem hi14_75 : okHi 14 (13 / 1024) 75 (tbl14.getD 75 0) = true := by decide +kernel
theorem hi14_76 : okHi 14 (13 / 1024) 76 (tbl14.getD 76 0) = true := by decide +kernel
theorem hi14_77 : okHi 14 (13 / 1024) 77 (tbl14.getD 77 0) = true := by decide +kernel
theorem hi14_78 : okHi 14 (13 / 1024) 78 (tbl14.getD 78 0) = true := by decide +kernel
theorem hi14_79 : okHi 14 (13 / 1024) 79 (tbl14.getD 79 0) = true := by decide +kernel
theorem hi14_80 : okHi 14 (13 / 1024) 80 (tbl14.getD 80 0) = true := by decide +kernel
theorem hi14_81 : okHi 14 (13 / 1024) 81 (tbl14.getD 81 0) = true := by decide +kernel
theorem hi14_82 : okHi 14 (13 / 1024) 82 (tbl14.getD 82 0) = true := by decide +kernel
theorem hi14_83 : okHi 14 (13 / 1024) 83 (tbl14.getD 83 0) = true := by decide +kernel
theorem hi14_84 : okHi 14 (13 / 1024) 84 (tbl14.getD 84 0) = true := by decide +kernel
theorem hi14_85 : okHi 14 (13 / 1024) 85 (tbl14.getD 85 0) = true := by decide +kernel
theorem hi14_86 : okHi 14 (13 / 1024) 86 (tbl14.getD 86 0) = true := by decide +kernel
theorem hi14_87 : okHi 14 (13 / 1024) 87 (tbl14.getD 87 0) = true := by decide +kernel
theorem hi14_88 : okHi 14 (13 / 1024) 88 (tbl14.getD 88 0) = true := by decide +kernel
theorem hi14_89 : okHi 14 (13 / 1024) 89 (tbl14.getD 89 0) = true := by decide +kernel
theorem hi14_90 : okHi 14 (13 / 1024) 90 (tbl14.getD 90 0) = true := by decide +kernel
theorem hi14_91 : okHi 14 (13 / 1024) 91 (tbl14.getD 91 0) = true := by decide +kernel
theorem hi14_92 : okHi 14 (13 / 1024) 92 (tbl14.getD 92 0) = true := by decide +kernel
theorem hi14_93 : okHi 14 (13 / 1024) 93 (tbl14.getD 93 0) = true := by decide +kernel
theorem hi14_94 : okHi 14 (13 / 1024) 94 (tbl14.getD 94 0) = true := by decide +kernel
theorem hi14_95 : okHi 14 (13 / 1024) 95 (tbl14.getD 95 0) = true := by decide +kernel
theorem hi14_96 : okHi 14 (13 / 1024) 96 (tbl14.getD 96 0) = true := by decide +kernel
theorem hi14_97 : okHi 14 (13 / 1024) 97 (tbl14.getD 97 0) = true := by decide +kernel
theorem hi14_98 : okHi 14 (13 / 1024) 98 (tbl14.getD 98 0) = true := by decide +kernel
theorem hi14_99 : okHi 14 (13 / 1024) 99 (tbl14.getD 99 0) = true := by decide +kernel
theorem hi14_100 : okHi 14 (13 / 1024) 100 (tbl14.getD 100 0) = true := by decide +kernel
theorem hi14_101 : okHi 14 (13 / 1024) 101 (tbl14.getD 101 0) = true := by decide +kernel
theorem hi14_102 : okHi 14 (13 / 1024) 102 (tbl14.getD 102 0) = true := by decide +kernel
theorem hi14_103 : okHi 14 (13 / 1024) 103 (tbl14.getD 103 0) = true := by decide +kernel
theorem hi14_104 : okHi 14 (13 / 1024) 104 (tbl14.getD 104 0) = true := by decide +kernel
theorem hi14_105 : okHi 14 (13 / 1024) 105 (tbl14.getD 105 0) = true := by decide +kernel
theorem hi14_106 : okHi 14 (13 / 1024) 106 (tbl14.getD 106 0) = true := by decide +kernel
theorem hi14_107 : okHi 14 (13 / 1024) 107 (tbl14.getD 107 0) = true := by decide +kernel
theorem hi14_108 : okHi 14 (13 / 1024) 108 (tbl14.getD 108 0) = true := by decide +kernel
theorem hi14_109 : okHi 14 (13 / 1024) 109 (tbl14.getD 109 0) = true := by decide +kernel
theorem hi14_110 : okHi 14 (13 / 1024) 110 (tbl14.getD 110 0) = true := by decide +kernel
theorem hi14_111 : okHi 14 (13 / 1024) 111 (tbl14.getD 111 0) = true := by decide +kernel
theorem hi14_112 : okHi 14 (13 / 1024) 112 (tbl14.getD 112 0) = true := by decide +kernel
theorem hi14_113 : okHi 14 (13 / 1024) 113 (tbl14.getD 113 0) = true := by decide +kernel
theorem hi14_114 : okHi 14 (13 / 1024) 114 (tbl14.getD 114 0) = true := by decide +kernel
theorem hi14_115 : okHi 14 (13 / 1024) 115 (tbl14.getD 115 0) = true := by decide +kernel
theorem hi14_116 : okHi 14 (13 / 1024) 116 (tbl14.getD 116 0) = true := by decide +kernel
theorem hi14_117 : okHi 14 (13 / 1024) 117 (tbl14.getD 117 0) = true := by decide +kernel
theorem hi14_118 : okHi 14 (13 / 1024) 118 (tbl14.getD 118 0) = true := by decide +kernel
theorem hi14_119 : okHi 14 (13 / 1024) 119 (tbl14.getD 119 0) = true := by decide +kernel
theorem hi14_120 : okHi 14 (13 / 1024) 120 (tbl14.getD 120 0) = true := by decide +kernel
theorem hi14_121 : okHi 14 (13 / 1024) 121 (tbl14.getD 121 0) = true := by decide +kernel
theorem hi14_122 : okHi 14 (13 / 1024) 122 (tbl14.getD 122 0) = true := by decide +kernel
theorem hi14_123 : okHi 14 (13 / 1024) 123 (tbl14.getD 123 0) = true := by decide +kernel
theorem hi14_124 : okHi 14 (13 / 1024) 124 (tbl14.getD 124 0) = true := by decide +kernel
theorem hi14_125 : okHi 14 (13 / 1024) 125 (tbl14.getD 125 0) = true := by decide +kernel
theorem hi14_126 : okHi 14 (13 / 1024) 126 (tbl14.getD 126 0) = true := by decide +kernel
theorem hi14_127 : okHi 14 (13 / 1024) 127 (tbl14.getD 127 0) = true := by decide +kernel
theorem hi14_128 : okHi 14 (13 / 1024) 128 (tbl14.getD 128 0) = true := by decide +kernel

/-- All 129 nodes at `t = 15`. -/
theorem chk15 : chkLo 15 (13 / 1024) tbl15 0 129 = true := by
  refine chkLo_cons _ _ _ 0 128 lo15_0 ?_
  refine chkLo_cons _ _ _ 1 127 lo15_1 ?_
  refine chkLo_cons _ _ _ 2 126 lo15_2 ?_
  refine chkLo_cons _ _ _ 3 125 lo15_3 ?_
  refine chkLo_cons _ _ _ 4 124 lo15_4 ?_
  refine chkLo_cons _ _ _ 5 123 lo15_5 ?_
  refine chkLo_cons _ _ _ 6 122 lo15_6 ?_
  refine chkLo_cons _ _ _ 7 121 lo15_7 ?_
  refine chkLo_cons _ _ _ 8 120 lo15_8 ?_
  refine chkLo_cons _ _ _ 9 119 lo15_9 ?_
  refine chkLo_cons _ _ _ 10 118 lo15_10 ?_
  refine chkLo_cons _ _ _ 11 117 lo15_11 ?_
  refine chkLo_cons _ _ _ 12 116 lo15_12 ?_
  refine chkLo_cons _ _ _ 13 115 lo15_13 ?_
  refine chkLo_cons _ _ _ 14 114 lo15_14 ?_
  refine chkLo_cons _ _ _ 15 113 lo15_15 ?_
  refine chkLo_cons _ _ _ 16 112 lo15_16 ?_
  refine chkLo_cons _ _ _ 17 111 lo15_17 ?_
  refine chkLo_cons _ _ _ 18 110 lo15_18 ?_
  refine chkLo_cons _ _ _ 19 109 lo15_19 ?_
  refine chkLo_cons _ _ _ 20 108 lo15_20 ?_
  refine chkLo_cons _ _ _ 21 107 lo15_21 ?_
  refine chkLo_cons _ _ _ 22 106 lo15_22 ?_
  refine chkLo_cons _ _ _ 23 105 lo15_23 ?_
  refine chkLo_cons _ _ _ 24 104 lo15_24 ?_
  refine chkLo_cons _ _ _ 25 103 lo15_25 ?_
  refine chkLo_cons _ _ _ 26 102 lo15_26 ?_
  refine chkLo_cons _ _ _ 27 101 lo15_27 ?_
  refine chkLo_cons _ _ _ 28 100 lo15_28 ?_
  refine chkLo_cons _ _ _ 29 99 lo15_29 ?_
  refine chkLo_cons _ _ _ 30 98 lo15_30 ?_
  refine chkLo_cons _ _ _ 31 97 lo15_31 ?_
  refine chkLo_cons _ _ _ 32 96 lo15_32 ?_
  refine chkLo_cons _ _ _ 33 95 lo15_33 ?_
  refine chkLo_cons _ _ _ 34 94 lo15_34 ?_
  refine chkLo_cons _ _ _ 35 93 lo15_35 ?_
  refine chkLo_cons _ _ _ 36 92 lo15_36 ?_
  refine chkLo_cons _ _ _ 37 91 lo15_37 ?_
  refine chkLo_cons _ _ _ 38 90 lo15_38 ?_
  refine chkLo_cons _ _ _ 39 89 lo15_39 ?_
  refine chkLo_cons _ _ _ 40 88 lo15_40 ?_
  refine chkLo_cons _ _ _ 41 87 lo15_41 ?_
  refine chkLo_cons _ _ _ 42 86 lo15_42 ?_
  refine chkLo_cons _ _ _ 43 85 lo15_43 ?_
  refine chkLo_cons _ _ _ 44 84 lo15_44 ?_
  refine chkLo_cons _ _ _ 45 83 lo15_45 ?_
  refine chkLo_cons _ _ _ 46 82 lo15_46 ?_
  refine chkLo_cons _ _ _ 47 81 lo15_47 ?_
  refine chkLo_cons _ _ _ 48 80 lo15_48 ?_
  refine chkLo_cons _ _ _ 49 79 lo15_49 ?_
  refine chkLo_cons _ _ _ 50 78 lo15_50 ?_
  refine chkLo_cons _ _ _ 51 77 lo15_51 ?_
  refine chkLo_cons _ _ _ 52 76 lo15_52 ?_
  refine chkLo_cons _ _ _ 53 75 lo15_53 ?_
  refine chkLo_cons _ _ _ 54 74 lo15_54 ?_
  refine chkLo_cons _ _ _ 55 73 lo15_55 ?_
  refine chkLo_cons _ _ _ 56 72 lo15_56 ?_
  refine chkLo_cons _ _ _ 57 71 lo15_57 ?_
  refine chkLo_cons _ _ _ 58 70 lo15_58 ?_
  refine chkLo_cons _ _ _ 59 69 lo15_59 ?_
  refine chkLo_cons _ _ _ 60 68 lo15_60 ?_
  refine chkLo_cons _ _ _ 61 67 lo15_61 ?_
  refine chkLo_cons _ _ _ 62 66 lo15_62 ?_
  refine chkLo_cons _ _ _ 63 65 lo15_63 ?_
  refine chkLo_cons _ _ _ 64 64 lo15_64 ?_
  refine chkLo_cons _ _ _ 65 63 lo15_65 ?_
  refine chkLo_cons _ _ _ 66 62 lo15_66 ?_
  refine chkLo_cons _ _ _ 67 61 lo15_67 ?_
  refine chkLo_cons _ _ _ 68 60 lo15_68 ?_
  refine chkLo_cons _ _ _ 69 59 lo15_69 ?_
  refine chkLo_cons _ _ _ 70 58 lo15_70 ?_
  refine chkLo_cons _ _ _ 71 57 lo15_71 ?_
  refine chkLo_cons _ _ _ 72 56 lo15_72 ?_
  refine chkLo_cons _ _ _ 73 55 lo15_73 ?_
  refine chkLo_cons _ _ _ 74 54 lo15_74 ?_
  refine chkLo_cons _ _ _ 75 53 lo15_75 ?_
  refine chkLo_cons _ _ _ 76 52 lo15_76 ?_
  refine chkLo_cons _ _ _ 77 51 lo15_77 ?_
  refine chkLo_cons _ _ _ 78 50 lo15_78 ?_
  refine chkLo_cons _ _ _ 79 49 lo15_79 ?_
  refine chkLo_cons _ _ _ 80 48 lo15_80 ?_
  refine chkLo_cons _ _ _ 81 47 lo15_81 ?_
  refine chkLo_cons _ _ _ 82 46 lo15_82 ?_
  refine chkLo_cons _ _ _ 83 45 lo15_83 ?_
  refine chkLo_cons _ _ _ 84 44 lo15_84 ?_
  refine chkLo_cons _ _ _ 85 43 lo15_85 ?_
  refine chkLo_cons _ _ _ 86 42 lo15_86 ?_
  refine chkLo_cons _ _ _ 87 41 lo15_87 ?_
  refine chkLo_cons _ _ _ 88 40 lo15_88 ?_
  refine chkLo_cons _ _ _ 89 39 lo15_89 ?_
  refine chkLo_cons _ _ _ 90 38 lo15_90 ?_
  refine chkLo_cons _ _ _ 91 37 lo15_91 ?_
  refine chkLo_cons _ _ _ 92 36 lo15_92 ?_
  refine chkLo_cons _ _ _ 93 35 lo15_93 ?_
  refine chkLo_cons _ _ _ 94 34 lo15_94 ?_
  refine chkLo_cons _ _ _ 95 33 lo15_95 ?_
  refine chkLo_cons _ _ _ 96 32 lo15_96 ?_
  refine chkLo_cons _ _ _ 97 31 lo15_97 ?_
  refine chkLo_cons _ _ _ 98 30 lo15_98 ?_
  refine chkLo_cons _ _ _ 99 29 lo15_99 ?_
  refine chkLo_cons _ _ _ 100 28 lo15_100 ?_
  refine chkLo_cons _ _ _ 101 27 lo15_101 ?_
  refine chkLo_cons _ _ _ 102 26 lo15_102 ?_
  refine chkLo_cons _ _ _ 103 25 lo15_103 ?_
  refine chkLo_cons _ _ _ 104 24 lo15_104 ?_
  refine chkLo_cons _ _ _ 105 23 lo15_105 ?_
  refine chkLo_cons _ _ _ 106 22 lo15_106 ?_
  refine chkLo_cons _ _ _ 107 21 lo15_107 ?_
  refine chkLo_cons _ _ _ 108 20 lo15_108 ?_
  refine chkLo_cons _ _ _ 109 19 lo15_109 ?_
  refine chkLo_cons _ _ _ 110 18 lo15_110 ?_
  refine chkLo_cons _ _ _ 111 17 lo15_111 ?_
  refine chkLo_cons _ _ _ 112 16 lo15_112 ?_
  refine chkLo_cons _ _ _ 113 15 lo15_113 ?_
  refine chkLo_cons _ _ _ 114 14 lo15_114 ?_
  refine chkLo_cons _ _ _ 115 13 lo15_115 ?_
  refine chkLo_cons _ _ _ 116 12 lo15_116 ?_
  refine chkLo_cons _ _ _ 117 11 lo15_117 ?_
  refine chkLo_cons _ _ _ 118 10 lo15_118 ?_
  refine chkLo_cons _ _ _ 119 9 lo15_119 ?_
  refine chkLo_cons _ _ _ 120 8 lo15_120 ?_
  refine chkLo_cons _ _ _ 121 7 lo15_121 ?_
  refine chkLo_cons _ _ _ 122 6 lo15_122 ?_
  refine chkLo_cons _ _ _ 123 5 lo15_123 ?_
  refine chkLo_cons _ _ _ 124 4 lo15_124 ?_
  refine chkLo_cons _ _ _ 125 3 lo15_125 ?_
  refine chkLo_cons _ _ _ 126 2 lo15_126 ?_
  refine chkLo_cons _ _ _ 127 1 lo15_127 ?_
  exact chkLo_cons _ _ _ 128 0 lo15_128 rfl

/-- All 129 nodes at `t = 14`. -/
theorem chk14 : chkHi 14 (13 / 1024) tbl14 0 129 = true := by
  refine chkHi_cons _ _ _ 0 128 hi14_0 ?_
  refine chkHi_cons _ _ _ 1 127 hi14_1 ?_
  refine chkHi_cons _ _ _ 2 126 hi14_2 ?_
  refine chkHi_cons _ _ _ 3 125 hi14_3 ?_
  refine chkHi_cons _ _ _ 4 124 hi14_4 ?_
  refine chkHi_cons _ _ _ 5 123 hi14_5 ?_
  refine chkHi_cons _ _ _ 6 122 hi14_6 ?_
  refine chkHi_cons _ _ _ 7 121 hi14_7 ?_
  refine chkHi_cons _ _ _ 8 120 hi14_8 ?_
  refine chkHi_cons _ _ _ 9 119 hi14_9 ?_
  refine chkHi_cons _ _ _ 10 118 hi14_10 ?_
  refine chkHi_cons _ _ _ 11 117 hi14_11 ?_
  refine chkHi_cons _ _ _ 12 116 hi14_12 ?_
  refine chkHi_cons _ _ _ 13 115 hi14_13 ?_
  refine chkHi_cons _ _ _ 14 114 hi14_14 ?_
  refine chkHi_cons _ _ _ 15 113 hi14_15 ?_
  refine chkHi_cons _ _ _ 16 112 hi14_16 ?_
  refine chkHi_cons _ _ _ 17 111 hi14_17 ?_
  refine chkHi_cons _ _ _ 18 110 hi14_18 ?_
  refine chkHi_cons _ _ _ 19 109 hi14_19 ?_
  refine chkHi_cons _ _ _ 20 108 hi14_20 ?_
  refine chkHi_cons _ _ _ 21 107 hi14_21 ?_
  refine chkHi_cons _ _ _ 22 106 hi14_22 ?_
  refine chkHi_cons _ _ _ 23 105 hi14_23 ?_
  refine chkHi_cons _ _ _ 24 104 hi14_24 ?_
  refine chkHi_cons _ _ _ 25 103 hi14_25 ?_
  refine chkHi_cons _ _ _ 26 102 hi14_26 ?_
  refine chkHi_cons _ _ _ 27 101 hi14_27 ?_
  refine chkHi_cons _ _ _ 28 100 hi14_28 ?_
  refine chkHi_cons _ _ _ 29 99 hi14_29 ?_
  refine chkHi_cons _ _ _ 30 98 hi14_30 ?_
  refine chkHi_cons _ _ _ 31 97 hi14_31 ?_
  refine chkHi_cons _ _ _ 32 96 hi14_32 ?_
  refine chkHi_cons _ _ _ 33 95 hi14_33 ?_
  refine chkHi_cons _ _ _ 34 94 hi14_34 ?_
  refine chkHi_cons _ _ _ 35 93 hi14_35 ?_
  refine chkHi_cons _ _ _ 36 92 hi14_36 ?_
  refine chkHi_cons _ _ _ 37 91 hi14_37 ?_
  refine chkHi_cons _ _ _ 38 90 hi14_38 ?_
  refine chkHi_cons _ _ _ 39 89 hi14_39 ?_
  refine chkHi_cons _ _ _ 40 88 hi14_40 ?_
  refine chkHi_cons _ _ _ 41 87 hi14_41 ?_
  refine chkHi_cons _ _ _ 42 86 hi14_42 ?_
  refine chkHi_cons _ _ _ 43 85 hi14_43 ?_
  refine chkHi_cons _ _ _ 44 84 hi14_44 ?_
  refine chkHi_cons _ _ _ 45 83 hi14_45 ?_
  refine chkHi_cons _ _ _ 46 82 hi14_46 ?_
  refine chkHi_cons _ _ _ 47 81 hi14_47 ?_
  refine chkHi_cons _ _ _ 48 80 hi14_48 ?_
  refine chkHi_cons _ _ _ 49 79 hi14_49 ?_
  refine chkHi_cons _ _ _ 50 78 hi14_50 ?_
  refine chkHi_cons _ _ _ 51 77 hi14_51 ?_
  refine chkHi_cons _ _ _ 52 76 hi14_52 ?_
  refine chkHi_cons _ _ _ 53 75 hi14_53 ?_
  refine chkHi_cons _ _ _ 54 74 hi14_54 ?_
  refine chkHi_cons _ _ _ 55 73 hi14_55 ?_
  refine chkHi_cons _ _ _ 56 72 hi14_56 ?_
  refine chkHi_cons _ _ _ 57 71 hi14_57 ?_
  refine chkHi_cons _ _ _ 58 70 hi14_58 ?_
  refine chkHi_cons _ _ _ 59 69 hi14_59 ?_
  refine chkHi_cons _ _ _ 60 68 hi14_60 ?_
  refine chkHi_cons _ _ _ 61 67 hi14_61 ?_
  refine chkHi_cons _ _ _ 62 66 hi14_62 ?_
  refine chkHi_cons _ _ _ 63 65 hi14_63 ?_
  refine chkHi_cons _ _ _ 64 64 hi14_64 ?_
  refine chkHi_cons _ _ _ 65 63 hi14_65 ?_
  refine chkHi_cons _ _ _ 66 62 hi14_66 ?_
  refine chkHi_cons _ _ _ 67 61 hi14_67 ?_
  refine chkHi_cons _ _ _ 68 60 hi14_68 ?_
  refine chkHi_cons _ _ _ 69 59 hi14_69 ?_
  refine chkHi_cons _ _ _ 70 58 hi14_70 ?_
  refine chkHi_cons _ _ _ 71 57 hi14_71 ?_
  refine chkHi_cons _ _ _ 72 56 hi14_72 ?_
  refine chkHi_cons _ _ _ 73 55 hi14_73 ?_
  refine chkHi_cons _ _ _ 74 54 hi14_74 ?_
  refine chkHi_cons _ _ _ 75 53 hi14_75 ?_
  refine chkHi_cons _ _ _ 76 52 hi14_76 ?_
  refine chkHi_cons _ _ _ 77 51 hi14_77 ?_
  refine chkHi_cons _ _ _ 78 50 hi14_78 ?_
  refine chkHi_cons _ _ _ 79 49 hi14_79 ?_
  refine chkHi_cons _ _ _ 80 48 hi14_80 ?_
  refine chkHi_cons _ _ _ 81 47 hi14_81 ?_
  refine chkHi_cons _ _ _ 82 46 hi14_82 ?_
  refine chkHi_cons _ _ _ 83 45 hi14_83 ?_
  refine chkHi_cons _ _ _ 84 44 hi14_84 ?_
  refine chkHi_cons _ _ _ 85 43 hi14_85 ?_
  refine chkHi_cons _ _ _ 86 42 hi14_86 ?_
  refine chkHi_cons _ _ _ 87 41 hi14_87 ?_
  refine chkHi_cons _ _ _ 88 40 hi14_88 ?_
  refine chkHi_cons _ _ _ 89 39 hi14_89 ?_
  refine chkHi_cons _ _ _ 90 38 hi14_90 ?_
  refine chkHi_cons _ _ _ 91 37 hi14_91 ?_
  refine chkHi_cons _ _ _ 92 36 hi14_92 ?_
  refine chkHi_cons _ _ _ 93 35 hi14_93 ?_
  refine chkHi_cons _ _ _ 94 34 hi14_94 ?_
  refine chkHi_cons _ _ _ 95 33 hi14_95 ?_
  refine chkHi_cons _ _ _ 96 32 hi14_96 ?_
  refine chkHi_cons _ _ _ 97 31 hi14_97 ?_
  refine chkHi_cons _ _ _ 98 30 hi14_98 ?_
  refine chkHi_cons _ _ _ 99 29 hi14_99 ?_
  refine chkHi_cons _ _ _ 100 28 hi14_100 ?_
  refine chkHi_cons _ _ _ 101 27 hi14_101 ?_
  refine chkHi_cons _ _ _ 102 26 hi14_102 ?_
  refine chkHi_cons _ _ _ 103 25 hi14_103 ?_
  refine chkHi_cons _ _ _ 104 24 hi14_104 ?_
  refine chkHi_cons _ _ _ 105 23 hi14_105 ?_
  refine chkHi_cons _ _ _ 106 22 hi14_106 ?_
  refine chkHi_cons _ _ _ 107 21 hi14_107 ?_
  refine chkHi_cons _ _ _ 108 20 hi14_108 ?_
  refine chkHi_cons _ _ _ 109 19 hi14_109 ?_
  refine chkHi_cons _ _ _ 110 18 hi14_110 ?_
  refine chkHi_cons _ _ _ 111 17 hi14_111 ?_
  refine chkHi_cons _ _ _ 112 16 hi14_112 ?_
  refine chkHi_cons _ _ _ 113 15 hi14_113 ?_
  refine chkHi_cons _ _ _ 114 14 hi14_114 ?_
  refine chkHi_cons _ _ _ 115 13 hi14_115 ?_
  refine chkHi_cons _ _ _ 116 12 hi14_116 ?_
  refine chkHi_cons _ _ _ 117 11 hi14_117 ?_
  refine chkHi_cons _ _ _ 118 10 hi14_118 ?_
  refine chkHi_cons _ _ _ 119 9 hi14_119 ?_
  refine chkHi_cons _ _ _ 120 8 hi14_120 ?_
  refine chkHi_cons _ _ _ 121 7 hi14_121 ?_
  refine chkHi_cons _ _ _ 122 6 hi14_122 ?_
  refine chkHi_cons _ _ _ 123 5 hi14_123 ?_
  refine chkHi_cons _ _ _ 124 4 hi14_124 ?_
  refine chkHi_cons _ _ _ 125 3 hi14_125 ?_
  refine chkHi_cons _ _ _ 126 2 hi14_126 ?_
  refine chkHi_cons _ _ _ 127 1 hi14_127 ?_
  exact chkHi_cons _ _ _ 128 0 hi14_128 rfl

theorem g_eq : ((13 / 1024 : ℚ) : ℝ) = ((13 / 512 : ℚ) : ℝ) / 2 := by push_cast; norm_num

/-- Certified node lower bounds for `gint 15`. -/
theorem nodes15 (j : ℕ) (hj : j ≤ 2 * 64) :
    ((tv tbl15 j : ℚ) : ℝ) ≤ gint 15 ((j : ℝ) * (((13 / 512 : ℚ) : ℝ) / 2)) := by
  have h := chkLo_sound 15 (13 / 1024) tbl15 (by norm_num) 0 129 chk15 j (Nat.zero_le _)
    (by omega)
  rw [g_eq, show ((15 : ℚ) : ℝ) = 15 by norm_num] at h
  exact h

/-- Certified node upper bounds for `gint 14`. -/
theorem nodes14 (j : ℕ) (hj : j ≤ 2 * 64) :
    gint 14 ((j : ℝ) * (((13 / 512 : ℚ) : ℝ) / 2)) ≤ ((tv tbl14 j : ℚ) : ℝ) := by
  have h := chkHi_sound 14 (13 / 1024) tbl14 (by norm_num) 0 129 chk14 j (Nat.zero_le _)
    (by omega)
  rw [g_eq, show ((14 : ℚ) : ℝ) = 14 by norm_num] at h
  exact h

/-- The rational comparison at `t = 15` (threshold + error < certified Simpson lower sum). -/
theorem q15 : (1 / 2 / (1 / 4 + 15 ^ 2) + (718 * (13 / 8) ^ 5 / (720 * 64 ^ 4) + 6 / 100000000)
    : ℚ) < 13 / 512 / 6 * S3 (tv tbl15) 64 := by
  decide +kernel

/-- The rational comparison at `t = 14` (certified Simpson upper sum + error < threshold). -/
theorem q14 : 13 / 512 / 6 * S3 (tv tbl14) 64 + (604 * (13 / 8) ^ 5 / (720 * 64 ^ 4)
    + 6 / 100000000) < (1 / 2 / (1 / 4 + 14 ^ 2) : ℚ) := by
  decide +kernel

/-- **`Ξ(15) < 0`**, kernel-checked (beyond Rocq; the Rocq file proves no sign). -/
theorem xir_15_neg : xir 15 < 0 := by
  have HE := ReTC_simpson_64 15 718 M4fin_15
  have HS := ssum_ge_of_nodes (gint 15) (13 / 512) (by norm_num) (tv tbl15) 64 nodes15
  have hq : ((1 / 2 / (1 / 4 + 15 ^ 2) + (718 * (13 / 8) ^ 5 / (720 * 64 ^ 4)
      + 6 / 100000000) : ℚ) : ℝ) < ((13 / 512 / 6 * S3 (tv tbl15) 64 : ℚ) : ℝ) := by
    exact_mod_cast q15
  have hA : ((1 / 2 / (1 / 4 + 15 ^ 2) + (718 * (13 / 8) ^ 5 / (720 * 64 ^ 4)
      + 6 / 100000000) : ℚ) : ℝ) = (2 * (4⁻¹ + (15 : ℝ) ^ 2))⁻¹
        + (718 * (13 / 8) ^ 5 / (720 * 64 ^ 4) + 6 / 100000000) := by
    push_cast; norm_num
  exact xir_neg_of_gen 15 _ _ HE (by linarith) (by norm_num)

/-- **`Ξ(14) > 0`**, kernel-checked (beyond Rocq). -/
theorem xir_14_pos : 0 < xir 14 := by
  have HE := ReTC_simpson_64 14 604 M4fin_14
  have HS := ssum_le_of_nodes (gint 14) (13 / 512) (by norm_num) (tv tbl14) 64 nodes14
  have hq : ((13 / 512 / 6 * S3 (tv tbl14) 64 : ℚ) : ℝ) + ((604 * (13 / 8) ^ 5 / (720 * 64 ^ 4)
      + 6 / 100000000 : ℚ) : ℝ) < ((1 / 2 / (1 / 4 + 14 ^ 2) : ℚ) : ℝ) := by
    exact_mod_cast q14
  have hA : ((1 / 2 / (1 / 4 + 14 ^ 2) : ℚ) : ℝ) = (2 * (4⁻¹ + (14 : ℝ) ^ 2))⁻¹ := by
    push_cast; norm_num
  have hB : ((604 * (13 / 8) ^ 5 / (720 * 64 ^ 4) + 6 / 100000000 : ℚ) : ℝ)
      = 604 * (13 / 8) ^ 5 / (720 * 64 ^ 4) + 6 / 100000000 := by
    push_cast; norm_num
  exact xir_pos_of_gen 14 _ _ HE (by linarith) (by norm_num)

/-- **A zero of `Ξ` in `(14, 15)`**, by the intermediate value theorem from the two certified
signs. -/
theorem xir_zero_14_15 : ∃ t ∈ Ioo (14 : ℝ) 15, xir t = 0 := by
  obtain ⟨t, ht, hz⟩ :=
    ZeroCounting.sign_change_zero_down 14 15 (by norm_num) xir_14_pos xir_15_neg
  exact ⟨t, ht, (BerryKeatingDilation.spec_Bxi_xir t).1 hz⟩

/-- **`ξ(½ + it) = 0` for some `t ∈ (14, 15)`** (`ξ = TDLean.FE.xi`). -/
theorem xi_zero_14_15 : ∃ t ∈ Ioo (14 : ℝ) 15, TDLean.FE.xi (1 / 2 + t * Complex.I) = 0 := by
  obtain ⟨t, ht, hz⟩ := xir_zero_14_15
  exact ⟨t, ht, (ZeroCounting.xir_zero_iff_xi t).1 hz⟩

/-- **A nontrivial zero of `ζ` on the critical line**, kernel-checked:
`ζ(½ + it) = 0` for some `t ∈ (14, 15)`, `ζ = TDLean.Zeta.zetaCont` (the repository's
continuation). Nothing is claimed about simplicity, other zeros, or RH. -/
theorem zetaCont_zero_14_15 :
    ∃ t ∈ Ioo (14 : ℝ) 15, TDLean.Zeta.zetaCont (1 / 2 + t * Complex.I) = 0 := by
  obtain ⟨t, ht, hz⟩ := xi_zero_14_15
  refine ⟨t, ht, ?_⟩
  have hre : (1 / 2 + t * Complex.I : ℂ).re = 1 / 2 := by simp
  have h0 : (1 / 2 + t * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  have h1 : (1 / 2 + t * Complex.I : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  rw [TDLean.FE.xi_eq_zero_iff h0 h1] at hz
  exact (TDLean.FE.completedZeta_eq_zero_iff (by rw [hre]; norm_num) h1).1 hz

/-- `BerryKeatingDilation.hilbert_polya_target` holds. It is equivalent to "`Ξ` has a real zero"
(`hilbert_polya_target_iff`); this is a statement about one zero, not a Hilbert–Pólya operator.
-/
theorem hilbert_polya_target_holds : BerryKeatingDilation.hilbert_polya_target := by
  obtain ⟨t, -, ht⟩ := xir_zero_14_15
  exact BerryKeatingDilation.hilbert_polya_target_iff.2 ⟨t, ht⟩

/-- `SelfAdjointExtension.hp_target_via_extension` holds (equivalent to "`Ξ` has a real
zero"). -/
theorem hp_target_via_extension_holds : SelfAdjointExtension.hp_target_via_extension := by
  obtain ⟨t, -, ht⟩ := xir_zero_14_15
  exact SelfAdjointExtension.hp_target_via_extension_iff.2 ⟨t, ht⟩

end TDLean.Spectral.XirSignChange
