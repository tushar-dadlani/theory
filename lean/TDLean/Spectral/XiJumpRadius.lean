/-
  TDLean.Spectral.XiJumpRadius

  ORACLE: spectral-theory/XiJumpRadius.v

  WHAT THE ROCQ FILE PROVES. The jump radii of the zero count `XiCountData.Ncount` are moduli of
  actual zeros:
  * `mingap l t` (the gap between `t` and the moduli in a finite list), `mingap_pos`,
    `mingap_le`, `mingap_forces_eq`;
  * `jump_attained`: at a strict jump point `t` of `Ncount` some zero has `‖z‖ = t`;
  * `Ejump n r := 0 ≤ r ∧ Ncount r ≤ n`, `Ncount_0`, `Ejump_ne`, `Ejump_bound`,
    `rjump n := sup (Ejump n)` (Rocq: `completeness`; here `sSup`), `rjump_lub`,
    `rjump_below`, `rjump_above`, `rjump_pos`;
  * `maxmod_lt`, `Ncount_left` (the count is left-continuous), `Ncount_rjump_le`;
  * `rjump_attained : ∀ n, ∃ z, XiC z = 0 ∧ ‖z‖ = rjump n`, `rjump_mono`.
  All 19 results and the definitions are ported with their names. `mingap` is defined as the
  `‖·‖` instance of `XiLexCount.gapf` (the tidy-up the Rocq `XiLexCount` header suggests);
  it unfolds to the same recursion.

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiLexCount
import TDLean.Spectral.XiZeroModulus

namespace TDLean.Spectral.XiJumpRadius

open Classical
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_zero)
open TDLean.Spectral.XiCountData (PeelLenR Ncount Ncount_spec Ncount_max Ncount_min Ncount_mono
  Ncount_jump Ncount_unbounded)
open TDLean.Spectral.XiPeelEntire (xi_XiPeel)
open TDLean.Spectral.XiLexCount (gapf gapf_pos gapf_le gapf_forces_eq)

/-! ## A. The gap between a real and the moduli of a finite list -/

/-- ORACLE (definition): spectral-theory/XiJumpRadius.v : mingap. -/
noncomputable def mingap (l : List ℂ) (t : ℝ) : ℝ := gapf (fun w => ‖w‖) l t

/-- ORACLE: spectral-theory/XiJumpRadius.v : mingap_pos. -/
theorem mingap_pos (l : List ℂ) (t : ℝ) : 0 < mingap l t := gapf_pos _ l t

/-- ORACLE: spectral-theory/XiJumpRadius.v : mingap_le. -/
theorem mingap_le (l : List ℂ) (t : ℝ) (w : ℂ) (hin : w ∈ l) (hne : ‖w‖ ≠ t) :
    mingap l t ≤ |‖w‖ - t| := gapf_le _ l t w hin hne

/-- ORACLE: spectral-theory/XiJumpRadius.v : mingap_forces_eq. -/
theorem mingap_forces_eq (l : List ℂ) (t : ℝ) (w : ℂ) (hin : w ∈ l)
    (hlt : |‖w‖ - t| < mingap l t) : ‖w‖ = t := gapf_forces_eq _ l t w hin hlt

/-! ## B. Attainment at any strict jump point -/

/-- ORACLE: spectral-theory/XiJumpRadius.v : jump_attained. -/
theorem jump_attained (t : ℝ) (ht : 0 < t) (hbelow : ∀ r, 0 ≤ r → r < t → Ncount r ≤ Ncount t)
    (habove : ∀ r, t < r → Ncount t < Ncount r) : ∃ z, XiC z = 0 ∧ ‖z‖ = t := by
  obtain ⟨l, -, -, -, hcomp⟩ := xi_XiPeel (t + 1) (by linarith)
  set d := min (mingap l t) 1
  have hd : 0 < d := lt_min (mingap_pos l t) one_pos
  have hdg : d ≤ mingap l t := min_le_left _ _
  have hd1 : d ≤ 1 := min_le_right _ _
  set R1 := max (t - d / 2) 0
  have hR1t : R1 < t := max_lt (by linarith) ht
  have hR10 : 0 ≤ R1 := le_max_right _ _
  have hjump : Ncount R1 < Ncount (t + d / 2) :=
    (hbelow R1 hR10 hR1t).trans_lt (habove _ (by linarith))
  obtain ⟨z, hz, hlo, hhi⟩ := Ncount_jump R1 (t + d / 2) (by linarith) hjump
  have hlo' : t - d / 2 ≤ ‖z‖ := (le_max_left _ _).trans hlo
  refine ⟨z, hz, mingap_forces_eq l t z (hcomp z (by linarith) hz) ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-! ## C. The jump radii, as data -/

/-- ORACLE (definition): spectral-theory/XiJumpRadius.v : Ejump. -/
def Ejump (n : ℕ) (r : ℝ) : Prop := 0 ≤ r ∧ Ncount r ≤ n

/-- No peel list (of positive length) lies in `‖z‖ < r` for `r ≤ 0`. -/
theorem not_PeelLenR_one_of_nonpos (r : ℝ) (hr : r ≤ 0) : ¬ PeelLenR r 1 := by
  rintro ⟨l, -, hsm, hlen⟩
  match l, hsm, hlen with
  | w :: _, hsm, _ => linarith [hsm w (List.mem_cons_self ..), norm_nonneg w]

/-- ORACLE: spectral-theory/XiJumpRadius.v : Ncount_0. -/
theorem Ncount_0 : Ncount 0 = 0 :=
  Nat.le_zero.1 (Ncount_min 0 0 (not_PeelLenR_one_of_nonpos 0 le_rfl))

/-- ORACLE: spectral-theory/XiJumpRadius.v : Ejump_ne. -/
theorem Ejump_ne (n : ℕ) : ∃ r, Ejump n r := ⟨0, le_rfl, by rw [Ncount_0]; exact Nat.zero_le n⟩

/-- ORACLE: spectral-theory/XiJumpRadius.v : Ejump_bound. -/
theorem Ejump_bound (n : ℕ) : BddAbove {r | Ejump n r} := by
  obtain ⟨Rb, -, hge⟩ := Ncount_unbounded (n + 1)
  refine ⟨Rb, fun r ⟨_, hrn⟩ => le_of_not_gt fun h => ?_⟩
  have := Ncount_mono Rb r h.le
  omega

/-- ORACLE (definition): spectral-theory/XiJumpRadius.v : rjump.
`sup {r ≥ 0 | Ncount r ≤ n}`: the radius at which the count passes `n`. -/
noncomputable def rjump (n : ℕ) : ℝ := sSup {r | Ejump n r}

/-- ORACLE: spectral-theory/XiJumpRadius.v : rjump_lub. -/
theorem rjump_lub (n : ℕ) : IsLUB {r | Ejump n r} (rjump n) :=
  isLUB_csSup (Ejump_ne n) (Ejump_bound n)

/-- ORACLE: spectral-theory/XiJumpRadius.v : rjump_below. -/
theorem rjump_below (n : ℕ) (r : ℝ) (_hr0 : 0 ≤ r) (hlt : r < rjump n) : Ncount r ≤ n := by
  by_contra h
  have hub : r ∈ upperBounds {r | Ejump n r} := fun x ⟨_, hxn⟩ =>
    le_of_not_gt fun hgt => by
      have := Ncount_mono r x hgt.le
      omega
  exact absurd ((rjump_lub n).2 hub) (not_le.2 hlt)

/-- ORACLE: spectral-theory/XiJumpRadius.v : rjump_above. -/
theorem rjump_above (n : ℕ) (r : ℝ) (hlt : rjump n < r) : n < Ncount r := by
  by_contra h
  have hj0 : 0 ≤ rjump n := (rjump_lub n).1 ⟨le_rfl, by rw [Ncount_0]; exact Nat.zero_le n⟩
  exact absurd ((rjump_lub n).1 ⟨by linarith, by omega⟩) (not_le.2 hlt)

/-- ORACLE: spectral-theory/XiJumpRadius.v : rjump_pos. -/
theorem rjump_pos (n : ℕ) : 0 < rjump n := by
  obtain ⟨r0, hr0, hall⟩ := XiZeroModulus.xi_zero_modulus_lower
  have hc : Ncount r0 ≤ 0 := Ncount_min r0 0 fun ⟨l, hp, hsm, hlen⟩ => by
    match l, hp, hsm, hlen with
    | w :: _, hp, hsm, _ =>
      have := hall w (XiPeel_zero _ hp w (List.mem_cons_self ..))
      linarith [hsm w (List.mem_cons_self ..)]
  exact hr0.trans_le ((rjump_lub n).1 ⟨hr0.le, by omega⟩)

/-! ## D. The staircase is left-continuous -/

/-- ORACLE: spectral-theory/XiJumpRadius.v : maxmod_lt. -/
theorem maxmod_lt (l : List ℂ) (t : ℝ) (ht : 0 < t) (h : ∀ w ∈ l, ‖w‖ < t) :
    CDyadicSum.maxmod l < t := by
  induction l with
  | nil => simpa [CDyadicSum.maxmod] using ht
  | cons a l ih =>
    exact max_lt (h a (List.mem_cons_self ..)) (ih fun w hw => h w (List.mem_cons_of_mem a hw))

/-- ORACLE: spectral-theory/XiJumpRadius.v : Ncount_left. -/
theorem Ncount_left (t : ℝ) (ht : 0 < t) : ∃ r, 0 ≤ r ∧ r < t ∧ Ncount t = Ncount r := by
  obtain ⟨l, hp, hsm, hlen⟩ := Ncount_spec t
  have hmx := maxmod_lt l t ht hsm
  have hm0 := XiInfinitelyManyZeros.maxmod_nonneg l
  refine ⟨(CDyadicSum.maxmod l + t) / 2, by linarith, by linarith, le_antisymm ?_
    (Ncount_mono _ _ (by linarith))⟩
  rw [← hlen]
  exact Ncount_max _ _ ⟨l, hp, fun w hw => by linarith [CDyadicSum.maxmod_ub l w hw], rfl⟩

/-- ORACLE: spectral-theory/XiJumpRadius.v : Ncount_rjump_le. -/
theorem Ncount_rjump_le (n : ℕ) : Ncount (rjump n) ≤ n := by
  obtain ⟨r, hr0, hrt, heq⟩ := Ncount_left (rjump n) (rjump_pos n)
  rw [heq]; exact rjump_below n r hr0 hrt

/-! ## E. Every jump radius is the modulus of a zero -/

/-- ORACLE: spectral-theory/XiJumpRadius.v : rjump_attained. -/
theorem rjump_attained (n : ℕ) : ∃ z, XiC z = 0 ∧ ‖z‖ = rjump n :=
  jump_attained _ (rjump_pos n) (fun _ _ hlt => Ncount_mono _ _ hlt.le)
    fun r hlt => (Ncount_rjump_le n).trans_lt (rjump_above n r hlt)

/-- ORACLE: spectral-theory/XiJumpRadius.v : rjump_mono. -/
theorem rjump_mono (m n : ℕ) (hmn : m ≤ n) : rjump m ≤ rjump n :=
  (rjump_lub m).2 fun x ⟨hx0, hxm⟩ => (rjump_lub n).1 ⟨hx0, hxm.trans hmn⟩

end TDLean.Spectral.XiJumpRadius
