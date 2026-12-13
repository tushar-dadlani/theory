/-
  TDLean.Spectral.XiMultiplicity

  ORACLE: spectral-theory/XiMultiplicity.v

  WHAT THE ROCQ FILE PROVES. The order of vanishing of `ξ = XiC` at `w`, as a natural number:
  * `MultLen w k := XiPeel (replicate k w)` ("multiplicity at least `k`"), `MultLen_0`,
    `MultLen_down`, `repeat_in`, `MultLen_bound` (`k ≤ Bxi (‖w‖ + 1)`);
  * `Mpred w k := ¬ MultLen w (k + 1)`, `Mpred_dec`, `Mpred_ex`; `Mult w` the least such `k`
    (Rocq: `epsilon_smallest`; here `Nat.find`), `Mult_not_succ`, `Mult_min`;
  * `Mult_spec : MultLen w (Mult w)`, `MultLen_down_le`, `Mult_max`;
  * `XiPeel_single` (a zero peels once), `Mult_pos_iff : 1 ≤ Mult w ↔ XiC w = 0`;
  * `beqC`, `filter_beqC_repeat`, `Mult_count : XiPeel l → count w l ≤ Mult w`.
  All 13 results and the definitions are ported with their names (Rocq's `repeat w k` is
  `List.replicate k w`, `count_occ Ceq_dec l w` is `l.count w`).

  BEYOND ROCQ. `Mult_eq_order`: `Mult w` is the order of vanishing in the usual sense —
  `ξ = (z − w)^{Mult w} · H` with `H` entire and `H w ≠ 0`.

  FINDINGS. All true as stated, none vacuous (`Mult_pos_iff` with any zero of `ξ`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiCountData

namespace TDLean.Spectral.XiMultiplicity

open Classical Filter Topology
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_iff Bxi xi_count_peel XiPeel_zero XiPeel_filter)
open TDLean.Spectral.XiCountData (XiPeel_nil XiPeel_tail)
open TDLean.Spectral.XiPeelEntire (prodfac_replicate)

/-! ## A. "multiplicity at least `k`" -/

/-- ORACLE (definition): spectral-theory/XiMultiplicity.v : MultLen. -/
def MultLen (w : ℂ) (k : ℕ) : Prop := XiPeel (List.replicate k w)

/-- ORACLE: spectral-theory/XiMultiplicity.v : MultLen_0. -/
theorem MultLen_0 (w : ℂ) : MultLen w 0 := XiPeel_nil

/-- ORACLE: spectral-theory/XiMultiplicity.v : MultLen_down. -/
theorem MultLen_down (w : ℂ) (k : ℕ) (h : MultLen w (k + 1)) : MultLen w k :=
  XiPeel_tail w _ (by simpa [MultLen, List.replicate_succ] using h)

/-- ORACLE: spectral-theory/XiMultiplicity.v : repeat_in. -/
theorem repeat_in (w x : ℂ) (k : ℕ) (h : x ∈ List.replicate k w) : x = w :=
  List.eq_of_mem_replicate h

/-- ORACLE: spectral-theory/XiMultiplicity.v : MultLen_bound. -/
theorem MultLen_bound (w : ℂ) (k : ℕ) (h : MultLen w k) : (k : ℝ) ≤ Bxi (‖w‖ + 1) := by
  have hb := xi_count_peel (‖w‖ + 1) _ (by positivity) h fun x hx => by
    rw [repeat_in w x k hx]; linarith
  simpa using hb

/-! ## B. The multiplicity, as data -/

/-- ORACLE (definition): spectral-theory/XiMultiplicity.v : Mpred. -/
def Mpred (w : ℂ) (k : ℕ) : Prop := ¬ MultLen w (k + 1)

/-- ORACLE (definition): spectral-theory/XiMultiplicity.v : Mpred_dec. `Classical.dec`. -/
noncomputable def Mpred_dec (w : ℂ) (k : ℕ) : Decidable (Mpred w k) := Classical.dec _

/-- ORACLE: spectral-theory/XiMultiplicity.v : Mpred_ex. -/
theorem Mpred_ex (w : ℂ) : ∃ k, Mpred w k := by
  refine ⟨⌈Bxi (‖w‖ + 1)⌉₊, fun h => ?_⟩
  have h1 := MultLen_bound w _ h
  have h2 := Nat.le_ceil (Bxi (‖w‖ + 1))
  push_cast at h1
  linarith

/-- ORACLE (definition): spectral-theory/XiMultiplicity.v : Mult.
The multiplicity of `w` as a zero of `ξ` (`0` if `ξ w ≠ 0`). -/
noncomputable def Mult (w : ℂ) : ℕ := Nat.find (Mpred_ex w)

/-- ORACLE: spectral-theory/XiMultiplicity.v : Mult_not_succ. -/
theorem Mult_not_succ (w : ℂ) : ¬ MultLen w (Mult w + 1) := Nat.find_spec (Mpred_ex w)

/-- ORACLE: spectral-theory/XiMultiplicity.v : Mult_min. -/
theorem Mult_min (w : ℂ) (k : ℕ) (hk : ¬ MultLen w (k + 1)) : Mult w ≤ k :=
  Nat.find_min' (Mpred_ex w) hk

/-- ORACLE: spectral-theory/XiMultiplicity.v : Mult_spec. `ξ` peels `w` `Mult w` times. -/
theorem Mult_spec (w : ℂ) : MultLen w (Mult w) := by
  rcases h : Mult w with _ | n
  · exact MultLen_0 w
  · have hlt : n < Mult w := by omega
    exact not_not.1 (Nat.find_min (Mpred_ex w) hlt)

/-- ORACLE: spectral-theory/XiMultiplicity.v : MultLen_down_le. -/
theorem MultLen_down_le (w : ℂ) (m k : ℕ) (hmk : m ≤ k) (h : MultLen w k) : MultLen w m := by
  induction k with
  | zero => rwa [Nat.le_zero.1 hmk]
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with h' | h'
    · exact ih (by omega) (MultLen_down w k h)
    · rwa [le_antisymm hmk h']

/-- ORACLE: spectral-theory/XiMultiplicity.v : Mult_max. -/
theorem Mult_max (w : ℂ) (k : ℕ) (hk : MultLen w k) : k ≤ Mult w := by
  by_contra h
  exact Mult_not_succ w (MultLen_down_le w _ k (by omega) hk)

/-! ## C. `Mult w ≥ 1` exactly at the zeros -/

/-- Peeling one zero out of an entire function (`dslope`). -/
theorem peel_one_entire (F : ℂ → ℂ) (hF : Differentiable ℂ F) (w : ℂ) (hw : F w = 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, F z = (z - w) * H z := by
  refine ⟨dslope F w, ?_, fun z => ?_⟩
  · exact differentiableOn_univ.1
      ((Complex.differentiableOn_dslope Filter.univ_mem).2 hF.differentiableOn)
  · have := sub_smul_dslope F w z
    rw [hw, sub_zero, smul_eq_mul] at this
    exact this.symm

/-- ORACLE: spectral-theory/XiMultiplicity.v : XiPeel_single. -/
theorem XiPeel_single (w : ℂ) (hw : XiC w = 0) : XiPeel [w] := by
  obtain ⟨H, hH, hid⟩ := peel_one_entire XiC differentiable_XiC w hw
  exact (XiPeel_iff _).2 ⟨H, hH, fun z => by rw [hid z]; simp [prodfac]⟩

/-- ORACLE: spectral-theory/XiMultiplicity.v : Mult_pos_iff. -/
theorem Mult_pos_iff (w : ℂ) : 1 ≤ Mult w ↔ XiC w = 0 := by
  constructor
  · intro h
    have h1 := MultLen_down_le w 1 _ h (Mult_spec w)
    exact XiPeel_zero _ h1 w (by simp)
  · intro h
    exact Mult_max w 1 (by simpa [MultLen] using XiPeel_single w h)

/-! ## D. No peel list over-counts a zero -/

/-- ORACLE (definition): spectral-theory/XiMultiplicity.v : beqC. -/
noncomputable def beqC (w x : ℂ) : Bool := x == w

/-- ORACLE: spectral-theory/XiMultiplicity.v : filter_beqC_repeat. -/
theorem filter_beqC_repeat (w : ℂ) (l : List ℂ) :
    l.filter (beqC w) = List.replicate (l.count w) w :=
  List.filter_beq w

/-- ORACLE: spectral-theory/XiMultiplicity.v : Mult_count. -/
theorem Mult_count (l : List ℂ) (w : ℂ) (hp : XiPeel l) : l.count w ≤ Mult w := by
  apply Mult_max
  unfold MultLen
  rw [← filter_beqC_repeat]
  exact XiPeel_filter _ l hp

/-! ## Beyond Rocq: `Mult` is the order of vanishing -/

/-- **`Mult w` is the order of vanishing of `ξ` at `w`**: `ξ z = (z − w)^{Mult w} · H z` with
`H` entire and `H w ≠ 0`. -/
theorem Mult_eq_order (w : ℂ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H w ≠ 0 ∧ ∀ z, XiC z = (z - w) ^ Mult w * H z := by
  obtain ⟨H, hH, hid⟩ := (XiPeel_iff _).1 (Mult_spec w)
  refine ⟨H, hH, fun h0 => ?_, fun z => by rw [hid z, prodfac_replicate]⟩
  obtain ⟨H', hH', hid'⟩ := peel_one_entire H hH w h0
  apply Mult_not_succ w
  refine (XiPeel_iff _).2 ⟨H', hH', fun z => ?_⟩
  rw [hid z, prodfac_replicate, prodfac_replicate, hid' z, pow_succ]; ring

end TDLean.Spectral.XiMultiplicity
