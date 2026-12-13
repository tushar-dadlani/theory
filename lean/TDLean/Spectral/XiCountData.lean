/-
  TDLean.Spectral.XiCountData

  ORACLE: spectral-theory/XiCountData.v

  WHAT THE ROCQ FILE PROVES. The zero count of `ξ = XiC` in the open disc `‖z‖ < R`, counted
  with multiplicity, as a natural number:
  * `PeelLenR R n`: some peel list (`XiZeroDensity.XiPeel`) of length `n` lies in `‖z‖ < R`;
    `XiPeel_nil`, `XiPeel_tail`, `PeelLenR_0`, `PeelLenR_down`, `PeelLenR_down_le`;
  * `Qpred R n := ¬ PeelLenR R (n + 1)`, decidable (`Qpred_dec`) and inhabited (`Qpred_ex`,
    from `XiZeroDensity.xi_count_peel`); `Ncount R` is the least such `n`
    (Rocq: `epsilon_smallest`; here `Nat.find`);
  * `Ncount_not_succ`, `Ncount_min`, `Ncount_spec` (`PeelLenR R (Ncount R)`), `Ncount_max`,
    `Ncount_mono`, `Ncount_jump` (where the count jumps there is a zero in the annulus),
    `many_distinct_zeros`, `Ncount_unbounded`.
  All of these are ported with their names.

  NOT PORTED. `Ncount_50_ge_9` (`9 ≤ Ncount 50`) rests on Rocq's `ZeroCountSandwich` /
  `NineZeros` certificate (nine kernel-checked zeros of modulus `< 50`), which has no Lean
  port. The Lean certificate is `XiZeroCount.xi_six_zeros` (six zeros of modulus `< 27`), and
  from it `Ncount_27_ge_6 : 6 ≤ Ncount 27` (hence `6 ≤ Ncount 50` by `Ncount_mono`).

  FINDINGS. All true as stated, none vacuous (`Ncount_unbounded`, `Ncount_27_ge_6`). The
  Rocq header's point that the count is "data, not choice" is about Rocq's four-axiom budget;
  here `Nat.find` runs on `Classical.propDecidable`, and the axioms are
  `[propext, Classical.choice, Quot.sound]`, the tier of every neighbouring `Xi*` module.
-/
import TDLean.Spectral.XiPeelEntire
import TDLean.Spectral.XiInfinitelyManyZeros

namespace TDLean.Spectral.XiCountData

open Classical
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_iff Bxi xi_count_peel XiPeel_zero)
open TDLean.Spectral.XiPeelEntire (xi_XiPeel)

/-! ## A. The length predicate -/

/-- ORACLE (definition): spectral-theory/XiCountData.v : PeelLenR.
Some peel list of `ξ` of length `n` lies in the open disc `‖z‖ < R`. -/
def PeelLenR (R : ℝ) (n : ℕ) : Prop :=
  ∃ l : List ℂ, XiPeel l ∧ (∀ w ∈ l, ‖w‖ < R) ∧ l.length = n

/-- ORACLE: spectral-theory/XiCountData.v : XiPeel_nil. -/
theorem XiPeel_nil : XiPeel [] :=
  (XiPeel_iff []).2 ⟨XiC, differentiable_XiC, fun z => by simp [prodfac]⟩

/-- ORACLE: spectral-theory/XiCountData.v : XiPeel_tail. -/
theorem XiPeel_tail (a : ℂ) (l : List ℂ) (h : XiPeel (a :: l)) : XiPeel l := by
  obtain ⟨G, hG, hid⟩ := (XiPeel_iff _).1 h
  refine (XiPeel_iff l).2 ⟨fun w => (w - a) * G w, (differentiable_id.sub_const a).mul hG,
    fun z => ?_⟩
  rw [hid z]; simp only [prodfac]; ring

/-- ORACLE: spectral-theory/XiCountData.v : PeelLenR_0. -/
theorem PeelLenR_0 (R : ℝ) : PeelLenR R 0 := ⟨[], XiPeel_nil, by simp, rfl⟩

/-- ORACLE: spectral-theory/XiCountData.v : PeelLenR_down. -/
theorem PeelLenR_down (R : ℝ) (n : ℕ) (h : PeelLenR R (n + 1)) : PeelLenR R n := by
  obtain ⟨l, hp, hsm, hlen⟩ := h
  match l, hp, hsm, hlen with
  | a :: l', hp, hsm, hlen =>
    exact ⟨l', XiPeel_tail a l' hp, fun w hw => hsm w (List.mem_cons_of_mem a hw),
      by simpa using hlen⟩

/-- ORACLE: spectral-theory/XiCountData.v : PeelLenR_down_le. -/
theorem PeelLenR_down_le (R : ℝ) (m n : ℕ) (hmn : m ≤ n) (h : PeelLenR R n) : PeelLenR R m := by
  induction n with
  | zero => rwa [Nat.le_zero.1 hmn]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h' | h'
    · exact ih (by omega) (PeelLenR_down R n h)
    · rwa [le_antisymm hmn h']

/-! ## B. The predicate is bounded -/

/-- ORACLE (definition): spectral-theory/XiCountData.v : Qpred. -/
def Qpred (R : ℝ) (n : ℕ) : Prop := ¬ PeelLenR R (n + 1)

/-- ORACLE (definition): spectral-theory/XiCountData.v : Qpred_dec.
Rocq's `prop_dec`; here `Classical.dec`. -/
noncomputable def Qpred_dec (R : ℝ) (n : ℕ) : Decidable (Qpred R n) := Classical.dec _

/-- A peel list in `‖z‖ < R`, `R > 0`, has length `< ⌊Bxi R⌋₊ + 1`... in the form used below. -/
theorem peel_len_lt (R : ℝ) (HR : 0 < R) (l : List ℂ) (hp : XiPeel l) (hsm : ∀ w ∈ l, ‖w‖ < R) :
    l.length ≤ ⌈Bxi R⌉₊ := by
  have hb := xi_count_peel R l HR hp hsm
  exact_mod_cast hb.trans (Nat.le_ceil _)

/-- ORACLE: spectral-theory/XiCountData.v : Qpred_ex. -/
theorem Qpred_ex (R : ℝ) : ∃ n, Qpred R n := by
  rcases lt_or_ge 0 R with HR | HR
  · refine ⟨⌈Bxi R⌉₊, fun ⟨l, hp, hsm, hlen⟩ => ?_⟩
    have := peel_len_lt R HR l hp hsm
    omega
  · refine ⟨0, fun ⟨l, _, hsm, hlen⟩ => ?_⟩
    match l, hsm, hlen with
    | w :: _, hsm, _ =>
      exact absurd (hsm w (List.mem_cons_self ..)) (not_lt.2 ((norm_nonneg w).trans' HR))

/-! ## C. The count, as data -/

/-- ORACLE (definition): spectral-theory/XiCountData.v : Ncount.
The number of zeros of `ξ` in `‖z‖ < R`, with multiplicity (least `n` with no peel list of
length `n + 1` in the disc). -/
noncomputable def Ncount (R : ℝ) : ℕ := Nat.find (Qpred_ex R)

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_not_succ. -/
theorem Ncount_not_succ (R : ℝ) : ¬ PeelLenR R (Ncount R + 1) := Nat.find_spec (Qpred_ex R)

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_min. -/
theorem Ncount_min (R : ℝ) (k : ℕ) (hk : ¬ PeelLenR R (k + 1)) : Ncount R ≤ k :=
  Nat.find_min' (Qpred_ex R) hk

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_spec. -/
theorem Ncount_spec (R : ℝ) : PeelLenR R (Ncount R) := by
  rcases h : Ncount R with _ | n
  · exact PeelLenR_0 R
  · have hlt : n < Ncount R := by omega
    have := Nat.find_min (Qpred_ex R) hlt
    exact not_not.1 this

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_max. -/
theorem Ncount_max (R : ℝ) (n : ℕ) (hn : PeelLenR R n) : n ≤ Ncount R := by
  by_contra h
  exact Ncount_not_succ R (PeelLenR_down_le R _ n (by omega) hn)

/-! ## D. Monotone, and it jumps exactly at zeros -/

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_mono. -/
theorem Ncount_mono (R1 R2 : ℝ) (H12 : R1 ≤ R2) : Ncount R1 ≤ Ncount R2 := by
  obtain ⟨l, hp, hsm, hlen⟩ := Ncount_spec R1
  exact Ncount_max R2 _ ⟨l, hp, fun w hw => (hsm w hw).trans_le H12, hlen⟩

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_jump.
Where the count jumps, there is a zero in the annulus `R1 ≤ ‖z‖ < R2`. -/
theorem Ncount_jump (R1 R2 : ℝ) (_H12 : R1 ≤ R2) (Hlt : Ncount R1 < Ncount R2) :
    ∃ z, XiC z = 0 ∧ R1 ≤ ‖z‖ ∧ ‖z‖ < R2 := by
  obtain ⟨l2, hp2, hsm2, hlen2⟩ := Ncount_spec R2
  by_cases hall : ∀ w ∈ l2, ‖w‖ < R1
  · have := Ncount_max R1 _ ⟨l2, hp2, hall, hlen2⟩
    omega
  · push_neg at hall
    obtain ⟨w, hw, hge⟩ := hall
    exact ⟨w, XiPeel_zero l2 hp2 w hw, hge, hsm2 w hw⟩

/-! ## E. The count is unbounded -/

/-- ORACLE: spectral-theory/XiCountData.v : many_distinct_zeros. -/
theorem many_distinct_zeros (k : ℕ) :
    ∃ s : List ℂ, s.Nodup ∧ s.length = k ∧ ∀ w ∈ s, XiC w = 0 := by
  induction k with
  | zero => exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨s, hnd, hlen, hz⟩ := ih
    obtain ⟨z, hz0, hnin⟩ := XiInfinitelyManyZeros.xi_zero_outside s
    refine ⟨z :: s, List.nodup_cons.2 ⟨hnin, hnd⟩, by simp [hlen], fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hz0
    · exact hz w hw

/-- A duplicate-free list of zeros inside `‖z‖ < R` has length `≤ Ncount R`. -/
theorem nodup_le_Ncount (R : ℝ) (HR : 0 < R) (s : List ℂ) (hnd : s.Nodup)
    (hs : ∀ w ∈ s, XiC w = 0 ∧ ‖w‖ < R) : s.length ≤ Ncount R := by
  obtain ⟨l, hp, hsm, -, hcomp⟩ := xi_XiPeel R HR
  have hsub : s.Subperm l := hnd.subperm fun w hw => hcomp w (hs w hw).2 (hs w hw).1
  exact hsub.length_le.trans (Ncount_max R _ ⟨l, hp, hsm, rfl⟩)

/-- ORACLE: spectral-theory/XiCountData.v : Ncount_unbounded. -/
theorem Ncount_unbounded (k : ℕ) : ∃ R, 0 < R ∧ k ≤ Ncount R := by
  obtain ⟨s, hnd, hlen, hz⟩ := many_distinct_zeros k
  have hm := XiInfinitelyManyZeros.maxmod_nonneg s
  refine ⟨CDyadicSum.maxmod s + 1, by linarith, ?_⟩
  rw [← hlen]
  exact nodup_le_Ncount _ (by linarith) s hnd fun w hw =>
    ⟨hz w hw, by linarith [CDyadicSum.maxmod_ub s w hw]⟩

/-! ## F. A concrete value (replacing Rocq's `Ncount_50_ge_9`) -/

/-- `6 ≤ Ncount 27`, from the six kernel-checked zeros `½ ± itₖ` of `XiZeroCount.xi_six_zeros`.
(Rocq's `Ncount_50_ge_9` needs the nine-zero certificate `NineZeros`, not ported.) -/
theorem Ncount_27_ge_6 : 6 ≤ Ncount 27 := by
  obtain ⟨l, hlen, hnd, hl⟩ := XiZeroCount.xi_six_zeros
  rw [← hlen]
  exact nodup_le_Ncount 27 (by norm_num) l hnd fun w hw => ⟨(hl w hw).2, (hl w hw).1⟩

/-- `6 ≤ Ncount 50`. -/
theorem Ncount_50_ge_6 : 6 ≤ Ncount 50 :=
  Ncount_27_ge_6.trans (Ncount_mono 27 50 (by norm_num))

end TDLean.Spectral.XiCountData
