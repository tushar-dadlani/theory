/-
  TDLean.Audit.BridgeCxRH -- wave B5 of the cross-check: **the tower's RH is the classical RH**.

  * `toC_eta`: for `toC s ≠ 1`, the tower's `η(s)` is `TDLean.Zeta.zetaDiffSum (toC s)`
    (term by term, `toC_cterm`, against `summable_zetaDiff`);
  * `toC_zeta1`, `toC_zeta1_eq`: the tower's `(s−1)ζ(s)` is `(toC s − 1) · zetaCont (toC s)`;
  * hypothesis transfer (`strip_iff`, `bound_iff`, `half_iff`);
  * **`cx_rh_iff_zeta_rh : Cx.RiemannHypothesis ↔ Zeta.RiemannHypothesis`**.

  A cross-check that two statements in the library are the same proposition; RH stays open.
  Classical (Audit only).
-/
import TDLean.Audit.BridgeCxTerm
import TDLean.Constructive.CxRH
import TDLean.Zeta.CriticalLine

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology

theorem toC_dsum (f : ℕ → Cx) :
    ∀ N, toC (Cx.dsum f N) = ∑ n ∈ Finset.range (N + 1), toC (f n)
  | 0 => by simp [Cx.dsum]
  | N + 1 => by
    show toC (Cx.dsum f N + f (N + 1)) = _
    rw [toC_add, toC_dsum f N, Finset.sum_range_succ _ (N + 1)]

theorem strip_iff {j : ℕ} {s : Cx} : Cx.ZStrip j s ↔ 1 / ((j : ℝ) + 1) ≤ (toC s).re := by
  show R.Le (R.ofQ (invSucc j)) s.re ↔ _
  rw [le_iff, toReal_ofQ, qR_invSucc]; rfl

theorem bound_iff {S : ℕ} {s : Cx} :
    R.Le (Cx.norm s) (R.ofQ (mq S)) ↔ |(toC s).re| + |(toC s).im| ≤ S := by
  rw [le_iff, toReal_norm, toReal_ofQ, qR_mq]

theorem half_iff {m : ℕ} {s : Cx} :
    R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) ↔
      1 / ((m : ℝ) + 1) ≤ |(toC s).re - 1 / 2| := by
  rw [le_iff, toReal_ofQ, toReal_abs, toReal_add, toReal_neg, toReal_ofQ, qR_invSucc,
    qR_invSucc, ← sub_eq_add_neg]
  show _ ↔ _ ≤ |toReal s.re - 1 / 2|
  norm_num

theorem re_pos_of_strip {j : ℕ} {s : Cx} (hs : Cx.ZStrip j s) : 0 < (toC s).re :=
  lt_of_lt_of_le (inv_succ_pos j) (strip_iff.1 hs)

/-- **The tower's `η` is the classical `zetaDiffSum`**, away from `s = 1`. -/
theorem toC_eta {j S : ℕ} {s : Cx} (hs : Cx.ZStrip j s) (hS : R.Le (Cx.norm s) (R.ofQ (mq S)))
    (h1 : toC s ≠ 1) : toC (Cx.eta j S s hs hS) = TDLean.Zeta.zetaDiffSum (toC s) := by
  have t := tendsto_of_spec (a := fun N => Cx.dsum (Cx.cterm s) N) _
    (fun k N hN => Cx.eta_spec hs hS k N hN)
  simp only [toC_dsum, toC_cterm _ _ h1] at t
  exact tendsto_nhds_unique t
    (hasSum_tendsto_succ (TDLean.Zeta.summable_zetaDiff (re_pos_of_strip hs)).hasSum)

theorem toC_zeta1 {j S : ℕ} {s : Cx} (hs : Cx.ZStrip j s) (hS : R.Le (Cx.norm s) (R.ofQ (mq S))) :
    toC (Cx.zeta1 j S s hs hS) = 1 + (toC s - 1) * toC (Cx.eta j S s hs hS) := by
  show toC (Cx.ofR (R.ofQ 1) + (s + -Cx.ofR (R.ofQ 1)) * Cx.eta j S s hs hS) = _
  rw [toC_add, toC_one, toC_mul, toC_sub, toC_one]

/-- **The tower's `(s−1)ζ(s)` is `(s−1) · zetaCont s`**, away from `s = 1`. -/
theorem toC_zeta1_eq {j S : ℕ} {s : Cx} (hs : Cx.ZStrip j s)
    (hS : R.Le (Cx.norm s) (R.ofQ (mq S))) (h1 : toC s ≠ 1) :
    toC (Cx.zeta1 j S s hs hS) = (toC s - 1) * TDLean.Zeta.zetaCont (toC s) := by
  rw [toC_zeta1, toC_eta hs hS h1, TDLean.Zeta.zetaCont]
  have : toC s - 1 ≠ 0 := sub_ne_zero.2 h1
  field_simp

/-- **The Constructive tower's Riemann hypothesis is the classical one** (on `TDLean.Zeta`'s
  continuation `zetaCont`). A reformulation check; RH stays open. -/
theorem cx_rh_iff_zeta_rh :
    TDLean.Constructive.Cx.RiemannHypothesis ↔ TDLean.Zeta.RiemannHypothesis := by
  constructor
  · intro hC s hre hs1 hz
    by_contra hne
    have e := toC_ofC s
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hre
    have hs' : Cx.ZStrip j (ofC s) := strip_iff.2 (by rw [e]; exact hj.le)
    obtain ⟨S, hS⟩ := exists_nat_ge (|s.re| + |s.im|)
    have hS' : R.Le (Cx.norm (ofC s)) (R.ofQ (mq S)) := bound_iff.2 (by rw [e]; exact hS)
    have hpos : 0 < |s.re - 1 / 2| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    have hm' := half_iff (s := ofC s) (m := m) |>.2 (by rw [e]; exact hm.le)
    obtain ⟨k, hk⟩ := hC j S (ofC s) hs' hS' m hm'
    apply (exists_lower_iff _).1 ⟨k, hk⟩
    rw [toC_zeta1_eq hs' hS' (by rw [e]; exact hs1), e, hz, mul_zero]
  · intro hZ j S s hs hS m hm
    apply (exists_lower_iff _).2
    by_cases h1 : toC s = 1
    · rw [toC_zeta1, h1]; simp
    · rw [toC_zeta1_eq hs hS h1]
      refine mul_ne_zero (sub_ne_zero.2 h1) (fun h0 => ?_)
      have hre := hZ (toC s) (re_pos_of_strip hs) h1 h0
      have hm' := half_iff.1 hm
      rw [hre, sub_self, abs_zero] at hm'
      linarith [inv_succ_pos m]

end TDLean.Audit.BridgeCx

/-- info: 'TDLean.Audit.BridgeCx.cx_rh_iff_zeta_rh' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.cx_rh_iff_zeta_rh
