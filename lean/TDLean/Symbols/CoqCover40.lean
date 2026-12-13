/-
  TDLean.Symbols.CoqCover40 -- unnamed results of four small `03-symbol-triangle/` files.

  * `CompositionIsCRT.v`: the seven lemmas are conjuncts (or immediate corollaries) of
    `Triangle.Composition.COMPOSITION_IS_CRT`, whose `Axiom crt_correctness` is a theorem in
    Lean. COVERED. `n_fold_composition_exists` is vacuous (Rocq's witness is `fun _ => 0`): it is
    restated and proved the same way; no n-fold composition is constructed.
  * `TwoThreeBundle_CRT.v`: finite facts on `Bit × Sym3` and literal arithmetic
    (`bezout_seven : 4 + 3 = 7`, `inverted_triadic : 3 > 2`). TABLE, by `decide`.
  * `fanoplanetriadic.v`: the three listed XOR lines and the master conjunction, on Rocq's
    `nat`-triples verbatim. TABLE. (The Admitted fourth line is refuted in `Fano`.)
  * `GHS_self_triple.v`: instances of `06-synthesis/GHS.v`'s `tower_substrate 11`, ported with
    the two definitions transcribed. PORTED (trivial).

  Tier: L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Symbols.Triangle
import TDLean.Symbols.Fano

namespace TDLean.Symbols.CoqCover40

open TDLean.Symbols.Triangle.Composition

/-! ## `CompositionIsCRT.v` -/

/-- ORACLE: 03-symbol-triangle/CompositionIsCRT.v : composition_projects_to_A composition_projects_to_B composition_bounded composition_lossless composition_closes_diagram
  Each is one conjunct of `Triangle.Composition.COMPOSITION_IS_CRT` (axiom-free there). -/
theorem composition_conjuncts (Ma Mb : ℕ) (A : Learner Ma) (B : Learner Mb) (x : ℕ)
    (hc : coprime Ma Mb) (ha : 0 < Ma) (hb : 0 < Mb) :
    composeLearners Ma Mb A B x % Ma = A x % Ma ∧
    composeLearners Ma Mb A B x % Mb = B x % Mb ∧
    composeLearners Ma Mb A B x < Ma * Mb ∧
    composeLearners Ma Mb A B x % (Ma * Mb) = composeLearners Ma Mb A B x ∧
    (composeLearners Ma Mb A B x % Ma = A x % Ma ∧ composeLearners Ma Mb A B x % Mb = B x % Mb ∧
      composeLearners Ma Mb A B x < Ma * Mb) :=
  ⟨COMPOSITION_IS_CRT.1 Ma Mb A B x hc ha hb, COMPOSITION_IS_CRT.2.1 Ma Mb A B x hc ha hb,
   COMPOSITION_IS_CRT.2.2.1 Ma Mb A B x hc ha hb, COMPOSITION_IS_CRT.2.2.2.1 Ma Mb A B x hc ha hb,
   COMPOSITION_IS_CRT.2.2.2.2 Ma Mb A B x hc ha hb⟩

/-- ORACLE: 03-symbol-triangle/CompositionIsCRT.v : axis_projection_invertible
  (`diagonal_value = reconstruct`); this is `crt_correctness`, a theorem here. -/
theorem axis_projection_invertible (Ma Mb ra rb : ℕ) (hc : coprime Ma Mb) (ha : ra < Ma)
    (hb : rb < Mb) :
    reconstruct Ma Mb ra rb % Ma = ra ∧ reconstruct Ma Mb ra rb % Mb = rb ∧
      reconstruct Ma Mb ra rb < Ma * Mb :=
  crt_correctness Ma Mb ra rb hc ha hb

/-- ORACLE: CompositionIsCRT.v : product_moduli, verbatim. -/
def productModuli : List ℕ → ℕ
  | [] => 1
  | m :: r => m * productModuli r

/-- ORACLE: CompositionIsCRT.v : pairwise_coprime, verbatim. -/
def pairwiseCoprime : List ℕ → Prop
  | [] => True
  | m :: r => (∀ m' ∈ r, coprime m m') ∧ pairwiseCoprime r

/-- ORACLE: 03-symbol-triangle/CompositionIsCRT.v : n_fold_composition_exists
  Same statement. Vacuous: the constant `0` is a witness, as in Rocq. -/
theorem n_fold_composition_exists (Ms : List ℕ) (_ : pairwiseCoprime Ms) (_ : ∀ m ∈ Ms, 0 < m) :
    ∃ L : ℕ → ℕ, ∀ x, L x < productModuli Ms ∨ productModuli Ms = 0 :=
  ⟨fun _ => 0, fun _ => by
    rcases Nat.eq_zero_or_pos (productModuli Ms) with h | h
    · exact Or.inr h
    · exact Or.inl h⟩

/-! ## `TwoThreeBundle_CRT.v` -/

open TDLean.Symbols.Triangle.CRT6 in
/-- ORACLE: TwoThreeBundle_CRT.v : on_diagonal, verbatim. -/
def onDiagonal (g : Bit × Tri) : Prop := 3 * bitToNat g.1 = 2 * triToNat g.2

open TDLean.Symbols.Triangle.CRT6 in
/-- ORACLE: TwoThreeBundle_CRT.v : all_hex, verbatim. -/
def allHex : List (Bit × Tri) :=
  [(.B0, .I_s), (.B0, .N_s), (.B0, .F_s), (.B1, .I_s), (.B1, .N_s), (.B1, .F_s)]

open TDLean.Symbols.Triangle.CRT6 in
/-- ORACLE: 03-symbol-triangle/TwoThreeBundle_CRT.v : hex_has_six six_is_product only_zero_on_diagonal diagonal_is_identity bezout_seven inverted_triadic step_compressed TWO_THREE_BUNDLE_IS_CRT
  All finite: one `decide`. `bezout_seven`, `inverted_triadic`, `step_compressed`,
  `six_is_product` are literal arithmetic (`4 + 3 = 7`, `3 > 2`, `2 < 3`, `2 * 3 = 6`). -/
theorem two_three_table :
    allHex.length = 6 ∧ 2 * 3 = 6 ∧
    (∀ g : Bit × Tri, onDiagonal g → crtClass g = 0) ∧
    crtClass (.B0, .I_s) = 0 ∧ 4 + 3 = 7 ∧ 3 > 2 ∧ 2 < 3 ∧
    allHex.map crtClass = [0, 4, 2, 3, 1, 5] := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, by decide, by decide, by decide⟩
  rintro ⟨b, t⟩ h
  cases b <;> cases t <;> simp_all [onDiagonal, bitToNat, triToNat, crtClass]

/-! ## `fanoplanetriadic.v` (on `nat` triples, verbatim) -/

/-- ORACLE: fanoplanetriadic.v : xor_bit, verbatim. -/
def xorBit : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 1 | _, _ => 0

/-- ORACLE: fanoplanetriadic.v : vec_xor, verbatim. -/
def vecXor (u v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (xorBit u.1 v.1, xorBit u.2.1 v.2.1, xorBit u.2.2 v.2.2)

open TDLean.Symbols.Fano in
/-- ORACLE: fanoplanetriadic.v : sym7_to_vec, verbatim on `nat`. -/
def symVec : Sym7 → ℕ × ℕ × ℕ
  | .I_in => (1, 0, 0) | .N_in => (0, 1, 0) | .F_in => (0, 0, 1) | .Map => (1, 1, 1)
  | .I_out => (1, 1, 0) | .N_out => (0, 1, 1) | .F_out => (1, 0, 1)

/-- ORACLE: fanoplanetriadic.v : on_fano_line, verbatim. -/
def onFanoLine (s t u : Fano.Sym7) : Prop := vecXor (vecXor (symVec s) (symVec t)) (symVec u) = (0, 0, 0)

open TDLean.Symbols.Fano in
/-- ORACLE: 03-symbol-triangle/fanoplanetriadic.v : fano_line_I_N_Map fano_line_N_F_N_out fano_line_I_F_F_out fano_from_triadic
  The three listed lines and the master conjunction, by evaluation. -/
theorem fano_triadic_table :
    onFanoLine .I_in .N_in .I_out ∧ onFanoLine .N_in .F_in .N_out ∧
    onFanoLine .I_in .F_in .F_out ∧
    ((∀ s : Sym7, symVec s ≠ (0, 0, 0)) ∧ 2 * 2 * 2 - 1 = 7 ∧ symVec .I_in = (1, 0, 0) ∧
      symVec .N_in = (0, 1, 0) ∧ symVec .F_in = (0, 0, 1) ∧ symVec .Map = (1, 1, 1) ∧
      symVec .I_out = (1, 1, 0) ∧ symVec .N_out = (0, 1, 1) ∧ symVec .F_out = (1, 0, 1)) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro s; cases s <;> decide

/-! ## `GHS_self_triple.v` -/

/-- ORACLE: 06-synthesis/GHS.v : well_located, verbatim. -/
def WellLocated (S : ℕ → Prop) : Prop := (∃ n, ¬ S n) ∧ ∃ n, S n ∧ ∀ m, S m → n ≤ m

/-- ORACLE: 06-synthesis/GHS.v : tower_substrate, verbatim. -/
def towerSubstrate (n : ℕ) : ℕ → Prop := fun x => x < n + 1

/-- ORACLE: GHS_self_triple.v : GHS_effect, verbatim. -/
def ghsEffect : ℕ → Prop := towerSubstrate 11

/-- ORACLE: 03-symbol-triangle/GHS_self_triple.v : GHS_effect_well_located GHS_observer GHS_observer_minimum GHS_boundary_outside GHS_effect_bounded GHS_cause_unbounded GHS_irreducible
  Facts about the initial segment `{0, …, 11}`. -/
theorem ghs_self_triple :
    WellLocated ghsEffect ∧ ghsEffect 0 ∧ (∀ m, ghsEffect m → 0 ≤ m) ∧ ¬ ghsEffect 12 ∧
    (∀ x, ghsEffect x → x < 12) ∧ (∀ n, ∃ m, m > n ∧ ¬ ghsEffect m) ∧
    (¬ (∀ n, ghsEffect n) ∧ ¬ (∀ n, ¬ ghsEffect n)) := by
  refine ⟨⟨⟨12, by simp [ghsEffect, towerSubstrate]⟩, 0, by simp [ghsEffect, towerSubstrate],
      fun m _ => Nat.zero_le m⟩, by simp [ghsEffect, towerSubstrate], fun m _ => Nat.zero_le m,
    by simp [ghsEffect, towerSubstrate], fun x h => h, fun n => ⟨n + 12, by
      simp only [ghsEffect, towerSubstrate]; omega⟩, fun h => ?_, fun h => h 0 ?_⟩
  · exact absurd (h 12) (by simp [ghsEffect, towerSubstrate])
  · simp [ghsEffect, towerSubstrate]

end TDLean.Symbols.CoqCover40
