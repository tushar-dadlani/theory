/-
  TDLean.Symbols.CoqCover62 -- unnamed results of `05-higher-symbols/`: `SelfSimilarTower.v`,
  `full_9sym_invariant.v`, `PyramidFanoFixed.v`, `RecursiveResolutionTower.v`,
  `n_to_m_symbols.v`.

  * `SelfSimilarTower.v`: every "level" is the same table (`Sym5_Ln := Sym5`,
    `tower_step_map := id`), so the "invariance" theorems are `compose5` facts, restated from
    `HigherTables.compose5_facts` (COVERED).
  * `full_9sym_invariant.v`: its `compose7` on `L5F` is a different table from the GHS one
    (e.g. `fM ∘ fO = fY`: the "absorbing" `F_in` does not absorb `I_out`); transcribed
    verbatim, facts by `decide` (TABLE). The title's "homomorphic invariant" is refuted in
    `HigherTables.l5_to_l7_not_hom`.
  * `PyramidFanoFixed.v`: the pyramid is `face × FanoPoint` with the face map acting on the
    second factor (TABLE); the "Fano" lines are not a projective plane
    (`HigherTables.pyramid_lines_not_fano`).
  * `RecursiveResolutionTower.v`: one Euclid step on a record with `b > 0` (PORTED); the gcd
    facts are `HigherCounts.euclidGcd_eq_gcd` (COVERED), the √2 instances are
    `HigherCounts.sqrt2_pell` at `n = 1, 2` (COVERED).
  * `n_to_m_symbols.v`: division by 3 and `firstn/skipn` of length `|xs| mod 3` (PORTED).

  Tier: L1 (at most `propext`, `Classical.choice`, `Quot.sound`).
-/
import TDLean.Symbols.HigherTables
import TDLean.Symbols.HigherCounts
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover62

open TDLean.Symbols.HigherTables

/-! ## `SelfSimilarTower.v` -/

/-- The "invariance across levels" theorems, with `tower_step_map = id` and the level `n`
  unused: idempotence, absorption by `M`, the non-associative triple.
  ORACLE: 05-higher-symbols/SelfSimilarTower.v : idempotents_at_every_level nonassoc_invariant tower_step_preserves_idempotence tower_step_preserves_absorption tower_step_preserves_nonassoc -/
theorem self_similar_cover :
    (∀ _n : ℕ, compose5 .Y .Y = .Y ∧ compose5 .O .O = .O ∧ compose5 .M .M = .M ∧
      compose5 .H .H = .H ∧ compose5 .X .X = .X) ∧
    (∀ _n : ℕ, compose5 (compose5 .X .H) .O ≠ compose5 .X (compose5 .H .O)) ∧
    (∀ s, compose5 (id s) (id s) = id s) ∧
    (∀ s, compose5 (id Sym5.M) (id s) = id Sym5.M) ∧
    compose5 (compose5 (id .X) (id .H)) (id .O) ≠ compose5 (id .X) (compose5 (id .H) (id .O)) :=
  let h := compose5_facts
  ⟨fun _ => ⟨h.2.2.1 _, h.2.2.1 _, h.2.2.1 _, h.2.2.1 _, h.2.2.1 _⟩, fun _ => h.2.2.2.2,
    h.2.2.1, fun s => (h.2.1 s).1, h.2.2.2.2⟩

/-- `master_self_similarity`: every symbol is one of five, `2⁵ − 1 = 31`, three idempotents,
  `M` absorbs, the non-associative triple, and `n + 1 < n + 2`, `1 ≤ n + 1` (its "observer").
  ORACLE: 05-higher-symbols/SelfSimilarTower.v : master_self_similarity -/
theorem master_self_similarity (n : ℕ) :
    (∀ s : Sym5, s = .Y ∨ s = .O ∨ s = .M ∨ s = .H ∨ s = .X) ∧ 2 ^ 5 - 1 = 31 ∧
    (compose5 .Y .Y = .Y ∧ compose5 .M .M = .M ∧ compose5 .X .X = .X) ∧
    (∀ s, compose5 .M s = .M) ∧
    compose5 (compose5 .X .H) .O ≠ compose5 .X (compose5 .H .O) ∧
    n + 1 + 1 > n + 1 ∧ n + 1 ≥ 1 :=
  ⟨by decide, rfl, by decide, fun s => (compose5_facts.2.1 s).1, compose5_facts.2.2.2.2,
    Nat.lt_succ_self _, Nat.succ_pos _⟩

/-! ## `full_9sym_invariant.v` -/

/-- ORACLE: 05-higher-symbols/full_9sym_invariant.v : L5F -/
inductive L5F | fY | fM | fO | fH | fX | fMf | fSl
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum L5F :=
  ⟨L5F.enumList, fun x => List.mem_of_getElem? (L5F.enumList_getElem?_ctorIdx_eq x)⟩

open L5F in
/-- ORACLE: 05-higher-symbols/full_9sym_invariant.v : compose7, verbatim (first match wins) -/
def compose7F : L5F → L5F → L5F
  | fY, fY => fY | fX, fX => fY | fM, fM => fM | fO, fO => fO | fH, fH => fO
  | fMf, fMf => fMf | fSl, fSl => fY
  | fSl, fY => fO | fSl, fX => fH | fSl, fM => fMf | fSl, fO => fY | fSl, fH => fX
  | fSl, fMf => fM
  | fM, fY => fM | fY, fM => fM | fM, fX => fM | fX, fM => fM
  | fMf, fO => fMf | fO, fMf => fMf | fMf, fH => fMf | fH, fMf => fMf
  | fH, fY => fH | fY, fH => fH | fO, fY => fO | fY, fO => fO | fX, fY => fX | fY, fX => fX
  | fH, fO => fMf | fO, fH => fY | fX, fH => fO | fH, fX => fMf | fX, fO => fH | fO, fX => fMf
  | _, _ => fY

/-- ORACLE: 05-higher-symbols/full_9sym_invariant.v : Domain -/
inductive Dom9 | dI | dN | dF
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Dom9 :=
  ⟨Dom9.enumList, fun x => List.mem_of_getElem? (Dom9.enumList_getElem?_ctorIdx_eq x)⟩
/-- ORACLE: 05-higher-symbols/full_9sym_invariant.v : Codomain -/
inductive Cod9 | cI | cN | cF
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Cod9 :=
  ⟨Cod9.enumList, fun x => List.mem_of_getElem? (Cod9.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: 05-higher-symbols/full_9sym_invariant.v : phi -/
def phi9 : Dom9 → Cod9 | .dI => .cI | .dN => .cN | .dF => .cF
/-- ORACLE: 05-higher-symbols/full_9sym_invariant.v : phi_inv -/
def phi9Inv : Cod9 → Dom9 | .cI => .dI | .cN => .dN | .cF => .dF

/-- The table facts of the 7-letter `L5F` table and the 3-letter bijection. Not in the file:
  `fM` (named `F_in`) does not absorb `fO` (`fM ∘ fO = fY`).
  ORACLE: 05-higher-symbols/full_9sym_invariant.v : L5F_seven L5F_field_equations F_in_not_F_out Map_involution Map_not_fixed Map_splits_infinity L5F_closed L8_bijection L8_phi_is_Map_involution L8_one_proof_two_invariants L5_TO_L7_HOMOMORPHIC_INVARIANT -/
theorem l5f_tables :
    (∀ s : L5F, s = .fY ∨ s = .fM ∨ s = .fO ∨ s = .fH ∨ s = .fX ∨ s = .fMf ∨ s = .fSl) ∧
    (compose7F .fY .fY = .fY ∧ compose7F .fX .fX = .fY ∧ compose7F .fM .fM = .fM ∧
      compose7F .fSl .fSl = .fY ∧ compose7F .fO .fO = .fO ∧ compose7F .fH .fH = .fO ∧
      compose7F .fMf .fMf = .fMf) ∧
    L5F.fM ≠ .fMf ∧ compose7F .fSl .fSl ≠ .fSl ∧
    (compose7F .fSl .fM = .fMf ∧ compose7F .fSl .fMf = .fM) ∧
    (∀ a b : L5F, ∃ c : L5F, compose7F a b = c) ∧
    ((∀ d, phi9Inv (phi9 d) = d) ∧ (∀ c, phi9 (phi9Inv c) = c) ∧ Function.Injective phi9 ∧
      Function.Surjective phi9 ∧ phi9 .dI = .cI ∧ phi9 .dN = .cN ∧ phi9 .dF = .cF ∧
      phi9Inv .cI = .dI ∧ phi9Inv .cN = .dN ∧ phi9Inv .cF = .dF) ∧
    (compose7F .fSl (compose7F .fSl .fY) = .fY ∧ compose7F .fSl (compose7F .fSl .fX) = .fX ∧
      compose7F .fSl (compose7F .fSl .fM) = .fM) ∧
    (∀ s, compose5 .M s = .M ∧ compose5 s .M = .M) ∧
    compose7F .fM .fO = .fY := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun a b => ⟨_, rfl⟩,
    ⟨by decide, by decide, fun a b h => ?_, fun c => ⟨phi9Inv c, by cases c <;> rfl⟩,
      by decide⟩, by decide, fun s => (compose5_facts.2.1 s), by decide⟩
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ## `PyramidFanoFixed.v` -/

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : PyramidFace -/
inductive PyramidFace | FI | FN | IN | Base
  deriving DecidableEq, Fintype

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : pyramid_map (on `face × point`) -/
def pyramidMap (pp : PyramidFace × FanoPoint) : PyramidFace × FanoPoint := (pp.1, faceMap pp.2)

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : is_apex -/
def isApex (pp : PyramidFace × FanoPoint) : Bool := pp.2 == .Map

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : GaussInt (with `on_diagonal`) -/
def onDiagonal (z : ℕ × ℕ) : Prop := z.1 = z.2

instance : DecidablePred onDiagonal := fun z => inferInstanceAs (Decidable (z.1 = z.2))

/-- The pyramid's table facts (`tri_op` is `GHS.gForward`). `fano_seven_points` lists every
  constructor; `seven_fano_lines` counts the file's list.
  ORACLE: 05-higher-symbols/PyramidFanoFixed.v : fano_seven_points apex_is_unique_fixed_point pyramid_map_involution pyramid_fixed_iff_apex apex_exists_on_every_face base_is_absorbing pyramid_is_fixed_solid seven_fano_points seven_fano_lines apex_on_three_lines apex_on_diagonal diagonal_is_fixed -/
theorem pyramid_tables :
    (∀ p : FanoPoint, p = .Iin ∨ p = .Nin ∨ p = .Fin ∨ p = .Map ∨ p = .Iout ∨ p = .Nout ∨
      p = .Fout) ∧
    (∀ p, faceMap p = p ↔ p = .Map) ∧
    (∀ pp, pyramidMap (pyramidMap pp) = pp) ∧
    (∀ pp, pyramidMap pp = pp ↔ isApex pp = true) ∧
    (∀ f, isApex (f, .Map) = true) ∧
    (∀ s, TDLean.Packages.GHS.gForward .F s = .F) ∧
    (Finset.univ : Finset FanoPoint).card = 7 ∧ fanoLines.length = 7 ∧
    (fanoLines.filter (fun l => FanoPoint.Map ∈ l)).length = 3 ∧
    onDiagonal (1, 1) ∧ ¬ onDiagonal (1, 0) ∧ ¬ onDiagonal (0, 1) := by
  decide

/-! ## `RecursiveResolutionTower.v` -/

/-- ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : Level -/
structure RLevel where
  a : ℕ
  b : ℕ
  pos : 0 < b

/-- ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : resolve_step -/
def resolveStep (lv : RLevel) : Option RLevel :=
  match h : lv.a % lv.b with
  | 0 => none
  | r + 1 => some ⟨lv.b, r + 1, Nat.succ_pos r⟩

/-- One Euclid step: it stops exactly when the remainder is `0`, else the new divisor is the
  remainder, smaller than the old one.
  ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : step_none_iff_exact step_decreases -/
theorem resolveStep_facts :
    (∀ lv, resolveStep lv = none ↔ lv.a % lv.b = 0) ∧
    (∀ lv lv', resolveStep lv = some lv' → lv'.b < lv.b) := by
  refine ⟨fun lv => ?_, fun lv lv' h => ?_⟩
  · unfold resolveStep; split <;> simp_all
  · unfold resolveStep at h
    split at h
    · cases h
    · rename_i r hr; cases h; show r + 1 < lv.b; have := Nat.mod_lt lv.a lv.pos; omega

open TDLean.Symbols.HigherCounts in
/-- The gcd facts from `euclidGcd_eq_gcd`; the √2 instances from `sqrt2_pell` (`n = 1`:
  `3² − 2·2² = 1`; `n = 2`: `7² − 2·5² = −1`, i.e. `7·7 + 1 = 2·5·5`).
  ORACLE: 05-higher-symbols/RecursiveResolutionTower.v : gcd_is_tower_limit euclidean_terminates sqrt2_convergent_2 approx_sqrt2_level2 master_recursive_resolution -/
theorem recursive_cover :
    (∀ a b : ℕ, 0 < b → euclidGcd a b (a + b) = Nat.gcd a b) ∧
    (∀ a b : ℕ, 0 < b → ∃ k, k ≤ b ∧ euclidGcd a b k = Nat.gcd a b) ∧
    ((conv 1).1 ^ 2 - 2 * (conv 1).2 ^ 2 = 1 ∧ conv 1 = (3, 2)) ∧
    ((conv 2).1 ^ 2 - 2 * (conv 2).2 ^ 2 = -1 ∧ conv 2 = (7, 5)) ∧
    ((∀ lv, resolveStep lv = none ↔ lv.a % lv.b = 0) ∧
      (∀ lv lv', resolveStep lv = some lv' → lv'.b < lv.b) ∧
      Nat.gcd 3 4 = 1 ∧ Nat.gcd 4 5 = 1 ∧ 3 * 3 = 2 * 2 * 2 + 1 ∧ 7 * 7 + 1 = 2 * 5 * 5) :=
  ⟨fun a b _ => euclidGcd_eq_gcd _ _ _ (by omega),
    fun a b _ => ⟨b, le_refl _, euclidGcd_eq_gcd _ _ _ (le_refl _)⟩,
    ⟨by rw [sqrt2_pell]; norm_num, rfl⟩, ⟨by rw [sqrt2_pell]; norm_num, rfl⟩,
    ⟨resolveStep_facts.1, resolveStep_facts.2, by decide, by decide, rfl, rfl⟩⟩

/-! ## `n_to_m_symbols.v` -/

/-- ORACLE: 05-higher-symbols/n_to_m_symbols.v : Residue -/
inductive Residue | R0 | R1 | R2
  deriving DecidableEq

/-- ORACLE: 05-higher-symbols/n_to_m_symbols.v : classify_residue -/
def classifyResidue (n : ℕ) : Residue :=
  match n % 3 with
  | 0 => .R0
  | 1 => .R1
  | _ => .R2

/-- ORACLE: 05-higher-symbols/n_to_m_symbols.v : sym_sum -/
def symSum : List ℕ → ℕ | [] => 0 | x :: t => x + symSum t
/-- ORACLE: 05-higher-symbols/n_to_m_symbols.v : sym_prod -/
def symProd : List ℕ → ℕ | [] => 1 | x :: t => x * symProd t

theorem symSum_append (xs ys : List ℕ) : symSum (xs ++ ys) = symSum xs + symSum ys := by
  induction xs with
  | nil => simp [symSum]
  | cons x t ih => simp [symSum, ih]; omega

theorem symProd_append (xs ys : List ℕ) : symProd (xs ++ ys) = symProd xs * symProd ys := by
  induction xs with
  | nil => simp [symProd]
  | cons x t ih => simp [symProd, ih, Nat.mul_assoc]

/-- ORACLE: 05-higher-symbols/n_to_m_symbols.v : residue_symbols -/
def residueSymbols (xs : List ℕ) : List ℕ := xs.take (xs.length % 3)
/-- ORACLE: 05-higher-symbols/n_to_m_symbols.v : core_symbols -/
def coreSymbols (xs : List ℕ) : List ℕ := xs.drop (xs.length % 3)

/-- Division by three, the residue classes, and the residue/core split of a list.
  ORACLE: 05-higher-symbols/n_to_m_symbols.v : residue_in_range residue_exhaustive triadic_res_lt3 r1_one_I_symbol r2_pair_straddling exact_triadic_zero_residue base1_correct base2_correct base3_correct residue_bounded_by_2 triadic_quotient_smaller core_divisible_by_3 residue_at_most_2 core_residue_reconstruct core_residue_sum core_residue_prod extend_to_triadic_min residue_universally_bounded correction_cost_O1 solver_terminates_at_3 -/
theorem triadic_split :
    (∀ n, n % 3 < 3 ∧ n % 3 ≤ 2) ∧
    (∀ n, classifyResidue n = .R0 ∨ classifyResidue n = .R1 ∨ classifyResidue n = .R2) ∧
    (∀ n, n % 3 = 1 → ∃ q, n = 3 * q + 1) ∧ (∀ n, n % 3 = 2 → ∃ q, n = 3 * q + 2) ∧
    (∀ k, (List.replicate (3 * k) 0).length % 3 = 0) ∧
    (∀ x, symSum [x] = x ∧ symProd [x] = x) ∧
    (∀ a b, symSum [a, b] = a + b ∧ symProd [a, b] = a * b) ∧
    (∀ a b c, symSum [a, b, c] = a + b + c ∧ symProd [a, b, c] = a * b * c) ∧
    (∀ n, 3 ≤ n → n / 3 < n) ∧
    (∀ xs, (coreSymbols xs).length % 3 = 0) ∧
    (∀ xs, (residueSymbols xs).length ≤ 2) ∧
    (∀ xs, residueSymbols xs ++ coreSymbols xs = xs) ∧
    (∀ xs, symSum xs = symSum (residueSymbols xs) + symSum (coreSymbols xs)) ∧
    (∀ xs, symProd xs = symProd (residueSymbols xs) * symProd (coreSymbols xs)) ∧
    (∀ xs : List ℕ, xs.length < 3 → ∃ pad : List ℕ,
      (xs ++ pad).length = 3 ∧ symSum (xs ++ pad) = symSum xs + symSum pad) ∧
    (∀ n, n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) ∧
    (∀ xs : List ℕ, 3 ≤ xs.length → 3 ≤ (coreSymbols xs).length ∨ xs.length = 3) := by
  have hmod : ∀ n, n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := fun n => by omega
  have hrec : ∀ xs : List ℕ, residueSymbols xs ++ coreSymbols xs = xs :=
    fun xs => List.take_append_drop _ _
  refine ⟨fun n => ⟨Nat.mod_lt _ (by decide), by omega⟩, fun n => ?_,
    fun n h => ⟨n / 3, by omega⟩, fun n h => ⟨n / 3, by omega⟩,
    fun k => by simp, fun x => by simp [symSum, symProd],
    fun a b => by simp [symSum, symProd], fun a b c => ⟨by simp only [symSum]; omega, by simp only [symProd]; ring⟩,
    fun n h => Nat.div_lt_self (by omega) (by decide),
    fun xs => by simp only [coreSymbols, List.length_drop]; omega,
    fun xs => by simp only [residueSymbols, List.length_take]; omega,
    hrec, fun xs => ?_, fun xs => ?_, fun xs h => ⟨List.replicate (3 - xs.length) 0, ?_, symSum_append _ _⟩,
    hmod, fun xs h => ?_⟩
  · unfold classifyResidue
    rcases hmod n with h | h | h <;> simp [h]
  · conv_lhs => rw [← hrec xs]
    exact symSum_append _ _
  · conv_lhs => rw [← hrec xs]
    exact symProd_append _ _
  · simp; omega
  · simp only [coreSymbols, List.length_drop]; omega

end TDLean.Symbols.CoqCover62
