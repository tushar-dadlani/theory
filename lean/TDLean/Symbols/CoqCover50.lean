/-
  TDLean.Symbols.CoqCover50 -- the unnamed results of `05-higher-symbols/AxisSymbolCounts.v`
  and `05-higher-symbols/SevenSymbolInvariant.v`.

  Both files are finite composition tables and literal counts. Every result is TABLE: the
  definitions are transcribed verbatim and each block of results is one `decide`.
  Where an existing theorem already says more, it is cited (`HigherCounts.axis_equiv`,
  `HigherCounts.div45_identity`, `HigherTables.gaussian_swap`).

  Honest notes.
  * `AxisSymbolCounts.v`: `count_0 := 5`, `count_45 := 2`, `count_90 := 3` are literals, so
    `axis_symbol_counts`, `total_symbol_count`, `count_*_prime`, `primorial_product`,
    `structural_ordering` are arithmetic on literals; the cardinality content is
    `HigherCounts.axis_equiv` (`Sym90 ⊕ Sym45 ≃ Sym0`). `and_90` is `({0, ±1}, ×)`.
  * `SevenSymbolInvariant.v`: `map_dim`, `gi_conj` and `tower7_step` are the identity, so
    `map_preserves_fixed`, `conj_preserves_norm`, `tower7_preserves_*` are `rfl`-trivial;
    `observer_descends` is `n + 2 > n + 1`; `rep_has_seven_fields` is `7 = 3 + 1 + 3`
    on literals. `sym7_compose`'s `Map ∘ Map = I_in` (named `map_involution`) does not make
    `Map` an identity: it is a table entry.

  Tier: L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Tactic.DeriveFintype
import TDLean.Symbols.HigherCounts
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover50

open TDLean.Symbols.HigherCounts

/-! ## `AxisSymbolCounts.v` -/

/-- `and_90`, verbatim on `HigherCounts.Sym90`. -/
def and90 : Sym90 → Sym90 → Sym90
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

def count90 : ℕ := 3
def count45 : ℕ := 2
def count0 : ℕ := 5

/-- `is_prime` of the file, verbatim. -/
def IsPrimeV (n : ℕ) : Prop := n ≥ 2 ∧ ∀ a b : ℕ, n = a * b → a = 1 ∨ b = 1

/-- A bounded check suffices for `IsPrimeV`: a factorisation of `n ≥ 2` has factors `≤ n`. -/
theorem isPrimeV_of_bounded (n : ℕ) (h2 : n ≥ 2)
    (h : ∀ a, a ≤ n → ∀ b, b ≤ n → n = a * b → a = 1 ∨ b = 1) : IsPrimeV n := by
  refine ⟨h2, fun a b hab => ?_⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; rw [Nat.mul_zero] at hab; omega
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; rw [Nat.zero_mul] at hab; omega
  have ha' : a ≤ n := by rw [hab]; exact Nat.le_mul_of_pos_right a hb
  have hb' : b ≤ n := by rw [hab]; exact Nat.le_mul_of_pos_left b ha
  exact h a ha' b hb' hab

/-- The symbol tables of `AxisSymbolCounts.v`: exhaustion, distinctness, `and_90` identity /
  inverse / absorption, the projections' covering and disjointness, `div_45` (`fwd` is its
  identity, see `HigherCounts.div45_identity`), and the literal counts.
  ORACLE: 05-higher-symbols/AxisSymbolCounts.v : sym90_exactly_three sym90_all_distinct and_90_identity and_90_N_inverse and_90_F_absorb axis_90_symbol_count sym45_exactly_two sym45_two_distinct diagonal_period_two axis_45_symbol_count sym0_exactly_five sym0_all_distinct proj_images_disjoint axis_0_symbol_count sym0_partition sym0_partition_exhaustive axis_symbol_counts total_symbol_count zero_axis_is_sum primorial_product zero_axis_is_union_of_projections structural_ordering ordering_is_sum -/
theorem axis_tables :
    (∀ s : Sym90, s = .I ∨ s = .N ∨ s = .F) ∧
    (Sym90.I ≠ .N ∧ Sym90.N ≠ .F ∧ Sym90.I ≠ .F) ∧
    (∀ s, and90 .I s = s ∧ and90 s .I = s) ∧ and90 .N .N = .I ∧ (∀ s, and90 .F s = .F) ∧
    count90 = 3 ∧
    (∀ s : Sym45, s = .fwd ∨ s = .inv) ∧ Sym45.fwd ≠ .inv ∧
    (div45 .fwd .fwd = .fwd ∧ div45 .inv .inv = .fwd) ∧ count45 = 2 ∧
    (∀ s : Sym0, s = .zero ∨ s = .one ∨ s = .plus ∨ s = .minus ∨ s = .times) ∧
    (Sym0.zero ≠ .one ∧ Sym0.zero ≠ .plus ∧ Sym0.zero ≠ .minus ∧ Sym0.zero ≠ .times ∧
      Sym0.one ≠ .plus ∧ Sym0.one ≠ .minus ∧ Sym0.one ≠ .times ∧ Sym0.plus ≠ .minus ∧
      Sym0.plus ≠ .times ∧ Sym0.minus ≠ .times) ∧
    (∀ (a : Sym90) (b : Sym45), proj (.inl a) ≠ proj (.inr b)) ∧
    count0 = count90 + count45 ∧
    (∀ s : Sym0, (∃ a : Sym90, proj (.inl a) = s) ∨ (∃ b : Sym45, proj (.inr b) = s)) ∧
    (proj (.inl .F) = .zero ∧ proj (.inl .I) = .one ∧ proj (.inr .fwd) = .plus ∧
      proj (.inl .N) = .minus ∧ proj (.inr .inv) = .times) ∧
    (count0 = 5 ∧ count45 = 2 ∧ count90 = 3) ∧ count0 + count45 + count90 = 10 ∧
    count0 * count45 * count90 = 30 ∧ (count45 < count90 ∧ count90 < count0) := by
  and_intros <;> decide

/-- The three counts are prime in the file's sense (a bounded check).
  ORACLE: 05-higher-symbols/AxisSymbolCounts.v : count_0_prime count_45_prime count_90_prime master_five_two_three -/
theorem axis_counts_prime : IsPrimeV count0 ∧ IsPrimeV count45 ∧ IsPrimeV count90 := by
  refine ⟨?_, ?_, ?_⟩
  · show IsPrimeV 5; exact isPrimeV_of_bounded 5 (by decide) (by decide)
  · show IsPrimeV 2; exact isPrimeV_of_bounded 2 (by decide) (by decide)
  · show IsPrimeV 3; exact isPrimeV_of_bounded 3 (by decide) (by decide)

/-! ## `SevenSymbolInvariant.v` -/

inductive SymDim | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum SymDim :=
  ⟨SymDim.enumList, fun x => List.mem_of_getElem? (SymDim.enumList_getElem?_ctorIdx_eq x)⟩

def dimCompose : SymDim → SymDim → SymDim
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

def resolve (d : SymDim) : SymDim := dimCompose d d

/-- `map_dim`, verbatim: the identity. -/
def mapDim (d : SymDim) : SymDim := d

inductive InSym | I | N | F deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum InSym :=
  ⟨InSym.enumList, fun x => List.mem_of_getElem? (InSym.enumList_getElem?_ctorIdx_eq x)⟩
inductive OutSym | I | N | F deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum OutSym :=
  ⟨OutSym.enumList, fun x => List.mem_of_getElem? (OutSym.enumList_getElem?_ctorIdx_eq x)⟩

def mapInToOut : InSym → OutSym | .I => .I | .N => .N | .F => .F

inductive Sym7 | Iin | Nin | Fn | Map | Iout | Nout | Fout
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym7 :=
  ⟨Sym7.enumList, fun x => List.mem_of_getElem? (Sym7.enumList_getElem?_ctorIdx_eq x)⟩

inductive Role | domain | operator | codomain deriving DecidableEq

def role : Sym7 → Role
  | .Iin | .Nin | .Fn => .domain
  | .Map => .operator
  | .Iout | .Nout | .Fout => .codomain

/-- `sym7_compose`, verbatim (first matching clause wins, as in Rocq). -/
def compose7 : Sym7 → Sym7 → Sym7
  | .Iin, .Iin => .Iin | .Nin, .Nin => .Iin | .Fn, .Fn => .Fn
  | .Iout, .Iout => .Iout | .Nout, .Nout => .Iout | .Fout, .Fout => .Fout
  | .Map, .Map => .Iin
  | .Map, .Iin => .Iout | .Map, .Nin => .Nout | .Map, .Fn => .Fout
  | .Map, .Iout => .Iin | .Map, .Nout => .Nin | .Map, .Fout => .Fn
  | .Fn, _ => .Fn
  | _, .Fn => .Fn
  | .Fout, _ => .Fout
  | _, .Fout => .Fout
  | _, _ => .Iin

def angle7 : Sym7 → ℕ
  | .Iin | .Iout => 45 | .Nin | .Nout => 90 | .Fn | .Fout => 0 | .Map => 45

def tower7Step (s : Sym7) : Sym7 := s

def inCount : ℕ := 3
def outCount : ℕ := 3
def mapCount : ℕ := 1
def dimCount : ℕ := 3
def sym7Count : ℕ := 7

/-- The finite tables of `SevenSymbolInvariant.v`.
  ORACLE: 05-higher-symbols/SevenSymbolInvariant.v : three_dimensions dims_distinct exactly_three_dims I_is_fixed F_is_fixed N_resolves_to_I resolved_is_fixed resolution_in_two_steps I_resolved F_resolved N_not_fixed N_maps_to_fixed exactly_one_map map_preserves_fixed three_inputs three_outputs map_surjective map_injective exactly_seven count_is_seven operator_count rep_has_seven_fields -/
theorem seven_dim_tables :
    (∀ d : SymDim, d = .I ∨ d = .N ∨ d = .F) ∧
    (SymDim.I ≠ .N ∧ SymDim.N ≠ .F ∧ SymDim.I ≠ .F) ∧ dimCount = 3 ∧
    dimCompose .I .I = .I ∧ dimCompose .F .F = .F ∧ dimCompose .N .N = .I ∧
    (∀ d, dimCompose (resolve d) (resolve d) = resolve d) ∧
    (∀ d, let d1 := dimCompose d d; let d2 := dimCompose d1 d1; dimCompose d2 d2 = d2) ∧
    dimCompose .F .F = .F ∧ dimCompose .N .N ≠ .N ∧
    dimCompose (resolve .N) (resolve .N) = resolve .N ∧ mapCount = 1 ∧
    (∀ d, dimCompose d d = d → dimCompose (mapDim d) (mapDim d) = mapDim d) ∧
    inCount = 3 ∧ outCount = 3 ∧
    (∀ o : OutSym, ∃ i, mapInToOut i = o) ∧
    (∀ i1 i2, mapInToOut i1 = mapInToOut i2 → i1 = i2) ∧
    (∀ s : Sym7, s = .Iin ∨ s = .Nin ∨ s = .Fn ∨ s = .Map ∨ s = .Iout ∨ s = .Nout ∨
      s = .Fout) ∧
    inCount + mapCount + outCount = sym7Count ∧
    (([Sym7.Iin, .Nin, .Fn, .Map, .Iout, .Nout, .Fout].filter
      (fun s => decide (role s = .operator))).length = 1) ∧
    7 = inCount + mapCount + outCount := by
  and_intros <;> decide

/-- The 21 disequalities of the constructors.
  ORACLE: 05-higher-symbols/SevenSymbolInvariant.v : seven_all_distinct -/
theorem seven_all_distinct' :
    Sym7.Iin ≠ .Nin ∧ Sym7.Iin ≠ .Fn ∧ Sym7.Iin ≠ .Map ∧ Sym7.Iin ≠ .Iout ∧
    Sym7.Iin ≠ .Nout ∧ Sym7.Iin ≠ .Fout ∧ Sym7.Nin ≠ .Fn ∧ Sym7.Nin ≠ .Map ∧
    Sym7.Nin ≠ .Iout ∧ Sym7.Nin ≠ .Nout ∧ Sym7.Nin ≠ .Fout ∧ Sym7.Fn ≠ .Map ∧
    Sym7.Fn ≠ .Iout ∧ Sym7.Fn ≠ .Nout ∧ Sym7.Fn ≠ .Fout ∧ Sym7.Map ≠ .Iout ∧
    Sym7.Map ≠ .Nout ∧ Sym7.Map ≠ .Fout ∧ Sym7.Iout ≠ .Nout ∧ Sym7.Iout ≠ .Fout ∧
    Sym7.Nout ≠ .Fout := by
  decide

/-- The `sym7_compose` table entries, closure, the axis angles and `tower7_step` (the
  identity).
  ORACLE: 05-higher-symbols/SevenSymbolInvariant.v : domain_I_fixed domain_F_fixed domain_N_resolves codomain_I_fixed codomain_F_fixed codomain_N_resolves map_I map_N map_F map_I_inv map_N_inv map_F_inv sym7_closed sym7_in_sym7 map_on_diagonal I_same_axis N_same_axis F_same_axis tower7_preserves_composition tower7_preserves_fixed_points SEVEN_SYMBOL_INVARIANT -/
theorem seven_compose_tables :
    compose7 .Iin .Iin = .Iin ∧ compose7 .Fn .Fn = .Fn ∧ compose7 .Nin .Nin = .Iin ∧
    compose7 .Iout .Iout = .Iout ∧ compose7 .Fout .Fout = .Fout ∧
    compose7 .Nout .Nout = .Iout ∧ compose7 .Map .Map = .Iin ∧
    compose7 .Map .Iin = .Iout ∧ compose7 .Map .Nin = .Nout ∧ compose7 .Map .Fn = .Fout ∧
    compose7 .Map .Iout = .Iin ∧ compose7 .Map .Nout = .Nin ∧ compose7 .Map .Fout = .Fn ∧
    (∀ a b, ∃ c, compose7 a b = c) ∧
    (∀ a b, let c := compose7 a b; c = .Iin ∨ c = .Nin ∨ c = .Fn ∨ c = .Map ∨
      c = .Iout ∨ c = .Nout ∨ c = .Fout) ∧
    angle7 .Map = angle7 .Iin ∧ angle7 .Iin = angle7 .Iout ∧ angle7 .Nin = angle7 .Nout ∧
    angle7 .Fn = angle7 .Fout ∧
    (∀ a b, compose7 (tower7Step a) (tower7Step b) = tower7Step (compose7 a b)) ∧
    (∀ s, compose7 s s = s → compose7 (tower7Step s) (tower7Step s) = tower7Step s) := by
  and_intros <;> decide

/-- `swap` on `TPoint = ℕ × ℕ`: an involution whose fixed points are the diagonal; and
  `gi_conj`, which is the identity, preserves the norm (see `HigherTables.gaussian_swap` for
  the real conjugation). The observer denominators `n + 1` increase and are positive.
  ORACLE: 05-higher-symbols/SevenSymbolInvariant.v : swap_involution fixed_iff_diagonal conj_preserves_norm observer_descends observer_never_zero -/
theorem seven_point_facts :
    (∀ p : ℕ × ℕ, p.swap.swap = p) ∧ (∀ p : ℕ × ℕ, p.swap = p ↔ p.1 = p.2) ∧
    (∀ a b : ℕ, (fun z : ℕ × ℕ => z.1 * z.1 + z.2 * z.2) (a, b) =
      (fun z : ℕ × ℕ => z.1 * z.1 + z.2 * z.2) (a, b)) ∧
    (∀ n : ℕ, (n + 1) + 1 > n + 1) ∧ (∀ n : ℕ, n + 1 ≥ 1) := by
  refine ⟨fun p => Prod.swap_swap p, fun ⟨a, b⟩ => ?_, fun _ _ => rfl,
    fun n => Nat.lt_succ_self _, fun n => Nat.succ_pos n⟩
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

end TDLean.Symbols.CoqCover50
