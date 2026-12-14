/-
  TDLean.Synthesis.CoqCover2 -- unnamed results of `06-synthesis/SymbolicReasoningTheory.v`
  (the seven symbol tables) and `06-synthesis/Teaching.v` (the finite state machine behind the
  web app's onboarding: capability sets, the four orders, the chatbot modes).

  Only tables with operational content are ported; literal relabellings, enum exhaustiveness
  without operations, `True`, and conclusions that restate a hypothesis are recorded as
  NOT-PORTED in `docs/migration/dispositions/06-synthesis.tsv`. Tier: L1 or below.
-/
import TDLean.Synthesis.Cores
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

namespace TDLean.Synthesis.CoqCover2

open TDLean.Synthesis.Cores

instance : Fintype Sym3 := ⟨{.I, .N, .F}, fun s => by cases s <;> decide⟩

/-! ## `SymbolicReasoningTheory.v`, level 2: `Sym2 = Bool` (`B0 = false`, `op_OR = ||`) -/

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : two_symbols two_distinct de_morgan_zero de_morgan_one de_morgan_full -/
theorem level2_table :
    (∀ s : Bool, s = false ∨ s = true) ∧ false ≠ true ∧
    (∀ a b : Bool, (a || b) = false → a = false ∧ b = false) ∧
    (∀ a b : Bool, (a && b) = true → a = true ∧ b = true) ∧
    (∀ a b : Bool, (!(a || b)) = (!a && !b)) := by decide

/-! ## level 3: the triadic table is `Cores.fieldOp` -/

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : three_symbols three_distinct A1_identity A2_inverse A3_infinity I_idempotent F_idempotent N_resolves sym3_closed -/
theorem level3_table :
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧ (Sym3.I ≠ .N ∧ Sym3.N ≠ .F ∧ Sym3.I ≠ .F) ∧
    (∀ s, fieldOp .I s = s ∧ fieldOp s .I = s) ∧ fieldOp .N .N = .I ∧
    (∀ s, fieldOp .F s = .F ∧ fieldOp s .F = .F) ∧ fieldOp .I .I = .I ∧ fieldOp .F .F = .F ∧
    (∀ a b, fieldOp a b = .I ∨ fieldOp a b = .N ∨ fieldOp a b = .F) := by decide

/-! ## level 4: swap and division -/

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : fixed_iff_diag -/
theorem fixed_iff_diag (p : ℕ × ℕ) : p.swap = p ↔ p.1 = p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h⟩⟩

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : div_reconstructs remainder_bounded exact_div_on_diagonal -/
theorem division_facts (a b : ℕ) (hb : 0 < b) :
    a / b * b + a % b = a ∧ a % b < b ∧ (a % b = 0 ↔ b ∣ a) :=
  ⟨by rw [Nat.mul_comm]; exact Nat.div_add_mod a b, Nat.mod_lt a hb, Nat.dvd_iff_mod_eq_zero.symm⟩

/-! ## level 5: the five-symbol table -/

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : Sym5 -/
inductive Sym5 | Y | O | M | H | X
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym5 :=
  ⟨Sym5.enumList, fun x => List.mem_of_getElem? (Sym5.enumList_getElem?_ctorIdx_eq x)⟩

open Sym5 in
/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : compose5, verbatim. -/
def compose5 : Sym5 → Sym5 → Sym5
  | Y, Y => Y | O, O => O | M, M => M | H, H => H | X, X => X
  | M, _ => M | _, M => M
  | H, Y => H | Y, H => H
  | H, O => M | O, H => Y
  | O, Y => O | Y, O => O
  | X, Y => X | Y, X => X
  | X, H => O | H, X => M
  | X, O => H | O, X => M

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : five_symbols M_absorbs nonassoc_witness sym5_closed always_31_streams observer_descends observer_never_zero tower_master -/
theorem level5_table :
    (∀ s : Sym5, s = .Y ∨ s = .O ∨ s = .M ∨ s = .H ∨ s = .X) ∧ (∀ s, compose5 .M s = .M) ∧
    compose5 (compose5 .X .H) .O ≠ compose5 .X (compose5 .H .O) ∧
    (∀ a b, compose5 a b = .Y ∨ compose5 a b = .O ∨ compose5 a b = .M ∨ compose5 a b = .H ∨
      compose5 a b = .X) ∧
    (compose5 .Y .Y = .Y ∧ compose5 .M .M = .M ∧ compose5 .X .X = .X) ∧ 2 ^ 5 - 1 = 31 ∧
    ∀ n : ℕ, n + 1 + 1 > n + 1 ∧ n + 1 ≥ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun n => ⟨?_, ?_⟩⟩ <;>
    omega

end

/-! ## levels 6 and 7: domain, map, codomain -/

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : Sym7 -/
inductive Sym7 | Iin | Nin | Fi | Map | Iout | Nout | Fout
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym7 :=
  ⟨Sym7.enumList, fun x => List.mem_of_getElem? (Sym7.enumList_getElem?_ctorIdx_eq x)⟩

open Sym7 in
/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : sym7_compose, verbatim (first match wins). -/
def sym7Compose : Sym7 → Sym7 → Sym7
  | Iin, Iin => Iin | Nin, Nin => Iin | Fi, Fi => Fi
  | Iout, Iout => Iout | Nout, Nout => Iout | Fout, Fout => Fout
  | Map, Map => Iin
  | Map, Iin => Iout | Map, Nin => Nout | Map, Fi => Fout
  | Map, Iout => Iin | Map, Nout => Nin | Map, Fout => Fi
  | Fi, _ => Fi | _, Fi => Fi
  | Fout, _ => Fout | _, Fout => Fout
  | _, _ => Iin

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : embed3to7_in embed3to7_out -/
def embedIn : Sym3 → Sym7 | .I => .Iin | .N => .Nin | .F => .Fi
def embedOut : Sym3 → Sym7 | .I => .Iout | .N => .Nout | .F => .Fout

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : embed5to7 dim_of sym5_to_sym3 resolve -/
def embed5to7 : Sym5 → Sym7 | .Y => .Iin | .M => .Fi | .X => .Nin | .O => .Iout | .H => .Nout
def dimOf : Sym7 → Sym3
  | .Iin | .Iout | .Map => .I | .Nin | .Nout => .N | .Fi | .Fout => .F
def sym5to3 : Sym5 → Sym3 | .Y => .I | .M => .F | .X => .N | .O => .I | .H => .N
def resolve : Sym7 → Sym7
  | .Fi | .Fout => .Fi | _ => .Iin

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : sym6_side -- `Sym6` is `Bool × Sym3`
  (side, symbol); three symbols per side. -/
def side6 : List (Bool × Sym3) := [(true, .I), (true, .N), (true, .F), (false, .I), (false, .N),
  (false, .F)]

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : six_symbols three_per_side -/
theorem level6_table :
    (∀ s : Bool × Sym3, s ∈ side6) ∧ (side6.filter (·.1)).length = 3 ∧
    (side6.filter (fun s => !s.1)).length = 3 := by
  refine ⟨fun ⟨b, s⟩ => ?_, rfl, rfl⟩
  cases b <;> cases s <;> decide

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : seven_symbols seven_distinct domain_I_fixed domain_F_fixed domain_N_resolves codomain_I_fixed codomain_F_fixed codomain_N_resolves map_I map_N map_F map_I_inv map_N_inv map_F_inv sym7_closed map_not_fixed map_resolves_in_two -/
theorem level7_table :
    Fintype.card Sym7 = 7 ∧
    (sym7Compose .Iin .Iin = .Iin ∧ sym7Compose .Fi .Fi = .Fi ∧ sym7Compose .Nin .Nin = .Iin) ∧
    (sym7Compose .Iout .Iout = .Iout ∧ sym7Compose .Fout .Fout = .Fout ∧
      sym7Compose .Nout .Nout = .Iout) ∧
    (sym7Compose .Map .Iin = .Iout ∧ sym7Compose .Map .Nin = .Nout ∧
      sym7Compose .Map .Fi = .Fout) ∧
    (sym7Compose .Map .Iout = .Iin ∧ sym7Compose .Map .Nout = .Nin ∧
      sym7Compose .Map .Fout = .Fi) ∧
    sym7Compose .Map .Map ≠ .Map ∧
    sym7Compose (sym7Compose .Map .Map) (sym7Compose .Map .Map) = sym7Compose .Map .Map := by
  decide

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : embed3to7_in_injective embed3to7_out_injective domain_codomain_disjoint gap_distinct topos_covers round_trip resolved_fixed resolve_idempotent resolve_to_two -/
theorem bridge_table :
    Function.Injective embedIn ∧ Function.Injective embedOut ∧
    (∀ a b, embedIn a ≠ embedOut b) ∧ (∀ s, embedIn s ≠ .Map) ∧ (∀ s, embedOut s ≠ .Map) ∧
    (∀ s : Sym7, (∃ d, embedIn d = s) ∨ s = .Map ∨ ∃ d, embedOut d = s) ∧
    (∀ s, dimOf (embed5to7 s) = sym5to3 s) ∧
    (∀ s, sym7Compose (resolve s) (resolve s) = resolve s) ∧
    (∀ s, resolve (resolve s) = resolve s) ∧ (∀ s, resolve s = .Iin ∨ resolve s = .Fi) := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, by decide, by decide, by decide, fun s => ?_, by decide,
    by decide, by decide, by decide⟩
  · cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · cases s
    exacts [.inl ⟨.I, rfl⟩, .inl ⟨.N, rfl⟩, .inl ⟨.F, rfl⟩, .inr (.inl rfl), .inr (.inr ⟨.I, rfl⟩),
      .inr (.inr ⟨.N, rfl⟩), .inr (.inr ⟨.F, rfl⟩)]

end

/-- `Sym5` embeds into `Sym7`. -/
theorem embed5to7_injective : Function.Injective embed5to7 := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- ORACLE: 06-synthesis/SymbolicReasoningTheory.v : SYMBOLIC_REASONING_MASTER -- the
  non-literal conjuncts (`3 + 3 = 6`, `3 + 1 + 3 = 7` and the one-point level are omitted). -/
theorem SYMBOLIC_REASONING_MASTER :
    (∀ a b : Bool, (!(a || b)) = (!a && !b)) ∧
    (fieldOp .I .I = .I ∧ fieldOp .N .N = .I ∧ fieldOp .F .F = .F) ∧
    (∀ p : ℕ × ℕ, p.swap.swap = p) ∧
    (compose5 .Y .Y = .Y ∧ compose5 .M .M = .M ∧ compose5 .X .X = .X) ∧
    Function.Injective embed5to7 ∧
    (∀ s : Sym7, (∃ d, embedIn d = s) ∨ s = .Map ∨ ∃ d, embedOut d = s) ∧
    (∀ s, dimOf (embed5to7 s) = sym5to3 s) ∧ (∀ s, resolve s = .Iin ∨ resolve s = .Fi) ∧
    sym7Compose .Map .Map ≠ .Map :=
  ⟨level2_table.2.2.2.2, ⟨rfl, rfl, rfl⟩, Prod.swap_swap, ⟨rfl, rfl, rfl⟩, embed5to7_injective,
    bridge_table.2.2.2.2.2.1, bridge_table.2.2.2.2.2.2.1, bridge_table.2.2.2.2.2.2.2.2.2,
    by decide⟩

end

/-! ## `Teaching.v`: capability sets (`Bool⁵`) and `discover` -/

/-- ORACLE: 06-synthesis/Teaching.v : Capability -/
inductive Capability | sourceClick | sourceExplore | chipUse | refinement | reading
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: 06-synthesis/Teaching.v : CapabilitySet -/
structure CapSet where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq, Repr

instance : Fintype CapSet :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun s => (s.a, s.b, s.c, s.d, s.e),
      fun _ => rfl, fun _ => rfl⟩

/-- ORACLE: 06-synthesis/Teaching.v : discover, verbatim (sets one bit). -/
def discover (s : CapSet) : Capability → CapSet
  | .sourceClick => { s with a := true }
  | .sourceExplore => { s with b := true }
  | .chipUse => { s with c := true }
  | .refinement => { s with d := true }
  | .reading => { s with e := true }

/-- ORACLE: 06-synthesis/Teaching.v : cap_subset -/
def capSubset (s t : CapSet) : Prop :=
  (s.a → t.a) ∧ (s.b → t.b) ∧ (s.c → t.c) ∧ (s.d → t.d) ∧ (s.e → t.e)

instance (s t : CapSet) : Decidable (capSubset s t) := by unfold capSubset; infer_instance

def full : CapSet := ⟨true, true, true, true, true⟩
def empty : CapSet := ⟨false, false, false, false, false⟩

/-- All five capabilities discovered, in order. -/
def allFive : CapSet := discover (discover (discover (discover (discover empty .sourceClick)
  .sourceExplore) .chipUse) .refinement) .reading

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Capability :=
  ⟨Capability.enumList, fun x => List.mem_of_getElem? (Capability.enumList_getElem?_ctorIdx_eq x)⟩

private instance : TDLean.Core.ListDecide.Enum Bool :=
  ⟨[false, true], fun b => by cases b <;> decide⟩

private instance : TDLean.Core.ListDecide.Enum CapSet where
  elems := (TDLean.Core.ListDecide.Enum.elems (α := Bool × Bool × Bool × Bool × Bool)).map
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩
  complete := fun ⟨a, b, c, d, e⟩ =>
    List.mem_map.2 ⟨(a, b, c, d, e), TDLean.Core.ListDecide.Enum.complete _, rfl⟩

/-- ORACLE: 06-synthesis/Teaching.v : discovery_monotonic discovery_idempotent full_is_invariant invariant_is_full empty_is_not_invariant all_five_yields_invariant discovery_commutative -/
theorem capability_table :
    (∀ s c, capSubset s (discover s c)) ∧ (∀ s c, discover (discover s c) c = discover s c) ∧
    (∀ c, discover full c = full) ∧ (∀ s, (∀ c, discover s c = s) → s = full) ∧
    ¬ (∀ c, discover empty c = empty) ∧
    (∀ c, discover allFive c = allFive) ∧
    (∀ s c₁ c₂, discover (discover s c₁) c₂ = discover (discover s c₂) c₁) := by
  decide

end

/-! ## `Teaching.v`: the four orders -/

/-- ORACLE: 06-synthesis/Teaching.v : Order compute_order -- `Order k` is `k - 1 : Fin 4`, and
  `order_le` is `≤` on it. -/
def computeOrder (css js server : Bool) : Fin 4 :=
  if css then (if js then (if server then 3 else 2) else 1) else 0

/-- ORACLE: 06-synthesis/Teaching.v : order_le_refl order_le_trans order_le_antisym order_monotone initial_order css_advances_to_2 js_advances_to_3 server_advances_to_4 order4_is_terminal no_skip_css no_skip_js css_gate_message js_gate_message server_gate_message located_implies_full_access -/
theorem order_table :
    (∀ a : Fin 4, a ≤ a) ∧ (∀ a b c : Fin 4, a ≤ b → b ≤ c → a ≤ c) ∧
    (∀ a b : Fin 4, a ≤ b → b ≤ a → a = b) ∧
    (∀ c₁ j₁ v₁ c₂ j₂ v₂ : Bool, (c₁ → c₂) → (j₁ → j₂) → (v₁ → v₂) →
      computeOrder c₁ j₁ v₁ ≤ computeOrder c₂ j₂ v₂) ∧
    computeOrder false false false = 0 ∧ (∀ v, computeOrder true false v = 1) ∧
    computeOrder true true false = 2 ∧ computeOrder true true true = 3 ∧
    (∀ c j v, computeOrder c j v = 3 → c = true ∧ j = true ∧ v = true) ∧
    (∀ j v, computeOrder false j v = 0) ∧
    (∀ c v, computeOrder c false v = 0 ∨ computeOrder c false v = 1) := by
  decide

/-- ORACLE: 06-synthesis/Teaching.v : observer_invariant_determines_state -/
theorem observer_invariant_determines_state (s : CapSet) (server : Bool)
    (h : (∀ c, discover s c = s) ∧ server = true) : s = full ∧ server = true :=
  ⟨capability_table.2.2.2.1 s h.1, h.2⟩

/-! ## `Teaching.v`: chatbot modes -/

/-- ORACLE: 06-synthesis/Teaching.v : ChatbotMode response_mode -/
inductive ChatbotMode | philosophical | mediating | mathematical
  deriving DecidableEq

def responseMode (p m : ℕ) : ChatbotMode :=
  match compare p m with
  | .gt => .philosophical
  | .lt => .mathematical
  | .eq => .mediating

/-- ORACLE: 06-synthesis/Teaching.v : chatbot_mode_stable -/
def ModeStable (md : ChatbotMode) : Prop := ∀ p m, responseMode p m = md → md = .mediating

/-- ORACLE: 06-synthesis/Teaching.v : balanced_is_mediating philosophical_not_stable mathematical_not_stable mediating_is_stable -- "stable" only says the mode is `mediating` whenever it occurs, so the result is that the two other modes occur. -/
theorem chatbot_modes :
    (∀ n, responseMode n n = .mediating) ∧ ¬ ModeStable .philosophical ∧
    ¬ ModeStable .mathematical ∧ ModeStable .mediating := by
  refine ⟨fun n => by unfold responseMode; rw [Nat.compare_eq_eq.2 rfl], fun h => ?_, fun h => ?_,
    fun _ _ _ => rfl⟩
  · exact absurd (h 2 1 rfl) (by decide)
  · exact absurd (h 1 2 rfl) (by decide)

end TDLean.Synthesis.CoqCover2
