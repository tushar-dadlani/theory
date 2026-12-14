/-
  TDLean.Symbols.Refutations -- false statements of steps 2–4 of the ladder, with the true
  versions. Every definition is transcribed verbatim from the Rocq file named in its ORACLE line;
  every refutation is checked by evaluation.

  | Rocq | Status | Lean |
  |---|---|---|
  | `02-symbol-line/encoding_any_sym_same_same.v:58, :94` (Admitted) | false (LEDGER §3.4) | `encodeRel_same`, `swap_preserves_encoding_iff` (true versions) |
  | `04-symbol-square/diagonal_comparator.v:23 off_diag_moves` (Admitted) | false (`T` is the identity) | `off_diag_moves_false` |
  | `04-symbol-square/InfinityThroughApex.v:240, :422` (Admitted) | false over `ℕ` at `(2,0,0)` | `apex_transform_involution_false`, `combined_always_xor_diag_false`; true over `ZMod 2` |
  | `04-symbol-square/triadic_complex_numbers.v:471 omega_is_universal_root` (Admitted) | false; the file proves `False` | `omega_is_universal_root_false` |
  | `03-symbol-triangle/DualPrism.v:192, :264` (Admitted) | false | `fano_map_involution_false`, `map_unique_agreement_false` |
  | `03-symbol-triangle/TriadicInteraction.v:78 phase_mul` | not associative ("phase monoid") | `phase_mul_not_assoc` |
  | `03-symbol-triangle/triadic_third_certificate.v:236 three_must_coexist` (Admitted) | false | `three_must_coexist_false` |
  | `03-symbol-triangle/triadic_predicate_logic.v:271 triadic_modus_ponens` (Admitted) | false | `triadic_modus_ponens_false`, `triadic_modus_ponens_iff` |
  | `03-symbol-triangle/triadic_natural_numbers.v:234, :246` (Admitted) | false: `tLe` is a total order | `F_is_top_false`, `tLe_total` |
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import TDLean.Foundations.Tables
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.Symbols.Refutations

open TDLean.Foundations.Tables (Sym2 law2 swap infoBit)

/-! ## `encoding_any_sym_same_same.v` -/

/-- ORACLE: 02-symbol-line/encoding_any_sym_same_same.v : encode_relational, verbatim. -/
def encodeRel (r : ℕ) (c s : Sym2) : ℕ := 2 * r + infoBit c s

/-- ORACLE: 02-symbol-line/encoding_any_sym_same_same.v : same_encodes_to_halfstep -- the true
  version: a repeated symbol lands on a half-step iff it is `Zero` (false at `One, One`). -/
theorem encodeRel_same (r : ℕ) (s : Sym2) :
    encodeRel r s s = 2 * r + if s = .Zero then 1 else 0 := by
  cases s <;> rfl

/-- ORACLE: 02-symbol-line/encoding_any_sym_same_same.v : swap_preserves_encoding -- the true
  version: swapping both symbols preserves the encoding iff they differ (false at `Zero, Zero`). -/
theorem swap_preserves_encoding_iff (r : ℕ) (a b : Sym2) :
    encodeRel r (swap a) (swap b) = encodeRel r a b ↔ a ≠ b := by
  cases a <;> cases b <;>
    simp only [encodeRel, infoBit, law2, swap, ne_eq, not_true_eq_false, not_false_eq_true,
      iff_true, iff_false, reduceCtorEq] <;> omega

/-- ORACLE: 02-symbol-line/encoding_any_sym_same_same.v : different_encodes_to_integer -/
theorem different_encodes_to_integer (r : ℕ) (a b : Sym2) (h : a ≠ b) :
    encodeRel r a b = 2 * r := by
  cases a <;> cases b <;> simp_all [encodeRel, infoBit, law2]

/-! ## `diagonal_comparator.v` -/

/-- ORACLE: 04-symbol-square/diagonal_comparator.v : T -- verbatim: `mkPt (x p) (y p)`, the
  identity, not a swap. -/
def T (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2)

/-- ORACLE: 04-symbol-square/diagonal_comparator.v : off_diag_moves -- false at `(0, 1)`
  (`fixed_iff_diag` is LEDGER §3.4). -/
theorem off_diag_moves_false : ¬ ∀ p : ℕ × ℕ, p.1 ≠ p.2 → T p ≠ p :=
  fun h => h (0, 1) (by decide) rfl

/-- ORACLE: 04-symbol-square/set4sym.v : set4_fixed_iff_diagonal; 06-synthesis/
  GeneratorAttractor.v : fixed_point_is_diagonal -- the true statement, for the actual swap. -/
theorem swap_fixed_iff_diag {α : Type*} (p : α × α) : p.swap = p ↔ p.1 = p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h⟩⟩

/-! ## `InfinityThroughApex.v` -/

/-- ORACLE: 04-symbol-square/InfinityThroughApex.v : xb, verbatim (XOR on bits, `0` off bits). -/
def xb : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 1 | _, _ => 0

/-- ORACLE: InfinityThroughApex.v : through_apex (`v3_xor d FP_Map`, `FP_Map = (1,1,1)`). -/
def throughApex (d : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (xb d.1 1, xb d.2.1 1, xb d.2.2 1)

/-- ORACLE: InfinityThroughApex.v : P_fwd -/
def pFwd (v : ℕ × ℕ × ℕ) : ℕ × ℕ := (v.1, v.2.1)

/-- ORACLE: InfinityThroughApex.v : v2_xor -/
def v2xor (u v : ℕ × ℕ) : ℕ × ℕ := (xb u.1 v.1, xb u.2 v.2)

/-- ORACLE: 04-symbol-square/InfinityThroughApex.v : apex_transform_involution -- false at
  `d = (2, 0, 0)` (vectors over `ℕ`, not bits). -/
theorem apex_transform_involution_false :
    ¬ ∀ d, pFwd (throughApex (throughApex d)) = pFwd d := fun h => by
  have := h (2, 0, 0); revert this; decide

/-- ORACLE: 04-symbol-square/InfinityThroughApex.v : combined_always_xor_diag -- false at the
  same point. -/
theorem combined_always_xor_diag_false :
    ¬ ∀ d, v2xor (pFwd d) (pFwd (throughApex d)) = (1, 1) := fun h => by
  have := h (2, 0, 0); revert this; decide

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- The true version over `𝔽₂³`: translating by the apex `(1,1,1)` is an involution and shifts
  the projection by `(1,1)`.
  ORACLE: 04-symbol-square/set4sym.v : set4_holographic_all -/
theorem apex_mod_two (d : ZMod 2 × ZMod 2 × ZMod 2) :
    (d + (1, 1, 1)) + (1, 1, 1) = d ∧
      ((d + (1, 1, 1)).1, (d + (1, 1, 1)).2.1) = (d.1, d.2.1) + (1, 1) := by
  revert d; decide

end

/-! ## `triadic_complex_numbers.v` -/

section TComplex

variable {R : Type*} (plus mult : R → R → R) (neg1 : R)

/-- ORACLE: 04-symbol-square/triadic_complex_numbers.v : TReal -/
inductive TReal (R : Type*) | I (r : R) | N (r : R) | F

/-- ORACLE: triadic_complex_numbers.v : treal_add, verbatim. -/
def trealAdd : TReal R → TReal R → TReal R
  | .F, _ => .F
  | _, .F => .F
  | .I a, .I b => .I (plus a b)
  | .N a, .N b => .N (plus a b)
  | .I _, .N _ => .F
  | .N _, .I _ => .F

/-- ORACLE: triadic_complex_numbers.v : treal_mul, verbatim. -/
def trealMul : TReal R → TReal R → TReal R
  | .F, _ => .F
  | _, .F => .F
  | .I a, .I b => .I (mult a b)
  | .N a, .N b => .I (mult a b)
  | .I a, .N b => .N (mult a b)
  | .N a, .I b => .N (mult a b)

/-- ORACLE: triadic_complex_numbers.v : ImagUnit -/
inductive ImagUnit | iI | iN | iF
  deriving DecidableEq

/-- ORACLE: triadic_complex_numbers.v : TComplex -/
structure TComplex (R : Type*) where
  re : TReal R
  im : TReal R
  unit : ImagUnit

/-- ORACLE: triadic_complex_numbers.v : tcOmega -/
def tcOmega : TComplex R := ⟨.F, .F, .iF⟩

/-- ORACLE: triadic_complex_numbers.v : tc_mul, verbatim (the `iI`/`iI` and `iN`/`iN` branches
  are the same formula with the unit kept). -/
def tcMul (z w : TComplex R) : TComplex R :=
  let body (u : ImagUnit) : TComplex R :=
    ⟨trealAdd plus (trealMul mult z.re w.re) (trealMul mult (trealMul mult z.im w.im) (.I neg1)),
     trealAdd plus (trealMul mult z.re w.im) (trealMul mult z.im w.re), u⟩
  match z.unit, w.unit with
  | .iF, _ => tcOmega
  | _, .iF => tcOmega
  | .iI, .iI => body .iI
  | .iN, .iN => body .iN
  | .iI, .iN => tcOmega
  | .iN, .iI => tcOmega

/-- ORACLE: 04-symbol-square/triadic_complex_numbers.v : omega_is_universal_root -- false for
  every carrier: `z = (Ω, Ω, iI)` is an "Omega complex" (`re z = TRealF`), but `z · z` keeps the
  unit `iI`, while `tcOmega` has unit `iF`. The Admitted lemma makes the file prove `False`. -/
theorem omega_is_universal_root_false :
    ¬ ∀ z : TComplex R, (z.re = .F ∨ z.im = .F ∨ z.unit = .iF) →
      tcMul plus mult neg1 z z = tcOmega := fun h => by
  have := congrArg TComplex.unit (h ⟨.F, .F, .iI⟩ (Or.inl rfl))
  exact absurd this (by simp [tcMul, tcOmega])

end TComplex

/-! ## `DualPrism.v` -/

/-- ORACLE: 03-symbol-triangle/DualPrism.v : fano_map, verbatim (on `ℕ³`). -/
def fanoMap (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let a := v.1; let b := v.2.1; let c := v.2.2
  (xb a (match b, c with | 0, 1 => 1 | _, _ => 0),
   xb b (match a, c with | 1, 0 => 1 | _, _ => 0),
   xb c (match a, b with | 0, 1 => 1 | _, _ => 0))

/-- ORACLE: 03-symbol-triangle/DualPrism.v : fano_map_involution -- false at `(2, 0, 0)`. -/
theorem fano_map_involution_false : ¬ ∀ v, fanoMap (fanoMap v) = v := fun h => by
  have := h (2, 0, 0); revert this; decide

/-- ORACLE: 03-symbol-triangle/DualPrism.v : agrees (`P_fwd v = P_dual v`). -/
def agrees (v : ℕ × ℕ × ℕ) : Bool := (v.1, v.2.1) == (v.2.1, v.2.2)

/-- ORACLE: 03-symbol-triangle/DualPrism.v : map_unique_agreement -- false at `(0, 0, 0)`; the
  true statement restricts to nonzero bit vectors (where it is `v = (1,1,1)`). -/
theorem map_unique_agreement_false :
    ¬ ∀ v, agrees v = true → v.1 = 1 ∧ v.2.1 = 1 ∧ v.2.2 = 1 := fun h => by
  have := h (0, 0, 0) rfl; revert this; decide

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

theorem map_unique_agreement_bits (v : Fin 2 × Fin 2 × Fin 2) (h0 : v ≠ (0, 0, 0)) :
    agrees ((v.1 : ℕ), (v.2.1 : ℕ), (v.2.2 : ℕ)) = true ↔ v = (1, 1, 1) := by
  revert v; decide

end

/-! ## `TriadicInteraction.v`, `triadic_third_certificate.v` -/

/-- ORACLE: 03-symbol-triangle/TriadicInteraction.v : TPhase -/
inductive TPhase | I | N | F
  deriving DecidableEq, Repr

/-- ORACLE: 03-symbol-triangle/TriadicInteraction.v : phase_mul, verbatim. -/
def phaseMul : TPhase → TPhase → TPhase
  | .I, .I => .I | .I, .N => .N | .N, .I => .N
  | .I, .F => .F | .F, .I => .F | .N, .N => .F
  | .F, .F => .I | .N, .F => .F | .F, .N => .F

/-- ORACLE: 03-symbol-triangle/TriadicInteraction.v : phase_mul -- not associative:
  `(N·N)·F = I` but `N·(N·F) = F`. So it is no "phase monoid" (comment `:225`). -/
theorem phase_mul_not_assoc : phaseMul (phaseMul .N .N) .F ≠ phaseMul .N (phaseMul .N .F) := by
  decide

/-- ORACLE: 03-symbol-triangle/triadic_third_certificate.v : Certificate -/
structure Cert where
  val : ℕ
  phase : TPhase

/-- ORACLE: 03-symbol-triangle/triadic_third_certificate.v : cert_compose, verbatim. -/
def certCompose (a b : Cert) : Cert :=
  match a.phase, b.phase with
  | .F, _ => ⟨a.val, .F⟩
  | _, .F => ⟨b.val, .F⟩
  | .I, .I => ⟨a.val, .I⟩
  | .N, .N => ⟨a.val, .I⟩
  | .I, .N => ⟨0, .F⟩
  | .N, .I => ⟨0, .F⟩

/-- ORACLE: 03-symbol-triangle/triadic_third_certificate.v : three_must_coexist -- false: it
  asks for an `N`-certificate satisfying `A1` (`phase (c ∘ c) = phase c`), but `N ∘ N = I`. -/
theorem three_must_coexist_false :
    ¬ ∃ cn : Cert, cn.phase = .N ∧ (certCompose cn cn).phase = cn.phase := by
  rintro ⟨⟨v, p⟩, hp, h⟩
  subst hp
  simp [certCompose] at h

/-- `cert_compose` is not associative either: `(I∘N)∘N = F` but `I∘(N∘N) = I` (on phases). -/
theorem certCompose_not_assoc :
    (certCompose (certCompose ⟨0, .I⟩ ⟨0, .N⟩) ⟨0, .N⟩).phase ≠
      (certCompose ⟨0, .I⟩ (certCompose ⟨0, .N⟩ ⟨0, .N⟩)).phase := by
  decide

/-! ## `triadic_predicate_logic.v` -/

/-- ORACLE: 03-symbol-triangle/triadic_predicate_logic.v : TVal -/
inductive TVal | Identity | Inverse | Infinity
  deriving DecidableEq, Repr

/-- ORACLE: triadic_predicate_logic.v : t_and, verbatim. -/
def tAnd : TVal → TVal → TVal
  | .Infinity, _ => .Infinity
  | _, .Infinity => .Infinity
  | .Identity, .Identity => .Identity
  | .Inverse, _ => .Inverse
  | _, .Inverse => .Inverse

/-- ORACLE: triadic_predicate_logic.v : t_impl, verbatim. -/
def tImpl : TVal → TVal → TVal
  | .Identity, b => b
  | .Inverse, _ => .Identity
  | .Infinity, _ => .Infinity

/-- ORACLE: 03-symbol-triangle/triadic_predicate_logic.v : triadic_modus_ponens -- false at
  `p = Identity, q = Inverse`. -/
theorem triadic_modus_ponens_false : ¬ ∀ p q, tAnd (tImpl p q) p = p :=
  fun h => absurd (h .Identity .Inverse) (by decide)

/-- The true version: `(p → q) ∧ p = p` iff `p ≠ Identity` or `q = Identity`. -/
theorem triadic_modus_ponens_iff (p q : TVal) :
    tAnd (tImpl p q) p = p ↔ p ≠ .Identity ∨ q = .Identity := by
  cases p <;> cases q <;> decide

/-! ## `triadic_natural_numbers.v` -/

/-- ORACLE: 03-symbol-triangle/triadic_natural_numbers.v : tLe, verbatim (`TNum = phase × mag`,
  phases from `TVal` with `I, N, F`). -/
def tLe : TPhase × ℕ → TPhase × ℕ → Prop
  | (.F, m), (.F, n) => m ≤ n
  | (_, _), (.F, _) => True
  | (.F, _), (_, _) => False
  | (.I, m), (.I, n) => m ≤ n
  | (.N, m), (.N, n) => m ≤ n
  | (.N, _), (.I, _) => True
  | (.I, _), (.N, _) => False

/-- ORACLE: 03-symbol-triangle/triadic_natural_numbers.v : F_is_top -- false at `(F, 1)`
  (`tOmega = (F, 0)`). -/
theorem F_is_top_false : ¬ ∀ a, tLe a (.F, 0) := fun h => by
  have := h (.F, 1); simp [tLe] at this

/-- ORACLE: 03-symbol-triangle/triadic_natural_numbers.v : tLe_not_total, order_not_total --
  false: `tLe` is the lexicographic order `N < I < F`, then magnitude, which is total. -/
theorem tLe_total (a b : TPhase × ℕ) : tLe a b ∨ tLe b a := by
  obtain ⟨p, m⟩ := a
  obtain ⟨q, n⟩ := b
  cases p <;> cases q <;> simp only [tLe, true_or, or_true] <;> omega

end TDLean.Symbols.Refutations
