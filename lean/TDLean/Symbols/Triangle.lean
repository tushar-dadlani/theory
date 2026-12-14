/-
  TDLean.Symbols.Triangle -- step 3 of the symbol ladder: three symbols, and 2 · 3 = 6.

  What `03-symbol-triangle/` proves about three symbols, once the prose is set aside:

      Rocq                                        | here
      --------------------------------------------|----------------------------------------
      `set3sym.v` : `Sym3 = F | I | N`,           | `({+1,−1,0}, ×) = SignType`; associative
        `compose3`                                |   (Rocq never proves it)
      `set3sym.v` : `classify`, `set3_period_6`   | `classify n` depends only on `n % 6`
      `TwoThreeBundle_CRT.v` : `crt_class`        | `(4s + 3b) % 6` is the CRT inverse of
                                                  |   `n ↦ (n % 2, n % 3)` -- all of it, not
                                                  |   one evaluated list
      `CompositionIsCRT.v` : `COMPOSITION_IS_CRT` | the same theorem with `Axiom
                                                  |   crt_correctness` *proved*

  `CompositionIsCRT.v` declares `Parameter reconstruct` and `Axiom crt_correctness` (its
  banner says "0 axioms beyond Stdlib"). Here `reconstruct` is `Nat.chineseRemainder` and the
  axiom is the theorem `crt_correctness`, so `COMPOSITION_IS_CRT` holds unconditionally.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Defs
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.Triangle

/-! ## The phase monoid `{F, I, N}` -/

/-- ORACLE: 03-symbol-triangle/set3sym.v : Sym3, verbatim (constructor order F, I, N). -/
inductive Sym3 | F | I | N
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

namespace Sym3

/-- ORACLE: set3sym.v : compose3, verbatim. The same table is `op` in
  `02-symbol-line/HalfStepImplications.v` and `field_op` in `number-theory/adelic_padic.v`. -/
def compose3 : Sym3 → Sym3 → Sym3
  | I, x => x
  | x, I => x
  | N, N => I
  | F, _ => F
  | _, F => F

/-- The table is associative. `set3sym.v` checks identity, `N∘N = I` and absorption, but
  never associativity, so it never shows `compose3` is a monoid law. -/
theorem compose3_assoc (a b c : Sym3) :
    compose3 (compose3 a b) c = compose3 a (compose3 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem compose3_comm (a b : Sym3) : compose3 a b = compose3 b a := by
  revert a b; decide

/-- `F ↦ 0`, `I ↦ +1`, `N ↦ −1`. -/
def toSignType : Sym3 ≃ SignType where
  toFun | F => .zero | I => .pos | N => .neg
  invFun | .zero => F | .pos => I | .neg => N
  left_inv := by decide
  right_inv := by decide

/-- `compose3` is multiplication of signs: `{F, I, N}` is `({0, +1, −1}, ×)`. -/
theorem compose3_eq (a b : Sym3) :
    toSignType (compose3 a b) = toSignType a * toSignType b := by
  revert a b; decide

/-- It is the `{I, N, F}` monoid of `number-theory/` (`TDLean.NumberTheory.Sym3`) with the
  constructors listed in a different order: one structure, not two. -/
theorem compose3_eq_numberTheory (a b : Sym3) :
    (toSignType.trans NumberTheory.Sym3.toSignType.symm) (compose3 a b) =
      NumberTheory.Sym3.op (toSignType.trans NumberTheory.Sym3.toSignType.symm a)
        (toSignType.trans NumberTheory.Sym3.toSignType.symm b) := by
  revert a b; decide

/-! ## The classifier has period 6 -/

/-- ORACLE: set3sym.v : classify, verbatim -- `F` if `3 ∣ n`, else `I` if `2 ∣ n`, else `N`. -/
def classify (n : ℕ) : Sym3 :=
  if n % 3 = 0 then F else if n % 2 = 0 then I else N

/-- ORACLE: set3sym.v : set3_period_6, verbatim. -/
theorem set3_period_6 (n : ℕ) : classify n = classify (n + 6) := by
  unfold classify
  have h3 : (n + 6) % 3 = n % 3 := by omega
  have h2 : (n + 6) % 2 = n % 2 := by omega
  rw [h3, h2]

/-- The reason for the period: `classify` reads only `n % 2` and `n % 3`, i.e. `n % 6`. -/
theorem classify_mod_six (n : ℕ) : classify n = classify (n % 6) := by
  unfold classify
  have h3 : n % 6 % 3 = n % 3 := by omega
  have h2 : n % 6 % 2 = n % 2 := by omega
  rw [h3, h2]

end Sym3

/-! ## `TwoThreeBundle_CRT.v`: `(4s + 3b) mod 6` is the Chinese remainder map -/

namespace CRT6

/-- ORACLE: 03-symbol-triangle/TwoThreeBundle_CRT.v : Bit, verbatim. -/
inductive Bit | B0 | B1
  deriving DecidableEq, Fintype, Repr

/-- ORACLE: TwoThreeBundle_CRT.v : Sym3 (I_s, N_s, F_s), verbatim. -/
inductive Tri | I_s | N_s | F_s
  deriving DecidableEq, Fintype, Repr

/-- ORACLE: TwoThreeBundle_CRT.v : bit_to_nat, verbatim. -/
def bitToNat : Bit → ℕ | .B0 => 0 | .B1 => 1

/-- ORACLE: TwoThreeBundle_CRT.v : sym3_to_nat, verbatim. -/
def triToNat : Tri → ℕ | .I_s => 0 | .N_s => 1 | .F_s => 2

/-- ORACLE: TwoThreeBundle_CRT.v : crt_class on `GaussHex = Bit × Sym3`, verbatim. -/
def crtClass (g : Bit × Tri) : ℕ := (4 * triToNat g.2 + 3 * bitToNat g.1) % 6

/-- ORACLE: TwoThreeBundle_CRT.v : hex_classes_are_all_six, verbatim. -/
theorem hex_classes_are_all_six :
    [(Bit.B0, Tri.I_s), (.B0, .N_s), (.B0, .F_s), (.B1, .I_s), (.B1, .N_s), (.B1, .F_s)].map
      crtClass = [0, 4, 2, 3, 1, 5] := by
  decide

/-- What the list is evidence of: `crt_class` is the inverse of `n ↦ (n % 2, n % 3)`.
  Its class reduces to the bit mod 2 and to the symbol mod 3 (because `4 ≡ 0, 3 ≡ 1 mod 2`
  and `4 ≡ 1, 3 ≡ 0 mod 3`), which is why it hits all six classes. -/
theorem crtClass_mod (g : Bit × Tri) :
    crtClass g % 2 = bitToNat g.1 ∧ crtClass g % 3 = triToNat g.2 ∧ crtClass g < 6 := by
  obtain ⟨b, t⟩ := g
  cases b <;> cases t <;> exact ⟨rfl, rfl, by decide⟩

/-- So `crt_class` is a bijection `Bit × Sym3 → {0, …, 5}`: ℤ/2 × ℤ/3 ≅ ℤ/6. -/
theorem crtClass_bijective :
    Function.Bijective (fun g : Bit × Tri => (⟨crtClass g, (crtClass_mod g).2.2⟩ : Fin 6)) := by
  -- by hand: `decide` on `Function.Bijective` goes through `Fintype` (choice)
  constructor
  · rintro ⟨b, t⟩ ⟨b', t'⟩ h
    have h' := congrArg Fin.val h
    cases b <;> cases t <;> cases b' <;> cases t' <;> first | rfl | exact absurd h' (by decide)
  · rintro ⟨n, hn⟩
    rcases n with _ | _ | _ | _ | _ | _ | n
    exacts [⟨(.B0, .I_s), rfl⟩, ⟨(.B1, .N_s), rfl⟩, ⟨(.B0, .F_s), rfl⟩, ⟨(.B1, .I_s), rfl⟩,
      ⟨(.B0, .N_s), rfl⟩, ⟨(.B1, .F_s), rfl⟩, absurd hn (by omega)]

end CRT6

/-! ## `CompositionIsCRT.v`, with the axiom discharged -/

namespace Composition

/-- ORACLE: 03-symbol-triangle/CompositionIsCRT.v : gcd, verbatim (Euclid on the second
  argument). -/
def gcd : ℕ → ℕ → ℕ
  | a, 0 => a
  | a, b + 1 => gcd (b + 1) (a % (b + 1))
termination_by _ b => b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

theorem gcd_eq (a b : ℕ) : gcd a b = Nat.gcd a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rcases b with _ | b
    · simp [gcd]
    · rw [gcd, ih _ (Nat.mod_lt _ (Nat.succ_pos _)), Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- ORACLE: CompositionIsCRT.v : coprime, verbatim. -/
def coprime (m n : ℕ) : Prop := gcd m n = 1

theorem coprime_iff (m n : ℕ) : coprime m n ↔ Nat.Coprime m n := by
  rw [coprime, gcd_eq, Nat.Coprime]

/-- ORACLE: CompositionIsCRT.v : reconstruct -- a `Parameter` there. Here it is defined:
  the Chinese remainder of mathlib, and `0` off coprime moduli (where Rocq says nothing). -/
def reconstruct (Ma Mb ra rb : ℕ) : ℕ :=
  if h : Nat.Coprime Ma Mb then (Nat.chineseRemainder h ra rb).1 else 0

/-- ORACLE: CompositionIsCRT.v : crt_correctness -- an `Axiom` there, a theorem here.
  Same statement. -/
theorem crt_correctness (Ma Mb ra rb : ℕ) (hc : coprime Ma Mb) (ha : ra < Ma) (hb : rb < Mb) :
    reconstruct Ma Mb ra rb % Ma = ra ∧ reconstruct Ma Mb ra rb % Mb = rb ∧
      reconstruct Ma Mb ra rb < Ma * Mb := by
  have h := (coprime_iff _ _).1 hc
  have hk := (Nat.chineseRemainder h ra rb).2
  simp only [reconstruct, dif_pos h]
  refine ⟨?_, ?_, Nat.chineseRemainder_lt_mul h ra rb (by omega) (by omega)⟩
  · rw [hk.1, Nat.mod_eq_of_lt ha]
  · rw [hk.2, Nat.mod_eq_of_lt hb]

/-- ORACLE: CompositionIsCRT.v : Learner, verbatim. -/
abbrev Learner (_ : ℕ) := ℕ → ℕ

/-- ORACLE: CompositionIsCRT.v : compose_learners, verbatim. -/
def composeLearners (Ma Mb : ℕ) (A : Learner Ma) (B : Learner Mb) (x : ℕ) : ℕ :=
  reconstruct Ma Mb (A x % Ma) (B x % Mb)

/-- ORACLE: CompositionIsCRT.v : COMPOSITION_IS_CRT. Same five conjuncts; Rocq's rests on
  `Axiom crt_correctness`, this one on nothing beyond L1. -/
theorem COMPOSITION_IS_CRT :
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x % Ma = A x % Ma) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x % Mb = B x % Mb) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x < Ma * Mb) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x % (Ma * Mb) = composeLearners Ma Mb A B x) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      let xab := composeLearners Ma Mb A B x
      xab % Ma = A x % Ma ∧ xab % Mb = B x % Mb ∧ xab < Ma * Mb) := by
  have key : ∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x % Ma = A x % Ma ∧
      composeLearners Ma Mb A B x % Mb = B x % Mb ∧
      composeLearners Ma Mb A B x < Ma * Mb := fun Ma Mb A B x hc ha hb =>
    crt_correctness Ma Mb _ _ hc (Nat.mod_lt _ ha) (Nat.mod_lt _ hb)
  refine ⟨fun _ _ _ _ _ hc ha hb => (key _ _ _ _ _ hc ha hb).1,
    fun _ _ _ _ _ hc ha hb => (key _ _ _ _ _ hc ha hb).2.1,
    fun _ _ _ _ _ hc ha hb => (key _ _ _ _ _ hc ha hb).2.2,
    fun _ _ _ _ _ hc ha hb => Nat.mod_eq_of_lt (key _ _ _ _ _ hc ha hb).2.2,
    fun _ _ _ _ _ hc ha hb => key _ _ _ _ _ hc ha hb⟩

end Composition

end TDLean.Symbols.Triangle
