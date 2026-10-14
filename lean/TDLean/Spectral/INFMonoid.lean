/-
  TDLean.Spectral.INFMonoid

  ORACLE: spectral-theory/INFMonoid.v

  WHAT IS PROVED. The 3-symbol table `op` on `{I, N, F}` (I identity, N·N = I, F absorbing) is
  a commutative monoid (`op_id_l`, `op_id_r`, `op_comm`, `op_assoc`, `N_involution`,
  `F_absorb_l`, `F_absorb_r`); its units (`is_unit a := ∃ b, op a b = I`) are `I` and `N`, not
  `F` (`I_unit`, `N_unit`, `F_not_unit`); `val : I ↦ 1, N ↦ -1, F ↦ 0` is multiplicative and
  injective (`val_hom`, `val_inj`, `val_image`); `sym_of : 0 ↦ I, 1 ↦ N, ≥ 2 ↦ F` satisfies
  `val (sym_of k) = mu_pp k` (`sym_of_mu`); and the conjunction `INF_is_mobius_value_monoid`.
  All 15 results ported.

  MATHLIB IDENTIFICATIONS (reused, not re-proved).
  * The Rocq `Sym`/`op` is, verbatim, `TDLean.NumberTheory.Sym3`/`Sym3.op` (same table), and
    `Sym3.mulEquiv : Sym3 ≃* SignType` (repository, `NumberTheory.Symbols`). So `{I, N, F}` is
    mathlib's `SignType`, a `CommGroupWithZero`; every op law here is that structure's law
    transported (`op_eq`).
  * `val = SignType.castHom ∘ mulEquiv` (`val_eq_symVal`), with `symVal = SignType.castHom :
    SignType →*₀ ℤ` from brick B7 (`TDLean.MonoidAlgebra.Sym.SignType`): `val_hom` is
    `map_mul`, `val_inj` is `symVal_injective`.
  * `is_unit a ↔ IsUnit (mulEquiv a) ↔ a ≠ F` (`is_unit_iff_isUnit`, `is_unit_iff_ne_F`); the
    unit group has 2 elements (B7's `card_units_signType`), and `{I,N,F} ≃* WithZero SignTypeˣ`
    via B7's `symEquiv`.
  * `val (sym_of k) = μ (p ^ k)` for every prime `p`, with mathlib's `ArithmeticFunction.moebius`
    (`sym_of_moebius`, through `MobiusReciprocal.mu_pp_eq_moebius`).

  FINDINGS. All statements true and correctly stated; nothing vacuous. The header's
  "({+1,-1,0}, ×) = (F_3, ×)" is also right: `toZMod3 : Sym ≃* ZMod 3` (I ↦ 1, N ↦ 2 = -1,
  F ↦ 0), checked by `decide`. Axioms: Rocq closed; Lean `[propext, Classical.choice,
  Quot.sound]` (L1; the transport through `SignType`'s mathlib structure brings them in).
-/
import TDLean.Spectral.MobiusReciprocal
import TDLean.MonoidAlgebra.Sym.SignType
import TDLean.NumberTheory.Symbols

namespace TDLean.Spectral.INFMonoid

open TDLean.NumberTheory TDLean.MonoidAlgebra

/-- ORACLE: spectral-theory/INFMonoid.v : Sym. The Rocq inductive `I | N | F`, which is the
repository's `NumberTheory.Sym3` (same constructors, same table). -/
abbrev Sym := Sym3

/-- ORACLE: spectral-theory/INFMonoid.v : op. The Rocq table is `Sym3.op`. -/
abbrev op : Sym → Sym → Sym := Sym3.op

open Sym3 (I N F)

/-- The table is `SignType` multiplication, transported along `Sym3.mulEquiv`. -/
theorem op_eq (a b : Sym) : op a b = Sym3.mulEquiv.symm (Sym3.mulEquiv a * Sym3.mulEquiv b) :=
  Sym3.op_eq a b

private theorem e_op (a b : Sym) : Sym3.mulEquiv (op a b) = Sym3.mulEquiv a * Sym3.mulEquiv b := by
  rw [op_eq, MulEquiv.apply_symm_apply]

private theorem e_I : Sym3.mulEquiv I = 1 := rfl
private theorem e_N : Sym3.mulEquiv N = -1 := rfl
private theorem e_F : Sym3.mulEquiv F = 0 := rfl

/-! ## 1. commutative monoid laws, from `CommGroupWithZero SignType` -/

/-- ORACLE: spectral-theory/INFMonoid.v : op_id_l. -/
theorem op_id_l (a : Sym) : op I a = a :=
  Sym3.mulEquiv.injective (by rw [e_op, e_I, one_mul])

/-- ORACLE: spectral-theory/INFMonoid.v : op_id_r. -/
theorem op_id_r (a : Sym) : op a I = a :=
  Sym3.mulEquiv.injective (by rw [e_op, e_I, mul_one])

/-- ORACLE: spectral-theory/INFMonoid.v : op_comm. -/
theorem op_comm (a b : Sym) : op a b = op b a :=
  Sym3.mulEquiv.injective (by rw [e_op, e_op, mul_comm])

/-- ORACLE: spectral-theory/INFMonoid.v : op_assoc. -/
theorem op_assoc (a b c : Sym) : op (op a b) c = op a (op b c) :=
  Sym3.mulEquiv.injective (by rw [e_op, e_op, e_op, e_op, mul_assoc])

/-- ORACLE: spectral-theory/INFMonoid.v : N_involution. -/
theorem N_involution : op N N = I :=
  Sym3.mulEquiv.injective (by rw [e_op, e_N, e_I, neg_one_mul, neg_neg])

/-- ORACLE: spectral-theory/INFMonoid.v : F_absorb_l. -/
theorem F_absorb_l (a : Sym) : op F a = F :=
  Sym3.mulEquiv.injective (by rw [e_op, e_F, zero_mul])

/-- ORACLE: spectral-theory/INFMonoid.v : F_absorb_r. -/
theorem F_absorb_r (a : Sym) : op a F = F :=
  Sym3.mulEquiv.injective (by rw [e_op, e_F, mul_zero])

/-! ## units -/

/-- ORACLE: spectral-theory/INFMonoid.v : is_unit. -/
def is_unit (a : Sym) : Prop := ∃ b, op a b = I

/-- The Rocq `is_unit` is mathlib's `IsUnit` in `SignType`. -/
theorem is_unit_iff_isUnit (a : Sym) : is_unit a ↔ IsUnit (Sym3.mulEquiv a) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨Sym3.mulEquiv b, by rw [← e_op, hb, e_I]⟩
  · rintro ⟨b, hb⟩
    refine ⟨Sym3.mulEquiv.symm b, Sym3.mulEquiv.injective ?_⟩
    rw [e_op, MulEquiv.apply_symm_apply, hb, e_I]

/-- The units are exactly the non-zero symbols. -/
theorem is_unit_iff_ne_F (a : Sym) : is_unit a ↔ a ≠ F := by
  rw [is_unit_iff_isUnit, isUnit_iff_ne_zero, ← e_F, Ne, Ne,
    Sym3.mulEquiv.injective.eq_iff]

/-- ORACLE: spectral-theory/INFMonoid.v : I_unit. -/
theorem I_unit : is_unit I := ⟨I, rfl⟩

/-- ORACLE: spectral-theory/INFMonoid.v : N_unit. -/
theorem N_unit : is_unit N := ⟨N, rfl⟩

/-- ORACLE: spectral-theory/INFMonoid.v : F_not_unit. -/
theorem F_not_unit : ¬ is_unit F := by
  rw [is_unit_iff_ne_F]; exact fun h => h rfl

/-! ## 2. the sign embedding: brick B7's `SignType.castHom` -/

/-- ORACLE: spectral-theory/INFMonoid.v : val. -/
def val : Sym → ℤ
  | I => 1
  | N => -1
  | F => 0

/-- `val` is B7's `symVal = SignType.castHom` after `Sym ≃* SignType`. -/
theorem val_eq_symVal (a : Sym) : val a = symVal (Sym3.mulEquiv a) := by
  cases a <;> rfl

/-- ORACLE: spectral-theory/INFMonoid.v : val_hom. `map_mul` of the bundled `→*₀`. -/
theorem val_hom (a b : Sym) : val (op a b) = val a * val b := by
  rw [val_eq_symVal, val_eq_symVal, val_eq_symVal, e_op, map_mul]

/-- ORACLE: spectral-theory/INFMonoid.v : val_inj. -/
theorem val_inj (a b : Sym) (h : val a = val b) : a = b := by
  rw [val_eq_symVal, val_eq_symVal] at h
  exact Sym3.mulEquiv.injective (symVal_injective h)

/-- ORACLE: spectral-theory/INFMonoid.v : val_image. -/
theorem val_image (a : Sym) : val a = 1 ∨ val a = -1 ∨ val a = 0 := by
  cases a <;> simp [val]

/-- The header's `(F_3, ×)`: `{I, N, F} ≃* ZMod 3` (multiplicative monoid of the field `𝔽₃`). -/
def toZMod3 : Sym ≃* ZMod 3 where
  toFun | I => 1 | N => 2 | F => 0
  invFun x := if x = 0 then F else if x = 1 then I else N
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-! ## 3. the Möbius bridge -/

/-- ORACLE: spectral-theory/INFMonoid.v : sym_of. -/
def sym_of : ℕ → Sym
  | 0 => I
  | 1 => N
  | _ + 2 => F

/-- ORACLE: spectral-theory/INFMonoid.v : sym_of_mu. -/
theorem sym_of_mu (k : ℕ) : val (sym_of k) = MobiusReciprocal.mu_pp k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- `val (sym_of k)` is mathlib's Möbius function at `p ^ k`, for every prime `p`. -/
theorem sym_of_moebius {p : ℕ} (hp : p.Prime) (k : ℕ) :
    val (sym_of k) = ArithmeticFunction.moebius (p ^ k) := by
  rw [sym_of_mu, MobiusReciprocal.mu_pp_eq_moebius hp]

/-! ## master theorem -/

/-- ORACLE: spectral-theory/INFMonoid.v : INF_is_mobius_value_monoid. -/
theorem INF_is_mobius_value_monoid :
    (∀ a, op I a = a) ∧ (∀ a, op a I = a)
    ∧ (∀ a b, op a b = op b a)
    ∧ (∀ a b c, op (op a b) c = op a (op b c))
    ∧ op N N = I ∧ (∀ a, op F a = F)
    ∧ (∀ a b, val (op a b) = val a * val b)
    ∧ (∀ a b, val a = val b → a = b)
    ∧ (∀ k, val (sym_of k) = MobiusReciprocal.mu_pp k) :=
  ⟨op_id_l, op_id_r, op_comm, op_assoc, N_involution, F_absorb_l, val_hom, val_inj, sym_of_mu⟩

end TDLean.Spectral.INFMonoid
