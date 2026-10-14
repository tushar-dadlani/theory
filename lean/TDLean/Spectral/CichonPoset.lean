/-
  TDLean.Spectral.CichonPoset

  ORACLE: spectral-theory/CichonPoset.v

  What is proved. Twelve labels `Node` for the cardinal characteristics of Cichoń's diagram,
  fifteen covering arrows `arrow` (the 13 ZFC-provable ≤ edges of the diagram plus
  `ℵ₁ → add(𝒩)` and `cof(𝒩) → 𝔠`), and `cle` their reflexive–transitive closure. `cle` is a
  partial order (antisymmetry through a rank `Node → ℕ` that every arrow strictly increases),
  `ℵ₁` is least, `𝔠` is greatest, `𝔟 ≤ 𝔡`, and `cov(𝒩)`, `add(ℳ)` are incomparable,
  separated by up-closed Boolean predicates.

  mathlib identifications.
  * `cle = Relation.ReflTransGen arrow` (`cle_iff_reflTransGen`).
  * `instPartialOrder : PartialOrder Node` with `≤ = cle`, and `instBoundedOrder` with
    `⊥ = aleph1`, `⊤ = cont`. `rank` is `StrictMono` (a linear extension), injective.
  * The separating predicates are `IsUpperSet`s (`isUpperSet_upCovN`, `isUpperSet_upAddM`),
    i.e. opens of the Alexandrov (upper-set) topology.
  * The two endpoints really are ordered as cardinals: `ℵ₁ ≤ 𝔠`
    (`aleph1_le_continuum`, = `Cardinal.aleph_one_le_continuum`).

  Findings.
  * The arrow list is the correct Cichoń diagram (checked edge by edge against the standard
    picture: add(𝒩)≤add(ℳ)≤cov(ℳ)≤non(𝒩), cov(𝒩)≤non(ℳ)≤cof(ℳ)≤cof(𝒩), add(𝒩)≤cov(𝒩),
    non(𝒩)≤cof(𝒩), add(ℳ)≤𝔟≤𝔡≤cof(ℳ), 𝔟≤non(ℳ), cov(ℳ)≤𝔡).
  * The file is pure finite combinatorics on labels: no cardinal characteristic is defined
    and none of the ZFC theorems the arrows stand for is proved. The header's "𝔠 = |ℤ₂|" and
    "𝔟 > ℵ₀" ties are to other files, not to anything here.
  No `Admitted` in the Rocq file. All 13 Coq results have counterparts below.
-/
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Continuum

namespace TDLean.Spectral.CichonPoset

/-- The twelve cardinal characteristics (`bnum = 𝔟`, `dnum = 𝔡`, `cont = 𝔠`). -/
inductive Node : Type
  | aleph1 | addN | addM | covN | covM | nonN | nonM | bnum | dnum | cofM | cofN | cont
  deriving DecidableEq, Repr

open Node

/-- The fifteen covering arrows `a → b` (meaning `a ≤ b`). -/
inductive arrow : Node → Node → Prop
  | ar_al_addN : arrow aleph1 addN
  | ar_addN_addM : arrow addN addM
  | ar_addN_covN : arrow addN covN
  | ar_addM_covM : arrow addM covM
  | ar_addM_b : arrow addM bnum
  | ar_b_d : arrow bnum dnum
  | ar_b_nonM : arrow bnum nonM
  | ar_covN_nonM : arrow covN nonM
  | ar_covM_d : arrow covM dnum
  | ar_covM_nonN : arrow covM nonN
  | ar_d_cofM : arrow dnum cofM
  | ar_nonM_cofM : arrow nonM cofM
  | ar_nonN_cofN : arrow nonN cofN
  | ar_cofM_cofN : arrow cofM cofN
  | ar_cofN_c : arrow cofN cont

/-- The order: reflexive–transitive closure of `arrow` (an arrow path). -/
inductive cle : Node → Node → Prop
  | cle_refl (x : Node) : cle x x
  | cle_step (x y z : Node) : arrow x y → cle y z → cle x z

open arrow cle

/-- ORACLE: spectral-theory/CichonPoset.v : cle_trans. -/
theorem cle_trans {x y z : Node} (hxy : cle x y) (hyz : cle y z) : cle x z := by
  induction hxy with
  | cle_refl => exact hyz
  | cle_step x y w ha _ ih => exact cle_step x y z ha (ih hyz)

/-- `cle` is mathlib's reflexive–transitive closure of `arrow`. -/
theorem cle_iff_reflTransGen {x y : Node} : cle x y ↔ Relation.ReflTransGen arrow x y := by
  constructor
  · intro h
    induction h with
    | cle_refl => exact Relation.ReflTransGen.refl
    | cle_step _ _ _ ha _ ih => exact Relation.ReflTransGen.head ha ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact cle_refl _
    | head ha _ ih => exact cle_step _ _ _ ha ih

/-- The rank: a linear extension of the diagram. -/
def rank : Node → ℕ
  | aleph1 => 0 | addN => 1 | covN => 2 | addM => 3 | bnum => 4 | covM => 5
  | dnum => 6 | nonM => 7 | nonN => 8 | cofM => 9 | cofN => 10 | cont => 11

/-- ORACLE: spectral-theory/CichonPoset.v : rank_inj. -/
theorem rank_inj : Function.Injective rank := by
  intro x y h; cases x <;> cases y <;> first | rfl | (simp [rank] at h)

/-- ORACLE: spectral-theory/CichonPoset.v : arrow_rank_lt. -/
theorem arrow_rank_lt {x y : Node} (h : arrow x y) : rank x < rank y := by
  cases h <;> decide

/-- ORACLE: spectral-theory/CichonPoset.v : cle_rank_le. -/
theorem cle_rank_le {x y : Node} (h : cle x y) : rank x ≤ rank y := by
  induction h with
  | cle_refl => exact le_rfl
  | cle_step _ _ _ ha _ ih => exact (arrow_rank_lt ha).le.trans ih

/-- ORACLE: spectral-theory/CichonPoset.v : cle_antisym. -/
theorem cle_antisym {x y : Node} (hxy : cle x y) (hyx : cle y x) : x = y :=
  rank_inj (le_antisymm (cle_rank_le hxy) (cle_rank_le hyx))

/-- ORACLE: spectral-theory/CichonPoset.v : cichon_poset.
    `cle` is reflexive, transitive and antisymmetric. -/
theorem cichon_poset :
    (∀ x, cle x x) ∧ (∀ x y z, cle x y → cle y z → cle x z) ∧
      (∀ x y, cle x y → cle y x → x = y) :=
  ⟨cle_refl, fun _ _ _ => cle_trans, fun _ _ => cle_antisym⟩

/-- The bundled poset: `(Node, cle)` as a mathlib `PartialOrder`. -/
instance instPartialOrder : PartialOrder Node where
  le := cle
  le_refl := cle_refl
  le_trans _ _ _ := cle_trans
  le_antisymm _ _ := cle_antisym

theorem le_iff_cle {x y : Node} : x ≤ y ↔ cle x y := Iff.rfl

/-- The rank is a strictly monotone map `Node → ℕ` (a linear extension). -/
theorem rank_strictMono : StrictMono rank := fun _ _ h =>
  lt_of_le_of_ne (cle_rank_le h.le) (fun he => h.ne (rank_inj he))

/-- ORACLE: spectral-theory/CichonPoset.v : bottom. `ℵ₁` is the least element. -/
theorem bottom (x : Node) : cle aleph1 x := by
  cases x <;>
    solve_by_elim (maxDepth := 20) [cle_refl, cle_step, ar_al_addN, ar_addN_addM,
      ar_addN_covN, ar_addM_covM, ar_addM_b, ar_b_d, ar_b_nonM, ar_covN_nonM, ar_covM_d,
      ar_covM_nonN, ar_d_cofM, ar_nonM_cofM, ar_nonN_cofN, ar_cofM_cofN, ar_cofN_c]

/-- ORACLE: spectral-theory/CichonPoset.v : top. `𝔠` is the greatest element. -/
theorem top (x : Node) : cle x cont := by
  cases x <;>
    solve_by_elim (maxDepth := 20) [cle_refl, cle_step, ar_al_addN, ar_addN_addM,
      ar_addN_covN, ar_addM_covM, ar_addM_b, ar_b_d, ar_b_nonM, ar_covN_nonM, ar_covM_d,
      ar_covM_nonN, ar_d_cofM, ar_nonM_cofM, ar_nonN_cofN, ar_cofM_cofN, ar_cofN_c]

instance instBoundedOrder : BoundedOrder Node where
  bot := aleph1
  bot_le := bottom
  top := cont
  le_top := top

theorem bot_eq_aleph1 : (⊥ : Node) = aleph1 := rfl
theorem top_eq_cont : (⊤ : Node) = cont := rfl

/-- ORACLE: spectral-theory/CichonPoset.v : b_le_d. `𝔟 ≤ 𝔡`. -/
theorem b_le_d : cle bnum dnum := cle_step _ _ _ ar_b_d (cle_refl _)

/-- Up-closure of a Boolean predicate along the arrows. -/
def up_closed (U : Node → Bool) : Prop := ∀ x y, arrow x y → U x = true → U y = true

/-- ORACLE: spectral-theory/CichonPoset.v : cle_up. -/
theorem cle_up (U : Node → Bool) (hU : up_closed U) {x y : Node} (h : cle x y)
    (hx : U x = true) : U y = true := by
  induction h with
  | cle_refl => exact hx
  | cle_step x y _ ha _ ih => exact ih (hU x y ha hx)

/-- An up-closed predicate is an `IsUpperSet` (an Alexandrov open). -/
theorem isUpperSet_of_up_closed {U : Node → Bool} (hU : up_closed U) :
    IsUpperSet {x | U x = true} := fun _ _ h hx => cle_up U hU h hx

/-- The up-set of `cov(𝒩)`. -/
def upCovN : Node → Bool
  | covN | nonM | cofM | cofN | cont => true
  | _ => false

/-- The up-set of `add(ℳ)`. -/
def upAddM : Node → Bool
  | addM | covM | bnum | dnum | nonM | nonN | cofM | cofN | cont => true
  | _ => false

/-- ORACLE: spectral-theory/CichonPoset.v : upCovN_closed. -/
theorem upCovN_closed : up_closed upCovN := by
  intro x y h; cases h <;> simp [upCovN]

/-- ORACLE: spectral-theory/CichonPoset.v : upAddM_closed. -/
theorem upAddM_closed : up_closed upAddM := by
  intro x y h; cases h <;> simp [upAddM]

theorem isUpperSet_upCovN : IsUpperSet {x | upCovN x = true} :=
  isUpperSet_of_up_closed upCovN_closed

theorem isUpperSet_upAddM : IsUpperSet {x | upAddM x = true} :=
  isUpperSet_of_up_closed upAddM_closed

/-- ORACLE: spectral-theory/CichonPoset.v : covN_addM_incomparable.
    `cov(𝒩)` and `add(ℳ)` are incomparable, so the order is not linear. -/
theorem covN_addM_incomparable : ¬ cle covN addM ∧ ¬ cle addM covN :=
  ⟨fun h => by simpa [upCovN] using cle_up upCovN upCovN_closed h rfl,
   fun h => by simpa [upAddM] using cle_up upAddM upAddM_closed h rfl⟩

/-- Consequently `(Node, ≤)` is not a total order. -/
theorem not_total : ¬ ∀ x y : Node, x ≤ y ∨ y ≤ x := fun h =>
  (h covN addM).elim covN_addM_incomparable.1 covN_addM_incomparable.2

/-- The two endpoints, as actual cardinals: `ℵ₁ ≤ 𝔠` (mathlib). -/
theorem aleph1_le_continuum : Cardinal.aleph 1 ≤ Cardinal.continuum :=
  Cardinal.aleph_one_le_continuum

end TDLean.Spectral.CichonPoset
