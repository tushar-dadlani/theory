/-
  TDLean.Spectral.SpectralTripleRH

  ORACLE: spectral-theory/SpectralTripleRH.v

  What is transcribed. A "formal system" is a pair of predicates `domain, kernel : ℕ → Prop`
  with `kernel ⊆ domain`; `tower_step F` has domain `domain ∨ kernel` and kernel
  `kernel ∧ ¬domain`; `tower_limit F₀` has domain `∃ n, (tower F₀ n).domain` and kernel
  `False` *by definition*. `is_zeta_zero_candidate p` is membership of `p` in a hard-coded
  list of 30 natural numbers. `riemann_F0` has domain `cand p ∨ ¬cand p` and kernel `cand`.
  The "spectral triple" record has a field `st_self_adjoint : True`. `Depth` and
  `clifford_t` (depth `1/2`) are inlined from `packages/GHS/Triple.v`.

  What is actually proved — NOTHING about the Riemann zeta function, its zeros, or RH:
    * `reflection_fixed_point`: `s = 1 − s → s = 1/2` in ℚ (one line of algebra);
    * `riemann_zeros_in_limit`, `riemann_zeros_enter_domain`: the 30 listed numbers lie in
      the tower's domain. Vacuously strong: `riemann_domain` is the excluded-middle tautology,
      so EVERY natural number is already in the level-0 domain
      (`riemann_domain_everything`, `riemann_limit_domain_everything`);
    * `riemann_limit_kernel_empty`: true because the limit kernel is defined to be `False`;
    * `berry_keating_correspondence`: conclusion `(1/2 : ℚ) = 1/2`, a tautology (the Coq file
      itself records it was formerly an axiom asserting a tautology);
    * `RH_from_spectral_triple`: the conjunction of the two above. It holds for an
      ARBITRARY predicate in place of `is_zeta_zero_candidate`
      (`RH_from_spectral_triple_any_predicate`), so it carries no information about zeta
      zeros. Its name is a misnomer.

  Mathlib identification. `tower_limit_domain_eq_iUnion`: the limit domain is the union
  `⋃ n, {p | (tower F₀ n).domain p}` of an increasing chain (`tower_domain_mono`).

  Unverified remark (not machine-checked: needs zeta zeros). The Coq comment says the list
  is `round(1000·t)`; against the standard values `t₁ = 14.1347…`, `t₃ = 25.0108…` the list
  entries `14134`, `25010` are `⌊1000·t⌋`, not rounding.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Linarith

namespace TDLean.Spectral.SpectralTripleRH

/-- Minimal `Depth` from `packages/GHS/Triple.v`: a rational in `(0, 1]`. -/
structure Depth where
  depth_val : ℚ
  depth_pos : 0 < depth_val
  depth_le1 : depth_val ≤ 1

/-- `Triple.v : clifford_t`, depth `1/2`. -/
def clifford_t : Depth := ⟨1 / 2, by norm_num, by norm_num⟩

structure FormalSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  kernel_in_domain : ∀ p, kernel p → domain p

def tower_step (F : FormalSystem) : FormalSystem where
  domain p := F.domain p ∨ F.kernel p
  kernel p := F.kernel p ∧ ¬ F.domain p
  kernel_in_domain _ h := Or.inr h.1

def tower (F0 : FormalSystem) : ℕ → FormalSystem
  | 0 => F0
  | n + 1 => tower_step (tower F0 n)

def tower_limit (F0 : FormalSystem) : FormalSystem where
  domain p := ∃ n, (tower F0 n).domain p
  kernel _ := False
  kernel_in_domain _ h := h.elim

/-- ORACLE: spectral-theory/SpectralTripleRH.v : vanishing_unit. -/
theorem vanishing_unit (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 (n + 1)).domain p := Or.inr h

/-- ORACLE: spectral-theory/SpectralTripleRH.v : limit_is_fixed_point.
  True by definition: the limit kernel is defined as `False`. -/
theorem limit_is_fixed_point (F0 : FormalSystem) (p : ℕ) : ¬ (tower_limit F0).kernel p :=
  fun h => h

/-- The 30 hard-coded numbers. -/
def candidates : List ℕ :=
  [14134, 21022, 25010, 30424, 32935, 37586, 40918, 43327, 48005, 49773,
   52970, 56446, 59347, 60831, 65112, 67079, 69546, 72067, 75704, 77144,
   79337, 82910, 84735, 87425, 88809, 92491, 94651, 95870, 98831, 101317]

def is_zeta_zero_candidate (p : ℕ) : Prop := p ∈ candidates

instance : DecidablePred is_zeta_zero_candidate := fun p => List.instDecidableMemOfLawfulBEq p _

/-- `reflection_holds p := cand p → True` (a tautology, as the Coq comment concedes). -/
def reflection_holds (p : ℕ) : Prop := is_zeta_zero_candidate p → True

def riemann_domain (p : ℕ) : Prop := is_zeta_zero_candidate p ∨ ¬ is_zeta_zero_candidate p
def riemann_kernel (p : ℕ) : Prop := is_zeta_zero_candidate p

/-- ORACLE: spectral-theory/SpectralTripleRH.v : riemann_kernel_in_domain. -/
theorem riemann_kernel_in_domain (p : ℕ) (h : riemann_kernel p) : riemann_domain p := Or.inl h

def riemann_F0 : FormalSystem := ⟨riemann_domain, riemann_kernel, riemann_kernel_in_domain⟩

/-- ORACLE: spectral-theory/SpectralTripleRH.v : riemann_zeros_enter_domain. -/
theorem riemann_zeros_enter_domain (p : ℕ) (h : riemann_kernel p) :
    (tower riemann_F0 1).domain p :=
  vanishing_unit riemann_F0 0 p h

/-- ORACLE: spectral-theory/SpectralTripleRH.v : riemann_limit_kernel_empty.
  True by definition of `tower_limit` (for every `F₀`). -/
theorem riemann_limit_kernel_empty (p : ℕ) : ¬ (tower_limit riemann_F0).kernel p :=
  limit_is_fixed_point riemann_F0 p

/-- ORACLE: spectral-theory/SpectralTripleRH.v : riemann_zeros_in_limit. -/
theorem riemann_zeros_in_limit (p : ℕ) (h : is_zeta_zero_candidate p) :
    (tower_limit riemann_F0).domain p :=
  ⟨1, riemann_zeros_enter_domain p h⟩

/-- ORACLE: spectral-theory/SpectralTripleRH.v : reflection_fixed_point.
  Pure ℚ algebra: `s = 1 − s → s = 1/2`. -/
theorem reflection_fixed_point (s : ℚ) (h : s = 1 - s) : s = 1 / 2 := by linarith

/-- The "spectral triple" of the Coq file: a predicate, a self-map of formal systems, and a
  proof of `True` in the self-adjointness slot. -/
structure SpectralTriple where
  st_algebra : ℕ → Prop
  st_dirac : FormalSystem → FormalSystem
  st_self_adjoint : True

def riemann_triple : SpectralTriple := ⟨riemann_kernel, tower_step, trivial⟩

def critical_line_depth : Depth := clifford_t
def on_critical_line_q (d : ℚ) : Prop := d = 1 / 2
def ground : ℚ := 0

/-- ORACLE: spectral-theory/SpectralTripleRH.v : berry_keating_correspondence.
  TAUTOLOGY: the conclusion is `(1/2 : ℚ) = 1/2`; the hypothesis plays no role. -/
theorem berry_keating_correspondence (p : ℕ) (_h : is_zeta_zero_candidate p) :
    on_critical_line_q (1 / 2) := rfl

/-- ORACLE: spectral-theory/SpectralTripleRH.v : RH_from_spectral_triple.
  NOT a statement about the Riemann hypothesis: the first conjunct holds for every `p`
  (`riemann_limit_domain_everything`), the second is `1/2 = 1/2`. -/
theorem RH_from_spectral_triple (p : ℕ) (h : is_zeta_zero_candidate p) :
    (tower_limit riemann_F0).domain p ∧ on_critical_line_q (1 / 2) :=
  ⟨riemann_zeros_in_limit p h, berry_keating_correspondence p h⟩

/-! ### What the statements really say -/

/-- `riemann_domain` is excluded middle: every natural number is in the level-0 domain. -/
theorem riemann_domain_everything (p : ℕ) : riemann_domain p := em _

/-- Hence every natural number (not just the 30 candidates) is in the limit domain. -/
theorem riemann_limit_domain_everything (p : ℕ) : (tower_limit riemann_F0).domain p :=
  ⟨0, riemann_domain_everything p⟩

/-- The content of `RH_from_spectral_triple` does not depend on which predicate is called
  "zeta zero candidate": the conclusion holds for every `p` outright. -/
theorem RH_from_spectral_triple_any_predicate (Q : ℕ → Prop) (p : ℕ) (_h : Q p) :
    (tower_limit riemann_F0).domain p ∧ on_critical_line_q (1 / 2) :=
  ⟨riemann_limit_domain_everything p, rfl⟩

/-- Domains grow along the tower. -/
theorem tower_domain_mono (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).domain p) :
    (tower F0 (n + 1)).domain p := Or.inl h

/-- The limit domain is the union of the tower domains. -/
theorem tower_limit_domain_eq_iUnion (F0 : FormalSystem) :
    {p | (tower_limit F0).domain p} = ⋃ n, {p | (tower F0 n).domain p} := by
  ext p; simp [tower_limit]

/-- Non-vacuity of the hypothesis: the candidate list is nonempty. -/
theorem candidate_14134 : is_zeta_zero_candidate 14134 := by decide

end TDLean.Spectral.SpectralTripleRH
