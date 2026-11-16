/-
  TDLean.Spectral.SpectralTripleRH_closed

  ORACLE: spectral-theory/SpectralTripleRH_closed.v

  What is transcribed. The same `FormalSystem` / `tower_step` / `tower` / `tower_limit` as
  `SpectralTripleRH.v` (verbatim in Coq; reused here from
  `TDLean.Spectral.SpectralTripleRH`). A "spectral zero" of `F` is an element of `F.kernel`;
  `at_fixed_point F` says the kernel is empty. `on_critical_line d := d = 1 − d` for a
  `Depth` (a rational in `(0,1]`); `has_functional_equation F := ∀ p, kernel p → kernel p`.

  What is actually proved — NOTHING about the Riemann zeta function or RH:
    * `tower_limit_is_fixed_point`, `no_zeros_at_limit`: the limit has no "spectral zeros",
      because `tower_limit`'s kernel is DEFINED to be `False` (for every `F₀`);
    * `spectral_zeros_satisfy_anything`, `RH_at_fixed_point_vacuous`: ex falso from an
      empty kernel (the latter's conclusion is literally `True`);
    * `reflection_fixed_point` / `reflection_to_critical_line`: `s = 1 − s → s = 1/2` in ℚ;
    * `vacuous_spectral_statement` (the Rocq file calls it `RIEMANN_HYPOTHESIS`): the conjunction of the above.
      It is VACUOUS/TRIVIAL — equivalent to `True` (`vacuous_spectral_statement_iff_true`) and independent of `F₀`; no zeta function,
      no complex number, and no zero of anything appear in it. The Coq file's own header
      says "vacuously true"; LEDGER.md §2 already cites it as the cautionary case.
  Further: `has_functional_equation` holds for every `F` (`has_functional_equation_trivial`)
  — it is `P → P`; `on_critical_line d ↔ depth_val d = 1/2` (`on_critical_line_iff`), and
  only `clifford_t` is on it.

  Mathlib identifications: none apply (no analytic object is involved).
-/
import TDLean.Spectral.SpectralTripleRH

namespace TDLean.Spectral.SpectralTripleRH_closed

open TDLean.Spectral.SpectralTripleRH

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : vanishing_unit. -/
theorem vanishing_unit (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 (n + 1)).domain p :=
  SpectralTripleRH.vanishing_unit F0 n p h

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : limit_is_fixed_point.
  Definitional (the limit kernel is `False`). -/
theorem limit_is_fixed_point (F0 : FormalSystem) (p : ℕ) : ¬ (tower_limit F0).kernel p :=
  SpectralTripleRH.limit_is_fixed_point F0 p

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : limit_subsumes. -/
theorem limit_subsumes (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).domain p) :
    (tower_limit F0).domain p := ⟨n, h⟩

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : reflection_fixed_point.
  `s = 1 − s → s = 1/2` in ℚ. -/
theorem reflection_fixed_point (s : ℚ) (h : s = 1 - s) : s = 1 / 2 :=
  SpectralTripleRH.reflection_fixed_point s h

def is_spectral_zero (F : FormalSystem) (p : ℕ) : Prop := F.kernel p
def at_fixed_point (F : FormalSystem) : Prop := ∀ p, ¬ F.kernel p
def on_critical_line (d : Depth) : Prop := d.depth_val = 1 - d.depth_val
def is_trivial_zero (d : Depth) : Prop := d.depth_val = 1

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : no_spectral_zeros_at_fixed_point.
  Unfolding of definitions. -/
theorem no_spectral_zeros_at_fixed_point (F : FormalSystem) (hF : at_fixed_point F) (p : ℕ) :
    ¬ is_spectral_zero F p := hF p

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : spectral_zeros_satisfy_anything.
  Ex falso: there are no spectral zeros to satisfy anything. -/
theorem spectral_zeros_satisfy_anything (F : FormalSystem) (hF : at_fixed_point F) (p : ℕ)
    (hz : is_spectral_zero F p) (P : ℕ → Prop) : P p :=
  (hF p hz).elim

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : RH_at_fixed_point_vacuous.
  The conclusion is literally `True`. -/
theorem RH_at_fixed_point_vacuous (F : FormalSystem) (_hF : at_fixed_point F) (p : ℕ)
    (_hz : is_spectral_zero F p) : True := trivial

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : tower_limit_is_fixed_point.
  Definitional, for every `F₀`. -/
theorem tower_limit_is_fixed_point (F0 : FormalSystem) : at_fixed_point (tower_limit F0) :=
  fun _ h => h

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : no_zeros_at_limit. -/
theorem no_zeros_at_limit (F0 : FormalSystem) (p : ℕ) :
    ¬ is_spectral_zero (tower_limit F0) p :=
  no_spectral_zeros_at_fixed_point _ (tower_limit_is_fixed_point F0) p

def has_functional_equation (F : FormalSystem) : Prop := ∀ p, F.kernel p → F.kernel p

/-- `has_functional_equation` is `P → P`: every formal system has it. -/
theorem has_functional_equation_trivial (F : FormalSystem) : has_functional_equation F :=
  fun _ h => h

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : reflection_to_critical_line. -/
theorem reflection_to_critical_line (s : ℚ) (h : s = 1 - s) : s = 1 / 2 :=
  reflection_fixed_point s h

/-- ORACLE: spectral-theory/SpectralTripleRH_closed.v : RIEMANN_HYPOTHESIS.
  Renamed on 2026-11-16 (it was `RIEMANN_HYPOTHESIS`, after the Rocq name) because the name invited a misreading.
  NOT the Riemann hypothesis and not about `ζ` at all: two definitional
  facts about an empty predicate plus `s = 1 − s → s = 1/2` in ℚ. Equivalent to `True`
  (`vacuous_spectral_statement_iff_true`). -/
theorem vacuous_spectral_statement (F0 : FormalSystem) :
    at_fixed_point (tower_limit F0) ∧
    (∀ p, ¬ is_spectral_zero (tower_limit F0) p) ∧
    (∀ p, is_spectral_zero (tower_limit F0) p → False) ∧
    (∀ s : ℚ, s = 1 - s → s = 1 / 2) :=
  ⟨tower_limit_is_fixed_point F0, no_zeros_at_limit F0, no_zeros_at_limit F0,
    reflection_fixed_point⟩

/-- The statement of `vacuous_spectral_statement` is equivalent to `True`, for every `F₀`. -/
theorem vacuous_spectral_statement_iff_true (F0 : FormalSystem) :
    (at_fixed_point (tower_limit F0) ∧
      (∀ p, ¬ is_spectral_zero (tower_limit F0) p) ∧
      (∀ p, is_spectral_zero (tower_limit F0) p → False) ∧
      (∀ s : ℚ, s = 1 - s → s = 1 / 2)) ↔ True :=
  iff_true_intro (vacuous_spectral_statement F0)

/-- `on_critical_line` is "depth `1/2`". -/
theorem on_critical_line_iff (d : Depth) : on_critical_line d ↔ d.depth_val = 1 / 2 := by
  unfold on_critical_line
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

theorem clifford_t_on_critical_line : on_critical_line clifford_t :=
  (on_critical_line_iff _).2 rfl

end TDLean.Spectral.SpectralTripleRH_closed
