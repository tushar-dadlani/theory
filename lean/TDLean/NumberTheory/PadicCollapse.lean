/-
  TDLean.NumberTheory.PadicCollapse

  ORACLE: number-theory/padic_collapse.v

  WHAT THE FILE PROVES. With `padic_modulus n = 2^(n+1)` and a `PadicElem` a bare pair
  `(level, residue)` of naturals (well-formed iff `residue < 2^(level+1)`):
  * `padic_modulus n > 0`, `= 2^(n+1)`, `≥ 2`;
  * `lift_low (n, r) = (n+1, r)` and `lift_high (n, r) = (n+1, r + 2^(n+1))` have distinct
    residues (the high one is larger), preserve well-formedness, and are both sent back to
    `(n, r)` by `project_down (n+1, r') = (n, r' mod 2^(n+1))` when `r < 2^(n+1)`;
  * bookkeeping about the record `padic_collapse` (level goes up by one, rank by one);
  * in `build_padic_sequence base choices` the `i`-th entry is at level `level base + i`,
    so levels strictly increase along the list.
  Nothing in the file mentions `ℤ_2`, inverse limits, or valuations; the header's
  "the half-step positions are the 2-adic integers" and "any 2-adic integer is reachable"
  are not stated in Coq. Both are proved here (`build_padic_sequence_toZModPow`).

  MATHLIB IDENTIFICATIONS.
  * `padic_modulus n = 2 ^ (n + 1)` (`ring_size_at_level`), so well-formed elements of
    level `n` are `ZMod (2^(n+1))` (`wfEquivZMod`).
  * `project_down` is `ZMod.castHom : ZMod (2^(n+2)) →+* ZMod (2^(n+1))`
    (`project_down_eq_castHom`), and `{lift_low x, lift_high x}` is EXACTLY its fibre over
    `x` (`castHom_eq_iff_lift`): the tower step of the exact sequence in the header.
  * The residue of the `i`-th entry of `build_padic_sequence base cs` is
    `residue base + 2^(level base + 1) · Nat.ofDigits 2 (bits of the first i choices)`
    (`build_padic_sequence_getElem?`): the choices are binary digits.
  * For `x : ℤ_[2]`, the elements `(n, (PadicInt.toZModPow (n+1) x).val)` form a
    `build_padic_sequence` (`zp_elem_step`, `build_padic_sequence_toZModPow`): every
    2-adic integer's truncations are produced by some sequence of lift choices.

  FINDINGS.
  * The one `Admitted` result, `encode_padic_is_encode_relational_at_level0`, is FALSE:
    `encode_relational r s s = 2r + [the_law s s = One]`, and `the_law One One = Zero`, so
    at `s = One` the left side is `2r` while `encode_padic r High = 2r + 1`. Its negation is
    proved. Honest version: `encode_relational r c s = encode_padic r (choice_of_sym
    (the_law c s))` (`encode_relational_eq_encode_padic`); for `s = s` the choice is
    `High` iff `s = Zero`.
  * `padic_collapse_introduces_fresh_symbol` proves only that the two lifts have different
    residues (and only for `rank = 0`, though rank is irrelevant); the comment's "neither
    existed at level n" is not stated, and `lift_low` keeps the old residue numerically.
    Its `padic_wf` hypothesis is unused.
  * `padic_expressiveness_grows` is `2^(n+1) ≥ 2`; `n_collapses_give_n_plus_1_bits` is
    literally `ring_size_at_level`. `padic_rank_advances` is `rank + 1 > rank`.
  * `PadicElem` does not enforce well-formedness; `project_down` returns `none` at level 0.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.GetD
import Mathlib.NumberTheory.Padics.RingHoms
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.PadicCollapse

open TDLean.NumberTheory

/-! ## Base system -/

/-- ORACLE: padic_collapse.v : swap. -/
def swap : Sym2 → Sym2
  | .Zero => .One
  | .One => .Zero

/-- ORACLE: padic_collapse.v : HalfStepPos. -/
abbrev HalfStepPos := ℕ

/-- ORACLE: padic_collapse.v : relational_info_bit. -/
def relational_info_bit (context symbol : Sym2) : ℕ :=
  match Sym2.law context symbol with
  | .One => 1
  | .Zero => 0

/-- ORACLE: padic_collapse.v : encode_relational. -/
def encode_relational (rank : ℕ) (context symbol : Sym2) : HalfStepPos :=
  2 * rank + relational_info_bit context symbol

/-! ## The level-`n` residues -/

/-- ORACLE: padic_collapse.v : p. -/
def p : ℕ := 2

/-- ORACLE: padic_collapse.v : padic_modulus. -/
def padic_modulus : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 * padic_modulus n

/-- ORACLE: number-theory/padic_collapse.v : padic_modulus_pos. -/
theorem padic_modulus_pos (n : ℕ) : padic_modulus n > 0 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [padic_modulus]; omega

/-- ORACLE: number-theory/padic_collapse.v : ring_size_at_level.
  The identification `padic_modulus n = 2 ^ (n + 1)`. -/
theorem ring_size_at_level (n : ℕ) : padic_modulus n = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [padic_modulus, ih, pow_succ 2 (n + 1)]; ring

/-- ORACLE: padic_collapse.v : PadicElem (record `mkPadic`). -/
structure PadicElem where
  padic_level : ℕ
  padic_residue : ℕ
  deriving DecidableEq, Repr

/-- ORACLE: padic_collapse.v : padic_wf. -/
def padic_wf (x : PadicElem) : Prop := x.padic_residue < padic_modulus x.padic_level

/-- Well-formed residues at level `n` are `ZMod (2^(n+1))`. -/
def wfEquivZMod (n : ℕ) : {r : ℕ // r < padic_modulus n} ≃ ZMod (2 ^ (n + 1)) where
  toFun r := (r.1 : ZMod (2 ^ (n + 1)))
  invFun z := ⟨z.val, by rw [ring_size_at_level]; exact ZMod.val_lt z⟩
  left_inv r := by
    have h : r.1 < 2 ^ (n + 1) := lt_of_lt_of_eq r.2 (ring_size_at_level n)
    ext
    simp only [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt h
  right_inv z := ZMod.natCast_zmod_val z

/-! ## Lifting -/

/-- ORACLE: padic_collapse.v : lift_low. -/
def lift_low (x : PadicElem) : PadicElem := ⟨x.padic_level + 1, x.padic_residue⟩

/-- ORACLE: padic_collapse.v : lift_high. -/
def lift_high (x : PadicElem) : PadicElem :=
  ⟨x.padic_level + 1, x.padic_residue + padic_modulus x.padic_level⟩

/-- ORACLE: number-theory/padic_collapse.v : lifts_are_distinct. -/
theorem lifts_are_distinct (x : PadicElem) :
    (lift_low x).padic_residue ≠ (lift_high x).padic_residue := by
  have := padic_modulus_pos x.padic_level
  simp only [lift_low, lift_high]; omega

/-- ORACLE: number-theory/padic_collapse.v : lift_high_gt_low. -/
theorem lift_high_gt_low (x : PadicElem) :
    (lift_high x).padic_residue > (lift_low x).padic_residue := by
  have := padic_modulus_pos x.padic_level
  simp only [lift_low, lift_high]; omega

/-- ORACLE: number-theory/padic_collapse.v : lift_low_wf. -/
theorem lift_low_wf (x : PadicElem) (h : padic_wf x) : padic_wf (lift_low x) := by
  simp only [padic_wf, lift_low, padic_modulus] at *; omega

/-- ORACLE: number-theory/padic_collapse.v : lift_high_wf. -/
theorem lift_high_wf (x : PadicElem) (h : padic_wf x) : padic_wf (lift_high x) := by
  simp only [padic_wf, lift_high, padic_modulus] at *; omega

/-! ## The collapse record -/

/-- ORACLE: padic_collapse.v : LiftChoice. -/
inductive LiftChoice | Low | High
  deriving DecidableEq, Fintype, Repr

open LiftChoice

/-- The lift selected by a choice (the `match` inlined in Coq's `padic_collapse` and
  `build_padic_sequence`). -/
def lift_by : LiftChoice → PadicElem → PadicElem
  | Low => lift_low
  | High => lift_high

/-- ORACLE: padic_collapse.v : PadicCollapseState (record `mkPadicCollapse`). -/
structure PadicCollapseState where
  pc_prior_level : ℕ
  pc_prior_residue : ℕ
  pc_new_level : ℕ
  pc_new_residue : ℕ
  pc_choice : LiftChoice
  pc_rank_advance : ℕ
  deriving DecidableEq, Repr

/-- ORACLE: padic_collapse.v : padic_collapse. -/
def padic_collapse (rank : ℕ) (current : PadicElem) (choice : LiftChoice) :
    PadicCollapseState :=
  let next := match choice with
    | Low => lift_low current
    | High => lift_high current
  ⟨current.padic_level, current.padic_residue, next.padic_level, next.padic_residue,
    choice, rank + 1⟩

/-- ORACLE: number-theory/padic_collapse.v : padic_collapse_raises_level. -/
theorem padic_collapse_raises_level (rank : ℕ) (x : PadicElem) (c : LiftChoice) :
    (padic_collapse rank x c).pc_new_level = (padic_collapse rank x c).pc_prior_level + 1 := by
  cases c <;> rfl

/-- ORACLE: number-theory/padic_collapse.v : padic_collapse_introduces_fresh_symbol.
  Says only that the two lifts have different residues; the `padic_wf` hypothesis is
  unused, and nothing about "freshness" relative to level `n` is stated. -/
theorem padic_collapse_introduces_fresh_symbol (x : PadicElem) (_ : padic_wf x) :
    (padic_collapse 0 x Low).pc_new_residue ≠ (padic_collapse 0 x High).pc_new_residue :=
  lifts_are_distinct x

/-- ORACLE: number-theory/padic_collapse.v : padic_rank_advances. (`rank + 1 > rank`.) -/
theorem padic_rank_advances (rank : ℕ) (x : PadicElem) (c : LiftChoice) :
    (padic_collapse rank x c).pc_rank_advance > rank :=
  Nat.lt_succ_self rank

/-! ## Projection: the tower map `ZMod (2^(n+2)) → ZMod (2^(n+1))` -/

/-- ORACLE: padic_collapse.v : project_down. -/
def project_down (x : PadicElem) : Option PadicElem :=
  match x.padic_level with
  | 0 => none
  | n + 1 => some ⟨n, x.padic_residue % padic_modulus n⟩

/-- ORACLE: number-theory/padic_collapse.v : lift_low_projects_back. -/
theorem lift_low_projects_back (x : PadicElem) (h : padic_wf x) :
    project_down (lift_low x) = some x := by
  simp only [project_down, lift_low, Nat.mod_eq_of_lt h]

/-- ORACLE: number-theory/padic_collapse.v : lift_high_projects_back. -/
theorem lift_high_projects_back (x : PadicElem) (h : padic_wf x) :
    project_down (lift_high x) = some x := by
  simp only [project_down, lift_high, Nat.add_mod_right, Nat.mod_eq_of_lt h]

/-- `project_down` is `ZMod.castHom` on residues: from level `n + 1` to level `n` it is the
  reduction `ZMod (2^(n+2)) →+* ZMod (2^(n+1))`. -/
theorem project_down_eq_castHom (n r : ℕ) :
    ∃ y, project_down ⟨n + 1, r⟩ = some ⟨n, y⟩ ∧
      (y : ZMod (2 ^ (n + 1))) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1)))
          (r : ZMod (2 ^ (n + 1 + 1))) := by
  refine ⟨r % padic_modulus n, rfl, ?_⟩
  rw [map_natCast, ring_size_at_level, ZMod.natCast_mod]

/-- The fibre of the tower map `ZMod (2^(n+2)) → ZMod (2^(n+1))` over a level-`n` residue
  `r` is exactly `{lift_low, lift_high}` of `(n, r)`. -/
theorem castHom_eq_iff_lift (n r : ℕ) (hr : r < padic_modulus n) (y : ZMod (2 ^ (n + 2))) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1))) y = r ↔
      y = ((lift_low ⟨n, r⟩).padic_residue : ZMod (2 ^ (n + 2))) ∨
      y = ((lift_high ⟨n, r⟩).padic_residue : ZMod (2 ^ (n + 2))) := by
  rw [ring_size_at_level] at hr
  simp only [lift_low, lift_high, ring_size_at_level]
  set M := 2 ^ (n + 1) with hM
  have hM2 : 2 ^ (n + 2) = 2 * M := by rw [hM, pow_succ]; ring
  have hyv : y.val < 2 * M := hM2 ▸ ZMod.val_lt y
  conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
  rw [ZModChoiceFree.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  constructor
  · intro h
    have hdm := Nat.div_add_mod y.val M
    have hMpos : 0 < M := hM ▸ Nat.two_pow_pos _
    have hq : y.val / M < 2 := (Nat.div_lt_iff_lt_mul hMpos).2 hyv
    rw [h] at hdm
    have hq2 : y.val / M = 0 ∨ y.val / M = 1 := by generalize y.val / M = q at hq; omega
    cases hq2 with
    | inl h0 =>
      left; rw [← ZMod.natCast_zmod_val y]; congr 1
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm
    | inr h1 =>
      right; rw [← ZMod.natCast_zmod_val y]; congr 1
      rw [h1, Nat.mul_one] at hdm; exact hdm.symm.trans (Nat.add_comm _ _)
  · intro hy
    cases hy with
    | inl hy => subst hy; rw [ZMod.val_natCast, hM2, Nat.mod_eq_of_lt (show r < 2 * M by omega),
        Nat.mod_eq_of_lt hr]
    | inr hy =>
      subst hy
      have e : r + 2 ^ (n + 1) = r + M := rfl
      rw [ZMod.val_natCast, hM2, e, Nat.mod_eq_of_lt (show r + M < 2 * M by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-! ## Sequences of choices -/

/-- ORACLE: padic_collapse.v : build_padic_sequence. -/
def build_padic_sequence (base : PadicElem) : List LiftChoice → List PadicElem
  | [] => [base]
  | c :: rest =>
    let next_elem := match c with
      | Low => lift_low base
      | High => lift_high base
    base :: build_padic_sequence next_elem rest

theorem build_padic_sequence_cons (base : PadicElem) (c : LiftChoice) (rest) :
    build_padic_sequence base (c :: rest) =
      base :: build_padic_sequence (lift_by c base) rest := by
  cases c <;> rfl

theorem length_build_padic_sequence (base : PadicElem) (cs : List LiftChoice) :
    (build_padic_sequence base cs).length = cs.length + 1 := by
  induction cs generalizing base with
  | nil => rfl
  | cons c rest ih => simp [build_padic_sequence_cons, ih]

/-- ORACLE: padic_collapse.v : choice_bit. -/
def choice_bit : LiftChoice → ℕ
  | Low => 0
  | High => 1

theorem lift_by_eq (c : LiftChoice) (x : PadicElem) :
    lift_by c x =
      ⟨x.padic_level + 1, x.padic_residue + choice_bit c * 2 ^ (x.padic_level + 1)⟩ := by
  cases c <;> simp [lift_by, lift_low, lift_high, choice_bit, ring_size_at_level]

/-- The `i`-th entry of `build_padic_sequence base cs`: the choices are binary digits. -/
theorem build_padic_sequence_getElem? (cs : List LiftChoice) (base : PadicElem) (i : ℕ)
    (hi : i ≤ cs.length) :
    (build_padic_sequence base cs)[i]? =
      some ⟨base.padic_level + i, base.padic_residue +
        2 ^ (base.padic_level + 1) * Nat.ofDigits 2 ((cs.take i).map choice_bit)⟩ := by
  induction cs generalizing base i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [build_padic_sequence]
  | cons c rest ih =>
    rw [build_padic_sequence_cons]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem?_cons_succ, ih _ _ (by simpa using hi), lift_by_eq]
      simp only [List.take_succ_cons, List.map_cons, Nat.ofDigits_cons, Option.some.injEq,
        PadicElem.mk.injEq]
      constructor
      · ring
      · rw [pow_succ]; ring

/-- ORACLE: number-theory/padic_collapse.v : padic_seq_level_eq.
  (Coq `nth i l base` is `l.getD i base`.) -/
theorem padic_seq_level_eq (choices : List LiftChoice) (base : PadicElem) (i : ℕ)
    (hi : i < (build_padic_sequence base choices).length) :
    ((build_padic_sequence base choices).getD i base).padic_level = base.padic_level + i := by
  rw [length_build_padic_sequence] at hi
  rw [List.getD_eq_getElem?_getD, build_padic_sequence_getElem? _ _ _ (by omega)]
  rfl

/-- ORACLE: number-theory/padic_collapse.v : padic_sequence_levels_increase. -/
theorem padic_sequence_levels_increase (choices : List LiftChoice) (base : PadicElem) (i : ℕ)
    (hi : i < (build_padic_sequence base choices).length) (j : ℕ) (hj : j < i) :
    ((build_padic_sequence base choices).getD i base).padic_level >
      ((build_padic_sequence base choices).getD j base).padic_level := by
  rw [padic_seq_level_eq _ _ _ hi, padic_seq_level_eq _ _ _ (by omega)]
  omega

/-! ## Every element of `ℤ_[2]` is produced by a sequence of choices -/

/-- If a family `f` of elements satisfies `lift_by (c i) (f i) = f (i+1)`, then
  `build_padic_sequence (f 0)` along the choices `c 0, …, c (n-1)` ends at `f n`. -/
theorem build_padic_sequence_of_step (f : ℕ → PadicElem) (c : ℕ → LiftChoice)
    (hstep : ∀ i, lift_by (c i) (f i) = f (i + 1)) (n : ℕ) :
    (build_padic_sequence (f 0) ((List.range n).map c))[n]? = some (f n) := by
  induction n generalizing f c with
  | zero => simp [build_padic_sequence]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, build_padic_sequence_cons,
      List.getElem?_cons_succ, hstep 0]
    exact ih (fun i => f (i + 1)) (fun i => c (i + 1)) (fun i => hstep (i + 1))

/-- The level-`n` truncation of a 2-adic integer, as a `PadicElem`. -/
noncomputable def zp_elem (x : ℤ_[2]) (n : ℕ) : PadicElem :=
  ⟨n, (PadicInt.toZModPow (n + 1) x).val⟩

theorem zp_elem_wf (x : ℤ_[2]) (n : ℕ) : padic_wf (zp_elem x n) := by
  simp only [padic_wf, zp_elem, ring_size_at_level]
  exact ZMod.val_lt _

/-- Consecutive truncations of `x : ℤ_[2]` differ by reduction mod `2^(n+1)`. -/
theorem zp_elem_residue_mod (x : ℤ_[2]) (n : ℕ) :
    (zp_elem x (n + 1)).padic_residue % 2 ^ (n + 1) = (zp_elem x n).padic_residue := by
  simp only [zp_elem]
  rw [← PadicInt.cast_toZModPow (n + 1) (n + 1 + 1) (Nat.le_succ _) x, ZMod.cast_eq_val,
    ZMod.val_natCast]

/-- The choice made at level `n` by `x : ℤ_[2]`: its binary digit of weight `2^(n+1)`. -/
noncomputable def zp_choice (x : ℤ_[2]) (n : ℕ) : LiftChoice :=
  if (zp_elem x (n + 1)).padic_residue < 2 ^ (n + 1) then Low else High

/-- Each truncation of `x : ℤ_[2]` is a lift of the previous one. -/
theorem zp_elem_step (x : ℤ_[2]) (n : ℕ) :
    lift_by (zp_choice x n) (zp_elem x n) = zp_elem x (n + 1) := by
  have hmod := zp_elem_residue_mod x n
  have hlt : (zp_elem x (n + 1)).padic_residue < 2 * 2 ^ (n + 1) := by
    have h := zp_elem_wf x (n + 1)
    simp only [padic_wf, ring_size_at_level] at h
    rw [pow_succ, mul_comm] at h
    exact h
  have e1 : zp_elem x (n + 1) = ⟨n + 1, (zp_elem x (n + 1)).padic_residue⟩ := rfl
  have e0 : (zp_elem x n).padic_level = n := rfl
  rw [lift_by_eq, e0]
  conv_rhs => rw [e1]
  unfold zp_choice
  generalize (zp_elem x (n + 1)).padic_residue = r at *
  generalize (zp_elem x n).padic_residue = s at *
  have hM : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  generalize 2 ^ (n + 1) = M at *
  have hs : s < M := hmod ▸ Nat.mod_lt _ hM
  have hdm := Nat.div_add_mod r M
  have hq : r / M < 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
  rw [hmod] at hdm
  congr 1
  interval_cases hq' : r / M
  · have h : r < M := by omega
    simp only [h, if_true, choice_bit]; omega
  · have h : ¬ r < M := by omega
    simp only [h, if_false, choice_bit]; omega

/-- Every 2-adic integer is reached: for `x : ℤ_[2]`, the `n`-th entry of the sequence built
  from its level-0 truncation along its own choices is its level-`n` truncation
  `(n, (PadicInt.toZModPow (n+1) x).val)`. -/
theorem build_padic_sequence_toZModPow (x : ℤ_[2]) (n : ℕ) :
    (build_padic_sequence (zp_elem x 0) ((List.range n).map (zp_choice x)))[n]? =
      some ⟨n, (PadicInt.toZModPow (n + 1) x).val⟩ :=
  build_padic_sequence_of_step (zp_elem x) (zp_choice x) (zp_elem_step x) n

/-! ## Master theorem and encoding -/

/-- ORACLE: number-theory/padic_collapse.v : padic_expressiveness_grows. (`2^(n+1) ≥ 2`.) -/
theorem padic_expressiveness_grows (n : ℕ) : padic_modulus n ≥ padic_modulus 0 := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => simp only [padic_modulus] at *; omega

/-- ORACLE: number-theory/padic_collapse.v : n_collapses_give_n_plus_1_bits.
  Literally `ring_size_at_level`. -/
theorem n_collapses_give_n_plus_1_bits (n : ℕ) : padic_modulus n = 2 ^ (n + 1) :=
  ring_size_at_level n

/-- ORACLE: padic_collapse.v : encode_padic. -/
def encode_padic (rank : ℕ) (c : LiftChoice) : HalfStepPos := 2 * rank + choice_bit c

/-- ORACLE: number-theory/padic_collapse.v : encode_padic_is_encode_relational_at_level0.
  `Admitted` in Coq, and FALSE: at `s = One`, `the_law One One = Zero`, so
  `encode_relational r One One = 2r ≠ 2r + 1 = encode_padic r High`. This is its negation
  (for every rank). -/
theorem encode_padic_is_encode_relational_at_level0 (rank : ℕ) :
    ¬ ∀ s : Sym2, encode_relational rank s s = encode_padic rank High := by
  intro H
  have := H .One
  have h2 : 2 * rank + 0 = 2 * rank + 1 := this
  omega

/-- `One ↦ High`, `Zero ↦ Low`. -/
def choice_of_sym : Sym2 → LiftChoice
  | .Zero => Low
  | .One => High

/-- Honest version: `encode_relational` is `encode_padic` with the choice read off from
  `the_law context symbol`. -/
theorem encode_relational_eq_encode_padic (rank : ℕ) (c s : Sym2) :
    encode_relational rank c s = encode_padic rank (choice_of_sym (Sym2.law c s)) := by
  cases c <;> cases s <;> rfl

/-- On the diagonal `s = s` the choice is `High` exactly for `s = Zero`. -/
theorem encode_relational_self (rank : ℕ) (s : Sym2) :
    encode_relational rank s s = encode_padic rank (if s = .Zero then High else Low) := by
  cases s <;> rfl

end TDLean.NumberTheory.PadicCollapse
