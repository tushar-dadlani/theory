/-
  TDLean.PureReal.UncountableBridge -- **countable and uncountable, carried to the constructive reals** through the R8
  bridge.

  * strict order is the same relation on both sides (`qlt_iff`, `lt_toR`), so apartness transfers (`apart_toR`);
  * `<` and apartness respect equality (`R.lt_congr_left`, `R.lt_congr_right`, `R.apart_congr`), by cotransitivity;
  * **ℚ countable** (`qOfC (qIdxC c) ≈ c`), **ℝ uncountable** (`cantorC`: every sequence of constructive reals misses
    an explicit real of `[0, 1]`, apart from every term), and **a constructive real apart from every rational**
    (`irrC`, `irrC_apart`).

  The pure side has no axioms; the bridge brings `propext` and `Quot.sound`, never `Classical.choice`.
  Guards: `TDLean/Audit/UncountableWave2.lean`.
-/
import TDLean.PureReal.Uncountable
import TDLean.PureReal.Bridge

namespace TDLean.Constructive

namespace R

/-- **`<` respects equality on the left**: cotransitivity, the other branch contradicts `x ≈ x'`. -/
def lt_congr_left {x x' y : R} (h : Lt x y) (he : Eqv x x') : Lt x' y :=
  match h.cotrans x' with
  | .inl a => (apart_not_eqv (Sum.inl a) he).elim
  | .inr b => b

/-- **`<` respects equality on the right.** -/
def lt_congr_right {x y y' : R} (h : Lt x y) (he : Eqv y y') : Lt x y' :=
  match h.cotrans y' with
  | .inl a => a
  | .inr b => (apart_not_eqv (Sum.inl b) (eqv_symm he)).elim

/-- **Apartness respects equality** on both sides. -/
def apart_congr {x x' y y' : R} (h : Apart x y) (hx : Eqv x x') (hy : Eqv y y') : Apart x' y' :=
  match h with
  | .inl a => .inl (lt_congr_right (lt_congr_left a hx) hy)
  | .inr b => .inr (lt_congr_right (lt_congr_left b hy) hx)

end R

namespace PureBridge

open Q

theorem zInt_lt {a b : PureReal.Z} : PureReal.Z.Lt a b ↔ zInt a < zInt b := by
  unfold PureReal.Z.Lt zInt
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- **Strict order of rationals is the same relation on both sides.** -/
theorem qlt_iff {a b : PureReal.Q} : PureReal.Q.Lt a b ↔ Q.Lt (toQ a) (toQ b) := by
  unfold PureReal.Q.Lt Q.Lt
  rw [zInt_lt, zInt_mul, zInt_mul, toQ_num, toQ_num, den_cast, den_cast]

/-- A pure `x < y` is a constructive `toR x < toR y`, at the same index. -/
def lt_toR {x y : PureReal.R} (h : PureReal.R.Lt x y) : R.Lt (toR x) (toR y) :=
  ⟨h.n, Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm
      (Q.eqv_trans (toQ_add _ _) (add_respects (Q.eqv_refl _) (two_toQ h.n h.n)))))
    (qlt_iff.mp h.witness)⟩

/-- Apartness transfers. -/
def apart_toR {x y : PureReal.R} (h : PureReal.R.Apart x y) : R.Apart (toR x) (toR y) :=
  match h with
  | .inl a => .inl (lt_toR a)
  | .inr b => .inr (lt_toR b)

/-! ### ℚ countable -/

/-- The enumeration of the constructive rationals. -/
def qOfC (n : Nat) : Q := toQ (PureReal.Count.qOf n)

/-- The index of a constructive rational. -/
def qIdxC (c : Q) : Nat := PureReal.Count.qIdx (ofQ c)

/-- **ℚ is countable**: every rational is listed, up to equality. -/
theorem qOfC_qIdxC (c : Q) : Q.Eqv (qOfC (qIdxC c)) c := by
  unfold qOfC qIdxC
  rw [PureReal.Count.qOf_qIdx]
  exact toQ_ofQ c

/-! ### ℝ uncountable -/

/-- **ℝ is uncountable** (Cantor, positive form, constructive reals): every sequence misses an explicit real,
  apart from every term. -/
def cantorC (x : Nat → R) : (y : R) × ((n : Nat) → R.Apart (x n) y) :=
  ⟨toR (PureReal.Cantor.diag fun n => ofR (x n)), fun n =>
    R.apart_congr (apart_toR (PureReal.Cantor.apart (fun n => ofR (x n)) n)) (toR_ofR (x n)) (R.eqv_refl _)⟩

/-- The missed real lies in `[0, 1]`. -/
theorem cantorC_mem (x : Nat → R) : R.Le (R.ofQ 0) (cantorC x).1 ∧ R.Le (cantorC x).1 (R.ofQ 1) :=
  ⟨R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (toR_ofQ 0) (R.ofQ_eqv (by decide)))))
      (le_iffR.mp (PureReal.Cantor.diag_nonneg _)),
   R.le_trans (le_iffR.mp (PureReal.Cantor.diag_le_one _))
      (R.le_of_eqv (R.eqv_trans (toR_ofQ 1) (R.ofQ_eqv toQ_one)))⟩

/-- **A constructive real apart from every rational.** -/
def irrC : R := toR PureReal.Cantor.irr

def irrC_apart (c : Q) : R.Apart (R.ofQ c) irrC :=
  R.apart_congr (apart_toR (PureReal.Cantor.irr_apart (ofQ c)))
    (R.eqv_trans (toR_ofQ _) (R.ofQ_eqv (toQ_ofQ c))) (R.eqv_refl _)

end PureBridge

end TDLean.Constructive
