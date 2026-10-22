/-
  TDLean.PureReal.Order -- **R4: the order of the reals with no axioms at all** (the port of
  `TDLean.Constructive.Order`, plus `R.abs` and Bishop's criterion for `≤`).

  * a few rational facts the reals need: `|a − b| = |b − a|`, `||a| − |b|| ≤ |a − b|`, `||a|| = |a|`,
    products of nonnegatives;
  * `R.abs` (pointwise); `R.Le` (`xₙ ≤ yₙ + 2/(n+1)`), `R.Lt` (an index with a visible gap, as data),
    `R.Apart` (which side, as data);
  * `≤` is reflexive, transitive (Bishop's argument), antisymmetric up to `Eqv`; `<` gives `≤`,
    is irreflexive; apart reals are not equal; `0 < x` gives the positivity witness `Pos`;
  * `le_of_eventually`: Bishop's criterion for `≤`, with the index function as data;
  * **cotransitivity** (`Lt.cotrans`): from `x < y`, for any `z`, *compute* `x < z` or `z < y`.

  Guards: `TDLean/Audit/PureRealWave4.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Real

namespace TDLean.PureReal

open Q (invSucc)

namespace Q

theorem abs_sub_comm' (a b : Q) : Eqv (abs (a - b)) (abs (b - a)) :=
  eqv_trans' (abs_respects (sub_comm a b)) (abs_neg _)

theorem abs_abs (a : Q) : Eqv (abs (abs a)) (abs a) :=
  Z.mul_respects_left (Z.absZ_of_nonneg (Z.absZ_nonneg _)) _

/-- `||a| − |b|| ≤ |a − b|`. -/
theorem abs_abs_sub_le (a b : Q) : Le (abs (abs a - abs b)) (abs (a - b)) :=
  abs_sub_le_of
    (le_of_eqv_of_le (eqv_symm' (abs_respects (eq_add_sub a b))) (abs_add_le _ _))
    (le_trans (le_of_eqv_of_le (eqv_symm' (abs_respects (eq_add_sub b a))) (abs_add_le _ _))
      (add_le_add (le_refl _) (le_of_eqv' (abs_sub_comm' _ _))))

theorem mul_nonneg {a b : Q} (ha : Le 0 a) (hb : Le 0 b) : Le 0 (a * b) :=
  le_of_num_nonneg (Z.mul_nonneg (num_nonneg_of_le ha) (num_nonneg_of_le hb))

/-- Chaining one-sided bounds: `a ≤ b + p`, `b ≤ c + q` give `a ≤ c + (q + p)`. -/
theorem le_add_trans {a b c p q : Q} (h1 : Le a (b + p)) (h2 : Le b (c + q)) : Le a (c + (q + p)) :=
  le_trans h1 (le_of_le_of_eqv (add_le_add h2 (le_refl p)) (add_assoc c q p))

theorem lt_trans {a b c : Q} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_of_eqv {a b : Q} (h : Eqv a b) : Le a b := le_of_eqv' h

end Q

namespace R

/-- `|x|`, pointwise. -/
def abs (x : R) : R :=
  ⟨fun n => Q.abs (x.seq n), fun m n => Q.le_trans (Q.abs_abs_sub_le _ _) (x.reg m n)⟩

/-- `x ≤ y`: `xₙ ≤ yₙ + 2/(n+1)` for every `n`. -/
def Le (x y : R) : Prop := ∀ n, Q.Le (x.seq n) (y.seq n + (invSucc n + invSucc n))

/-- `x < y`: an index `N` with `x_N + 2/(N+1) < y_N`, as data. -/
structure Lt (x y : R) where
  n : Nat
  witness : Q.Lt (x.seq n + (invSucc n + invSucc n)) (y.seq n)

/-- `x` and `y` are apart: which one is smaller, with its witness. -/
def Apart (x y : R) : Type := Lt x y ⊕ Lt y x

theorem le_refl (x : R) : Le x x := fun n =>
  Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n))

theorem le_antisymm {x y : R} (h1 : Le x y) (h2 : Le y x) : Eqv x y := fun n =>
  Q.abs_sub_le_of (h1 n) (h2 n)

theorem le_of_eqv {x y : R} (h : Eqv x y) : Le x y := fun n => Q.le_add_of_abs_sub_le (h n)

theorem ofQ_le {p q : Q} (h : Q.Le p q) : Le (ofQ p) (ofQ q) := fun n =>
  Q.le_trans h (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- **Transitivity**, through a far index `j`. -/
theorem le_trans {x y z : R} (h1 : Le x y) (h2 : Le y z) : Le x z := fun n =>
  Q.le_of_forall_le_add_frac fun j => by
    have t1 := Q.le_add_trans (Q.le_add_of_abs_sub_le (x.reg n j)) (h1 j)
    have t2 := Q.le_add_trans t1 (h2 j)
    have t3 := Q.le_add_trans t2 (Q.le_add_of_abs_sub_le (z.reg j n))
    exact Q.le_of_le_of_eqv t3 (by pring)

/-- `<` implies `≤`, at every index. -/
theorem le_of_lt {x y : R} (h : Lt x y) : Le x y := fun m => by
  have a1 := Q.le_add_of_abs_sub_le (x.reg m h.n)
  have a2 := Q.le_add_of_abs_sub_le (y.reg h.n m)
  apply Q.le_of_add_le_add_right (w := invSucc h.n + invSucc h.n)
  have s1 := Q.add_le_add a1 (Q.le_refl (invSucc h.n + invSucc h.n))
  have s2 := Q.le_of_le_of_eqv s1 (show Q.Eqv ((x.seq h.n + (invSucc m + invSucc h.n)) + (invSucc h.n + invSucc h.n))
    ((x.seq h.n + (invSucc h.n + invSucc h.n)) + (invSucc m + invSucc h.n)) by pring)
  have s3 := Q.le_trans s2 (Q.add_le_add (Q.le_of_lt h.witness) (Q.le_refl _))
  have s4 := Q.le_trans s3 (Q.add_le_add a2 (Q.le_refl _))
  exact Q.le_of_le_of_eqv s4 (by pring)

theorem lt_irrefl (x : R) (h : Lt x x) : False :=
  Q.not_lt_of_le (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg h.n) (Q.invSucc_nonneg h.n)))
    h.witness

/-- **Apart reals are not equal.** -/
theorem apart_not_eqv {x y : R} (h : Apart x y) (he : Eqv x y) : False := by
  cases h with
  | inl h => exact Q.not_lt_of_le (Q.le_add_of_abs_sub_le ((eqv_symm he) h.n)) h.witness
  | inr h => exact Q.not_lt_of_le (Q.le_add_of_abs_sub_le (he h.n)) h.witness

def Apart.symm {x y : R} (h : Apart x y) : Apart y x := Sum.swap h

/-- `0 < x` in the order gives the positivity witness. -/
def Lt.toPos {x : R} (h : Lt (ofQ 0) x) : Pos x where
  n := h.n
  witness := Q.lt_of_lt_of_le
    (Q.lt_of_lt_of_le (Q.invSucc_lt_double h.n)
      (Q.le_of_eqv_of_le (Q.zero_add _) (Q.le_refl (0 + (invSucc h.n + invSucc h.n)))))
    (Q.le_of_lt h.witness)

/-- **Bishop's criterion for `≤`**, with the index function `N` as data. -/
theorem le_of_eventually (x y : R) (N : Nat → Nat)
    (h : ∀ j m, N j ≤ m → Q.Le (x.seq m) (y.seq m + invSucc j)) : Le x y := fun n =>
  Q.le_of_forall_le_add_frac fun j => by
    have hm2 : j ≤ N j + n + j := Nat.le_add_left j _
    have hm3 : N j ≤ N j + n + j := Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ j)
    have a1 := Q.le_add_of_abs_sub_le (x.reg n (N j + n + j))
    have a2 := h j (N j + n + j) hm3
    have a3 := Q.le_add_of_abs_sub_le (y.reg (N j + n + j) n)
    have hm := Q.invSucc_anti hm2
    have s1 := Q.le_trans a1 (Q.add_le_add (Q.le_trans a2 (Q.add_le_add a3 (Q.le_refl _))) (Q.le_refl _))
    refine Q.le_trans (Q.le_of_le_of_eqv s1 (show Q.Eqv
        (y.seq n + (invSucc (N j + n + j) + invSucc n) + invSucc j + (invSucc n + invSucc (N j + n + j)))
        ((y.seq n + (invSucc n + invSucc n)) + ((invSucc (N j + n + j) + invSucc (N j + n + j)) + invSucc j))
        by pring)) (Q.add_le_add (Q.le_refl _) ?_)
    refine Q.le_trans (Q.add_le_add (Q.add_le_add hm hm) (Q.le_refl _)) (Q.le_trans (Q.le_of_eqv
      (show Q.Eqv ((invSucc j + invSucc j) + invSucc j) (Q.frac 3 j) by pring)) ?_)
    exact Q.frac_le_frac (Z.ofNat_le (by decide : 3 ≤ 6)) j

/-! ### Cotransitivity: the constructive replacement for trichotomy -/

/-- The index of `cotrans`: from the gap of `x < y`. -/
def Lt.cidx {x y : R} (h : Lt x y) : Nat :=
  Z.natAbs (6 * (x.seq h.n + (invSucc h.n + invSucc h.n)).den * (y.seq h.n).den)

/-- At the index `m = cidx`, `x_m + 4/(m+1) < y_m`. -/
theorem cotrans_key {x y : R} (h : Lt x y) :
    Q.Lt (x.seq h.cidx + ((invSucc h.cidx + invSucc h.cidx) + (invSucc h.cidx + invSucc h.cidx)))
      (y.seq h.cidx) := by
  have L1 := Q.le_add_of_abs_sub_le (x.reg h.cidx h.n)
  have L2 := Q.le_add_of_abs_sub_le (y.reg h.n h.cidx)
  have gap := Q.gap_frac h.witness
  have s1 := Q.add_le_add
    (Q.add_le_add L1 (Q.le_refl ((invSucc h.cidx + invSucc h.cidx) + (invSucc h.cidx + invSucc h.cidx))))
    (Q.le_refl (invSucc h.n + invSucc h.cidx))
  have chain := Q.lt_of_le_of_lt (Q.le_of_le_of_eqv s1 (show Q.Eqv
      (((x.seq h.n + (invSucc h.cidx + invSucc h.n)) +
        ((invSucc h.cidx + invSucc h.cidx) + (invSucc h.cidx + invSucc h.cidx))) + (invSucc h.n + invSucc h.cidx))
      ((x.seq h.n + (invSucc h.n + invSucc h.n)) + Q.frac 6 h.cidx) by pring))
    (Q.lt_of_lt_of_le gap L2)
  exact Q.lt_of_add_lt_add_right chain

/-- **Cotransitivity**: from `x < y`, for any `z`, COMPUTE `x < z` or `z < y`, by deciding the
rational comparison `x_m + y_m ≤ 2 z_m` at `m = cidx`. -/
def Lt.cotrans {x y : R} (h : Lt x y) (z : R) : Lt x z ⊕ Lt z y :=
  have key := cotrans_key h
  match Q.decLe (x.seq h.cidx + y.seq h.cidx) (z.seq h.cidx + z.seq h.cidx) with
  | isTrue hz =>
    .inl ⟨h.cidx, Q.lt_of_double_lt (Q.lt_of_le_of_lt (Q.le_of_eqv (by pring))
      (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le key (Q.le_refl (x.seq h.cidx)))
        (Q.le_of_eqv_of_le (Q.add_comm _ _) hz)))⟩
  | isFalse hz =>
    .inr ⟨h.cidx, Q.lt_of_double_lt (Q.lt_of_le_of_lt (Q.le_of_eqv (by pring))
      (Q.lt_trans (Q.add_lt_add_of_lt_of_le (Q.lt_of_not_le hz)
        (Q.le_refl ((invSucc h.cidx + invSucc h.cidx) + (invSucc h.cidx + invSucc h.cidx))))
        (Q.lt_of_le_of_lt (Q.le_of_eqv (by pring))
          (Q.add_lt_add_of_lt_of_le key (Q.le_refl (y.seq h.cidx))))))⟩

end R

end TDLean.PureReal
