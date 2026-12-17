/-
  TDLean.Constructive.Order -- order and apartness of Bishop reals, witnesses as data.

  * `R.Le x y`: `xₙ ≤ yₙ + 2/(n+1)` for every `n` (a `∀`, no witness needed).
  * `R.Lt x y`: an index `N` with `x_N + 2/(N+1) < y_N`, stored (a structure, not an `∃`).
  * `R.Apart x y`: `Lt x y ⊕ Lt y x` -- WHICH side, with its index, is data. Constructively
    `x ≠ y` is weaker than apartness; apartness is what division and decisions need.

  `≤` is a preorder whose symmetric part is `R.Eqv` (`le_antisymm`, `le_of_eqv`); transitivity
  goes through a far index and the Archimedean lemma; `<` implies `≤` at every index directly;
  apart reals are not equal. `sqrt2_gt_one : 1 < √2` is witnessed at `N = 7` (`x₇ = 11/8`).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Real
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace R

/-- `x ≤ y`: `xₙ ≤ yₙ + 2/(n+1)` for every `n`. -/
def Le (x y : R) : Prop := ∀ n, Q.Le (x.seq n) (y.seq n + (invSucc n + invSucc n))

/-- `x < y`: an index `N` with `x_N + 2/(N+1) < y_N`, as data. -/
structure Lt (x y : R) where
  n : Nat
  witness : Q.Lt (x.seq n + (invSucc n + invSucc n)) (y.seq n)

/-- `x` and `y` are apart: which one is smaller, with its witness. -/
def Apart (x y : R) : Type := Lt x y ⊕ Lt y x

theorem le_refl (x : R) : Le x x := fun n =>
  le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))

/-- `≤` both ways is equality. -/
theorem le_antisymm {x y : R} (h₁ : Le x y) (h₂ : Le y x) : Eqv x y := fun n =>
  abs_sub_le_of (h₁ n) (h₂ n)

theorem le_of_eqv {x y : R} (h : Eqv x y) : Le x y := fun n => le_add_of_abs_sub_le (h n)

/-- Chaining one-sided bounds: `a ≤ b + p` and `b ≤ c + q` give `a ≤ c + (q + p)`. -/
theorem _root_.TDLean.Constructive.Q.le_add_trans {a b c p q : Q} (h₁ : Q.Le a (b + p))
    (h₂ : Q.Le b (c + q)) : Q.Le a (c + (q + p)) :=
  Q.le_trans h₁ (le_of_le_of_eqv (Q.add_le_add h₂ (Q.le_refl p)) (Q.add_assoc c q p))

/-- **Transitivity**, through a far index `j`: the errors add up to `2/(n+1) + 6/(j+1)`. -/
theorem le_trans {x y z : R} (h₁ : Le x y) (h₂ : Le y z) : Le x z := fun n =>
  le_of_forall_le_add_frac fun j => by
    have t1 := Q.le_add_trans (le_add_of_abs_sub_le (x.reg n j)) (h₁ j)
    have t2 := Q.le_add_trans t1 (h₂ j)
    have t3 := Q.le_add_trans t2 (le_add_of_abs_sub_le (z.reg j n))
    refine le_of_le_of_eqv t3 ?_
    -- `z_n + S = (z_n + 2/(n+1)) + 6/(j+1)`
    unfold Q.Eqv; simp only [add_num, add_den]
    simp only [invSucc, frac, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-- Rearrangements used below (pure ring identities on `Q`). -/
theorem _root_.TDLean.Constructive.Q.rearr₁ (a u v : Q) :
    Q.Eqv ((a + (u + v)) + (v + v)) ((a + (v + v)) + (u + v)) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem _root_.TDLean.Constructive.Q.rearr₂ (b u v : Q) :
    Q.Eqv ((b + (v + u)) + (u + v)) ((b + (u + u)) + (v + v)) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- `<` implies `≤`, at every index: `x_m ≤ x_N + ⋯ < y_N − 2/(N+1) + ⋯ ≤ y_m + 2/(m+1)`. -/
theorem le_of_lt {x y : R} (h : Lt x y) : Le x y := fun m => by
  have a1 := le_add_of_abs_sub_le (x.reg m h.n)
  have a2 := le_add_of_abs_sub_le (y.reg h.n m)
  -- `x_m + 2/(N+1) ≤ (y_m + 2/(m+1)) + 2/(N+1)`, then cancel
  apply le_of_add_le_add_right (w := invSucc h.n + invSucc h.n)
  have s1 := Q.add_le_add a1 (Q.le_refl (invSucc h.n + invSucc h.n))
  have s2 := le_of_le_of_eqv s1 (Q.rearr₁ (x.seq h.n) (invSucc m) (invSucc h.n))
  have s3 := Q.le_trans s2 (Q.add_le_add (Q.le_of_lt h.witness) (Q.le_refl _))
  have s4 := Q.le_trans s3 (Q.add_le_add a2 (Q.le_refl _))
  exact le_of_le_of_eqv s4 (Q.rearr₂ (y.seq m) (invSucc m) (invSucc h.n))

theorem lt_irrefl (x : R) (h : Lt x x) : False :=
  Q.not_lt_of_le (le_add_of_nonneg_right (add_nonneg (invSucc_nonneg h.n) (invSucc_nonneg h.n)))
    h.witness

/-- **Apart reals are not equal.** -/
theorem apart_not_eqv {x y : R} (h : Apart x y) (he : Eqv x y) : False := by
  cases h with
  | inl h => exact Q.not_lt_of_le (le_add_of_abs_sub_le ((eqv_symm he) h.n)) h.witness
  | inr h => exact Q.not_lt_of_le (le_add_of_abs_sub_le (he h.n)) h.witness

def Apart.symm {x y : R} (h : Apart x y) : Apart y x := Sum.swap h

/-- `0 + a = a`. -/
theorem _root_.TDLean.Constructive.Q.zero_add_eqv (a : Q) : Q.Eqv (0 + a) a := by
  unfold Q.Eqv
  change (0 * (a.den : Int) + a.num * ((1 : Nat) : Int)) * (a.den : Int) =
    a.num * ((1 * a.den : Nat) : Int)
  first | iring | (push_cast; iring)

/-- `0 < x` in the order gives the positivity witness of `Real`:
  `1/(n+1) < 2/(n+1) = 0 + 2/(n+1)`. -/
def Lt.toPos {x : R} (h : Lt (ofQ 0) x) : Pos x where
  n := h.n
  witness := Q.lt_of_lt_of_le
    (Q.lt_of_lt_of_le (invSucc_lt_double h.n)
      (le_of_eqv_of_le (Q.zero_add_eqv _) (Q.le_refl (0 + (invSucc h.n + invSucc h.n)))))
    (Q.le_of_lt h.witness)

/-! ## Cotransitivity: the constructive replacement for trichotomy -/

theorem _root_.TDLean.Constructive.Q.le_of_eqv {a b : Q} (h : Q.Eqv a b) : Q.Le a b :=
  le_of_le_of_eqv (Q.le_refl a) h

theorem _root_.TDLean.Constructive.Q.lt_trans {a b c : Q} (h₁ : Q.Lt a b) (h₂ : Q.Lt b c) :
    Q.Lt a c := Q.lt_of_lt_of_le h₁ (Q.le_of_lt h₂)

/-- The gap bookkeeping: `((x_N + (Im + IN)) + 4Im) + (IN + Im) = (x_N + 2IN) + 6/(m+1)`. -/
theorem cotrans_eqv (xN : Q) (N m : Nat) :
    Q.Eqv (((xN + (invSucc m + invSucc N)) + ((invSucc m + invSucc m) + (invSucc m + invSucc m))) +
        (invSucc N + invSucc m)) ((xN + (invSucc N + invSucc N)) + frac 6 m) := by
  unfold Q.Eqv; simp only [add_num, add_den]
  simp only [invSucc, frac, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- At the chosen index `m`, `x_m + 4/(m+1) < y_m`. -/
theorem cotrans_key {x y : R} (h : Lt x y) :
    let m := 6 * (x.seq h.n + (invSucc h.n + invSucc h.n)).den * (y.seq h.n).den
    Q.Lt (x.seq m + ((invSucc m + invSucc m) + (invSucc m + invSucc m))) (y.seq m) := by
  intro m
  have L1 := le_add_of_abs_sub_le (x.reg m h.n)
  have L2 := le_add_of_abs_sub_le (y.reg h.n m)
  have gap := gap_frac h.witness
  have s1 := Q.add_le_add
    (Q.add_le_add L1 (Q.le_refl ((invSucc m + invSucc m) + (invSucc m + invSucc m))))
    (Q.le_refl (invSucc h.n + invSucc m))
  have chain := Q.lt_of_le_of_lt (le_of_le_of_eqv s1 (cotrans_eqv (x.seq h.n) h.n m))
    (Q.lt_of_lt_of_le gap L2)
  exact Q.lt_of_add_lt_add_right chain

theorem twice_eqv (a u : Q) :
    Q.Eqv ((a + ((u + u) + (u + u))) + a) ((a + (u + u)) + (a + (u + u))) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem twice_eqv' (z u : Q) :
    Q.Eqv ((z + (u + u)) + (z + (u + u))) ((z + z) + ((u + u) + (u + u))) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem swap_eqv (a b c : Q) : Q.Eqv ((a + b) + c) ((a + c) + b) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- **Cotransitivity**: from `x < y`, for any `z`, COMPUTE `x < z` or `z < y`. At the index `m`
  of `cotrans_key`, decide the rational comparison `x_m + y_m ≤ 2 z_m`. -/
def Lt.cotrans {x y : R} (h : Lt x y) (z : R) : Lt x z ⊕ Lt z y :=
  let m := 6 * (x.seq h.n + (invSucc h.n + invSucc h.n)).den * (y.seq h.n).den
  have key : Q.Lt (x.seq m + ((invSucc m + invSucc m) + (invSucc m + invSucc m))) (y.seq m) :=
    cotrans_key h
  if hz : Q.Le (x.seq m + y.seq m) (z.seq m + z.seq m) then
    -- `2(x_m + 2/(m+1)) = (x_m + 4/(m+1)) + x_m < y_m + x_m ≤ 2 z_m`
    .inl ⟨m, Q.lt_of_double_lt (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (twice_eqv _ _)))
      (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le key (Q.le_refl (x.seq m)))
        (le_of_eqv_of_le (Q.add_comm _ _) hz)))⟩
  else
    -- `2(z_m + 2/(m+1)) = 2 z_m + 4/(m+1) < (x_m + y_m) + 4/(m+1) = (x_m + 4/(m+1)) + y_m < 2 y_m`
    .inr ⟨m, Q.lt_of_double_lt (Q.lt_of_le_of_lt (Q.le_of_eqv (twice_eqv' _ _))
      (Q.lt_trans (Q.add_lt_add_of_lt_of_le (Q.lt_of_not_le hz) (Q.le_refl _))
        (Q.lt_of_le_of_lt (Q.le_of_eqv (swap_eqv _ _ _))
          (Q.add_lt_add_of_lt_of_le key (Q.le_refl (y.seq m))))))⟩

end R

/-- **`1 < √2`**, witnessed at `N = 7`: `x₇ = isqrt 128 / 8 = 11/8 > 1 + 2/8`. -/
def sqrt2_gt_one : R.Lt (R.ofQ 1) sqrt2 where
  n := 7
  witness := by
    have h : isqrt (2 * (7 + 1) * (7 + 1)) = 11 := isqrt_eq_of (by decide) (by decide)
    change Q.Lt (1 + (invSucc 7 + invSucc 7))
      ⟨(isqrt (2 * (7 + 1) * (7 + 1)) : Int), 7 + 1, Nat.succ_pos 7⟩
    rw [h]; decide

end TDLean.Constructive
