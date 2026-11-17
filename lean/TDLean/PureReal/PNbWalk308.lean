/-
  TDLean.PureReal.PNbWalk308 -- **non-backtracking walks on a regular graph and the vertex matrices `A_m`, with no
  axioms at all** (H460, move 9 of `docs/rh_status.md`, "Next").

  Graphs are lists of neighbour lists (`Ram.getRow N v`, as in `PRamanujan`). For a `(q+1)`-regular simple graph
  (`NB.Good N q`: every vertex has `q + 1` neighbours, neighbours are vertices, adjacency is symmetric and has no
  multiple edges):

  * `NB.walkC N m x y`: **the number of non-backtracking walks of length `m` from `x` to `y`**, counted by the
    choices `x = v₀, v₁ ∈ N(v₀), v₂ ∈ N(v₁) ∖ {v₀}, …, v_{i+1} ∈ N(v_i) ∖ {v_{i−1}}` (`NB.nbc` counts continuations
    from the last two vertices; the walks themselves as vertex lists are `NB.walks`, and `NB.walks_count` says the
    count is the number of those lists ending at `y`);
  * `NB.nbA N q m x y : Z`: **the matrices** `A₀ = I`, `A₁ = A`, `A₂ = A·A₁ − (q+1)I`, `A_{m+3} = A·A_{m+2} − q·A_{m+1}`
    (`A·M` is the sum over the neighbour list, i.e. `Σ_j A_{xj} M_{jy}`);
  * **`NB.nbA_walk`**: `(A_m)_{xy} = walkC N m x y` for every `m`, every vertex `x` and every `y`.

  The recursion comes from `NB.rec2` / `NB.rec3`: `Σ_{z∼x} W_{m+1}(z, y) = W_{m+2}(x, y) + (q or q+1)·W_m(x, y)`
  (a walk of length `m+1` from a neighbour `z` either continues non-backtracking from `x`, or starts by stepping back
  to `x`, and those are counted by `q·W_m` — `q + 1` when `m = 0`).

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PRamanujan

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

open Ram (countN getRow)
open TDLean.Factor.Pure (add_left_cancel')

/-! ## Sums over lists -/

/-- `Σ_{z ∈ l} f z`, with multiplicity. -/
def sumL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | z :: l => f z + sumL f l

/-- `l` with every occurrence of `v` removed. -/
def dropV (v : Nat) : List Nat → List Nat
  | [] => []
  | k :: l => match Nat.beq v k with
    | true => dropV v l
    | false => k :: dropV v l

/-- `δ(y, c)`. -/
def dl (y c : Nat) : Nat := match Nat.beq y c with
  | true => 1
  | false => 0

theorem sumL_split (v : Nat) (f : Nat → Nat) : ∀ l : List Nat, sumL f l = sumL f (dropV v l) + countN v l * f v
  | [] => by show 0 = 0 + 0 * f v; nring
  | k :: l => by
    have ih := sumL_split v f l
    show f k + sumL f l = sumL f (match Nat.beq v k with | true => dropV v l | false => k :: dropV v l) +
      ((match Nat.beq v k with | true => 1 | false => 0) + countN v l) * f v
    cases h : Nat.beq v k with
    | true =>
      have e : v = k := Nat.eq_of_beq_eq_true h
      subst e
      show f v + sumL f l = sumL f (dropV v l) + (1 + countN v l) * f v
      rw [ih]; nring
    | false =>
      show f k + sumL f l = (f k + sumL f (dropV v l)) + (0 + countN v l) * f v
      rw [ih]; nring

theorem sumL_congr {f g : Nat → Nat} : ∀ {l : List Nat}, (∀ z, z ∈ l → f z = g z) → sumL f l = sumL g l
  | [], _ => rfl
  | k :: l, h => by
    show f k + sumL f l = g k + sumL g l
    rw [h k (List.Mem.head l), sumL_congr fun z hz => h z (List.Mem.tail k hz)]

theorem sumL_add (f g : Nat → Nat) : ∀ l : List Nat, sumL (fun z => f z + g z) l = sumL f l + sumL g l
  | [] => rfl
  | k :: l => by
    show f k + g k + sumL (fun z => f z + g z) l = (f k + sumL f l) + (g k + sumL g l)
    rw [sumL_add f g l]; nring

theorem sumL_const (c : Nat) : ∀ l : List Nat, sumL (fun _ => c) l = l.length * c
  | [] => by show 0 = 0 * c; nring
  | k :: l => by
    show c + sumL (fun _ => c) l = (l.length + 1) * c
    rw [sumL_const c l]; nring

/-! ## Walk counts -/

/-- Non-backtracking continuations: `m` more steps from the last two vertices `p → c`, ending at `y`. -/
def nbc (N : List (List Nat)) : Nat → Nat → Nat → Nat → Nat
  | 0, _, c, y => dl y c
  | m + 1, p, c, y => sumL (fun z => nbc N m c z y) (dropV p (getRow N c))

/-- **The number of non-backtracking walks of length `m` from `x` to `y`.** -/
def walkC (N : List (List Nat)) : Nat → Nat → Nat → Nat
  | 0, x, y => dl y x
  | m + 1, x, y => sumL (fun z => nbc N m x z y) (getRow N x)

/-- **A simple `(q+1)`-regular graph.** -/
def Good (N : List (List Nat)) (q : Nat) : Prop :=
  ∀ v, v < N.length → (getRow N v).length = q + 1 ∧
    ∀ z, z ∈ getRow N v → z < N.length ∧ countN v (getRow N z) = 1 ∧ countN z (getRow N v) = 1

theorem walk1 (N : List (List Nat)) (x y : Nat) : walkC N 1 x y = countN y (getRow N x) := by
  show sumL (fun z => dl y z) (getRow N x) = countN y (getRow N x)
  generalize getRow N x = l
  induction l with
  | nil => rfl
  | cons k l ih => show dl y k + sumL (fun z => dl y z) l = _ + countN y l; rw [ih]; rfl

/-- Walks that step back: `Σ_{z∼x} nbc 0 z x y = (q+1) δ`. -/
theorem key0 {N : List (List Nat)} {q x : Nat} (hlen : (getRow N x).length = q + 1) (y : Nat) :
    sumL (fun z => nbc N 0 z x y) (getRow N x) = (q + 1) * dl y x := by
  show sumL (fun _ => dl y x) (getRow N x) = _
  rw [sumL_const, hlen]

/-- Walks that step back: `Σ_{z∼x} nbc (k+1) z x y = q · W_{k+1}(x, y)`. -/
theorem key1 {N : List (List Nat)} {q x : Nat} (hlen : (getRow N x).length = q + 1)
    (hc : ∀ z, z ∈ getRow N x → countN z (getRow N x) = 1) (k y : Nat) :
    sumL (fun z => nbc N (k + 1) z x y) (getRow N x) = q * walkC N (k + 1) x y := by
  have hW : ∀ z, z ∈ getRow N x → walkC N (k + 1) x y = nbc N (k + 1) z x y + nbc N k x z y := by
    intro z hz
    show sumL (fun w => nbc N k x w y) (getRow N x) =
      sumL (fun w => nbc N k x w y) (dropV z (getRow N x)) + nbc N k x z y
    rw [sumL_split z (fun w => nbc N k x w y) (getRow N x), hc z hz, Nat.one_mul]
  have e1 : sumL (fun _ => walkC N (k + 1) x y) (getRow N x) =
      sumL (fun z => nbc N (k + 1) z x y) (getRow N x) + walkC N (k + 1) x y := by
    rw [sumL_congr hW, sumL_add]; rfl
  rw [sumL_const, hlen] at e1
  have e2 : walkC N (k + 1) x y + sumL (fun z => nbc N (k + 1) z x y) (getRow N x) =
      walkC N (k + 1) x y + q * walkC N (k + 1) x y := by
    generalize sumL (fun z => nbc N (k + 1) z x y) (getRow N x) = S at e1 ⊢
    generalize walkC N (k + 1) x y = W at e1 ⊢
    have e3 : W + S = (q + 1) * W := by rw [e1]; nring
    exact e3.trans (show (q + 1) * W = W + q * W by nring)
  exact add_left_cancel' e2

/-- `Σ_{z∼x} W_{m+1}(z, y) = W_{m+2}(x, y) + Σ_{z∼x} nbc m z x y`. -/
theorem recR {N : List (List Nat)} {x : Nat} (hc : ∀ z, z ∈ getRow N x → countN x (getRow N z) = 1) (m y : Nat) :
    sumL (fun z => walkC N (m + 1) z y) (getRow N x) =
      walkC N (m + 2) x y + sumL (fun z => nbc N m z x y) (getRow N x) := by
  have h : ∀ z, z ∈ getRow N x → walkC N (m + 1) z y = nbc N (m + 1) x z y + nbc N m z x y := by
    intro z hz
    show sumL (fun w => nbc N m z w y) (getRow N z) =
      sumL (fun w => nbc N m z w y) (dropV x (getRow N z)) + nbc N m z x y
    rw [sumL_split x (fun w => nbc N m z w y) (getRow N z), hc z hz, Nat.one_mul]
  rw [sumL_congr h, sumL_add]; rfl

/-- **`A·A₁ = A₂ + (q+1)I` on walk counts.** -/
theorem rec2 {N : List (List Nat)} {q : Nat} (hG : Good N q) {x : Nat} (hx : x < N.length) (y : Nat) :
    sumL (fun z => walkC N 1 z y) (getRow N x) = walkC N 2 x y + (q + 1) * dl y x := by
  rw [recR (fun z hz => ((hG x hx).2 z hz).2.1) 0 y, key0 (hG x hx).1]

/-- **`A·A_{k+2} = A_{k+3} + q·A_{k+1}` on walk counts.** -/
theorem rec3 {N : List (List Nat)} {q : Nat} (hG : Good N q) {x : Nat} (hx : x < N.length) (k y : Nat) :
    sumL (fun z => walkC N (k + 2) z y) (getRow N x) = walkC N (k + 3) x y + q * walkC N (k + 1) x y := by
  rw [recR (fun z hz => ((hG x hx).2 z hz).2.1) (k + 1) y,
    key1 (hG x hx).1 (fun z hz => ((hG x hx).2 z hz).2.2) k y]

/-! ## The matrices `A_m` -/

/-- `Σ_{z ∈ l} f z` in `Z`. -/
def zsumL (f : Nat → Z) : List Nat → Z
  | [] => 0
  | z :: l => f z + zsumL f l

/-- **The non-backtracking vertex matrices**: `A₀ = I`, `A₁ = A`, `A₂ = A² − (q+1)I`,
  `A_{m+3} = A·A_{m+2} − q·A_{m+1}`. -/
def nbA (N : List (List Nat)) (q : Nat) : Nat → Nat → Nat → Z
  | 0, x, y => Z.ofNat (dl y x)
  | 1, x, y => Z.ofNat (countN y (getRow N x))
  | 2, x, y => zsumL (fun z => nbA N q 1 z y) (getRow N x) - Z.ofNat (q + 1) * Z.ofNat (dl y x)
  | m + 3, x, y => zsumL (fun z => nbA N q (m + 2) z y) (getRow N x) - Z.ofNat q * nbA N q (m + 1) x y

theorem zsumL_ofNat {f : Nat → Z} {g : Nat → Nat} : ∀ {l : List Nat}, (∀ z, z ∈ l → Z.Eqv (f z) (Z.ofNat (g z))) →
    Z.Eqv (zsumL f l) (Z.ofNat (sumL g l))
  | [], _ => Z.eqv_refl _
  | k :: l, h => Z.eqv_trans (Z.add_respects (h k (List.Mem.head l))
      (zsumL_ofNat fun z hz => h z (List.Mem.tail k hz))) (Z.eqv_symm (Z.ofNat_add _ _))

theorem z_cancel {X : Z} {a b c : Nat} (h : Z.Eqv X (Z.ofNat (a + b * c))) :
    Z.Eqv (X - Z.ofNat b * Z.ofNat c) (Z.ofNat a) := by
  have h2 : Z.Eqv X (Z.ofNat a + Z.ofNat b * Z.ofNat c) :=
    Z.eqv_trans h (Z.eqv_trans (Z.ofNat_add _ _) (Z.add_respects (Z.eqv_refl _) (Z.ofNat_mul _ _)))
  refine Z.eqv_trans (Z.sub_respects h2 (Z.eqv_refl _)) ?_
  generalize Z.ofNat a = A; generalize Z.ofNat b = B; generalize Z.ofNat c = C
  zring

theorem nbA_aux {N : List (List Nat)} {q : Nat} (hG : Good N q) : ∀ m,
    (∀ x, x < N.length → ∀ y, Z.Eqv (nbA N q m x y) (Z.ofNat (walkC N m x y))) ∧
    (∀ x, x < N.length → ∀ y, Z.Eqv (nbA N q (m + 1) x y) (Z.ofNat (walkC N (m + 1) x y)))
  | 0 => ⟨fun _ _ _ => Z.eqv_refl _, fun x _ y => by rw [walk1]; exact Z.eqv_refl _⟩
  | 0 + 1 => by
    refine ⟨(nbA_aux hG 0).2, fun x hx y => ?_⟩
    have h1 := (nbA_aux hG 0).2
    show Z.Eqv (zsumL (fun z => nbA N q 1 z y) (getRow N x) - Z.ofNat (q + 1) * Z.ofNat (dl y x)) _
    refine z_cancel ?_
    rw [← rec2 hG hx y]
    exact zsumL_ofNat fun z hz => h1 z ((hG x hx).2 z hz).1 y
  | k + 2 => by
    have ih := nbA_aux hG (k + 1)
    refine ⟨ih.2, fun x hx y => ?_⟩
    show Z.Eqv (zsumL (fun z => nbA N q (k + 2) z y) (getRow N x) - Z.ofNat q * nbA N q (k + 1) x y) _
    have e := Z.sub_respects (Z.eqv_refl (zsumL (fun z => nbA N q (k + 2) z y) (getRow N x)))
      (Z.mul_respects (Z.eqv_refl (Z.ofNat q)) (ih.1 x hx y))
    refine Z.eqv_trans e (z_cancel ?_)
    rw [← rec3 hG hx k y]
    exact zsumL_ofNat fun z hz => ih.2 z ((hG x hx).2 z hz).1 y

/-- **`(A_m)_{xy}` is the number of non-backtracking walks of length `m` from `x` to `y`.** -/
theorem nbA_walk {N : List (List Nat)} {q : Nat} (hG : Good N q) (m : Nat) {x : Nat} (hx : x < N.length) (y : Nat) :
    Z.Eqv (nbA N q m x y) (Z.ofNat (walkC N m x y)) :=
  (nbA_aux hG m).1 x hx y

end NB

end TDLean.PureReal
