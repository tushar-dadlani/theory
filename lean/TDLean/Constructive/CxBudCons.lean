/-
  TDLean.Constructive.CxBudCons -- **W1249: no archimedean positivity on `PWL(a)` with fewer than `4a − 1` linear
  constraints, `a = 1/2, 3/4, …, 4`** (move 20, axis B, item C1′).

  * `Cx.innerC_colR`: `Σ y_a² = ⟨y, y⟩` for integer `y`;
  * **`Cx.cons_of`**: if `Re gwInf(budG k V y) ≤ −δ·Σ y_a²` on the span of the columns `V` (`m` of them, length `k`)
    and `δ ≥ 0`, then for any `c < m` integer linear constraints `ℓ_1, …, ℓ_c` on the coefficient vector (rational
    constraints after clearing denominators) there is an integer `y ≠ 0` whose spline coefficients
    `Σ_a y_a v_a` satisfy all of them and `Re gwInf(budG k V y) ≤ −δ` (the interlacing step: `Cx.int_kernel`, W1248);
  * **`Cx.arch_cons_a<a>`** for the fifteen values of `a` (`m = 4a − 1`, `k = 8a − 1`), from W1244–W1246: **every
    family of fewer than `4a − 1` integer (equivalently rational) linear conditions on `f ∈ PWL(a)` (mesh-`1/4`
    splines) leaves some `f ≠ 0` with `W_∞(f) < 0`**. So an archimedean-only positivity statement on `PWL(a)` needs
    at least `4a − 1` linear constraints (e.g. 15 at `a = 4`); constraints with irrational coefficients are not
    covered here.

  About the archimedean place alone. Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudKer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

theorem innerC_colR : ∀ (y : List Int), R.Eqv (innerC (colR y) (colR y)) (R.ofQ (qi (idot y y)))
  | [] => R.ofQ_eqv (by unfold Q.Eqv; decide)
  | n :: y => by
    show R.Eqv (R.ofQ (qi n) * R.ofQ (qi n) + innerC (colR y) (colR y)) (R.ofQ (qi (n * n + idot y y)))
    refine R.eqv_trans (R.add_respects (R.eqv_symm (ofQ_mul2 _ _)) (innerC_colR y))
      (R.eqv_trans (R.eqv_symm (ofQ_add' _ _)) (R.ofQ_eqv ?_))
    unfold Q.Eqv
    simp only [add_num, add_den, mul_num, mul_den]
    push_cast; iring

theorem colR_len (y : List Int) : (colR y).length = y.length := List.length_map ..

/-- **Interlacing, integer constraints**: negative definiteness on an `m`-dimensional span defeats every family of
    fewer than `m` integer constraints on the coefficient vector. -/
theorem cons_of (k : Nat) (V : List (List Int)) (δ : Q) (hδ : Q.Le 0 δ) (hV : ∀ v ∈ V, v.length = k)
    (hneg : ∀ y : List R, y.length = V.length → R.Le (gwInf (budG k V y)).re (-(R.ofQ δ * innerC y y)))
    (L : List (List Int)) (hL : L.length < V.length) (hr : ∀ r ∈ L, r.length = k) :
    ∃ y : List Int, y.length = V.length ∧ (∀ r ∈ L, idot r (icomb k V y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG k V (colR y))).re (-(R.ofQ δ)) := by
  obtain ⟨y, hyl, hy0, hyp⟩ := int_kernel V.length (L.map (fun r => V.map (idot r)))
    (by rw [List.length_map]; exact hL)
    (fun s hs => by rcases List.mem_map.1 hs with ⟨r, _, rfl⟩; exact List.length_map ..)
  refine ⟨y, hyl, fun r hm => ?_, hyp, ?_⟩
  · rw [idot_icomb k r V y hV]; exact hy0 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · have h := hneg (colR y) (by rw [colR_len]; exact hyl)
    have hp1 : (1 : Int) ≤ idot y y := by have := Int.add_one_le_of_lt hyp; rwa [Int.zero_add] at this
    have hq1 : Q.Le 1 (qi (idot y y)) := by
      show (1 : Int) * 1 ≤ idot y y * 1
      rw [Int.mul_one, Int.mul_one]; exact hp1
    have h1 : R.Le (R.ofQ 1) (innerC (colR y) (colR y)) :=
      R.le_trans (R.ofQ_le hq1) (R.le_of_eqv (R.eqv_symm (innerC_colR y)))
    refine R.le_trans h (R.neg_le_neg (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le hδ) h1)))
    exact RE.eqv [R.ofQ δ] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc

/-- **`a = 1/2`**: fewer than `1` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(1/2)` (`3` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud3`. -/
theorem arch_cons_a1_2 (L : List (List Int)) (hL : L.length < 1) (hr : ∀ r ∈ L, r.length = 3) :
    ∃ y : List Int, y.length = 1 ∧ (∀ r ∈ L, idot r (icomb 3 buV3 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 3 buV3 (colR y))).re (-(R.ofQ bud3)) :=
  cons_of 3 buV3 bud3 (by decide) (by decide) arch_negdim_a1_2 L hL hr

/-- **`a = 3/4`**: fewer than `2` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(3/4)` (`5` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud5`. -/
theorem arch_cons_a3_4 (L : List (List Int)) (hL : L.length < 2) (hr : ∀ r ∈ L, r.length = 5) :
    ∃ y : List Int, y.length = 2 ∧ (∀ r ∈ L, idot r (icomb 5 buV5 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 5 buV5 (colR y))).re (-(R.ofQ bud5)) :=
  cons_of 5 buV5 bud5 (by decide) (by decide) arch_negdim_a3_4 L hL hr

/-- **`a = 1`**: fewer than `3` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(1)` (`7` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud7`. -/
theorem arch_cons_a1 (L : List (List Int)) (hL : L.length < 3) (hr : ∀ r ∈ L, r.length = 7) :
    ∃ y : List Int, y.length = 3 ∧ (∀ r ∈ L, idot r (icomb 7 buV7 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 7 buV7 (colR y))).re (-(R.ofQ bud7)) :=
  cons_of 7 buV7 bud7 (by decide) (by decide) arch_negdim_a1 L hL hr

/-- **`a = 5/4`**: fewer than `4` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(5/4)` (`9` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud9`. -/
theorem arch_cons_a5_4 (L : List (List Int)) (hL : L.length < 4) (hr : ∀ r ∈ L, r.length = 9) :
    ∃ y : List Int, y.length = 4 ∧ (∀ r ∈ L, idot r (icomb 9 buV9 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 9 buV9 (colR y))).re (-(R.ofQ bud9)) :=
  cons_of 9 buV9 bud9 (by decide) (by decide) arch_negdim_a5_4 L hL hr

/-- **`a = 3/2`**: fewer than `5` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(3/2)` (`11` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud11`. -/
theorem arch_cons_a3_2 (L : List (List Int)) (hL : L.length < 5) (hr : ∀ r ∈ L, r.length = 11) :
    ∃ y : List Int, y.length = 5 ∧ (∀ r ∈ L, idot r (icomb 11 buV11 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 11 buV11 (colR y))).re (-(R.ofQ bud11)) :=
  cons_of 11 buV11 bud11 (by decide) (by decide) arch_negdim_a3_2 L hL hr

/-- **`a = 7/4`**: fewer than `6` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(7/4)` (`13` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud13`. -/
theorem arch_cons_a7_4 (L : List (List Int)) (hL : L.length < 6) (hr : ∀ r ∈ L, r.length = 13) :
    ∃ y : List Int, y.length = 6 ∧ (∀ r ∈ L, idot r (icomb 13 buV13 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 13 buV13 (colR y))).re (-(R.ofQ bud13)) :=
  cons_of 13 buV13 bud13 (by decide) (by decide) arch_negdim_a7_4 L hL hr

/-- **`a = 2`**: fewer than `7` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(2)` (`15` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud15`. -/
theorem arch_cons_a2 (L : List (List Int)) (hL : L.length < 7) (hr : ∀ r ∈ L, r.length = 15) :
    ∃ y : List Int, y.length = 7 ∧ (∀ r ∈ L, idot r (icomb 15 buV15 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 15 buV15 (colR y))).re (-(R.ofQ bud15)) :=
  cons_of 15 buV15 bud15 (by decide) (by decide) arch_negdim_a2 L hL hr

/-- **`a = 9/4`**: fewer than `8` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(9/4)` (`17` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud17`. -/
theorem arch_cons_a9_4 (L : List (List Int)) (hL : L.length < 8) (hr : ∀ r ∈ L, r.length = 17) :
    ∃ y : List Int, y.length = 8 ∧ (∀ r ∈ L, idot r (icomb 17 buV17 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 17 buV17 (colR y))).re (-(R.ofQ bud17)) :=
  cons_of 17 buV17 bud17 (by decide) (by decide) arch_negdim_a9_4 L hL hr

/-- **`a = 5/2`**: fewer than `9` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(5/2)` (`19` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud19`. -/
theorem arch_cons_a5_2 (L : List (List Int)) (hL : L.length < 9) (hr : ∀ r ∈ L, r.length = 19) :
    ∃ y : List Int, y.length = 9 ∧ (∀ r ∈ L, idot r (icomb 19 buV19 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 19 buV19 (colR y))).re (-(R.ofQ bud19)) :=
  cons_of 19 buV19 bud19 (by decide) (by decide) arch_negdim_a5_2 L hL hr

/-- **`a = 11/4`**: fewer than `10` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(11/4)` (`21` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud21`. -/
theorem arch_cons_a11_4 (L : List (List Int)) (hL : L.length < 10) (hr : ∀ r ∈ L, r.length = 21) :
    ∃ y : List Int, y.length = 10 ∧ (∀ r ∈ L, idot r (icomb 21 buV21 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 21 buV21 (colR y))).re (-(R.ofQ bud21)) :=
  cons_of 21 buV21 bud21 (by decide) (by decide) arch_negdim_a11_4 L hL hr

/-- **`a = 3`**: fewer than `11` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(3)` (`23` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud23`. -/
theorem arch_cons_a3 (L : List (List Int)) (hL : L.length < 11) (hr : ∀ r ∈ L, r.length = 23) :
    ∃ y : List Int, y.length = 11 ∧ (∀ r ∈ L, idot r (icomb 23 buV23 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 23 buV23 (colR y))).re (-(R.ofQ bud23)) :=
  cons_of 23 buV23 bud23 (by decide) (by decide) arch_negdim_a3 L hL hr

/-- **`a = 13/4`**: fewer than `12` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(13/4)` (`25` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud25`. -/
theorem arch_cons_a13_4 (L : List (List Int)) (hL : L.length < 12) (hr : ∀ r ∈ L, r.length = 25) :
    ∃ y : List Int, y.length = 12 ∧ (∀ r ∈ L, idot r (icomb 25 buV25 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 25 buV25 (colR y))).re (-(R.ofQ bud25)) :=
  cons_of 25 buV25 bud25 (by decide) (by decide) arch_negdim_a13_4 L hL hr

/-- **`a = 7/2`**: fewer than `13` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(7/2)` (`27` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud27`. -/
theorem arch_cons_a7_2 (L : List (List Int)) (hL : L.length < 13) (hr : ∀ r ∈ L, r.length = 27) :
    ∃ y : List Int, y.length = 13 ∧ (∀ r ∈ L, idot r (icomb 27 buV27 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 27 buV27 (colR y))).re (-(R.ofQ bud27)) :=
  cons_of 27 buV27 bud27 (by decide) (by decide) arch_negdim_a7_2 L hL hr

/-- **`a = 15/4`**: fewer than `14` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(15/4)` (`29` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud29`. -/
theorem arch_cons_a15_4 (L : List (List Int)) (hL : L.length < 14) (hr : ∀ r ∈ L, r.length = 29) :
    ∃ y : List Int, y.length = 14 ∧ (∀ r ∈ L, idot r (icomb 29 buV29 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 29 buV29 (colR y))).re (-(R.ofQ bud29)) :=
  cons_of 29 buV29 bud29 (by decide) (by decide) arch_negdim_a15_4 L hL hr

/-- **`a = 4`**: fewer than `15` integer linear conditions on the coefficients of
    `f = Σ_j c_j·hat(4(x − j/4)) ∈ PWL(4)` (`31` hats) never force `W_∞(f) ≥ 0`: some nonzero `f` satisfying them has
    `Re gwInf(f ∗ f̃) ≤ −δ`, `δ = bud31`. -/
theorem arch_cons_a4 (L : List (List Int)) (hL : L.length < 15) (hr : ∀ r ∈ L, r.length = 31) :
    ∃ y : List Int, y.length = 15 ∧ (∀ r ∈ L, idot r (icomb 31 buV31 y) = 0) ∧ 0 < idot y y ∧
      R.Le (gwInf (budG 31 buV31 (colR y))).re (-(R.ofQ bud31)) :=
  cons_of 31 buV31 bud31 (by decide) (by decide) arch_negdim_a4 L hL hr

end Cx

end TDLean.Constructive
