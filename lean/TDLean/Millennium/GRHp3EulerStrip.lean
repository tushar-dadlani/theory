/-
  TDLean.Millennium.GRHp3EulerStrip -- **GRH for `L(E_3, s)`, `E_3 : y² = x³ − 9x`, up to height 7.3 with no
  restriction on `Re w`** (choice-free).

  `E3_grh_uptoG` (`GRHp3BCountG`) and `E3_nozero_lowG` (`GRHp3ACountG`) count the zeros of `Λ(E_3, w)` in the box
  `1/4 ≤ Re w ≤ 7/4`. Outside the box there are none:
  * **`LamE3_ne_right`**: `Λ(E_3, w) ≠ 0` for `Re w ≥ 7/4` (`LamWp_ne_right` at `t = 2`, `j = 15`:
    `3/2 + 1/8 + 2/16 = 7/4`; the Euler product);
  * **`LamE3_ne_left`**: `Λ(E_3, w) ≠ 0` for `Re w ≤ 1/4` (the functional equation);
  * **`E3_grh_strip_uptoG`**: every zero of `Λ(E_3, w)` with `|Im w| ≤ 7.3`, any `Re w`, has `Re w = 1`;
  * **`E3_nozero_low_stripG`**: `Λ(E_3, w)` has no zero with `|Im w| ≤ 1`, any `Re w`.

  The case split on `Re w` is `R.le_cases` (a sign split for a closed `≤` goal), so no decidability of real order is
  used.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3EulerNZ
import TDLean.Millennium.GRHp3BCountG
import TDLean.Millennium.GRHp3ACountG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

theorem isPrime3E : IsPrime 3 := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  have h0 : d ≠ 0 := fun h0 => by subst h0; exact absurd (Nat.eq_zero_of_zero_dvd hd) (by decide)
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact Or.inr rfl⟩

/-- **`Λ(E_3, w) ≠ 0` for `Re w ≥ 7/4`**: no zero of the completed `L`-function of `y² = x³ − 9x` there. -/
theorem LamE3_ne_right {w : Cx} (h : R.Le (R.ofQ ⟨7, 4, by decide⟩) w.re)
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : False :=
  LamWp_ne_right (t := 2) (j := 15) isPrime3E (Nat.le_refl 3)
    (R.le_trans (R.ofQ_le (by unfold kL CF.hq; decide)) h) h0

/-- **`Λ(E_3, w) ≠ 0` for `Re w ≤ 1/4`**, by the functional equation. -/
theorem LamE3_ne_left {w : Cx} (h : R.Le w.re (R.ofQ ⟨1, 4, by decide⟩))
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : False :=
  LamWp_ne_left (t := 2) (j := 15) isPrime3E (Nat.le_refl 3)
    (R.le_trans h (R.ofQ_le (by unfold kL CF.hq; decide))) h0

theorem le_of_sub_nonposQ {x : R} {c : Q} (h : R.Le (x + -R.ofQ c) (R.ofQ 0)) : R.Le x (R.ofQ c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const c))) (.const c))
    fun v => by qrv)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.const c)) (e2 := .const c) fun v => by qrv)))

theorem le_of_sub_nonnegQ {x : R} {c : Q} (h : R.Le (R.ofQ 0) (x + -R.ofQ c)) : R.Le (R.ofQ c) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const c) (e2 := .add (.const 0) (.const c)) fun v => by qrv))
    (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [x]
      (e1 := .add (.add (.var 0) (.neg (.const c))) (.const c)) (e2 := .var 0) fun v => by qrv)))

/-- **Reduction to the box**: a closed inequality that holds at every zero in `1/4 ≤ Re w ≤ 7/4` holds at every
  zero of `Λ(E_3, ·)`. -/
theorem E3_box_reduce {w : Cx} (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0)))
    {a b : R} (H : R.Le (R.ofQ ⟨1, 4, by decide⟩) w.re → R.Le w.re (R.ofQ ⟨7, 4, by decide⟩) → R.Le a b) :
    R.Le a b :=
  R.le_cases (w.re + -R.ofQ ⟨7, 4, by decide⟩)
    (fun h1 => R.le_cases (w.re + -R.ofQ ⟨1, 4, by decide⟩)
      (fun h2 => (LamE3_ne_left (le_of_sub_nonposQ h2) h0).elim)
      (fun h2 => H (le_of_sub_nonnegQ h2) (le_of_sub_nonposQ h1)))
    (fun h1 => (LamE3_ne_right (le_of_sub_nonnegQ h1) h0).elim)

/-- **GRH for `E_3 : y² = x³ − 9x` up to height 7.3, in the whole plane**: every zero of `Λ(E_3, w)` with
  `|Im w| ≤ 73/10` has `Re w = 1`. `Λ(E_3, ·)` is the completed `L`-function of `L_Wp_cf` (`w = s`, functional
  equation `w ↦ 2 − w`). This removes the box restriction `1/4 ≤ Re w ≤ 7/4` of `E3_grh_uptoG`. -/
theorem E3_grh_strip_uptoG {w : Cx}
    (h3 : R.Le (R.ofQ (-⟨73, 10, by decide⟩)) w.im) (h4 : R.Le w.im (R.ofQ ⟨73, 10, by decide⟩))
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ 1) :=
  R.le_antisymm
    (E3_box_reduce h0 fun h1 h2 => R.le_of_eqv (E3_grh_uptoG h1 h2 h3 h4 h0))
    (E3_box_reduce h0 fun h1 h2 => R.le_of_eqv (R.eqv_symm (E3_grh_uptoG h1 h2 h3 h4 h0)))

/-- **GRH for `E_3`, first rung, in the whole plane**: `Λ(E_3, w)` has no zero with `|Im w| ≤ 1`. -/
theorem E3_nozero_low_stripG {w : Cx} (h3 : R.Le (R.ofQ (-1)) w.im) (h4 : R.Le w.im (R.ofQ 1))
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : False := by
  have h : R.Le (R.ofQ 1) (R.ofQ 0) := E3_box_reduce h0 fun h1 h2 => (E3_nozero_lowG h1 h2 h3 h4 h0).elim
  have c := R.ofQ_le_reflect h
  exact absurd c (by decide)

end TDLean.Millennium.BSD.MCx
