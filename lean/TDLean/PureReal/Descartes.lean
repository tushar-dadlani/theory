/-
  TDLean.PureReal.Descartes -- **SV4: Descartes' rule of signs for rational polynomials, with no axioms.**

  A polynomial is a list of rational coefficients, highest degree first. Multiplying by `X − r` with `r > 0`
  is a list operation (`Q.mulLin`), and the rule of signs is a statement about two lists.

  * `Q.sgn_sbtw`: **the strict arithmetic fact**. If `c = x + q·a` with `q > 0`, the sign of `c` is strictly
    between the signs of `a` and `x` (`SV.SBtw`).
  * `Q.cl_mulLin`: the coefficients `a` of `p` are closed running values of the coefficients `c` of
    `(X − r)·p`: `aₖ = cₖ + r·aₖ₊₁` (Horner's scheme), and the value after the last coefficient is zero.
  * **Descartes' rule, one root** (`Q.descartes`): if `p ≠ 0` and `r > 0`, then
    `V ((X − r)·p) = V p + 1 + 2k` for some `k`: a positive root costs an odd number of sign changes.
  * **Descartes' rule** (`Q.descartes_roots`, `Q.roots_le_V`): for `p = (X − r₁)⋯(X − rₘ)·q` with all
    `rᵢ > 0` and `q ≠ 0`, `V p = V q + m + 2k`; in particular `m ≤ V p`. A polynomial has at most as many
    positive roots, counted with multiplicity, as its coefficients have sign changes, and the difference
    from `V q + m` is even.

  The roots here are rational and are given as a factorisation; no root is found or approximated. This is
  the classical rule restricted to data that can be checked by computing with rationals.

  Scope: statements about finite lists of rationals. Nothing here concerns `ζ`.
-/
import TDLean.PureReal.SignVarQ
import TDLean.PureReal.SignClosed

namespace TDLean.PureReal

namespace Q

open SV

/-! ### Strict signs -/

theorem num_pos_of_pos {a : Q} (h : Lt 0 a) : Z.Lt 0 a.num := Z.lt_respects (by pring) (by pring) h

theorem pos_of_num_pos {a : Q} (h : Z.Lt 0 a.num) : Lt 0 a := Z.lt_respects (by pring) (by pring) h

theorem mul_pos {a b : Q} (ha : Lt 0 a) (hb : Lt 0 b) : Lt 0 (a * b) :=
  pos_of_num_pos (Z.mul_pos (num_pos_of_pos ha) (num_pos_of_pos hb))

theorem lt_of_lt_of_eqv {a b c : Q} (h : Lt a b) (e : Eqv b c) : Lt a c :=
  lt_of_lt_of_le h (le_of_le_of_eqv (le_refl b) e)

theorem lt_of_eqv_of_lt {a b c : Q} (e : Eqv a b) (h : Lt b c) : Lt a c :=
  lt_of_le_of_lt (le_of_le_of_eqv (le_refl a) e) h

theorem neg_pos_of_lt {a : Q} (h : Lt a 0) : Lt 0 (-a) :=
  lt_of_eqv_of_lt (eqv_symm' (add_neg_self a))
    (lt_of_lt_of_eqv (add_lt_add_of_lt_of_le h (le_refl (-a))) (zero_add (-a)))

theorem lt_of_neg_pos {a : Q} (h : Lt 0 (-a)) : Lt a 0 :=
  lt_of_eqv_of_lt (eqv_symm' (zero_add a))
    (lt_of_lt_of_eqv (add_lt_add_of_lt_of_le h (le_refl a)) (by pring))

theorem sgn_pos {a : Q} (h : Lt 0 a) : (sgn a).IsPos := by
  unfold sgn
  cases decLt 0 a with
  | isTrue _ => exact True.intro
  | isFalse h' => exact absurd h h'

theorem pos_of_sgn {a : Q} : (sgn a).IsPos → Lt 0 a := by
  unfold sgn
  cases decLt 0 a with
  | isTrue h => intro _; exact h
  | isFalse _ =>
    cases decLt a 0 with
    | isTrue _ => intro h; exact h.elim
    | isFalse _ => intro h; exact h.elim

theorem sgn_neg {a : Q} (h : Lt a 0) : (sgn a).IsNeg := by
  unfold sgn
  cases decLt 0 a with
  | isTrue h' => exact absurd h' (not_lt_of_le (le_of_lt h))
  | isFalse _ =>
    cases decLt a 0 with
    | isTrue _ => exact True.intro
    | isFalse h' => exact absurd h h'

theorem neg_of_sgn {a : Q} : (sgn a).IsNeg → Lt a 0 := by
  unfold sgn
  cases decLt 0 a with
  | isTrue _ => intro h; exact h.elim
  | isFalse _ =>
    cases decLt a 0 with
    | isTrue h => intro _; exact h
    | isFalse _ => intro h; exact h.elim

theorem sgn_zero : sgn (0 : Q) = .zero := by
  unfold sgn
  cases decLt (0 : Q) 0 with
  | isTrue h => exact absurd h (lt_irrefl 0)
  | isFalse _ => rfl

theorem pos_combo {a x q : Q} (hq : Lt 0 q) (ha : Lt 0 a) (hx : Le 0 x) : Lt 0 (x + q * a) :=
  lt_of_eqv_of_lt (show Eqv 0 (0 + 0) by pring)
    (lt_of_lt_of_eqv (add_lt_add_of_lt_of_le (mul_pos hq ha) hx) (add_comm _ _))

theorem pos_combo' {a x q : Q} (hq : Lt 0 q) (ha : Le 0 a) (hx : Lt 0 x) : Lt 0 (x + q * a) :=
  lt_of_eqv_of_lt (show Eqv 0 (0 + 0) by pring)
    (add_lt_add_of_lt_of_le hx (mul_nonneg (le_of_lt hq) ha))

/-- **The strict arithmetic fact**: `x + q·a` with `q > 0` has a sign strictly between those of `a`, `x`. -/
theorem sgn_sbtw {a x c q : Q} (hq : Lt 0 q) (h : Eqv c (x + q * a)) : SBtw (sgn a) (sgn x) (sgn c) := by
  have hn : Eqv (-c) (-x + q * -a) := eqv_trans' (neg_respects h) (by pring)
  refine ⟨sgn_btw (le_of_lt hq) one_nonneg (eqv_trans' h (by pring)), ?_, ?_, ?_, ?_⟩
  · exact fun ha hx => sgn_pos (lt_of_lt_of_eqv (pos_combo hq (pos_of_sgn ha) (nn_of_sgn hx)) (eqv_symm' h))
  · exact fun ha hx => sgn_pos (lt_of_lt_of_eqv (pos_combo' hq (nn_of_sgn ha) (pos_of_sgn hx)) (eqv_symm' h))
  · exact fun ha hx => sgn_neg (lt_of_neg_pos (lt_of_lt_of_eqv
      (pos_combo hq (neg_pos_of_lt (neg_of_sgn ha)) (neg_nonneg_of_le (np_of_sgn hx))) (eqv_symm' hn)))
  · exact fun ha hx => sgn_neg (lt_of_neg_pos (lt_of_lt_of_eqv
      (pos_combo' hq (neg_nonneg_of_le (np_of_sgn ha)) (neg_pos_of_lt (neg_of_sgn hx))) (eqv_symm' hn)))

/-! ### Multiplication by `X − r` -/

/-- The coefficients of `(X − r)·p`, highest degree first; `prev` is the coefficient before the head. -/
def mulLin (r : Q) : Q → List Q → List Q
  | prev, [] => [-(r * prev)]
  | prev, a :: l => (a - r * prev) :: mulLin r a l

/-- The coefficients of `(X − r₁)⋯(X − rₘ)·p`. -/
def mulLins : List Q → List Q → List Q
  | [], l => l
  | r :: rs, l => mulLin r 0 (mulLins rs l)

/-- All entries positive. -/
def AllPos : List Q → Prop
  | [] => True
  | r :: rs => Lt 0 r ∧ AllPos rs

/-- **Horner's scheme as a closed run**: the coefficients of `p` are running values of the coefficients of
`(X − r)·p`, and they return to zero. -/
theorem cl_mulLin {r : Q} (hr : Lt 0 r) (l : List Q) :
    ∀ prev, Cl (sgn prev) (signs (mulLin r prev l)) (signs l) := by
  induction l with
  | nil =>
    intro prev
    have h : SBtw (sgn prev) (sgn (-(r * prev))) (sgn 0) := sgn_sbtw hr (by pring)
    exact Cl.last (sgn_zero ▸ h)
  | cons a l ih =>
    intro prev
    exact Cl.cons (sgn_sbtw hr (by pring)) (ih a)

/-- **Descartes' rule of signs, one root**: for `p ≠ 0` and `r > 0`, the coefficients of `(X − r)·p` have
an odd number of sign changes more than those of `p`. -/
theorem descartes {r : Q} (hr : Lt 0 r) (l : List Q) (hz : Nz (signs l)) :
    ∃ k, V (signs (mulLin r 0 l)) = V (signs l) + 1 + (k + k) :=
  cl_descartes (sgn_zero ▸ cl_mulLin hr l 0) hz

theorem nz_mulLin {r : Q} (hr : Lt 0 r) (l : List Q) (hz : Nz (signs l)) : Nz (signs (mulLin r 0 l)) := by
  cases descartes hr l hz with
  | intro k hk =>
    refine nz_of_V _ ?_
    rw [hk]
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)

/-- **Descartes' rule of signs**: for `p = (X − r₁)⋯(X − rₘ)·q` with every `rᵢ > 0` and `q ≠ 0`,
`V p = V q + m + 2k`. -/
theorem descartes_roots (l : List Q) (hz : Nz (signs l)) : ∀ rs : List Q, AllPos rs →
    Nz (signs (mulLins rs l)) ∧ ∃ k, V (signs (mulLins rs l)) = V (signs l) + rs.length + (k + k) := by
  intro rs
  induction rs with
  | nil => intro _; exact ⟨hz, 0, rfl⟩
  | cons r rs ih =>
    intro hp
    cases ih hp.2 with
    | intro hnz hk =>
      cases hk with
      | intro k hk =>
        refine ⟨nz_mulLin hp.1 _ hnz, ?_⟩
        cases descartes hp.1 (mulLins rs l) hnz with
        | intro k' hk' =>
          refine ⟨k + k', ?_⟩
          show V (signs (mulLin r 0 (mulLins rs l))) = V (signs l) + (rs.length + 1) + (k + k' + (k + k'))
          rw [hk', hk]
          nring

/-- **At most as many positive roots as sign changes**: `m ≤ V ((X − r₁)⋯(X − rₘ)·q)`. -/
theorem roots_le_V (l : List Q) (hz : Nz (signs l)) (rs : List Q) (hp : AllPos rs) :
    rs.length ≤ V (signs (mulLins rs l)) := by
  cases (descartes_roots l hz rs hp).2 with
  | intro k hk =>
    rw [hk]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

/-- An instance, computed: `(X − 1)(X − 2)(X − 3) = X³ − 6X² + 11X − 6` has three sign changes. -/
theorem cubic_example : V (signs (mulLins [ofZ 1, ofZ 2, ofZ 3] [ofZ 1])) = 3 := rfl

end Q

end TDLean.PureReal
