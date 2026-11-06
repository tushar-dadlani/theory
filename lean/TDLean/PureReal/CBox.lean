/-
  TDLean.PureReal.CBox -- **H26: clamping into a box, and holomorphic functions on a set made total, with no axioms at
  all** (the box part of `TDLean.Constructive.CxClamp`; the clamps of reals are in `Clamp`).

  * `C.clampSq x₀ y₀ w s` clamps both coordinates into the box of half-width `w` around the rational point `(x₀, y₀)`
    (`C.Box`); it respects equality (`C.clampSq_respects`), lands in the box (`C.clampSq_box`) and fixes the box
    (`C.clampSq_eqv`).
  * **`C.tot_hasDeriv`**: a function `F z hz` with a complex derivative on a set `E` containing the box gives the total
    function `s ↦ F(clamp s)`, with the derivative `F'(clamp s)` on the disk `n1 (s − z₀) ≤ 4/(m+1)` inside the box.

  Guards: `TDLean/Audit/PureRealWave64.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHoloDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The rational point `(x₀, y₀)`. -/
abbrev ctr (x0 y0 : Q) : C := ⟨R.ofQ x0, R.ofQ y0⟩

/-- The box of half-width `w` around `(x₀, y₀)`. -/
abbrev Box (x0 y0 w : Q) (s : C) : Prop :=
  R.Le (R.abs (s.re + -R.ofQ x0)) (R.ofQ w) ∧ R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ w)

/-- Clamp both coordinates into the box. -/
def clampSq (x0 y0 w : Q) (s : C) : C := ⟨R.clampQ (x0 + -w) (x0 + w) s.re, R.clampQ (y0 + -w) (y0 + w) s.im⟩

theorem clampSq_respects (x0 y0 w : Q) {s s' : C} (h : Eqv s s') : Eqv (clampSq x0 y0 w s) (clampSq x0 y0 w s') :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem q_lohi (c w : Q) (hw : Q.Le 0 w) : Q.Le (c + -w) (c + w) := by
  have h0 : Q.Le (-w) 0 := Q.le_of_eqv_of_le (show Q.Eqv (0 + -w) (-w) by generalize w = x; pring)
    (Q.le_of_le_of_eqv (Q.add_le_add hw (Q.le_refl (-w))) (Q.add_neg_self w))
  exact Q.add_le_add (Q.le_refl c) (Q.le_trans h0 hw)

theorem box_coord {c w : Q} (hw : Q.Le 0 w) (x : R) : R.Le (R.abs (R.clampQ (c + -w) (c + w) x + -R.ofQ c)) (R.ofQ w) := by
  have hlo := R.clampQ_lo (c + -w) (c + w) x
  have hhi := R.clampQ_hi (q_lohi c w hw) x
  generalize R.clampQ (c + -w) (c + w) x = y at hlo hhi
  refine R.abs_le_of_two ?_ ?_
  · exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-w)) (e2 := .add (.const (c + -w)) (.neg (.const c))) fun _ => by
      show Q.Eqv (-w) (c + -w + -c)
      generalize c = a; generalize w = b; pring) (R.add_le_add hlo (R.le_refl _))
  · exact R.le_of_le_of_eqv (R.add_le_add hhi (R.le_refl _)) (RE.eqv [] (e1 := .add (.const (c + w)) (.neg (.const c)))
      (e2 := .const w) fun _ => by
        show Q.Eqv (c + w + -c) w
        generalize c = a; generalize w = b; pring)

theorem clampSq_box {x0 y0 w : Q} (hw : Q.Le 0 w) (s : C) : Box x0 y0 w (clampSq x0 y0 w s) :=
  ⟨box_coord hw s.re, box_coord hw s.im⟩

theorem coord_in {c w : Q} {x : R} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ w)) :
    R.Le (R.ofQ (c + -w)) x ∧ R.Le x (R.ofQ (c + w)) := by
  have h1 := R.le_trans (R.le_abs_self' _) h
  have h2 := R.le_trans (R.le_of_le_of_eqv (R.le_abs_self' _) (R.abs_neg_eqv _)) h
  refine ⟨?_, ?_⟩
  · refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (c + -w)) (e2 := .add (.const c) (.neg (.const w))) fun _ => Q.eqv_refl' _)
      (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ c)) (R.neg_le_neg h2)) (RE.eqv [x]
        (e1 := .add (.const c) (.neg (.neg (.add (.var 0) (.neg (.const c)))))) (e2 := .var 0) fun v => by
          show Q.Eqv (c + -(-(v 0 + -c))) (v 0)
          generalize v 0 = a; generalize c = b; pring))
  · exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const c))) (.const c)) fun v => by
        show Q.Eqv (v 0) (v 0 + -c + c)
        generalize v 0 = a; generalize c = b; pring)
      (R.le_of_le_of_eqv (R.add_le_add h1 (R.le_refl (R.ofQ c))) (RE.eqv [] (e1 := .add (.const w) (.const c)) (e2 := .const (c + w))
        fun _ => show Q.Eqv (w + c) (c + w) by generalize c = a; generalize w = b; pring))

theorem clampSq_eqv {x0 y0 w : Q} {s : C} (h : Box x0 y0 w s) : Eqv (clampSq x0 y0 w s) s :=
  ⟨R.clampQ_eqv (coord_in h.1).1 (coord_in h.1).2, R.clampQ_eqv (coord_in h.2).1 (coord_in h.2).2⟩

/-- The disk `n1 (s − z₀) ≤ 4ρ` sits in the box of half-width `w ≥ 4ρ`. -/
theorem DB_box {x0 y0 w : Q} {m : Nat} (hw : Q.Le (qn 4 * rho m) w) {s : C} (hs : DB (ctr x0 y0) m s) : Box x0 y0 w s :=
  ⟨R.le_trans (re_le_n1 (s + -ctr x0 y0)) (R.le_trans hs (R.ofQ_le hw)),
    R.le_trans (im_le_n1 (s + -ctr x0 y0)) (R.le_trans hs (R.ofQ_le hw))⟩

/-- **A holomorphic function on a set, made total**: on the disk inside the box, the clamped function has the clamped
derivative, with the same modulus. -/
theorem tot_hasDeriv {E : C → Prop} (hEe : ∀ {a b : C}, Eqv a b → E a → E b)
    {F F' : (z : C) → E z → C} {ω : Nat → Nat} (hF : HasDerivOnD E F F' ω)
    (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb))
    {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → E s) {m : Nat} (hDB : Q.Le (qn 4 * rho m) w) :
    HasDerivOnD (DB (ctr x0 y0) m) (fun s _ => F (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s)))
      (fun s _ => F' (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s))) ω := by
  intro k s h hs hsh hh
  have hc := clampSq_eqv (DB_box hDB hs)
  have hc' := clampSq_eqv (DB_box hDB hsh)
  have hch : Eqv (clampSq x0 y0 w s + h) (clampSq x0 y0 w (s + h)) := eqv_trans (add_respects hc (eqv_refl _)) (eqv_symm hc')
  have mem : E (clampSq x0 y0 w s + h) := hEe (eqv_symm hch) (hbox _ (clampSq_box hw _))
  have rem := hF k (clampSq x0 y0 w s) h (hbox _ (clampSq_box hw s)) mem hh
  exact R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hFe _ _ _ _ (eqv_symm hch)) (eqv_refl _)) (eqv_refl _))) rem

theorem tot_respects {E : C → Prop} {F : (z : C) → E z → C} (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb))
    {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → E s) {a b : C} (h : Eqv a b) :
    Eqv (F (clampSq x0 y0 w a) (hbox _ (clampSq_box hw a))) (F (clampSq x0 y0 w b) (hbox _ (clampSq_box hw b))) :=
  hFe _ _ _ _ (clampSq_respects x0 y0 w h)

end C

end TDLean.PureReal
