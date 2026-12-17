/-
  TDLean.Constructive.CxClamp -- clamping into a box, and **holomorphic functions on a set made
  total**.

  * `R.clampHi q y = min(y, q)` pointwise, with `R.clampHi_eqv` (no change on `y ≤ q`), and
    `R.clampQ a b = max(min(·, b), a)`: in `[a, b]`, and equal to the input there.
  * `Cx.clampSq x₀ y₀ w` clamps both coordinates into the box of half-width `w` around the
    rational point `(x₀, y₀)` (`Cx.Box`); it respects equality and fixes the box.
  * **`Cx.tot_hasDeriv`**: a function `F z hz` with a complex derivative on a set `E` containing the
    box gives the total function `s ↦ F(clamp s)`, with the derivative `F'(clamp s)` on the disk
    `‖s − z₀‖ ≤ 4/(m+1)` inside the box — the form `Cx.cauchy_formula` and `Cx.holo_deriv` use.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoloDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Clamps of reals -/

/-- `min(y, q)`, pointwise: still a real. -/
def R.clampHi (q : Q) (y : R) : R :=
  ⟨fun n => Q.min (y.seq n) q, fun m n => Q.le_trans (Q.abs_min_sub_le _ _ _) (y.reg m n)⟩

theorem R.clampHi_eqv {q : Q} {y : R} (h : R.Le y (R.ofQ q)) :
    R.Eqv (R.clampHi q y) y := fun n => by
  change Q.Le (Q.abs (Q.min (y.seq n) q - y.seq n)) (invSucc n + invSucc n)
  have hn : Q.Le (y.seq n) (q + (invSucc n + invSucc n)) := h n
  refine abs_sub_le_of (Q.le_trans (Q.min_le_left _ _) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))) ?_
  unfold Q.min; split
  · exact Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))
  · exact hn

theorem R.clampHi_respects (q : Q) {x y : R} (h : R.Eqv x y) :
    R.Eqv (R.clampHi q x) (R.clampHi q y) :=
  fun n => Q.le_trans (Q.abs_min_sub_le _ _ _) (h n)

/-- **`max(min(x, b), a)`**. -/
def R.clampQ (a b : Q) (x : R) : R := R.clampLo a (R.clampHi b x)

theorem R.clampQ_lo (a b : Q) (x : R) : R.Le (R.ofQ a) (R.clampQ a b x) := fun n =>
  Q.le_trans (Q.le_max_right _ _) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.clampQ_hi {a b : Q} (hab : Q.Le a b) (x : R) :
    R.Le (R.clampQ a b x) (R.ofQ b) := fun n => by
  change Q.Le (Q.max (Q.min (x.seq (n)) b) a) (b + (invSucc n + invSucc n))
  refine Q.le_trans ?_ (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))
  unfold Q.max; split
  · exact hab
  · exact Q.min_le_right _ _

theorem R.clampQ_eqv {a b : Q} {x : R} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) :
    R.Eqv (R.clampQ a b x) x :=
  R.eqv_trans (R.clampLo_respects (R.clampHi_eqv h2)) (R.clamp_eqv h1)

theorem R.clampQ_respects (a b : Q) {x y : R} (h : R.Eqv x y) :
    R.Eqv (R.clampQ a b x) (R.clampQ a b y) :=
  R.clampLo_respects (R.clampHi_respects b h)

namespace Cx

/-! ## The box -/

/-- The rational point `(x₀, y₀)`. -/
abbrev ctr (x0 y0 : Q) : Cx := ⟨R.ofQ x0, R.ofQ y0⟩

/-- The box of half-width `w` around `(x₀, y₀)`. -/
abbrev Box (x0 y0 w : Q) (s : Cx) : Prop :=
  R.Le (R.abs (s.re + -R.ofQ x0)) (R.ofQ w) ∧ R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ w)

/-- Clamp both coordinates into the box. -/
def clampSq (x0 y0 w : Q) (s : Cx) : Cx :=
  ⟨R.clampQ (x0 + -w) (x0 + w) s.re, R.clampQ (y0 + -w) (y0 + w) s.im⟩

theorem clampSq_respects (x0 y0 w : Q) {s s' : Cx} (h : Eqv s s') :
    Eqv (clampSq x0 y0 w s) (clampSq x0 y0 w s') :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem q_lohi (c w : Q) (hw : Q.Le 0 w) : Q.Le (c + -w) (c + w) := by
  have h1 : Q.Le (-w) w := by
    unfold Q.Le at hw ⊢
    simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      at hw ⊢
    have := Int.mul_nonneg (show (0 : Int) ≤ w.num by omega) (Int.natCast_nonneg w.den)
    rw [Int.neg_mul]; omega
  exact Q.add_le_add (Q.le_refl c) h1

theorem box_coord {c w : Q} (hw : Q.Le 0 w) (x : R) :
    R.Le (R.abs (R.clampQ (c + -w) (c + w) x + -R.ofQ c)) (R.ofQ w) := by
  have hlo := R.clampQ_lo (c + -w) (c + w) x
  have hhi := R.clampQ_hi (q_lohi c w hw) x
  generalize R.clampQ (c + -w) (c + w) x = y at hlo hhi
  refine R.abs_le_of_both ?_ ?_
  · exact R.le_of_le_of_eqv (R.add_le_add hhi (R.le_refl _)) (RE.eqv []
      (e1 := .add (.const (c + w)) (.neg (.const c))) (e2 := .const w) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; try iring)
  · exact R.le_of_eqv_of_le (RE.eqv [y] (e1 := .neg (.add (.var 0) (.neg (.const c))))
      (e2 := .add (.const c) (.neg (.var 0))) fun v => by qring)
      (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ c)) (R.neg_le_neg hlo)) (RE.eqv []
        (e1 := .add (.const c) (.neg (.const (c + -w)))) (e2 := .const w) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
            neg_den, Int.natCast_mul]; try iring))

theorem clampSq_box {x0 y0 w : Q} (hw : Q.Le 0 w) (s : Cx) : Box x0 y0 w (clampSq x0 y0 w s) :=
  ⟨box_coord hw s.re, box_coord hw s.im⟩

theorem coord_in {c w : Q} {x : R} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ w)) :
    R.Le (R.ofQ (c + -w)) x ∧ R.Le x (R.ofQ (c + w)) := by
  have h1 := R.le_trans (R.le_abs_self' _) h
  have h2 := R.le_trans (R.le_of_le_of_eqv (R.le_abs_self' _) (R.abs_neg_eqv _)) h
  refine ⟨?_, ?_⟩
  · refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (c + -w))
      (e2 := .add (.const c) (.neg (.const w))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
          neg_den, Int.natCast_mul]; try iring) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl
            (R.ofQ c)) (R.neg_le_neg h2)) (RE.eqv [x]
              (e1 := .add (.const c) (.neg (.neg (.add (.var 0) (.neg (.const c))))))
              (e2 := .var 0) fun v => by qring))
  · exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const c))) (.const c)) fun v => by qring)
      (R.le_of_le_of_eqv (R.add_le_add h1 (R.le_refl (R.ofQ c))) (RE.eqv []
        (e1 := .add (.const w) (.const c)) (e2 := .const (c + w)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; try iring))

theorem clampSq_eqv {x0 y0 w : Q} {s : Cx} (h : Box x0 y0 w s) : Eqv (clampSq x0 y0 w s) s :=
  ⟨R.clampQ_eqv (coord_in h.1).1 (coord_in h.1).2, R.clampQ_eqv (coord_in h.2).1 (coord_in h.2).2⟩

/-- The disk `‖s − z₀‖ ≤ 4ρ` sits in the box of half-width `w ≥ 4ρ`. -/
theorem DB_box {x0 y0 w : Q} {m : Nat} (hw : Q.Le (mq 4 * rho m) w) {s : Cx}
    (hs : DB (ctr x0 y0) m s) : Box x0 y0 w s :=
  ⟨R.le_trans (abs_re_le (s + -ctr x0 y0)) (R.le_trans hs (R.ofQ_le hw)),
    R.le_trans (abs_im_le (s + -ctr x0 y0)) (R.le_trans hs (R.ofQ_le hw))⟩

/-! ## Total functions from functions on a set -/

/-- **A holomorphic function on a set, made total**: on the disk inside the box, the clamped
  function has the clamped derivative, with the same modulus. -/
theorem tot_hasDeriv {E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b)
    {F F' : (z : Cx) → E z → Cx} {ω : Nat → Nat} (hF : HasDerivOnD E F F' ω)
    (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb))
    {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → E s) {m : Nat}
    (hDB : Q.Le (mq 4 * rho m) w) :
    HasDerivOnD (DB (ctr x0 y0) m)
      (fun s _ => F (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s)))
      (fun s _ => F' (clampSq x0 y0 w s) (hbox _ (clampSq_box hw s))) ω := by
  intro k s h hs hsh hh
  have hc := clampSq_eqv (DB_box hDB hs)
  have hc' := clampSq_eqv (DB_box hDB hsh)
  have hch : Eqv (clampSq x0 y0 w s + h) (clampSq x0 y0 w (s + h)) :=
    eqv_trans (add_respects hc (eqv_refl _)) (eqv_symm hc')
  have mem : E (clampSq x0 y0 w s + h) := hEe (eqv_symm hch) (hbox _ (clampSq_box hw _))
  have rem := hF k (clampSq x0 y0 w s) h (hbox _ (clampSq_box hw s)) mem hh
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (hFe _ _ _ _ (eqv_symm hch)) (eqv_refl _)) (eqv_refl _))) rem

theorem tot_respects {E : Cx → Prop} {F : (z : Cx) → E z → Cx}
    (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb))
    {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → E s) {a b : Cx} (h : Eqv a b) :
    Eqv (F (clampSq x0 y0 w a) (hbox _ (clampSq_box hw a)))
      (F (clampSq x0 y0 w b) (hbox _ (clampSq_box hw b))) :=
  hFe _ _ _ _ (clampSq_respects x0 y0 w h)

end Cx

end TDLean.Constructive
