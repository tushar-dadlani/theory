/-
  TDLean.Constructive.CxFELeftT -- **W678a: the functional-equation bound at height `T`** (practical Turing constants,
  part 27: the functional-equation route for `K₁`, step 6).

  The parameters of `Cx.H_zero` and `Cx.E_left_core` at height `T`: the region `Cx.Ew` and the strip `Cx.FD` on the
  rectangles `[−1−1/64, 1/2] × [T/2 − 3, T/2 + 3]` (`Cx.EwT`, `Cx.FDT`), and **`‖(s−1)ζ_E(s)‖ ≤ X_L(T)`** at every point
  `s = 9/8 + iT + v`, `‖v‖ ≤ 4`, with `−13/8 ≤ Re s ≤ −1/16` (`Cx.E_left_T`), `lg X_L(T) ≈ 4 lg T + 20`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFELeftBd
import TDLean.Constructive.CxZetaLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The rectangle of the `w`-plane at height `T`. -/
abbrev xLq : Q := -(1 + invSucc 63)
abbrev yLq (T : Nat) : Q := mq T * invSucc 1 + -mq 3
abbrev yHq (T : Nat) : Q := mq T * invSucc 1 + mq 3

/-- `|x| ≤ c` from `a ≤ x ≤ b`, `−a ≤ c`, `b ≤ c`. -/
theorem abs_le_ab {x : R} {a b c : Q} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) (ha : Q.Le (-a) c)
    (hb : Q.Le b c) : R.Le (R.abs x) (R.ofQ c) :=
  R.abs_le_of_both (R.le_trans h2 (R.ofQ_le hb)) (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv_of_le
    (RE.eqv [] (e1 := .neg (.const a)) (e2 := .const (-a)) fun v => Q.eqv_refl _) (R.ofQ_le ha)))

theorem norm_le_ab {p : Cx} {a b : Q} (h1 : R.Le (R.abs p.re) (R.ofQ a)) (h2 : R.Le (R.abs p.im) (R.ofQ b)) :
    R.Le (norm p) (R.ofQ (a + b)) := R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv R.ofQ_add)

theorem normSq_ge_im (u : Cx) : R.Le (u.im * u.im) (normSq u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u.im * u.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
    (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))

theorem one_le_mulR {x y : R} (hx : R.Le (R.ofQ 1) x) (hy : R.Le (R.ofQ 1) y) : R.Le (R.ofQ 1) (x * y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (rmul_le2 hx hy (R.le_trans (R.ofQ_le (by decide)) hx) (R.ofQ_le (by decide)))

/-- **The region at height `T`**. -/
theorem EwT {T : Nat} (hT : 8 ≤ T) {p : Cx} (h1 : R.Le (R.ofQ xLq) p.re) (h2 : R.Le p.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (yLq T)) p.im) (h4 : R.Le p.im (R.ofQ (yHq T))) : Ew (T + 4) 0 (T + 8) (2 * T + 12) 0 19 p := by
  have are : R.Le (R.abs p.re) (R.ofQ (1 + invSucc 63)) :=
    abs_le_ab h1 h2 (by unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; decide)
      (by unfold Q.Le invSucc; simp only [add_num, add_den]; decide)
  have aim : R.Le (R.abs p.im) (R.ofQ (yHq T)) :=
    abs_le_ab h3 h4 (by unfold Q.Le yLq yHq invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
      neg_num, neg_den]; push_cast; omega) (Q.le_refl _)
  have hp : R.Le (norm p) (R.ofQ (mq (T + 4))) :=
    R.le_trans (norm_le_ab are aim) (R.ofQ_le (by unfold Q.Le yHq invSucc mq ofInt; simp only [add_num, add_den,
      mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
  have him : R.Le (R.ofQ (mq 1)) p.im := R.le_trans (R.ofQ_le (show Q.Le (mq 1) (yLq T) by
    unfold Q.Le yLq invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; omega)) h3
  have h1i : R.Le (R.ofQ 1) p.im := R.le_trans (R.ofQ_le (show Q.Le 1 (mq 1) by decide)) him
  refine ⟨hp, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · -- `Re(p + 3) ≥ 1`
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (xLq + mq 3) by
      unfold Q.Le xLq invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; decide)) (R.le_trans (R.le_of_eqv (ofq_add _ _))
        (R.add_le_add h1 (R.le_refl _)))
  · refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hp (R.le_of_eqv_of_le (norm_ofR _)
      (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg 3)))))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq (T + 4))) (.const (mq 3))) (e2 := .const (mq (T + 7))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))
        (R.ofQ_le (show Q.Le (mq (T + 7)) (mq (T + 8)) by unfold Q.Le mq ofInt; push_cast; omega))))
  · -- `|p(p+1)(p+2)| ≥ 1`
    have hi : ∀ c : Q, R.Le (R.ofQ 1) (normSq (p + ofR (R.ofQ c))) := fun c => by
      refine R.le_trans ?_ (normSq_ge_im _)
      have h5 : R.Le (R.ofQ 1) (p + ofR (R.ofQ c)).im := R.le_trans h1i (R.le_of_eqv (RE.eqv [p.im] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      exact one_le_mulR h5 h5
    have hpp : Eqv (Pp 3 p) ((ofR (R.ofQ 1)) * (p + ofR (R.ofQ (mq 0))) * (p + ofR (R.ofQ (mq 1))) *
        (p + ofR (R.ofQ (mq 2)))) := eqv_refl _
    have hn : R.Le (R.ofQ 1) (normSq (Pp 3 p)) := by
      refine R.le_of_le_of_eqv ?_ (R.eqv_symm (normSq_respects hpp))
      refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_trans (normSq_mul _ _)
        (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofR _) (R.eqv_refl _))) (R.eqv_refl _)))
        (R.eqv_refl _))))
      exact one_le_mulR (one_le_mulR (one_le_mulR (one_le_mulR (R.le_refl _) (R.le_refl _)) (hi _)) (hi _)) (hi _)
    exact R.ge_of_sq_ge_q (by decide) (norm_nonneg _) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc 0)) (.const (invSucc 0))) (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) hn) (normSq_le_norm_sq _))
  · refine R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add hp hp)) (R.le_refl _))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (mq (T + 4))) (.const (mq (T + 4)))) (.const 1))
        (e2 := .const (mq (2 * T + 9))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring))
        (R.ofQ_le (show Q.Le (mq (2 * T + 9)) (mq (2 * T + 12)) by unfold Q.Le mq ofInt; push_cast; omega)))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 0)) (.const 1))
      (e2 := .add (.const 1) (.const 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide))
      (R.le_trans (R.add_le_add h1i h1i) (R.le_trans (R.le_of_eqv (RE.eqv [p.im] (e1 := .add (.var 0) (.var 0))
        (e2 := .add (.add (.var 0) (.var 0)) (.neg (.const 0))) fun v => by qringc))
        (R.le_trans (R.le_abs_self' _) (norm_ge_im _))))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 19))) (.const (invSucc 1)))
      (e2 := .const (1 + invSucc 19 + invSucc 1)) fun v => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le (show Q.Le (1 + invSucc 19 + invSucc 1) (xLq + xLq + mq 4) by
        unfold Q.Le xLq invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; decide))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (xLq + xLq + mq 4))
          (e2 := .add (.add (.const xLq) (.const xLq)) (.const (mq 4))) fun v => Q.eqv_refl _))
          (R.add_le_add (R.add_le_add h1 h1) (R.le_refl _))))

/-- **The strip at height `T`**. -/
theorem FDT {T : Nat} (hT : 8 ≤ T) {p : Cx} (h1 : R.Le (R.ofQ (invSucc 7)) p.re) (h2 : R.Le p.re (R.ofQ (invSucc 2)))
    (h3 : R.Le (R.ofQ (yLq T)) p.im) (h4 : R.Le p.im (R.ofQ (yHq T))) : FD 7 (T + 4) 0 p := by
  have are : R.Le (R.abs p.re) (R.ofQ 1) :=
    abs_le_ab h1 h2 (by unfold Q.Le invSucc; simp only [neg_num, neg_den]; decide) (by unfold Q.Le invSucc; decide)
  have aim : R.Le (R.abs p.im) (R.ofQ (yHq T)) :=
    abs_le_ab h3 h4 (by unfold Q.Le yLq yHq invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
      neg_num, neg_den]; push_cast; omega) (Q.le_refl _)
  have h1i : R.Le (R.ofQ 1) p.im := R.le_trans (R.ofQ_le (show Q.Le 1 (yLq T) by
    unfold Q.Le yLq invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)) h3
  refine ⟨h1, R.le_trans (norm_le_ab are aim) (R.ofQ_le (by unfold Q.Le yHq invSucc mq ofInt; simp only [add_num,
      add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)), ?_⟩
  exact R.le_trans (R.le_trans (R.ofQ_le (by decide)) h1i) (R.le_trans (R.le_of_eqv (RE.eqv [p.im] (e1 := .var 0)
    (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc)) (R.le_trans (R.le_abs_self' _) (norm_ge_im _)))

theorem le_addc {x : R} {a c b : Q} (h : R.Le (R.ofQ a) x) (hb : Q.Le b (a + c)) : R.Le (R.ofQ b) (x + R.ofQ c) :=
  R.le_trans (R.ofQ_le hb) (R.le_trans (R.le_of_eqv (ofq_add a c)) (R.add_le_add h (R.le_refl _)))

theorem addc_le {x : R} {a c b : Q} (h : R.Le x (R.ofQ a)) (hb : Q.Le (a + c) b) : R.Le (x + R.ofQ c) (R.ofQ b) :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofq_add a c))) (R.ofQ_le hb))

theorem le_cneg {x : R} {a c b : Q} (h : R.Le x (R.ofQ a)) (hb : Q.Le b (c + -a)) : R.Le (R.ofQ b) (R.ofQ c + -x) :=
  R.le_trans (R.ofQ_le hb) (R.le_trans (R.le_of_eqv (ofq_sub c a)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h)))

theorem cneg_le {x : R} {a c b : Q} (h : R.Le (R.ofQ a) x) (hb : Q.Le (c + -a) b) : R.Le (R.ofQ c + -x) (R.ofQ b) :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofq_sub c a)))
    (R.ofQ_le hb))

theorem hlf_lo {x : R} {a b : Q} (h : R.Le (R.ofQ a) x) (hb : Q.Le b (a * invSucc 1)) :
    R.Le (R.ofQ b) (x * R.ofQ (invSucc 1)) :=
  R.le_trans (R.ofQ_le hb) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a * invSucc 1))
    (e2 := .mul (.const a) (.const (invSucc 1))) fun v => Q.eqv_refl _)) (R.mul_le_mul_nonneg h (R.ofQ_le (by decide))))

theorem hlf_hi {x : R} {a b : Q} (h : R.Le x (R.ofQ a)) (hb : Q.Le (a * invSucc 1) b) :
    R.Le (x * R.ofQ (invSucc 1)) (R.ofQ b) :=
  R.le_trans (R.mul_le_mul_nonneg h (R.ofQ_le (by decide))) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const a) (.const (invSucc 1))) (e2 := .const (a * invSucc 1)) fun v => Q.eqv_refl _)) (R.ofQ_le hb))

theorem normI {u : Cx} {a b c d e f : Q} {N : Nat} (h1 : R.Le (R.ofQ a) u.re) (h2 : R.Le u.re (R.ofQ b))
    (h3 : R.Le (R.ofQ c) u.im) (h4 : R.Le u.im (R.ofQ d)) (ha : Q.Le (-a) e) (hb : Q.Le b e) (hc : Q.Le (-c) f)
    (hd : Q.Le d f) (hN : Q.Le (e + f) (mq N)) : R.Le (norm u) (R.ofQ (mq N)) :=
  R.le_trans (norm_le_ab (abs_le_ab h1 h2 ha hb) (abs_le_ab h3 h4 hc hd)) (R.ofQ_le hN)

theorem normR {x : R} {a b e : Q} {N : Nat} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) (ha : Q.Le (-a) e)
    (hb : Q.Le b e) (hN : Q.Le e (mq N)) : R.Le (norm (ofR x)) (R.ofQ (mq N)) :=
  R.le_of_eqv_of_le (norm_ofR x) (R.le_trans (abs_le_ab h1 h2 ha hb) (R.ofQ_le hN))

theorem neg_le_absT (u : R) : R.Le (-u) (R.abs u) :=
  R.le_trans (R.neg_le_neg (R.neg_abs_le_self' u)) (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .neg (.neg (.var 0)))
    (e2 := .var 0) fun v => by qringc))

theorem mqT_mul (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a * b))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; rfl

/-- `13/8`, `13/16`. -/
abbrev q13e : Q := 1 + invSucc 1 + invSucc 7
abbrev q13s : Q := invSucc 1 + invSucc 3 + invSucc 15
/-- `|z + 2| ≤ T/2 + 4 ≤ H_T` -/
abbrev HhT (T : Nat) : Nat := T / 2 + 5
/-- **`X_L(T)`**: the bound of `(s − 1)ζ_E(s)` left of the strip at height `T`. -/
abbrev XL (T : Nat) : Nat := XFc (HhT T * HhT T) (2 * (HhT T * HhT T))

/-- **`‖(s − 1)ζ_E(s)‖ ≤ X_L(T)`** for `−13/8 ≤ Re s ≤ −1/16`, `|Im s − T| ≤ 4`. -/
theorem E_left_T {T : Nat} (hT : 8 ≤ T) {s : Cx} (hre1 : R.Le (R.ofQ (-q13e)) s.re)
    (hre2 : R.Le s.re (R.ofQ (-invSucc 15))) (him1 : R.Le (R.ofQ (mq T + -mq 4)) s.im)
    (him2 : R.Le s.im (R.ofQ (mq T + mq 4))) {N0' K' j' : Nat} (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm s (N0' + 1 + m)) K' j') :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * zetaE N0' s a hD)) (R.ofQ (mq (XL T))) := by
  let z : Cx := ⟨s.re * R.ofQ (invSucc 1), s.im * R.ofQ (invSucc 1)⟩
  have hx1 : R.Le (R.ofQ (-q13s)) z.re := hlf_lo hre1 (by
    unfold Q.Le q13s q13e invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; decide)
  have hx2 : R.Le z.re (R.ofQ (-invSucc 31)) := hlf_hi hre2 (by
    unfold Q.Le invSucc; simp only [mul_num, mul_den, neg_num, neg_den]; decide)
  have hy1 : R.Le (R.ofQ (mq T * invSucc 1 + -mq 2)) z.im := hlf_lo him1 (by
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; omega)
  have hy2 : R.Le z.im (R.ofQ (mq T * invSucc 1 + mq 2)) := hlf_hi him2 (by
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; omega)
  have ylo := hy1
  have yhi := hy2
  have hzE : Ew (T + 4) 0 (T + 8) (2 * T + 12) 0 19 z :=
    EwT hT (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hx1) (R.le_trans hx2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))) (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hy1)
      (R.le_trans hy2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)))
  have hH := H_zero (N0 := 2 * T + 12) (Nat.le_refl _) (xL := xLq) (yL := yLq T) (yH := yHq T) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    (fun p h1 h2 h3 h4 => EwT hT h1 h2 h3 h4) (fun p h1 h2 h3 h4 => FDT hT h1 h2 h3 h4)
    (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hx1) (R.le_trans hx2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))) (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hy1)
    (R.le_trans hy2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))) hzE
  -- `u = 1/2 − z`
  have ur1 : R.Le (R.ofQ (invSucc 1 + invSucc 31)) (hf + -z).re := le_cneg (c := invSucc 1) hx2 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ur2 : R.Le (hf + -z).re (R.ofQ (invSucc 1 + q13s)) := cneg_le (c := invSucc 1) hx1 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ui1 : R.Le (R.ofQ (-(mq T * invSucc 1 + mq 2))) (hf + -z).im := le_cneg (c := 0) hy2 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ui2 : R.Le (hf + -z).im (R.ofQ (-(mq T * invSucc 1 + -mq 2))) := cneg_le (c := 0) hy1 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ehf : Eqv ((hf + -z) + -hf) (ofR (R.ofQ 0) + -z) :=
    ⟨RE.eqv [z.re] (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 1))))
      (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qringc,
     RE.eqv [z.im] (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.const 0)))
      (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qringc⟩
  have nu : R.Le (norm (hf + -z)) (R.ofQ (mq (HhT T))) := normI ur1 ur2 ui1 ui2 (e := 2) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have nuh : R.Le (norm ((hf + -z) + -hf)) (R.ofQ (mq (HhT T))) :=
    R.le_of_eqv_of_le (norm_respects ehf) (normI (le_cneg (c := 0) hx2 (b := invSucc 31) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
      (cneg_le (c := 0) hx1 (b := q13s) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) (le_cneg (c := 0) hy2 (b := -(mq T * invSucc 1 + mq 2)) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) (cneg_le (c := 0) hy1 (b := -(mq T * invSucc 1 + -mq 2)) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) (e := 1) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
  have nz : R.Le (R.ofQ (invSucc 0)) (norm ((hf + -z) + -hf)) := by
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (norm_respects ehf))
    refine R.le_trans (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hy1) (R.le_trans (R.le_of_eqv (RE.eqv [z.im] (e1 := .var 0)
      (e2 := .neg (.add (.const 0) (.neg (.var 0)))) fun v => by qringc)) (R.le_trans (neg_le_absT _) (norm_ge_im _)))
  have hF : FD 1 (T + 4) 0 (hf + -z) :=
    ⟨R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) ur1, R.le_trans nu (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)), nz⟩
  have hz0 : R.Le z.re (R.ofQ 0) := R.le_trans hx2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
  have hu : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (hf + -z).re := R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) ur1
  have vr1 : R.Le (R.ofQ (-q13s + mq 3)) (shN 3 z).re := le_addc hx1 (Q.le_refl _)
  have vr2 : R.Le (shN 3 z).re (R.ofQ (-invSucc 31 + mq 3)) := addc_le hx2 (Q.le_refl _)
  have vi1 : R.Le (R.ofQ (mq T * invSucc 1 + -mq 2 + 0)) (shN 3 z).im := le_addc hy1 (Q.le_refl _)
  have vi2 : R.Le (shN 3 z).im (R.ofQ (mq T * invSucc 1 + mq 2 + 0)) := addc_le hy2 (Q.le_refl _)
  have hv : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (shN 3 z).re := R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) vr1
  have hSu : R.Le (norm (hf + -z)) (R.ofQ (mq (T + 8))) := R.le_trans nu (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
  have hSv : R.Le (norm (shN 3 z)) (R.ofQ (mq (T + 8))) :=
    normI vr1 vr2 vi1 vi2 (e := 3) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have hSur : R.Le (norm (ofR (hf + -z).re)) (R.ofQ (mq (T + 8))) := normR ur1 ur2 (e := 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have hSvr : R.Le (norm (ofR (shN 3 z).re)) (R.ofQ (mq (T + 8))) := normR vr1 vr2 (e := 3) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have hSa2 : R.Le (norm (ofR (hf + -z).re)) (R.ofQ (mq 2)) := normR ur1 ur2 (e := 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have h1 : R.Le (hf + -z).re (shN 3 z).re := R.le_trans ur2 (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) vr1)
  have hzh : ZHalf 15 ((hf + -z) + (hf + -z)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 15)))
      (e2 := .add (.const (invSucc 1 + invSucc 31)) (.const (invSucc 1 + invSucc 31))) fun v => by
        simp only [RE.ev, Q.Eqv, invSucc, add_num, add_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; decide)) (R.add_le_add ur1 ur1)
  have hv3 : R.Le (R.ofQ (invSucc 3)) (shN 3 z).re := R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) vr1
  have hH0 : Q.Le 0 (mq (HhT T)) := ofInt_nonneg _
  have hBQ : R.Le (norm (((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * (z + ofR (R.ofQ 1)))) (R.ofQ (mq (HhT T * HhT T))) := by
    have nA : R.Le (norm ((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1))) (R.ofQ (mq (HhT T))) :=
      normI (le_addc (le_addc hx1 (Q.le_refl _)) (Q.le_refl _)) (addc_le (addc_le hx2 (Q.le_refl _)) (Q.le_refl _))
        (le_addc (le_addc hy1 (Q.le_refl _)) (Q.le_refl _)) (addc_le (addc_le hy2 (Q.le_refl _)) (Q.le_refl _))
        (e := 2) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    have nB : R.Le (norm (z + ofR (R.ofQ 1))) (R.ofQ (mq (HhT T))) :=
      normI (le_addc hx1 (Q.le_refl _)) (addc_le hx2 (Q.le_refl _)) (le_addc hy1 (Q.le_refl _))
        (addc_le hy2 (Q.le_refl _)) (e := 1) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    exact R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 nA nB (R.ofQ_le hH0) (norm_nonneg _))
      (R.le_of_eqv (mqT_mul _ _)))
  have hBA : R.Le (norm (ofR (R.ofQ 2) * ((hf + -z) * ((hf + -z) + -hf)))) (R.ofQ (mq (2 * (HhT T * HhT T)))) := by
    have n2 : R.Le (norm (ofR (R.ofQ 2))) (R.ofQ (mq 2)) := normR (R.le_refl _) (R.le_refl _) (e := 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 n2 (R.le_trans (norm_mul_le _ _)
      (rmul_le2 nu nuh (R.ofQ_le hH0) (norm_nonneg _))) (R.ofQ_le (ofInt_nonneg 2)) (norm_nonneg _))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mqT_mul _ _)) (mqT_mul _ _))))
  have hB1 : 1 ≤ HhT T * HhT T := Nat.mul_le_mul (by show 1 ≤ T / 2 + 5; omega) (by show 1 ≤ T / 2 + 5; omega)
  have core := E_left_core (N0 := 2 * T + 12) (Nat.le_refl _) (jf := 1) (Sf := T + 4) (kf := 0) (Sh := T + 8)
    hzE hH hF hz0 hu hv hSu hSv hSur hSvr hSa2 h1 hzh hv3 hBQ hBA hB1 (by omega)
  have ezs : Eqv (z + z) s :=
    ⟨RE.eqv [s.re] (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.mul (.var 0) (.const (invSucc 1))))
      (e2 := .var 0) fun v => by unfold invSucc; qringc,
     RE.eqv [s.im] (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.mul (.var 0) (.const (invSucc 1))))
      (e2 := .var 0) fun v => by unfold invSucc; qringc⟩
  have hsER : ER (2 * T + 12) 0 19 s := ER_close hzE.2.2 (R.le_of_eqv_of_le
    (norm_respects (add_respects (eqv_refl s) (neg_respects ezs))) (norm_self_sub s))
  have e1 := EzE_resp (N0 := 2 * T + 12) (Nat.le_refl _) (ER_close hzE.2.2 (norm_self_sub _)) hsER ezs
  have key : Eqv ((s + -ofR (R.ofQ 1)) * zetaE N0' s a hD) (EzE (2 * T + 12) (2 * T + 12) 0 19 (Nat.le_refl _) s hsER) := by
    unfold EzE
    refine mul_respects (eqv_refl _) (eqv_trans (zetaE_acongr a ⟨0, hsER.2.1⟩ hD) ?_)
    rcases Nat.le_total N0' (2 * T + 12) with h | h
    · exact zetaE_indep h _ _ _
    · exact eqv_symm (zetaE_indep h _ _ _)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans key (eqv_symm e1))) core

end Cx

end TDLean.Constructive
