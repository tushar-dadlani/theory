/-
  TDLean.Constructive.CxThetaBall -- **W280 (part 3a): certified values of the second-order midpoint
  data**, as complex balls with rational centres.

  At a midpoint `m` and centre `w₀ = 1/4 + ib`, with `Φ_c = e^{w₀m − π(c+1)²eᵐ}` and `y_c = π(c+1)²eᵐ`,
  the second-order rule at `w = w₀ + h` needs
  `Σ_c ((w − y_c)² − y_c)Φ_c e^{hm} = (G₂ + 2hG₁ + h²G₀)e^{hm}`, where

      G₀ = Σ_c Φ_c,   G₁ = Σ_c Φ_c (w₀ − y_c),   G₂ = Σ_c Φ_c ((w₀ − y_c)² − y_c).

  * balls `‖z − (a + ib)‖ ≤ r` (`Cx.InB`, in the norm `|Re| + |Im|`): from boxes, for real
    intervals, constants, `+`, `−`, `×` (`Cx.ball_of_box`, `Cx.ball_real`, `Cx.ball_add`, `Cx.ball_neg`,
    `Cx.ball_mul`), each a rational operation on `(a, b, r)` the kernel computes;
  * **`Cx.balls_spec`**: under `thOK b m`, `G₀, G₁, G₂` lie in the computed balls;
  * **the stored form** `Cx.chkP`: integers `n` with `‖G − n/10²⁰‖ ≤ 10⁻¹⁶, 10⁻¹⁴, 10⁻¹²`, one Boolean per piece and
    centre (`Cx.chkP_spec`), as the certificate files record them.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMidpoint2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Ring normalisation of a rational identity. -/
macro "qrc0" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))

/-- A complex rational. -/
abbrev cq (a b : Q) : Cx := ⟨R.ofQ a, R.ofQ b⟩

/-- **A ball**: `‖z − (a + ib)‖ ≤ r`. -/
def InB (z : Cx) (a b r : Q) : Prop := R.Le (norm (z + -cq a b)) (R.ofQ r)

theorem norm_cq (a b : Q) : R.Le (norm (cq a b)) (R.ofQ (Q.abs a + Q.abs b)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const a)) (.abs (.const b))) (e2 := .const (Q.abs a + Q.abs b))
    fun _ => Q.eqv_refl _)

theorem abs_mid_le {x : R} {L H : Q} (h1 : R.Le (R.ofQ L) x) (h2 : R.Le x (R.ofQ H)) :
    R.Le (R.abs (x + -R.ofQ ((L + H) * invSucc 1))) (R.ofQ ((H + -L) * invSucc 1)) := by
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const H) (.neg (.const ((L + H) * invSucc 1))))
      (e2 := .const ((H + -L) * invSucc 1)) fun v => by qrc
  · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const ((L + H) * invSucc 1)))))
      (e2 := .add (.const ((L + H) * invSucc 1)) (.neg (.var 0))) fun v => by qrc))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const ((L + H) * invSucc 1)) (.neg (.const L)))
      (e2 := .const ((H + -L) * invSucc 1)) fun v => by qrc

/-- **A box is a ball.** -/
theorem ball_of_box {z : Cx} {L1 H1 L2 H2 : Q} (h1 : R.Le (R.ofQ L1) z.re) (h2 : R.Le z.re (R.ofQ H1))
    (h3 : R.Le (R.ofQ L2) z.im) (h4 : R.Le z.im (R.ofQ H2)) :
    InB z ((L1 + H1) * invSucc 1) ((L2 + H2) * invSucc 1) ((H1 + -L1) * invSucc 1 + (H2 + -L2) * invSucc 1) :=
  R.le_trans (R.add_le_add (abs_mid_le h1 h2) (abs_mid_le h3 h4))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const ((H1 + -L1) * invSucc 1)) (.const ((H2 + -L2) * invSucc 1)))
      (e2 := .const ((H1 + -L1) * invSucc 1 + (H2 + -L2) * invSucc 1)) fun _ => Q.eqv_refl _))

/-- **A real interval is a ball.** -/
theorem ball_real {y : R} {L H : Q} (h1 : R.Le (R.ofQ L) y) (h2 : R.Le y (R.ofQ H)) :
    InB (ofR y) ((L + H) * invSucc 1) 0 ((H + -L) * invSucc 1) := by
  refine R.le_trans (R.add_le_add (abs_mid_le h1 h2) (R.le_of_eqv (RE.eqv []
    (e1 := .abs (.add (.const 0) (.neg (.const 0)))) (e2 := .const 0) fun _ => show Q.Eqv (Q.abs (0 + -0)) 0 by decide))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const ((H + -L) * invSucc 1)) (.const 0)) (e2 := .const ((H + -L) * invSucc 1))
    fun v => by qrc

theorem ball_cq (a b : Q) : InB (cq a b) a b 0 :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.add (.const a) (.neg (.const a)))) (.abs (.add (.const b) (.neg (.const b)))))
    (e2 := .const 0) fun v => by
      simp only [RE.ev]
      exact Q.eqv_trans (Q.add_respects (Q.abs_respects (show Q.Eqv (a + -a) 0 by qrc0))
        (Q.abs_respects (show Q.Eqv (b + -b) 0 by qrc0))) (by decide))

theorem ball_add_alg (z w : Cx) (a b c d : Q) :
    Eqv (z + w + -cq (a + c) (b + d)) ((z + -cq a b) + (w + -cq c d)) :=
  ⟨RE.eqv [(z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.const (a + c)))))
      (e2 := (.add (.add (.var 0) (.neg (.const a))) (.add (.var 2) (.neg (.const c)))))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.const (b + d)))))
      (e2 := (.add (.add (.var 1) (.neg (.const b))) (.add (.var 3) (.neg (.const d)))))
      fun v => by qrc⟩

theorem ball_neg_alg (z : Cx) (a b : Q) : Eqv (-z + -cq (-a) (-b)) (-(z + -cq a b)) :=
  ⟨RE.eqv [(z).re, (z).im]
      (e1 := (.add (.neg (.var 0)) (.neg (.const (-a)))))
      (e2 := (.neg (.add (.var 0) (.neg (.const a)))))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im]
      (e1 := (.add (.neg (.var 1)) (.neg (.const (-b)))))
      (e2 := (.neg (.add (.var 1) (.neg (.const b)))))
      fun v => by qrc⟩

theorem ball_mul_alg (z w : Cx) (a b c d : Q) :
    Eqv (z * w + -cq (a * c + -(b * d)) (a * d + b * c))
      (cq a b * (w + -cq c d) + (z + -cq a b) * cq c d + (z + -cq a b) * (w + -cq c d)) :=
  ⟨RE.eqv [(z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const (a * c + -(b * d))))))
      (e2 := (.add (.add (.add (.mul (.const a) (.add (.var 2) (.neg (.const c)))) (.neg (.mul (.const b) (.add (.var 3) (.neg (.const d)))))) (.add (.mul (.add (.var 0) (.neg (.const a))) (.const c)) (.neg (.mul (.add (.var 1) (.neg (.const b))) (.const d))))) (.add (.mul (.add (.var 0) (.neg (.const a))) (.add (.var 2) (.neg (.const c)))) (.neg (.mul (.add (.var 1) (.neg (.const b))) (.add (.var 3) (.neg (.const d))))))))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const (a * d + b * c)))))
      (e2 := (.add (.add (.add (.mul (.const a) (.add (.var 3) (.neg (.const d)))) (.mul (.const b) (.add (.var 2) (.neg (.const c))))) (.add (.mul (.add (.var 0) (.neg (.const a))) (.const d)) (.mul (.add (.var 1) (.neg (.const b))) (.const c)))) (.add (.mul (.add (.var 0) (.neg (.const a))) (.add (.var 3) (.neg (.const d)))) (.mul (.add (.var 1) (.neg (.const b))) (.add (.var 2) (.neg (.const c)))))))
      fun v => by qrc⟩

theorem ball_add {z w : Cx} {a b r c d s : Q} (hz : InB z a b r) (hw : InB w c d s) :
    InB (z + w) (a + c) (b + d) (r + s) :=
  R.le_of_eqv_of_le (norm_respects (ball_add_alg z w a b c d)) (normAddB hz hw)

theorem ball_neg {z : Cx} {a b r : Q} (hz : InB z a b r) : InB (-z) (-a) (-b) r :=
  R.le_of_eqv_of_le (norm_respects (ball_neg_alg z a b)) (normNegB hz)

theorem ball_mul {z w : Cx} {a b r c d s : Q} (hz : InB z a b r) (hw : InB w c d s) :
    InB (z * w) (a * c + -(b * d)) (a * d + b * c)
      ((Q.abs a + Q.abs b) * s + (Q.abs c + Q.abs d) * r + r * s) :=
  R.le_of_eqv_of_le (norm_respects (ball_mul_alg z w a b c d))
    (normAddB (normAddB (normMulB (norm_cq a b) hw) (R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects
      (mul_comm' _ _)) (R.eqv_refl _))) (normMulB (norm_cq c d) hz))) (normMulB hz hw))

/-! ## The balls as rational operations -/

/-- A ball `(a, b, r)`. -/
abbrev Bl := Q × Q × Q

abbrev bAdd (u v : Bl) : Bl := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
abbrev bNeg (u : Bl) : Bl := (-u.1, -u.2.1, u.2.2)
abbrev bMul (u v : Bl) : Bl :=
  (u.1 * v.1 + -(u.2.1 * v.2.1), u.1 * v.2.1 + u.2.1 * v.1,
    (Q.abs u.1 + Q.abs u.2.1) * v.2.2 + (Q.abs v.1 + Q.abs v.2.1) * u.2.2 + u.2.2 * v.2.2)

abbrev InBl (z : Cx) (u : Bl) : Prop := InB z u.1 u.2.1 u.2.2

/-- The term `Φ_c(m)` at the centre `1/4 + ib`. -/
abbrev bPhi (b : Q) (c : Nat) (m : Q) : Bl :=
  ((thReL b c m + thReH b c m) * invSucc 1, (thImL b c m + thImH b c m) * invSucc 1,
    (thReH b c m + -thReL b c m) * invSucc 1 + (thImH b c m + -thImL b c m) * invSucc 1)
/-- `y_c = π(c+1)²eᵐ`. -/
abbrev bY (c : Nat) (m : Q) : Bl := ((zyL c m + zyU c m) * invSucc 1, 0, (zyU c m + -zyL c m) * invSucc 1)
/-- `w₀ − y_c`. -/
abbrev bA (b : Q) (c : Nat) (m : Q) : Bl := bAdd (invSucc 3, b, 0) (bNeg (bY c m))

abbrev bG0 (b m : Q) : Bl := bAdd (bPhi b 0 m) (bPhi b 1 m)
abbrev bG1 (b m : Q) : Bl := bAdd (bMul (bPhi b 0 m) (bA b 0 m)) (bMul (bPhi b 1 m) (bA b 1 m))
abbrev bG2 (b m : Q) : Bl :=
  bAdd (bMul (bPhi b 0 m) (bAdd (bMul (bA b 0 m) (bA b 0 m)) (bNeg (bY 0 m))))
    (bMul (bPhi b 1 m) (bAdd (bMul (bA b 1 m) (bA b 1 m)) (bNeg (bY 1 m))))

/-! ## The real quantities -/

abbrev tPhi (b : Q) (c : Nat) (m : Q) : Cx := thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)
abbrev tY (c : Nat) (m : Q) : R := R.exp (R.Lm c) * R.exp (R.ofQ m)
abbrev tA (b : Q) (c : Nat) (m : Q) : Cx := vB b + -ofR (tY c m)

abbrev G0 (b m : Q) : Cx := tPhi b 0 m + tPhi b 1 m
abbrev G1 (b m : Q) : Cx := tPhi b 0 m * tA b 0 m + tPhi b 1 m * tA b 1 m
abbrev G2 (b m : Q) : Cx :=
  tPhi b 0 m * (tA b 0 m * tA b 0 m + -ofR (tY 0 m)) + tPhi b 1 m * (tA b 1 m * tA b 1 m + -ofR (tY 1 m))

theorem ball_phi {b m : Q} (h : thOK b m = true) {c : Nat} (hlo : negLoOK (zyU c m) = true)
    (hhi : negHiOK (zyL c m) = true) (hn0 : Q.Le 0 (negLo (zyU c m))) : InBl (tPhi b c m) (bPhi b c m) :=
  have e := th_enc h hlo hhi hn0
  ball_of_box e.1.1 e.1.2 e.2.1 e.2.2

theorem ball_y {b m : Q} (h : thOK b m = true) (c : Nat) : InBl (ofR (tY c m)) (bY c m) :=
  have e := y_bounds (thOK_parts h).1 c
  ball_real e.1 e.2

theorem ball_a {b m : Q} (h : thOK b m = true) (c : Nat) : InBl (tA b c m) (bA b c m) :=
  ball_add (ball_cq (invSucc 3) b) (ball_neg (ball_y h c))

/-- **The three balls.** -/
theorem balls_spec {b m : Q} (h : thOK b m = true) :
    InBl (G0 b m) (bG0 b m) ∧ InBl (G1 b m) (bG1 b m) ∧ InBl (G2 b m) (bG2 b m) := by
  obtain ⟨l0, h0, n0⟩ := side0 h
  obtain ⟨l1, h1, n1⟩ := side1 h
  have p0 := ball_phi h l0 h0 n0
  have p1 := ball_phi h l1 h1 n1
  have a0 := ball_a h 0
  have a1 := ball_a h 1
  exact ⟨ball_add p0 p1, ball_add (ball_mul p0 a0) (ball_mul p1 a1),
    ball_add (ball_mul p0 (ball_add (ball_mul a0 a0) (ball_neg (ball_y h 0))))
      (ball_mul p1 (ball_add (ball_mul a1 a1) (ball_neg (ball_y h 1))))⟩

/-! ## The stored form -/

/-- The storage scale `10^{20}`, and the tolerances `10^{−11}`, `10^{−10}`, `10^{−9}` for `G₀, G₁, G₂`: the
certified enclosure of `π` has width `2·10^{−10}`, which the radii inherit through `e^{−πe^m}`. -/
abbrev sSC : Nat := 10 ^ 20
def qS (n : Int) : Q := ⟨n, sSC, by decide⟩
/-- The storing tolerances `10⁻¹⁶, 10⁻¹⁴, 10⁻¹²` (W564/W566; the radii of `G₀` stay below `1.5·10⁻¹⁷`; the radii of `G₂` reach `5·10⁻¹³` where
`Ce^m > 40` and `e^{−Ce^m}` is only known to be below `U40`; W280 used `10⁻¹¹, 10⁻¹⁰, 10⁻⁹`, set by the
width of the certified `π`). -/
abbrev sE0 : Q := ⟨1, 10 ^ 16, by decide⟩
abbrev sE1 : Q := ⟨1, 10 ^ 14, by decide⟩
abbrev sE2 : Q := ⟨1, 10 ^ 12, by decide⟩

/-- `n = (n₁, n₂)` is within `ε` of the ball `u`, radius included. -/
def near (u : Bl) (n : Int × Int) (ε : Q) : Bool :=
  decide (Q.Le (Q.abs (u.1 + -qS n.1) + Q.abs (u.2.1 + -qS n.2) + u.2.2) ε)

theorem near_spec {z : Cx} {u : Bl} {n : Int × Int} {ε : Q} (hz : InBl z u) (h : near u n ε = true) :
    InB z (qS n.1) (qS n.2) ε := by
  have h' : Q.Le (Q.abs (u.1 + -qS n.1) + Q.abs (u.2.1 + -qS n.2) + u.2.2) ε := by
    unfold near at h; simpa only [decide_eq_true_eq] using h
  have e : Eqv (z + -cq (qS n.1) (qS n.2)) ((z + -cq u.1 u.2.1) + cq (u.1 + -qS n.1) (u.2.1 + -qS n.2)) :=
    ⟨RE.eqv [(z).re, (z).im]
      (e1 := (.add (.var 0) (.neg (.const (qS n.1)))))
      (e2 := (.add (.add (.var 0) (.neg (.const u.1))) (.const (u.1 + -qS n.1))))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im]
      (e1 := (.add (.var 1) (.neg (.const (qS n.2)))))
      (e2 := (.add (.add (.var 1) (.neg (.const u.2.1))) (.const (u.2.1 + -qS n.2))))
      fun v => by qrc⟩
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (normAddB hz (norm_cq _ _)) (R.ofQ_le ?_))
  exact Q.le_of_le_of_eqv (Q.le_trans (Q.le_of_eqv (Q.add_comm _ _)) h') (Q.eqv_refl _)

/-- The piece midpoints `(6j + 3)/4000`, half-width `3/4000` (W566: 2000 pieces on `[0, 3]`). -/
def pMid (j : Nat) : Q := ⟨((6 * j + 3 : Nat) : Int), 4000, by decide⟩

/-- The stored data of a piece: `(j, G₀, G₁, G₂)` as integer pairs. -/
abbrev PD := Nat × (Int × Int) × (Int × Int) × (Int × Int)

/-- **The check of one piece** at centre `1/4 + ib`. -/
def chkP (b : Q) (p : PD) : Bool :=
  thOK b (pMid p.1) && near (bG0 b (pMid p.1)) p.2.1 sE0 && near (bG1 b (pMid p.1)) p.2.2.1 sE1 &&
    near (bG2 b (pMid p.1)) p.2.2.2 sE2

/-- **Under the check, the stored integers are the three values within the tolerances.** -/
theorem chkP_spec {b : Q} {p : PD} (h : chkP b p = true) :
    InB (G0 b (pMid p.1)) (qS p.2.1.1) (qS p.2.1.2) sE0 ∧ InB (G1 b (pMid p.1)) (qS p.2.2.1.1) (qS p.2.2.1.2) sE1 ∧
      InB (G2 b (pMid p.1)) (qS p.2.2.2.1) (qS p.2.2.2.2) sE2 := by
  unfold chkP at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, n0⟩, n1⟩, n2⟩ := h
  obtain ⟨g0, g1, g2⟩ := balls_spec ht
  exact ⟨near_spec g0 n0, near_spec g1 n1, near_spec g2 n2⟩

end Cx

end TDLean.Constructive
