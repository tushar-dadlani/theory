/-
  TDLean.Constructive.CxZPtGen -- **a zero inside the rectangle, as `ZPt` data** (W581a).

  * A zero `w` of `F` (with `|F| ≥ 1/(c+1)` on `∂r`) keeps the distance `1/(2ω(c+1)+2)` from every
    boundary point, `ω` the modulus of uniform continuity of `F` (`Cx.margin_pt`, `Cx.margin_sides`): by
    cotransitivity, a boundary point closer than `1/(ω(c+1)+1)` would have `|F| ≤ 1/(c+2)`.
  * From such a margin `1/(μ'+1)`, a rational approximant with the data `Cx.ZPt` needs is read off the
    Cauchy sequences of `Re w`, `Im w` at precision `1/(8μ'+8)`, clamped to `[−M, M]` (`Cx.ZPt.ofMargin`).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindIter
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## The margin of a zero -/

theorem invSucc_not_le_succ (c : Nat) : ¬ Q.Le (invSucc c) (invSucc (c + 1)) := by
  unfold Q.Le invSucc; push_cast; omega

theorem invSucc_lt_half (ω : Nat) : Q.Lt (invSucc (4 * ω + 3)) (invSucc (2 * ω + 1)) := by
  unfold Q.Lt invSucc; push_cast; omega

/-- A strict rational inequality with room `2/(n+1)` gives `R.Lt` with the witness `n`. -/
def ltQw {a b : Q} (n : Nat) (h : Q.Lt (a + (invSucc n + invSucc n)) b) : R.Lt (R.ofQ a) (R.ofQ b) := ⟨n, h⟩

/-- `1/(2ω+2) < 1/(ω+1)` as reals, with the explicit witness. -/
def ltQ_margin (ω : Nat) : R.Lt (R.ofQ (invSucc (2 * ω + 1))) (R.ofQ (invSucc ω)) :=
  ltQw (2 * (4 * ω + 3) + 1) (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (invSucc_double (4 * ω + 3))))
    (Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _))
      (Q.add_lt_add_of_lt_of_le (invSucc_lt_half ω) (Q.le_refl (invSucc (2 * ω + 1)))))
      (Q.le_of_eqv (invSucc_double ω))))

/-- **A boundary point with `|F| ≥ 1/(c+1)` is at distance `≥ 1/(2ω(c+1)+2)` from a zero `w`.** -/
theorem margin_pt {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {c : Nat} {w : Cx} (hw : r.In w)
    (h0 : Eqv (F w) (ofR (R.ofQ 0))) {z : Cx} (hz : r.In z) (hl : R.Le (R.ofQ (invSucc c)) (norm (F z))) :
    R.Le (R.ofQ (invSucc (2 * hF.ωF (c + 1) + 1))) (norm (z + -w)) := by
  rcases (ltQ_margin (hF.ωF (c + 1))).cotrans (norm (z + -w)) with h | h
  · exact R.le_of_lt h
  · exfalso
    have hd := hF.uF (c + 1) z w hz hw (R.le_of_lt h)
    have : R.Le (R.ofQ (invSucc c)) (R.ofQ (invSucc (c + 1))) :=
      R.le_trans hl (R.le_trans (norm_split_w (F z) (F w)) (R.le_of_eqv_of_le (R.add_respects (norm_zero_eqv h0)
        (R.eqv_refl _)) (R.le_of_eqv_of_le (zero_addW _) hd)))
    exact invSucc_not_le_succ c (R.ofQ_le_reflect this)

/-- The margin along the four sides. -/
theorem margin_sides {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {c : Nat} (hlow : BdLowF r F c) {w : Cx}
    (hw : r.In w) (h0 : Eqv (F w) (ofR (R.ofQ 0))) (t : R) :
    R.Le (R.ofQ (invSucc (2 * hF.ωF (c + 1) + 1))) (norm (hp r.y1 r.x1 r.x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (2 * hF.ωF (c + 1) + 1))) (norm (hp r.y2 r.x1 r.x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (2 * hF.ωF (c + 1) + 1))) (norm (vp r.x1 r.y1 r.y2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (2 * hF.ωF (c + 1) + 1))) (norm (vp r.x2 r.y1 r.y2 t + -w)) :=
  ⟨margin_pt hF hw h0 (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (hlow t).1,
   margin_pt hF hw h0 (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (hlow t).2.1,
   margin_pt hF hw h0 (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (hlow t).2.2.1,
   margin_pt hF hw h0 (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩

/-! ## From a margin to the distances to the sides -/

/-- `|a − x| + |b| ≥ m`, `b ≡ 0`, `a ≤ x` give `a + m ≤ x`. -/
theorem gapw_lo {a : Q} {x b : R} {m : Q} (hax : R.Le (R.ofQ a) x) (hb : R.Eqv b (R.ofQ 0))
    (h : R.Le (R.ofQ m) (R.abs (R.ofQ a + -x) + R.abs b)) : R.Le (R.ofQ a + R.ofQ m) x := by
  have e : R.Eqv (R.abs (R.ofQ a + -x) + R.abs b) (x + -R.ofQ a) :=
    R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ a, x] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)) (R.eqv_trans (R.abs_neg_eqv _)
        (R.abs_of_nonneg (R.sub_nonneg hax)))) (R.eqv_trans (R.abs_respects hb) (R.eqv_trans (R.abs_of_nonneg (R.le_refl _))
          (R.eqv_refl _)))) (R.add_zero0 _)
  exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.le_of_le_of_eqv h e))
    (RE.eqv [R.ofQ a, x] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc)

/-- `|a − x| + |b| ≥ m`, `b ≡ 0`, `x ≤ a` give `x + m ≤ a`. -/
theorem gapw_hi {a : Q} {x b : R} {m : Q} (hxa : R.Le x (R.ofQ a)) (hb : R.Eqv b (R.ofQ 0))
    (h : R.Le (R.ofQ m) (R.abs (R.ofQ a + -x) + R.abs b)) : R.Le (x + R.ofQ m) (R.ofQ a) := by
  have e : R.Eqv (R.abs (R.ofQ a + -x) + R.abs b) (R.ofQ a + -x) :=
    R.eqv_trans (R.add_respects (R.abs_of_nonneg (R.sub_nonneg hxa)) (R.eqv_trans (R.abs_respects hb)
      (R.abs_of_nonneg (R.le_refl _)))) (R.add_zero0 _)
  exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.le_of_le_of_eqv h e))
    (RE.eqv [R.ofQ a, x] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by qringc)

theorem clamp_sub_zero {a b : Q} {y : R} (h1 : R.Le (R.ofQ a) y) (h2 : R.Le y (R.ofQ b)) :
    R.Eqv (R.clampQ a b y + -y) (R.ofQ 0) :=
  R.eqv_trans (R.add_respects (R.clampQ_eqv h1 h2) (R.eqv_refl _))
    (RE.eqv [y] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)

/-! ## The rational reading -/

/-- The reading of `x` at precision `1/(n+1)`, clamped to `[−M, M]`. -/
def readQ (x : R) (n M : Nat) : Q := Q.max (Q.min (x.seq n) (mq M)) (-mq M)

theorem neg_mq_le (M : Nat) : Q.Le (-mq M) (mq M) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; omega

theorem readQ_le (x : R) (n M : Nat) : Q.Le (readQ x n M) (mq M) := by
  unfold readQ Q.max; split
  · exact neg_mq_le M
  · exact Q.min_le_right _ _

theorem readQ_abs (x : R) (n M : Nat) : Q.Le (Q.abs (readQ x n M)) (mq M) :=
  Q.abs_le_of_bounds (readQ_le x n M) (Q.le_max_right _ _)

theorem readQ_close {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (n : Nat) :
    R.Le (R.abs (R.ofQ (readQ x n M) + -x)) (R.ofQ (invSucc n)) := by
  have e : R.Eqv (R.clampQ (-mq M) (mq M) (R.ofQ (x.seq n))) (R.ofQ (readQ x n M)) := R.eqv_refl _
  have hc : R.Eqv (R.clampQ (-mq M) (mq M) x) x := R.clampQ_eqv (R.neg_le_of_abs_le hx) (R.le_trans (R.le_abs_self' _) hx)
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_symm e) (R.neg_respects (R.eqv_symm hc)))))
    (R.le_trans (R.abs_clampQ_sub _ _ _ _) (abs_seq_le x n))

/-! ## The `ZPt` of an interior zero -/

/-- The fine unit `u = 1/(8μ'+8)`: `1/(μ'+1) = 8u`, `1/(2μ'+2) = 4u`, `1/(4μ'+4) = 2u`. -/
theorem mu_eq_8u (μ' : Nat) : Q.Eqv (invSucc μ') (mq 8 * invSucc (8 * μ' + 7)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
theorem half_eq_4u (μ' : Nat) : Q.Eqv (invSucc (2 * μ' + 1)) (mq 4 * invSucc (8 * μ' + 7)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
theorem u_pos (μ' : Nat) : Q.Lt 0 (mq 3 * invSucc (8 * μ' + 7)) := by
  unfold Q.Lt mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

theorem Q.eqv_ring4 (x u : Q) : Q.Eqv (x + mq 3 * u) ((x + mq 7 * u) + -(mq 4 * u)) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
theorem Q.eqv_ring5 (x u : Q) : Q.Eqv (x + (mq 8 * u + -u)) (x + mq 7 * u) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
theorem Q.eqv_ring6 (x u : Q) : Q.Eqv (x + -(mq 8 * u + -u)) (x + -(mq 7 * u)) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
theorem Q.eqv_ring7 (x u : Q) : Q.Eqv ((x + -(mq 7 * u)) + mq 4 * u) (x + -(mq 3 * u)) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
theorem Q.eqv_ring8 (x u : Q) : Q.Eqv (x + -(mq 3 * u) + mq 3 * u) x := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem Q.neg_lt_zero {q : Q} (h : Q.Lt 0 q) : Q.Lt (-q) 0 := by
  unfold Q.Lt at *; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega

theorem R.add_commW (a b : R) : R.Eqv (a + b) (b + a) :=
  RE.eqv [a, b] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qringc

/-- `x + 7u ≤ p` gives `x < p − 4u` (for `u > 0`). -/
theorem Q.margin_lt {x p u : Q} (hu : Q.Lt 0 (mq 3 * u)) (h : Q.Le (x + mq 7 * u) p) : Q.Lt x (p + -(mq 4 * u)) :=
  Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (Q.eqv_ring3 x))) (Q.lt_of_lt_of_le
    (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _)) (Q.add_lt_add_of_lt_of_le hu (Q.le_refl x))) (Q.le_of_eqv (Q.add_comm _ _))))
    (Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_ring4 x u)) (Q.add_le_add h (Q.le_refl _)))

/-- `p ≤ x − 7u` gives `p + 4u < x`. -/
theorem Q.margin_lt' {x p u : Q} (hu : Q.Lt 0 (mq 3 * u)) (h : Q.Le p (x + -(mq 7 * u))) : Q.Lt (p + mq 4 * u) x :=
  Q.lt_of_le_of_lt (Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl _)) (Q.eqv_ring7 x u))
    (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _)) (Q.lt_of_lt_of_le
      (Q.add_lt_add_of_lt_of_le (Q.neg_lt_zero hu) (Q.le_refl x)) (Q.le_of_eqv (Q.zero_add_eqv x))))

theorem Q.read_lo_id (a : Q) (μ' : Nat) :
    Q.Eqv ((a + invSucc μ') + -invSucc (8 * μ' + 7)) (a + mq 7 * invSucc (8 * μ' + 7)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
theorem Q.read_hi_id (a : Q) (μ' : Nat) :
    Q.Eqv ((a + -invSucc μ') + invSucc (8 * μ' + 7)) (a + -(mq 7 * invSucc (8 * μ' + 7))) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

section OfMargin
variable {r : Rct} {M : Nat} (hM : r.Bd M) {w : Cx} (hw : r.In w) {μ' : Nat}
  (hmar : ∀ t, R.Le (R.ofQ (invSucc μ')) (norm (hp r.y1 r.x1 r.x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc μ')) (norm (hp r.y2 r.x1 r.x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc μ')) (norm (vp r.x1 r.y1 r.y2 t + -w)) ∧
    R.Le (R.ofQ (invSucc μ')) (norm (vp r.x2 r.y1 r.y2 t + -w)))

include hw hmar in
/-- The distances of `w` to the four sides are at least `1/(μ'+1)`. -/
theorem side_gaps :
    R.Le (R.ofQ r.x1 + R.ofQ (invSucc μ')) w.re ∧ R.Le (w.re + R.ofQ (invSucc μ')) (R.ofQ r.x2) ∧
    R.Le (R.ofQ r.y1 + R.ofQ (invSucc μ')) w.im ∧ R.Le (w.im + R.ofQ (invSucc μ')) (R.ofQ r.y2) := by
  have hL : R.Le (R.ofQ (invSucc μ')) (R.abs (R.ofQ r.x1 + -w.re) + R.abs (R.clampQ r.y1 r.y2 w.im + -w.im)) :=
    (hmar w.im).2.2.1
  have hR : R.Le (R.ofQ (invSucc μ')) (R.abs (R.ofQ r.x2 + -w.re) + R.abs (R.clampQ r.y1 r.y2 w.im + -w.im)) :=
    (hmar w.im).2.2.2
  have hB : R.Le (R.ofQ (invSucc μ')) (R.abs (R.clampQ r.x1 r.x2 w.re + -w.re) + R.abs (R.ofQ r.y1 + -w.im)) :=
    (hmar w.re).1
  have hT : R.Le (R.ofQ (invSucc μ')) (R.abs (R.clampQ r.x1 r.x2 w.re + -w.re) + R.abs (R.ofQ r.y2 + -w.im)) :=
    (hmar w.re).2.1
  exact ⟨gapw_lo hw.1.1 (clamp_sub_zero hw.2.1 hw.2.2) hL, gapw_hi hw.1.2 (clamp_sub_zero hw.2.1 hw.2.2) hR,
    gapw_lo hw.2.1 (clamp_sub_zero hw.1.1 hw.1.2) (R.le_of_le_of_eqv hB (R.add_commW _ _)),
    gapw_hi hw.2.2 (clamp_sub_zero hw.1.1 hw.1.2) (R.le_of_le_of_eqv hT (R.add_commW _ _))⟩

/-- `a + 8u ≤ x`, `|p − x| ≤ u` give `a + 7u ≤ p` (rationally). -/
theorem read_lo_q {a p : Q} {x : R} {μ' : Nat} (h : R.Le (R.ofQ a + R.ofQ (invSucc μ')) x)
    (hp : R.Le (R.abs (R.ofQ p + -x)) (R.ofQ (invSucc (8 * μ' + 7)))) :
    Q.Le (a + mq 7 * invSucc (8 * μ' + 7)) p := by
  have h1 : R.Le (x + -R.ofQ (invSucc (8 * μ' + 7))) (R.ofQ p) :=
    R.le_of_le_of_eqv (R.add_le_add (R.le_refl x) (R.neg_le_of_abs_le hp))
      (RE.eqv [x, R.ofQ p] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc)
  have h2 : R.Le ((R.ofQ a + R.ofQ (invSucc μ')) + -R.ofQ (invSucc (8 * μ' + 7))) (R.ofQ p) :=
    R.le_trans (R.add_le_add h (R.le_refl _)) h1
  exact R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.add_respects R.ofQ_add (negq _))
    (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.read_lo_id a μ'))))) h2)

/-- `x + 8u ≤ a`, `|p − x| ≤ u` give `p ≤ a − 7u`. -/
theorem read_hi_q {a p : Q} {x : R} {μ' : Nat} (h : R.Le (x + R.ofQ (invSucc μ')) (R.ofQ a))
    (hp : R.Le (R.abs (R.ofQ p + -x)) (R.ofQ (invSucc (8 * μ' + 7)))) :
    Q.Le p (a + -(mq 7 * invSucc (8 * μ' + 7))) := by
  have h1 : R.Le (R.ofQ p) (x + R.ofQ (invSucc (8 * μ' + 7))) :=
    R.le_of_eqv_of_le (RE.eqv [x, R.ofQ p] (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)
      (R.add_le_add (R.le_refl x) (R.le_trans (R.le_abs_self' _) hp))
  have h0 : R.Le x (R.ofQ a + -R.ofQ (invSucc μ')) :=
    R.le_of_eqv_of_le (RE.eqv [x, R.ofQ (invSucc μ')] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
      fun v => by qringc) (R.add_le_add h (R.le_refl _))
  have h2 : R.Le (R.ofQ p) ((R.ofQ a + -R.ofQ (invSucc μ')) + R.ofQ (invSucc (8 * μ' + 7))) :=
    R.le_trans h1 (R.add_le_add h0 (R.le_refl _))
  exact R.ofQ_le_reflect (R.le_of_le_of_eqv h2 (R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (negq _)) R.ofQ_add) (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.read_hi_id a μ')))))

theorem u_double (μ' : Nat) :
    Q.Eqv (invSucc (8 * μ' + 7) + invSucc (8 * μ' + 7)) (invSucc (2 * (2 * μ' + 1) + 1)) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

include hM hw hmar in
/-- **The `ZPt` data of an interior point `w` with margin `1/(μ'+1)`**: the approximant is the reading of `w` at
  precision `1/(8μ'+8)` (clamped to `[−M, M]`), `E₀ = 2μ'+1`, `δ = 1/(4μ'+4)`, `c' = 4μ'+3`. -/
def ZPt.ofMargin : ZPt r M :=
  have g := side_gaps hw hmar
  have cx := readQ_close (in_re_abs hM hw) (8 * μ' + 7)
  have cy := readQ_close (in_im_abs hM hw) (8 * μ' + 7)
  have e4 : Q.Eqv (mq 4 * invSucc (8 * μ' + 7)) (invSucc (2 * μ' + 1)) := Q.eqv_symm (half_eq_4u μ')
  { z := w, hz := hw, px := readQ w.re (8 * μ' + 7) M, py := readQ w.im (8 * μ' + 7) M, E0 := 2 * μ' + 1,
    δ := invSucc (2 * (2 * μ' + 1) + 1), c' := 2 * (2 * μ' + 1) + 1,
    hpx := readQ_abs _ _ _, hpy := readQ_abs _ _ _,
    hx1 := Q.lt_of_lt_of_le (Q.margin_lt (u_pos μ') (read_lo_q g.1 cx))
      (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.neg_respects e4))),
    hx2 := Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm e4))) (Q.margin_lt' (u_pos μ') (read_hi_q g.2.1 cx)),
    hy1 := Q.lt_of_lt_of_le (Q.margin_lt (u_pos μ') (read_lo_q g.2.2.1 cy))
      (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.neg_respects e4))),
    hy2 := Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm e4))) (Q.margin_lt' (u_pos μ') (read_hi_q g.2.2.2 cy)),
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) cx) (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) cy))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (u_double μ')))),
    hdc := Q.le_of_eqv (invSucc_double (2 * μ' + 1)) }

end OfMargin

end Cx

end TDLean.Constructive
