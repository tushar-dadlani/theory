/-
  TDLean.Constructive.CxHurBox -- **W435: the boxes of the Hurwitz construction**.

  At scale `s = 1/(S+1)`, around a point `a` (read through `a_r = (Re a)_S`, `a_i = (Im a)_S`), the box
  `Cx.hbox B S L a` has its left edge at `a_r − (2B+2)s + i₁ s`, its right edge at `a_r + (B+1)s + i₂ s`, and likewise
  vertically, with `i₁, i₂, i₃, i₄ ≤ B` chosen by the data pigeonhole (`Cx.dpig`) away from the points of `L`
  (`|L| ≤ B`).  So:
  * `a` lies in the box (`Cx.hbox_in`), and the box lies within `a ± (2B+3)s` (`Cx.hbox_sub`);
  * **every point of the boundary is `1/(4S+4)` away from every point of `L`** (`Cx.hbox_edge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPigData
import TDLean.Constructive.CxRoucheSc
import TDLean.Constructive.CxZFModel
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- A pigeonhole position `y₀ + i/(S+1)`, `i ≤ B`. -/
def pgv (co : Cx → R) (B S : Nat) (y0 : Q) (L : List Cx) : Q := y0 + mq (dpig co B S (4 * S + 3) y0 L) * invSucc S

theorem qms_le {i B S : Nat} (h : i ≤ B) : Q.Le (mq i * invSucc S) (mq B * invSucc S) := by
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem qms_nonneg (i S : Nat) : Q.Le 0 (mq i * invSucc S) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem pgv_lo (co : Cx → R) (B S : Nat) (y0 : Q) (L : List Cx) : Q.Le y0 (pgv co B S y0 L) :=
  Q.le_add_of_nonneg_right (qms_nonneg _ _)

theorem pgv_hi (co : Cx → R) {B : Nat} (S : Nat) (y0 : Q) {L : List Cx} (hL : L.length ≤ B) :
    Q.Le (pgv co B S y0 L) (y0 + mq B * invSucc S) :=
  Q.add_le_add (Q.le_refl _) (qms_le (dpig_spec co (N := 4 * S + 3) y0 L hL).1)

theorem pgv_far (co : Cx → R) {B : Nat} (S : Nat) (y0 : Q) {L : List Cx} (hL : L.length ≤ B) :
    ∀ a, a ∈ L → R.Le (R.ofQ (invSucc (4 * S + 3))) (R.abs (co a + -R.ofQ (pgv co B S y0 L))) := fun a ha =>
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * S + 3)))
    (e2 := .add (.const (invSucc 1 * invSucc S)) (.neg (.const (invSucc (4 * S + 3))))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))
    ((dpig_spec co (N := 4 * S + 3) y0 L hL).2 a ha)

/-- The four edges. -/
abbrev hx1 (B S : Nat) (L : List Cx) (a : Cx) : Q := pgv (fun z => z.re) B S (a.re.seq S + -(mq (2 * B + 2) * invSucc S)) L
abbrev hx2 (B S : Nat) (L : List Cx) (a : Cx) : Q := pgv (fun z => z.re) B S (a.re.seq S + mq (B + 1) * invSucc S) L
abbrev hy1 (B S : Nat) (L : List Cx) (a : Cx) : Q := pgv (fun z => z.im) B S (a.im.seq S + -(mq (2 * B + 2) * invSucc S)) L
abbrev hy2 (B S : Nat) (L : List Cx) (a : Cx) : Q := pgv (fun z => z.im) B S (a.im.seq S + mq (B + 1) * invSucc S) L

theorem qneg_le' {q : Q} (h : Q.Le 0 q) : Q.Le (-q) q := by
  unfold Q.Le at h ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h ⊢
  have : 0 ≤ q.num * (q.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have e : -q.num * (q.den : Int) = -(q.num * q.den) := by iring
  omega

/-- `b − (2B+2)s + Bs + s ≤ b + (B+1)s`. -/
theorem q_gap (b : Q) (B S : Nat) :
    Q.Le ((b + -(mq (2 * B + 2) * invSucc S) + mq B * invSucc S) + invSucc S) (b + mq (B + 1) * invSucc S) := by
  refine Q.le_of_eqv_of_le (a := b + (-(mq (B + 1) * invSucc S))) ?_ (Q.add_le_add (Q.le_refl b) ?_)
  · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  · exact qneg_le' (qms_nonneg _ _)

theorem hlt_of {a b c : Q} (h : Q.Le (a + c) b) (hc : Q.Lt 0 c) : Q.Lt a b := Q.lt_of_lt_of_le (Q.lt_add_of_pos hc) h

theorem invSucc_pos' (S : Nat) : Q.Lt 0 (invSucc S) := by
  unfold Q.Lt invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem hx_lt (co : Cx → R) (B S : Nat) {L : List Cx} (hL : L.length ≤ B) (b : Q) :
    Q.Lt (pgv co B S (b + -(mq (2 * B + 2) * invSucc S)) L) (pgv co B S (b + mq (B + 1) * invSucc S) L) :=
  hlt_of (Q.le_trans (Q.add_le_add (pgv_hi _ S _ hL) (Q.le_refl _)) (Q.le_trans (q_gap b B S) (pgv_lo _ _ _ _ _)))
    (invSucc_pos' S)

/-- **The box** around `a` at scale `1/(S+1)`, edges away from `L`. -/
def hbox (B S : Nat) (L : List Cx) (hL : L.length ≤ B) (a : Cx) : Rct :=
  ⟨hx1 B S L a, hx2 B S L a, hy1 B S L a, hy2 B S L a, hx_lt _ B S hL _, hx_lt _ B S hL _⟩

macro "qeq" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; ring))

theorem qneg_mono {a b : Q} (h : Q.Le a b) : Q.Le (-b) (-a) := by
  unfold Q.Le at h ⊢; simp only [neg_num, neg_den]
  have e1 : -b.num * (a.den : Int) = -(b.num * a.den) := by iring
  have e2 : -a.num * (b.den : Int) = -(a.num * b.den) := by iring
  omega

theorem qadd_l (a : Q) {c d : Q} (h : Q.Le c d) : Q.Le (a + c) (a + d) := Q.add_le_add (Q.le_refl a) h

theorem qms_one {k : Nat} (S : Nat) (hk : 1 ≤ k) : Q.Le (invSucc S) (mq k * invSucc S) := by
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  have h := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ k by omega) (show (0 : Int) ≤ (S : Int) + 1 by omega)
  simp only [one_mul, mul_one] at h ⊢; rw [Int.mul_one]; exact h

section Edges
variable (co : Cx → R) {B : Nat} (S : Nat) {L : List Cx}

theorem e1_le (hL : L.length ≤ B) (x : Q) : Q.Le (pgv co B S (x + -(mq (2 * B + 2) * invSucc S)) L) (x + -invSucc S) :=
  Q.le_trans (pgv_hi co S _ hL) (Q.le_of_eqv_of_le (a := x + -(mq (B + 2) * invSucc S)) (by qeq)
    (qadd_l _ (qneg_mono (qms_one S (by omega)))))

theorem e1_ge (hL : L.length ≤ B) (x : Q) : Q.Le (x + -(mq (2 * B + 2) * invSucc S)) (pgv co B S (x + -(mq (2 * B + 2) * invSucc S)) L) :=
  pgv_lo co B S _ L

theorem e2_ge (hL : L.length ≤ B) (x : Q) : Q.Le (x + invSucc S) (pgv co B S (x + mq (B + 1) * invSucc S) L) :=
  Q.le_trans (qadd_l _ (qms_one S (by omega))) (pgv_lo co B S _ L)

theorem e2_le (hL : L.length ≤ B) (x : Q) : Q.Le (pgv co B S (x + mq (B + 1) * invSucc S) L) (x + mq (2 * B + 1) * invSucc S) :=
  Q.le_trans (pgv_hi co S _ hL) (Q.le_of_le_of_eqv (Q.le_refl _) (by qeq))

end Edges

/-- From `|y − y_S| ≤ 1/(S+1)`: `ofQ(y_S − s) ≤ y`. -/
theorem seq_lo' (y : R) (S : Nat) : R.Le (R.ofQ (y.seq S + -invSucc S)) y :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y.seq S + -invSucc S)) (e2 := .add (.const (y.seq S)) (.neg (.const (invSucc S))))
    fun _ => Q.eqv_refl _)) (R.lower_seq y S)

theorem seq_hi' (y : R) (S : Nat) : R.Le y (R.ofQ (y.seq S + invSucc S)) :=
  R.le_trans (R.upper_seq y S) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (y.seq S)) (.const (invSucc S)))
    (e2 := .const (y.seq S + invSucc S)) fun _ => Q.eqv_refl _))

/-- **`a` lies in its box.** -/
theorem hbox_in (B S : Nat) (L : List Cx) (hL : L.length ≤ B) (a : Cx) : (hbox B S L hL a).In a :=
  ⟨⟨R.le_trans (R.ofQ_le (e1_le _ S hL _)) (seq_lo' _ S), R.le_trans (seq_hi' _ S) (R.ofQ_le (e2_ge _ S hL _))⟩,
   ⟨R.le_trans (R.ofQ_le (e1_le _ S hL _)) (seq_lo' _ S), R.le_trans (seq_hi' _ S) (R.ofQ_le (e2_ge _ S hL _))⟩⟩

theorem sub_lo (y : R) (S k : Nat) : R.Le (y + -R.ofQ (mq (k + 1) * invSucc S)) (R.ofQ (y.seq S + -(mq k * invSucc S))) :=
  R.le_trans (R.add_le_add (seq_hi' y S) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (y.seq S + invSucc S)) (.neg (.const (mq (k + 1) * invSucc S))))
    (e2 := .const (y.seq S + -(mq k * invSucc S))) fun _ => by simp only [RE.ev]; qeq))

theorem sub_hi (y : R) (S k : Nat) : R.Le (R.ofQ (y.seq S + mq k * invSucc S)) (y + R.ofQ (mq (k + 1) * invSucc S)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y.seq S + mq k * invSucc S))
    (e2 := .add (.const (y.seq S + -invSucc S)) (.const (mq (k + 1) * invSucc S))) fun _ => by simp only [RE.ev]; qeq))
    (R.add_le_add (seq_lo' y S) (R.le_refl _))

/-- **The box lies within `a ± (2B+3)s`.** -/
theorem hbox_sub (B S : Nat) (L : List Cx) (hL : L.length ≤ B) (a : Cx) {z : Cx} (hz : (hbox B S L hL a).In z) :
    (R.Le (a.re + -R.ofQ (mq (2 * B + 2 + 1) * invSucc S)) z.re ∧ R.Le z.re (a.re + R.ofQ (mq (2 * B + 1 + 1) * invSucc S))) ∧
    (R.Le (a.im + -R.ofQ (mq (2 * B + 2 + 1) * invSucc S)) z.im ∧ R.Le z.im (a.im + R.ofQ (mq (2 * B + 1 + 1) * invSucc S))) :=
  ⟨⟨R.le_trans (sub_lo _ S _) (R.le_trans (R.ofQ_le (e1_ge _ S hL _)) hz.1.1),
    R.le_trans hz.1.2 (R.le_trans (R.ofQ_le (e2_le _ S hL _)) (sub_hi _ S _))⟩,
   ⟨R.le_trans (sub_lo _ S _) (R.le_trans (R.ofQ_le (e1_ge _ S hL _)) hz.2.1),
    R.le_trans hz.2.2 (R.le_trans (R.ofQ_le (e2_le _ S hL _)) (sub_hi _ S _))⟩⟩

theorem far_im {y : Q} {w : Cx} {g : Q} (h : R.Le (R.ofQ g) (R.abs (w.im + -R.ofQ y))) (x : R) :
    R.Le (R.ofQ g) (norm ((⟨x, R.ofQ y⟩ : Cx) + -w)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (R.abs_sub_comm' _ _)) (abs_im_le _))

theorem far_re {y : Q} {w : Cx} {g : Q} (h : R.Le (R.ofQ g) (R.abs (w.re + -R.ofQ y))) (x : R) :
    R.Le (R.ofQ g) (norm ((⟨R.ofQ y, x⟩ : Cx) + -w)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (R.abs_sub_comm' _ _)) (abs_re_le _))

/-- **The boundary keeps `1/(4S+4)` away from `L`.** -/
theorem hbox_edge (B S : Nat) (L : List Cx) (hL : L.length ≤ B) (a : Cx) (w : Cx) (hw : w ∈ L) (t : R) :
    R.Le (R.ofQ (invSucc (4 * S + 3))) (norm (hp (hbox B S L hL a).y1 (hbox B S L hL a).x1 (hbox B S L hL a).x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (4 * S + 3))) (norm (hp (hbox B S L hL a).y2 (hbox B S L hL a).x1 (hbox B S L hL a).x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (4 * S + 3))) (norm (vp (hbox B S L hL a).x1 (hbox B S L hL a).y1 (hbox B S L hL a).y2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (4 * S + 3))) (norm (vp (hbox B S L hL a).x2 (hbox B S L hL a).y1 (hbox B S L hL a).y2 t + -w)) :=
  ⟨far_im (pgv_far (fun z => z.im) S _ hL w hw) _, far_im (pgv_far (fun z => z.im) S _ hL w hw) _,
   far_re (pgv_far (fun z => z.re) S _ hL w hw) _, far_re (pgv_far (fun z => z.re) S _ hL w hw) _⟩

end Cx

end TDLean.Constructive
