/-
  TDLean.PureReal.CHurBox308 -- **H359: root counting by scaling and the box of the Hurwitz argument, with no axioms
  at all** (the parts of `TDLean.Constructive.CxRoucheSc` and `CxHurBox` that the Hurwitz chain uses): the scaled
  Rouché count (`C.rouche_count_sc2`), the window counts `C.wcount`, and the box around a point with sides at heights
  chosen by the data pigeonhole (`C.hbox`, `C.hbox_in`, `C.pgv_far`).

  Guards: `TDLean/Audit/PureRealWave459.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CBudget308
import TDLean.PureReal.CRouchePoly308
import TDLean.PureReal.CArgMul308
import TDLean.PureReal.CWindF308
import TDLean.PureReal.CUC

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxRoucheSc` -/

theorem peval_pder_pscale (c : C) : ∀ (p : List C) (x : C), Eqv (peval (pder (pscale c p)) x) (c * peval (pder p) x)
  | [], _ => eqv_symm (mul_zero_eqv _)
  | a :: p, x => eqv_trans (peval_pder_cons (c * a) (pscale c p) x) (eqv_trans (add_respects (peval_pscale c p x)
      (mul_respects (eqv_refl _) (peval_pder_pscale c p x))) (eqv_trans (pi3 _ _ _ _)
        (mul_respects (eqv_refl _) (eqv_symm (peval_pder_cons a p x)))))

/-- `(κP′) · kern₀(κP) = P′ · kern₀(P)` where both are bounded below. -/
theorem wF_scale {κ P P' Q' : C} {cP cK E1 E2 : Nat} (h1 : 2 * (2 * cP + 1) + 1 ≤ E1) (h2 : 2 * (2 * cK + 1) + 1 ≤ E2)
    (hP : R.Le (R.ofQ (invSucc cP)) (n1 P)) (hK : R.Le (R.ofQ (invSucc cK)) (n1 Q')) (hQ : Eqv Q' (κ * P))
    (ak : Apart0 κ) {D : C} (hD : Eqv D (κ * P')) :
    Eqv (D * kern 0 0 (E2 + 1) Q') (P' * kern 0 0 (E1 + 1) P) := by
  have hK' : R.Le (R.ofQ (invSucc cK)) (n1 (κ * P)) := R.le_trans hK (R.le_of_eqv (n1_respects hQ))
  have e1 : Eqv (kern 0 0 (E2 + 1) Q') (invA κ ak * invA P ⟨cP, hP⟩) :=
    eqv_trans (kern_respects 0 0 _ hQ) (eqv_trans (kern0_inv h2 hK') (inv_mul_split ak ⟨cP, hP⟩ ⟨cK, hK'⟩))
  exact eqv_trans (mul_respects hD e1) (eqv_trans (m4_alg _ _ _ _) (eqv_trans (mul_respects (mul_invA κ ak) (eqv_refl _))
    (eqv_trans (one_mul_eqv _) (mul_respects (eqv_refl _) (eqv_symm (kern0_inv h1 hP))))))

/-- **The winding number of `κ p`** is the number of roots of `p` inside. -/
theorem poly_count_sc {r : Rct} {M m c c' E' : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List C} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) {κ : C} (ak : Apart0 κ)
    (hlowK : BdLow r (pscale κ p) c') (hE : 2 * (2 * c' + 1) + 1 ≤ E') :
    Eqv (windI (polyHolo (pscale κ p) hM) (E' + 1) hM)
      (c2pi * ofR (R.ofQ (qn (poly_wind_lb hM hM1 hlen hlead hlow).1.1.length))) := by
  have hE0 : 2 * (2 * c + 1) + 1 ≤ 2 * (2 * c + 1) + 1 := Nat.le_refl _
  have key : ∀ x, R.Le (R.ofQ (invSucc c)) (n1 (peval p x)) → R.Le (R.ofQ (invSucc c')) (n1 (peval (pscale κ p) x)) →
      Eqv (wF (peval (pscale κ p)) (peval (pder (pscale κ p))) (E' + 1) x)
        (wF (peval p) (peval (pder p)) (2 * (2 * c + 1) + 1 + 1) x) :=
    fun x h1 h2 => wF_scale hE0 hE h1 h2 (peval_pscale κ p x) ak (peval_pder_pscale κ p x)
  refine eqv_trans (rint_congr_bd ((polyHolo (pscale κ p) hM).ucs (E' + 1)).2
    ((polyHolo p hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hM ?_ ?_) (poly_count hM hM1 hlen hlead hlow hE0)
  · intro y t hy
    rcases hy with rfl | rfl
    · exact key _ (hlow t).1 (hlowK t).1
    · exact key _ (hlow t).2.1 (hlowK t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact key _ (hlow t).2.2.1 (hlowK t).2.2.1
    · exact key _ (hlow t).2.2.2 (hlowK t).2.2.2

theorem low_of_scale {κ : C} (hκ : R.Le (n1 κ) (R.ofQ 1)) {p : List C} {x : C} {c : Nat}
    (h : R.Le (R.ofQ (invSucc c)) (n1 (peval (pscale κ p) x))) : R.Le (R.ofQ (invSucc c)) (n1 (peval p x)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (n1_respects (peval_pscale κ p x))) (R.le_trans (n1_mul_le _ _)
    (R.le_trans (R.mul_le_mul_right_r hκ (n1_nonneg _)) (R.le_of_eqv (RE.eqvQ [n1 (peval p x)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel))))))

theorem lowf_sc {r : Rct} {κ : C} (hκ : R.Le (n1 κ) (R.ofQ 1)) {p : List C} {c : Nat}
    (h : BdLow r (pscale κ p) c) : BdLow r p c := fun t =>
  ⟨low_of_scale hκ (h t).1, low_of_scale hκ (h t).2.1, low_of_scale hκ (h t).2.2.1, low_of_scale hκ (h t).2.2.2⟩

/-- **Rouché counting, both models rescaled**: monic `f`, `g`, `|κ_f|, |κ_g| ≤ 1`,
  `|κ_f f − κ_g g| + 1/(c+1) ≤ |κ_g g|` on `∂r` ⇒ the same number of roots of `f` and `g` inside `r`. -/
theorem rouche_count_sc2 {r : Rct} {M c mf mg : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {f g : List C}
    (hf : f.length = mf + 2) (hfl : Eqv (pcoef f (mf + 1)) (ofR (R.ofQ 1)))
    (hg : g.length = mg + 2) (hgl : Eqv (pcoef g (mg + 1)) (ofR (R.ofQ 1)))
    {κf κg : C} (af : Apart0 κf) (hκf : R.Le (n1 κf) (R.ofQ 1)) (ag : Apart0 κg) (hκg : R.Le (n1 κg) (R.ofQ 1))
    (hR : BdRou r (peval (pscale κf f)) (peval (pscale κg g)) c) :
    (poly_wind_lb hM hM1 hf hfl (lowf_sc hκf (rou_lowF hR))).1.1.length =
      (poly_wind_lb hM hM1 hg hgl (lowf_sc hκg (rou_lowG hR))).1.1.length := by
  have hE : 2 * (2 * c + 1) + 1 ≤ 2 * (2 * c + 1) + 1 := Nat.le_refl _
  have eF := poly_count_sc hM hM1 hf hfl (lowf_sc hκf (rou_lowF hR)) af (rou_lowF hR) hE
  have eG := poly_count_sc hM hM1 hg hgl (lowf_sc hκg (rou_lowG hR)) ag (rou_lowG hR) hE
  have eR := rouche (polyHolo (pscale κf f) hM) (polyHolo (pscale κg g) hM) hE hM hM1 hR
  have h0 : R.Le (n1 (c2pi * ofR (R.ofQ (qn (poly_wind_lb hM hM1 hf hfl (lowf_sc hκf (rou_lowF hR))).1.1.length)) +
      -(c2pi * ofR (R.ofQ (qn (poly_wind_lb hM hM1 hg hgl (lowf_sc hκg (rou_lowG hR))).1.1.length))))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (eqv_symm (eqv_trans (eqv_symm eR) eF)) (eqv_refl _))
      (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm eG))) (sub_self_zero _)))))
      (R.ofQ_le (by decide +kernel))
  exact Z.ofNat_inj (int_close h0)

/-! ## Every computed root is inside or outside -/

theorem wcount_cover {r : Rct} {E B M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) : ∀ (zs : List C)
    (hb : ∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w)) (hf : ∀ w, w ∈ zs → BdFar r E w) (w : C), w ∈ zs →
    w ∈ (wcount hM hM1 zs hb hf).1.1 ∨ w ∈ (wcount hM hM1 zs hb hf).1.2
  | [], _, _, _, h => nomatch h
  | a :: zs, hb, hf, w, h => by
    have ih := wcount_cover hM hM1 zs (fun w' hw' => hb w' (List.Mem.tail _ hw')) (fun w' hw' => hf w' (List.Mem.tail _ hw')) w
    unfold wcount
    dsimp only
    split
    · cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h' =>
        rcases ih h' with h1 | h2
        · exact Or.inl (List.Mem.tail _ h1)
        · exact Or.inr h2
    · cases h with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ h' =>
        rcases ih h' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.Mem.tail _ h2)

/-- **A root inside `r` makes the inside list non-empty.** -/
theorem ins_pos {r : Rct} {M m c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List C} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) {w : C}
    (hw : w ∈ (pfactor (m + 1) p hlen hlead).1) (hin : r.In w) : 1 ≤ (poly_wind_lb hM hM1 hlen hlead hlow).1.1.length := by
  have hc := wcount_cover hM hM1 _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow) w hw
  have hs := (poly_wind_lb hM hM1 hlen hlead hlow).2
  rcases hc with h1 | h2
  · exact List.length_pos_of_mem h1
  · exact absurd hin (hs.2.2.1 w h2).1

/-- Members of the inside list are computed roots inside `r`. -/
theorem ins_mem {r : Rct} {M m c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List C} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) {w : C}
    (hw : w ∈ (poly_wind_lb hM hM1 hlen hlead hlow).1.1) : w ∈ (pfactor (m + 1) p hlen hlead).1 ∧ r.In w :=
  (wcount hM hM1 _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow)).2.2.1 w hw

/-- The first computed root inside `r` (data). -/
def insHead : List C → C
  | [] => ofR (R.ofQ 0)
  | a :: _ => a

theorem insHead_mem : ∀ {L : List C}, 1 ≤ L.length → insHead L ∈ L
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | _ :: _, _ => List.Mem.head _


/-! ## From `CxHurBox` -/

/-- A pigeonhole position `y₀ + i/(S+1)`, `i ≤ B`. -/
def pgv (co : C → R) (B S : Nat) (y0 : Q) (L : List C) : Q := y0 + qn (dpig co B S (4 * S + 3) y0 L) * invSucc S

theorem qms_le {i B S : Nat} (h : i ≤ B) : Q.Le (qn i * invSucc S) (qn B * invSucc S) :=
  Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of h) (Q.invSucc_nonneg _) (Q.le_refl _)

theorem qms_nonneg (i S : Nat) : Q.Le 0 (qn i * invSucc S) := Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)

theorem pgv_lo (co : C → R) (B S : Nat) (y0 : Q) (L : List C) : Q.Le y0 (pgv co B S y0 L) :=
  Q.le_add_of_nonneg_right (qms_nonneg _ _)

theorem pgv_hi (co : C → R) {B : Nat} (S : Nat) (y0 : Q) {L : List C} (hL : L.length ≤ B) :
    Q.Le (pgv co B S y0 L) (y0 + qn B * invSucc S) :=
  Q.add_le_add (Q.le_refl _) (qms_le (dpig_spec co (N := 4 * S + 3) y0 L hL).1)

theorem zhb_hurbox_re1  (S : Nat) :
    Q.Eqv (invSucc (4 * S + 3)) ((invSucc 1 * invSucc S) + (-(invSucc (4 * S + 3)))) := by pring

theorem pgv_far (co : C → R) {B : Nat} (S : Nat) (y0 : Q) {L : List C} (hL : L.length ≤ B) :
    ∀ a, a ∈ L → R.Le (R.ofQ (invSucc (4 * S + 3))) (R.abs (co a + -R.ofQ (pgv co B S y0 L))) := fun a ha =>
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * S + 3)))
    (e2 := .add (.const (invSucc 1 * invSucc S)) (.neg (.const (invSucc (4 * S + 3))))) fun v => zhb_hurbox_re1 S))
    ((dpig_spec co (N := 4 * S + 3) y0 L hL).2 a ha)

/-- The four edges. -/
abbrev hx1 (B S : Nat) (L : List C) (a : C) : Q := pgv (fun z => z.re) B S (a.re.seq S + -(qn (2 * B + 2) * invSucc S)) L
abbrev hx2 (B S : Nat) (L : List C) (a : C) : Q := pgv (fun z => z.re) B S (a.re.seq S + qn (B + 1) * invSucc S) L
abbrev hy1 (B S : Nat) (L : List C) (a : C) : Q := pgv (fun z => z.im) B S (a.im.seq S + -(qn (2 * B + 2) * invSucc S)) L
abbrev hy2 (B S : Nat) (L : List C) (a : C) : Q := pgv (fun z => z.im) B S (a.im.seq S + qn (B + 1) * invSucc S) L

theorem qneg_mono {a b : Q} (h : Q.Le a b) : Q.Le (-b) (-a) :=
  Q.le_of_eqv_of_le (show Q.Eqv (a + (-a + -b)) (-b) by pring) (Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl (-a + -b)))
    (show Q.Eqv (b + (-a + -b)) (-a) by pring))

theorem qneg_le' {q : Q} (h : Q.Le 0 q) : Q.Le (-q) q :=
  Q.le_trans (Q.le_of_le_of_eqv (qneg_mono h) (show Q.Eqv (-0) 0 by decide)) h

/-- `b − (2B+2)s + Bs + s ≤ b + (B+1)s`. -/
theorem q_gap (b : Q) (B S : Nat) :
    Q.Le ((b + -(qn (2 * B + 2) * invSucc S) + qn B * invSucc S) + invSucc S) (b + qn (B + 1) * invSucc S) := by
  refine Q.le_of_eqv_of_le (a := b + (-(qn (B + 1) * invSucc S))) ?_ (Q.add_le_add (Q.le_refl b) ?_)
  · generalize invSucc S = I; pring
  · exact qneg_le' (qms_nonneg _ _)

theorem hlt_of {a b c : Q} (h : Q.Le (a + c) b) (hc : Q.Lt 0 c) : Q.Lt a b := Q.lt_of_lt_of_le (Q.lt_add_of_pos hc) h

theorem hx_lt (co : C → R) (B S : Nat) {L : List C} (hL : L.length ≤ B) (b : Q) :
    Q.Lt (pgv co B S (b + -(qn (2 * B + 2) * invSucc S)) L) (pgv co B S (b + qn (B + 1) * invSucc S) L) :=
  hlt_of (Q.le_trans (Q.add_le_add (pgv_hi _ S _ hL) (Q.le_refl _)) (Q.le_trans (q_gap b B S) (pgv_lo _ _ _ _ _)))
    (Q.invSucc_pos S)

/-- **The box** around `a` at scale `1/(S+1)`, edges away from `L`. -/
def hbox (B S : Nat) (L : List C) (hL : L.length ≤ B) (a : C) : Rct :=
  ⟨hx1 B S L a, hx2 B S L a, hy1 B S L a, hy2 B S L a, hx_lt _ B S hL _, hx_lt _ B S hL _⟩




theorem qms_one {k : Nat} (S : Nat) (hk : 1 ≤ k) : Q.Le (invSucc S) (qn k * invSucc S) :=
  Q.le_of_eqv_of_le (show Q.Eqv (qn 1 * invSucc S) (invSucc S) by generalize invSucc S = I; pring)
    (Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of hk) (Q.invSucc_nonneg _) (Q.le_refl _))

section Edges
variable (co : C → R) {B : Nat} (S : Nat) {L : List C}

theorem e1_le (hL : L.length ≤ B) (x : Q) : Q.Le (pgv co B S (x + -(qn (2 * B + 2) * invSucc S)) L) (x + -invSucc S) :=
  Q.le_trans (pgv_hi co S _ hL) (Q.le_of_eqv_of_le (a := x + -(qn (B + 2) * invSucc S)) (by pring)
    (Q.add_le_add (Q.le_refl _) (qneg_mono (qms_one S (Nat.le_add_left 1 _)))))

theorem e1_ge (hL : L.length ≤ B) (x : Q) : Q.Le (x + -(qn (2 * B + 2) * invSucc S)) (pgv co B S (x + -(qn (2 * B + 2) * invSucc S)) L) :=
  pgv_lo co B S _ L

theorem e2_ge (hL : L.length ≤ B) (x : Q) : Q.Le (x + invSucc S) (pgv co B S (x + qn (B + 1) * invSucc S) L) :=
  Q.le_trans (Q.add_le_add (Q.le_refl _) (qms_one S (Nat.le_add_left 1 _))) (pgv_lo co B S _ L)

theorem hb_e2_le (hL : L.length ≤ B) (x : Q) : Q.Le (pgv co B S (x + qn (B + 1) * invSucc S) L) (x + qn (2 * B + 1) * invSucc S) :=
  Q.le_trans (pgv_hi co S _ hL) (Q.le_of_le_of_eqv (Q.le_refl _) (by generalize invSucc S = I; pring))

end Edges

/-- From `|y − y_S| ≤ 1/(S+1)`: `ofQ(y_S − s) ≤ y`. -/
theorem seq_lo' (y : R) (S : Nat) : R.Le (R.ofQ (y.seq S + -invSucc S)) y :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y.seq S + -invSucc S)) (e2 := .add (.const (y.seq S)) (.neg (.const (invSucc S))))
    fun _ => Q.eqv_refl' _)) (R.lower_seq y S)

theorem seq_hi' (y : R) (S : Nat) : R.Le y (R.ofQ (y.seq S + invSucc S)) :=
  R.le_trans (R.upper_seq y S) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (y.seq S)) (.const (invSucc S)))
    (e2 := .const (y.seq S + invSucc S)) fun _ => Q.eqv_refl' _))

/-- **`a` lies in its box.** -/
theorem hbox_in (B S : Nat) (L : List C) (hL : L.length ≤ B) (a : C) : (hbox B S L hL a).In a :=
  ⟨⟨R.le_trans (R.ofQ_le (e1_le _ S hL _)) (seq_lo' _ S), R.le_trans (seq_hi' _ S) (R.ofQ_le (e2_ge _ S hL _))⟩,
   ⟨R.le_trans (R.ofQ_le (e1_le _ S hL _)) (seq_lo' _ S), R.le_trans (seq_hi' _ S) (R.ofQ_le (e2_ge _ S hL _))⟩⟩

theorem zhb_hurbox_re2 (y : R) (S k : Nat) :
    Q.Eqv ((y.seq S + invSucc S) + (-(qn (k + 1) * invSucc S))) (y.seq S + -(qn k * invSucc S)) := by pring

theorem sub_lo (y : R) (S k : Nat) : R.Le (y + -R.ofQ (qn (k + 1) * invSucc S)) (R.ofQ (y.seq S + -(qn k * invSucc S))) :=
  R.le_trans (R.add_le_add (seq_hi' y S) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (y.seq S + invSucc S)) (.neg (.const (qn (k + 1) * invSucc S))))
    (e2 := .const (y.seq S + -(qn k * invSucc S))) fun v => zhb_hurbox_re2 y S k))

theorem zhb_hurbox_re3 (y : R) (S k : Nat) :
    Q.Eqv (y.seq S + qn k * invSucc S) ((y.seq S + -invSucc S) + (qn (k + 1) * invSucc S)) := by pring

theorem sub_hi (y : R) (S k : Nat) : R.Le (R.ofQ (y.seq S + qn k * invSucc S)) (y + R.ofQ (qn (k + 1) * invSucc S)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y.seq S + qn k * invSucc S))
    (e2 := .add (.const (y.seq S + -invSucc S)) (.const (qn (k + 1) * invSucc S))) fun v => zhb_hurbox_re3 y S k))
    (R.add_le_add (seq_lo' y S) (R.le_refl _))

/-- **The box lies within `a ± (2B+3)s`.** -/
theorem hbox_sub (B S : Nat) (L : List C) (hL : L.length ≤ B) (a : C) {z : C} (hz : (hbox B S L hL a).In z) :
    (R.Le (a.re + -R.ofQ (qn (2 * B + 2 + 1) * invSucc S)) z.re ∧ R.Le z.re (a.re + R.ofQ (qn (2 * B + 1 + 1) * invSucc S))) ∧
    (R.Le (a.im + -R.ofQ (qn (2 * B + 2 + 1) * invSucc S)) z.im ∧ R.Le z.im (a.im + R.ofQ (qn (2 * B + 1 + 1) * invSucc S))) :=
  ⟨⟨R.le_trans (sub_lo _ S _) (R.le_trans (R.ofQ_le (e1_ge _ S hL _)) hz.1.1),
    R.le_trans hz.1.2 (R.le_trans (R.ofQ_le (hb_e2_le _ S hL _)) (sub_hi _ S _))⟩,
   ⟨R.le_trans (sub_lo _ S _) (R.le_trans (R.ofQ_le (e1_ge _ S hL _)) hz.2.1),
    R.le_trans hz.2.2 (R.le_trans (R.ofQ_le (hb_e2_le _ S hL _)) (sub_hi _ S _))⟩⟩

theorem far_im {y : Q} {w : C} {g : Q} (h : R.Le (R.ofQ g) (R.abs (w.im + -R.ofQ y))) (x : R) :
    R.Le (R.ofQ g) (n1 ((⟨x, R.ofQ y⟩ : C) + -w)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (R.abs_sub_comm' (R.ofQ y) w.im)) (abs_im_le ((⟨x, R.ofQ y⟩ : C) + -w)))

theorem far_re {y : Q} {w : C} {g : Q} (h : R.Le (R.ofQ g) (R.abs (w.re + -R.ofQ y))) (x : R) :
    R.Le (R.ofQ g) (n1 ((⟨R.ofQ y, x⟩ : C) + -w)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (R.abs_sub_comm' (R.ofQ y) w.re)) (abs_re_le ((⟨R.ofQ y, x⟩ : C) + -w)))

/-- **The boundary keeps `1/(4S+4)` away from `L`.** -/
theorem hbox_edge (B S : Nat) (L : List C) (hL : L.length ≤ B) (a : C) (w : C) (hw : w ∈ L) (t : R) :
    R.Le (R.ofQ (invSucc (4 * S + 3))) (n1 (hp (hbox B S L hL a).y1 (hbox B S L hL a).x1 (hbox B S L hL a).x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (4 * S + 3))) (n1 (hp (hbox B S L hL a).y2 (hbox B S L hL a).x1 (hbox B S L hL a).x2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (4 * S + 3))) (n1 (vp (hbox B S L hL a).x1 (hbox B S L hL a).y1 (hbox B S L hL a).y2 t + -w)) ∧
    R.Le (R.ofQ (invSucc (4 * S + 3))) (n1 (vp (hbox B S L hL a).x2 (hbox B S L hL a).y1 (hbox B S L hL a).y2 t + -w)) :=
  ⟨far_im (pgv_far (fun z => z.im) S _ hL w hw) _, far_im (pgv_far (fun z => z.im) S _ hL w hw) _,
   far_re (pgv_far (fun z => z.re) S _ hL w hw) _, far_re (pgv_far (fun z => z.re) S _ hL w hw) _⟩


end C

end TDLean.PureReal
