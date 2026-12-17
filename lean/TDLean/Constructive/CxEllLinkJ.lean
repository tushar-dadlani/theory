/-
  TDLean.Constructive.CxEllLinkJ -- **C3-4, the analytic link, part 5: the row integrals agree across
  the real axis** (step C4), choice-free.

  * generic interval estimates: an integral over `[a, b]` of a function bounded **on `[a, b]`** only
    (`Cx.intI_small`, through the clamp `t ↦ g(clamp_{[a,b]} t)`), and of a difference
    (`Cx.intI_diff_small`);
  * **`Cx.per_cross`**: for `1`-periodic `g₊, g₋` bounded by `C` near the integers and with
    `‖g₊ − g₋‖ ≤ 1/(j+1)` on `[ε, 1 − ε]`, `‖∫₀¹ g₊ − ∫₀¹ g₋‖ ≤ 8Cε + 2/(j+1)`;
  * strips avoiding the lattice above and below the real axis (`Cx.strip_pos`, `Cx.strip_neg`), and
    rows `u ± iv` with `u ∈ [ε, 1 − ε]`, `|v| ≤ 1/2` off the lattice with rate `ε` (`Cx.la_mid`);
  * **`Cx.lnkA_cross`** (C4): `A_n(1/2) = A_n(−1/2)` — by C1 both equal `A_n(±δ)`, and as `δ → 0`
    the rows `±δ` merge: near the integers `G_n` is bounded (`Cx.lnkG_bd0`), elsewhere it is uniformly
    continuous (`Cx.lnkDM_uc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLinkN
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Integrals of functions bounded on the interval only -/

theorem lnk_abs_btw2 {c : R} {a b : Q} (h1 : R.Le (R.ofQ a) c) (h2 : R.Le c (R.ofQ b))
    (ha : Q.Le (Q.abs a) (mq 2)) (hb : Q.Le (Q.abs b) (mq 2)) : R.Le (R.abs c) (R.ofQ (mq 2)) :=
  R.abs_le_of_both (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (R.ofQ_le hb)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
      (R.ofQ_le ha))))

theorem lnk_uci_clamp {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 2 ω) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq 2)) (hb : Q.Le (Q.abs b) (mq 2)) :
    UCI (fun t => g (R.clampQ a b t)) 2 ω := fun k x y _ _ hxy =>
  hg k _ _ (lnk_abs_btw2 (R.clampQ_lo _ _ _) (R.clampQ_hi hab _) ha hb)
    (lnk_abs_btw2 (R.clampQ_lo _ _ _) (R.clampQ_hi hab _) ha hb) (R.le_trans (R.abs_clampQ_sub _ _ _ _) hxy)

/-- **An integral over `[a, b]` of a function bounded by `c` on `[a, b]`.** -/
theorem intI_small {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 2 ω) (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y))
    {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq 2)) (hb : Q.Le (Q.abs b) (mq 2)) {c w : Q}
    (hc : Q.Le 0 c) (hw : Q.Le (Q.abs (b - a)) w)
    (hB : ∀ t, R.Le (R.ofQ a) t → R.Le t (R.ofQ b) → R.Le (norm (g t)) (R.ofQ c)) :
    R.Le (norm (intI g hg ha hb)) (R.ofQ (c * w + c * w)) := by
  have hg' := lnk_uci_clamp hg hab ha hb
  have e : Eqv (intI g hg ha hb) (intI _ hg' ha hb) :=
    intI_congr_on hg hg' ha hb ha hb hab fun q h1 h2 =>
      hge _ _ (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))
  have bd := intI_bound hg' ha hb hc fun y _ => hB _ (R.clampQ_lo _ _ _) (R.clampQ_hi hab _)
  have hcw : Q.Le (c * Q.abs (b - a)) (c * w) := Q.mul_le_mul hc (Q.le_refl _) (Q.abs_nonneg _) hw
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans bd (R.ofQ_le (Q.add_le_add hcw hcw)))

theorem intI_sub {g1 g2 : R → Cx} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 2 ω1) (h2 : UCI g2 2 ω2) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq 2)) (hb : Q.Le (Q.abs b) (mq 2)) :
    Eqv (intI g1 h1 ha hb + -intI g2 h2 ha hb) (intI (fun x => g1 x + -g2 x) (uci_add h1 (uci_neg h2)) ha hb) :=
  eqv_symm (eqv_trans (intI_add h1 (uci_neg h2) _ ha hb) (add_respects (eqv_refl _) (intI_neg h2 _ ha hb)))

/-- **The integral of a difference that is small on `[a, b]`.** -/
theorem intI_diff_small {g1 g2 : R → Cx} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 2 ω1) (h2 : UCI g2 2 ω2)
    (he1 : ∀ x y, R.Eqv x y → Eqv (g1 x) (g1 y)) (he2 : ∀ x y, R.Eqv x y → Eqv (g2 x) (g2 y))
    {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq 2)) (hb : Q.Le (Q.abs b) (mq 2)) {c w : Q}
    (hc : Q.Le 0 c) (hw : Q.Le (Q.abs (b - a)) w)
    (hB : ∀ t, R.Le (R.ofQ a) t → R.Le t (R.ofQ b) → R.Le (norm (g1 t + -g2 t)) (R.ofQ c)) :
    R.Le (norm (intI g1 h1 ha hb + -intI g2 h2 ha hb)) (R.ofQ (c * w + c * w)) :=
  R.le_of_eqv_of_le (norm_respects (intI_sub h1 h2 ha hb)) (intI_small _ (fun x y e =>
    add_respects (he1 x y e) (neg_respects (he2 x y e))) hab ha hb hc hw hB)

/-! ## Crossing a period with two singular ends -/

theorem lnk_q_eps0 (e : Nat) : Q.Le 0 (invSucc e) := invSucc_nonneg e

theorem lnk_e2 (e : Nat) (he : 3 ≤ e) : (3 : Int) * 3 ≤ (e : Int) ^ 2 := by
  have h3 : (3 : Int) ≤ e := by omega
  have := Int.mul_le_mul h3 h3 (by omega) (by omega)
  rw [show (e : Int) ^ 2 = e * e by iring]; exact this

theorem lnk_q_le1 (e : Nat) (he : 3 ≤ e) : Q.Le (invSucc e) (1 + -invSucc e) := by
  have h9 := lnk_e2 e he
  unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem lnk_q_lt1 (e : Nat) (he : 3 ≤ e) : Q.Lt (invSucc e) (1 + -invSucc e) := by
  have h9 := lnk_e2 e he
  unfold Q.Lt; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem lnk_q_lt_one (e : Nat) (he : 3 ≤ e) : Q.Lt (invSucc e) 1 := by
  unfold Q.Lt invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem lnk_q_nn1 (e : Nat) : Q.Le 0 (1 + -invSucc e) := by
  unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem lnk_q_pos (e : Nat) : Q.Lt 0 (invSucc e) := by
  unfold Q.Lt invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem lnk_q_ltb (e : Nat) : Q.Lt (1 + -invSucc e) 1 := by
  unfold Q.Lt; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem lnk_q_abs_e (e : Nat) : Q.Le (Q.abs (invSucc e)) (mq 2) := by
  unfold Q.Le Q.abs invSucc mq ofInt; simp only []; push_cast; omega

theorem lnk_q_abs_1e (e : Nat) : Q.Le (Q.abs (1 + -invSucc e)) (mq 2) :=
  per_qabs (lnk_q_nn1 e) (by
    unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast;
      iring_nf; omega)

theorem lnk_w1 (e : Nat) : Q.Le (Q.abs (invSucc e - 0)) (invSucc e) := by
  refine Q.le_trans (abs_side_le (invSucc_nonneg e)) (Q.le_of_eqv_of_le ?_ (Q.le_refl _))
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem lnk_w2 (e : Nat) (he : 3 ≤ e) : Q.Le (Q.abs ((1 + -invSucc e) - invSucc e)) 1 := by
  refine Q.le_trans (abs_side_le (lnk_q_le1 e he)) ?_
  unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem lnk_w3 (e : Nat) : Q.Le (Q.abs (1 - (1 + -invSucc e))) (invSucc e) := by
  refine Q.le_trans (abs_side_le (Q.le_of_lt (lnk_q_ltb e))) (Q.le_of_eqv_of_le ?_ (Q.le_refl _))
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lnk_cross_alg (P1 M1 Q1 P2 M2 Q2 : Cx) :
    Eqv ((P1 + (M1 + Q1)) + -(P2 + (M2 + Q2))) ((P1 + -P2) + (M1 + -M2) + (Q1 + -Q2)) :=
  CE.eqv [P1, M1, Q1, P2, M2, Q2]
    (e1 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.neg (.add (.var 3) (.add (.var 4) (.var 5)))))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 3))) (.add (.var 1) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 5))))
    (fun v => by cering) (fun v => by cering)

theorem lnk_n4 (A B : Cx) : R.Le (norm (A + -B)) (norm A + norm B) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _)))

section cross
variable {gp gm : R → Cx} {ωp ωm : Nat → Nat} (hp : UCI gp 2 ωp) (hm : UCI gm 2 ωm)
  (hep : ∀ x y, R.Eqv x y → Eqv (gp x) (gp y)) (hem : ∀ x y, R.Eqv x y → Eqv (gm x) (gm y))
  (hpp : ∀ x, Eqv (gp (x + R.ofQ 1)) (gp x)) (hpm : ∀ x, Eqv (gm (x + R.ofQ 1)) (gm x))
  {e : Nat} (he : 3 ≤ e) {C : Nat} {c : Q} (hc : Q.Le 0 c)
  (bp : ∀ t, R.Le (R.ofQ (-invSucc e)) t → R.Le t (R.ofQ (invSucc e)) → R.Le (norm (gp t)) (R.ofQ (mq C)))
  (bm : ∀ t, R.Le (R.ofQ (-invSucc e)) t → R.Le t (R.ofQ (invSucc e)) → R.Le (norm (gm t)) (R.ofQ (mq C)))
  (bd : ∀ t, R.Le (R.ofQ (invSucc e)) t → R.Le t (R.ofQ (1 + -invSucc e)) → R.Le (norm (gp t + -gm t)) (R.ofQ c))

theorem lnk_q_neg_le (e : Nat) : Q.Le (-invSucc e) 0 := by
  unfold Q.Le invSucc; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; omega

theorem lnk_shift1 {t : R} {e : Nat} (h1 : R.Le (R.ofQ (1 + -invSucc e)) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (R.ofQ (-invSucc e)) (t + -R.ofQ 1) ∧ R.Le (t + -R.ofQ 1) (R.ofQ (invSucc e)) := by
  constructor
  · refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add h1 (R.le_refl _))
    exact RE.eqv [] (e1 := .const (-invSucc e)) (e2 := .add (.const (1 + -invSucc e)) (.neg (.const 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (invSucc_nonneg e)))
    exact RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by qrell

include hpp hep bp in
theorem lnk_bp1 (t : R) (h1 : R.Le (R.ofQ (1 + -invSucc e)) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (norm (gp t)) (R.ofQ (mq C)) := by
  obtain ⟨s1, s2⟩ := lnk_shift1 h1 h2
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (hep _ _ ?_) (hpp _))) (bp _ s1 s2)
  exact RE.eqv [t] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) fun v => by qrell

include he hp hm hep hem hpp hpm hc bp bm bd in
/-- **Crossing a period**: `‖∫₀¹ g₊ − ∫₀¹ g₋‖ ≤ 8Cε + 2c`. -/
theorem per_cross :
    R.Le (norm (intI gp hp per_qa0 per_qa1 + -intI gm hm per_qa0 per_qa1))
      (R.ofQ ((mq C * invSucc e + mq C * invSucc e) + (mq C * invSucc e + mq C * invSucc e) +
        (c * 1 + c * 1) + ((mq C * invSucc e + mq C * invSucc e) + (mq C * invSucc e + mq C * invSucc e)))) := by
  have a1 := lnk_q_abs_e e
  have a2 := lnk_q_abs_1e e
  have s1p := intI_split hp hep per_qa0 a1 per_qa1 (lnk_q_pos e) (lnk_q_lt_one e he)
  have s2p := intI_split hp hep a1 a2 per_qa1 (lnk_q_lt1 e he) (lnk_q_ltb e)
  have s1m := intI_split hm hem per_qa0 a1 per_qa1 (lnk_q_pos e) (lnk_q_lt_one e he)
  have s2m := intI_split hm hem a1 a2 per_qa1 (lnk_q_lt1 e he) (lnk_q_ltb e)
  have E := eqv_trans (add_respects (eqv_trans s1p (add_respects (eqv_refl _) s2p))
    (neg_respects (eqv_trans s1m (add_respects (eqv_refl _) s2m)))) (lnk_cross_alg _ _ _ _ _ _)
  have hb0 : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (invSucc e)) → R.Le (R.ofQ (-invSucc e)) t :=
    fun t h _ => R.le_trans (R.ofQ_le (lnk_q_neg_le e)) h
  have P1 := intI_small hp hep (invSucc_nonneg e) per_qa0 a1 (ofInt_nonneg C) (lnk_w1 e)
    fun t h1 h2 => bp t (hb0 t h1 h2) h2
  have P2 := intI_small hm hem (invSucc_nonneg e) per_qa0 a1 (ofInt_nonneg C) (lnk_w1 e)
    fun t h1 h2 => bm t (hb0 t h1 h2) h2
  have Q1 := intI_small hp hep (Q.le_of_lt (lnk_q_ltb e)) a2 per_qa1 (ofInt_nonneg C) (lnk_w3 e)
    fun t h1 h2 => lnk_bp1 hep hpp bp t h1 h2
  have Q2 := intI_small hm hem (Q.le_of_lt (lnk_q_ltb e)) a2 per_qa1 (ofInt_nonneg C) (lnk_w3 e)
    fun t h1 h2 => lnk_bp1 hem hpm bm t h1 h2
  have M := intI_diff_small hp hm hep hem (lnk_q_le1 e he) a1 a2 hc (lnk_w2 e he) bd
  refine R.le_of_eqv_of_le (norm_respects E) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (norm_add_le _ _) (lnk_n4 _ _)) ?_))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_trans (lnk_n4 _ _) (R.add_le_add P1 P2)) M)
    (R.add_le_add Q1 Q2)) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.add_respects (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)
    (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)

end cross

/-! ## Strips above and below the real axis -/

theorem lnk_qa0 (y : Q) : Q.Eqv (y + ofInt 0) y := by
  unfold Q.Eqv ofInt; simp only [add_num, add_den]; push_cast; iring

theorem lnk_ib_nn {b : Int} (hb : 0 ≤ b) : Q.Le (ofInt 0) (ofInt b) := by
  unfold Q.Le ofInt; simp only []; omega

theorem lnk_ib_le {b c : Int} (hb : b ≤ c) : Q.Le (ofInt b) (ofInt c) := by
  unfold Q.Le ofInt; simp only []; omega

/-- A strip in the upper half of the period strip avoids the lattice. -/
theorem strip_pos {k : Nat} {y1 y2 : Q} (h1 : Q.Le (invSucc k) y1) (h2 : Q.Le (y2 + ofInt (-1)) (-invSucc k)) :
    StripOK k y1 y2 := fun b => by
  by_cases hb : 0 ≤ b
  · exact Or.inl (Q.le_trans h1 (Q.le_of_eqv_of_le (lnk_qa0 y1) (Q.add_le_add (Q.le_refl _) (lnk_ib_nn hb))))
  · exact Or.inr (Q.le_trans (Q.add_le_add (Q.le_refl _) (lnk_ib_le (by omega))) h2)

/-- A strip in the lower half of the period strip avoids the lattice. -/
theorem strip_neg {k : Nat} {y1 y2 : Q} (h1 : Q.Le (invSucc k) (y1 + ofInt 1)) (h2 : Q.Le y2 (-invSucc k)) :
    StripOK k y1 y2 := fun b => by
  by_cases hb : 1 ≤ b
  · exact Or.inl (Q.le_trans h1 (Q.add_le_add (Q.le_refl _) (lnk_ib_le hb)))
  · refine Or.inr (Q.le_trans ?_ h2)
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) (lnk_ib_le (show b ≤ 0 by omega)))
      (Q.le_of_eqv_of_le (Q.eqv_symm (lnk_qa0 y2)) (Q.le_refl _))

/-! ## Rows off the lattice away from the integers -/

theorem lnk_absge1 {x : R} {c : Q} (h : R.Le (R.ofQ c) x) : R.Le (R.ofQ c) (R.abs x) :=
  R.le_trans h (R.le_abs_self' _)

theorem lnk_absge2 {x : R} {c : Q} (h : R.Le x (R.ofQ (-c))) : R.Le (R.ofQ c) (R.abs x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const c) (e2 := .neg (.const (-c))) fun v => by qrell))
    (R.le_trans (R.neg_le_neg h) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))

theorem lnk_qe4 (e : Nat) (he : 3 ≤ e) : Q.Le (invSucc e) (invSucc 1) := invSucc_anti (by omega)

/-- **Rows `u + iv`, `u ∈ [ε, 1 − ε]`, `|v| ≤ 1/2`, are off the lattice with rate `ε`.** -/
theorem la_mid {e : Nat} (he : 3 ≤ e) {t v : R} (h1 : R.Le (R.ofQ (invSucc e)) t)
    (h2 : R.Le t (R.ofQ (1 + -invSucc e))) (hv : R.Le (R.abs v) (R.ofQ (invSucc 1))) : LA e ⟨t, v⟩ := by
  intro a b
  show R.Le (R.ofQ (invSucc e)) (R.abs (t + R.ofQ (ofInt a)) + R.abs (v + R.ofQ (ofInt b)))
  have hv1 : R.Le v (R.ofQ (invSucc 1)) := R.le_trans (R.le_abs_self' _) hv
  have hv2 : R.Le (-v) (R.ofQ (invSucc 1)) := R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) hv)
  have hR : ∀ X Y : R, R.Le (R.ofQ (invSucc e)) Y → R.Le (R.ofQ 0) X → R.Le (R.ofQ (invSucc e)) (X + Y) :=
    fun X Y hY hX => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc e)) (e2 := .add (.const 0)
      (.const (invSucc e))) fun v => by qrell)) (R.add_le_add hX hY)
  have hL : ∀ X Y : R, R.Le (R.ofQ (invSucc e)) X → R.Le (R.ofQ 0) Y → R.Le (R.ofQ (invSucc e)) (X + Y) :=
    fun X Y hX hY => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc e)) (e2 := .add (.const (invSucc e))
      (.const 0)) fun v => by qrell)) (R.add_le_add hX hY)
  by_cases hb : b = 0
  · subst hb
    refine hL _ _ ?_ (R.abs_nonneg _)
    by_cases ha : 0 ≤ a
    · refine lnk_absge1 (R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .var 0)
        (e2 := .add (.var 0) (.const (ofInt 0))) fun v => by qrell)) (R.add_le_add (R.le_refl _)
          (R.ofQ_le (lnk_ib_nn ha)))))
    · refine lnk_absge2 (R.le_trans (R.add_le_add h2 (R.ofQ_le (lnk_ib_le (show a ≤ -1 by omega))))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (1 + -invSucc e)) (.const (ofInt (-1))))
          (e2 := .const (-invSucc e)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, ofInt,
              show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))
  · refine hR _ _ (R.le_trans (R.ofQ_le (lnk_qe4 e he)) ?_) (R.abs_nonneg _)
    by_cases hb1 : 1 ≤ b
    · refine lnk_absge1 (R.le_trans ?_ (R.add_le_add (R.le_trans (R.neg_le_neg hv2) (R.le_of_eqv (RE.eqv [v]
        (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrell))) (R.ofQ_le (lnk_ib_le hb1))))
      exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.neg (.const (invSucc 1))) (.const (ofInt 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, ofInt]; decide)
    · refine lnk_absge2 (R.le_trans (R.add_le_add hv1 (R.ofQ_le (lnk_ib_le (show b ≤ -1 by omega)))) (R.le_of_eqv ?_))
      exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (ofInt (-1)))) (e2 := .const (-invSucc 1))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, ofInt]; decide

/-! ## C4: the row integrals agree across the real axis -/

theorem lnk_qX (C j e : Nat) (he : (C + 1) * (j + 1) + 3 = e) : Q.Le (mq C * invSucc e) (invSucc j) := by
  subst he
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring_nf; omega

theorem lnk_qfin (C j e : Nat) (he : (C + 1) * (j + 1) + 3 = e) :
    Q.Le ((mq C * invSucc e + mq C * invSucc e) + (mq C * invSucc e + mq C * invSucc e) +
        (invSucc j * 1 + invSucc j * 1) + ((mq C * invSucc e + mq C * invSucc e) + (mq C * invSucc e + mq C * invSucc e)))
      (0 + ofInt ((10 : Nat) : Int) * invSucc j) := by
  have hX := lnk_qX C j e he
  have h2 := Q.add_le_add hX hX
  have h4 := Q.add_le_add h2 h2
  refine Q.le_trans (Q.add_le_add (Q.add_le_add h4 (Q.le_refl _)) h4) (Q.le_of_eqv_of_le ?_ (Q.le_refl _))
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, ofInt, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lnk_qabs_n (d : Nat) : Q.Le (Q.abs (-invSucc d)) (invSucc d) := by
  unfold Q.Le Q.abs invSucc; simp only [neg_num, neg_den]; push_cast; omega

theorem lnk_qabs_p (d : Nat) : Q.Le (Q.abs (invSucc d)) (invSucc d) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg (invSucc_nonneg d))) (Q.le_refl _)

theorem lnk_qabs_1 {q : Q} {d : Nat} (h : Q.Le (Q.abs q) (invSucc d)) : Q.Le (Q.abs q) (mq 1) :=
  Q.le_trans h (by unfold Q.Le invSucc mq ofInt; simp only []; push_cast; omega)

theorem lnk_q_ee (e : Nat) (he : 3 ≤ e) : Q.Le (invSucc e + invSucc e) (invSucc 1) := by
  have h3 : (4 : Int) * (e + 1) ≤ (e + 1) * (e + 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  unfold Q.Le; simp only [add_num, add_den, invSucc]; push_cast; iring_nf; iring_nf at h3; omega

theorem lnk_rpt_nb {v : Q} {t : R} {X : Q} (ht : R.Le (R.abs t) (R.ofQ X)) {Y : Q} (hv : Q.Le (Q.abs v) Y) :
    R.Le (norm (rpt v t)) (R.ofQ (X + Y)) :=
  R.le_trans (R.add_le_add ht (R.ofQ_le hv)) (R.le_of_eqv R.ofQ_add)

theorem lnk_abs_sym {t : R} {e : Q} (h1 : R.Le (R.ofQ (-e)) t) (h2 : R.Le t (R.ofQ e)) : R.Le (R.abs t) (R.ofQ e) :=
  R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-e))) (e2 := .const e)
    fun v => by qrell)))

theorem lnk_q1e_le (e : Nat) : Q.Le (1 + -invSucc e) (mq 1) := by
  unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc, mq, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem lnk_qne_le (e : Nat) : Q.Le (-invSucc e) (mq 1) := by
  unfold Q.Le; simp only [neg_num, neg_den, invSucc, mq, ofInt]; push_cast; omega

theorem lnk_abs_01 {t : R} {e : Nat} (h1 : R.Le (R.ofQ (invSucc e)) t) (h2 : R.Le t (R.ofQ (1 + -invSucc e))) :
    R.Le (R.abs t) (R.ofQ (mq 1)) :=
  R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (lnk_q1e_le e)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (R.eqv_symm (lnk_negq _))) (R.ofQ_le (lnk_qne_le e))))

theorem lnk_dist_pm {d w : Nat} (hd : 2 * w + 1 ≤ d) (t : R) :
    R.Le (norm (rpt (invSucc d) t + -rpt (-invSucc d) t)) (R.ofQ (invSucc w)) := by
  show R.Le (R.abs (t + -t) + R.abs (R.ofQ (invSucc d) + -R.ofQ (-invSucc d))) _
  have e1 : R.Eqv (R.abs (t + -t)) (R.ofQ 0) :=
    R.eqv_trans (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrell))
      (R.abs_of_nonneg (R.le_refl _))
  have e2 : R.Eqv (R.ofQ (invSucc d) + -R.ofQ (-invSucc d)) (R.ofQ (invSucc d + invSucc d)) :=
    RE.eqv [] (e1 := .add (.const (invSucc d)) (.neg (.const (-invSucc d)))) (e2 := .const (invSucc d + invSucc d))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc]; push_cast; iring
  have hq : Q.Le (invSucc d + invSucc d) (invSucc w) :=
    Q.le_trans (Q.add_le_add (invSucc_anti hd) (invSucc_anti hd)) (Q.le_of_eqv_of_le (Q.eqv_symm (invSucc_double w))
      (Q.le_refl _))
  refine R.le_trans (R.le_of_eqv (R.add_respects e1 (R.eqv_trans (R.abs_respects e2) (R.abs_of_nonneg (R.ofQ_le
    (Q.add_nonneg (invSucc_nonneg d) (invSucc_nonneg d))))))) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hq))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (invSucc w))) (e2 := .const (invSucc w)) fun v => by qrell)))

/-- The core of C4, with the rates as parameters. -/
theorem lnk_cross_core (n : Int) {k1 k2 : Nat} (h1 : StripOK k1 (invSucc 1) (invSucc 1))
    (h2 : StripOK k2 (-invSucc 1) (-invSucc 1)) {ω1 ω2 : Nat → Nat}
    (g1 : UCI (lnkRw n k1 (invSucc 1) h1) 2 ω1) (g2 : UCI (lnkRw n k2 (-invSucc 1) h2) 2 ω2) {CG : Nat}
    (hCG : ∀ k z (hz : LA k z), R.Le (norm z) (R.ofQ (invSucc 1)) → R.Le (norm (lnkG n k z hz)) (R.ofQ (mq CG)))
    (j e : Nat) (he : (CG + 1) * (j + 1) + 3 = e) {ωM : Nat → Nat}
    (hωM : ∀ i z w (hz : LAB e 2 z) (hw : LAB e 2 w), R.Le (norm (z + -w)) (R.ofQ (invSucc (ωM i))) →
      R.Le (norm (lnkD e z hz.1 * lnkPh (-(2 * n + 1)) z + -(lnkD e w hw.1 * lnkPh (-(2 * n + 1)) w))) (R.ofQ (invSucc i)))
    (d : Nat) (hd : 2 * ωM j + 1 + e = d) :
    R.Le (norm (intI _ g1 per_qa0 per_qa1 + -intI _ g2 per_qa0 per_qa1))
      (R.ofQ 0 + R.ofQ (ofInt ((10 : Nat) : Int) * invSucc j)) := by
  have he3 : 3 ≤ e := by omega
  have hde : e ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hsP : StripOK d (invSucc d) (invSucc 1) := strip_pos (Q.le_refl _) (by
    unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc, ofInt]; push_cast; iring_nf; omega)
  have hsN : StripOK d (-invSucc 1) (-invSucc d) := strip_neg (by
    unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, invSucc, ofInt]; push_cast; iring_nf; omega) (Q.le_refl _)
  have hltP : Q.Lt (invSucc d) (invSucc 1) := by unfold Q.Lt invSucc; simp only []; push_cast; omega
  have hltN : Q.Lt (-invSucc 1) (-invSucc d) := by unfold Q.Lt invSucc; simp only [neg_num, neg_den]; push_cast; omega
  have aP := lnk_qabs_1 (lnk_qabs_p d)
  have aN := lnk_qabs_1 (lnk_qabs_n d)
  have a1 := lnk_qabs_1 (lnk_qabs_p 1)
  have an1 := lnk_qabs_1 (lnk_qabs_n 1)
  obtain ⟨ωp, gp⟩ := lnkRw_uci n (strip_lo (Q.le_of_lt hltP) hsP) aP
  obtain ⟨ωm, gm⟩ := lnkRw_uci n (strip_hi (Q.le_of_lt hltN) hsN) aN
  have g1' : UCI (lnkRw n d (invSucc 1) (strip_hi (Q.le_of_lt hltP) hsP)) 2 ω1 :=
    lnk_uci_congr g1 fun u => lnkG_congr n (eqv_refl _) _ _
  have g2' : UCI (lnkRw n d (-invSucc 1) (strip_lo (Q.le_of_lt hltN) hsN)) 2 ω2 :=
    lnk_uci_congr g2 fun u => lnkG_congr n (eqv_refl _) _ _
  have eP : Eqv (intI _ g1 per_qa0 per_qa1) (intI _ gp per_qa0 per_qa1) :=
    eqv_trans (intI_congr g1 g1' _ _ _ _ fun u => lnkG_congr n (eqv_refl _) _ _)
      (eqv_symm (lnkA_const n hltP hsP aP a1 gp g1'))
  have eN : Eqv (intI _ g2 per_qa0 per_qa1) (intI _ gm per_qa0 per_qa1) :=
    eqv_trans (intI_congr g2 g2' _ _ _ _ fun u => lnkG_congr n (eqv_refl _) _ _)
      (lnkA_const n hltN hsN an1 aN g2' gm)
  have hδe : Q.Le (invSucc d) (invSucc e) := invSucc_anti hde
  have hee := lnk_q_ee e he3
  have bp : ∀ t, R.Le (R.ofQ (-invSucc e)) t → R.Le t (R.ofQ (invSucc e)) →
      R.Le (norm (lnkRw n d (invSucc d) (strip_lo (Q.le_of_lt hltP) hsP) t)) (R.ofQ (mq CG)) := fun t t1 t2 =>
    hCG d _ _ (R.le_trans (lnk_rpt_nb (lnk_abs_sym t1 t2) (Q.le_trans (lnk_qabs_p d) hδe)) (R.ofQ_le hee))
  have bm : ∀ t, R.Le (R.ofQ (-invSucc e)) t → R.Le t (R.ofQ (invSucc e)) →
      R.Le (norm (lnkRw n d (-invSucc d) (strip_hi (Q.le_of_lt hltN) hsN) t)) (R.ofQ (mq CG)) := fun t t1 t2 =>
    hCG d _ _ (R.le_trans (lnk_rpt_nb (lnk_abs_sym t1 t2) (Q.le_trans (lnk_qabs_n d) hδe)) (R.ofQ_le hee))
  have hvq : ∀ v : Q, Q.Le (Q.abs v) (invSucc d) → R.Le (R.abs (R.ofQ v)) (R.ofQ (invSucc 1)) := fun _ hv =>
    R.ofQ_le (Q.le_trans hv (invSucc_anti (by omega)))
  have bd : ∀ t, R.Le (R.ofQ (invSucc e)) t → R.Le t (R.ofQ (1 + -invSucc e)) →
      R.Le (norm (lnkRw n d (invSucc d) (strip_lo (Q.le_of_lt hltP) hsP) t +
        -lnkRw n d (-invSucc d) (strip_hi (Q.le_of_lt hltN) hsN) t)) (R.ofQ (invSucc j)) := fun t t1 t2 => by
    have hz : LAB e 2 (rpt (invSucc d) t) := ⟨la_mid he3 t1 t2 (hvq _ (lnk_qabs_p d)),
      R.le_trans (lnk_rpt_nb (lnk_abs_01 t1 t2) (lnk_qabs_1 (lnk_qabs_p d))) (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; decide))⟩
    have hw : LAB e 2 (rpt (-invSucc d) t) := ⟨la_mid he3 t1 t2 (hvq _ (lnk_qabs_n d)),
      R.le_trans (lnk_rpt_nb (lnk_abs_01 t1 t2) (lnk_qabs_1 (lnk_qabs_n d))) (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; decide))⟩
    have r := hωM j _ _ hz hw (lnk_dist_pm (w := ωM j) (by omega) t)
    exact R.le_of_eqv_of_le (norm_respects (add_respects (lnkG_congr n (eqv_refl _) _ hz.1)
      (neg_respects (lnkG_congr n (eqv_refl _) _ hw.1)))) r
  have core := per_cross gp gm (fun _ _ h => lnkRw_respects n _ h) (fun _ _ h => lnkRw_respects n _ h)
    (lnkRw_per n _) (lnkRw_per n _) he3 (invSucc_nonneg j) bp bm bd
  refine R.le_of_eqv_of_le (norm_respects (add_respects eP (neg_respects eN))) (R.le_trans core
    (R.le_trans (R.ofQ_le (lnk_qfin CG j e he)) (R.le_of_eqv (R.eqv_symm R.ofQ_add))))

/-- **C4: `A_n(1/2) = A_n(−1/2)`** — the row integrals agree across the real axis. -/
theorem lnkA_cross (n : Int) {k1 k2 : Nat} (h1 : StripOK k1 (invSucc 1) (invSucc 1))
    (h2 : StripOK k2 (-invSucc 1) (-invSucc 1)) {ω1 ω2 : Nat → Nat}
    (g1 : UCI (lnkRw n k1 (invSucc 1) h1) 2 ω1) (g2 : UCI (lnkRw n k2 (-invSucc 1) h2) 2 ω2) :
    Eqv (intI _ g1 per_qa0 per_qa1) (intI _ g2 per_qa0 per_qa1) := by
  obtain ⟨CG, hCG⟩ := lnkG_bd0 n
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 10) fun j => ?_)
  obtain ⟨ωM, hωM⟩ := lnkDM_uc (lnkPEnt (-(2 * n + 1))) ((CG + 1) * (j + 1) + 3) 2
  exact lnk_cross_core n h1 h2 g1 g2 hCG j _ rfl hωM _ rfl

end Cx

end TDLean.Constructive
