/-
  TDLean.Constructive.CxHurHolo -- **W440: pointwise apartness of a holomorphic function ⇒ uniform apartness near a point**.

  For `F` holomorphic on the Taylor disc of index `m'` around `z₀` (the hypotheses of `Cx.poly_approx2`, bound `X`) with
  `‖F(z₀)‖ ≥ 1/(z+1)`, in the coordinate `v = (z − z₀)(16m'+16)`:
  * for each gap index `F_g`, the rescaled monic model of degree `hbd + 1` (`Cx.hmP`), scale `κ = Cx.hmκ` and
    precision `e = 1/A(F_g)` satisfies the model bound (`Cx.hm_mod`) and, by `Cx.holo_pt` with the budget of
    `TDLean.Constructive.CxHoloBudget`, `‖κ P(x)‖ ≥ 2e` off its near roots (`Cx.hm_good`);
  * with `F_n = 8S_n + 7` this is a family of models for the Hurwitz construction (**`Cx.hurM`**, window `|Re|, |Im| ≤ 9/20`);
  * **`Cx.holo_dich`**: if `F` is pointwise apart from `0` on the window, then `‖F‖ ≥ 1/A(F₀)` on the square
    `|Re v|, |Im v| ≤ 1/5` -- either a near root of the first model is close, and `Cx.hurwitz_zero` produces an exact
    zero (impossible), or none is, and the model's lower bound applies.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoloBudget
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section HM
variable {F F' : Cx → Cx} {z0 : Cx} {m' : Nat} {ωF ωu : Nat → Nat} {BF BF' X : Nat}
  (hF : HasDerivOnD (DB z0 m') (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m' w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m' w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m' z → DS z0 m' w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m' w → R.Le (norm (F w)) (R.ofQ (mq X)))

/-- `F` in the coordinate `v`. -/
abbrev hGv (F : Cx → Cx) (z0 : Cx) (m' : Nat) (v : Cx) : Cx := F (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v)

/-- The rescaled model at gap index `Fg`. -/
abbrev hmP (z Fg : Nat) : List Cx :=
  presc (16 * m' + 15) (hbd Fg z X m' + 1) (mpoly (tcoef hFuc hFB) 0 (hbd Fg z X m' + 1))

abbrev hmκ (m' z X Fg : Nat) : Q := invSucc (kres 0 (16 * m' + 15) (hbd Fg z X m' + 1))

theorem hm_len (z Fg : Nat) : (hmP hFuc hFB z Fg).length = hbd Fg z X m' + 2 := resc_len _ _ _ _

theorem hm_lead (z Fg : Nat) : Eqv (pcoef (hmP hFuc hFB z Fg) (hbd Fg z X m' + 1)) (ofR (R.ofQ 1)) := resc_lead _ _ _ _

include hF hFe hF'e hBF hBF' in
/-- **The model bound** on `‖v‖ ≤ 4`. -/
theorem hm_mod (hX : 1 ≤ X) (z Fg : Nat) {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq 4))) :
    R.Le (norm (hGv F z0 m' v + -(ofR (R.ofQ (hmκ m' z X Fg)) * peval (hmP hFuc hFB z Fg) v)))
      (R.ofQ (invSucc (hbA Fg z X m' - 1))) :=
  R.le_trans (resc_model hF hFe hF'e hBF hBF' hFuc hFB 0 (hbd Fg z X m' + 1) hv)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _))
      (R.ofQ_le (hb_err Fg z X m' hX)))

theorem in_DS (m' : Nat) (z0 : Cx) {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq 4))) :
    DS z0 m' (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v) :=
  R.le_trans (R.le_of_eqv (norm_respects (zr_sub z0 _))) (R.le_trans (resc_norm m' hv) (R.ofQ_le (by
    unfold Q.Le rho invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; omega)))

theorem zr_zero (z0 : Cx) (c : Cx) : Eqv (z0 + c * ofR (R.ofQ 0)) z0 :=
  eqv_trans (add_respects (eqv_refl _) (mul_zero_eqv _))
    ⟨RE.eqv [z0.re] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc,
     RE.eqv [z0.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc⟩

include hF hFe hF'e hBF hBF' in
/-- **The model is bounded below off its near roots.** -/
theorem hm_good (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) (Fg : Nat) :
    ((pfactor (hbd Fg z X m' + 1) (hmP hFuc hFB z Fg) (hm_len hFuc hFB z Fg) (hm_lead hFuc hFB z Fg)).1.filter
      (nearB 15 τc)).length ≤ hbB z X ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ q910 * R.ofQ 1) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      (∀ a, a ∈ (pfactor (hbd Fg z X m' + 1) (hmP hFuc hFB z Fg) (hm_len hFuc hFB z Fg) (hm_lead hFuc hFB z Fg)).1.filter
        (nearB 15 τc) → R.Le (R.ofQ (invSucc Fg) * R.ofQ (invSucc Fg)) (normSq (x + -a))) →
      R.Le (R.ofQ (mq 2 * invSucc (hbA Fg z X m' - 1))) (norm (ofR (R.ofQ (hmκ m' z X Fg)) * peval (hmP hFuc hFB z Fg) x)) :=
  holo_pt (Gv := hGv F z0 m') (hm_len hFuc hFB z Fg) (hm_lead hFuc hFB z Fg) (Kη := kres 0 (16 * m' + 15) (hbd Fg z X m' + 1))
    (z := z) (X := X) (Ee := hbA Fg z X m' - 1) (B := hbB z X) (m := hbm Fg z X m') (K := hbK Fg z X m')
    (w := hbw Fg z X m') (L0 := hbL0 Fg z X m') (F := Fg)
    (fun v hv => hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z Fg hv)
    (fun v hv => hFB _ (in_DS m' z0 hv))
    (R.le_trans hg (R.le_of_eqv (norm_respects (hFe (eqv_symm (zr_zero z0 _))))))
    (hb_hE Fg z X m') (hb_hB z X) (hb_hM Fg z X m' hX) (hb_hKw Fg z X m') (hb_hw Fg z X m') (hb_hK Fg z X m' hX)
    (hb_hlam Fg z X m') (hb_hdom Fg z X m')

/-! ## The window and the family -/

def q920 : Q := ⟨9, 20, by decide⟩

/-- The window `|Re v|, |Im v| ≤ 9/20`. -/
def hWin : Rct := ⟨-q920, q920, -q920, q920, by unfold q920 Q.Lt; decide, by unfold q920 Q.Lt; decide⟩

theorem abs_le_win {y : R} (h1 : R.Le (R.ofQ (-q920)) y) (h2 : R.Le y (R.ofQ q920)) : R.Le (R.abs y) (R.ofQ q920) :=
  R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-q920))) (e2 := .const q920)
    fun _ => by simp only [RE.ev]; unfold q920 Q.Eqv; decide)))

theorem win_norm {x : Cx} (hx : hWin.In x) : R.Le (norm x) (R.ofQ q910 * R.ofQ 1) :=
  R.le_trans (R.add_le_add (abs_le_win hx.1.1 hx.1.2) (abs_le_win hx.2.1 hx.2.2))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q920) (.const q920)) (e2 := .mul (.const q910) (.const 1))
      fun _ => by simp only [RE.ev]; unfold q920 q910 Q.Eqv; decide))

theorem win_four {x : Cx} (hx : hWin.In x) : R.Le (norm x) (R.ofQ (mq 4)) :=
  R.le_trans (win_norm hx) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by unfold q910 Q.Le mq ofInt; decide)))

theorem sq_win {y : R} (h : R.Le (R.abs y) (R.ofQ q920)) : R.Le (y * y) (R.ofQ q920 * R.ofQ q920) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (abs_sq_eqv y))) (rmul_le2 h h (R.ofQ_le (by unfold q920 Q.Le; decide)) (R.abs_nonneg _))

theorem win_sq {x : Cx} (hx : hWin.In x) : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (sq_win (abs_le_win hx.1.1 hx.1.2))
    (sq_win (abs_le_win hx.2.1 hx.2.2)))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 2)) (.add (.mul (.const q920) (.const q920)) (.mul (.const q920) (.const q920))))
      (e2 := .const (mq 2 * (q920 * q920 + q920 * q920))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.ofQ_le (by unfold q920 q910 cfc Q.Le mq ofInt; decide)) (R.le_of_eqv (RE.eqv []
      (e1 := .const (q910 * q910 * cfc)) (e2 := .mul (.mul (.const q910) (.const q910)) (.const cfc)) fun _ => Q.eqv_refl _))))

/-- `‖w‖ ≥ 1/(4S+4) ⇒ |w|² ≥ 1/(8S+8)²`. -/
theorem gap_sq {S : Nat} {w : Cx} (h : R.Le (R.ofQ (invSucc (4 * S + 3))) (norm w)) :
    R.Le (R.ofQ (invSucc (8 * S + 7)) * R.ofQ (invSucc (8 * S + 7))) (normSq w) := by
  refine R.le_trans ?_ (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1))
    (rmul_le2 h h (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _)))) (normSq_ge_half w))
  refine R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (ofQ_mulE _ _)))))
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast
  have e : ((8 * (S : Int) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * (8 * (S : Int) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) =
      4 * ((4 * (S : Int) + 1 + 1 + 1 + 1) * (4 * (S : Int) + 1 + 1 + 1 + 1)) := by iring
  rw [Int.one_mul, Int.one_mul, e]
  have h0 : (0 : Int) ≤ (4 * (S : Int) + 1 + 1 + 1 + 1) * (4 * (S : Int) + 1 + 1 + 1 + 1) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-- The gap indices `F_n = 8S_n + 7`. -/
abbrev hFn (S0 n : Nat) : Nat := 8 * Sc S0 n + 7

theorem hFn_succ (S0 n : Nat) : hFn S0 (n + 1) = 2 * hFn S0 n + 1 := by
  show 8 * (2 * Sc S0 n + 1) + 7 = 2 * (8 * Sc S0 n + 7) + 1; iring

theorem sub_scale (z0 x y : Cx) (r : Q) (hr0 : Q.Le 0 r) (hr1 : Q.Le r 1) :
    R.Le (norm ((z0 + ofR (R.ofQ r) * x) + -(z0 + ofR (R.ofQ r) * y))) (norm (x + -y)) := by
  have e : Eqv ((z0 + ofR (R.ofQ r) * x) + -(z0 + ofR (R.ofQ r) * y)) (ofR (R.ofQ r) * (x + -y)) :=
    ⟨RE.eqv [z0.re, x.re, x.im, y.re, y.im] (e1 := .add (.add (.var 0) (.add (.mul (.const r) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
        (.neg (.add (.var 0) (.add (.mul (.const r) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))))
      (e2 := .add (.mul (.const r) (.add (.var 1) (.neg (.var 3)))) (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 4))))))
      fun v => by qrc,
     RE.eqv [z0.im, x.re, x.im, y.re, y.im] (e1 := .add (.add (.var 0) (.add (.mul (.const r) (.var 2)) (.mul (.const 0) (.var 1))))
        (.neg (.add (.var 0) (.add (.mul (.const r) (.var 4)) (.mul (.const 0) (.var 3))))))
      (e2 := .add (.mul (.const r) (.add (.var 2) (.neg (.var 4)))) (.mul (.const 0) (.add (.var 1) (.neg (.var 3)))))
      fun v => by qrc⟩
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects e) (norm_ofR_mulE _ _))) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hr0))) (R.ofQ_le hr1))
    (norm_nonneg _)) (R.le_of_eqv (RE.eqv [norm (x + -y)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))

include hF hFe hF'e hBF hBF' in
/-- **The Hurwitz family of a holomorphic function.** -/
def hurM (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) (S0 : Nat) : HurM (hGv F z0 m') where
  d n := hbd (hFn S0 n) z X m'
  P n := hmP hFuc hFB z (hFn S0 n)
  hlen n := hm_len hFuc hFB z _
  hlead n := hm_lead hFuc hFB z _
  κ n := hmκ m' z X (hFn S0 n)
  κpos n := invSucc_pos' _
  κle n := invSucc_le_one _
  E n := hbA (hFn S0 n) z X m' - 1
  Edbl n := by
    have h1 := hbA_dbl (hFn S0 n) z X m'
    have h2 := hbA_pos (hFn S0 n) z X m'
    rw [← hFn_succ] at h1; omega
  B := hbB z X
  Near n := (pfactor (hbd (hFn S0 n) z X m' + 1) (hmP hFuc hFB z (hFn S0 n)) (hm_len hFuc hFB z _) (hm_lead hFuc hFB z _)).1.filter
    (nearB 15 τc)
  nearLen n := (hm_good hF hFe hF'e hBF hBF' hFuc hFB hX hg (hFn S0 n)).1
  S0 := S0
  W := hWin
  MW := 1
  hMW := Nat.le_refl 1
  wx1 := by unfold hWin q920 Q.Le mq ofInt; decide
  wx2 := by unfold hWin q920 Q.Le mq ofInt; decide
  wy1 := by unfold hWin q920 Q.Le mq ofInt; decide
  wy2 := by unfold hWin q920 Q.Le mq ofInt; decide
  ω := ωu
  hU k x y hx hy hxy := hFuc k _ _ (in_DS m' z0 (win_four hx)) (in_DS m' z0 (win_four hy))
    (R.le_trans (sub_scale z0 x y _ (invSucc_nonneg _) (invSucc_le_one _)) hxy)
  hmod n x hx := hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z _ (win_four hx)
  hgood n x hx hf := (hm_good hF hFe hF'e hBF hBF' hFuc hFB hX hg (hFn S0 n)).2 x (win_norm hx) (win_sq hx)
    (fun a ha => gap_sq (hf a ha))

/-! ## The dichotomy -/

def q15 : Q := ⟨1, 5, by decide⟩

/-- The starting scale `S₀ = 16B + 27`. -/
abbrev hS0 (z X : Nat) : Nat := 16 * hbB z X + 27

theorem qabs_lo {q b : Q} (h : Q.Le (Q.abs q) b) : Q.Le (-b) q ∧ Q.Le q b := by
  unfold Q.Le Q.abs at *; simp only [neg_num, neg_den] at *
  have hA : (0 : Int) ≤ ((q.num.natAbs : Nat) : Int) * (b.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have e : -b.num * (q.den : Int) = -(b.num * q.den) := by iring
  rcases Int.natAbs_eq q.num with h1 | h1
  · have e2 : q.num * (b.den : Int) = ((q.num.natAbs : Nat) : Int) * b.den := by rw [← h1]
    have hB : (0 : Int) ≤ q.num * (b.den : Int) := by rw [e2]; exact hA
    constructor <;> omega
  · have e2 : q.num * (b.den : Int) = -(((q.num.natAbs : Nat) : Int) * b.den) := by
      have := congrArg (· * (b.den : Int)) h1; simp only at this; rw [this]; iring
    constructor <;> omega

/-- The room for the start: `b + τ + (4B+6)/(S₀+1) ≤ 9/20`. -/
theorem start_room (B : Nat) :
    Q.Le ((q15 + (invSucc (4 * (16 * B + 27) + 3) + invSucc (4 * (16 * B + 27) + 3))) + invSucc (4 * (16 * B + 27) + 3) +
      mq (4 * B + 6) * invSucc (16 * B + 27)) q920 := by
  have h1 : Q.Le (mq (16 * B + 27) * invSucc (4 * (16 * B + 27) + 3)) (invSucc 3) := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
  refine Q.le_of_eqv_of_le (a := q15 + mq (16 * B + 27) * invSucc (4 * (16 * B + 27) + 3)) (by unfold q15; qeq)
    (Q.le_trans (qadd_l _ h1) (by unfold q15 q920 Q.Le invSucc; decide))

/-- The closeness test for a near root, on rational approximations. -/
def hclose (S0 : Nat) (a : Cx) : Bool :=
  decide (Q.Le (Q.abs (a.re.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3)))) &&
  decide (Q.Le (Q.abs (a.im.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3))))

/-- A close root leaves room for the start inside the window (real part). -/
theorem close_lo {S0 B : Nat} (hS : S0 = 16 * B + 27) {y : R}
    (h : Q.Le (Q.abs (y.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3)))) :
    R.Le (R.ofQ (-q920)) (y + -R.ofQ (mq (4 * B + 6) * invSucc S0)) ∧
      R.Le (y + R.ofQ (mq (4 * B + 6) * invSucc S0)) (R.ofQ q920) := by
  subst hS
  have hb := qabs_lo h
  have hr := start_room B
  have l1 := seq_lo' y (4 * (16 * B + 27) + 3)
  have u1 := seq_hi' y (4 * (16 * B + 27) + 3)
  constructor
  · refine R.le_trans ?_ (R.add_le_add (R.le_trans (R.ofQ_le (Q.add_le_add hb.1 (Q.le_refl _))) l1) (R.le_refl _))
    refine R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (b' := (-(q15 + (invSucc (4 * (16 * B + 27) + 3) + invSucc (4 * (16 * B + 27) + 3))) +
      -invSucc (4 * (16 * B + 27) + 3)) + -(mq (4 * B + 6) * invSucc (16 * B + 27))) (qneg_mono hr) (by unfold q15; qeq))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .const _) (e2 := .add (.const (-(q15 + (invSucc (4 * (16 * B + 27) + 3) + invSucc (4 * (16 * B + 27) + 3))) +
      -invSucc (4 * (16 * B + 27) + 3))) (.neg (.const (mq (4 * B + 6) * invSucc (16 * B + 27))))) fun _ => Q.eqv_refl _
  · refine R.le_trans (R.add_le_add (R.le_trans u1 (R.ofQ_le (Q.add_le_add hb.2 (Q.le_refl _)))) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le hr)
    exact RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _

/-- A far root is `1/(4S₀+4)` away from the square `|Re|, |Im| ≤ 1/5`. -/
theorem far_coord {S0 : Nat} {y t : R}
    (h : ¬ Q.Le (Q.abs (y.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3))))
    (ht : R.Le (R.abs t) (R.ofQ q15)) : R.Le (R.ofQ (invSucc (4 * S0 + 3))) (R.abs (t + -y)) := by
  have hb := R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le h))
  -- `|y_N| ≤ |y| + τ`
  have h1 : R.Le (R.abs (R.ofQ (y.seq (4 * S0 + 3)))) (R.abs y + R.ofQ (invSucc (4 * S0 + 3))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [y] (e1 := .const _) (e2 := .add (.var 0) (.add (.const _) (.neg (.var 0))))
      fun v => by qrc))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (abs_seq_le y _)))
  have h2 : R.Le (R.abs y) (R.abs t + R.abs (t + -y)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [y, t] (e1 := .var 0) (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0)))))
      fun v => by qrc))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _))))
  have hq : R.Eqv (R.abs (R.ofQ (y.seq (4 * S0 + 3)))) (R.ofQ (Q.abs (y.seq (4 * S0 + 3)))) :=
    RE.eqv [] (e1 := .abs (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _
  have h3 := R.le_trans hb (R.le_trans (R.le_of_eqv (R.eqv_symm hq)) (R.le_trans h1 (R.add_le_add (R.le_trans h2
    (R.add_le_add ht (R.le_refl _))) (R.le_refl _))))
  refine R.le_of_sub_nonneg (R.le_trans (R.sub_nonneg h3) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs (t + -y)] (e1 := .add (.add (.add (.const q15) (.var 0)) (.const (invSucc (4 * S0 + 3))))
    (.neg (.const (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3))))))
    (e2 := .add (.var 0) (.neg (.const (invSucc (4 * S0 + 3))))) fun v => by qrc

theorem not_le_zero_inv (k : Nat) {x : R} (h : R.Le (R.ofQ (invSucc k)) x) (h0 : R.Le x (R.ofQ 0)) : False := by
  have := R.ofQ_le_reflect (R.le_trans h h0)
  unfold Q.Le invSucc at this; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at this
  push_cast at this; omega

theorem sq15_win {x : Cx} (h1 : R.Le (R.abs x.re) (R.ofQ q15)) (h2 : R.Le (R.abs x.im) (R.ofQ q15)) : hWin.In x := by
  have hq : R.Le (R.ofQ q15) (R.ofQ q920) := R.ofQ_le (by unfold q15 q920 Q.Le; decide)
  have hn : R.Eqv (-R.ofQ q920) (R.ofQ (-q920)) := RE.eqv [] (e1 := .neg (.const q920)) (e2 := .const (-q920)) fun _ => Q.eqv_refl _
  exact ⟨⟨R.le_trans (R.le_of_eqv (R.eqv_symm hn)) (R.le_trans (R.neg_le_neg (R.le_trans h1 hq)) (negabs_le _)),
      R.le_trans (R.le_abs_self' _) (R.le_trans h1 hq)⟩,
    ⟨R.le_trans (R.le_of_eqv (R.eqv_symm hn)) (R.le_trans (R.neg_le_neg (R.le_trans h2 hq)) (negabs_le _)),
      R.le_trans (R.le_abs_self' _) (R.le_trans h2 hq)⟩⟩

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The dichotomy**: pointwise apartness on the window gives `‖F‖ ≥ 1/A(F₀)` on the square `|Re v|, |Im v| ≤ 1/5`. -/
theorem holo_dich (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0)))
    (hnz : ∀ v, hWin.In v → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (hGv F z0 m' v))) {x : Cx}
    (hx1 : R.Le (R.abs x.re) (R.ofQ q15)) (hx2 : R.Le (R.abs x.im) (R.ofQ q15)) :
    R.Le (R.ofQ (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1))) (norm (hGv F z0 m' x)) := by
  have H := hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)
  by_cases hc : ∃ a, a ∈ (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).Near 0 ∧ hclose (hS0 z X) a = true
  · exfalso
    obtain ⟨a, ha, hca⟩ := hc
    simp only [hclose, Bool.and_eq_true, decide_eq_true_eq] at hca
    have cr := close_lo (B := hbB z X) rfl hca.1
    have ci := close_lo (B := hbB z X) rfl hca.2
    have hs : HurStart (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)) a :=
      ⟨(mem_of_mem_filter ha).1, cr.1, cr.2, ci.1, ci.2⟩
    obtain ⟨w, hw, h0⟩ := hurwitz_zero _ hs
    obtain ⟨k, hk⟩ := hnz w hw
    exact not_le_zero_inv k hk (R.le_of_eqv (R.eqv_trans (norm_respects h0) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))))
  · have hfar : ∀ a, a ∈ (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).Near 0 →
        R.Le (R.ofQ (invSucc (4 * Sc (hS0 z X) 0 + 3))) (norm (x + -a)) := fun a ha => by
      have hn : hclose (hS0 z X) a = false := by
        cases h : hclose (hS0 z X) a
        · rfl
        · exact absurd ⟨a, ha, h⟩ hc
      simp only [hclose, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hn
      rcases hn with hr | hi
      · exact R.le_trans (far_coord hr hx1) (abs_re_le _)
      · exact R.le_trans (far_coord hi hx2) (abs_im_le _)
    have hW := sq15_win hx1 hx2
    have hgd := (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).hgood 0 x hW hfar
    have hmd := (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).hmod 0 x hW
    refine R.le_trans ?_ (sub_le_norm hmd)
    refine R.le_trans ?_ (R.add_le_add hgd (R.le_refl _))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))
      (e2 := .add (.const (mq 2 * invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1))) (.neg (.const (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))))
      fun _ => by simp only [RE.ev]; qeq)

end HM

end Cx

end TDLean.Constructive
