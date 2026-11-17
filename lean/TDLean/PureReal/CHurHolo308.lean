/-
  TDLean.PureReal.CHurHolo308 -- **H363: the Hurwitz family of a holomorphic function at a centre, with no axioms at
  all** (the parts of `TDLean.Constructive.CxHurHolo` and `CxHoloUniform` that the zero certificates use): the
  rescaled monic models `C.hmP` of degree `hbd + 1` with scale `C.hmκ`, their error and lower bound off the near
  roots (`C.hm_mod`, `C.hm_good`), and **`C.hurM`**, the `C.HurM` data of `G v = F(z₀ + v/(16m'+16))` on the
  window `C.hWin`, ready for `C.hurwitz_zero`; with the closeness test `C.hclose` and `C.close_lo`, `C.far_coord`,
  `C.sq15_win`.

  Guards: `TDLean/Audit/PureRealWave463.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHoloBudget308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxHurHolo` -/

section HM
variable {F F' : C → C} {z0 : C} {m' : Nat} {ωF ωu : Nat → Nat} {BF BF' X : Nat}
  (hF : HasDerivOnD (DB z0 m') (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m' w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
  (hBF' : ∀ w, DB z0 m' w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m' z → DS z0 m' w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m' w → R.Le (n1 (F w)) (R.ofQ (qn X)))

/-- `F` in the coordinate `v`. -/
abbrev hGv (F : C → C) (z0 : C) (m' : Nat) (v : C) : C := F (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v)

/-- The rescaled model at gap index `Fg`. -/
noncomputable abbrev hmP (z Fg : Nat) : List C :=
  presc (16 * m' + 15) (hbd Fg z X m' + 1) (mpoly (tcoef hFuc hFB) 0 (hbd Fg z X m' + 1))

noncomputable abbrev hmκ (m' z X Fg : Nat) : Q := invSucc (kres 0 (16 * m' + 15) (hbd Fg z X m' + 1))

theorem hm_len (z Fg : Nat) : (hmP hFuc hFB z Fg).length = hbd Fg z X m' + 2 := resc_len _ _ _ _

theorem hm_lead (z Fg : Nat) : Eqv (pcoef (hmP hFuc hFB z Fg) (hbd Fg z X m' + 1)) (ofR (R.ofQ 1)) := resc_lead _ _ _ _

include hF hFe hF'e hBF hBF' in
/-- **The model bound** on `‖v‖ ≤ 4`. -/
theorem hm_mod (hX : 1 ≤ X) (z Fg : Nat) {v : C} (hv : R.Le (n1 v) (R.ofQ (qn 4))) :
    R.Le (n1 (hGv F z0 m' v + -(ofR (R.ofQ (hmκ m' z X Fg)) * peval (hmP hFuc hFB z Fg) v)))
      (R.ofQ (invSucc (hbA Fg z X m' - 1))) :=
  R.le_trans (resc_model hF hFe hF'e hBF hBF' hFuc hFB 0 (hbd Fg z X m' + 1) hv)
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (hb_err Fg z X m' hX)))

theorem in_DS (m' : Nat) (z0 : C) {v : C} (hv : R.Le (n1 v) (R.ofQ (qn 4))) :
    DS z0 m' (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v) :=
  R.le_trans (R.le_of_eqv (n1_respects (zr_sub z0 _))) (R.le_trans (resc_norm m' hv) (R.ofQ_le (Q.le_trans (Q.invSucc_anti (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul m').symm)
    (Nat.mul_le_mul_right m' (by decide : 1 ≤ 4))) (Nat.le_add_right _ 3))) (qms_one m' (by decide : 1 ≤ 3)))))

theorem zr_zero (z0 : C) (c : C) : Eqv (z0 + c * ofR (R.ofQ 0)) z0 :=
  eqv_trans (add_respects (eqv_refl _) (mul_zero_eqv _))
    ⟨RE.eqvQ [z0.re] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel),
     RE.eqvQ [z0.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel)⟩

include hF hFe hF'e hBF hBF' in
/-- **The model is bounded below off its near roots.** -/
theorem hm_good (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (n1 (F z0))) (Fg : Nat) :
    ((pfactor (hbd Fg z X m' + 1) (hmP hFuc hFB z Fg) (hm_len hFuc hFB z Fg) (hm_lead hFuc hFB z Fg)).1.filter
      (nearB 15 τc)).length ≤ hbB z X ∧
    ∀ x : C, R.Le (n1 x) (R.ofQ q910 * R.ofQ 1) → R.Le (R.ofQ (qn 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      (∀ a, a ∈ (pfactor (hbd Fg z X m' + 1) (hmP hFuc hFB z Fg) (hm_len hFuc hFB z Fg) (hm_lead hFuc hFB z Fg)).1.filter
        (nearB 15 τc) → R.Le (R.ofQ (invSucc Fg) * R.ofQ (invSucc Fg)) (normSq (x + -a))) →
      R.Le (R.ofQ (qn 2 * invSucc (hbA Fg z X m' - 1))) (n1 (ofR (R.ofQ (hmκ m' z X Fg)) * peval (hmP hFuc hFB z Fg) x)) :=
  holo_pt (Gv := hGv F z0 m') (hm_len hFuc hFB z Fg) (hm_lead hFuc hFB z Fg) (Kη := kres 0 (16 * m' + 15) (hbd Fg z X m' + 1))
    (z := z) (X := X) (Ee := hbA Fg z X m' - 1) (B := hbB z X) (m := hbm Fg z X m') (K := hbK Fg z X m')
    (w := hbw Fg z X m') (L0 := hbL0 Fg z X m') (F := Fg)
    (fun v hv => hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z Fg hv)
    (fun v hv => hFB _ (in_DS m' z0 hv))
    (R.le_trans hg (R.le_of_eqv (n1_respects (hFe (eqv_symm (zr_zero z0 _))))))
    (hb_hE Fg z X m') (hb_hB z X) (hb_hM Fg z X m' hX) (hb_hKw Fg z X m') (hb_hw Fg z X m') (hb_hK Fg z X m' hX)
    (hb_hlam Fg z X m') (hb_hdom Fg z X m')

/-! ## The window and the family -/

def q920 : Q := Q.frac (Z.ofNat 9) 19

/-- The window `|Re v|, |Im v| ≤ 9/20`. -/
def hWin : Rct := ⟨-q920, q920, -q920, q920, by decide, by decide⟩

theorem zhh_hurholo_re1  :
    Q.Eqv (-(-q920)) (q920) := by pring

theorem abs_le_win {y : R} (h1 : R.Le (R.ofQ (-q920)) y) (h2 : R.Le y (R.ofQ q920)) : R.Le (R.abs y) (R.ofQ q920) :=
  R.abs_le_of_both' h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-q920))) (e2 := .const q920)
    fun v => zhh_hurholo_re1 )))

theorem win_norm {x : C} (hx : hWin.In x) : R.Le (n1 x) (R.ofQ q910 * R.ofQ 1) :=
  R.le_trans (R.add_le_add (abs_le_win hx.1.1 hx.1.2) (abs_le_win hx.2.1 hx.2.2))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q920) (.const q920)) (e2 := .mul (.const q910) (.const 1))
      fun _ => by dsimp only [RE.ev]; decide))

theorem win_four {x : C} (hx : hWin.In x) : R.Le (n1 x) (R.ofQ (qn 4)) :=
  R.le_trans (win_norm hx) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (by decide)))

theorem sq_win {y : R} (h : R.Le (R.abs y) (R.ofQ q920)) : R.Le (y * y) (R.ofQ q920 * R.ofQ q920) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (abs_sq_eqv y))) (rmul_le2 h h (R.ofQ_le (by decide)) (R.abs_nonneg _))

theorem win_sq {x : C} (hx : hWin.In x) : R.Le (R.ofQ (qn 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) :=
  R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.add_le_add (sq_win (abs_le_win hx.1.1 hx.1.2))
    (sq_win (abs_le_win hx.2.1 hx.2.2)))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn 2)) (.add (.mul (.const q920) (.const q920)) (.mul (.const q920) (.const q920))))
      (e2 := .const (qn 2 * (q920 * q920 + q920 * q920))) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (RE.eqv []
      (e1 := .const (q910 * q910 * cfc)) (e2 := .mul (.mul (.const q910) (.const q910)) (.const cfc)) fun _ => Q.eqv_refl' _))))

/-- `‖w‖ ≥ 1/(4S+4) ⇒ |w|² ≥ 1/(8S+8)²`. -/
theorem gap_sq {S : Nat} {w : C} (h : R.Le (R.ofQ (invSucc (4 * S + 3))) (n1 w)) :
    R.Le (R.ofQ (invSucc (8 * S + 7)) * R.ofQ (invSucc (8 * S + 7))) (normSq w) := by
  refine R.le_trans ?_ (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1))
    (rmul_le2 h h (n1_nonneg _) (R.ofQ_le (Q.invSucc_nonneg _)))) (pl_normSq_ge_half w))
  refine R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (R.ofQ_mulE _ _)) (R.ofQ_mulE _ _)))))
  have e : Q.Eqv (invSucc (8 * S + 7) * invSucc (8 * S + 7)) (invSucc 1 * (invSucc 1 * (invSucc (4 * S + 3) * invSucc (4 * S + 3)))) := by
    pring
  refine Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.mul_le_mul (Q.invSucc_nonneg 1) (Q.le_refl _) (Q.mul_nonneg (Q.invSucc_nonneg 1)
    (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) ?_)
  exact Q.le_of_eqv_of_le (show Q.Eqv (invSucc 1 * (invSucc (4 * S + 3) * invSucc (4 * S + 3))) (invSucc 1 * (invSucc (4 * S + 3) * invSucc (4 * S + 3))) from Q.eqv_refl' _)
    (Q.le_trans (Q.mul_le_mul (Q.invSucc_nonneg 1) (Q.invSucc_le_one 1) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.le_refl _))
      (Q.le_of_eqv (by generalize invSucc (4 * S + 3) * invSucc (4 * S + 3) = A; pring)))

/-- The gap indices `F_n = 8S_n + 7`. -/
abbrev hFn (S0 n : Nat) : Nat := 8 * Sc S0 n + 7

theorem hFn_succ (S0 n : Nat) : hFn S0 (n + 1) = 2 * hFn S0 n + 1 := by
  show 8 * (2 * Sc S0 n + 1) + 7 = 2 * (8 * Sc S0 n + 7) + 1; generalize Sc S0 n = X; nring

theorem sub_scale (z0 x y : C) (r : Q) (hr0 : Q.Le 0 r) (hr1 : Q.Le r 1) :
    R.Le (n1 ((z0 + ofR (R.ofQ r) * x) + -(z0 + ofR (R.ofQ r) * y))) (n1 (x + -y)) := by
  have e : Eqv ((z0 + ofR (R.ofQ r) * x) + -(z0 + ofR (R.ofQ r) * y)) (ofR (R.ofQ r) * (x + -y)) :=
    ⟨RE.eqvQ [z0.re, x.re, x.im, y.re, y.im, R.ofQ r]
      (e1 := .add (.add (.var 0) (.add (.mul (.var 5) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
        (.neg (.add (.var 0) (.add (.mul (.var 5) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))))
      (e2 := .add (.mul (.var 5) (.add (.var 1) (.neg (.var 3)))) (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 4))))))
      (by decide +kernel),
     RE.eqvQ [z0.im, x.re, x.im, y.re, y.im, R.ofQ r]
      (e1 := .add (.add (.var 0) (.add (.mul (.var 5) (.var 2)) (.mul (.const 0) (.var 1))))
        (.neg (.add (.var 0) (.add (.mul (.var 5) (.var 4)) (.mul (.const 0) (.var 3))))))
      (e2 := .add (.mul (.var 5) (.add (.var 2) (.neg (.var 4)))) (.mul (.const 0) (.add (.var 1) (.neg (.var 3)))))
      (by decide +kernel)⟩
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (n1_respects e) (norm_ofR_mulE _ _))) ?_
  refine R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le hr0))) (R.ofQ_le hr1))
    (n1_nonneg _)) (R.le_of_eqv (RE.eqvQ [n1 (x + -y)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)))

theorem hu_Edbl {A A' : Nat} (hA : 1 ≤ A) (h1 : 2 * A ≤ A') : 2 * (A - 1) + 1 ≤ A' - 1 := by
  have ha := ru_sub1 A hA
  have hA' : 1 ≤ A' := Nat.le_trans (Nat.le_trans hA (Nat.le_trans (Nat.le_of_eq (Nat.one_mul A).symm) (Nat.mul_le_mul_right A (by decide)))) h1
  have hb := ru_sub1 A' hA'
  generalize A - 1 = a at ha ⊢
  generalize A' - 1 = a' at hb ⊢
  subst ha hb
  exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (by nring)) h1)

theorem hbA_dbl' (S0 n z X m' : Nat) : 2 * hbA (hFn S0 n) z X m' ≤ hbA (hFn S0 (n + 1)) z X m' := by
  rw [hFn_succ]; exact hbA_dbl _ _ _ _

include hF hFe hF'e hBF hBF' in
/-- **The Hurwitz family of a holomorphic function.** -/
noncomputable def hurM (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (n1 (F z0))) (S0 : Nat) : HurM (hGv F z0 m') where
  d n := hbd (hFn S0 n) z X m'
  P n := hmP hFuc hFB z (hFn S0 n)
  hlen n := hm_len hFuc hFB z _
  hlead n := hm_lead hFuc hFB z _
  κ n := hmκ m' z X (hFn S0 n)
  κpos n := Q.invSucc_pos _
  κle n := Q.invSucc_le_one _
  κk n := kres 0 (16 * m' + 15) (hbd (hFn S0 n) z X m' + 1)
  κlow n := Q.le_refl _
  E n := hbA (hFn S0 n) z X m' - 1
  Edbl n := hu_Edbl (hbA_pos (hFn S0 n) z X m') (hbA_dbl' S0 n z X m')
  B := hbB z X
  Near n := (pfactor (hbd (hFn S0 n) z X m' + 1) (hmP hFuc hFB z (hFn S0 n)) (hm_len hFuc hFB z _) (hm_lead hFuc hFB z _)).1.filter
    (nearB 15 τc)
  nearLen n := (hm_good hF hFe hF'e hBF hBF' hFuc hFB hX hg (hFn S0 n)).1
  S0 := S0
  W := hWin
  MW := 1
  hMW := Nat.le_refl 1
  wx1 := by decide
  wx2 := by decide
  wy1 := by decide
  wy2 := by decide
  ω := ωu
  hU k x y hx hy hxy := hFuc k _ _ (in_DS m' z0 (win_four hx)) (in_DS m' z0 (win_four hy))
    (R.le_trans (sub_scale z0 x y _ (Q.invSucc_nonneg _) (Q.invSucc_le_one _)) hxy)
  hmod n x hx := hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z _ (win_four hx)
  hgood n x hx hf := (hm_good hF hFe hF'e hBF hBF' hFuc hFB hX hg (hFn S0 n)).2 x (win_norm hx) (win_sq hx)
    (fun a ha => gap_sq (hf a ha))

/-! ## The dichotomy -/

def q15 : Q := Q.frac (Z.ofNat 1) 4

/-- The starting scale `S₀ = 16B + 27`. -/
noncomputable abbrev hS0 (z X : Nat) : Nat := 16 * hbB z X + 27

theorem qabs_lo {q b : Q} (h : Q.Le (Q.abs q) b) : Q.Le (-b) q ∧ Q.Le q b :=
  ⟨Q.le_of_le_of_eqv (qneg_mono (Q.le_trans (Q.le_of_le_of_eqv (Q.le_abs_self (-q)) (Q.abs_neg q)) h)) (show Q.Eqv (-(-q)) q by pring),
   Q.le_trans (Q.le_abs_self q) h⟩

/-- The room for the start: `b + τ + (4B+6)/(S₀+1) ≤ 9/20`. -/
theorem start_room (B : Nat) :
    Q.Le ((q15 + (invSucc (4 * (16 * B + 27) + 3) + invSucc (4 * (16 * B + 27) + 3))) + invSucc (4 * (16 * B + 27) + 3) +
      qn (4 * B + 6) * invSucc (16 * B + 27)) q920 := by
  have h1 : Q.Le (qn (16 * B + 27) * invSucc (4 * (16 * B + 27) + 3)) (invSucc 3) := Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_of_eq (show (16 * B + 27) * (3 + 1) = 4 * (16 * B + 27) by nring)) (Nat.le_add_right _ 4))
  refine Q.le_of_eqv_of_le (a := q15 + qn (16 * B + 27) * invSucc (4 * (16 * B + 27) + 3)) (by generalize q15 = u; pring)
    (Q.le_trans (Q.add_le_add (Q.le_refl _) h1) (by decide))

/-- The closeness test for a near root, on rational approximations. -/
def hclose (S0 : Nat) (a : C) : Bool :=
  decide (Q.Le (Q.abs (a.re.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3)))) &&
  decide (Q.Le (Q.abs (a.im.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3))))

/-- A close root leaves room for the start inside the window (real part). -/
theorem close_lo {S0 B : Nat} (hS : S0 = 16 * B + 27) {y : R}
    (h : Q.Le (Q.abs (y.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3)))) :
    R.Le (R.ofQ (-q920)) (y + -R.ofQ (qn (4 * B + 6) * invSucc S0)) ∧
      R.Le (y + R.ofQ (qn (4 * B + 6) * invSucc S0)) (R.ofQ q920) := by
  subst hS
  have hb := qabs_lo h
  have hr := start_room B
  have l1 := seq_lo' y (4 * (16 * B + 27) + 3)
  have u1 := seq_hi' y (4 * (16 * B + 27) + 3)
  constructor
  · refine R.le_trans ?_ (R.add_le_add (R.le_trans (R.ofQ_le (Q.add_le_add hb.1 (Q.le_refl _))) l1) (R.le_refl _))
    refine R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (b' := (-(q15 + (invSucc (4 * (16 * B + 27) + 3) + invSucc (4 * (16 * B + 27) + 3))) +
      -invSucc (4 * (16 * B + 27) + 3)) + -(qn (4 * B + 6) * invSucc (16 * B + 27))) (qneg_mono hr) (by generalize q15 = u; pring))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .const _) (e2 := .add (.const (-(q15 + (invSucc (4 * (16 * B + 27) + 3) + invSucc (4 * (16 * B + 27) + 3))) +
      -invSucc (4 * (16 * B + 27) + 3))) (.neg (.const (qn (4 * B + 6) * invSucc (16 * B + 27))))) fun _ => Q.eqv_refl' _
  · refine R.le_trans (R.add_le_add (R.le_trans u1 (R.ofQ_le (Q.add_le_add hb.2 (Q.le_refl _)))) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le hr)
    exact RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl' _

/-- A far root is `1/(4S₀+4)` away from the square `|Re|, |Im| ≤ 1/5`. -/
theorem zhh_hurholo_re3 (v0 : Q) (S0 : Nat) :
    Q.Eqv ((((q15) + (v0)) + (invSucc (4 * S0 + 3))) + (-(q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3))))) ((v0) + (-(invSucc (4 * S0 + 3)))) := by pring

theorem far_coord {S0 : Nat} {y t : R}
    (h : ¬ Q.Le (Q.abs (y.seq (4 * S0 + 3))) (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3))))
    (ht : R.Le (R.abs t) (R.ofQ q15)) : R.Le (R.ofQ (invSucc (4 * S0 + 3))) (R.abs (t + -y)) := by
  have hb := R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le h))
  -- `|y_N| ≤ |y| + τ`
  have h1 : R.Le (R.abs (R.ofQ (y.seq (4 * S0 + 3)))) (R.abs y + R.ofQ (invSucc (4 * S0 + 3))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [y] (e1 := .const (y.seq (4 * S0 + 3))) (e2 := .add (.var 0) (.add (.const (y.seq (4 * S0 + 3))) (.neg (.var 0))))
      fun v => by dsimp only [RE.ev]; generalize v 0 = u; pring))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (abs_seq_le y _)))
  have h2 : R.Le (R.abs y) (R.abs t + R.abs (t + -y)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqvQ [y, t] (e1 := .var 0) (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0)))))
      (by decide +kernel)))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _))))
  have hq : R.Eqv (R.abs (R.ofQ (y.seq (4 * S0 + 3)))) (R.ofQ (Q.abs (y.seq (4 * S0 + 3)))) :=
    RE.eqv [] (e1 := .abs (.const _)) (e2 := .const _) fun _ => Q.eqv_refl' _
  have h3 := R.le_trans hb (R.le_trans (R.le_of_eqv (R.eqv_symm hq)) (R.le_trans h1 (R.add_le_add (R.le_trans h2
    (R.add_le_add ht (R.le_refl _))) (R.le_refl _))))
  refine R.le_of_sub_nonneg (R.le_trans (R.sub_nonneg h3) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs (t + -y)] (e1 := .add (.add (.add (.const q15) (.var 0)) (.const (invSucc (4 * S0 + 3))))
    (.neg (.const (q15 + (invSucc (4 * S0 + 3) + invSucc (4 * S0 + 3))))))
    (e2 := .add (.var 0) (.neg (.const (invSucc (4 * S0 + 3))))) fun v => zhh_hurholo_re3 (v 0) S0

theorem sq15_win {x : C} (h1 : R.Le (R.abs x.re) (R.ofQ q15)) (h2 : R.Le (R.abs x.im) (R.ofQ q15)) : hWin.In x := by
  have hq : R.Le (R.ofQ q15) (R.ofQ q920) := R.ofQ_le (by decide)
  have hn : R.Eqv (-R.ofQ q920) (R.ofQ (-q920)) := RE.eqv [] (e1 := .neg (.const q920)) (e2 := .const (-q920)) fun _ => Q.eqv_refl' _
  exact ⟨⟨R.le_trans (R.le_of_eqv (R.eqv_symm hn)) (R.le_trans (R.neg_le_neg (R.le_trans h1 hq)) (negabs_le _)),
      R.le_trans (R.le_abs_self' _) (R.le_trans h1 hq)⟩,
    ⟨R.le_trans (R.le_of_eqv (R.eqv_symm hn)) (R.le_trans (R.neg_le_neg (R.le_trans h2 hq)) (negabs_le _)),
      R.le_trans (R.le_abs_self' _) (R.le_trans h2 hq)⟩⟩

end HM


/-! ## From `CxHoloUniform` -/

/-! ## Finitely many rates -/

/-! ## A grid on an interval -/



/-! ## The alternative at one centre -/

section Alt
variable {F F' : C → C} {z0 : C} {m' : Nat} {ωF ωu : Nat → Nat} {BF BF' X : Nat}
  (hF : HasDerivOnD (DB z0 m') (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m' w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
  (hBF' : ∀ w, DB z0 m' w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m' z → DS z0 m' w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m' w → R.Le (n1 (F w)) (R.ofQ (qn X)))

end Alt

/-! ## Pointwise ⇒ uniform on a region -/

theorem gds_db {z0 : C} {m : Nat} {w : C} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (Q.mul_le_mul (Q.ofNat_nonneg _) (by decide : Q.Le (qn 3) (qn 4)) (Q.invSucc_nonneg _) (Q.le_refl _)))

section Region
variable {D : C → Prop} {F F' : C → C} {ωF ωu : Nat → Nat} {BF BF' : Nat}
  (hF : HasDerivOnD D (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, D w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
  (hBF' : ∀ w, D w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, D z → D w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))

end Region


end C

end TDLean.PureReal
