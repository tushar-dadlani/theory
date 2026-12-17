/-
  TDLean.Constructive.CxNewmanIdent -- **Newman's contour identity**.

  With `g̃ = g − hd` (Newman's function minus the head `∫₁³`), the truncation
  `tsum s n = ∫₃^{n+3}` and `N = n + 3`, the function
  `F(s) = (g̃(s) − tsum s n) N^{s−1}` is holomorphic on Newman's rectangle (`Cx.holo_nF`), and
  **`∮ F(s) (1/(s−1) + (s−1)/R²) ds = 2πi F(1)`** over its boundary (`Cx.newman_ident`):
  the Cauchy integral formula for the first part, Cauchy's theorem for the second.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanHead
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Points of a rectangle are bounded -/

theorem in_re_abs {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) :
    R.Le (R.abs z.re) (R.ofQ (mq M)) :=
  R.abs_le_of_both (R.le_trans hz.1.2 (R.le_trans (R.le_abs_self' _) (R.ofQ_le hM.x2)))
    (R.le_trans (R.neg_le_neg hz.1.1) (R.le_trans (R.le_abs_self' _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.ofQ_le hM.x1))))

theorem in_im_abs {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) :
    R.Le (R.abs z.im) (R.ofQ (mq M)) :=
  R.abs_le_of_both (R.le_trans hz.2.2 (R.le_trans (R.le_abs_self' _) (R.ofQ_le hM.y2)))
    (R.le_trans (R.neg_le_neg hz.2.1) (R.le_trans (R.le_abs_self' _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.ofQ_le hM.y1))))

theorem in_ball {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) : Ball (M + M) z :=
  R.le_trans (R.add_le_add (in_re_abs hM hz) (in_im_abs hM hz)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (M + M))) fun v => by qr2))

theorem abs_negq_le {q : Q} {M : Nat} (h : Q.Le (Q.abs q) (mq M)) :
    R.Le (R.abs (-R.ofQ q)) (R.ofQ (mq M)) :=
  R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.ofQ_le h)

theorem in_pbox {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) :
    PBox 1 0 (M + 1) z :=
  ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_re_abs hM hz)
      (abs_negq_le q_abs1)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq 1)))
        (e2 := .const (mq (M + 1))) fun v => by qr2))),
   R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_im_abs hM hz)
      (abs_negq_le q_abs0)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq 1)))
        (e2 := .const (mq (M + 1))) fun v => by qr2)))⟩

/-! ## The function -/

/-- `N^{s−1}`, `N = n + 3`. -/
def eN (n : Nat) (s : Cx) : Cx := exp ((s + -ofR (R.ofQ 1)) * ofR (R.lnat (n + 2)))

/-- **Newman's integrand without the kernel**: `(g̃(s) − tsum s n) N^{s−1}`. -/
def nF (T X n : Nat) (s : Cx) : Cx := (gTot T X s + -hd s + -tsum s n) * eN n s

theorem eN_respects (n : Nat) {a b : Cx} (h : Eqv a b) : Eqv (eN n a) (eN n b) :=
  exp_respects (mul_respects (add_respects h (eqv_refl _)) (eqv_refl _))

theorem nF_respects (T X n : Nat) {a b : Cx} (h : Eqv a b) : Eqv (nF T X n a) (nF T X n b) :=
  mul_respects (add_respects (add_respects (gTot_respects T X h) (neg_respects (hd_respects h)))
    (neg_respects (tsum_respects h n))) (eN_respects n h)

theorem holo_eN (B n : Nat) : HoloOn (Ball B) (fun s _ => eN n s) :=
  holo_exp (holo_mul (holo_add (holo_id fun _ hz => hz) (holo_const _ (bd_neg one_le_mq1)))
    (holo_const _ (ofRL_bd _)))

theorem holo_gTot (T X : Nat) : HoloOn (nwR T X).In (fun s _ => gTot T X s) := by
  obtain ⟨G, ω, B', hd, hb⟩ := gTot_deriv T X
  exact ⟨G, ω, _, B', hd, fun z _ => gTot_bd T X z, hb⟩

/-- The radius of a disk containing Newman's rectangle. -/
abbrev nM (T X : Nat) : Nat := X + T + 2 + (X + T + 2)

theorem nw_ball {T X : Nat} {s : Cx} (hs : (nwR T X).In s) : Ball (nM T X) s :=
  in_ball (nwR_bd T X) hs

/-- **Newman's integrand is holomorphic on Newman's rectangle.** -/
theorem holo_nF (T X n : Nat) : HoloOn (nwR T X).In (fun s _ => nF T X n s) := by
  have hH : HoloOn (nwR T X).In (fun s _ => hd s) :=
    holo_mono (D := Ball (nM T X)) (D' := (nwR T X).In) (F := fun s _ => hd s)
      (fun _ hs => nw_ball hs) (holo_hd (nM T X))
  have hS : HoloOn (nwR T X).In (fun s _ => tsum s n) :=
    holo_mono (D := Ball (nM T X)) (D' := (nwR T X).In) (F := fun s _ => tsum s n)
      (fun _ hs => nw_ball hs) (holo_tsum (nM T X) n)
  have hE : HoloOn (nwR T X).In (fun s _ => eN n s) :=
    holo_mono (D := Ball (nM T X)) (D' := (nwR T X).In) (F := fun s _ => eN n s)
      (fun _ hs => nw_ball hs) (holo_eN (nM T X) n)
  have h1 : HoloOn (nwR T X).In (fun s _ => gTot T X s + -hd s) := holo_add (holo_gTot T X)
    (holo_neg hH)
  have h2 : HoloOn (nwR T X).In (fun s _ => gTot T X s + -hd s + -tsum s n) :=
    holo_add h1 (holo_neg hS)
  exact holo_mul h2 hE

/-- The polynomial part `(s−1)/R²` of Newman's kernel. -/
abbrev nP (Rp : Nat) (s : Cx) : Cx := (s + -ofR (R.ofQ 1)) * ofR (R.ofQ (nq Rp))

theorem ofRq_bd (k : Nat) : R.Le (norm (ofR (R.ofQ (invSucc k)))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg
    (R.ofQ_le (invSucc_nonneg k)))) (R.ofQ_le (Q.le_trans (invSucc_le_one _)
      (by unfold Q.Le mq ofInt; decide))))

theorem holo_nFP (T X n Rp : Nat) :
    HoloOn (nwR T X).In (fun s _ => nF T X n s * nP Rp s) := by
  have h1 : HoloOn (nwR T X).In (fun s _ => s + -ofR (R.ofQ 1)) :=
    holo_add (holo_id fun _ hs => nw_ball hs) (holo_const _ (bd_neg one_le_mq1))
  have h2 : HoloOn (nwR T X).In (fun s _ => nP Rp s) := holo_mul h1 (holo_const _ (ofRq_bd _))
  exact holo_mul (holo_nF T X n) h2

/-! ## The identity -/

theorem dst_alg (a b c : Cx) : Eqv (a * (b + c)) (a * b + a * c) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3)
      (.var 5))))))
    (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var
      0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
    fun v => by qring,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var
      4)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0)
      (.var 5)) (.mul (.var 1) (.var 4)))))
    fun v => by qring⟩

theorem az0_alg (A : Cx) : Eqv (A + ofR (R.ofQ 0)) A :=
  ⟨RE.eqv [A.re, A.im]
    (e1 := (.add (.var 0) (.const 0)))
    (e2 := (.var 0))
    fun v => by qringc,
  RE.eqv [A.re, A.im]
    (e1 := (.add (.var 1) (.const 0)))
    (e2 := (.var 1))
    fun v => by qringc⟩

/-- The index of the inner square around `1`. -/
abbrev nE0 (T : Nat) : Nat := nwE T + 1

/-- The kernel index on Newman's rectangle. -/
abbrev nkm (T : Nat) : Nat := nE0 T + 1

theorem nx1 (T : Nat) : Q.Lt (1 + -invSucc (nwE T)) (1 + -invSucc (nE0 T)) := by
  unfold Q.Lt invSucc; simp only [add_num, add_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem nx2 (T X : Nat) (hX : 1 ≤ X) : Q.Lt (1 + invSucc (nE0 T)) (mq (X + 1)) :=
  Q.lt_of_lt_of_le (by unfold Q.Lt invSucc ofInt; simp only [add_num, add_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega)
    (ofInt_le (Int.ofNat_le.2 (show 2 ≤ X + 1 by omega)))

theorem ny1 (T : Nat) : Q.Lt (-mq (T + 1)) (0 + -invSucc (nE0 T)) :=
  Q.lt_of_le_of_lt (show Q.Le (-mq (T + 1)) (-mq 1) by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega) (by
    unfold Q.Lt invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf; omega)

theorem ny2 (T : Nat) : Q.Lt (0 + invSucc (nE0 T)) (mq (T + 1)) :=
  Q.lt_of_lt_of_le (show Q.Lt (0 + invSucc (nE0 T)) (mq 1) by
    unfold Q.Lt invSucc mq ofInt; simp only [add_num, add_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf; omega)
    (ofInt_le (Int.ofNat_le.2 (by omega)))

/-- **Newman's contour identity**: `∮_{∂R} F(s) N(s) ds = 2πi F(1)` with Newman's kernel
  `N(s) = 1/(s−1) + (s−1)/R²`. -/
theorem newman_ident (T X n Rp : Nat) (hX : 1 ≤ X) {ωH : Nat → Nat}
    (hH : UCS (nwR T X).In (fun s => nF T X n s * nkern Rp (nkm T) s) ωH) :
    Eqv (rint (fun s => nF T X n s * nkern Rp (nkm T) s) (nwR T X) hH (nwR_bd T X))
      (c2pi * nF T X n (ctr 1 0)) := by
  obtain ⟨G, ωd, B, B', hd, hb, hb'⟩ := holo_nF T X n
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (nF T X n a) (nF T X n b) := fun h => nF_respects T X n h
  have hDe : ∀ {a b : Cx}, Eqv a b → (nwR T X).In a → (nwR T X).In b :=
    fun h ha => Rct.In_respects h ha
  have hF := ucs_of_deriv hDe hFe hd hb'
  have hbox : ∀ z, (nwR T X).In z → PBox 1 0 (X + T + 2 + 1) z :=
    fun z hz => in_pbox (nwR_bd T X) hz
  have hK := ucs_mul hF ((kern_ucs 1 0 (nkm T) (X + T + 2 + 1)).mono hbox)
    (fun z hz => hb z hz) (fun z hz => kern_bd_box (hbox z hz))
  have c1 := rect_cif hFe hF hd (fun z hz => hb z hz) hb' (M := X + T + 2) (by omega)
    q_abs1 q_abs0 (nwR T X) (fun _ h => h) (nwR_bd T X) hbox (nx1 T) (nx2 T X hX) (ny1 T) (ny2 T)
    hK
  obtain ⟨G2, ωd2, B2, B2', hd2, hb2, hb2'⟩ := holo_nFP T X n Rp
  have hFe2 : ∀ {a b : Cx}, Eqv a b → Eqv (nF T X n a * nP Rp a) (nF T X n b * nP Rp b) :=
    fun h => mul_respects (nF_respects T X n h) (mul_respects (add_respects h (eqv_refl _))
      (eqv_refl _))
  have hP := ucs_of_deriv hDe hFe2 hd2 hb2'
  have c2 := rect_cauchy hFe2 hP hd2 (M := X + T + 2) (by omega) (nwR T X) (fun _ h => h)
    (nwR_bd T X)
  have hS := ucs_add hK hP
  have e1 := rint_congr hH hS (nwR_bd T X) (nwR_bd T X) fun z _ => dst_alg _ _ _
  have e2 := rint_add hK hP hS (nwR_bd T X)
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (add_respects c1 c2) (az0_alg _)))

theorem zl_alg (L : Cx) : Eqv (ofR (R.ofQ 0) * L) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [L.re, L.im]
    (e1 := (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := (.const 0))
    fun v => by qringc,
  RE.eqv [L.re, L.im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := (.const 0))
    fun v => by qringc⟩

theorem eN_one (n : Nat) : Eqv (eN n (ctr 1 0)) (ofR (R.ofQ 1)) := by
  have e : Eqv (ctr 1 0 + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) := sub_self_zero (ofR (R.ofQ 1))
  have e2 : Eqv ((ctr 1 0 + -ofR (R.ofQ 1)) * ofR (R.lnat (n + 2))) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects e (eqv_refl _)) (zl_alg _)
  exact eqv_trans (exp_respects e2) exp_zero

/-- **The value at `s = 1`**: `F(1) = g̃(1) − tsum 1 n`. -/
theorem nF_one (T X n : Nat) :
    Eqv (nF T X n (ctr 1 0)) (gTot T X (ctr 1 0) + -hd (ctr 1 0) + -tsum (ctr 1 0) n) :=
  eqv_trans (mul_respects (eqv_refl _) (eN_one n)) (mul_one_eqv _)

end Cx

end TDLean.Constructive
