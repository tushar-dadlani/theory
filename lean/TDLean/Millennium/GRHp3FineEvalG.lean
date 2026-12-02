/-
  TDLean.Millennium.GRHp3FineEvalG -- **GRH for `E_3`, counting to height 9.4: the midpoint-rule errors for `Re v ≤ 2`** (choice-free).

  The construction of `GRHp3Eval2G` on the 1000-piece grid of half-width `1/400` (`Cx.kMid`, `Cx.kEnd`), whose
  quadrature error is about 16 times smaller; every name carries the suffix `F` in place of `G`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3ModelG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## Midpoint terms and sums on the fine grid -/

section Pre

variable (c : Nat → Int)

/-- **The midpoint term of piece `j`** of the 1000-piece grid. -/
abbrev TLF (w : Cx) (j : Nat) : Cx :=
  gPv c w (R.ofQ (kMid j)) * ofR (R.ofQ (kdel + kdel)) + L2G c w (kMid j) * ofR (R.ofQ (kdel * kdel * kdel * invSucc 2))

/-- **The midpoint sum** `Σ_{j=a}^{a+n−1} T_j(w)`. -/
def TFsum (w : Cx) : Nat → Nat → Cx
  | _, 0 => ofR (R.ofQ 0)
  | a, n + 1 => TLF c w a + TFsum w (a + 1) n

theorem intI_kEndF {w : Cx} {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (kEnd i)) (mq 5))
    (hb : Q.Le (Q.abs (kEnd j)) (mq 5)) (ha' : Q.Le (Q.abs (kEnd i')) (mq 5)) (hb' : Q.Le (Q.abs (kEnd j')) (mq 5)) :
    Eqv (intI (gPv c w) (gP_uci c w) ha hb) (intI (gPv c w) (gP_uci c w) ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

end Pre

/-! ## The error check -/

/-- `e^δ`, `e^{Nδ}`, `e^{Y_U e^δ δ}`. -/
abbrev eD2F : Q := expHi kdel 20
abbrev E02F (N : Q) : Q := expHi (N * kdel) 20
abbrev E12F (m : Q) : Q := expHi (nYU m * eD2F * kdel) 20
/-- The data of `Cx.quart_rem` for term `k` at node `m`. -/
abbrev Ce2F (m : Q) (k : Nat) : Q := mq (k + 1) * nYU m
abbrev Fm2F (m : Q) (k : Nat) : Q := mq 2 * (zeH m * (zeH m * pwU (nqH m) (k + 1)))
abbrev eA2F (N m : Q) (k : Nat) : Q := rup PRC ((E02F N) * pwU (E12F m) (k + 1))
/-- **The weighted quartic constant of term `k`**, `0` for a zero coefficient. -/
def Kq2F (N m : Q) (k : Nat) : Q :=
  if ct3 k = 0 then 0 else Q.abs (ofInt (ct3 k)) * quartK N (Ce2F m k) (Fm2F m k) eD2F (eA2F N m k)
abbrev pK2F (N m : Q) : Q := qdsum (Kq2F N m) 95

/-- **The check of the error `e` of piece `j`.** -/
def errOK2F (N : Q) (p : Nat × Int) : Bool :=
  decide (p.1 < 1000) && expOK kdel 20 && nodeOK (kMid p.1) && expOK (N * kdel) 20 &&
    decide (Q.Le 0 (nYU (kMid p.1))) && expOK (nYU (kMid p.1) * eD2F * kdel) 20 &&
    decide (Q.Le (pK2F N (kMid p.1) * (kdel * kdel * kdel * kdel * kdel) * (invSucc 4 + invSucc 4)) (qS p.2))

theorem errOKG_parts2F {N : Q} {p : Nat × Int} (h : errOK2F N p = true) :
    p.1 < 1000 ∧ expOK kdel 20 = true ∧ nodeOK (kMid p.1) = true ∧ expOK (N * kdel) 20 = true ∧
      Q.Le 0 (nYU (kMid p.1)) ∧ expOK (nYU (kMid p.1) * eD2F * kdel) 20 = true ∧
      Q.Le (pK2F N (kMid p.1) * (kdel * kdel * kdel * kdel * kdel) * (invSucc 4 + invSucc 4)) (qS p.2) := by
  unfold errOK2F at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **The term bound of `Cx.quart_rem` for term `k`.** -/
theorem term_rem2F {N : Q} {w : Cx} (hv : R.Le w.re (R.ofQ 2)) (hN : R.Le (norm w) (R.ofQ N)) {p : Nat × Int}
    (h : errOK2F N p = true) (k : Nat) (x : R) (hh : R.Le (R.abs (x + -R.ofQ (kMid p.1))) (R.ofQ kdel)) :
    R.Le (norm (ΦG w k x + -ΦG w k (R.ofQ (kMid p.1)) + -(e1G w k (kMid p.1) * ofR (x + -R.ofQ (kMid p.1))) +
      -(e2G w k (kMid p.1) * ofR ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * R.ofQ (invSucc 1))) +
      -(e3G w k (kMid p.1) * ofR ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) *
        R.ofQ (invSucc 5)))))
      (R.ofQ (quartK N (Ce2F (kMid p.1) k) (Fm2F (kMid p.1) k) eD2F (eA2F N (kMid p.1) k)) *
        ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)))) := by
  obtain ⟨_, h2, hn, h4, h5, h6, _⟩ := errOKG_parts2F h
  generalize kMid p.1 = m at hn hh h5 h6 ⊢
  obtain ⟨hm0, he, _⟩ := nodeOK_parts hn
  obtain ⟨_, y2⟩ := Ym_bounds hn
  obtain ⟨_, q2⟩ := eCk_bounds hn k
  -- `C eᵐ ≤ Ce`
  have hCe : R.Le (R.exp (LbP 3 k) * R.exp (R.ofQ m)) (R.ofQ (Ce2F m k)) :=
    R.le_trans (R.le_of_eqv (Cy_eqv k m)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) y2)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (k + 1))) (.const (nYU m))) (e2 := .const (Ce2F m k))
        fun _ => Q.eqv_refl _)))
  -- `‖Φ(m)‖ ≤ Fm`
  have hF : R.Le (norm (thPhi w (R.exp (LbP 3 k)) (R.ofQ m))) (R.ofQ (Fm2F m k)) := by
    have hre := re_th12G hv (R.ofQ_le hm0) (R.exp (LbP 3 k))
    have ee : R.Eqv (R.exp ((R.ofQ m + R.ofQ m) + -(R.exp (LbP 3 k) * R.exp (R.ofQ m))))
        (R.exp (R.ofQ m) * (R.exp (R.ofQ m) * R.exp (-(R.exp (LbP 3 k) * R.exp (R.ofQ m))))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ m, R.exp (LbP 3 k) * R.exp (R.ofQ m)]
        (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 1))) (e2 := .add (.var 0) (.add (.var 0) (.neg (.var 1))))
        fun v => by qrcG)) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))
    have hp1 := prod_hi (expEnc_spec he).2 q2 (R.exp_nonneg _) (R.exp_nonneg _)
    have hp := prod_hi (expEnc_spec he).2 hp1 (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))
    refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
      (R.le_trans (R.exp_mono hre) (R.le_trans (R.le_of_eqv ee) hp))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (zeH m * (zeH m * pwU (nqH m) (k + 1)))))
      (e2 := .const (Fm2F m k)) fun _ => Q.eqv_refl _
  -- `e^{(Nv + Ce eδ)δ} ≤ eA`
  have heA : R.Le (R.exp (R.ofQ ((N + Ce2F m k * eD2F) * kdel))) (R.ofQ (eA2F N m k)) := by
    have q : Q.Eqv ((N + Ce2F m k * eD2F) * kdel) (N * kdel + mq (k + 1) * (nYU m * eD2F * kdel)) := by
      unfold Ce2F
      generalize nYU m = Y
      generalize eD2F = e
      generalize (kdel : Q) = d
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring
    have e1 : R.Eqv (R.exp (R.ofQ ((N + Ce2F m k * eD2F) * kdel)))
        (R.exp (R.ofQ (N * kdel)) * R.exp (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eD2F * kdel))) :=
      R.eqv_trans (R.exp_respects (R.eqv_trans (R.ofQ_eqv q) (RE.eqv []
        (e1 := .const (N * kdel + mq (k + 1) * (nYU m * eD2F * kdel)))
        (e2 := .add (.const (N * kdel)) (.mul (.const (mq (k + 1))) (.const (nYU m * eD2F * kdel))))
        fun _ => Q.eqv_refl _))) (R.exp_add _ _)
    have p1 : R.Le (R.exp (R.ofQ (N * kdel))) (R.ofQ (E02F N)) := (expEnc_spec h4).2
    have p2 : R.Le (R.exp (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eD2F * kdel))) (R.ofQ (pwU (E12F m) (k + 1))) :=
      pw_hiG (expEnc_spec h6).2 (k + 1)
    have p3 : R.Le (R.exp (R.ofQ (N * kdel)) * R.exp (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eD2F * kdel)))
        (R.ofQ ((E02F N) * pwU (E12F m) (k + 1))) :=
      prod_hi p1 p2 (R.exp_nonneg (R.ofQ (N * kdel))) (R.exp_nonneg (R.ofQ (mq (k + 1)) * R.ofQ (nYU m * eD2F * kdel)))
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans p3 (R.ofQ_le (rup_ge PRC ((E02F N) * pwU (E12F m) (k + 1)))))
  exact quart_rem (R.exp_nonneg _) hh hN hCe hF (expEnc_spec h2).2 heA


/-! ## The quartic remainder of the integrand, and one piece -/

section Piece

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **The quartic remainder of the integrand on a piece.** -/
theorem piece_rem2F {N : Q} {w : Cx} (hv : R.Le w.re (R.ofQ 2)) (hN : R.Le (norm w) (R.ofQ N))
    {p : Nat × Int} (h : errOK2F N p = true) (x : R) (h1 : R.Le (R.ofQ (kMid p.1 + -kdel)) x)
    (h2 : R.Le x (R.ofQ (kMid p.1 + kdel))) :
    R.Le (norm (gPv c w x + -gPv c w (R.ofQ (kMid p.1)) + -(L1G c w (kMid p.1) * ofR (x + -R.ofQ (kMid p.1))) +
      -sqG (L2G c w (kMid p.1)) (kMid p.1) x + -cubG (L3G c w (kMid p.1)) (kMid p.1) x))
      (R.ofQ (pK2F N (kMid p.1)) * ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) *
        (x + -R.ofQ (kMid p.1)))) := by
  have hn := (errOKG_parts2F h).2.2.1
  have hm0 : Q.Le 0 (kMid p.1) := (nodeOK_parts hn).1
  have hlo : Q.Le 0 (kMid p.1 + -kdel) := Q.le_of_le_of_eqv (kEnd_nonneg _) (Q.eqv_symm (km_lo _))
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hlo) h1
  have hh : R.Le (R.abs (x + -R.ofQ (kMid p.1))) (R.ofQ kdel) := by
    generalize kMid p.1 = m at h1 h2 ⊢
    refine R.abs_le_of_both ?_ ?_
    · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (m + kdel)) (.neg (.const m))) (e2 := .const kdel) fun v => by qrc))
    · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const m))))
        (e2 := .add (.const m) (.neg (.var 0))) fun v => by qrc))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const m) (.neg (.const (m + -kdel)))) (e2 := .const kdel) fun v => by qrc)))
  have hF0 : R.Le (R.ofQ 0) ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) *
      (x + -R.ofQ (kMid p.1))) := by
    generalize x + -R.ofQ (kMid p.1) = d
    exact R.le_of_le_of_eqv (R.mul_self_nonneg (d * d)) (RE.eqv [d] (e1 := .mul (.mul (.var 0) (.var 0))
      (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) fun v => by qrc)
  have term : ∀ k, k ≤ 95 → R.Le (norm (wtG c k * ΦG w k x + -(wtG c k * ΦG w k (R.ofQ (kMid p.1))) +
      -((wtG c k * e1G w k (kMid p.1)) * ofR (x + -R.ofQ (kMid p.1))) +
      -((wtG c k * e2G w k (kMid p.1)) * ofR ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * R.ofQ (invSucc 1))) +
      -((wtG c k * e3G w k (kMid p.1)) * ofR ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) *
        (x + -R.ofQ (kMid p.1)) * R.ofQ (invSucc 5)))))
      (R.ofQ (Kq2F N (kMid p.1) k) * ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) *
        (x + -R.ofQ (kMid p.1)))) := by
    intro k hk
    have q := term_rem2F hv hN h k x hh
    refine R.le_of_eqv_of_le (norm_respects (wrem_alg _ _ _ _ _ _ _ _ _)) (R.le_trans (norm_ofZ_leG _ _) ?_)
    rw [hct k hk]
    unfold Kq2F
    split
    · rename_i h0
      rw [h0]
      exact zero_mulX _ _
    · refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg _)) q) (R.le_of_eqv ?_)
      generalize (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) = F
      exact RE.eqv [F] (e1 := .mul (.const (Q.abs (ofInt (ct3 k)))) (.mul (.const (quartK N (Ce2F (kMid p.1) k)
        (Fm2F (kMid p.1) k) eD2F (eA2F N (kMid p.1) k))) (.var 0)))
        (e2 := .mul (.const (Q.abs (ofInt (ct3 k)) * quartK N (Ce2F (kMid p.1) k) (Fm2F (kMid p.1) k) eD2F
          (eA2F N (kMid p.1) k))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize Q.abs (ofInt (ct3 k)) = a; generalize quartK _ _ _ _ _ = b
          generalize v 0 = z; unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; ring
  have S := rem_dsum (fun k => wtG c k * ΦG w k x) (fun k => wtG c k * ΦG w k (R.ofQ (kMid p.1)))
    (fun k => wtG c k * e1G w k (kMid p.1)) (fun k => wtG c k * e2G w k (kMid p.1))
    (fun k => wtG c k * e3G w k (kMid p.1)) _ _ _ (Kq2F N (kMid p.1)) _ 95 term
  refine R.le_of_eqv_of_le (norm_respects ?_) S
  exact add_respects (add_respects (add_respects (add_respects (gP_phiG c w hx0)
    (neg_respects (gP_phiG c w (R.ofQ_le hm0)))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

include hct in
/-- **One certified piece**: `|∫_piece g_w − T_j(w)| ≤ e_j`. -/
theorem piece2F {N : Q} {w : Cx} (hv : R.Le w.re (R.ofQ 2)) (hN : R.Le (norm w) (R.ofQ N)) {p : Nat × Int}
    (h : errOK2F N p = true) (hj : p.1 + 1 ≤ 1000) :
    R.Le (norm (intI (gPv c w) (gP_uci c w) (kEnd_abs (Nat.le_of_succ_le hj)) (kEnd_abs hj) +
      -TLF c w p.1)) (R.ofQ (qS p.2)) := by
  obtain ⟨hlt, _, _, _, _, _, h7⟩ := errOKG_parts2F h
  have ha : Q.Le (Q.abs (kMid p.1 + -kdel)) (mq 5) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (km_lo _))) (kEnd_abs (Nat.le_of_succ_le hj))
  have hb : Q.Le (Q.abs (kMid p.1 + kdel)) (mq 5) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (km_hi _))) (kEnd_abs hj)
  have mp := midpt3 (gP_uci c w) (gP_respG c w) (by decide) (by decide : Q.Le 0 kdel) (kMid_abs hlt) ha hb
    (L1G c w (kMid p.1)) (L2G c w (kMid p.1)) (L3G c w (kMid p.1)) (piece_rem2F c hct hv hN h)
  have e := intI_endpoints (gP_uci c w) (gP_uci c w) (gP_respG c w) (km_lo _) (km_hi _) ha hb
    (kEnd_abs (Nat.le_of_succ_le hj)) (kEnd_abs hj)
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) mp) (R.ofQ_le h7)

end Piece

/-! ## Runs of pieces -/

/-- **A run of errors**: consecutive pieces `a, a+1, …`, each checked. -/
def runE2F (N : Q) (ps : List (Nat × Int)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && errOK2F N p && ih (a + 1)) ps

theorem runEG_cons2F {N : Q} {p : Nat × Int} {ps : List (Nat × Int)} {a : Nat} (h1 : p.1 = a) (h2 : errOK2F N p = true)
    (h3 : runE2F N ps (a + 1) = true) : runE2F N (p :: ps) a = true := by
  show (decide (p.1 = a) && errOK2F N p && runE2F N ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runEG_append2F {N : Q} (l1 l2 : List (Nat × Int)) : ∀ a, runE2F N l1 a = true → runE2F N l2 (a + l1.length) = true →
    runE2F N (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && errOK2F N p && runE2F N ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runEG_cons2F he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

section Runs

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **A certified run**: `|∫ g_w − Σ T_j(w)| ≤ Σ e_j`. -/
theorem runEG_int2F {N : Q} {w : Cx} (hv : R.Le w.re (R.ofQ 2)) (hN : R.Le (norm w) (R.ofQ N)) :
    ∀ (ps : List (Nat × Int)) (a : Nat), ps ≠ [] → (h : a + ps.length ≤ 1000) → runE2F N ps a = true →
      R.Le (norm (intI (gPv c w) (gP_uci c w) (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h) +
        -TFsum c w a ps.length)) (R.ofQ (qS (sumE ps))) := by
  intro ps
  induction ps with
  | nil => intro _ h0; exact absurd rfl h0
  | cons p ps ihn =>
    intro a _ h hok
    have hok' : (decide (p.1 = a) && errOK2F N p && runE2F N ps (a + 1)) = true := hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨he, hc⟩, hr⟩ := hok'
    have h1 : p.1 + 1 ≤ 1000 := by simp only [List.length_cons] at h; omega
    have pg := piece2F c hct hv hN hc h1
    have hs : sumE (p :: ps) = p.2 + sumE ps := rfl
    rw [hs]
    have eT : Eqv (-TLF c w a) (-TLF c w p.1) := by rw [he]; exact eqv_refl _
    cases ps with
    | nil =>
      have eI := intI_kEndF c (w := w) he (show p.1 + 1 = a + [p].length by simp only [List.length_cons, List.length_nil]; omega)
        (kEnd_abs (Nat.le_of_succ_le h1)) (kEnd_abs h1) (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h)
      have hT : TFsum c w a [p].length = TLF c w a + ofR (R.ofQ 0) := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) pg) (R.ofQ_le (Q.le_of_eqv ?_))
      · exact eqv_trans (add0_algW _ _) (add_respects (eqv_symm eI) eT)
      · show Q.Eqv (qS p.2) (qS (p.2 + 0))
        unfold Q.Eqv qS; simp
    | cons p' ps' =>
      have h2 : a + 1 + (p' :: ps').length ≤ 1000 := by simp only [List.length_cons] at h ⊢; omega
      have ih := ihn (a + 1) (by simp) h2 hr
      have hlt1 : a < a + 1 := Nat.lt_succ_self a
      have hlt2 : a + 1 < a + 1 + (p' :: ps').length := by simp only [List.length_cons]; omega
      have sp := intI_split (gP_uci c w) (gP_respG c w) (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h))
        (kEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2)) (kEnd_abs h2) (kEnd_lt hlt1) (kEnd_lt hlt2)
      have eB := intI_kEndF c (w := w) (i := a) (j := a + 1 + (p' :: ps').length) (i' := a)
        (j' := a + (p :: p' :: ps').length) rfl (by simp only [List.length_cons]; omega)
        (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h2)
        (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h)
      have eP := intI_kEndF c (w := w) he (show p.1 + 1 = a + 1 by omega) (kEnd_abs (Nat.le_of_succ_le h1)) (kEnd_abs h1)
        (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2))
      have pg' := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eP) eT)) pg
      have hT : TFsum c w a (p :: p' :: ps').length = TLF c w a + TFsum c w (a + 1) (p' :: ps').length := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) (normAddB pg' ih)) (R.ofQ_le (Q.le_of_eqv (qS_add _ _)))
      exact eqv_trans (add_respects (eqv_trans (eqv_symm eB) sp) (eqv_refl _)) (sum2_alg _ _ _ _)

end Runs

end TDLean.Millennium.BSD.MCx
