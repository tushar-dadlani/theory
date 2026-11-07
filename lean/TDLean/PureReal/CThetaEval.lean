/-
  TDLean.PureReal.CThetaEval -- **H118: certified values of the theta terms at any centre `w₀ = 1/4 + ib`, with no
  axioms at all** (the parts of `TDLean.Constructive.CxThetaEval` the RH chain uses):

  * a single-pass rounded `sin` (`C.spStep`), bracketing `sinT q K = Σ_{k≤K} (−1)ᵏ q^{2k+1}/(2k+1)!` like `C.cpStep`
    brackets `cosT`, and `sin q ∈ [sinLo, sinHi]` for `0 ≤ q ≤ M` (`C.sin_lo_step`, `C.sin_hi_step`);
  * enclosures of a product `P·c` with `P ∈ [PL, PU]`, `PL ≥ 0`, `c ∈ [cL, cH]` of either sign (`C.encLo`, `C.encHi`);
  * **both parts of `Φ_c(m)` at the centre `1/4 + ib`, from below and above** (**`C.th_enc`**).

  Changed from the original: the sign of the next `sin` term is read from the coefficient `cosC (2(k+1))`
  (`= sinC (2(k+1)+1)`, `±1` by `C.cs_ev`) through `C.cpPick`, instead of from `(k+1) % 2`; the tail comes from the
  tower's `R.sin_encl` and `tm_anti` (`C.sin_tail_le`) instead of `R.sin_ofQ_geM/leM`; `C.thB_parts` holds up to `R.Eqv`
  (the tower's `cexp` is `ofR (e^{Re}) · rot Im`).

  Guards: `TDLean/Audit/PureRealWave158.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiEval

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Single-pass `sin` -/

/-- The odd partial sum `Σ_{k≤K} (−1)ᵏ q^{2k+1}/(2k+1)!`. -/
abbrev sinT (q : Q) (K : Nat) : Q := tys sinC q (2 * K + 1)

theorem sinT_zero (q : Q) : Q.Eqv (sinT q 0) (tm q 1) := by
  show Q.Eqv (0 * tm q 0 + 1 * tm q 1) (tm q 1)
  generalize tm q 0 = a; generalize tm q 1 = b; pring

theorem tys_sstep (q : Q) (k : Nat) : tys sinC q (2 * (k + 1) + 1) =
    tys sinC q (2 * k + 1) + sinC (2 * (k + 1)) * tm q (2 * (k + 1)) + cosC (2 * (k + 1)) * tm q (2 * (k + 1) + 1) := rfl

theorem tm_stwo (q : Q) (k : Nat) :
    tm q (2 * (k + 1) + 1) = tm q (2 * k + 1) * q * invSucc (2 * k + 1) * q * invSucc (2 * k + 2) := rfl

/-- The next rounded-down term (degree `2k+1 → 2k+3`). -/
def spTl (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : Q :=
  rdn P (rdn P (st.1.1 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2))
/-- The next rounded-up term. -/
def spTh (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : Q :=
  rup P (rup P (st.1.2 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2))

/-- One step of the rounded alternating sum: terms of degree `2k+1 → 2k+3`, sums `k → k+1`. -/
def spStepF (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : (Q × Q) × (Q × Q) :=
  cpPick P k (spTl P q k st) (spTh P q k st) st

def spStep (P : Nat) (q : Q) : Nat → (Q × Q) × (Q × Q)
  | 0 => ((tm q 1, tm q 1), (tm q 1, tm q 1))
  | k + 1 => spStepF P q k (spStep P q k)

theorem spStep_succ (P : Nat) (q : Q) (k : Nat) :
    spStep P q (k + 1) = cpPick P k (spTl P q k (spStep P q k)) (spTh P q k (spStep P q k)) (spStep P q k) := rfl

theorem spStep_spec (P : Nat) {q : Q} (hq : Q.Le 0 q) (k : Nat) :
    (Q.Le 0 (spStep P q k).1.1 ∧ Q.Le (spStep P q k).1.1 (tm q (2 * k + 1)) ∧
        Q.Le (tm q (2 * k + 1)) (spStep P q k).1.2) ∧
      Q.Le (spStep P q k).2.1 (sinT q k) ∧ Q.Le (sinT q k) (spStep P q k).2.2 := by
  induction k with
  | zero =>
    exact ⟨⟨tm_nonneg' hq 1, Q.le_refl _, Q.le_refl _⟩, Q.le_of_le_of_eqv (Q.le_refl _) (Q.eqv_symm' (sinT_zero q)),
      Q.le_of_eqv_of_le (Q.eqv_symm' (sinT_zero q)) (Q.le_refl _)⟩
  | succ k ih =>
    rw [spStep_succ]
    generalize spStep P q k = A at ih ⊢
    obtain ⟨⟨h0, h1, h2⟩, h3, h4⟩ := ih
    have c1 := Q.invSucc_nonneg (2 * k + 1)
    have c2 := Q.invSucc_nonneg (2 * k + 2)
    have a0 := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hq) c1)
    have a1 := Q.le_trans (rdn_le P (A.1.1 * q * invSucc (2 * k + 1))) (mul3_leQ h0 h1 hq c1)
    have tl0 : Q.Le 0 (spTl P q k A) := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg a0 hq) c2)
    have tl1 : Q.Le (spTl P q k A) (tm q (2 * (k + 1) + 1)) := by
      rw [tm_stwo]
      exact Q.le_trans (rdn_le P (rdn P (A.1.1 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2)))
        (mul3_leQ a0 a1 hq c2)
    have b1 := Q.le_trans (mul3_leQ (tm_nonneg' hq _) h2 hq c1) (rup_ge P (A.1.2 * q * invSucc (2 * k + 1)))
    have th1 : Q.Le (tm q (2 * (k + 1) + 1)) (spTh P q k A) := by
      rw [tm_stwo]
      exact Q.le_trans (mul3_leQ (Q.mul_nonneg (Q.mul_nonneg (tm_nonneg' hq _) hq) c1) b1 hq c2)
        (rup_ge P (rup P (A.1.2 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2)))
    have hev := (cs_ev (k + 1)).1
    have hodd : Q.Eqv (sinC (2 * (k + 1))) 0 := (cs_ev (k + 1)).2
    show (Q.Le 0 (cpPick P k (spTl P q k A) (spTh P q k A) A).1.1 ∧
        Q.Le (cpPick P k (spTl P q k A) (spTh P q k A) A).1.1 (tm q (2 * (k + 1) + 1)) ∧
        Q.Le (tm q (2 * (k + 1) + 1)) (cpPick P k (spTl P q k A) (spTh P q k A) A).1.2) ∧
      Q.Le (cpPick P k (spTl P q k A) (spTh P q k A) A).2.1 (tys sinC q (2 * (k + 1) + 1)) ∧
      Q.Le (tys sinC q (2 * (k + 1) + 1)) (cpPick P k (spTl P q k A) (spTh P q k A) A).2.2
    rw [tys_sstep]
    match Q.decLe 0 (cosC (2 * (k + 1))) with
    | isTrue h =>
      have hc : Q.Eqv (cosC (2 * (k + 1))) 1 := by
        cases hev with
        | inl e => exact e
        | inr e => exact absurd (Q.le_of_le_of_eqv h e) (show ¬ Q.Le 0 (-1) by decide)
      have e := eq_plus (T := tys sinC q (2 * k + 1)) (t1 := tm q (2 * (k + 1))) (t2 := tm q (2 * (k + 1) + 1)) hodd hc
      rw [cpPick_pos h]
      exact ⟨⟨tl0, tl1, th1⟩,
        Q.le_trans (rdn_le P (A.2.1 + spTl P q k A)) (Q.le_of_le_of_eqv (Q.add_le_add h3 tl1) (Q.eqv_symm' e)),
        Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.add_le_add h4 th1) (rup_ge P (A.2.2 + spTh P q k A)))⟩
    | isFalse h =>
      have hc : Q.Eqv (cosC (2 * (k + 1))) (-1) := by
        cases hev with
        | inl e => exact absurd (Q.le_of_le_of_eqv (show Q.Le 0 1 by decide) (Q.eqv_symm' e)) h
        | inr e => exact e
      have e := eq_minus (T := tys sinC q (2 * k + 1)) (t1 := tm q (2 * (k + 1))) (t2 := tm q (2 * (k + 1) + 1)) hodd hc
      rw [cpPick_neg h]
      exact ⟨⟨tl0, tl1, th1⟩,
        Q.le_trans (rdn_le P (A.2.1 + -spTh P q k A)) (Q.le_of_le_of_eqv (Q.add_le_add h3 (Q.neg_le_neg' th1)) (Q.eqv_symm' e)),
        Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.add_le_add h4 (Q.neg_le_neg' tl1)) (rup_ge P (A.2.2 + -spTl P q k A)))⟩

theorem sin_tail_le {M K : Nat} (hK : 2 * M ≤ K) : Q.Le (tm (qn M) (2 * K + 1)) (tm (qn M) K) := by
  have e : 2 * K + 1 = K + (K + 1) := by nring
  rw [e]; exact tm_anti hK (K + 1)

theorem two_le_twoK1 {M K : Nat} (hK : 2 * M ≤ K) : 2 * M ≤ 2 * K + 1 :=
  Nat.le_trans (two_le_twoK hK) (Nat.le_succ _)

/-- **`sin q ≥ sinLo − M^K/K!`** for `0 ≤ q ≤ M`. -/
theorem sin_lo_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (qn M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ ((spStep P q K).2.1 + -(tm (qn M) K))) (R.sin (R.ofQ q)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (spStep_spec P hq K).2.1 (Q.neg_le_neg' (sin_tail_le hK))))
    (R.ge_of_encl (R.sin_encl hM (two_le_twoK1 hK)))

/-- **`sin q ≤ sinHi + M^K/K!`**. -/
theorem sin_hi_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (qn M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.sin (R.ofQ q)) (R.ofQ ((spStep P q K).2.2 + tm (qn M) K)) :=
  R.le_trans (R.le_of_encl (R.sin_encl hM (two_le_twoK1 hK)))
    (R.ofQ_le (Q.add_le_add (spStep_spec P hq K).2.2 (sin_tail_le hK)))

/-! ## Enclosing a product `P·c`, `P ≥ 0` -/

/-- Lower end of `[PL, PU]·[cL, ·]`. -/
def encLo (PL PU cL : Q) : Q := if Q.Le 0 cL then PL * cL else PU * cL
/-- Upper end of `[PL, PU]·[·, cH]`. -/
def encHi (PL PU cH : Q) : Q := -encLo PL PU (-cH)

theorem lo_enc {P co : R} {PL PU cL : Q} (p1 : R.Le (R.ofQ PL) P) (p2 : R.Le P (R.ofQ PU)) (hPL : Q.Le 0 PL)
    (k1 : R.Le (R.ofQ cL) co) : R.Le (R.ofQ (encLo PL PU cL)) (P * co) := by
  have hP0 : R.Le (R.ofQ 0) P := R.le_trans (R.ofQ_le hPL) p1
  exact if hcl : Q.Le 0 cL then by
    have e : encLo PL PU cL = PL * cL := by unfold encLo; rw [if_pos hcl]
    rw [e]
    exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (PL * cL))
      (e2 := .mul (.const PL) (.const cL)) fun _ => Q.eqv_refl' _)) (R.mul_le_mul_right_r p1 (R.ofQ_le hcl)))
      (R.mul_le_mul_left hP0 k1)
  else by
    have e : encLo PL PU cL = PU * cL := by unfold encLo; rw [if_neg hcl]
    rw [e]
    exact R.le_trans (neg_branch p2 (Q.le_of_lt (Q.lt_of_not_le hcl))) (R.mul_le_mul_left hP0 k1)

theorem negmul_alg (a b : Q) : Q.Eqv (a * b) (-(a * -b)) := by pring

theorem hi_enc {P co : R} {PL PU cH : Q} (p1 : R.Le (R.ofQ PL) P) (p2 : R.Le P (R.ofQ PU)) (hPL : Q.Le 0 PL)
    (k2 : R.Le co (R.ofQ cH)) : R.Le (P * co) (R.ofQ (encHi PL PU cH)) := by
  have k1 : R.Le (R.ofQ (-cH)) (-co) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-cH)) (e2 := .neg (.const cH)) fun _ => Q.eqv_refl' _))
      (R.neg_le_neg k2)
  have l := R.neg_le_neg (lo_enc p1 p2 hPL k1)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans l (R.le_of_eqv ?_))
  · exact RE.eqv [P, co] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.var 0) (.neg (.var 1))))
      fun v => negmul_alg (v 0) (v 1)
  · exact RE.eqv [] (e1 := .neg (.const (encLo PL PU (-cH)))) (e2 := .const (encHi PL PU cH)) fun _ => Q.eqv_refl' _

/-! ## The theta terms at `w₀ = 1/4 + ib` -/

/-- The centre `1/4 + ib`. -/
abbrev vB (b : Q) : C := ⟨R.ofQ (invSucc 3), R.ofQ b⟩

theorem reB_alg (a b : Q) : Q.Eqv (invSucc 3 * a + -(b * 0)) (invSucc 3 * a) := by pring

theorem imB_alg (a b : Q) : Q.Eqv (invSucc 3 * 0 + b * a + -0) (b * a) := by pring

theorem re_thB (b : Q) (Cc x : R) :
    R.Eqv (vB b * ofR x + -ofR (Cc * R.exp x)).re (R.ofQ (invSucc 3) * x + -(Cc * R.exp x)) := by
  show R.Eqv (R.ofQ (invSucc 3) * x + -(R.ofQ b * R.ofQ 0) + -(Cc * R.exp x)) _
  exact R.add_respects (RE.eqv [x] (e1 := .add (.mul (.const (invSucc 3)) (.var 0))
    (.neg (.mul (.const b) (.const 0)))) (e2 := .mul (.const (invSucc 3)) (.var 0))
    fun v => reB_alg (v 0) b) (R.eqv_refl _)

theorem im_thB (b : Q) (Cc x : R) : R.Eqv (vB b * ofR x + -ofR (Cc * R.exp x)).im (R.ofQ b * x) := by
  show R.Eqv (R.ofQ (invSucc 3) * R.ofQ 0 + R.ofQ b * x + -(R.ofQ 0)) _
  exact RE.eqv [x] (e1 := .add (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const b) (.var 0)))
    (.neg (.const 0))) (e2 := .mul (.const b) (.var 0)) fun v => imB_alg (v 0) b

/-- **`e^{Re}` at `x = m` lies in `[PL, PU]`**, for every centre. -/
theorem PB_bounds (b : Q) {m : Q} (h : ptOK m = true) {c : Nat} (hlo : negLoOK (zyU c m) = true)
    (hhi : negHiOK (zyL c m) = true) (hn0 : Q.Le 0 (negLo (zyU c m))) :
    R.Le (R.ofQ (zPL c m)) (R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re) ∧
      R.Le (R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re) (R.ofQ (zPU c m)) := by
  have e : R.Eqv (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re
      (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re :=
    R.eqv_trans (re_thB b _ _) (R.eqv_symm (re_th15 _ _))
  obtain ⟨p1, p2⟩ := P_bounds h hlo hhi hn0
  exact ⟨R.le_of_le_of_eqv p1 (R.exp_respects (R.eqv_symm e)), R.le_of_eqv_of_le (R.exp_respects e) p2⟩

/-- The angle `bm`, and its `cos` and `sin` brackets: `|bm| ≤ thAng b` with `thTerms b` terms. -/
abbrev zbA (b m : Q) : Q := b * m
abbrev thAng (b : Q) : Nat := if Q.Le b (qn 10) then 30 else 38
abbrev thTerms (b : Q) : Nat := if Q.Le b (qn 10) then 120 else 160
abbrev zbcL (b m : Q) : Q := (cpStep PRC (zbA b m) (thTerms b)).2.1 + -(tm (qn (thAng b)) (thTerms b))
abbrev zbcH (b m : Q) : Q := (cpStep PRC (zbA b m) (thTerms b)).2.2 + tm (qn (thAng b)) (thTerms b)
abbrev zbsL (b m : Q) : Q := (spStep PRC (zbA b m) (thTerms b)).2.1 + -(tm (qn (thAng b)) (thTerms b))
abbrev zbsH (b m : Q) : Q := (spStep PRC (zbA b m) (thTerms b)).2.2 + tm (qn (thAng b)) (thTerms b)

theorem thAng_terms (b : Q) : 2 * thAng b ≤ thTerms b :=
  if h : Q.Le b (qn 10) then by
    show 2 * (if Q.Le b (qn 10) then 30 else 38) ≤ (if Q.Le b (qn 10) then 120 else 160)
    rw [if_pos h, if_pos h]; decide
  else by
    show 2 * (if Q.Le b (qn 10) then 30 else 38) ≤ (if Q.Le b (qn 10) then 120 else 160)
    rw [if_neg h, if_neg h]; decide

/-- **The side conditions at `(b, m)`.** -/
def thOK (b m : Q) : Bool := ptOK m && decide (Q.Le 0 b) && decide (Q.Le (Q.abs (zbA b m)) (qn (thAng b)))

theorem thOK_parts {b m : Q} (h : thOK b m = true) :
    ptOK m = true ∧ Q.Le 0 (zbA b m) ∧ Q.Le (Q.abs (zbA b m)) (qn (thAng b)) := by
  unfold thOK at h
  have a2 := xe_band h
  have a1 := xe_band a2.1
  exact ⟨a1.1, Q.mul_nonneg (of_decide_eq_true a1.2) (ptOK_parts a1.1).1, of_decide_eq_true a2.2⟩

theorem trig_bounds {b m : Q} (h : thOK b m = true) :
    (R.Le (R.ofQ (zbcL b m)) (R.cos (R.ofQ (zbA b m))) ∧ R.Le (R.cos (R.ofQ (zbA b m))) (R.ofQ (zbcH b m))) ∧
      (R.Le (R.ofQ (zbsL b m)) (R.sin (R.ofQ (zbA b m))) ∧ R.Le (R.sin (R.ofQ (zbA b m))) (R.ofQ (zbsH b m))) := by
  obtain ⟨_, h0, h23⟩ := thOK_parts h
  exact ⟨⟨cos_lo_step h0 h23 PRC (thAng_terms b), cos_hi_step h0 h23 PRC (thAng_terms b)⟩,
    ⟨sin_lo_step h0 h23 PRC (thAng_terms b), sin_hi_step h0 h23 PRC (thAng_terms b)⟩⟩

/-- The imaginary part of `e^z`. -/
theorem cexp_im_eqv (z : C) : R.Eqv (cexp z).im (R.exp z.re * R.sin z.im) := by
  show R.Eqv (R.exp z.re * R.sin z.im + R.ofQ 0 * R.cos z.im) _
  exact RE.eqv [R.exp z.re * R.sin z.im, R.cos z.im] (e1 := .add (.var 0) (.mul (.const 0) (.var 1)))
    (e2 := .var 0) fun v => show Q.Eqv (v 0 + 0 * v 1) (v 0) by generalize v 0 = a; generalize v 1 = b; pring

/-- `Φ_c(m)` at the centre, written as `P·(cos, sin)` of its exponent's parts (up to `R.Eqv`). -/
theorem thB_parts (b : Q) (c : Nat) (m : Q) :
    R.Eqv (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).re
        (R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re *
          R.cos (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im) ∧
      R.Eqv (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).im
        (R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re *
          R.sin (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im) :=
  ⟨cexp_re_eqv _, cexp_im_eqv _⟩

theorem im_angle (b : Q) (c : Nat) (m : Q) :
    R.Eqv (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im (R.ofQ (zbA b m)) :=
  R.eqv_trans (im_thB b _ _) (RE.eqv [] (e1 := .mul (.const b) (.const m)) (e2 := .const (zbA b m))
    fun _ => Q.eqv_refl' _)

/-- The four certified ends for term `c` at `(b, m)`. -/
abbrev thReL (b : Q) (c : Nat) (m : Q) : Q := encLo (zPL c m) (zPU c m) (zbcL b m)
abbrev thReH (b : Q) (c : Nat) (m : Q) : Q := encHi (zPL c m) (zPU c m) (zbcH b m)
abbrev thImL (b : Q) (c : Nat) (m : Q) : Q := encLo (zPL c m) (zPU c m) (zbsL b m)
abbrev thImH (b : Q) (c : Nat) (m : Q) : Q := encHi (zPL c m) (zPU c m) (zbsH b m)

/-- **The enclosure of `Φ_c(m)` at the centre `1/4 + ib`**: both parts, both directions. -/
theorem th_enc {b m : Q} (h : thOK b m = true) {c : Nat} (hlo : negLoOK (zyU c m) = true)
    (hhi : negHiOK (zyL c m) = true) (hn0 : Q.Le 0 (negLo (zyU c m))) :
    (R.Le (R.ofQ (thReL b c m)) (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).re ∧
      R.Le (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).re (R.ofQ (thReH b c m))) ∧
    (R.Le (R.ofQ (thImL b c m)) (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).im ∧
      R.Le (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).im (R.ofQ (thImH b c m))) := by
  have hpt := (thOK_parts h).1
  obtain ⟨p1, p2⟩ := PB_bounds b hpt hlo hhi hn0
  obtain ⟨⟨c1, c2⟩, ⟨s1, s2⟩⟩ := trig_bounds h
  have hPL : Q.Le 0 (zPL c m) := rdn_nonneg PRC (Q.mul_nonneg (ptOK_parts hpt).2.2.2.2.2.2.2.2.1 hn0)
  have ea := im_angle b c m
  obtain ⟨er, ei⟩ := thB_parts b c m
  refine ⟨⟨R.le_of_le_of_eqv ?_ (R.eqv_symm er), R.le_of_eqv_of_le er ?_⟩,
    ⟨R.le_of_le_of_eqv ?_ (R.eqv_symm ei), R.le_of_eqv_of_le ei ?_⟩⟩ <;>
  generalize R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re = P at p1 p2
  · exact lo_enc p1 p2 hPL (R.le_of_le_of_eqv c1 (R.cos_respects (R.eqv_symm ea)))
  · exact hi_enc p1 p2 hPL (R.le_of_eqv_of_le (R.cos_respects ea) c2)
  · exact lo_enc p1 p2 hPL (R.le_of_le_of_eqv s1 (R.sin_respects (R.eqv_symm ea)))
  · exact hi_enc p1 p2 hPL (R.le_of_eqv_of_le (R.sin_respects ea) s2)

/-- The side conditions of the two theta terms used, `c = 0, 1`, come from `ptOK`. -/
theorem side0 {b m : Q} (h : thOK b m = true) :
    negLoOK (zyU 0 m) = true ∧ negHiOK (zyL 0 m) = true ∧ Q.Le 0 (negLo (zyU 0 m)) :=
  have p := ptOK_parts (thOK_parts h).1
  ⟨p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1⟩

theorem side1 {b m : Q} (h : thOK b m = true) :
    negLoOK (zyU 1 m) = true ∧ negHiOK (zyL 1 m) = true ∧ Q.Le 0 (negLo (zyU 1 m)) :=
  have p := ptOK_parts (thOK_parts h).1
  ⟨p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2⟩

/-- A smoke test in the kernel: `sin 1 ≥ 0.84` from 12 rounded steps at `2^{-40}`. -/
theorem sin1_check : Q.Le (Q.frac (Z.ofNat 84) 99) ((spStep 40 1 12).2.1 + -(tm (qn 1) 12)) := by decide +kernel

end C

end TDLean.PureReal
