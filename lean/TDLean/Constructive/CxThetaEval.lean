/-
  TDLean.Constructive.CxThetaEval -- **W280 (part 1): certified values of the theta terms at any
  centre `w₀ = 1/4 + ib`**, for the polynomial model of `ξ` on the box `0 ≤ Im s ≤ 15`.

  * a single-pass rounded `sin` (`Cx.spStep`), bracketing `sinT` like `Cx.cpStep` brackets `cosT`,
    and `sin q ∈ [sinLo, sinHi]` for `0 ≤ q ≤ M` (`Cx.sin_lo_step`, `Cx.sin_hi_step`);
  * enclosures of a product `P·c` with `P ∈ [PL, PU]`, `PL ≥ 0`, `c ∈ [cL, cH]` of either sign
    (`Cx.encLo`, `Cx.encHi`);
  * **both parts of `Φ_c(m) = e^{w₀m − π(c+1)²eᵐ}`, from below and above**, at a rational midpoint
    `m` with `ptOK m` and `0 ≤ bm ≤ thAng b` (`Cx.thRe_lo`, `Cx.thRe_hi`, `Cx.thIm_lo`, `Cx.thIm_hi`).
    `Cx.CxXiEval` gave only `Re Φ ≥ …` at `b = 15/2`; off the critical line both parts and both
    directions are needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiEval
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.sin_ofQ_geM {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ (sinT a K + -(tm (mq M) K))) (R.sin (R.ofQ a)) := fun n =>
  shift_ge (Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (R.ofSeries_ofQ_closeM sinSeries ha hK n))) (invSucc_nonneg n)

theorem R.sin_ofQ_leM {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.sin (R.ofQ a)) (R.ofQ (sinT a K + tm (mq M) K)) := fun n =>
  shift_le (Q.le_add_of_abs_sub_le (R.ofSeries_ofQ_closeM sinSeries ha hK n)) (invSucc_nonneg n)

namespace Cx

/-! ## Single-pass `sin` -/

/-- One step of the rounded alternating sum: terms of degree `2k+1 → 2k+3`, sums `k → k+1`. -/
def spStepF (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : (Q × Q) × (Q × Q) :=
  (fun tl th => if (k + 1) % 2 = 0 then ((tl, th), (rdn P (st.2.1 + tl), rup P (st.2.2 + th)))
    else ((tl, th), (rdn P (st.2.1 + -th), rup P (st.2.2 + -tl))))
    (rdn P (rdn P (st.1.1 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2)))
    (rup P (rup P (st.1.2 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2)))

def spStep (P : Nat) (q : Q) : Nat → (Q × Q) × (Q × Q)
  | 0 => ((tm q 1, tm q 1), (tm q 1, tm q 1))
  | k + 1 => spStepF P q k (spStep P q k)

theorem spStep_spec (P : Nat) {q : Q} (hq : Q.Le 0 q) : ∀ k,
    (Q.Le 0 (spStep P q k).1.1 ∧ Q.Le (spStep P q k).1.1 (tm q (2 * k + 1)) ∧
        Q.Le (tm q (2 * k + 1)) (spStep P q k).1.2) ∧
      Q.Le (spStep P q k).2.1 (sinT q k) ∧ Q.Le (sinT q k) (spStep P q k).2.2
  | 0 => ⟨⟨tm_nonneg' hq 1, Q.le_refl _, Q.le_refl _⟩, Q.le_refl _, Q.le_refl _⟩
  | k + 1 => by
    obtain ⟨⟨h0, h1, h2⟩, h3, h4⟩ := spStep_spec P hq k
    have c1 := invSucc_nonneg (2 * k + 1)
    have c2 := invSucc_nonneg (2 * k + 2)
    have a0 := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hq) c1)
    have a1 := Q.le_trans (rdn_le P _) (mul3_leQ h0 h1 hq c1)
    have tl0 := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg a0 hq) c2)
    have tl1 : Q.Le (rdn P (rdn P ((spStep P q k).1.1 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2)))
        (tm q (2 * (k + 1) + 1)) :=
      Q.le_trans (rdn_le P _) (mul3_leQ a0 a1 hq c2)
    have b1 := Q.le_trans (mul3_leQ (tm_nonneg' hq _) h2 hq c1) (rup_ge P _)
    have th1 : Q.Le (tm q (2 * (k + 1) + 1))
        (rup P (rup P ((spStep P q k).1.2 * q * invSucc (2 * k + 1)) * q * invSucc (2 * k + 2))) :=
      Q.le_trans (mul3_leQ (tm_nonneg' hq _) b1 hq c2) (rup_ge P _)
    rw [show spStep P q (k + 1) = spStepF P q k (spStep P q k) from rfl]
    unfold spStepF
    dsimp only
    have hc : sinT q (k + 1) = sinT q k + TDLean.Constructive.sgn (k + 1) (tm q (2 * (k + 1) + 1)) := rfl
    rw [hc]
    unfold TDLean.Constructive.sgn
    by_cases h : (k + 1) % 2 = 0
    · rw [if_pos h, if_pos h]
      exact ⟨⟨tl0, tl1, th1⟩, Q.le_trans (rdn_le P _) (Q.add_le_add h3 tl1),
          Q.le_trans (Q.add_le_add h4 th1) (rup_ge P _)⟩
    · rw [if_neg h, if_neg h]
      exact ⟨⟨tl0, tl1, th1⟩, Q.le_trans (rdn_le P _) (Q.add_le_add h3 (Q.neg_le_neg' th1)),
          Q.le_trans (Q.add_le_add h4 (Q.neg_le_neg' tl1)) (rup_ge P _)⟩

/-- **`sin q ≥ sinLo − M^K/K!`** for `0 ≤ q ≤ M`. -/
theorem sin_lo_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ ((spStep P q K).2.1 + -(tm (mq M) K))) (R.sin (R.ofQ q)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (spStep_spec P hq K).2.1 (Q.le_refl _))) (R.sin_ofQ_geM hM hK)

/-- **`sin q ≤ sinHi + M^K/K!`**. -/
theorem sin_hi_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.sin (R.ofQ q)) (R.ofQ ((spStep P q K).2.2 + tm (mq M) K)) :=
  R.le_trans (R.sin_ofQ_leM hM hK) (R.ofQ_le (Q.add_le_add (spStep_spec P hq K).2.2 (Q.le_refl _)))

/-! ## Enclosing a product `P·c`, `P ≥ 0` -/

/-- Lower end of `[PL, PU]·[cL, ·]`. -/
def encLo (PL PU cL : Q) : Q := if Q.Le 0 cL then PL * cL else PU * cL
/-- Upper end of `[PL, PU]·[·, cH]`. -/
def encHi (PL PU cH : Q) : Q := -encLo PL PU (-cH)

theorem lo_enc {P co : R} {PL PU cL : Q} (p1 : R.Le (R.ofQ PL) P) (p2 : R.Le P (R.ofQ PU)) (hPL : Q.Le 0 PL)
    (k1 : R.Le (R.ofQ cL) co) : R.Le (R.ofQ (encLo PL PU cL)) (P * co) := by
  have hP0 : R.Le (R.ofQ 0) P := R.le_trans (R.ofQ_le hPL) p1
  unfold encLo
  split
  · rename_i hcl
    exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (PL * cL))
      (e2 := .mul (.const PL) (.const cL)) fun _ => Q.eqv_refl _)) (R.mul_le_mul_nonneg p1 (R.ofQ_le hcl)))
      (R.mul_le_mul_left' hP0 k1)
  · rename_i hcl
    have hcl' : Q.Le cL 0 := Q.le_of_lt (Q.lt_of_not_le hcl)
    have hA : R.Le (R.ofQ (PU * cL)) (P * R.ofQ cL) := by
      have hd : R.Le (R.ofQ 0) ((R.ofQ PU + -P) * -R.ofQ cL) :=
        R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [P] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0)))
          fun v => by qr2)) (R.add_le_add p2 (R.le_refl _))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
            (e2 := .neg (.const 0)) fun v => by qr2)) (R.neg_le_neg (R.ofQ_le hcl')))
      refine R.le_trans (R.le_of_eqv (RE.eqv [P] (e1 := .const (PU * cL))
        (e2 := .add (.mul (.var 0) (.const cL)) (.neg (.mul (.add (.const PU) (.neg (.var 0))) (.neg (.const cL)))))
        fun v => by simp only [RE.ev]; generalize v 0 = y; generalize PU = a; generalize cL = b
                    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hd)) (R.le_of_eqv (RE.eqv [P * R.ofQ cL]
          (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)))
    exact R.le_trans hA (R.mul_le_mul_left' hP0 k1)

theorem hi_enc {P co : R} {PL PU cH : Q} (p1 : R.Le (R.ofQ PL) P) (p2 : R.Le P (R.ofQ PU)) (hPL : Q.Le 0 PL)
    (k2 : R.Le co (R.ofQ cH)) : R.Le (P * co) (R.ofQ (encHi PL PU cH)) := by
  have k1 : R.Le (R.ofQ (-cH)) (-co) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-cH)) (e2 := .neg (.const cH)) fun _ => Q.eqv_refl _))
      (R.neg_le_neg k2)
  have l := R.neg_le_neg (lo_enc p1 p2 hPL k1)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans l (R.le_of_eqv ?_))
  · exact RE.eqv [P, co] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.var 0) (.neg (.var 1))))
      fun v => by qr2
  · exact RE.eqv [] (e1 := .neg (.const (encLo PL PU (-cH)))) (e2 := .const (encHi PL PU cH)) fun _ => Q.eqv_refl _

/-! ## The theta terms at `w₀ = 1/4 + ib` -/

/-- The centre `1/4 + ib`. -/
abbrev vB (b : Q) : Cx := ⟨R.ofQ (invSucc 3), R.ofQ b⟩

theorem re_thB (b : Q) (C x : R) :
    R.Eqv (vB b * ofR x + -ofR (C * R.exp x)).re (R.ofQ (invSucc 3) * x + -(C * R.exp x)) := by
  show R.Eqv (R.ofQ (invSucc 3) * x + -(R.ofQ b * R.ofQ 0) + -(C * R.exp x)) _
  exact R.add_respects (RE.eqv [x] (e1 := .add (.mul (.const (invSucc 3)) (.var 0))
    (.neg (.mul (.const b) (.const 0)))) (e2 := .mul (.const (invSucc 3)) (.var 0))
    fun v => by qrh2) (R.eqv_refl _)

theorem im_thB (b : Q) (C x : R) : R.Eqv (vB b * ofR x + -ofR (C * R.exp x)).im (R.ofQ b * x) := by
  show R.Eqv (R.ofQ (invSucc 3) * R.ofQ 0 + R.ofQ b * x + -(R.ofQ 0)) _
  exact RE.eqv [x] (e1 := .add (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const b) (.var 0)))
    (.neg (.const 0))) (e2 := .mul (.const b) (.var 0)) fun v => by qrh2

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

/-- The angle `bm`, and its `cos` and `sin` brackets: `|bm| ≤ thAng b` with `thTerms b` terms, where
`thAng = 30, thTerms = 120` for `b ≤ 10` and `thAng = 38, thTerms = 160` beyond (W566, for `b = 101/8`). -/
abbrev zbA (b m : Q) : Q := b * m
abbrev thAng (b : Q) : Nat := if Q.Le b (mq 10) then 30 else 38
abbrev thTerms (b : Q) : Nat := if Q.Le b (mq 10) then 120 else 160
abbrev zbcL (b m : Q) : Q := (cpStep PRC (zbA b m) (thTerms b)).2.1 + -(tm (mq (thAng b)) (thTerms b))
abbrev zbcH (b m : Q) : Q := (cpStep PRC (zbA b m) (thTerms b)).2.2 + tm (mq (thAng b)) (thTerms b)
abbrev zbsL (b m : Q) : Q := (spStep PRC (zbA b m) (thTerms b)).2.1 + -(tm (mq (thAng b)) (thTerms b))
abbrev zbsH (b m : Q) : Q := (spStep PRC (zbA b m) (thTerms b)).2.2 + tm (mq (thAng b)) (thTerms b)

theorem thAng_terms (b : Q) : 2 * thAng b ≤ thTerms b := by
  unfold thAng thTerms; split <;> decide

/-- **The side conditions at `(b, m)`.** -/
def thOK (b m : Q) : Bool := ptOK m && decide (Q.Le 0 b) && decide (Q.Le (Q.abs (zbA b m)) (mq (thAng b)))

theorem thOK_parts {b m : Q} (h : thOK b m = true) :
    ptOK m = true ∧ Q.Le 0 (zbA b m) ∧ Q.Le (Q.abs (zbA b m)) (mq (thAng b)) := by
  unfold thOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, Q.mul_nonneg h.1.2 (ptOK_parts h.1.1).1, h.2⟩

theorem trig_bounds {b m : Q} (h : thOK b m = true) :
    (R.Le (R.ofQ (zbcL b m)) (R.cos (R.ofQ (zbA b m))) ∧ R.Le (R.cos (R.ofQ (zbA b m))) (R.ofQ (zbcH b m))) ∧
      (R.Le (R.ofQ (zbsL b m)) (R.sin (R.ofQ (zbA b m))) ∧ R.Le (R.sin (R.ofQ (zbA b m))) (R.ofQ (zbsH b m))) := by
  obtain ⟨_, h0, h23⟩ := thOK_parts h
  exact ⟨⟨cos_lo_step h0 h23 PRC (thAng_terms b), cos_hi_step h0 h23 PRC (thAng_terms b)⟩,
    ⟨sin_lo_step h0 h23 PRC (thAng_terms b), sin_hi_step h0 h23 PRC (thAng_terms b)⟩⟩

/-- `Φ_c(m)` at the centre, written as `P·(cos, sin)` of its exponent's parts. -/
theorem thB_parts (b : Q) (c : Nat) (m : Q) :
    (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).re =
        R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re *
          R.cos (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im ∧
      (thPhi (vB b) (R.exp (R.Lm c)) (R.ofQ m)).im =
        R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re *
          R.sin (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im := ⟨rfl, rfl⟩

theorem im_angle (b : Q) (c : Nat) (m : Q) :
    R.Eqv (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im (R.ofQ (zbA b m)) :=
  R.eqv_trans (im_thB b _ _) (RE.eqv [] (e1 := .mul (.const b) (.const m)) (e2 := .const (zbA b m))
    fun _ => Q.eqv_refl _)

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
  rw [(thB_parts b c m).1, (thB_parts b c m).2]
  generalize R.exp (vB b * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re = P at p1 p2
  have c1' := R.le_of_le_of_eqv c1 (R.cos_respects (R.eqv_symm ea))
  have c2' := R.le_of_eqv_of_le (R.cos_respects ea) c2
  have s1' := R.le_of_le_of_eqv s1 (R.sin_respects (R.eqv_symm ea))
  have s2' := R.le_of_eqv_of_le (R.sin_respects ea) s2
  exact ⟨⟨lo_enc p1 p2 hPL c1', hi_enc p1 p2 hPL c2'⟩, ⟨lo_enc p1 p2 hPL s1', hi_enc p1 p2 hPL s2'⟩⟩

/-- The side conditions of the two theta terms used, `c = 0, 1`, come from `ptOK`. -/
theorem side0 {b m : Q} (h : thOK b m = true) :
    negLoOK (zyU 0 m) = true ∧ negHiOK (zyL 0 m) = true ∧ Q.Le 0 (negLo (zyU 0 m)) :=
  have p := ptOK_parts (thOK_parts h).1
  ⟨p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1⟩

theorem side1 {b m : Q} (h : thOK b m = true) :
    negLoOK (zyU 1 m) = true ∧ negHiOK (zyL 1 m) = true ∧ Q.Le 0 (negLo (zyU 1 m)) :=
  have p := ptOK_parts (thOK_parts h).1
  ⟨p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2⟩

end Cx

end TDLean.Constructive
