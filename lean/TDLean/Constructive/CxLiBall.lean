/-
  TDLean.Constructive.CxLiBall -- **W1034: certified moments of one piece** (move 14, L2).

  At real `v = v₀ ∈ [0, 1/2]` and a dyadic piece `[a, b] = [n_a/2¹², n_b/2¹²] ⊂ [0, 3]` with midpoint `m`, the kernel
  computes balls for the Taylor coefficients `e₀, …, e₃` of `g_v = e^{vx − πeˣ} + e^{vx − 4πeˣ}` at `m` from
  enclosures of `e^{v₀m}`, `eᵐ`, `π` and `e^{−y}` (`Cx.liNegLo`, `Cx.liNegHi` extend the evaluator of `CxXiEval`
  to `40 < y ≤ 160` through `e^{−y} = (e^{−y/4})⁴`), checks them against stored dyadic balls (scale `2⁻¹²⁰`) and
  checks a stored bound for the two quartic remainder constants (`Cx.liPieceOK`). Then for every `k`
  (**`Cx.li_piece_ball`**)

      ∫_a^b xᵏ g_v(x) dx ∈ ball( Σᵢ ẽᵢ J_{k,i},  Σᵢ r̃ᵢ |J_{k,i}| + (2/5) K̃ bᵏ δ⁵ ),

  with `J_{k,i}` the exact rationals of W1033.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiTheta

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `e^{−y}` up to `y = 160` -/

/-- Lower bound of `e^{−y}`. -/
def liNegLo (y : Q) : Q :=
  if Q.Le y (mq 40) then negLo y
  else if Q.Le y (mq 160) then negLo (y * invSucc 3) * negLo (y * invSucc 3) * (negLo (y * invSucc 3) * negLo (y * invSucc 3))
  else 0

/-- Upper bound of `e^{−y}`. -/
def liNegHi (y : Q) : Q :=
  if Q.Le y (mq 40) then negHi y
  else if Q.Le y (mq 160) then negHi (y * invSucc 3) * negHi (y * invSucc 3) * (negHi (y * invSucc 3) * negHi (y * invSucc 3))
  else negHi (mq 40) * negHi (mq 40) * (negHi (mq 40) * negHi (mq 40))

def liNegLoOK (y : Q) : Bool :=
  if Q.Le y (mq 40) then negLoOK y && decide (Q.Le 0 (negLo y))
  else if Q.Le y (mq 160) then negLoOK (y * invSucc 3) && decide (Q.Le 0 (negLo (y * invSucc 3)))
  else true

def liNegHiOK (y : Q) : Bool :=
  if Q.Le y (mq 40) then negHiOK y
  else if Q.Le y (mq 160) then negHiOK (y * invSucc 3)
  else negHiOK (mq 40) && decide (Q.Le (mq 160) y)

theorem li_exp4 (y : Q) : R.Eqv (R.exp (-R.ofQ y))
    (R.exp (-R.ofQ (y * invSucc 3)) * R.exp (-R.ofQ (y * invSucc 3)) *
      (R.exp (-R.ofQ (y * invSucc 3)) * R.exp (-R.ofQ (y * invSucc 3)))) := by
  have e : R.Eqv (-R.ofQ y) ((-R.ofQ (y * invSucc 3) + -R.ofQ (y * invSucc 3)) +
      (-R.ofQ (y * invSucc 3) + -R.ofQ (y * invSucc 3))) :=
    RE.eqv [] (e1 := .neg (.const y)) (e2 := .add (.add (.neg (.const (y * invSucc 3))) (.neg (.const (y * invSucc 3))))
      (.add (.neg (.const (y * invSucc 3))) (.neg (.const (y * invSucc 3))))) fun v => by qrc
  exact R.eqv_trans (R.exp_respects e) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.exp_add _ _)))

theorem li_q4_lo {E : R} {L : Q} (h : R.Le (R.ofQ L) E) (h0 : Q.Le 0 L) : R.Le (R.ofQ (L * L * (L * L))) (E * E * (E * E)) :=
  prod_lo (prod_lo h h h0 h0) (prod_lo h h h0 h0) (Q.mul_nonneg h0 h0) (Q.mul_nonneg h0 h0)

theorem li_q4_hi {E : R} {H : Q} (h : R.Le E (R.ofQ H)) (h0 : R.Le (R.ofQ 0) E) : R.Le (E * E * (E * E)) (R.ofQ (H * H * (H * H))) :=
  prod_hi (prod_hi h h h0 h0) (prod_hi h h h0 h0) (R.mul_nonneg h0 h0) (R.mul_nonneg h0 h0)

theorem liNegLo_spec {y : Q} (h : liNegLoOK y = true) : R.Le (R.ofQ (liNegLo y)) (R.exp (-R.ofQ y)) ∧ Q.Le 0 (liNegLo y) := by
  unfold liNegLoOK at h; unfold liNegLo
  split
  · rename_i h1; rw [if_pos h1] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨negLo_spec h.1, h.2⟩
  · rename_i h1; rw [if_neg h1] at h
    split
    · rename_i h2; rw [if_pos h2] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨R.le_of_le_of_eqv (li_q4_lo (negLo_spec h.1) h.2) (R.eqv_symm (li_exp4 y)),
        Q.mul_nonneg (Q.mul_nonneg h.2 h.2) (Q.mul_nonneg h.2 h.2)⟩
    · exact ⟨R.exp_nonneg _, Q.le_refl _⟩

theorem liNegHi_spec {y : Q} (h : liNegHiOK y = true) : R.Le (R.exp (-R.ofQ y)) (R.ofQ (liNegHi y)) := by
  unfold liNegHiOK at h; unfold liNegHi
  split
  · rename_i h1; rw [if_pos h1] at h; exact negHi_spec h
  · rename_i h1; rw [if_neg h1] at h
    split
    · rename_i h2; rw [if_pos h2] at h
      exact R.le_of_eqv_of_le (li_exp4 y) (li_q4_hi (negHi_spec h) (R.exp_nonneg _))
    · rename_i h2; rw [if_neg h2] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le h.2))) (R.le_of_eqv_of_le (li_exp4 (mq 160)) ?_)
      have e : Q.Eqv (mq 160 * invSucc 3) (mq 40) := by decide +kernel
      have h4 : R.Le (R.exp (-R.ofQ (mq 160 * invSucc 3))) (R.ofQ (negHi (mq 40))) :=
        R.le_of_eqv_of_le (R.exp_respects (R.neg_respects (R.ofQ_eqv e))) (negHi_spec h.1)
      exact li_q4_hi h4 (R.exp_nonneg _)

/-! ## The theta term at a rational point -/

/-- Enclosure of `Φ_c(m) = e^{v₀m − π(c+1)²eᵐ}`. -/
abbrev liPhL (v0 : Q) (c : Nat) (m : Q) : Q := rdn PRC (expLo (v0 * m) 30 * liNegLo (zyU c m))
abbrev liPhH (v0 : Q) (c : Nat) (m : Q) : Q := rup PRC (expHi (v0 * m) 30 * liNegHi (zyL c m))

/-- The side conditions at `m`. -/
def liPtOK (v0 m : Q) : Bool :=
  ptOK m && expOK (v0 * m) 30 && decide (Q.Le 0 (expLo (v0 * m) 30)) && liNegLoOK (zyU 0 m) && liNegHiOK (zyL 0 m) &&
    liNegLoOK (zyU 1 m) && liNegHiOK (zyL 1 m)

theorem li_ph_alg (v0 m : Q) (Y : R) :
    Eqv (ofR (R.ofQ v0) * ofR (R.ofQ m) + -ofR Y) (ofR (R.ofQ (v0 * m) + -Y)) :=
  ⟨RE.eqv [Y] (e1 := .add (.add (.mul (.const v0) (.const m)) (.neg (.mul (.const 0) (.const 0)))) (.neg (.var 0)))
      (e2 := .add (.const (v0 * m)) (.neg (.var 0))) fun v => by qrc,
   RE.eqv [Y] (e1 := .add (.add (.mul (.const v0) (.const 0)) (.mul (.const 0) (.const m))) (.neg (.const 0)))
      (e2 := .const 0) fun v => by qrc⟩

/-- `Φ_c(m)` is real. -/
theorem li_ph_real (v0 : Q) (c : Nat) (m : Q) :
    Eqv (liPh (ofR (R.ofQ v0)) c m) (ofR (R.exp (R.ofQ (v0 * m)) * R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m))))) :=
  eqv_trans (exp_respects (li_ph_alg v0 m _)) (eqv_trans (exp_ofR _) (ofR_respects' (R.exp_add _ _)))

theorem li_ph_bounds {v0 m : Q} (h : liPtOK v0 m = true) (c : Nat) (hc : c = 0 ∨ c = 1) :
    R.Le (R.ofQ (liPhL v0 c m)) (R.exp (R.ofQ (v0 * m)) * R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m)))) ∧
      R.Le (R.exp (R.ofQ (v0 * m)) * R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m)))) (R.ofQ (liPhH v0 c m)) := by
  unfold liPtOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, he0⟩, l0⟩, h0⟩, l1⟩, h1⟩ := h
  obtain ⟨y1, y2⟩ := y_bounds hp c
  obtain ⟨f1, f2⟩ := expEnc_spec he
  have hl : liNegLoOK (zyU c m) = true := by rcases hc with rfl | rfl; exact l0; exact l1
  have hh : liNegHiOK (zyL c m) = true := by rcases hc with rfl | rfl; exact h0; exact h1
  obtain ⟨n1, n10⟩ := liNegLo_spec hl
  have n1' : R.Le (R.ofQ (liNegLo (zyU c m))) (R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m)))) :=
    R.le_trans n1 (R.exp_mono (R.neg_le_neg y2))
  have n2 : R.Le (R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m)))) (R.ofQ (liNegHi (zyL c m))) :=
    R.le_trans (R.exp_mono (R.neg_le_neg y1)) (liNegHi_spec hh)
  exact ⟨R.le_trans (R.ofQ_le (rdn_le PRC _)) (prod_lo f1 n1' he0 n10),
    R.le_trans (prod_hi f2 n2 (R.exp_nonneg _) (R.exp_nonneg _)) (R.ofQ_le (rup_ge PRC _))⟩

/-! ## Balls of the coefficients -/

theorem li_InB_congr {z z' : Cx} {a b r : Q} (e : Eqv z z') (h : InB z a b r) : InB z' a b r :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) h

abbrev liBPh (v0 : Q) (c : Nat) (m : Q) : Bl :=
  ((liPhL v0 c m + liPhH v0 c m) * invSucc 1, 0, (liPhH v0 c m + -liPhL v0 c m) * invSucc 1)
abbrev liBY (c : Nat) (m : Q) : Bl := ((zyL c m + zyU c m) * invSucc 1, 0, (zyU c m + -zyL c m) * invSucc 1)
abbrev liBA (v0 : Q) (c : Nat) (m : Q) : Bl := bAdd (v0, 0, 0) (bNeg (liBY c m))
abbrev liBE0 (v0 : Q) (c : Nat) (m : Q) : Bl := liBPh v0 c m
abbrev liBE1 (v0 : Q) (c : Nat) (m : Q) : Bl := bMul (liBA v0 c m) (liBPh v0 c m)
abbrev liBE2 (v0 : Q) (c : Nat) (m : Q) : Bl :=
  bMul (bMul (bAdd (bMul (liBA v0 c m) (liBA v0 c m)) (bNeg (liBY c m))) (liBPh v0 c m)) (invSucc 1, 0, 0)
abbrev liBE3 (v0 : Q) (c : Nat) (m : Q) : Bl :=
  bMul (bMul (bAdd (bAdd (bMul (bMul (liBA v0 c m) (liBA v0 c m)) (liBA v0 c m))
    (bNeg (bAdd (bAdd (bMul (liBA v0 c m) (liBY c m)) (bMul (liBA v0 c m) (liBY c m))) (bMul (liBA v0 c m) (liBY c m)))))
    (bNeg (liBY c m))) (liBPh v0 c m)) (invSucc 5, 0, 0)

theorem li_ball_ph {v0 m : Q} (h : liPtOK v0 m = true) (c : Nat) (hc : c = 0 ∨ c = 1) :
    InBl (liPh (ofR (R.ofQ v0)) c m) (liBPh v0 c m) :=
  li_InB_congr (eqv_symm (li_ph_real v0 c m)) (ball_real (li_ph_bounds h c hc).1 (li_ph_bounds h c hc).2)

theorem li_ball_y {v0 m : Q} (h : liPtOK v0 m = true) (c : Nat) : InBl (liY c m) (liBY c m) := by
  have hp : ptOK m = true := by
    unfold liPtOK at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1
  exact ball_real (y_bounds hp c).1 (y_bounds hp c).2

theorem li_ball_e {v0 m : Q} (h : liPtOK v0 m = true) (c : Nat) (hc : c = 0 ∨ c = 1) :
    InBl (liE0 (ofR (R.ofQ v0)) c m) (liBE0 v0 c m) ∧ InBl (liE1 (ofR (R.ofQ v0)) c m) (liBE1 v0 c m) ∧
      InBl (liE2 (ofR (R.ofQ v0)) c m) (liBE2 v0 c m) ∧ InBl (liE3 (ofR (R.ofQ v0)) c m) (liBE3 v0 c m) := by
  have P := li_ball_ph h c hc
  have Y := li_ball_y h c
  have A : InBl (liA (ofR (R.ofQ v0)) c m) (liBA v0 c m) := ball_add (ball_cq v0 0) (ball_neg Y)
  exact ⟨P, ball_mul A P, ball_mul (ball_mul (ball_add (ball_mul A A) (ball_neg Y)) P) (ball_cq _ 0),
    ball_mul (ball_mul (ball_add (ball_add (ball_mul (ball_mul A A) A) (ball_neg (ball_add (ball_add (ball_mul A Y)
      (ball_mul A Y)) (ball_mul A Y)))) (ball_neg Y)) P) (ball_cq _ 0)⟩

/-! ## Stored dyadic balls -/

/-- The storing scale `2^{120}`. -/
abbrev liP : Nat := 120
def liSc (n : Int) : Q := ⟨n, 2 ^ liP, Nat.pow_pos (by decide)⟩

/-- The stored ball `(n₁ 2⁻¹²⁰, 0, n₂ 2⁻¹²⁰)` contains the computed ball `u`. -/
def liIn (u : Bl) (n : Int × Int) : Bool :=
  decide (Q.Le (Q.abs (u.1 + -liSc n.1) + Q.abs (u.2.1 + -0) + u.2.2) (liSc n.2))

theorem liIn_spec {z : Cx} {u : Bl} {n : Int × Int} (hz : InBl z u) (h : liIn u n = true) :
    InB z (liSc n.1) 0 (liSc n.2) := by
  have h' : Q.Le (Q.abs (u.1 + -liSc n.1) + Q.abs (u.2.1 + -0) + u.2.2) (liSc n.2) := by
    unfold liIn at h; simpa only [decide_eq_true_eq] using h
  have e : Eqv (z + -cq (liSc n.1) 0) ((z + -cq u.1 u.2.1) + cq (u.1 + -liSc n.1) (u.2.1 + -0)) :=
    ⟨RE.eqv [(z).re, (z).im] (e1 := (.add (.var 0) (.neg (.const (liSc n.1)))))
      (e2 := (.add (.add (.var 0) (.neg (.const u.1))) (.const (u.1 + -liSc n.1)))) fun v => by qrc,
    RE.eqv [(z).re, (z).im] (e1 := (.add (.var 1) (.neg (.const 0))))
      (e2 := (.add (.add (.var 1) (.neg (.const u.2.1))) (.const (u.2.1 + -0)))) fun v => by qrc⟩
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (normAddB hz (norm_cq _ _)) (R.ofQ_le ?_))
  exact Q.le_of_le_of_eqv (Q.le_trans (Q.le_of_eqv (Q.add_comm _ _)) h') (Q.eqv_refl _)

/-! ## The piece check -/

/-- **A stored piece**: ends `n_a, n_b` (scale `2⁻¹²`), the balls of `e₀, …, e₃` and a bound for `K₀ + K₁`. -/
abbrev LP := Nat × Nat × (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) × Int

abbrev lpA (p : LP) : Q := ⟨(p.1 : Int), 4096, by decide⟩
abbrev lpB (p : LP) : Q := ⟨(p.2.1 : Int), 4096, by decide⟩
abbrev lpM (p : LP) : Q := ⟨((p.1 + p.2.1 : Nat) : Int), 8192, by decide⟩
abbrev lpD (p : LP) : Q := ⟨((p.2.1 - p.1 : Nat) : Int), 8192, by decide⟩
abbrev lpE (p : LP) : Nat → Int × Int
  | 0 => p.2.2.1
  | 1 => p.2.2.2.1
  | 2 => p.2.2.2.2.1
  | _ => p.2.2.2.2.2.1
abbrev lpK (p : LP) : Int := p.2.2.2.2.2.2

/-- `e^δ` and `e^{A δ}` bounds. -/
abbrev liEd (p : LP) : Q := expHi (lpD p) 20
abbrev liArg (v0 : Q) (c : Nat) (p : LP) : Q := (v0 + zyU c (lpM p) * liEd p) * lpD p
abbrev liKc (v0 : Q) (c : Nat) (p : LP) : Q :=
  quartK v0 (zyU c (lpM p)) (liPhH v0 c (lpM p)) (liEd p) (expHi (liArg v0 c p) 20)

/-- **The check of a stored piece.** -/
def liPieceOK (v0 : Q) (p : LP) : Bool :=
  decide (p.1 < p.2.1) && decide (p.2.1 ≤ 3 * 4096) && liPtOK v0 (lpM p) && expOK (lpD p) 20 &&
    expOK (liArg v0 0 p) 20 && expOK (liArg v0 1 p) 20 &&
    liIn (bAdd (liBE0 v0 0 (lpM p)) (liBE0 v0 1 (lpM p))) (lpE p 0) &&
    liIn (bAdd (liBE1 v0 0 (lpM p)) (liBE1 v0 1 (lpM p))) (lpE p 1) &&
    liIn (bAdd (liBE2 v0 0 (lpM p)) (liBE2 v0 1 (lpM p))) (lpE p 2) &&
    liIn (bAdd (liBE3 v0 0 (lpM p)) (liBE3 v0 1 (lpM p))) (lpE p 3) &&
    decide (Q.Le (liKc v0 0 p + liKc v0 1 p) (liSc (lpK p)))

theorem lp_md (p : LP) (h : p.1 < p.2.1) : Q.Eqv (lpM p + -lpD p) (lpA p) ∧ Q.Eqv (lpM p + lpD p) (lpB p) := by
  have e : ((p.2.1 - p.1 : Nat) : Int) = (p.2.1 : Int) - (p.1 : Int) := by omega
  constructor
  · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; rw [e]; push_cast; iring
  · unfold Q.Eqv; simp only [add_num, add_den]; rw [e]; push_cast; iring

/-- The contribution of a piece to the `k`-th moment: centre and radius. -/
abbrev liCen (p : LP) (k : Nat) : Q :=
  liSc (lpE p 0).1 * liJ k (lpM p) (lpD p) 0 + liSc (lpE p 1).1 * liJ k (lpM p) (lpD p) 1 +
    liSc (lpE p 2).1 * liJ k (lpM p) (lpD p) 2 + liSc (lpE p 3).1 * liJ k (lpM p) (lpD p) 3
abbrev liRad (p : LP) (k : Nat) : Q :=
  liSc (lpE p 0).2 * Q.abs (liJ k (lpM p) (lpD p) 0) + liSc (lpE p 1).2 * Q.abs (liJ k (lpM p) (lpD p) 1) +
    liSc (lpE p 2).2 * Q.abs (liJ k (lpM p) (lpD p) 2) + liSc (lpE p 3).2 * Q.abs (liJ k (lpM p) (lpD p) 3) +
    liSc (lpK p) * liPq (lpM p + lpD p) k * (lpD p * lpD p * lpD p * lpD p * lpD p) * (invSucc 4 + invSucc 4)

/-! ## The piece theorem -/

theorem li_abs_lp {n : Nat} (h : n ≤ 3 * 4096) : Q.Le (Q.abs ⟨(n : Int), 4096, by decide⟩) (mq 3) := by
  show ((n : Int).natAbs : Int) * ((1 : Nat) : Int) ≤ ((3 : Nat) : Int) * ((4096 : Nat) : Int)
  rw [Int.natAbs_natCast]; omega

theorem li_InB_mono {z : Cx} {a b r a' b' r' : Q} (ha : Q.Eqv a a') (hb : Q.Eqv b b') (hr : Q.Le r r')
    (h : InB z a b r) : InB z a' b' r' := by
  have e : Eqv (cq a' b') (cq a b) := ⟨R.ofQ_eqv (Q.eqv_symm ha), R.ofQ_eqv (Q.eqv_symm hb)⟩
  unfold InB at h ⊢
  exact R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl z) (neg_respects e)))) (R.le_trans h (R.ofQ_le hr))

theorem li_InB_near {z w : Cx} {a b r E : Q} (hzw : R.Le (norm (z + -w)) (R.ofQ E)) (h : InB w a b r) :
    InB z a b (r + E) := by
  have e : Eqv (z + -cq a b) ((w + -cq a b) + (z + -w)) :=
    ⟨RE.eqv [(z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.var 0) (.neg (.const a))))
      (e2 := (.add (.add (.var 2) (.neg (.const a))) (.add (.var 0) (.neg (.var 2)))))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.var 1) (.neg (.const b))))
      (e2 := (.add (.add (.var 3) (.neg (.const b))) (.add (.var 1) (.neg (.var 3)))))
      fun v => by qrc⟩
  exact R.le_of_eqv_of_le (norm_respects e) (normAddB h hzw)

theorem li_norm_v0 {v0 : Q} (h : Q.Le 0 v0) : R.Le (norm (ofR (R.ofQ v0))) (R.ofQ v0) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le h)))

theorem li_q4m {K K' P D T : Q} (h : Q.Le K K') (hP : Q.Le 0 P) (hD : Q.Le 0 D) (hT : Q.Le 0 T) :
    Q.Le (K * P * D * T) (K' * P * D * T) := by
  unfold Q.Le at *
  simp only [mul_num, mul_den, Int.natCast_mul]
  have e1 : K.num * P.num * D.num * T.num * (↑K'.den * ↑P.den * ↑D.den * ↑T.den) =
      (K.num * ↑K'.den) * (P.num * D.num * T.num * (↑P.den * ↑D.den * ↑T.den)) := by iring
  have e2 : K'.num * P.num * D.num * T.num * (↑K.den * ↑P.den * ↑D.den * ↑T.den) =
      (K'.num * ↑K.den) * (P.num * D.num * T.num * (↑P.den * ↑D.den * ↑T.den)) := by iring
  rw [e1, e2]
  refine Int.mul_le_mul_of_nonneg_right h ?_
  have z0 : (0 : Q).num = 0 := rfl
  have z1 : (0 : Q).den = 1 := rfl
  rw [z0, z1] at hP hD hT
  have h1 : 0 ≤ P.num := by omega
  have h2 : 0 ≤ D.num := by omega
  have h3 : 0 ≤ T.num := by omega
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 h2) h3) (Int.mul_nonneg (Int.mul_nonneg
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))

set_option maxHeartbeats 1000000 in
/-- **The certified moments of a stored piece**: for every `k`, `∫_a^b xᵏ g_v(x) dx` lies in the ball
`(liCen p k, liRad p k)`. -/

theorem li_piece_ball {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) {p : LP} (h : liPieceOK v0 p = true)
    (ha : Q.Le (Q.abs (lpA p)) (mq 3)) (hb : Q.Le (Q.abs (lpB p)) (mq 3)) (k : Nat) :
    InB (intI (fun x => ofR (R.pw x k) * gT (ofR (R.ofQ v0)) x) (li_uci_kgT (R.ofQ_le hv1) k) ha hb)
      (liCen p k) 0 (liRad p k) := by
  unfold liPieceOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hle⟩, hpt⟩, hδ⟩, hA0⟩, hA1⟩, i0⟩, i1⟩, i2⟩, i3⟩, hK⟩ := h
  have hv : R.Le (ofR (R.ofQ v0)).re (R.ofQ (invSucc 1)) := R.ofQ_le hv1
  obtain ⟨emd, emb⟩ := lp_md p hlt
  have hd0 : Q.Le 0 (lpD p) := by
    show ((0 : Int)) * ((8192 : Nat) : Int) ≤ ((p.2.1 - p.1 : Nat) : Int) * ((1 : Nat) : Int)
    push_cast; omega
  have hA0' : Q.Le 0 (lpA p) := by
    show ((0 : Int)) * ((4096 : Nat) : Int) ≤ ((p.1 : Nat) : Int) * ((1 : Nat) : Int)
    push_cast; omega
  have hB3 : Q.Le (lpB p) (mq 3) := by
    show ((p.2.1 : Nat) : Int) * ((1 : Nat) : Int) ≤ ((3 : Nat) : Int) * ((4096 : Nat) : Int)
    push_cast; omega
  have hAB : Q.Le (lpA p) (lpB p) := by
    show ((p.1 : Nat) : Int) * ((4096 : Nat) : Int) ≤ ((p.2.1 : Nat) : Int) * ((4096 : Nat) : Int)
    push_cast; omega
  have h0 : Q.Le 0 (lpM p + -lpD p) := Q.le_of_le_of_eqv hA0' (Q.eqv_symm emd)
  have h3 : Q.Le (lpM p + lpD p) (mq 3) := Q.le_trans (Q.le_of_eqv emb) hB3
  have hb0 : Q.Le 0 (lpM p + lpD p) := Q.le_trans h0 (Q.le_trans (Q.le_of_eqv emd) (Q.le_trans hAB (Q.le_of_eqv (Q.eqv_symm emb))))
  have hp : ptOK (lpM p) = true := by
    unfold liPtOK at hpt; simp only [Bool.and_eq_true] at hpt; exact hpt.1.1.1.1.1.1
  have phb : ∀ c, (c = 0 ∨ c = 1) → R.Le (norm (liPh (ofR (R.ofQ v0)) c (lpM p))) (R.ofQ (liPhH v0 c (lpM p))) :=
    fun c hc => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (li_ph_real v0 c (lpM p))) (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))))) (li_ph_bounds hpt c hc).2
  have hed := (expEnc_spec hδ).2
  have piece := li_piece_gT hv (li_norm_v0 hv0) hd0 h0 h3 (y_bounds hp 0).2 (phb 0 (Or.inl rfl))
    (y_bounds hp 1).2 (phb 1 (Or.inr rfl)) hed (expEnc_spec hA0).2 (expEnc_spec hA1).2 k
  -- the coefficient balls
  obtain ⟨b00, b01, b02, b03⟩ := li_ball_e hpt 0 (Or.inl rfl)
  obtain ⟨b10, b11, b12, b13⟩ := li_ball_e hpt 1 (Or.inr rfl)
  have s0 := liIn_spec (u := bAdd (liBE0 v0 0 (lpM p)) (liBE0 v0 1 (lpM p))) (n := lpE p 0) (ball_add b00 b10) i0
  have s1 := liIn_spec (u := bAdd (liBE1 v0 0 (lpM p)) (liBE1 v0 1 (lpM p))) (n := lpE p 1) (ball_add b01 b11) i1
  have s2 := liIn_spec (u := bAdd (liBE2 v0 0 (lpM p)) (liBE2 v0 1 (lpM p))) (n := lpE p 2) (ball_add b02 b12) i2
  have s3 := liIn_spec (u := bAdd (liBE3 v0 0 (lpM p)) (liBE3 v0 1 (lpM p))) (n := lpE p 3) (ball_add b03 b13) i3
  have bs := ball_add (ball_add (ball_add (ball_mul s0 (ball_cq (liJ k (lpM p) (lpD p) 0) 0))
    (ball_mul s1 (ball_cq (liJ k (lpM p) (lpD p) 1) 0))) (ball_mul s2 (ball_cq (liJ k (lpM p) (lpD p) 2) 0)))
    (ball_mul s3 (ball_cq (liJ k (lpM p) (lpD p) 3) 0))
  have bsJ := li_InB_congr (eqv_symm (li_piece_J _ _ _ _ k (lpM p) (lpD p))) bs
  have near := li_InB_near piece bsJ
  -- move the endpoints
  have eI := intI_endpoints (li_uci_kgT hv k) (li_uci_kgT hv k)
    (fun x y hxy => mul_respects (ofR_respects' (R.pw_respects hxy k)) (gT_respT _ hxy)) emd emb
    (li_abs_m hd0 h0 h3).2.1 (li_abs_m hd0 h0 h3).2.2 ha hb
  have fin := li_InB_congr eI near
  refine li_InB_mono (a := _) (b := _) (r := _) ?_ ?_ ?_ fin
  · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring
  · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring
  · refine Q.add_le_add (Q.le_of_eqv ?_) (li_q4m hK (R.ofQ_le_reflect (R.le_trans (R.pw_nonneg (R.ofQ_le hb0) k)
      (li_pw_le (R.ofQ_le hb0) (R.le_refl _) k)))
      (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hd0 hd0) hd0) hd0) hd0)
      (add_nonneg (invSucc_nonneg 4) (invSucc_nonneg 4)))
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Q.abs,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natAbs_zero, Int.natCast_mul]; iring

/-! ## The same with integer powers (fast in the kernel) -/

/-- `(n/4096)ᵖ` with one integer power. -/
def liPz (n p : Nat) : Q := ⟨((n ^ p : Nat) : Int), 4096 ^ p, Nat.pow_pos (by decide)⟩

theorem li_pq_z (n : Nat) : ∀ p, Q.Eqv (liPq ⟨(n : Int), 4096, by decide⟩ p) (liPz n p)
  | 0 => by
    show (1 : Int) * ((4096 ^ 0 : Nat) : Int) = ((n ^ 0 : Nat) : Int) * ((1 : Nat) : Int)
    simp only [Nat.pow_zero]; rfl
  | p + 1 => by
    refine Q.eqv_trans (Q.mul_respects (li_pq_z n p) (Q.eqv_refl _)) ?_
    unfold Q.Eqv liPz; simp only [mul_num, mul_den, Nat.pow_succ, Int.natCast_mul]

theorem li_pq_resp {a b : Q} (h : Q.Eqv a b) : ∀ p, Q.Eqv (liPq a p) (liPq b p)
  | 0 => Q.eqv_refl _
  | p + 1 => Q.mul_respects (li_pq_resp h p) h

/-- `D_t` with integer powers. -/
abbrev liDz (p : LP) (t : Nat) : Q := invSucc t * liPz p.2.1 (t + 1) + -(invSucc t * liPz p.1 (t + 1))

theorem li_dq_z {p : LP} (hlt : p.1 < p.2.1) (t : Nat) : Q.Eqv (liDq t (lpM p) (lpD p)) (liDz p t) :=
  Q.add_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans (li_pq_resp (lp_md p hlt).2 (t + 1)) (li_pq_z _ _)))
    (Q.neg_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans (li_pq_resp (lp_md p hlt).1 (t + 1)) (li_pq_z _ _))))

/-- `J_{k,i}` with integer powers. -/
def liJz (p : LP) (k : Nat) : Nat → Q
  | 0 => liDz p k
  | 1 => -(lpM p * liDz p k) + liDz p (k + 1)
  | 2 => lpM p * lpM p * liDz p k + -(mq 2 * lpM p * liDz p (k + 1)) + liDz p (k + 1 + 1)
  | _ => -(lpM p * lpM p * lpM p * liDz p k) + mq 3 * lpM p * lpM p * liDz p (k + 1) +
      -(mq 3 * lpM p * liDz p (k + 1 + 1)) + liDz p (k + 1 + 1 + 1)

theorem li_J_z {p : LP} (hlt : p.1 < p.2.1) (k : Nat) :
    Q.Eqv (liJ k (lpM p) (lpD p) 0) (liJz p k 0) ∧ Q.Eqv (liJ k (lpM p) (lpD p) 1) (liJz p k 1) ∧
      Q.Eqv (liJ k (lpM p) (lpD p) 2) (liJz p k 2) ∧ Q.Eqv (liJ k (lpM p) (lpD p) 3) (liJz p k 3) := by
  have d := li_dq_z hlt
  have r := Q.eqv_refl (lpM p)
  refine ⟨d k, Q.add_respects (Q.neg_respects (Q.mul_respects r (d k))) (d (k + 1)), ?_, ?_⟩
  · exact Q.add_respects (Q.add_respects (Q.mul_respects (Q.eqv_refl _) (d k)) (Q.neg_respects
      (Q.mul_respects (Q.eqv_refl _) (d (k + 1))))) (d (k + 1 + 1))
  · exact Q.add_respects (Q.add_respects (Q.add_respects (Q.neg_respects (Q.mul_respects (Q.eqv_refl _) (d k)))
      (Q.mul_respects (Q.eqv_refl _) (d (k + 1)))) (Q.neg_respects (Q.mul_respects (Q.eqv_refl _) (d (k + 1 + 1)))))
      (d (k + 1 + 1 + 1))

abbrev liCenZ (p : LP) (k : Nat) : Q :=
  liSc (lpE p 0).1 * liJz p k 0 + liSc (lpE p 1).1 * liJz p k 1 + liSc (lpE p 2).1 * liJz p k 2 + liSc (lpE p 3).1 * liJz p k 3
abbrev liRadZ (p : LP) (k : Nat) : Q :=
  liSc (lpE p 0).2 * Q.abs (liJz p k 0) + liSc (lpE p 1).2 * Q.abs (liJz p k 1) +
    liSc (lpE p 2).2 * Q.abs (liJz p k 2) + liSc (lpE p 3).2 * Q.abs (liJz p k 3) +
    liSc (lpK p) * liPz p.2.1 k * (lpD p * lpD p * lpD p * lpD p * lpD p) * (invSucc 4 + invSucc 4)

/-- **`Cx.li_piece_ball` with integer powers.** -/
theorem li_piece_ballZ {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) {p : LP} (h : liPieceOK v0 p = true)
    (ha : Q.Le (Q.abs (lpA p)) (mq 3)) (hb : Q.Le (Q.abs (lpB p)) (mq 3)) (k : Nat) :
    InB (intI (fun x => ofR (R.pw x k) * gT (ofR (R.ofQ v0)) x) (li_uci_kgT (R.ofQ_le hv1) k) ha hb)
      (liCenZ p k) 0 (liRadZ p k) := by
  have hlt : p.1 < p.2.1 := by
    have h' := h; unfold liPieceOK at h'; simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1.1.1.1.1.1.1.1.1.1
  obtain ⟨j0, j1, j2, j3⟩ := li_J_z hlt k
  have hb0 := li_pq_z p.2.1 k
  refine li_InB_mono ?_ (Q.eqv_refl _) (Q.le_of_eqv ?_) (li_piece_ball hv0 hv1 h ha hb k)
  · exact Q.add_respects (Q.add_respects (Q.add_respects (Q.mul_respects (Q.eqv_refl _) j0)
      (Q.mul_respects (Q.eqv_refl _) j1)) (Q.mul_respects (Q.eqv_refl _) j2)) (Q.mul_respects (Q.eqv_refl _) j3)
  · refine Q.add_respects (Q.add_respects (Q.add_respects (Q.add_respects
      (Q.mul_respects (Q.eqv_refl _) (Q.abs_respects j0)) (Q.mul_respects (Q.eqv_refl _) (Q.abs_respects j1)))
      (Q.mul_respects (Q.eqv_refl _) (Q.abs_respects j2))) (Q.mul_respects (Q.eqv_refl _) (Q.abs_respects j3)))
      (Q.mul_respects (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans (li_pq_resp (lp_md p hlt).2 k) hb0))
        (Q.eqv_refl _)) (Q.eqv_refl _))

/-! ## Normalised rationals (the kernel's Q-arithmetic does not reduce fractions) -/

theorem li_gcd_pos (q : Q) : 0 < Nat.gcd q.num.natAbs q.den := Nat.gcd_pos_of_pos_right _ q.den_pos

/-- **`q` in lowest terms.** -/
def liN (q : Q) : Q :=
  ⟨q.num / (Nat.gcd q.num.natAbs q.den : Int), q.den / Nat.gcd q.num.natAbs q.den,
    Nat.div_pos (Nat.le_of_dvd q.den_pos (Nat.gcd_dvd_right _ _)) (li_gcd_pos q)⟩

theorem liN_eqv (q : Q) : Q.Eqv (liN q) q := by
  obtain ⟨n', hn⟩ : (Nat.gcd q.num.natAbs q.den : Int) ∣ q.num :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨d', hd⟩ : Nat.gcd q.num.natAbs q.den ∣ q.den := Nat.gcd_dvd_right _ _
  have hg := li_gcd_pos q
  unfold Q.Eqv liN
  show q.num / (Nat.gcd q.num.natAbs q.den : Int) * (q.den : Int) =
    q.num * ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int)
  generalize Nat.gcd q.num.natAbs q.den = g at hn hd hg
  have e1 : q.num / (g : Int) = n' := by
    rw [hn]; exact Int.mul_ediv_cancel_left n' (by exact_mod_cast Nat.pos_iff_ne_zero.mp hg)
  have e2 : q.den / g = d' := by rw [hd]; exact Nat.mul_div_cancel_left d' hg
  rw [e1, e2, hn, hd]; push_cast; iring

abbrev liDn (p : LP) (t : Nat) : Q := liN (liDz p t)

/-- `J_{k,i}` normalised. -/
def liJn (p : LP) (k : Nat) : Nat → Q
  | 0 => liDn p k
  | 1 => liN (-(lpM p * liDn p k) + liDn p (k + 1))
  | 2 => liN (lpM p * lpM p * liDn p k + -(mq 2 * lpM p * liDn p (k + 1)) + liDn p (k + 1 + 1))
  | _ => liN (-(lpM p * lpM p * lpM p * liDn p k) + mq 3 * lpM p * lpM p * liDn p (k + 1) +
      -(mq 3 * lpM p * liDn p (k + 1 + 1)) + liDn p (k + 1 + 1 + 1))

theorem li_J_n (p : LP) (k : Nat) :
    Q.Eqv (liJz p k 0) (liJn p k 0) ∧ Q.Eqv (liJz p k 1) (liJn p k 1) ∧
      Q.Eqv (liJz p k 2) (liJn p k 2) ∧ Q.Eqv (liJz p k 3) (liJn p k 3) := by
  have d : ∀ t, Q.Eqv (liDz p t) (liDn p t) := fun t => Q.eqv_symm (liN_eqv _)
  have r := Q.eqv_refl (lpM p)
  refine ⟨d k, Q.eqv_trans (Q.add_respects (Q.neg_respects (Q.mul_respects r (d k))) (d (k + 1)))
    (Q.eqv_symm (liN_eqv _)), ?_, ?_⟩
  · exact Q.eqv_trans (Q.add_respects (Q.add_respects (Q.mul_respects (Q.eqv_refl _) (d k)) (Q.neg_respects
      (Q.mul_respects (Q.eqv_refl _) (d (k + 1))))) (d (k + 1 + 1))) (Q.eqv_symm (liN_eqv _))
  · exact Q.eqv_trans (Q.add_respects (Q.add_respects (Q.add_respects (Q.neg_respects (Q.mul_respects (Q.eqv_refl _) (d k)))
      (Q.mul_respects (Q.eqv_refl _) (d (k + 1)))) (Q.neg_respects (Q.mul_respects (Q.eqv_refl _) (d (k + 1 + 1)))))
      (d (k + 1 + 1 + 1))) (Q.eqv_symm (liN_eqv _))

abbrev liCenN (p : LP) (k : Nat) : Q :=
  liN (liN (liN (liSc (lpE p 0).1 * liJn p k 0 + liSc (lpE p 1).1 * liJn p k 1) + liSc (lpE p 2).1 * liJn p k 2) +
    liSc (lpE p 3).1 * liJn p k 3)
abbrev liRadN (p : LP) (k : Nat) : Q :=
  liN (liN (liN (liN (liSc (lpE p 0).2 * Q.abs (liJn p k 0) + liSc (lpE p 1).2 * Q.abs (liJn p k 1)) +
    liSc (lpE p 2).2 * Q.abs (liJn p k 2)) + liSc (lpE p 3).2 * Q.abs (liJn p k 3)) +
    liN (liSc (lpK p) * liPz p.2.1 k * (lpD p * lpD p * lpD p * lpD p * lpD p) * (invSucc 4 + invSucc 4)))

/-- **`Cx.li_piece_ball` with normalised rationals.** -/
theorem li_piece_ballN {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) {p : LP} (h : liPieceOK v0 p = true)
    (ha : Q.Le (Q.abs (lpA p)) (mq 3)) (hb : Q.Le (Q.abs (lpB p)) (mq 3)) (k : Nat) :
    InB (intI (fun x => ofR (R.pw x k) * gT (ofR (R.ofQ v0)) x) (li_uci_kgT (R.ofQ_le hv1) k) ha hb)
      (liCenN p k) 0 (liRadN p k) := by
  obtain ⟨j0, j1, j2, j3⟩ := li_J_n p k
  have n := fun q => Q.eqv_symm (liN_eqv q)
  refine li_InB_mono ?_ (Q.eqv_refl _) (Q.le_of_eqv ?_) (li_piece_ballZ hv0 hv1 h ha hb k)
  · exact Q.eqv_trans (Q.add_respects (Q.eqv_trans (Q.add_respects (Q.eqv_trans (Q.add_respects
      (Q.mul_respects (Q.eqv_refl _) j0) (Q.mul_respects (Q.eqv_refl _) j1)) (n _))
      (Q.mul_respects (Q.eqv_refl _) j2)) (n _)) (Q.mul_respects (Q.eqv_refl _) j3)) (n _)
  · exact Q.eqv_trans (Q.add_respects (Q.eqv_trans (Q.add_respects (Q.eqv_trans (Q.add_respects (Q.eqv_trans
      (Q.add_respects (Q.mul_respects (Q.eqv_refl _) (Q.abs_respects j0)) (Q.mul_respects (Q.eqv_refl _)
        (Q.abs_respects j1))) (n _)) (Q.mul_respects (Q.eqv_refl _) (Q.abs_respects j2))) (n _))
      (Q.mul_respects (Q.eqv_refl _) (Q.abs_respects j3))) (n _)) (n _)) (n _)

end Cx

end TDLean.Constructive
