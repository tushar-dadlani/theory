/-
  TDLean.PureReal.CXiEval -- **H115: a certified evaluator for the theta terms at rationals, with no axioms at all**
  (the parts of `TDLean.Constructive.CxXiEval` the RH chain uses): for `0 ≤ m ≤ 3`, enclosures of `e^{m/4}`, `e^m`,
  `e^{−π(c+1)²e^m}`, `cos(15m/2)`, hence a lower bound for `Re Φ_c(m)` (`C.Re_lo`) and an upper bound for `|Φ_c(m)|`
  (`C.F_bd`), all as rationals computed by the kernel; every side condition is a computed Boolean (`C.ptOK`).

  Guards: `TDLean/Audit/PureRealWave155.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaQuad

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `a && b = true` splits (the core `Bool.and_eq_true` carries `propext`). -/
theorem xe_band {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨rfl, rfl⟩

/-- The working precision `2^{−80}`. -/
abbrev PRC : Nat := 80
/-- The `π` brackets of width `2·10⁻¹⁸`. -/
abbrev piL : Q := qpiL2 + qpiL2
abbrev piU : Q := qpiU2 + qpiU2

/-- A bound `⌈|x|⌉ + 2` computed from the fraction (the tower's `R.bound (R.ofQ x)` is `|num| + 2`, far too large for
a rounded `x` with denominator `2^80`); it is only used through the computed check `|x| ≤ qcl x`. -/
abbrev qcl (x : Q) : Nat := (Z.natAbs x.num + Z.natAbs x.den - 1) / Z.natAbs x.den + 2

/-- **`e^x ≥ Σlo − M^K/K!`** for any `M ≥ |x|`. -/
theorem exp_lo_stepM {x : Q} (hx : Q.Le 0 x) (P : Nat) {M K : Nat} (hM : Q.Le (Q.abs x) (qn M)) (hK : 2 * M ≤ K) :
    R.Le (R.ofQ ((stepLo P x K).2 + -(tm (qn M) K))) (R.exp (R.ofQ x)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (stepLo_spec P hx K).2.2 (Q.le_refl _))) (R.ge_of_encl (R.exp_encl hM hK))

/-- **`e^x ≤ Σhi + M^K/K!`** for any `M ≥ |x|`. -/
theorem exp_hi_stepM {x : Q} (hx : Q.Le 0 x) (P : Nat) {M K : Nat} (hM : Q.Le (Q.abs x) (qn M)) (hK : 2 * M ≤ K) :
    R.Le (R.exp (R.ofQ x)) (R.ofQ ((stepHi P x K).2 + tm (qn M) K)) :=
  R.le_trans (R.le_of_encl (R.exp_encl hM hK)) (R.ofQ_le (Q.add_le_add (stepHi_spec P hx K).2 (Q.le_refl _)))

/-- Enclosure of `e^x`, `x ≥ 0`. -/
abbrev expLo (x : Q) (K : Nat) : Q := rdn PRC ((stepLo PRC x K).2 + -(tm (qn (qcl x)) K))
abbrev expHi (x : Q) (K : Nat) : Q := rup PRC ((stepHi PRC x K).2 + tm (qn (qcl x)) K)
/-- Its side condition. -/
def expOK (x : Q) (K : Nat) : Bool :=
  decide (Q.Le 0 x) && decide (Q.Le (Q.abs x) (qn (qcl x))) && decide (2 * qcl x ≤ K)

theorem expEnc_spec {x : Q} {K : Nat} (h : expOK x K = true) :
    R.Le (R.ofQ (expLo x K)) (R.exp (R.ofQ x)) ∧ R.Le (R.exp (R.ofQ x)) (R.ofQ (expHi x K)) := by
  have h' := xe_band h
  have h'' := xe_band h'.1
  have h1 : Q.Le 0 x := of_decide_eq_true h''.1
  have hM : Q.Le (Q.abs x) (qn (qcl x)) := of_decide_eq_true h''.2
  have h2 : 2 * qcl x ≤ K := of_decide_eq_true h'.2
  exact ⟨R.le_trans (R.ofQ_le (rdn_le PRC _)) (exp_lo_stepM h1 PRC hM h2),
    R.le_trans (exp_hi_stepM h1 PRC hM h2) (R.ofQ_le (rup_ge PRC _))⟩

/-- Series length for `e^y`. -/
abbrev kE (y : Q) : Nat := 2 * qcl y + 30

/-- `1/h` for `h > 0` (else `0`). -/
def qinvS (h : Q) : Q := if hp : Z.Lt 0 h.num then ⟨h.den, h.num, hp⟩ else 0

/-- Lower bound of `e^{−y}`: `0` beyond `y > 40`. -/
def negLo (y : Q) : Q := if Q.Le y (qn 40) then rdn PRC (qinvS (expHi y (kE y))) else 0
/-- Upper bound of `e^{−y}`: `U40` beyond `y ≥ 40`. -/
def negHi (y : Q) : Q := if Q.Le y (qn 40) then rup PRC (qinvS (expLo y (kE y))) else U40

/-- Side conditions of `negLo`. -/
def negLoOK (y : Q) : Bool :=
  if Q.Le y (qn 40) then expOK y (kE y) && decide (Q.Le (negLo y * expHi y (kE y)) 1) && decide (Q.Le 0 (negLo y)) else true
/-- Side conditions of `negHi`. -/
def negHiOK (y : Q) : Bool :=
  if Q.Le y (qn 40) then expOK y (kE y) && decide (Q.Le 1 (negHi y * expLo y (kE y))) && decide (Q.Le 0 (negHi y))
  else decide (Q.Le (qn 40) y)

theorem negLo_spec {y : Q} (h : negLoOK y = true) : R.Le (R.ofQ (negLo y)) (R.exp (-R.ofQ y)) :=
  if hy : Q.Le y (qn 40) then by
    unfold negLoOK at h; rw [if_pos hy] at h
    have ha := xe_band h
    have hb := xe_band ha.1
    exact exp_neg_lo (expEnc_spec hb.1).2 (of_decide_eq_true hb.2) (of_decide_eq_true ha.2)
  else by
    have e : negLo y = 0 := by unfold negLo; rw [if_neg hy]
    rw [e]; exact R.exp_nonneg _

theorem negHi_spec {y : Q} (h : negHiOK y = true) : R.Le (R.exp (-R.ofQ y)) (R.ofQ (negHi y)) :=
  if hy : Q.Le y (qn 40) then by
    unfold negHiOK at h; rw [if_pos hy] at h
    have ha := xe_band h
    have hb := xe_band ha.1
    exact exp_neg_hi (expEnc_spec hb.1).1 (of_decide_eq_true hb.2) (of_decide_eq_true ha.2)
  else by
    unfold negHiOK at h; rw [if_neg hy] at h
    have h' : Q.Le (qn 40) y := of_decide_eq_true h
    have e : negHi y = U40 := by unfold negHi; rw [if_neg hy]
    rw [e]
    exact R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le h'))) exp_m40_le

/-! ## The per-point quantities -/

abbrev ze4L (m : Q) : Q := expLo (m * invSucc 3) 30
abbrev ze4H (m : Q) : Q := expHi (m * invSucc 3) 30
abbrev zeL (m : Q) : Q := expLo m 40
abbrev zeH (m : Q) : Q := expHi m 40
/-- `π(c+1)²` brackets. -/
abbrev zCL (c : Nat) : Q := qn ((c + 1) * (c + 1)) * piL
abbrev zCU (c : Nat) : Q := qn ((c + 1) * (c + 1)) * piU
abbrev zyL (c : Nat) (m : Q) : Q := rdn PRC (zCL c * zeL m)
abbrev zyU (c : Nat) (m : Q) : Q := rup PRC (zCU c * zeH m)
/-- `e^{m/4 − Ce^m}` brackets. -/
abbrev zPL (c : Nat) (m : Q) : Q := rdn PRC (ze4L m * negLo (zyU c m))
abbrev zPU (c : Nat) (m : Q) : Q := rup PRC (ze4H m * negHi (zyL c m))
/-- The cosine argument `15m/2` and its brackets. -/
abbrev zcA (m : Q) : Q := qn 15 * invSucc 1 * m
abbrev zcL (m : Q) : Q := (cpStep PRC (zcA m) 100).2.1 + -(tm (qn 23) 100)
abbrev zcH (m : Q) : Q := (cpStep PRC (zcA m) 100).2.2 + tm (qn 23) 100
/-- **Lower bound of `Re Φ_c(m)`.** -/
def zReLo (c : Nat) (m : Q) : Q := if Q.Le 0 (zcL m) then zPL c m * zcL m else zPU c m * zcL m

/-- **All side conditions at `m`.** -/
def ptOK (m : Q) : Bool :=
  decide (Q.Le 0 m) && expOK (m * invSucc 3) 30 && expOK m 40 && negLoOK (zyU 0 m) && negHiOK (zyL 0 m) &&
    negLoOK (zyU 1 m) && negHiOK (zyL 1 m) && decide (Q.Le 0 (zeL m)) && decide (Q.Le 0 (ze4L m)) &&
    decide (Q.Le (Q.abs (zcA m)) (qn 23)) && decide (Q.Le 0 (negLo (zyU 0 m))) && decide (Q.Le 0 (negLo (zyU 1 m)))

theorem ptOK_parts {m : Q} (h : ptOK m = true) :
    Q.Le 0 m ∧ expOK (m * invSucc 3) 30 = true ∧ expOK m 40 = true ∧ negLoOK (zyU 0 m) = true ∧
      negHiOK (zyL 0 m) = true ∧ negLoOK (zyU 1 m) = true ∧ negHiOK (zyL 1 m) = true ∧ Q.Le 0 (zeL m) ∧
      Q.Le 0 (ze4L m) ∧ Q.Le (Q.abs (zcA m)) (qn 23) ∧ Q.Le 0 (negLo (zyU 0 m)) ∧ Q.Le 0 (negLo (zyU 1 m)) := by
  unfold ptOK at h
  have a12 := xe_band h
  have a11 := xe_band a12.1
  have a10 := xe_band a11.1
  have a9 := xe_band a10.1
  have a8 := xe_band a9.1
  have a7 := xe_band a8.1
  have a6 := xe_band a7.1
  have a5 := xe_band a6.1
  have a4 := xe_band a5.1
  have a3 := xe_band a4.1
  have a2 := xe_band a3.1
  exact ⟨of_decide_eq_true a2.1, a2.2, a3.2, a4.2, a5.2, a6.2, a7.2, of_decide_eq_true a8.2, of_decide_eq_true a9.2,
    of_decide_eq_true a10.2, of_decide_eq_true a11.2, of_decide_eq_true a12.2⟩

/-! ## The specifications -/

theorem prod_lo {a b : R} {qa qb : Q} (ha : R.Le (R.ofQ qa) a) (hb : R.Le (R.ofQ qb) b) (ha0 : Q.Le 0 qa) (hb0 : Q.Le 0 qb) :
    R.Le (R.ofQ (qa * qb)) (a * b) := lowmul ha hb ha0 hb0

theorem prod_hi {a b : R} {qa qb : Q} (ha : R.Le a (R.ofQ qa)) (hb : R.Le b (R.ofQ qb)) (ha0 : R.Le (R.ofQ 0) a)
    (hb0 : R.Le (R.ofQ 0) b) : R.Le (a * b) (R.ofQ (qa * qb)) :=
  R.le_trans (R.mul_le_mul_right_r ha hb0) (R.le_trans (R.mul_le_mul_left (R.le_trans ha0 ha) hb)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const qa) (.const qb)) (e2 := .const (qa * qb)) fun _ => Q.eqv_refl' _)))

theorem piL_nonneg : Q.Le 0 piL := by decide

/-- **`π(c+1)² ∈ [CL, CU]`.** -/
theorem C_bounds (c : Nat) : R.Le (R.ofQ (zCL c)) (R.exp (R.Lm c)) ∧ R.Le (R.exp (R.Lm c)) (R.ofQ (zCU c)) := by
  have e := R.exp_Lm c
  have hm : R.Eqv (R.ofQ (qn (c + 1)) * R.ofQ (qn (c + 1))) (R.ofQ (qn ((c + 1) * (c + 1)))) :=
    RE.eqv [] (e1 := .mul (.const (qn (c + 1))) (.const (qn (c + 1)))) (e2 := .const (qn ((c + 1) * (c + 1))))
      fun _ => show Q.Eqv (qn (c + 1) * qn (c + 1)) (qn ((c + 1) * (c + 1))) by pring
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (qn ((c + 1) * (c + 1)))) := R.ofQ_le (Q.ofNat_nonneg _)
  constructor
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn ((c + 1) * (c + 1)) * piL))
      (e2 := .mul (.const piL) (.const (qn ((c + 1) * (c + 1))))) fun _ => Q.mul_comm _ _))
      (R.le_trans (R.mul_le_mul_right_r pi_ge_cert2 hM0) (R.le_of_eqv (R.eqv_symm
        (R.eqv_trans e (R.mul_respects (R.eqv_refl _) hm)))))
  · refine R.le_trans (R.le_of_eqv (R.eqv_trans e (R.mul_respects (R.eqv_refl _) hm)))
      (R.le_trans (R.mul_le_mul_right_r pi_le_cert2 hM0) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const piU) (.const (qn ((c + 1) * (c + 1))))) (e2 := .const (qn ((c + 1) * (c + 1)) * piU))
        fun _ => Q.mul_comm _ _)))

/-- **`C e^m ∈ [yL, yU]`.** -/
theorem y_bounds {m : Q} (h : ptOK m = true) (c : Nat) :
    R.Le (R.ofQ (zyL c m)) (R.exp (R.Lm c) * R.exp (R.ofQ m)) ∧
      R.Le (R.exp (R.Lm c) * R.exp (R.ofQ m)) (R.ofQ (zyU c m)) := by
  obtain ⟨_, _, h3, _, _, _, _, h8, _⟩ := ptOK_parts h
  obtain ⟨c1, c2⟩ := C_bounds c
  obtain ⟨e1, e2⟩ := expEnc_spec h3
  have hCL0 : Q.Le 0 (zCL c) := Q.mul_nonneg (Q.ofNat_nonneg _) piL_nonneg
  exact ⟨R.le_trans (R.ofQ_le (rdn_le PRC _)) (prod_lo c1 e1 hCL0 h8),
    R.le_trans (prod_hi c2 e2 (R.le_trans (R.ofQ_le hCL0) c1) (R.exp_nonneg _)) (R.ofQ_le (rup_ge PRC _))⟩

theorem re15_alg (a : Q) : Q.Eqv (invSucc 3 * a + -(invSucc 1 * qn 15 * 0)) (invSucc 3 * a) := by pring

theorem im15_alg (a : Q) : Q.Eqv (invSucc 3 * 0 + invSucc 1 * qn 15 * a + -0) (qn 15 * invSucc 1 * a) := by pring

theorem re_th15 (Cc x : R) :
    R.Eqv (v15 * ofR x + -ofR (Cc * R.exp x)).re (R.ofQ (invSucc 3) * x + -(Cc * R.exp x)) := by
  show R.Eqv (R.ofQ (invSucc 3) * x + -((R.ofQ (invSucc 1) * R.ofQ (qn 15)) * R.ofQ 0) + -(Cc * R.exp x)) _
  exact R.add_respects (RE.eqv [x] (e1 := .add (.mul (.const (invSucc 3)) (.var 0))
    (.neg (.mul (.mul (.const (invSucc 1)) (.const (qn 15))) (.const 0)))) (e2 := .mul (.const (invSucc 3)) (.var 0))
    fun v => re15_alg (v 0)) (R.eqv_refl _)

theorem im_th15 (Cc x : R) :
    R.Eqv (v15 * ofR x + -ofR (Cc * R.exp x)).im (R.ofQ (qn 15 * invSucc 1) * x) := by
  show R.Eqv (R.ofQ (invSucc 3) * R.ofQ 0 + (R.ofQ (invSucc 1) * R.ofQ (qn 15)) * x + -(R.ofQ 0)) _
  exact RE.eqv [x] (e1 := .add (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.mul (.const (invSucc 1))
    (.const (qn 15))) (.var 0))) (.neg (.const 0))) (e2 := .mul (.const (qn 15 * invSucc 1)) (.var 0))
    fun v => im15_alg (v 0)

/-- **`e^{Re z} ∈ [PL, PU]`** at `x = m`. -/
theorem P_bounds {m : Q} (h : ptOK m = true) {c : Nat} (hlo : negLoOK (zyU c m) = true)
    (hhi : negHiOK (zyL c m) = true) (hn0 : Q.Le 0 (negLo (zyU c m))) :
    R.Le (R.ofQ (zPL c m)) (R.exp (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re) ∧
      R.Le (R.exp (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re) (R.ofQ (zPU c m)) := by
  obtain ⟨_, h2, _, _, _, _, _, _, h9, _⟩ := ptOK_parts h
  obtain ⟨y1, y2⟩ := y_bounds h c
  obtain ⟨f1, f2⟩ := expEnc_spec h2
  have e4 : R.Eqv (R.ofQ (invSucc 3) * R.ofQ m) (R.ofQ (m * invSucc 3)) :=
    RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const m)) (e2 := .const (m * invSucc 3)) fun _ => Q.mul_comm _ _
  have ee : R.Eqv (R.exp (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re)
      (R.exp (R.ofQ (m * invSucc 3)) * R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m)))) :=
    R.eqv_trans (R.exp_respects (R.eqv_trans (re_th15 _ _) (R.add_respects e4 (R.eqv_refl _)))) (R.exp_add _ _)
  have n1 : R.Le (R.ofQ (negLo (zyU c m))) (R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m)))) :=
    R.le_trans (negLo_spec hlo) (R.exp_mono (R.neg_le_neg y2))
  have n2 : R.Le (R.exp (-(R.exp (R.Lm c) * R.exp (R.ofQ m)))) (R.ofQ (negHi (zyL c m))) :=
    R.le_trans (R.exp_mono (R.neg_le_neg y1)) (negHi_spec hhi)
  exact ⟨R.le_trans (R.ofQ_le (rdn_le PRC _)) (R.le_of_le_of_eqv (prod_lo f1 n1 h9 hn0) (R.eqv_symm ee)),
    R.le_trans (R.le_of_eqv_of_le ee (prod_hi f2 n2 (R.exp_nonneg _) (R.exp_nonneg _))) (R.ofQ_le (rup_ge PRC _))⟩

theorem zcA_nonneg {m : Q} (h0 : Q.Le 0 m) : Q.Le 0 (zcA m) :=
  Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 15) (Q.invSucc_nonneg 1)) h0

/-- **`cos(15m/2) ∈ [cL, cH]`.** -/
theorem cos_bounds {m : Q} (h : ptOK m = true) :
    R.Le (R.ofQ (zcL m)) (R.cos (R.ofQ (zcA m))) ∧ R.Le (R.cos (R.ofQ (zcA m))) (R.ofQ (zcH m)) := by
  obtain ⟨h1, _, _, _, _, _, _, _, _, h10, _⟩ := ptOK_parts h
  exact ⟨cos_lo_step (zcA_nonneg h1) h10 PRC (by decide), cos_hi_step (zcA_nonneg h1) h10 PRC (by decide)⟩

/-- The real part of `e^z`. -/
theorem cexp_re_eqv (z : C) : R.Eqv (cexp z).re (R.exp z.re * R.cos z.im) := by
  show R.Eqv (R.exp z.re * R.cos z.im + -(R.ofQ 0 * R.sin z.im)) _
  exact RE.eqv [R.exp z.re * R.cos z.im, R.sin z.im] (e1 := .add (.var 0) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun v => show Q.Eqv (v 0 + -(0 * v 1)) (v 0) by generalize v 0 = a; generalize v 1 = b; pring

theorem reNeg_alg (y a b : Q) : Q.Eqv (a * b) (y * b + -((a + -y) * -b)) := by pring

theorem zero_sub_alg (y : Q) : Q.Eqv 0 (y + -y) := by pring

theorem sub_zero_alg (y : Q) : Q.Eqv (y + -0) y := by pring

/-- `P ≤ pu`, `cl ≤ 0` ⇒ `pu·cl ≤ P·cl`. -/
theorem neg_branch {P : R} {pu cl : Q} (p2 : R.Le P (R.ofQ pu)) (hcl' : Q.Le cl 0) :
    R.Le (R.ofQ (pu * cl)) (P * R.ofQ cl) := by
  have hd : R.Le (R.ofQ 0) ((R.ofQ pu + -P) * -R.ofQ cl) :=
    R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [P] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0)))
      fun v => zero_sub_alg (v 0))) (R.add_le_add p2 (R.le_refl _))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide)) (R.neg_le_neg (R.ofQ_le hcl')))
  refine R.le_trans (R.le_of_eqv (RE.eqv [P] (e1 := .const (pu * cl))
    (e2 := .add (.mul (.var 0) (.const cl)) (.neg (.mul (.add (.const pu) (.neg (.var 0))) (.neg (.const cl)))))
    fun v => reNeg_alg (v 0) pu cl))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hd)) (R.le_of_eqv (RE.eqv [P * R.ofQ cl]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => sub_zero_alg (v 0))))

/-- **`Re Φ_c(m) ≥ ReLo`.** -/
theorem Re_lo {m : Q} (h : ptOK m = true) {c : Nat} (hlo : negLoOK (zyU c m) = true)
    (hhi : negHiOK (zyL c m) = true) (hn0 : Q.Le 0 (negLo (zyU c m))) :
    R.Le (R.ofQ (zReLo c m)) (thPhi v15 (R.exp (R.Lm c)) (R.ofQ m)).re := by
  obtain ⟨p1, p2⟩ := P_bounds h hlo hhi hn0
  obtain ⟨k1, _⟩ := cos_bounds h
  have hc : R.Eqv (R.cos (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im) (R.cos (R.ofQ (zcA m))) :=
    R.cos_respects (R.eqv_trans (im_th15 _ _) (RE.eqv [] (e1 := .mul (.const (qn 15 * invSucc 1)) (.const m))
      (e2 := .const (zcA m)) fun _ => Q.eqv_refl' _))
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (cexp_re_eqv _))
  generalize R.exp (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).re = P at p1 p2
  have k1' := R.le_of_le_of_eqv k1 (R.eqv_symm hc)
  generalize R.cos (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))).im = co at k1'
  have hP0 : R.Le (R.ofQ 0) P :=
    R.le_trans (R.ofQ_le (rdn_nonneg PRC (Q.mul_nonneg (ptOK_parts h).2.2.2.2.2.2.2.2.1 hn0))) p1
  exact if hcl : Q.Le 0 (zcL m) then by
    have e : zReLo c m = zPL c m * zcL m := by unfold zReLo; rw [if_pos hcl]
    rw [e]
    exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (zPL c m * zcL m))
      (e2 := .mul (.const (zPL c m)) (.const (zcL m))) fun _ => Q.eqv_refl' _)) (R.mul_le_mul_right_r p1 (R.ofQ_le hcl)))
      (R.mul_le_mul_left hP0 k1')
  else by
    -- `cL < 0`: `P·cL ≥ PU·cL`
    have e : zReLo c m = zPU c m * zcL m := by unfold zReLo; rw [if_neg hcl]
    rw [e]
    have hcl' : Q.Le (zcL m) 0 := Q.le_of_lt (Q.lt_of_not_le hcl)
    have hA : R.Le (R.ofQ (zPU c m * zcL m)) (P * R.ofQ (zcL m)) := neg_branch p2 hcl'
    exact R.le_trans hA (R.mul_le_mul_left hP0 k1')

/-- **`|Φ_c(m)| ≤ 2 PU`.** -/
theorem F_bd {m : Q} (h : ptOK m = true) {c : Nat} (hlo : negLoOK (zyU c m) = true)
    (hhi : negHiOK (zyL c m) = true) (hn0 : Q.Le 0 (negLo (zyU c m))) :
    R.Le (n1 (thPhi v15 (R.exp (R.Lm c)) (R.ofQ m))) (R.ofQ (qn 2 * zPU c m)) := by
  have hn := norm_exp_le2 (v15 * ofR (R.ofQ m) + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m)))
  have hp := (P_bounds h hlo hhi hn0).2
  have h2 : R.Le (R.ofQ 0) (R.ofQ (qn 2)) := R.ofQ_le (Q.ofNat_nonneg 2)
  have hm := R.mul_le_mul_left h2 hp
  have he : R.Eqv (R.ofQ (qn 2) * R.ofQ (zPU c m)) (R.ofQ (qn 2 * zPU c m)) :=
    RE.eqv [] (e1 := .mul (.const (qn 2)) (.const (zPU c m))) (e2 := .const (qn 2 * zPU c m)) fun _ => Q.eqv_refl' _
  exact R.le_trans hn (R.le_trans hm (R.le_of_eqv he))

end C

end TDLean.PureReal
