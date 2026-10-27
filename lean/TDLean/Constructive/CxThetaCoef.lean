/-
  TDLean.Constructive.CxThetaCoef -- **W280 (part 3c): the moment sums of the certificate**.

  For a checked run of pieces and a degree `k`, the moment `Σⱼ mⱼᵏ·G(mⱼ)` of each certified value
  `G ∈ {G₀, G₁, G₂}` lies in a ball around the exact rational `Σⱼ (6j+3)ᵏ nⱼ / (2000ᵏ·10²⁰)`, computed
  from the stored integers, of radius `ε·3ᵏ·(number of pieces)` (`Cx.mom_ball`). These moments, divided
  by `k!`, are the Taylor coefficients of the midpoint sum at `w₀ + h` (W281).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThPAll

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `q^k`. -/
def qpw (q : Q) : Nat → Q
  | 0 => 1
  | k + 1 => qpw q k * q

theorem pos2000 : ∀ k, 0 < 2000 ^ k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (pos2000 k) (by decide)

/-- `(6j + 3)^k / 2000^k`. -/
def mpw (j k : Nat) : Q := ⟨(((6 * j + 3) ^ k : Nat) : Int), 2000 ^ k, pos2000 k⟩

theorem qpw_pMid (j : Nat) : ∀ k, Q.Eqv (qpw (pMid j) k) (mpw j k)
  | 0 => by unfold Q.Eqv mpw qpw; simp only [Nat.pow_zero]; decide
  | k + 1 => by
    have ih := qpw_pMid j k
    unfold Q.Eqv at ih ⊢
    unfold mpw at ih ⊢
    show (qpw (pMid j) k * pMid j).num * ((2000 ^ (k + 1) : Nat) : Int) =
      (((6 * j + 3) ^ (k + 1) : Nat) : Int) * ((qpw (pMid j) k * pMid j).den : Int)
    simp only [mul_num, mul_den, Nat.pow_succ, Int.natCast_mul] at ih ⊢
    unfold pMid
    simp only []
    push_cast at ih ⊢
    have e : (qpw (pMid j) k).num * ((2000 ^ k : Nat) : Int) =
        (((6 * j + 3) ^ k : Nat) : Int) * ((qpw (pMid j) k).den : Int) := ih
    push_cast at e
    calc (qpw (pMid j) k).num * (6 * (j : Int) + 3) * ((2000 : Int) ^ k * 2000)
        = ((qpw (pMid j) k).num * (2000 : Int) ^ k) * ((6 * (j : Int) + 3) * 2000) := by ring
      _ = ((6 * (j : Int) + 3) ^ k * ((qpw (pMid j) k).den : Int)) * ((6 * (j : Int) + 3) * 2000) := by rw [e]
      _ = (6 * (j : Int) + 3) ^ k * (6 * (j : Int) + 3) * (((qpw (pMid j) k).den : Int) * 2000) := by ring

theorem qpw_nonneg {q : Q} (h : Q.Le 0 q) : ∀ k, Q.Le 0 (qpw q k)
  | 0 => show Q.Le 0 1 by decide
  | k + 1 => Q.mul_nonneg (qpw_nonneg h k) h

theorem qpw_le {q : Q} (h0 : Q.Le 0 q) {c : Q} (hc : Q.Le q c) : ∀ k, Q.Le (qpw q k) (qpw c k)
  | 0 => Q.le_refl _
  | k + 1 => Q.mul_le_mul (qpw_nonneg h0 k) (qpw_le h0 hc k) h0 hc

theorem pMid_nonneg (j : Nat) : Q.Le 0 (pMid j) := by
  show (0 : Int) * 2000 ≤ ((6 * j + 3 : Nat) : Int) * 1
  omega

theorem pMid_le3 {j : Nat} (h : j < 1000) : Q.Le (pMid j) 3 := by
  show ((6 * j + 3 : Nat) : Int) * 1 ≤ 3 * 2000
  omega

/-- The integer moment `Σ (6j+3)^k f(p)`. -/
def momS (k : Nat) (f : PD → Int) : List PD → Int
  | [] => 0
  | p :: ps => (((6 * p.1 + 3) ^ k : Nat) : Int) * f p + momS k f ps

/-- The moment `Σ mⱼᵏ G(mⱼ)`. -/
def momC (k : Nat) (G : Q → Q → Cx) (b : Q) : List PD → Cx
  | [] => ofR (R.ofQ 0)
  | p :: ps => ofR (R.ofQ (qpw (pMid p.1) k)) * G b (pMid p.1) + momC k G b ps

/-- The stored moment as a rational. -/
def momQ (k : Nat) (s : Int) : Q := ⟨s, 2000 ^ k * sSC, Nat.mul_pos (pos2000 k) (by decide)⟩

theorem InB_congr {z : Cx} {a b r a' b' r' : Q} (h : InB z a b r) (ha : Q.Eqv a a') (hb : Q.Eqv b b')
    (hr : Q.Le r r') : InB z a' b' r' := by
  have e : Eqv (z + -cq a b) (z + -cq a' b') :=
    ⟨R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv ha)),
      R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv hb))⟩
  exact R.le_of_eqv_of_le (R.eqv_symm (norm_respects e)) (R.le_trans h (R.ofQ_le hr))

theorem qK_term (j k : Nat) (n s : Int) :
    Q.Eqv (qpw (pMid j) k * qS n + momQ k s) (momQ k ((((6 * j + 3) ^ k : Nat) : Int) * n + s)) := by
  have e := qpw_pMid j k
  unfold Q.Eqv mpw at e
  unfold Q.Eqv momQ qS
  simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul] at e ⊢
  push_cast at e ⊢
  generalize (qpw (pMid j) k).num = A at e ⊢
  generalize ((qpw (pMid j) k).den : Int) = B at e ⊢
  generalize ((6 * (j : Int) + 3) ^ k) = P at e ⊢
  generalize ((2000 : Int) ^ k) = T at e ⊢
  calc (A * n * (T * 10 ^ 20) + s * (B * 10 ^ 20)) * (T * 10 ^ 20)
      = (A * T) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by ring
    _ = (P * B) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by rw [e]
    _ = (P * n + s) * (B * 10 ^ 20 * (T * 10 ^ 20)) := by ring

theorem qK_zero (k : Nat) : Q.Eqv 0 (momQ k 0) := by
  unfold Q.Eqv momQ; simp only [show (0 : Q).num = 0 from rfl, Int.zero_mul]

/-- **The moment ball**: under a checked run, `Σ mⱼᵏ G(mⱼ)` is within `ε·3ᵏ·len` of the stored moment. -/
theorem mom_ball (G : Q → Q → Cx) {b ε : Q} (hε : Q.Le 0 ε) (fr fi : PD → Int)
    (hG : ∀ p : PD, chkP b p = true → InB (G b (pMid p.1)) (qS (fr p)) (qS (fi p)) ε) (k : Nat) :
    ∀ (ps : List PD) (a : Nat), runP b ps a = true → a + ps.length ≤ 1000 →
      InB (momC k G b ps) (momQ k (momS k fr ps)) (momQ k (momS k fi ps)) (ε * qpw 3 k * mq ps.length) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine InB_congr (ball_cq 0 0) (qK_zero k) (qK_zero k) ?_
    show Q.Le 0 (ε * qpw 3 k * mq 0)
    exact Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; ring)
  | cons p ps ih =>
    intro a h hl
    have h' : (decide (p.1 = a) && chkP b p && runP b ps (a + 1)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr⟩ := h'
    have hl' : a + 1 + ps.length ≤ 1000 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 1000 := by simp only [List.length_cons] at hl; omega
    have t := ball_mul (ball_cq (qpw (pMid p.1) k) 0) (hG p hc)
    have rest := ih (a + 1) hr hl'
    have sum := ball_add t rest
    have m0 := qpw_nonneg (pMid_nonneg p.1) k
    have m3 := qpw_le (pMid_nonneg p.1) (pMid_le3 hj) k
    refine InB_congr sum ?_ ?_ ?_
    · show Q.Eqv (qpw (pMid p.1) k * qS (fr p) + -(0 * qS (fi p)) + momQ k (momS k fr ps))
        (momQ k ((((6 * p.1 + 3) ^ k : Nat) : Int) * fr p + momS k fr ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (qpw (pMid p.1) k * qS (fr p) + -(0 * qS (fi p)))
        (qpw (pMid p.1) k * qS (fr p)) by qrc0) (Q.eqv_refl _)) (qK_term _ _ _ _)
    · show Q.Eqv (qpw (pMid p.1) k * qS (fi p) + 0 * qS (fr p) + momQ k (momS k fi ps))
        (momQ k ((((6 * p.1 + 3) ^ k : Nat) : Int) * fi p + momS k fi ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (qpw (pMid p.1) k * qS (fi p) + 0 * qS (fr p))
        (qpw (pMid p.1) k * qS (fi p)) by qrc0) (Q.eqv_refl _)) (qK_term _ _ _ _)
    · show Q.Le ((Q.abs (qpw (pMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε +
          ε * qpw 3 k * mq ps.length) (ε * qpw 3 k * mq (ps.length + 1))
      have e1 : Q.Eqv ((Q.abs (qpw (pMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε)
          (qpw (pMid p.1) k * ε) := by
        refine Q.eqv_trans ?_ (Q.mul_respects (Q.abs_of_nonneg m0) (Q.eqv_refl _))
        generalize Q.abs (qpw (pMid p.1) k) = X; generalize Q.abs (qS (fr p)) + Q.abs (qS (fi p)) = Y
        show Q.Eqv ((X + Q.abs 0) * ε + Y * 0 + 0 * ε) (X * ε)
        rw [show Q.abs 0 = 0 from rfl]
        qrc0
      refine Q.le_trans (Q.add_le_add (Q.le_of_eqv e1) (Q.le_refl _)) ?_
      refine Q.le_trans (Q.add_le_add (Q.mul_le_mul m0 m3 hε (Q.le_refl ε)) (Q.le_refl _)) (Q.le_of_eqv ?_)
      generalize qpw 3 k = c
      unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]
      push_cast
      ring

/-- **The moments of a certified run of 1000 pieces**, for `G₀, G₁, G₂`. -/
theorem mom_cert {b : Q} {ps : List PD} (h : runP b ps 0 = true) (hl : ps.length = 1000) (k : Nat) :
    InB (momC k G0 b ps) (momQ k (momS k (fun p => p.2.1.1) ps)) (momQ k (momS k (fun p => p.2.1.2) ps))
        (sE0 * qpw 3 k * mq 1000) ∧
      InB (momC k G1 b ps) (momQ k (momS k (fun p => p.2.2.1.1) ps)) (momQ k (momS k (fun p => p.2.2.1.2) ps))
        (sE1 * qpw 3 k * mq 1000) ∧
      InB (momC k G2 b ps) (momQ k (momS k (fun p => p.2.2.2.1) ps)) (momQ k (momS k (fun p => p.2.2.2.2) ps))
        (sE2 * qpw 3 k * mq 1000) := by
  have hl' : 0 + ps.length ≤ 1000 := by omega
  have r0 := mom_ball G0 (by decide) _ _ (fun p hp => (chkP_spec hp).1) k ps 0 h hl'
  have r1 := mom_ball G1 (by decide) _ _ (fun p hp => (chkP_spec hp).2.1) k ps 0 h hl'
  have r2 := mom_ball G2 (by decide) _ _ (fun p hp => (chkP_spec hp).2.2) k ps 0 h hl'
  rw [hl] at r0 r1 r2
  exact ⟨r0, r1, r2⟩

/-- The certified moments at the centre `1/4 + 15i/8`. -/
theorem mom_cert0 (k : Nat) :
    InB (momC k G0 bC0 datP0) (momQ k (momS k (fun p => p.2.1.1) datP0)) (momQ k (momS k (fun p => p.2.1.2) datP0))
        (sE0 * qpw 3 k * mq 1000) ∧
      InB (momC k G1 bC0 datP0) (momQ k (momS k (fun p => p.2.2.1.1) datP0)) (momQ k (momS k (fun p => p.2.2.1.2) datP0))
        (sE1 * qpw 3 k * mq 1000) ∧
      InB (momC k G2 bC0 datP0) (momQ k (momS k (fun p => p.2.2.2.1) datP0)) (momQ k (momS k (fun p => p.2.2.2.2) datP0))
        (sE2 * qpw 3 k * mq 1000) :=
  mom_cert datP0_ok datP0_len k
/-- The certified moments at the centre `1/4 + 45i/8`. -/
theorem mom_cert1 (k : Nat) :
    InB (momC k G0 bC1 datP1) (momQ k (momS k (fun p => p.2.1.1) datP1)) (momQ k (momS k (fun p => p.2.1.2) datP1))
        (sE0 * qpw 3 k * mq 1000) ∧
      InB (momC k G1 bC1 datP1) (momQ k (momS k (fun p => p.2.2.1.1) datP1)) (momQ k (momS k (fun p => p.2.2.1.2) datP1))
        (sE1 * qpw 3 k * mq 1000) ∧
      InB (momC k G2 bC1 datP1) (momQ k (momS k (fun p => p.2.2.2.1) datP1)) (momQ k (momS k (fun p => p.2.2.2.2) datP1))
        (sE2 * qpw 3 k * mq 1000) :=
  mom_cert datP1_ok datP1_len k

/-- The certified moments at the centre `1/4 + 75i/8` (W564). -/
theorem mom_cert2 (k : Nat) :
    InB (momC k G0 bC2 datP2) (momQ k (momS k (fun p => p.2.1.1) datP2)) (momQ k (momS k (fun p => p.2.1.2) datP2))
        (sE0 * qpw 3 k * mq 1000) ∧
      InB (momC k G1 bC2 datP2) (momQ k (momS k (fun p => p.2.2.1.1) datP2)) (momQ k (momS k (fun p => p.2.2.1.2) datP2))
        (sE1 * qpw 3 k * mq 1000) ∧
      InB (momC k G2 bC2 datP2) (momQ k (momS k (fun p => p.2.2.2.1) datP2)) (momQ k (momS k (fun p => p.2.2.2.2) datP2))
        (sE2 * qpw 3 k * mq 1000) :=
  mom_cert datP2_ok datP2_len k

end Cx

end TDLean.Constructive
