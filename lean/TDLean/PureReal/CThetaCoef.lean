/-
  TDLean.PureReal.CThetaCoef -- **H123: the moment sums of the theta certificate, with no axioms at all** (the parts
  of `TDLean.Constructive.CxThetaCoef` the RH chain uses): for a checked run of pieces and a degree `k`, the moment
  `Σⱼ mⱼᵏ·G(mⱼ)` of each certified value `G ∈ {G₀, G₁, G₂}` lies in a ball around the exact rational
  `Σⱼ (6j+3)ᵏ nⱼ / (4000ᵏ·10²⁰)` of radius `ε·3ᵏ·(number of pieces)` (**`C.mom_ball`**, `C.mom_cert`).
  Changed from the original: `q^k` is the tower's `qpw` (same definition); `qpw_nonneg` is `C.qpw_nn` (name clash);
  `pMid_le3` states `pMid j ≤ qn 3`; numerators are `Z`.

  Guards: `TDLean/Audit/PureRealWave163.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaRun

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem pos4000 (k : Nat) : Z.Lt 0 (Z.ofNat (4000 ^ k)) := one_le_pow' (show 1 ≤ 4000 by decide) k

/-- `(6j + 3)^k / 4000^k`. -/
def mpw (j k : Nat) : Q := ⟨Z.ofNat ((6 * j + 3) ^ k), Z.ofNat (4000 ^ k), pos4000 k⟩

theorem frac_step (P T c d : Nat) (hT : Z.Lt 0 (Z.ofNat T)) (hT' : Z.Lt 0 (Z.ofNat (T * (d + 1)))) :
    Q.Eqv ((⟨Z.ofNat P, Z.ofNat T, hT⟩ : Q) * Q.frac (Z.ofNat c) d) ⟨Z.ofNat (P * c), Z.ofNat (T * (d + 1)), hT'⟩ := by
  unfold Q.frac; pring

theorem qpw_pMid (j : Nat) : ∀ k, Q.Eqv (qpw (pMid j) k) (mpw j k)
  | 0 => show Q.Eqv 1 ⟨Z.ofNat 1, Z.ofNat 1, pos4000 0⟩ by decide
  | k + 1 => Q.eqv_trans' (Q.mul_respects (qpw_pMid j k) (Q.eqv_refl' (pMid j)))
      (frac_step ((6 * j + 3) ^ k) (4000 ^ k) (6 * j + 3) 3999 (pos4000 k) (pos4000 (k + 1)))

theorem qpw_nn {q : Q} (h : Q.Le 0 q) : ∀ k, Q.Le 0 (qpw q k)
  | 0 => show Q.Le 0 1 by decide
  | k + 1 => Q.mul_nonneg (qpw_nn h k) h

theorem qpw_le {q : Q} (h0 : Q.Le 0 q) {c : Q} (hc : Q.Le q c) : ∀ k, Q.Le (qpw q k) (qpw c k)
  | 0 => Q.le_refl _
  | k + 1 => Q.mul_le_mul (qpw_nn h0 k) (qpw_le h0 hc k) h0 hc

theorem pMid_le {i j : Nat} (h : i ≤ j) : Q.Le (pMid i) (pMid j) :=
  Q.frac_le_frac (Z.ofNat_le (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 3)) 3999

theorem pMid_nonneg (j : Nat) : Q.Le 0 (pMid j) :=
  Q.le_trans (show Q.Le 0 (pMid 0) by decide) (pMid_le (Nat.zero_le j))

theorem pMid_le3 {j : Nat} (h : j < 2000) : Q.Le (pMid j) (qn 3) :=
  Q.le_trans (pMid_le (Nat.le_of_lt_succ h)) (show Q.Le (pMid 1999) (qn 3) by decide)

/-- The integer moment `Σ (6j+3)^k f(p)`. -/
def momS (k : Nat) (f : PD → Z) : List PD → Z
  | [] => 0
  | p :: ps => Z.ofNat ((6 * p.1 + 3) ^ k) * f p + momS k f ps

/-- The moment `Σ mⱼᵏ G(mⱼ)`. -/
def momC (k : Nat) (G : Q → Q → C) (b : Q) : List PD → C
  | [] => ofR (R.ofQ 0)
  | p :: ps => ofR (R.ofQ (qpw (pMid p.1) k)) * G b (pMid p.1) + momC k G b ps

theorem pos_momQ (k : Nat) : Z.Lt 0 (Z.ofNat (4000 ^ k * sSC)) :=
  Z.lt_of_lt_of_le (pos4000 k) (Z.ofNat_le (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.mul_le_mul_left _ (show 1 ≤ sSC by decide))))

/-- The stored moment as a rational. -/
def momQ (k : Nat) (s : Z) : Q := ⟨s, Z.ofNat (4000 ^ k * sSC), pos_momQ k⟩

theorem InB_congr {z : C} {a b r a' b' r' : Q} (h : InB z a b r) (ha : Q.Eqv a a') (hb : Q.Eqv b b')
    (hr : Q.Le r r') : InB z a' b' r' := by
  have e : Eqv (z + -cq a b) (z + -cq a' b') :=
    ⟨R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv ha)),
      R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv hb))⟩
  exact R.le_of_eqv_of_le (R.eqv_symm (n1_respects e)) (R.le_trans h (R.ofQ_le hr))

theorem qK_gen (P T S : Nat) (n s : Z) (hT : Z.Lt 0 (Z.ofNat T)) (hS : Z.Lt 0 (Z.ofNat S))
    (hTS : Z.Lt 0 (Z.ofNat (T * S))) :
    Q.Eqv ((⟨Z.ofNat P, Z.ofNat T, hT⟩ : Q) * ⟨n, Z.ofNat S, hS⟩ + ⟨s, Z.ofNat (T * S), hTS⟩)
      ⟨Z.ofNat P * n + s, Z.ofNat (T * S), hTS⟩ := by pring

theorem qK_term (j k : Nat) (n s : Z) :
    Q.Eqv (qpw (pMid j) k * qS n + momQ k s) (momQ k (Z.ofNat ((6 * j + 3) ^ k) * n + s)) :=
  Q.eqv_trans' (Q.add_respects (Q.mul_respects (qpw_pMid j k) (Q.eqv_refl' _)) (Q.eqv_refl' _))
    (qK_gen ((6 * j + 3) ^ k) (4000 ^ k) sSC n s (pos4000 k) (by decide) (pos_momQ k))

theorem qK_zgen (T : Nat) (h : Z.Lt 0 (Z.ofNat T)) : Q.Eqv 0 ⟨0, Z.ofNat T, h⟩ := by pring

theorem qK_zero (k : Nat) : Q.Eqv 0 (momQ k 0) := qK_zgen _ (pos_momQ k)

theorem mb_rad0 (e c : Q) : Q.Eqv 0 (e * c * qn 0) := by pring

theorem mb_rad1 (X Y e : Q) : Q.Eqv ((X + 0) * e + Y * 0 + 0 * e) (X * e) := by pring

theorem mb_rad2 (c e : Q) (L : Nat) : Q.Eqv (c * e + e * c * qn L) (e * c * qn (L + 1)) := by pring

theorem mb_re (q a b M : Q) : Q.Eqv (q * a + -(0 * b) + M) (q * a + M) := by pring

theorem mb_im (q a b M : Q) : Q.Eqv (q * a + 0 * b + M) (q * a + M) := by pring

/-- **The moment ball**: under a checked run, `Σ mⱼᵏ G(mⱼ)` is within `ε·3ᵏ·len` of the stored moment. -/
theorem mom_ball (G : Q → Q → C) {b ε : Q} (hε : Q.Le 0 ε) (fr fi : PD → Z)
    (hG : ∀ p : PD, chkP b p = true → InB (G b (pMid p.1)) (qS (fr p)) (qS (fi p)) ε) (k : Nat) :
    ∀ (ps : List PD) (a : Nat), runP b ps a = true → a + ps.length ≤ 2000 →
      InB (momC k G b ps) (momQ k (momS k fr ps)) (momQ k (momS k fi ps)) (ε * qpw (qn 3) k * qn ps.length) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    exact InB_congr (ball_cq 0 0) (qK_zero k) (qK_zero k) (Q.le_of_eqv (mb_rad0 _ _))
  | cons p ps ih =>
    intro a h hl
    have h' : (decide (p.1 = a) && chkP b p && runP b ps (a + 1)) = true := h
    have b1 := xe_band h'
    have b2 := xe_band b1.1
    have he : p.1 = a := of_decide_eq_true b2.1
    have hc := b2.2
    have hr := b1.2
    have eL : a + 1 + ps.length = a + (p :: ps).length := by rw [Nat.add_assoc, Nat.add_comm 1]; rfl
    have hl' : a + 1 + ps.length ≤ 2000 := by rw [eL]; exact hl
    have hj : p.1 < 2000 := by
      rw [he]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right a ps.length))
        (Nat.le_trans (Nat.le_of_eq (by rw [Nat.add_right_comm])) hl')
    have t := ball_mul (ball_cq (qpw (pMid p.1) k) 0) (hG p hc)
    have rest := ih (a + 1) hr hl'
    have sum := ball_add t rest
    have m0 := qpw_nn (pMid_nonneg p.1) k
    have m3 := qpw_le (pMid_nonneg p.1) (pMid_le3 hj) k
    refine InB_congr sum (Q.eqv_trans' (mb_re _ _ _ _) (qK_term _ _ _ _))
      (Q.eqv_trans' (mb_im _ _ _ _) (qK_term _ _ _ _)) ?_
    have ha0 : Q.Eqv (Q.abs 0) 0 := by decide
    have e1 : Q.Eqv ((Q.abs (qpw (pMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε)
        (qpw (pMid p.1) k * ε) :=
      Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.mul_respects (Q.add_respects (Q.eqv_refl' _) ha0) (Q.eqv_refl' _))
        (Q.eqv_refl' _)) (Q.eqv_refl' _))
        (Q.eqv_trans' (mb_rad1 _ _ _) (Q.mul_respects (Q.abs_of_nonneg m0) (Q.eqv_refl' _)))
    refine Q.le_trans (Q.add_le_add (Q.le_of_eqv e1) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.add_le_add (Q.mul_le_mul m0 m3 hε (Q.le_refl ε)) (Q.le_refl _)) (Q.le_of_eqv ?_)
    exact mb_rad2 _ _ _

/-- **The moments of a certified run of 2000 pieces**, for `G₀, G₁, G₂`. -/
theorem mom_cert {b : Q} {ps : List PD} (h : runP b ps 0 = true) (hl : ps.length = 2000) (k : Nat) :
    InB (momC k G0 b ps) (momQ k (momS k (fun p => p.2.1.1) ps)) (momQ k (momS k (fun p => p.2.1.2) ps))
        (sE0 * qpw (qn 3) k * qn 2000) ∧
      InB (momC k G1 b ps) (momQ k (momS k (fun p => p.2.2.1.1) ps)) (momQ k (momS k (fun p => p.2.2.1.2) ps))
        (sE1 * qpw (qn 3) k * qn 2000) ∧
      InB (momC k G2 b ps) (momQ k (momS k (fun p => p.2.2.2.1) ps)) (momQ k (momS k (fun p => p.2.2.2.2) ps))
        (sE2 * qpw (qn 3) k * qn 2000) := by
  have hl' : 0 + ps.length ≤ 2000 := by rw [hl]; decide
  have r0 := mom_ball G0 (by decide) _ _ (fun p hp => (chkP_spec hp).1) k ps 0 h hl'
  have r1 := mom_ball G1 (by decide) _ _ (fun p hp => (chkP_spec hp).2.1) k ps 0 h hl'
  have r2 := mom_ball G2 (by decide) _ _ (fun p hp => (chkP_spec hp).2.2) k ps 0 h hl'
  rw [hl] at r0 r1 r2
  exact ⟨r0, r1, r2⟩

end C

end TDLean.PureReal
