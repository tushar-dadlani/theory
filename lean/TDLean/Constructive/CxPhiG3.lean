/-
  TDLean.Constructive.CxPhiG3 -- **W964: the interval checker of generation 3** (move 11).

  For the explicit weight `Cx.pzR` (W963: the weight of W939 plus oscillatory pairs `Cx.WbY`), a rational lower bound
  on intervals, organised as the block checker of W952 (`Cx.pyChkI`) with three changes:
  * **Oscillatory pairs.** The pair coefficients `A_Y = Σ cβ(w₁+w₂)` and `B_Y = Σ c(4ω²w₁w₂ − w₁ − w₂)` are enclosed
    from enclosures of `(u ∓ ω)²` on `[x₀, x₁]` (`Cx.pzSqL`, `Cx.pzSqH`: the sign split at `u = ±ω`), added to the
    grouped coefficients `A`, `B` of W952 (`Cx.py_AB`) and multiplied once with `cos θ`, `u sin θ`
    (**`Cx.pz_core`**).
  * **Period reduction at block starts.** `θ_b = 2a·x_b` is reduced by `k_b` periods (`Cx.pzKb`), `θ_b − 2πk_b ∈
    [y₁, y₂] ⊂ [0, 7]` with `2π ∈ [tpL, tpU]`, and `cos`, `sin` are taken from the fixed short Taylor sums at `y₁`
    plus the width (`Cx.cos_near1`, `Cx.cos_add_per` of CxZSign): **`Cx.pz_blk`**. The deep Taylor sums of W952
    (depth 352–528 at 222–313 bits) are gone.
  * Near zero (`Cx.pz_zero`) and the tail (`Cx.pz_tail`: the pairs are bounded by `|c|·Σ± (β + u ∓ ω)/((u∓ω)² + β²)`,
    monotone for `u ≥ T ≥ ω`; the rest is the tail check of W941 with a shifted margin).
  **`Cx.pz_int`**, **`Cx.pz_cov`**, **`Cx.pz_all`**: `ε ≤ pzR(u)` for all real `u`. Certificates of generation 3:
  `Cx.PzCert`, checker **`Cx.pzCertChk`**, soundness **`Cx.pz_cert_sound`** (`ε·∫|f̂|² ≤ 2 Re gWArith`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiOsc
import TDLean.Constructive.CxPhiFast

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Squares on an interval -/

/-- Lower bound of `(u − p)²` for `u ∈ [x₀, x₁]` (the sign split at `u = p`). -/
def pzSqL (x0 x1 p : Q) : Q :=
  if Q.Le p x0 then (x0 + -p) * (x0 + -p) else if Q.Le x1 p then (x1 + -p) * (x1 + -p) else 0

/-- `max(|x₀ − p|, |x₁ − p|)`. -/
def pzMx (x0 x1 p : Q) : Q := if Q.Le (Q.abs (x0 + -p)) (Q.abs (x1 + -p)) then Q.abs (x1 + -p) else Q.abs (x0 + -p)

/-- Upper bound of `(u − p)²`. -/
def pzSqH (x0 x1 p : Q) : Q := pzMx x0 x1 p * pzMx x0 x1 p

theorem pz_ofQsub (x p : Q) : R.Eqv (R.ofQ (x + -p)) (R.ofQ x + -R.ofQ p) :=
  RE.eqv [] (e1 := .const (x + -p)) (e2 := .add (.const x) (.neg (.const p))) fun v => Q.eqv_refl _

theorem pz_sqL {x0 x1 p : Q} {u : R} (h0 : R.Le (R.ofQ x0) u) (h1 : R.Le u (R.ofQ x1)) :
    R.Le (R.ofQ (pzSqL x0 x1 p)) ((u + -R.ofQ p) * (u + -R.ofQ p)) := by
  unfold pzSqL
  split
  · rename_i hp
    have d0 : R.Le (R.ofQ (x0 + -p)) (u + -R.ofQ p) :=
      R.le_trans (R.le_of_eqv (pz_ofQsub x0 p)) (R.add_le_add h0 (R.le_refl _))
    have z0 : R.Le (R.ofQ 0) (R.ofQ (x0 + -p)) := R.le_trans (py_dnn (R.ofQ_le hp)) (R.le_of_eqv (R.eqv_symm (pz_ofQsub x0 p)))
    exact R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 d0 d0 (R.le_trans z0 d0) z0)
  · split
    · rename_i _ hp
      have d0 : R.Le (R.ofQ (p + -x1)) (R.ofQ p + -u) :=
        R.le_trans (R.le_of_eqv (pz_ofQsub p x1)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))
      have z0 : R.Le (R.ofQ 0) (R.ofQ (p + -x1)) := R.le_trans (py_dnn (R.ofQ_le hp)) (R.le_of_eqv (R.eqv_symm (pz_ofQsub p x1)))
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((x1 + -p) * (x1 + -p)))
        (e2 := .mul (.const (p + -x1)) (.const (p + -x1))) fun v => by qrc)) (R.le_trans (rmul_le2 d0 d0 (R.le_trans z0 d0) z0)
        (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.add (.const p) (.neg (.var 0))) (.add (.const p) (.neg (.var 0))))
          (e2 := .mul (.add (.var 0) (.neg (.const p))) (.add (.var 0) (.neg (.const p)))) fun v => by qrc)))
    · exact R.mul_self_nonneg _

theorem pz_mx (x0 x1 p : Q) : Q.Le (Q.abs (x0 + -p)) (pzMx x0 x1 p) ∧ Q.Le (Q.abs (x1 + -p)) (pzMx x0 x1 p) := by
  unfold pzMx
  split
  · rename_i h; exact ⟨h, Q.le_refl _⟩
  · rename_i h; exact ⟨Q.le_refl _, Q.le_of_lt (Q.lt_of_not_le h)⟩

theorem pz_sqH {x0 x1 p : Q} {u : R} (h0 : R.Le (R.ofQ x0) u) (h1 : R.Le u (R.ofQ x1)) :
    R.Le ((u + -R.ofQ p) * (u + -R.ofQ p)) (R.ofQ (pzSqH x0 x1 p)) := by
  have m := pz_mx x0 x1 p
  have up : R.Le (u + -R.ofQ p) (R.ofQ (pzMx x0 x1 p)) :=
    R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_trans (R.le_of_eqv (R.eqv_symm (pz_ofQsub x1 p)))
      (R.ofQ_le (Q.le_trans (Q.le_abs_self _) m.2)))
  have dn : R.Le (-(u + -R.ofQ p)) (R.ofQ (pzMx x0 x1 p)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .neg (.add (.var 0) (.neg (.const p)))) (e2 := .add (.const p) (.neg (.var 0)))
      fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const p) (.neg (.const x0))) (e2 := .const (-(x0 + -p))) fun v => by qrc))
      (R.ofQ_le (Q.le_trans (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv (Q.abs_neg _))) m.1))
  have ha := R.abs_le_of_both up dn
  have hM : R.Le (R.ofQ 0) (R.ofQ (pzMx x0 x1 p)) := R.le_trans (R.abs_nonneg _) ha
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg _))) (R.abs_mul_eqv _ _)))
    (R.le_trans (rmul_le2 ha ha hM (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

/-! ## Enclosures of the pair coefficients -/

/-- The conditions for the reciprocal enclosures of `1/(s + py²)` with `s ∈ [sL, sH]`. -/
def pzWOK (P : Nat) (sL sH py : Q) : Bool :=
  decide (Q.Le 1 (pxWH P sL py * (sL + py * py))) && (decide (Q.Le (pxWL P sH py * (sH + py * py)) 1) &&
  (decide (Q.Le 0 (pxWL P sH py)) && decide (Q.Le 0 (pxWH P sL py))))

theorem pz_wenc (e : WbY) (px : Q) (P : Nat) {sL sH : Q} {u : R} (h1 : R.Le (R.ofQ sL) ((u + -R.ofQ px) * (u + -R.ofQ px)))
    (h2 : R.Le ((u + -R.ofQ px) * (u + -R.ofQ px)) (R.ofQ sH)) (hok : pzWOK P sL sH e.py = true) :
    (R.Le (R.ofQ (pxWL P sH e.py)) (pzw px e.py (e.E + 1) u) ∧ R.Le (pzw px e.py (e.E + 1) u) (R.ofQ (pxWH P sL e.py))) ∧
    Q.Le 0 (pxWL P sH e.py) := by
  simp only [pzWOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cH, cL, hwL, hwH⟩ := hok
  have hw : R.Eqv (pzw px e.py (e.E + 1) u * ((u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ (e.py * e.py))) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (ofQ_mul2 _ _))) (pzw_one e px u)
  exact ⟨px_wb hw (pzw_nn _ _ _ u) h1 h2 cH cL hwL hwH, hwL⟩

/-- Enclosures of `cb(w₁+w₂)` and `c(q₄w₁w₂ − w₁ − w₂)` from `w₁ ∈ [l₁, h₁]`, `w₂ ∈ [l₂, h₂]`. -/
def pzABq (P : Nat) (c b q4 l1 h1 l2 h2 : Q) : Q × Q × Q × Q :=
  (fun Slo Shi Plo Phi => (pyLin (c * b) Slo Shi, pyLinU (c * b) Slo Shi,
     pyLin c (q4 * Plo + -Shi) (q4 * Phi + -Slo), pyLinU c (q4 * Plo + -Shi) (q4 * Phi + -Slo)))
  (l1 + l2) (h1 + h2) (rdn P (l1 * l2)) (rup P (h1 * h2))

theorem pz_ABq (P : Nat) (c b q4 : Q) (hq4 : Q.Le 0 q4) {l1 h1 l2 h2 : Q} {w1 w2 : R}
    (a1 : R.Le (R.ofQ l1) w1) (b1 : R.Le w1 (R.ofQ h1)) (a2 : R.Le (R.ofQ l2) w2) (b2 : R.Le w2 (R.ofQ h2))
    (hl1 : Q.Le 0 l1) (hl2 : Q.Le 0 l2) :
    (R.Le (R.ofQ (pzABq P c b q4 l1 h1 l2 h2).1) (R.ofQ (c * b) * (w1 + w2)) ∧
      R.Le (R.ofQ (c * b) * (w1 + w2)) (R.ofQ (pzABq P c b q4 l1 h1 l2 h2).2.1)) ∧
    (R.Le (R.ofQ (pzABq P c b q4 l1 h1 l2 h2).2.2.1) (R.ofQ c * (R.ofQ q4 * (w1 * w2) + -(w1 + w2))) ∧
      R.Le (R.ofQ c * (R.ofQ q4 * (w1 * w2) + -(w1 + w2))) (R.ofQ (pzABq P c b q4 l1 h1 l2 h2).2.2.2)) := by
  have w10 : R.Le (R.ofQ 0) w1 := R.le_trans (R.ofQ_le hl1) a1
  have w20 : R.Le (R.ofQ 0) w2 := R.le_trans (R.ofQ_le hl2) a2
  have sL := py_addR a1 a2
  have sH := py_addR' b1 b2
  have pL : R.Le (R.ofQ (rdn P (l1 * l2))) (w1 * w2) :=
    R.le_trans (R.ofQ_le (rdn_le P _)) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 a1 a2 w10 (R.ofQ_le hl2)))
  have pH : R.Le (w1 * w2) (R.ofQ (rup P (h1 * h2))) :=
    R.le_trans (rmul_le2 b1 b2 (R.le_trans w10 b1) w20) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le (rup_ge P _)))
  have q0 : R.Le (R.ofQ 0) (R.ofQ q4) := R.ofQ_le hq4
  have vL : R.Le (R.ofQ (q4 * rdn P (l1 * l2) + -(h1 + h2))) (R.ofQ q4 * (w1 * w2) + -(w1 + w2)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (q4 * rdn P (l1 * l2) + -(h1 + h2)))
      (e2 := .add (.mul (.const q4) (.const (rdn P (l1 * l2)))) (.neg (.const (h1 + h2)))) fun v => Q.eqv_refl _))
      (R.add_le_add (R.mul_le_mul_left' q0 pL) (R.neg_le_neg sH))
  have vH : R.Le (R.ofQ q4 * (w1 * w2) + -(w1 + w2)) (R.ofQ (q4 * rup P (h1 * h2) + -(l1 + l2))) :=
    R.le_trans (R.add_le_add (R.mul_le_mul_left' q0 pH) (R.neg_le_neg sL)) (R.le_of_eqv (RE.eqv []
      (e2 := .const (q4 * rup P (h1 * h2) + -(l1 + l2)))
      (e1 := .add (.mul (.const q4) (.const (rup P (h1 * h2)))) (.neg (.const (l1 + l2)))) fun v => Q.eqv_refl _))
  exact ⟨⟨py_lin sL sH, py_linU sL sH⟩, ⟨py_lin vL vH, py_linU vL vH⟩⟩

/-- The enclosures of one pair on `[x₀, x₁]`: `(A_lo, A_hi, B_lo, B_hi)`. -/
def pzYe (P : Nat) (x0 x1 : Q) (e : WbY) : Q × Q × Q × Q :=
  pzABq P e.c (-e.py) (mq 4 * (e.om * e.om)) (pxWL P (pzSqH x0 x1 e.om) e.py) (pxWH P (pzSqL x0 x1 e.om) e.py)
    (pxWL P (pzSqH x0 x1 (-e.om)) e.py) (pxWH P (pzSqL x0 x1 (-e.om)) e.py)

/-- The enclosures of `A_Y`, `B_Y` (rounded at every step). -/
def pzYsE (P : Nat) (x0 x1 : Q) : List WbY → Q × Q × Q × Q
  | [] => (0, 0, 0, 0)
  | e :: Y => (fun t r => (rdn P (t.1 + r.1), rup P (t.2.1 + r.2.1), rdn P (t.2.2.1 + r.2.2.1), rup P (t.2.2.2 + r.2.2.2)))
      (pzYe P x0 x1 e) (pzYsE P x0 x1 Y)

def pzYsOK (P : Nat) (x0 x1 : Q) : List WbY → Bool
  | [] => true
  | e :: Y => pzWOK P (pzSqL x0 x1 e.om) (pzSqH x0 x1 e.om) e.py && (pzWOK P (pzSqL x0 x1 (-e.om)) (pzSqH x0 x1 (-e.om)) e.py &&
      pzYsOK P x0 x1 Y)

theorem pz_sq0 (q : Q) : Q.Le 0 (q * q) := by
  unfold Q.Le; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, Int.zero_mul, show ((0 : Q).den : Int) = 1 from rfl, Int.mul_one]
  rcases Int.le_total 0 q.num with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); rwa [Int.neg_mul_neg] at this

theorem pz_q4 (om : Q) : Q.Le 0 (mq 4 * (om * om)) := Q.mul_nonneg (by decide) (pz_sq0 om)

theorem pz_ys (P : Nat) {x0 x1 : Q} {u : R} (h0 : R.Le (R.ofQ x0) u) (h1 : R.Le u (R.ofQ x1)) :
    ∀ Y : List WbY, pzYsOK P x0 x1 Y = true →
    (R.Le (R.ofQ (pzYsE P x0 x1 Y).1) (pzYA Y u) ∧ R.Le (pzYA Y u) (R.ofQ (pzYsE P x0 x1 Y).2.1)) ∧
    (R.Le (R.ofQ (pzYsE P x0 x1 Y).2.2.1) (pzYB Y u) ∧ R.Le (pzYB Y u) (R.ofQ (pzYsE P x0 x1 Y).2.2.2))
  | [], _ => ⟨⟨R.le_refl _, R.le_refl _⟩, ⟨R.le_refl _, R.le_refl _⟩⟩
  | e :: Y, h => by
    simp only [pzYsOK, Bool.and_eq_true] at h
    have r := pz_ys P h0 h1 Y h.2.2
    have w1 := pz_wenc e e.om P (pz_sqL h0 h1) (pz_sqH h0 h1) h.1
    have w2 := pz_wenc e (-e.om) P (pz_sqL h0 h1) (pz_sqH h0 h1) h.2.1
    have t := pz_ABq P e.c (-e.py) (mq 4 * (e.om * e.om)) (pz_q4 e.om) w1.1.1 w1.1.2 w2.1.1 w2.1.2 w1.2 w2.2
    show (R.Le (R.ofQ (rdn P ((pzYe P x0 x1 e).1 + (pzYsE P x0 x1 Y).1))) (R.ofQ (e.c * -e.py) * pzS e u + pzYA Y u) ∧
        R.Le (R.ofQ (e.c * -e.py) * pzS e u + pzYA Y u) (R.ofQ (rup P ((pzYe P x0 x1 e).2.1 + (pzYsE P x0 x1 Y).2.1)))) ∧
      (R.Le (R.ofQ (rdn P ((pzYe P x0 x1 e).2.2.1 + (pzYsE P x0 x1 Y).2.2.1)))
          (R.ofQ e.c * (R.ofQ (mq 4 * (e.om * e.om)) * pzP e u + -pzS e u) + pzYB Y u) ∧
        R.Le (R.ofQ e.c * (R.ofQ (mq 4 * (e.om * e.om)) * pzP e u + -pzS e u) + pzYB Y u)
          (R.ofQ (rup P ((pzYe P x0 x1 e).2.2.2 + (pzYsE P x0 x1 Y).2.2.2))))
    exact ⟨⟨R.le_trans (R.ofQ_le (rdn_le P _)) (py_addR t.1.1 r.1.1), R.le_trans (py_addR' t.1.2 r.1.2) (R.ofQ_le (rup_ge P _))⟩,
      ⟨R.le_trans (R.ofQ_le (rdn_le P _)) (py_addR t.2.1 r.2.1), R.le_trans (py_addR' t.2.2 r.2.2) (R.ofQ_le (rup_ge P _))⟩⟩

/-! ## The core lower bound -/

/-- **The lower bound of the weight of generation 3** from `u ∈ [x₀, x₁]`, `u² ∈ [s₂L, s₂H]`, `cos θ ∈ [CL, CH]`,
  `u sin θ ∈ [UL, UH]`, `K₀` near Weierstrass terms and a bound `tb` of the far ones. -/
def pzLB (D : PxPar) (Y : List WbY) (K0 : Nat) (s2L s2H x0 x1 tb CL CH UL UH : Q) : Q :=
  (fun YE : Q × Q × Q × Q => (D.c0L + (pxWsLB D.P s2L K0 + tb)) +
    (qmulLo (rdn D.P (pyAlo D.P D.eL D.eH s2L s2H D.L + YE.1)) (rup D.P (pyAhi D.P D.eL D.eH s2L s2H D.L + YE.2.1)) CL CH +
     qmulLo (rdn D.P (pyBlo D.P D.eL D.eH s2L s2H D.L + YE.2.2.1)) (rup D.P (pyBhi D.P D.eL D.eH s2L s2H D.L + YE.2.2.2)) UL UH))
  (pzYsE D.P x0 x1 Y)

def pzOK (D : PxPar) (Y : List WbY) (K0 : Nat) (s2L s2H x0 x1 : Q) : Bool :=
  pxPoleOK D.P s2L s2H && (pxWsOK D.P s2L K0 && (pxXsOK D.P s2L s2H D.L && pzYsOK D.P x0 x1 Y))

/-- **The core soundness of generation 3.** -/
theorem pz_core {D : PxPar} (hG : PxGood D) (Y : List WbY) {K0 : Nat} (hK0 : K0 ≤ D.K) {s2L s2H x0 x1 tb CL CH UL UH : Q} {u : R}
    (s1 : R.Le (R.ofQ s2L) (u * u)) (s2 : R.Le (u * u) (R.ofQ s2H)) (h0 : R.Le (R.ofQ x0) u) (h1 : R.Le u (R.ofQ x1))
    (hC1 : R.Le (R.ofQ CL) (pxc D.a u)) (hC2 : R.Le (pxc D.a u) (R.ofQ CH)) (hU1 : R.Le (R.ofQ UL) (u * pxs D.a u))
    (hU2 : R.Le (u * pxs D.a u) (R.ofQ UH)) (htb : R.Le (R.ofQ tb) (pyWt K0 (D.K - K0) u))
    (hok : pzOK D Y K0 s2L s2H x0 x1 = true) :
    R.Le (R.ofQ (pzLB D Y K0 s2L s2H x0 x1 tb CL CH UL UH)) (pzR D.a D.K D.L Y u) := by
  simp only [pzOK, Bool.and_eq_true] at hok
  obtain ⟨hpo, hws, hxs, hys⟩ := hok
  have AB := py_AB D.a D.P hG.hE1 hG.hE2 s1 s2 D.L hpo hxs
  have YE := pz_ys D.P h0 h1 Y hys
  have A1 := R.le_trans (R.ofQ_le (rdn_le D.P _)) (py_addR AB.1.1 YE.1.1)
  have A2 := R.le_trans (py_addR' AB.1.2 YE.1.2) (R.ofQ_le (rup_ge D.P _))
  have B1 := R.le_trans (R.ofQ_le (rdn_le D.P _)) (py_addR AB.2.1 YE.2.1)
  have B2 := R.le_trans (py_addR' AB.2.2 YE.2.2) (R.ofQ_le (rup_ge D.P _))
  have mA := py_mulLo A1 A2 hC1 hC2
  have mB := py_mulLo B1 B2 hU1 hU2
  have ws := px_ws D.P s2L s1 K0 hws
  show R.Le (R.ofQ ((D.c0L + (pxWsLB D.P s2L K0 + tb)) +
    (qmulLo (rdn D.P (pyAlo D.P D.eL D.eH s2L s2H D.L + (pzYsE D.P x0 x1 Y).1))
        (rup D.P (pyAhi D.P D.eL D.eH s2L s2H D.L + (pzYsE D.P x0 x1 Y).2.1)) CL CH +
     qmulLo (rdn D.P (pyBlo D.P D.eL D.eH s2L s2H D.L + (pzYsE D.P x0 x1 Y).2.2.1))
        (rup D.P (pyBhi D.P D.eL D.eH s2L s2H D.L + (pzYsE D.P x0 x1 Y).2.2.2)) UL UH))) _
  refine R.le_trans (py_addR (py_addR hG.hc0 (py_addR ws htb)) (py_addR mA mB)) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_symm (py_ws_eq hK0 u)) (R.eqv_symm (py_xs_grp D.a u D.L))))) (R.eqv_refl _))
  exact RE.eqv [R.exp (R.ofQ D.a), pxw (invSucc 1) (3 + 1) u, pxc D.a u, u * pxs D.a u, wbc0 D.K, pxWs K0 u,
      pyWt K0 (D.K - K0) u, pyXA D.L u, pyXB D.L u, pzYA Y u, pzYB Y u]
    (e1 := .add (.add (.var 4) (.add (.var 5) (.var 6))) (.add (.mul (.add (.add (.mul (.var 0) (.var 1)) (.var 7)) (.var 9)) (.var 2))
      (.mul (.add (.add (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.var 8)) (.var 10)) (.var 3))))
    (e2 := .add (.add (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.const (mq 2)) (.var 3)))))
      (.add (.var 4) (.add (.add (.var 5) (.var 6)) (.add (.mul (.var 7) (.var 2)) (.mul (.var 8) (.var 3))))))
      (.add (.mul (.var 9) (.var 2)) (.mul (.var 10) (.var 3)))) fun v => by qrc

/-! ## Period reduction at block starts -/

/-- The number of periods removed at `θ`: `⌊θ/tpU⌋`. -/
def pzKb (th : Q) : Nat := (th.num * (tpU.den : Int) / ((th.den : Int) * tpU.num)).toNat

/-- The reduced angle `θ − 2πk_b` lies in `[pzY1, pzY2]` (rounded outwards at `2^{−64}`). -/
abbrev pzY1 (th : Q) : Q := rdn 64 (sgY1 th 0 (pzKb th))
abbrev pzY2 (th : Q) : Q := rup 64 (sgY2 th 0 (pzKb th))

/-- Enclosures of `cos θ_b`, `sin θ_b`. -/
structure PzB where
  cL : Q
  cH : Q
  sL : Q
  sH : Q

def pzBlk (D : PxPar) (xb : Q) : PzB :=
  ⟨rdn D.P (sgCos (pzY1 (pxTh D xb)) (pzY2 (pxTh D xb))).1, rup D.P (sgCos (pzY1 (pxTh D xb)) (pzY2 (pxTh D xb))).2,
   rdn D.P (sgSin (pzY1 (pxTh D xb)) (pzY2 (pxTh D xb))).1, rup D.P (sgSin (pzY1 (pxTh D xb)) (pzY2 (pxTh D xb))).2⟩

def pzBOK (D : PxPar) (xb : Q) : Bool :=
  decide (Q.Le 0 (pzY1 (pxTh D xb))) && (decide (Q.Le (pzY1 (pxTh D xb)) (pzY2 (pxTh D xb))) &&
  decide (Q.Le (pzY2 (pxTh D xb)) (mq MT)))

/-- **Block-start enclosures by period reduction.** -/
theorem pz_blk (D : PxPar) {xb : Q} (h : pzBOK D xb = true) :
    R.Le (R.ofQ (pzBlk D xb).cL) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ (pzBlk D xb).cH) ∧
    R.Le (R.ofQ (pzBlk D xb).sL) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ (pzBlk D xb).sH) := by
  simp only [pzBOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h12, h7⟩ := h
  have y1 : R.Le (R.ofQ (pzY1 (pxTh D xb))) ((R.ofQ (pxTh D xb) + perK 0) + -perK (pzKb (pxTh D xb))) :=
    R.le_trans (R.ofQ_le (rdn_le 64 _)) (sgY1_le 0 _ (R.le_refl _))
  have y2 : R.Le ((R.ofQ (pxTh D xb) + perK 0) + -perK (pzKb (pxTh D xb))) (R.ofQ (pzY2 (pxTh D xb))) :=
    R.le_trans (sgY2_ge 0 _ (R.le_refl _)) (R.ofQ_le (rup_ge 64 _))
  have hc := cos_near1 h0 h12 h7 y1 y2
  have hs := sin_near1 h0 h12 h7 y1 y2
  have ec : R.Eqv (R.cos ((R.ofQ (pxTh D xb) + perK 0) + -perK (pzKb (pxTh D xb)))) (R.cos (R.ofQ (pxTh D xb))) :=
    R.eqv_trans (cos_sub_per _ _) (cos_add_per _ _)
  have es : R.Eqv (R.sin ((R.ofQ (pxTh D xb) + perK 0) + -perK (pzKb (pxTh D xb)))) (R.sin (R.ofQ (pxTh D xb))) :=
    R.eqv_trans (sin_sub_per _ _) (sin_add_per _ _)
  exact ⟨R.le_trans (R.ofQ_le (rdn_le D.P _)) (R.le_trans hc.1 (R.le_of_eqv ec)),
    R.le_trans (R.le_of_eqv (R.eqv_symm ec)) (R.le_trans hc.2 (R.ofQ_le (rup_ge D.P _))),
    R.le_trans (R.ofQ_le (rdn_le D.P _)) (R.le_trans hs.1 (R.le_of_eqv es)),
    R.le_trans (R.le_of_eqv (R.eqv_symm es)) (R.le_trans hs.2 (R.ofQ_le (rup_ge D.P _)))⟩

/-! ## The interval check -/

abbrev pzC0L (D : PxPar) (G : PyPar) (B : PzB) (xb x0 : Q) : Q :=
  pyCL B.cL B.cH B.sL B.sH (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)
abbrev pzC0H (D : PxPar) (G : PyPar) (B : PzB) (xb x0 : Q) : Q :=
  pyCH B.cL B.cH B.sL B.sH (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)
abbrev pzS0L (D : PxPar) (G : PyPar) (B : PzB) (xb x0 : Q) : Q :=
  pySL B.cL B.cH B.sL B.sH (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)
abbrev pzS0H (D : PxPar) (G : PyPar) (B : PzB) (xb x0 : Q) : Q :=
  pySH B.cL B.cH B.sL B.sH (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)

/-- The lower bound on `[x₀, x₁]` in a block starting at `x_b` with enclosures `B` and far Weierstrass bound `tb`. -/
def pzLBI (D : PxPar) (G : PyPar) (Y : List WbY) (B : PzB) (xb tb x0 x1 : Q) : Q :=
  pzLB D Y G.K0 (x0 * x0) (x1 * x1) x0 x1 tb (pzC0L D G B xb x0 + -pxRad D x0 x1) (pzC0H D G B xb x0 + pxRad D x0 x1)
    (encLo x0 x1 (pzS0L D G B xb x0 + -pxRad D x0 x1)) (encHi x0 x1 (pzS0H D G B xb x0 + pxRad D x0 x1))

/-- **The interval check of generation 3.** -/
def pzChkI (D : PxPar) (G : PyPar) (Y : List WbY) (B : PzB) (xb tb x0 x1 : Q) : Bool :=
  decide (Q.Le 0 xb) && (decide (Q.Le xb x0) && (decide (Q.Le x0 x1) && (decide (Q.Le 0 (pyR D xb x0)) &&
  (decide (Q.Le (Q.abs (pyR D xb x0)) (mq G.MR)) && (decide (Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) &&
  (decide (Q.Le (Q.abs (pxTh D x0)) (mq D.M')) && (pzOK D Y G.K0 (x0 * x0) (x1 * x1) x0 x1 &&
  decide (Q.Le D.ε (pzLBI D G Y B xb tb x0 x1)))))))))

/-- **The interval lemma of generation 3.** -/
theorem pz_int {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) {B : PzB} {xb tb x0 x1 : Q}
    (hB : R.Le (R.ofQ B.cL) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ B.cH) ∧
      R.Le (R.ofQ B.sL) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ B.sH))
    (htb : ∀ u : R, R.Le (R.ofQ (xb * xb)) (u * u) → R.Le (R.ofQ tb) (pyWt G.K0 (D.K - G.K0) u))
    (hchk : pzChkI D G Y B xb tb x0 x1 = true) {u : R} (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  simp only [pyGoodB, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨hK0, hNR, heR⟩ := hP
  simp only [pzChkI, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hb0, hb1, h01, hr0, hrM, hM, hth', hok, hε⟩ := hchk
  have h0 : Q.Le 0 x0 := Q.le_trans hb0 hb1
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le h0) hu0
  have rc1 := py_eTadj heR (cos_lo_step hr0 hrM D.P hNR)
  have rc2 := py_eTadj' heR (cos_hi_step hr0 hrM D.P hNR)
  have rs1 := py_eTadj heR (sin_lo_step hr0 hrM D.P hNR)
  have rs2 := py_eTadj' heR (sin_hi_step hr0 hrM D.P hNR)
  have A := py_addtrig hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 rc1 rc2 rs1 rs2
  have eθ : R.Eqv (R.ofQ (pxTh D xb) + R.ofQ (pyR D xb x0)) (R.ofQ (pxTh D x0)) :=
    RE.eqv [] (e1 := .add (.const (pxTh D xb)) (.const (pxTh D x0 + -pxTh D xb))) (e2 := .const (pxTh D x0)) fun v => by qrc
  have ec := R.cos_respects eθ
  have es := R.sin_respects eθ
  have L := py_lip hG h0 hu0 hu1 hM hth' (R.le_trans A.1 (R.le_of_eqv ec)) (R.le_trans (R.le_of_eqv (R.eqv_symm ec)) A.2.1)
    (R.le_trans A.2.2.1 (R.le_of_eqv es)) (R.le_trans (R.le_of_eqv (R.eqv_symm es)) A.2.2.2)
  have s1 : R.Le (R.ofQ (x0 * x0)) (u * u) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hu0 hu0 hu (R.ofQ_le h0))
  have s2 : R.Le (u * u) (R.ofQ (x1 * x1)) :=
    R.le_trans (rmul_le2 hu1 hu1 (R.ofQ_le (Q.le_trans h0 h01)) hu) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  have hxbu : R.Le (R.ofQ xb) u := R.le_trans (R.ofQ_le hb1) hu0
  have sb : R.Le (R.ofQ (xb * xb)) (u * u) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hxbu hxbu hu (R.ofQ_le hb0))
  have u1 := lo_enc hu0 hu1 h0 L.2.2.1
  have u2 := hi_enc hu0 hu1 h0 L.2.2.2
  exact R.le_trans (R.ofQ_le hε) (pz_core hG Y hK0 s1 s2 hu0 hu1 L.1 L.2.1 u1 u2 (htb u sb) hok)

/-! ## Blocks and chains of blocks -/

def pzChkL (D : PxPar) (G : PyPar) (Y : List WbY) (B : PzB) (xb tb : Q) (k : Nat) : List Q → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => pzChkI D G Y B xb tb x (y + invSucc k + invSucc k) && pzChkL D G Y B xb tb k (y :: r)

/-- **The block check of generation 3**: block start `x` (period-reduced), further breakpoints `xs`. -/
def pzChkB (D : PxPar) (G : PyPar) (Y : List WbY) (k : Nat) (x : Q) (xs : List Q) : Bool :=
  decide (Q.Le 0 x) && (pzBOK D x && (pyWtOK D.P (x * x) G.K0 (D.K - G.K0) &&
  pzChkL D G Y (pzBlk D x) x (pyTB D G x) k (x :: xs)))

theorem pz_chkL {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) {B : PzB} {xb tb : Q} (k : Nat)
    (hB : R.Le (R.ofQ B.cL) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ B.cH) ∧
      R.Le (R.ofQ B.sL) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ B.sH))
    (htb : ∀ u : R, R.Le (R.ofQ (xb * xb)) (u * u) → R.Le (R.ofQ tb) (pyWt G.K0 (D.K - G.K0) u)) :
    ∀ (xs : List Q) (x : Q), pzChkL D G Y B xb tb k (x :: xs) = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (pxLast x xs)) u → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)) →
      R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)
  | [], x, _, u, hx, ht => ht hx
  | y :: r, x, h, u, hx, ht => by
    simp only [pzChkL, Bool.and_eq_true] at h
    rcases shDich u y k with h1 | h1
    · exact pz_int hG hP Y hB htb h.1 hx h1
    · exact pz_chkL hG hP Y k hB htb r y h.2 u h1 ht

theorem pz_block {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) (k : Nat) {x : Q}
    {xs : List Q} (h : pzChkB D G Y k x xs = true) (u : R) (hx : R.Le (R.ofQ x) u)
    (ht : R.Le (R.ofQ (pxLast x xs)) u → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)) : R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  simp only [pzChkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hB, hwt, hL⟩ := h
  exact pz_chkL hG hP Y k (pz_blk D hB) (fun v hv => py_wt D.P (x * x) G.K0 hv (D.K - G.K0) hwt) xs x hL u hx ht

def pzChkC (D : PxPar) (G : PyPar) (Y : List WbY) (k : Nat) : Q → List (List Q) → Bool
  | _, [] => true
  | x, b :: bs => pzChkB D G Y k x b && pzChkC D G Y k (pxLast x b) bs

theorem pz_cov {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) (k : Nat) :
    ∀ (bs : List (List Q)) (x : Q), pzChkC D G Y k x bs = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (pyEnd x bs)) u → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)) →
      R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u)
  | [], x, _, u, hx, ht => ht hx
  | b :: bs, x, h, u, hx, ht => by
    simp only [pzChkC, Bool.and_eq_true] at h
    exact pz_block hG hP Y k h.1 u hx (fun h2 => pz_cov hG hP Y k bs (pxLast x b) h.2 u h2 ht)

theorem pz_chkC_cons {D : PxPar} {G : PyPar} {Y : List WbY} {k : Nat} {x : Q} {b : List Q} {bs : List (List Q)}
    (h1 : pzChkB D G Y k x b = true) (h2 : pzChkC D G Y k (pxLast x b) bs = true) : pzChkC D G Y k x (b :: bs) = true := by
  simp only [pzChkC, h1, h2, Bool.and_self]

/-! ## Near zero -/

/-- The near-zero check: `|u| ≤ 2/(k+1)`, all `K` Weierstrass terms at `s = 0`. -/
def pzChk0 (D : PxPar) (Y : List WbY) (k : Nat) : Bool :=
  pzOK D Y D.K 0 (pxDel k * pxDel k) (-pxDel k) (pxDel k) && (decide (Q.Le (Q.abs ((D.a + D.a) * pxDel k)) (mq D.M')) &&
  decide (Q.Le D.ε (pzLB D Y D.K 0 (pxDel k * pxDel k) (-pxDel k) (pxDel k) 0 (1 + -((D.a + D.a) * pxDel k)) 1 (-pxDel k) (pxDel k))))

theorem pz_zero {D : PxPar} (hG : PxGood D) (Y : List WbY) {k : Nat} (hchk : pzChk0 D Y k = true) {u : R}
    (h1 : R.Le u (R.ofQ (pxDel k))) (h2 : R.Le (-u) (R.ofQ (pxDel k))) : R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  simp only [pzChk0, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hok, hM, hε⟩ := hchk
  have hd0 : Q.Le 0 (pxDel k) := Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k)
  have ha := R.abs_le_of_both h1 h2
  have ha2 : R.Le (R.ofQ 0) (R.ofQ (D.a + D.a)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hG.ha hG.ha))
  have s1 : R.Le (R.ofQ 0) (u * u) := R.mul_self_nonneg u
  have s2 : R.Le (u * u) (R.ofQ (pxDel k * pxDel k)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg u))) (R.abs_mul_eqv u u)))
      (R.le_trans (rmul_le2 ha ha (R.ofQ_le hd0) (R.abs_nonneg u)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  have hy : R.Le (R.abs (R.ofQ (D.a + D.a) * u)) (R.ofQ (mq D.M')) := by
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) ha) ?_)
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_refl _)) (R.eqv_symm (ofQ_mul2 _ _)))) ?_
    refine R.ofQ_le (Q.le_trans ?_ hM)
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_abs_self _)
    have : Q.Eqv (Q.abs (D.a + D.a)) (D.a + D.a) := Q.abs_of_nonneg (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide))
      (Q.add_le_add hG.ha hG.ha))
    exact Q.mul_respects this (Q.eqv_refl _)
  have hx0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq D.M')) := R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv 0)) (R.ofQ_le (ofInt_nonneg _))
  have lc := cos_lip1 hG.hM' hx0 hy
  have cdiff : R.Le (R.ofQ 1 * R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ 0)) (R.ofQ ((D.a + D.a) * pxDel k)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ 0)] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qrc) (R.abs_respects (RE.eqv [u] (e1 := .add (.mul (.const (D.a + D.a)) (.var 0)) (.neg (.const 0)))
      (e2 := .mul (.const (D.a + D.a)) (.var 0)) fun v => by qrc)))) ?_
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg ha2) (R.eqv_refl _)))
      (R.le_trans (R.mul_le_mul_left' ha2 ha) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
  have C1 : R.Le (R.ofQ (1 + -((D.a + D.a) * pxDel k))) (pxc D.a u) := by
    have h4 := R.le_trans (R.neg_le_abs _) (R.le_trans lc cdiff)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -((D.a + D.a) * pxDel k)))
      (e2 := .add (.const 1) (.neg (.const ((D.a + D.a) * pxDel k)))) fun v => Q.eqv_refl _)) ?_
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_symm R.cos_zero)) (R.neg_le_neg h4)) (R.le_of_eqv ?_)
    exact RE.eqv [pxc D.a u, R.cos (R.ofQ 0)] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0)
      fun v => by qrc
  have C2 : R.Le (pxc D.a u) (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)
  have us := pxh_abs_le (R.le_trans (pxh_uS_abs D.a u) ha)
  have U1 : R.Le (R.ofQ (-pxDel k)) (u * pxs D.a u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-pxDel k)) (e2 := .neg (.const (pxDel k))) fun v => Q.eqv_refl _)) us.1
  have X0 : R.Le (R.ofQ (-pxDel k)) u :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-pxDel k)) (e2 := .neg (.const (pxDel k))) fun v => Q.eqv_refl _))
      (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv (RE.eqv [u] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc)))
  have htb : R.Le (R.ofQ 0) (pyWt D.K (D.K - D.K) u) := by
    rw [Nat.sub_self]; exact R.le_refl _
  exact R.le_trans (R.ofQ_le hε) (pz_core hG Y (Nat.le_refl _) s1 s2 X0 h1 C1 C2 U1 us.2 htb hok)

/-! ## The tail `u ≥ T` -/

/-- `R_{px} ≥ (β + v)/(v² + β²)` for `v = u − px ≥ T − px`. -/
def pzRk (P : Nat) (T px py : Q) : Q := rup P ((-py + 1 * (T + -px)) * qinvS ((T + -px) * (T + -px) + py * py))

def pzRkOK (P : Nat) (T px py : Q) : Bool :=
  decide (Q.Le 0 (T + -px)) && (decide (Q.Le (-py + 1 * (T + -px)) (pzRk P T px py * ((T + -px) * (T + -px) + py * py))) &&
  (decide (Q.Le 1 (pzRk P T px py * ((T + -px) + (T + -px)))) && decide (Q.Le 0 (pzRk P T px py))))

theorem pz_tk (a : Q) (P : Nat) (e : WbY) (px : Q) {T : Q} (hok : pzRkOK P T px e.py = true) {u : R} (hu : R.Le (R.ofQ T) u) :
    R.Le (R.abs (pzw px e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ px) * pxs a u)))) (R.ofQ (pzRk P T px e.py)) := by
  simp only [pzRkOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hT, h1, h2, hR⟩ := hok
  have hv : R.Le (R.ofQ (T + -px)) (u + -R.ofQ px) := R.le_trans (R.le_of_eqv (pz_ofQsub T px)) (R.add_le_add hu (R.le_refl _))
  have hv0 : R.Le (R.ofQ 0) (u + -R.ofQ px) := R.le_trans (R.ofQ_le hT) hv
  have hb : R.Le (R.ofQ 0) (R.ofQ (-e.py)) := R.ofQ_le (Q.le_trans (invSucc_nonneg _) e.hpy)
  have mono := pxh_mono (A := -e.py) (B := 1) (p2 := e.py * e.py) hv hT hR h1 h2
  have hw : R.Eqv (pzw px e.py (e.E + 1) u * ((u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ (e.py * e.py))) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (ofQ_mul2 _ _))) (pzw_one e px u)
  have wm := pxh_wmono hw (pzw_nn _ _ _ u) mono
  have hY : R.Le (R.abs (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ px) * pxs a u))) (R.ofQ (-e.py) + R.ofQ 1 * (u + -R.ofQ px)) := by
    refine R.le_trans (R.abs_add_le _ _) (R.add_le_add ?_ ?_)
    · exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.abs_cos_le_one _))
        (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_of_nonneg hb) (R.eqv_refl _)) (RE.eqv [R.ofQ (-e.py)]
          (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc))))
    · refine R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) ?_)
      refine R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.abs_sin_le_one _)) (R.le_of_eqv ?_)
      refine R.eqv_trans (R.mul_respects (R.abs_of_nonneg hv0) (R.eqv_refl _)) ?_
      exact RE.eqv [u + -R.ofQ px] (e1 := .mul (.var 0) (.const 1)) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc
  exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg (pzw_nn _ _ _ u))
    (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' (pzw_nn _ _ _ u) hY) wm))

/-- The tail lower bound of the pairs. -/
def pzYT (P : Nat) (T : Q) : List WbY → Q
  | [] => 0
  | e :: Y => rdn P (-(Q.abs e.c * (pzRk P T e.om e.py + pzRk P T (-e.om) e.py)) + pzYT P T Y)

def pzYTOK (P : Nat) (T : Q) : List WbY → Bool
  | [] => true
  | e :: Y => pzRkOK P T e.om e.py && (pzRkOK P T (-e.om) e.py && pzYTOK P T Y)

theorem pz_yt (a : Q) (P : Nat) {T : Q} {u : R} (hu : R.Le (R.ofQ T) u) :
    ∀ Y : List WbY, pzYTOK P T Y = true → R.Le (R.ofQ (pzYT P T Y)) (pzUs a Y u)
  | [], _ => R.le_refl _
  | e :: Y, h => by
    simp only [pzYTOK, Bool.and_eq_true] at h
    have k1 := pz_tk a P e e.om h.1 hu
    have k2 := pz_tk a P e (-e.om) h.2.1 hu
    have ih := pz_yt a P hu Y h.2.2
    have hs := R.le_trans (R.abs_add_le _ _) (R.add_le_add k1 k2)
    show R.Le (R.ofQ (rdn P (-(Q.abs e.c * (pzRk P T e.om e.py + pzRk P T (-e.om) e.py)) + pzYT P T Y)))
      (R.ofQ e.c * (pzw e.om e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ e.om) * pxs a u)) +
        pzw (-e.om) e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ (-e.om)) * pxs a u))) + pzUs a Y u)
    generalize pzw e.om e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ e.om) * pxs a u)) = X1 at hs
    generalize pzw (-e.om) e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -((u + -R.ofQ (-e.om)) * pxs a u)) = X2 at hs
    show R.Le _ (R.ofQ e.c * (X1 + X2) + pzUs a Y u)
    have hcY : R.Le (R.abs (R.ofQ e.c * (X1 + X2))) (R.ofQ (Q.abs e.c * (pzRk P T e.om e.py + pzRk P T (-e.om) e.py))) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_refl _))))
        (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg _)) (R.le_trans hs (R.le_of_eqv R.ofQ_add)))
          (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
    refine R.le_trans (R.ofQ_le (rdn_le P _)) (py_addR (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (-(Q.abs e.c * (pzRk P T e.om e.py + pzRk P T (-e.om) e.py))))
      (e2 := .neg (.const (Q.abs e.c * (pzRk P T e.om e.py + pzRk P T (-e.om) e.py)))) fun v => Q.eqv_refl _)) (pxh_abs_le hcY).1) ih)

/-- The margin passed to the tail check of W941 (`ε` minus the pairs' tail bound). -/
abbrev pzDT (D : PxPar) (Y : List WbY) (T : Q) : PxPar := { D with ε := D.ε + -pzYT D.P T Y }

def pzTailOK (D : PxPar) (Y : List WbY) (T : Q) : Bool := pzYTOK D.P T Y && pxTailOK (pzDT D Y T) T

theorem pz_tail {D : PxPar} (hG : PxGood D) (Y : List WbY) {T : Q} (hchk : pzTailOK D Y T = true) {u : R}
    (hu : R.Le (R.ofQ T) u) : R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  simp only [pzTailOK, Bool.and_eq_true] at hchk
  have G' : PxGood (pzDT D Y T) := ⟨hG.ha, hG.hNT, hG.heT, hG.hM', hG.hE1, hG.hE2, hG.heL, hG.hc0⟩
  have t1 : R.Le (R.ofQ (D.ε + -pzYT D.P T Y)) (pxR D.a D.K D.L u) := px_tail G' hchk.2 hu
  have t2 := pz_yt D.a D.P hu Y hchk.1
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const D.ε)
    (e2 := .add (.const (D.ε + -pzYT D.P T Y)) (.const (pzYT D.P T Y))) fun v => by qrc)) (py_addR t1 t2))
    (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.eqv_symm (pz_ungrp D.a u Y))))

/-! ## The whole line -/

/-- **The certificate inequality of generation 3 on `ℝ`.** -/
theorem pz_all {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (Y : List WbY) {k : Nat} (bs : List (List Q))
    (h0 : pzChk0 D Y k = true) (hL : pzChkC D G Y k 0 bs = true) (hT : pzTailOK D Y (pyEnd 0 bs) = true) (u : R) :
    R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u) := by
  have main : ∀ v : R, R.Le (R.ofQ 0) v → R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y v) := fun v hv =>
    pz_cov hG hP Y k bs 0 hL v hv (fun h => pz_tail hG Y hT h)
  rcases shDich u 0 k with h1 | h1
  · rcases shDich (-u) 0 k with h2 | h2
    · refine pz_zero hG Y h0 (R.le_trans h1 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))) (R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc)))
    · exact R.le_trans (main (-u) h2) (R.le_of_eqv (pz_even D.a D.K D.L Y u))
  · exact main u h1

/-! ## Certificates of the third generation -/

/-- **A dual certificate of the third generation**: parameters (exponential atoms in `D.L`), oscillatory pairs `Y`,
  fast-checker parameters, the Taylor degree for `e^{a}`, `e^{2a}`, an upper bound for `log π`, the near-zero index and
  the blocks of the cover of `[0, T]`. -/
structure PzCert where
  D : PxPar
  Y : List WbY
  G : PyPar
  KE : Nat
  lpiU : Q
  k : Nat
  bs : List (List Q)

def pzCertChk (q : Q) (C : PzCert) : Bool :=
  decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
  (pyGoodB C.D C.G && (pxHbB C.D.a C.KE && (pzChk0 C.D C.Y C.k && (pzChkC C.D C.G C.Y C.k 0 C.bs &&
  pzTailOK C.D C.Y (pyEnd 0 C.bs))))))))

/-- **Soundness of a certificate of the third generation.** -/
theorem pz_cert_sound {q : Q} {C : PzCert} (h : pzCertChk q C = true) (f : PWL q)
    (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ C.D.ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  simp only [pzCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq1, _, _, hG, hP, hb, h0, hL, hT⟩ := h
  have G := px_goodB hG
  exact wb_pos3 (f.liftW hq1) G.ha hpos (px_hbB hb) C.D.K C.D.L C.Y C.D.ε
    (fun u => R.le_trans (pz_all G hP C.Y C.bs h0 hL hT u) (R.le_of_eqv (R.eqv_symm (pz_expl C.D.a C.D.K C.D.L C.Y u))))

theorem pz_cert_eps {q : Q} {C : PzCert} (h : pzCertChk q C = true) : Q.Lt 0 C.D.ε := by
  simp only [pzCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1

/-- Assembling `pzCertChk` from its parts (for rung modules). -/
theorem pz_certChk_mk {q : Q} {C : PzCert}
    (hs : (decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
      (pyGoodB C.D C.G && pxHbB C.D.a C.KE))))) = true)
    (h0 : pzChk0 C.D C.Y C.k = true) (hL : pzChkC C.D C.G C.Y C.k 0 C.bs = true) (hT : pzTailOK C.D C.Y (pyEnd 0 C.bs) = true) :
    pzCertChk q C = true := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
  simp only [pzCertChk, a1, a2, a3, a4, a5, a6, h0, hL, hT, Bool.and_self]

end Cx

end TDLean.Constructive
