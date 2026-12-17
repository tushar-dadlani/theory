/-
  TDLean.Constructive.CxSelPK -- **H2c (Selberg): the short-interval mean square `Pᴷ` in closed form** (W705).

  `PK_inst` (W563) bounds `Pᴷ` by `pKE = 2·inn + 2·64e·(2/(N₀+1))·(U + V)`, `inn = H²·blk(0, x₀) + Σ_j x_j^{−2}·64·blk(x_j, x_{j+1})`
  on the dyadic scales `x_j = (n₁+1)2^j`, `x_{I+1} = N₀+1`. Each block is linear in its length:
  `blk(p, r) ≤ (r−p)·U_b + V_b` (`blkR_le`, `blk_lin`) with `U_b = 2B² + √(C₀+1)S_b + 2(N+1)⁵((N+1)⁴·96(1+log(N₁+1))² + 10e^{(N₀+1)/2})`
  and `V_b = 2(N+1)⁵(2 + (N+1)⁴·96(1+log(N₁+1))²)`, so `dyad_sum` (W533) gives
  **`pKE ≤ 2(H²(x₀U_b + V_b) + 64·(2/(n₁+1))(U_b + V_b)) + 2·64e(2/(N₀+1))(U + V)`** (`pKE_le`), with `U`, `V` the closed
  bounds of W704. The term `e^{(N₀+1)/2}` is why the inner scale must stay below `log T/(4 log E₁)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelQ2
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

namespace Cx

/-- The closed bound of one pair error on a block of length `len`, with `e^{r/2} ≤ E`. -/
abbrev ebpB (N N1 : Nat) (len E : R) : R :=
  (R.ofQ 1 + R.ofQ 1) + R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * len) *
    (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))) + (R.ofQ (mq 5) * E * len + R.ofQ (mq 5) * E * len)

theorem ebpB_nonneg (N N1 : Nat) {len E : R} (hl : R.Le (R.ofQ 0) len) (hE : R.Le (R.ofQ 0) E) :
    R.Le (R.ofQ 0) (ebpB N N1 len E) := by
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  have h5 : R.Le (R.ofQ 0) (R.ofQ (mq 5) * E * len) := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 5)) hE) hl
  refine R.add_nn (R.add_nn (R.add_nn (R.ofQ_le (by decide)) (R.ofQ_le (by decide))) ?_) (R.add_nn h5 h5)
  exact R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nn (R.ofQ_le (ofInt_nonneg 8))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) hl))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12)) (R.mul_nonneg hL0 hL0))

/-- **The pair error on a block**, once `e^{2R_b}·L_m ≤ W`, `|r − p| ≤ L_m`, `e^{r/2} ≤ E`. -/
theorem EBP_le {Rb N N1 a b a' b' Lm : Nat} {p0 r0 : Q} {E : R} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ N)
    (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (mq Lm)) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    (hlen : Q.Le (Q.abs (r0 - p0)) (mq Lm)) (hE : R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ r0)) E) :
    R.Le (EBP Rb N1 a b a' b' p0 r0) (ebpB N N1 (R.ofQ (Q.abs (r0 - p0))) E) := by
  iset W := (N1 + 1) / ((N + 1) * (N + 1)) with hWd
  have hR := RpP_ge (N1 := N1) ha hb ha' hb'
  have hinv : Q.Le (invSucc (RpP a b a' b' N1 - 1)) (invSucc (W - 1)) := invSucc_anti (by omega)
  have hX0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq (2 * Rb)))) := R.exp_nonneg _
  have hl0 : R.Le (R.ofQ 0) (R.ofQ (Q.abs (r0 - p0))) := R.ofQ_le (Q.abs_nonneg _)
  have t1 : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0)))
      (R.ofQ 1) := by
    have e1 : R.Eqv (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (W - 1)) * R.ofQ (mq Lm))
        (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (mq Lm) * R.ofQ (invSucc (W - 1))) :=
      RE.eqv [R.exp (R.ofQ (mq (2 * Rb))), R.ofQ (invSucc (W - 1)), R.ofQ (mq Lm)]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qringc
    have e2 : R.Eqv (R.ofQ (mq W) * R.ofQ (invSucc (W - 1))) (R.ofQ 1) :=
      R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by
        have hW' : W = (W - 1) + 1 := by omega
        rw [hW']; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
    have hXi : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (W - 1))) :=
      R.mul_nonneg hX0 (R.ofQ_le (invSucc_nonneg _))
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' hX0 (R.ofQ_le hinv)) hl0) ?_
    refine R.le_trans (R.mul_le_mul_left' hXi (R.ofQ_le hlen)) ?_
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg hW (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv e2))
  have hbb : (b + 1) * (b' + 1) * ((b + 1) * (b' + 1)) ≤ (N + 1) * (N + 1) * ((N + 1) * (N + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  have hrest : R.Le (R.ofQ 0) ((R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0))) *
      (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) :=
    R.mul_nonneg (R.add_nn (R.ofQ_le (ofInt_nonneg 8)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) hl0))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12)) (R.mul_nonneg hL0 hL0))
  have t2 := R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hbb))) hrest
  have a1 : R.Eqv (R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) *
      R.ofQ (Q.abs (r0 - p0))) * (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))))
      (R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * ((R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0))) *
        (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))))) :=
    RE.eqv [R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))), R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0)),
      R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc
  have a2 : R.Eqv (R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) * ((R.ofQ (mq 8) + R.ofQ (mq 8) *
      R.ofQ (Q.abs (r0 - p0))) * (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))))
      (R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0))) *
        (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) :=
    RE.eqv [R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))), R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0)),
      R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc
  have t3 : R.Le (R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ r0) * R.ofQ (Q.abs (r0 - p0)))
      (R.ofQ (mq 5) * E * R.ofQ (Q.abs (r0 - p0))) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 5)) hE) hl0
  exact R.add_le_add (R.add_le_add (R.add_le_add t1 t1) (R.le_trans (R.le_of_eqv a1) (R.le_trans t2 (R.le_of_eqv a2))))
    (R.add_le_add t3 t3)

/-- **One block**: `blk(p, r) ≤ 2B²|r−p| + 2(½(r−p)·√(C₀+1)S_b + (N+1)⁵·E_blk)`. -/
theorem blkR_le {Bk Bb ℓc Sb E : R} {η : Q} (hη : Q.Le 0 η) {N N1 Rb C0 Lm : Nat} {p0 r0 : Q} (hpr : Q.Le p0 r0)
    (hBk0 : R.Le (R.ofQ 0) Bk) (hBk : R.Le Bk Bb) (hℓ : R.Le (-R.lnat C0) ℓc) (hS : R.Le (R.abs (Seps 0 η N)) Sb)
    (hE0 : R.Le (R.ofQ 0) E) (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (mq Lm)) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    (hlen : Q.Le (Q.abs (r0 - p0)) (mq Lm)) (hE : R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ r0)) E) :
    R.Le (blkR Bk ℓc η N N1 Rb p0 r0)
      (R.ofQ (mq 2) * (Bb * Bb * R.ofQ (Q.abs (r0 - p0))) + R.ofQ (mq 2) * (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) *
        (R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb) + R.ofQ (mq ((N + 1) ^ 5)) * ebpB N N1 (R.ofQ (Q.abs (r0 - p0))) E)) := by
  have hl0 : R.Le (R.ofQ 0) (R.ofQ (Q.abs (r0 - p0))) := R.ofQ_le (Q.abs_nonneg _)
  have t1 : R.Le (Bk * Bk * R.ofQ (Q.abs (r0 - p0))) (Bb * Bb * R.ofQ (Q.abs (r0 - p0))) :=
    R.mul_le_mul_nonneg (rmul_le2 hBk hBk (R.le_trans hBk0 hBk) hBk0) hl0
  have hrp : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0)) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ p0] (e1 := .const 0)
      (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc)) (R.add_le_add (R.ofQ_le hpr) (R.le_refl _)))
  have t2 : R.Le (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N)))
      (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) * (R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb)) :=
    R.mul_le_mul_left' hrp (rmul_le2 (selExpHalf_le hℓ) hS (R.exp_nonneg _) (R.abs_nonneg _))
  have hP : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (wQ η N a b a' b') * EBP Rb N1 a b a' b' p0 r0)
      (R.ofQ (mq (N + 1)) * ebpB N N1 (R.ofQ (Q.abs (r0 - p0))) E) := fun a b a' b' ha hb ha' hb' => by
    have h : R.Le (EBP Rb N1 a b a' b' p0 r0) (ebpB N N1 (R.ofQ (Q.abs (r0 - p0))) E) :=
      EBP_le ha hb ha' hb' hW1 hW hlen hE
    have hw : R.Le (R.abs (wQ η N a b a' b')) (R.ofQ (mq (N + 1))) := wQ_abs_le hη ha hb ha' hb'
    exact R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) h) (R.mul_le_mul_nonneg hw (ebpB_nonneg N N1 hl0 hE0))
  have t3 := sum4_le_const hP
  have e5 : R.Eqv (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) *
      (R.ofQ (mq (N + 1)) * ebpB N N1 (R.ofQ (Q.abs (r0 - p0))) E)))))
      (R.ofQ (mq ((N + 1) ^ 5)) * ebpB N N1 (R.ofQ (Q.abs (r0 - p0))) E) := by
    refine R.eqv_trans ?_ (R.mul_respects (nest5 (N + 1)) (R.eqv_refl _))
    exact RE.eqv [R.ofQ (mq (N + 1)), ebpB N N1 (R.ofQ (Q.abs (r0 - p0))) E]
      (e1 := .mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 1))))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0))))) (.var 1)) fun v => by qringc
  have u1 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) t1
  have u2 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.add_le_add t2 (R.le_trans t3 (R.le_of_eqv e5)))
  exact R.add_le_add u1 u2

/-- The slope `U_b` of a block bound. -/
abbrev blkU (Bb Sb E : R) (C0 N N1 : Nat) : R :=
  R.ofQ (mq 2) * (Bb * Bb) + R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb + R.ofQ (mq 2) * (R.ofQ (mq ((N + 1) ^ 5)) *
    (R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) * (R.ofQ (mq 8) * (R.ofQ (mq 12) *
      ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) + R.ofQ (mq 10) * E))

/-- The offset `V_b` of a block bound. -/
abbrev blkV (N N1 : Nat) : R :=
  R.ofQ (mq 2) * (R.ofQ (mq ((N + 1) ^ 5)) * ((R.ofQ 1 + R.ofQ 1) + R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) *
    (R.ofQ (mq 8) * (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))))))

theorem blk_alg (x Bb rS N5 P4 L2 E : R) :
    R.Eqv (R.ofQ (mq 2) * (Bb * Bb * x) + R.ofQ (mq 2) * (R.ofQ (invSucc 1) * x * rS + N5 * ((R.ofQ 1 + R.ofQ 1) +
        P4 * (R.ofQ (mq 8) + R.ofQ (mq 8) * x) * L2 + (R.ofQ (mq 5) * E * x + R.ofQ (mq 5) * E * x))))
      (x * (R.ofQ (mq 2) * (Bb * Bb) + rS + R.ofQ (mq 2) * (N5 * (P4 * (R.ofQ (mq 8) * L2) + R.ofQ (mq 10) * E))) +
        R.ofQ (mq 2) * (N5 * ((R.ofQ 1 + R.ofQ 1) + P4 * (R.ofQ (mq 8) * L2)))) :=
  RE.eqv [x, Bb, rS, N5, P4, L2, E]
    (e1 := .add (.mul (.const (mq 2)) (.mul (.mul (.var 1) (.var 1)) (.var 0)))
      (.mul (.const (mq 2)) (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2)) (.mul (.var 3)
        (.add (.add (.add (.const 1) (.const 1)) (.mul (.mul (.var 4) (.add (.const (mq 8)) (.mul (.const (mq 8)) (.var 0)))) (.var 5)))
          (.add (.mul (.mul (.const (mq 5)) (.var 6)) (.var 0)) (.mul (.mul (.const (mq 5)) (.var 6)) (.var 0))))))))
    (e2 := .add (.mul (.var 0) (.add (.add (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))) (.var 2))
        (.mul (.const (mq 2)) (.mul (.var 3) (.add (.mul (.var 4) (.mul (.const (mq 8)) (.var 5))) (.mul (.const (mq 10)) (.var 6)))))))
      (.mul (.const (mq 2)) (.mul (.var 3) (.add (.add (.const 1) (.const 1)) (.mul (.var 4) (.mul (.const (mq 8)) (.var 5)))))))
    fun v => by qrpr

/-- **A block is linear in its length**: `blk(p, r) ≤ x·U_b + V_b` for `r − p = x`. -/
theorem blk_lin {Bk Bb ℓc Sb E : R} {η : Q} (hη : Q.Le 0 η) {N N1 Rb C0 Lm x : Nat} {p0 r0 : Q} (hpr : Q.Le p0 r0)
    (hA : R.Eqv (R.ofQ (Q.abs (r0 - p0))) (R.ofQ (mq x))) (hD : R.Eqv (R.ofQ r0 + -R.ofQ p0) (R.ofQ (mq x)))
    (hBk0 : R.Le (R.ofQ 0) Bk) (hBk : R.Le Bk Bb) (hℓ : R.Le (-R.lnat C0) ℓc) (hS : R.Le (R.abs (Seps 0 η N)) Sb)
    (hE0 : R.Le (R.ofQ 0) E) (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (mq Lm)) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    (hlen : Q.Le (Q.abs (r0 - p0)) (mq Lm)) (hE : R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ r0)) E) :
    R.Le (blkR Bk ℓc η N N1 Rb p0 r0) (R.ofQ (mq x) * blkU Bb Sb E C0 N N1 + blkV N N1) := by
  refine R.le_trans (blkR_le hη hpr hBk0 hBk hℓ hS hE0 hW1 hW hlen hE) ?_
  refine R.le_of_eqv (R.eqv_trans ?_ (blk_alg (R.ofQ (mq x)) Bb (R.rpowNeg (-R.ofQ (invSucc 1)) C0 * Sb)
    (R.ofQ (mq ((N + 1) ^ 5))) (R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))))
    (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))) E))
  refine R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hA)) (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) hD) (R.eqv_refl _))
      (R.eqv_refl _))
      (R.mul_respects (R.eqv_refl _) ?_)))
  exact R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hA))) (R.eqv_refl _)))
    (R.add_respects (R.mul_respects (R.eqv_refl _) hA) (R.mul_respects (R.eqv_refl _) hA))

theorem mq_dbl_sub (X : Nat) : Q.Eqv (mq (2 * X) - mq X) (mq X) := by
  show Q.Eqv (mq (2 * X) + -mq X) (mq X)
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem mq_sub_zero (X : Nat) : Q.Eqv (mq X - 0) (mq X) := by
  show Q.Eqv (mq X + -0) (mq X)
  unfold Q.Eqv mq ofInt
  simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- `|r − p| = x` from `r − p ≡ x`, `x ≥ 0`. -/
theorem abs_eq_mq {c : Q} {X : Nat} (h : Q.Eqv c (mq X)) : R.Eqv (R.ofQ (Q.abs c)) (R.ofQ (mq X)) :=
  R.ofQ_eqv (Q.eqv_trans (Q.abs_of_nonneg (Q.le_trans (ofInt_nonneg X) (Q.le_of_eqv (Q.eqv_symm h)))) h)

/-- `r − p` in `R` from `r − p ≡ x` in `Q`. -/
theorem dif_eq_mq {p0 r0 : Q} {X : Nat} (h : Q.Eqv (r0 - p0) (mq X)) : R.Eqv (R.ofQ r0 + -R.ofQ p0) (R.ofQ (mq X)) := by
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (RE.eqv [] (e1 := .neg (.const p0)) (e2 := .const (-p0)) fun _ => Q.eqv_refl _))
    (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))
  exact h

/-- **The inner region**: `inn ≤ H²(x₀U_b + V_b) + 64·(2/(n₁+1))(U_b + V_b)`. -/
theorem innE_le {Bk Bb ℓc Sb : R} {η : Q} (hη : Q.Le 0 η) {hq : Q} {N N1 Rb C0 n1 I N0 : Nat}
    (hN0 : (n1 + 1) * 2 ^ (I + 1) = N0 + 1)
    (hBk0 : R.Le (R.ofQ 0) Bk) (hBk : R.Le Bk Bb) (hℓ : R.Le (-R.lnat C0) ℓc) (hS : R.Le (R.abs (Seps 0 η N)) Sb)
    (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (mq (N0 + 1))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    (hU0 : R.Le (R.ofQ 0) (blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1))
    (hV0 : R.Le (R.ofQ 0) (blkV N N1)) :
    R.Le (innE hq Bk ℓc η N N1 Rb n1 I)
      (HmE hq * HmE hq * (R.ofQ (mq (Pmd n1 0 + 1)) * blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1 +
          blkV N N1) +
        R.ofQ (mq 64) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd n1 0))) *
          (blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1 + blkV N N1)) := by
  iset E := R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1))) with hEd
  have hE0 : R.Le (R.ofQ 0) E := R.exp_nonneg _
  have hPI : Pmd n1 (I + 1) = N0 := by unfold Pmd; omega
  have hEr : ∀ k, k ≤ I + 1 → R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (Pmd n1 k + 1)))) E := fun k hk =>
    R.exp_mono (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (by
      have := Pmd_mono n1 hk; omega)))))
  have hlen : ∀ k, k ≤ I + 1 → Q.Le (mq (Pmd n1 k + 1)) (mq (N0 + 1)) := fun k hk =>
    ofInt_le (Int.ofNat_le.mpr (by have := Pmd_mono n1 hk; omega))
  -- the first block `[0, x₀]`
  have b0 : R.Le (blkR Bk ℓc η N N1 Rb 0 (mq (Pmd n1 0 + 1))) (R.ofQ (mq (Pmd n1 0 + 1)) * blkU Bb Sb E C0 N N1 + blkV N N1) :=
    blk_lin hη (ofInt_nonneg _) (abs_eq_mq (mq_sub_zero _)) (dif_eq_mq (mq_sub_zero _)) hBk0 hBk hℓ hS hE0 hW1 hW
      (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_trans (ofInt_nonneg _) (Q.le_of_eqv (Q.eqv_symm (mq_sub_zero _))))))
        (Q.le_trans (Q.le_of_eqv (mq_sub_zero _)) (hlen 0 (by omega)))) (hEr 0 (by omega))
  have hH0 : R.Le (R.ofQ 0) (HmE hq * HmE hq) := R.mul_self_nonneg _
  -- the dyadic blocks
  have hT : ∀ j, j ≤ I → R.Le (blkR Bk ℓc η N N1 Rb (mq (Pmd n1 j + 1)) (mq (Pmd n1 (j + 1) + 1)))
      (R.ofQ (mq (Pmd n1 j + 1)) * blkU Bb Sb E C0 N N1 + blkV N N1) := fun j hj => by
    have hs : Pmd n1 (j + 1) + 1 = 2 * (Pmd n1 j + 1) := Pmd_succ n1 j
    rw [hs]
    have hd := mq_dbl_sub (Pmd n1 j + 1)
    have hlen' : Q.Le (Q.abs (mq (2 * (Pmd n1 j + 1)) - mq (Pmd n1 j + 1))) (mq (N0 + 1)) :=
      Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_trans (ofInt_nonneg _) (Q.le_of_eqv (Q.eqv_symm hd)))))
        (Q.le_trans (Q.le_of_eqv hd) (hlen j (by omega)))
    have hr : R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (2 * (Pmd n1 j + 1))))) E := by
      have := hEr (j + 1) (by omega); rw [hs] at this; exact this
    exact blk_lin hη (ofInt_le (Int.ofNat_le.mpr (by omega))) (abs_eq_mq hd) (dif_eq_mq hd) hBk0 hBk hℓ hS hE0 hW1 hW hlen' hr
  have hD := dyad_sum n1 I (c := R.ofQ (mq 64)) (R.ofQ_le (ofInt_nonneg 64)) hU0 hV0 _ hT
  exact R.add_le_add (R.mul_le_mul_left' hH0 b0) hD

/-- The closed bound of `Pᴷ`. -/
abbrev pKB (hq : Q) (Bb Sb : R) (C0 N N1 n1 N0 S0 L : Nat) : R :=
  (HmE hq * HmE hq * (R.ofQ (mq (Pmd n1 0 + 1)) * blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1 +
      blkV N N1) + R.ofQ (mq 64) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd n1 0))) *
        (blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1 + blkV N N1)) +
  (HmE hq * HmE hq * (R.ofQ (mq (Pmd n1 0 + 1)) * blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1 +
      blkV N N1) + R.ofQ (mq 64) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd n1 0))) *
        (blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1 + blkV N N1)) +
  R.ofQ (mq 2) * (R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0))) *
    (thUB C0 N (4 * (L + 1)) Sb + thVB Bb N N1 S0 (4 * (L + 1))))

/-- **`Pᴷ`'s bound in closed form**: `pKE ≤ pKB`. -/
theorem pKE_le {Bk Bb ℓc Sb : R} {η : Q} (hη : Q.Le 0 η) {hq : Q} {N N1 Rb C0 n1 I N0 S0 L : Nat}
    (hN0 : (n1 + 1) * 2 ^ (I + 1) = N0 + 1)
    (hBk0 : R.Le (R.ofQ 0) Bk) (hBk : R.Le Bk Bb) (hℓ : R.Le (-R.lnat C0) ℓc) (hS : R.Le (R.abs (Seps 0 η N)) Sb)
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    (hW : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (mq (N0 + 1))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    (hWS : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (Q.abs (mq S0 - mq 0))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    (hU0 : R.Le (R.ofQ 0) (blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1))
    (hV0 : R.Le (R.ofQ 0) (blkV N N1)) :
    R.Le (pKE hq Bk ℓc η N N1 Rb n1 I N0 S0 L Sb) (pKB hq Bb Sb C0 N N1 n1 N0 S0 L) := by
  have hI := innE_le (hq := hq) (Rb := Rb) (I := I) hη hN0 hBk0 hBk hℓ hS hW1 hW hU0 hV0
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0)))) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 64) (ofInt_nonneg _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (invSucc_nonneg _)))
  have hUV : R.Le (thU Bk ℓc η N (4 * (L + 1)) Sb + thV Bk η N N1 S0 (4 * (L + 1)) Rb)
      (thUB C0 N (4 * (L + 1)) Sb + thVB Bb N N1 S0 (4 * (L + 1))) :=
    R.add_le_add (thU_le hη hℓ hS hℓ0) (thV_le hη hBk0 hBk hW1 hWS)
  have hO := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' hc hUV)
  exact R.add_le_add (R.add_le_add hI hI) hO

end Cx

end TDLean.Constructive
