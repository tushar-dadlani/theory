/-
  TDLean.Constructive.CxXi15Piece -- **one midpoint piece of `∫₀³ g15`**: for a rational midpoint `m`
  with `pOK m` (a Boolean the kernel evaluates), `Re ∫_{m−δ}^{m+δ} g15 ≥ pVal m` with `δ = 3/4000`,
  from `Cx.midpt`, `Cx.quad_rem` for both theta terms, and the certified evaluator `CxXiEval`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiEval

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The half-width `δ = 3/4000` of a piece. -/
abbrev pW : Q := ⟨3, 4000, by decide⟩
/-- `e^δ ≤ pE`. -/
abbrev pE : Q := expHi pW 20
/-- `‖v15‖ ≤ 8`. -/
abbrev pNv : Q := mq 8
/-- The exponent `(‖v‖ + Ce^m e^δ)δ` of `Cx.quad_rem`. -/
abbrev pA (c : Nat) (m : Q) : Q := (pNv + zyU c m * pE) * pW
abbrev pEA (c : Nat) (m : Q) : Q := expHi (pA c m) (kE (pA c m))
/-- The quadratic-remainder constant of the `c`-th theta term at `m`. -/
abbrev pK (c : Nat) (m : Q) : Q := mq 2 * zPU c m * (pW * pW) *
  ((pNv + zyU c m * pE) * (pNv + zyU c m * pE) * pEA c m * invSucc 1 + zyU c m * pE * invSucc 1)
abbrev pKs (m : Q) : Q := rup PRC (pK 0 m + pK 1 m)
/-- **The certified lower bound of a piece.** -/
def pVal (m : Q) : Q :=
  rdn PRC ((zReLo 0 m + zReLo 1 m) * (pW + pW) + -(pKs m * (pW + pW) + pKs m * (pW + pW)))
/-- **Its side conditions.** -/
def pOK (m : Q) : Bool :=
  ptOK m && expOK pW 20 && expOK (pA 0 m) (kE (pA 0 m)) && expOK (pA 1 m) (kE (pA 1 m)) &&
    decide (Q.Le 0 (m + -pW)) && decide (Q.Le (Q.abs (m + -pW)) (mq 3)) &&
    decide (Q.Le (Q.abs (m + pW)) (mq 3)) && decide (Q.Le 0 (pKs m))

theorem rem2_alg (A0 A1 B0 B1 D0 D1 H : Cx) :
    Eqv (A0 + A1 + -(B0 + B1) + -((D0 + D1) * H)) (A0 + -B0 + -(D0 * H) + (A1 + -B1 + -(D1 * H))) :=
  ⟨RE.eqv [A0.re, A0.im, A1.re, A1.im, B0.re, B0.im, B1.re, B1.im, D0.re, D0.im, D1.re, D1.im,
      H.re, H.im]
    (e1 := (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))) (.neg (.add (.mul
      (.add (.var 8) (.var 10)) (.var 12)) (.neg (.mul (.add (.var 9) (.var 11)) (.var 13)))))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.mul (.var 8) (.var 12)) (.neg
      (.mul (.var 9) (.var 13)))))) (.add (.add (.var 2) (.neg (.var 6))) (.neg (.add (.mul (.var
      10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))))
    fun v => by qring,
  RE.eqv [A0.re, A0.im, A1.re, A1.im, B0.re, B0.im, B1.re, B1.im, D0.re, D0.im, D1.re, D1.im,
      H.re, H.im]
    (e1 := (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))) (.neg (.add (.mul
      (.add (.var 8) (.var 10)) (.var 13)) (.mul (.add (.var 9) (.var 11)) (.var 12))))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.mul (.var 8) (.var 13)) (.mul
      (.var 9) (.var 12))))) (.add (.add (.var 3) (.neg (.var 7))) (.neg (.add (.mul (.var 10)
      (.var 13)) (.mul (.var 11) (.var 12)))))))
    fun v => by qring⟩

/-- `Re w − n ≤ Re z` when `‖z − w‖ ≤ n`. -/
theorem re_lower {z w : Cx} {n : R} (h : R.Le (norm (z + -w)) n) : R.Le (w.re + -n) z.re := by
  have h1 : R.Le (-(z.re + -w.re)) n := R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le (z + -w)) h)
  refine R.le_trans (R.add_le_add (R.le_refl w.re) (R.neg_le_neg h1)) (R.le_of_eqv ?_)
  exact RE.eqv [w.re, z.re] (e1 := .add (.var 0) (.neg (.neg (.add (.var 1) (.neg (.var 0))))))
    (e2 := .var 1) fun v => by qring

theorem abs_xm_le {m δ : Q} {x : R} (h1 : R.Le (R.ofQ (m + -δ)) x) (h2 : R.Le x (R.ofQ (m + δ))) :
    R.Le (R.abs (x + -R.ofQ m)) (R.ofQ δ) := by
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (m + δ)) (.neg (.const m))) (e2 := .const δ) fun v => by qring
  · refine R.le_trans (R.neg_le_neg (R.add_le_add h1 (R.le_refl (-R.ofQ m)))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .neg (.add (.const (m + -δ)) (.neg (.const m)))) (e2 := .const δ) fun v => by qring

theorem norm_v15 : R.Le (norm v15) (R.ofQ pNv) := by
  show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ (invSucc 1) * R.ofQ (mq 15))) _
  have e : R.Eqv (R.ofQ (invSucc 1) * R.ofQ (mq 15)) (R.ofQ (invSucc 1 * mq 15)) :=
    RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 15))) (e2 := .const (invSucc 1 * mq 15))
      fun _ => Q.eqv_refl _
  refine R.le_trans (R.add_le_add (R.abs_ofQ_le (c := invSucc 3) (by decide))
    (R.le_of_eqv_of_le (R.abs_respects e) (R.abs_ofQ_le (c := invSucc 1 * mq 15) (by decide)))) ?_
  exact R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide))

/-- `g15` respects equality. -/
theorem g15_resp : ∀ x y, R.Eqv x y → Eqv (g15 x) (g15 y) := fun _ _ h =>
  add_respects (thT_respects_u v15 0 (R.rpos_respects h)) (thT_respects_u v15 1 (R.rpos_respects h))

/-- On `x ≥ 0`, `g15 = Φ₀ + Φ₁`. -/
theorem g15_eqv {x : R} (hx : R.Le (R.ofQ 0) x) :
    Eqv (g15 x) (thPhi v15 (R.exp (R.Lm 0)) x + thPhi v15 (R.exp (R.Lm 1)) x) :=
  add_respects (thT_respects_u v15 0 (R.rpos_of_nonneg hx)) (thT_respects_u v15 1 (R.rpos_of_nonneg hx))

/-- The quadratic remainder of the `c`-th term around `m`. -/
theorem rem_c {m : Q} (hp : ptOK m = true) {c : Nat} (hlo : negLoOK (zyU c m) = true)
    (hhi : negHiOK (zyL c m) = true) (hn0 : Q.Le 0 (negLo (zyU c m))) (hE : expOK pW 20 = true)
    (hA : expOK (pA c m) (kE (pA c m)) = true) {x : R} (hx : R.Le (R.abs (x + -R.ofQ m)) (R.ofQ pW)) :
    R.Le (norm (thPhi v15 (R.exp (R.Lm c)) x + -thPhi v15 (R.exp (R.Lm c)) (R.ofQ m) +
      -(((v15 + -ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))) * thPhi v15 (R.exp (R.Lm c)) (R.ofQ m)) *
        ofR (x + -R.ofQ m)))) (R.ofQ (pK c m)) :=
  quad_rem (R.exp_nonneg _) hx norm_v15 (y_bounds hp c).2 (F_bd hp hlo hhi hn0) (expEnc_spec hE).2
    (expEnc_spec hA).2

/-- **One piece**: `Re ∫_{m−δ}^{m+δ} g15 ≥ pVal m`. -/
theorem piece_lo {m : Q} (h : pOK m = true) (ha : Q.Le (Q.abs (m + -pW)) (mq 3))
    (hb : Q.Le (Q.abs (m + pW)) (mq 3)) : R.Le (R.ofQ (pVal m)) (intI g15 g15_uci ha hb).re := by
  unfold pOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hE⟩, hA0⟩, hA1⟩, h0⟩, _⟩, _⟩, hK⟩ := h
  obtain ⟨hm, _, _, l0, u0, l1, u1, _, _, _, n0, n1⟩ := ptOK_parts hp
  have hm0 : R.Le (R.ofQ 0) (R.ofQ m) := R.ofQ_le hm
  have hrem : ∀ x : R, R.Le (R.ofQ (m + -pW)) x → R.Le x (R.ofQ (m + pW)) →
      R.Le (norm (g15 x + -g15 (R.ofQ m) +
        -((((v15 + -ofR (R.exp (R.Lm 0) * R.exp (R.ofQ m))) * thPhi v15 (R.exp (R.Lm 0)) (R.ofQ m)) +
          ((v15 + -ofR (R.exp (R.Lm 1) * R.exp (R.ofQ m))) * thPhi v15 (R.exp (R.Lm 1)) (R.ofQ m))) *
            ofR (x + -R.ofQ m)))) (R.ofQ (pKs m)) := by
    intro x h1 h2
    have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le h0) h1
    have hxm := abs_xm_le h1 h2
    have e := eqv_trans (add_respects (add_respects (g15_eqv hx0) (neg_respects (g15_eqv hm0))) (eqv_refl _))
      (rem2_alg (thPhi v15 (R.exp (R.Lm 0)) x) (thPhi v15 (R.exp (R.Lm 1)) x)
        (thPhi v15 (R.exp (R.Lm 0)) (R.ofQ m)) (thPhi v15 (R.exp (R.Lm 1)) (R.ofQ m))
        ((v15 + -ofR (R.exp (R.Lm 0) * R.exp (R.ofQ m))) * thPhi v15 (R.exp (R.Lm 0)) (R.ofQ m))
        ((v15 + -ofR (R.exp (R.Lm 1) * R.exp (R.ofQ m))) * thPhi v15 (R.exp (R.Lm 1)) (R.ofQ m))
        (ofR (x + -R.ofQ m)))
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (rem_c hp l0 u0 n0 hE hA0 hxm) (rem_c hp l1 u1 n1 hE hA1 hxm)) ?_))
    exact R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (rup_ge PRC _))
  have mp := midpt g15_uci g15_resp (by decide) (by decide) ha hb _ hK hrem
  refine R.le_trans ?_ (re_lower mp)
  have hre : R.Le (R.ofQ (zReLo 0 m + zReLo 1 m)) (g15 (R.ofQ m)).re :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (ofQ_add' _ _))
      (R.add_le_add (Re_lo hp l0 u0 n0) (Re_lo hp l1 u1 n1))) (R.eqv_symm (g15_eqv hm0).1)
  have e2 : R.Eqv ((g15 (R.ofQ m)).re * R.ofQ (pW + pW))
      (g15 (R.ofQ m) * ofR (R.ofQ (pW + pW))).re :=
    RE.eqv [(g15 (R.ofQ m)).re, (g15 (R.ofQ m)).im] (e1 := .mul (.var 0) (.const (pW + pW)))
      (e2 := .add (.mul (.var 0) (.const (pW + pW))) (.neg (.mul (.var 1) (.const 0)))) fun v => by qr2
  refine R.le_trans (R.ofQ_le (rdn_le PRC _)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const ((zReLo 0 m + zReLo 1 m) * (pW + pW) + -(pKs m * (pW + pW) + pKs m * (pW + pW))))
    (e2 := .add (.mul (.const (zReLo 0 m + zReLo 1 m)) (.const (pW + pW)))
      (.neg (.const (pKs m * (pW + pW) + pKs m * (pW + pW))))) fun _ => Q.eqv_refl _)) ?_
  exact R.add_le_add (R.le_of_le_of_eqv (R.mul_le_mul_nonneg hre (R.ofQ_le (by decide))) e2) (R.le_refl _)

end Cx

end TDLean.Constructive
