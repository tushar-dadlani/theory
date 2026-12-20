/-
  TDLean.Constructive.CxXi15Trunc -- **truncating `I(1/4 + 15i/2)`**: the theta terms `m ≥ 2` and the
  range `u ≥ 3` contribute less than `10^{−10}`, so `I(v)` is within `10^{−10}` of
  `∫₀³ (e^{vu − πe^u} + e^{vu − 4πe^u}) du` (`Cx.Iw_trunc15`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCosFix
import TDLean.Constructive.CxPoisson3
import TDLean.Constructive.CxTailBound
import TDLean.Constructive.CxLineTrunc
import TDLean.Constructive.CxRectInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `qrh2` without `Int.natCast_mul`, which overflows core's `simp` on the large denominators here. -/
macro "qrh2_xi15" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring))

namespace Cx

/-- The real part of a theta exponent at any height. -/
theorem re_thT (t x : R) (m : Nat) :
    R.Eqv (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re
      (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x)) := by
  show R.Eqv (R.ofQ (invSucc 3) * x + -((R.ofQ (invSucc 1) * t) * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp x)) _
  exact R.eqv_trans (R.add_respects (RE.eqv [x, t] (e1 := .add (.mul (.const (invSucc 3)) (.var 0))
    (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0)))) (e2 := .mul (.const (invSucc 3)) (.var 0))
    fun v => by qrh2) (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _)))) (R.eqv_refl _)

/-- **Exponent ⇒ term**: `|thT_m(x)| ≤ 2e^{−A}·r(i)` from `Re ≤ −A − 2 log(i+1)`, `e^{−A} ≤ U`. -/
theorem thexp_term {t x : R} {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
      (-R.ofQ A + -(R.ofQ 2 * R.lnat i)))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (norm (thT (wLine t) m x)) ((R.ofQ (mq 2) * R.ofQ U) * r2 i) := by
  have h1 := norm_exp_le2 (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re) (R.exp (-R.ofQ A) * r2 i) := by
    refine R.le_trans (R.exp_mono (R.le_of_eqv_of_le (re_thT t x m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_respects ?_))
    exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
      (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_nonneg hU (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 2)) (.mul (.const U) (.var 0)))
    (e2 := .mul (.mul (.const (mq 2)) (.const U)) (.var 0)) fun v => by qrh2

theorem q96_le (i : Nat) : Q.Le (mq 9 + mq 6 * mq i) (mq (2 + i + 1) * mq (2 + i + 1)) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring_nf
  have h := Int.natCast_nonneg (i ^ 2); push_cast at h; omega

theorem q96_nonneg (i : Nat) : Q.Le 0 (mq 9 + mq 6 * mq i) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- **The exponent for the theta tail** `m = 2 + i`, `x ≥ 0`: `≤ −27 − 2 log(i+1)`. -/
theorem tail_exp_m {x : R} (h0 : R.Le (R.ofQ 0) x) (i : Nat) :
    R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (mq (2 + i + 1)) * R.ofQ (mq (2 + i + 1))) * R.exp x))
      (-R.ofQ (mq 27) + -(R.ofQ 2 * R.lnat i)) := by
  have hpi : R.Le (R.ofQ 3) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) pi_ge_cert
  have hm : R.Le (R.ofQ (mq 9 + mq 6 * mq i)) (R.ofQ (mq (2 + i + 1)) * R.ofQ (mq (2 + i + 1))) :=
    R.le_trans (R.ofQ_le (q96_le i)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (2 + i + 1) * mq (2 + i + 1)))
      (e2 := .mul (.const (mq (2 + i + 1))) (.const (mq (2 + i + 1)))) fun _ => Q.eqv_refl _))
  have he := R.one_add_le_exp h0
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq 9 + mq 6 * mq i)) := R.ofQ_le (q96_nonneg i)
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) h0)
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi
  have hM0 := R.le_trans hq0 hm
  have hP : R.Le ((R.ofQ 3 * R.ofQ (mq 9 + mq 6 * mq i)) * (R.ofQ 1 + x))
      (R.pi * (R.ofQ (mq (2 + i + 1)) * R.ofQ (mq (2 + i + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hpi hq0) h1x) (R.le_trans (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' hpi0 hm) h1x) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hM0) he))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hix : R.Le (R.ofQ 0) (R.ofQ (mq i) * x) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg i)) h0
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (mq 9 + mq 6 * mq i)))
      (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (mq 27))) (.neg (.mul (.const 2) (.const (mq i)))))
      (.add (.add (.neg (.mul (.const (mq 26 + mq 3 * invSucc 3)) (.var 0))) (.neg (.mul (.const (mq 16)) (.const (mq i)))))
        (.neg (.mul (.const (mq 18)) (.mul (.const (mq i)) (.var 0)))))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq i))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hli)
  have C1 : R.Le (-(R.ofQ (mq 26 + mq 3 * invSucc 3) * x)) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) h0))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  have C2 : R.Le (-(R.ofQ (mq 16) * R.ofQ (mq i))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 16)) (R.ofQ_le (ofInt_nonneg i))))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  have C3 : R.Le (-(R.ofQ (mq 18) * (R.ofQ (mq i) * x))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 18)) hix))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) B) (R.add_le_add (R.add_le_add C1 C2) C3))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i] (e1 := .add (.add (.neg (.const (mq 27))) (.neg (.var 0)))
    (.add (.add (.const 0) (.const 0)) (.const 0))) (e2 := .add (.neg (.const (mq 27))) (.neg (.var 0))) fun v => by qr2

/-! ## Two small exponentials -/

/-- `2·10^{−12}`. -/
abbrev U27 : Q := ⟨1, 500000000000, by decide⟩
/-- `5·10^{−18}`. -/
abbrev U40 : Q := ⟨1, 200000000000000000, by decide⟩

theorem e27_lo : Q.Le (mq 500000000000) (tayLo 64 (mq 27) 120 + -(tm (mq (R.bound (R.ofQ (mq 27)))) 120)) := by
  decide +kernel

theorem e40_lo : Q.Le (mq 200000000000000000) (tayLo 64 (mq 40) 160 + -(tm (mq (R.bound (R.ofQ (mq 40)))) 160)) := by
  decide +kernel

/-- **`e^{−27} ≤ 2·10^{−12}`.** -/
theorem exp_m27_le : R.Le (R.exp (-R.ofQ (mq 27))) (R.ofQ U27) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e27_lo) (exp_lo_pos (ofInt_nonneg 27) 64 (by decide)))
    (by unfold Q.Le mq ofInt; decide) (by unfold Q.Le; decide)

/-- **`e^{−40} ≤ 5·10^{−18}`.** -/
theorem exp_m40_le : R.Le (R.exp (-R.ofQ (mq 40))) (R.ofQ U40) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e40_lo) (exp_lo_pos (ofInt_nonneg 40) 64 (by decide)))
    (by unfold Q.Le mq ofInt; decide) (by unfold Q.Le; decide)

/-! ## The theta tail -/

/-- `v = 1/4 + 15i/2`. -/
abbrev v15 : Cx := wLine (R.ofQ (mq 15))

theorem rpos_nonneg (u : R) : R.Le (R.ofQ 0) (R.rpos u) := rpos_ge0 u

/-- **The theta terms `m ≥ 2`**: `|Σ_{i} thT_{2+i}(u⁺)| ≤ 8·10^{−12}`. -/
theorem gv_tail15 (u : R) {K : Nat} (hf : DBound (fun i => thTc v15 (2 + i) u) K 0) :
    R.Le (norm (dLim (fun i => thTc v15 (2 + i) u) hf)) (R.ofQ (mq 4 * U27)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ U27) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (by unfold Q.Le; decide))
  refine R.le_trans (dLim_norm_real hf hc fun i => thexp_term (tail_exp_m (rpos_nonneg u) i) exp_m27_le)
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const U27)) (.const (mq (0 + 2))))
    (e2 := .const (mq 4 * U27)) fun v => by qrh2_xi15

/-- **`ψ`-integrand minus its first two theta terms**: `≤ 8·10^{−12}` everywhere. -/
theorem gv_split15 (u : R) :
    R.Le (norm (GV v15 u + -(thTc v15 0 u + thTc v15 1 u))) (R.ofQ (mq 4 * U27)) := by
  have hf := rpb_dbound (thTc_rpb (norm_le_cxM v15)) u
  have e := dLim_shiftM hf 2
  have e2 : Eqv (GV v15 u + -(thTc v15 0 u + thTc v15 1 u)) (dLim (fun i => thTc v15 (2 + i) u) (DBound_shift hf 2)) := by
    refine eqv_trans (add_respects e (eqv_refl _)) ?_
    show Eqv (((ofR (R.ofQ 0) + thTc v15 0 u) + thTc v15 1 u) + dLim (fun i => thTc v15 (2 + i) u) (DBound_shift hf 2) +
      -(thTc v15 0 u + thTc v15 1 u)) _
    generalize dLim (fun i => thTc v15 (2 + i) u) (DBound_shift hf 2) = T
    generalize thTc v15 0 u = A; generalize thTc v15 1 u = B
    exact ⟨RE.eqv [A.re, B.re, T.re] (e1 := .add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2))
        (.neg (.add (.var 0) (.var 1)))) (e2 := .var 2) fun v => by qr2,
      RE.eqv [A.im, B.im, T.im] (e1 := .add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2))
        (.neg (.add (.var 0) (.var 1)))) (e2 := .var 2) fun v => by qr2⟩
  exact R.le_of_eqv_of_le (norm_respects e2) (gv_tail15 u _)

/-! ## The range `u ≥ 3` -/

/-- **Exponent ⇒ term**, with two decay factors. -/
theorem thexp_term2 {t x : R} {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
      (-R.ofQ A + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (norm (thT (wLine t) m x)) (((R.ofQ (mq 2) * R.ofQ U) * r2 i) * r2 m) := by
  have h1 := norm_exp_le2 (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (wLine t * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re)
      (R.exp (-R.ofQ A) * (r2 i * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_of_eqv_of_le (re_thT t x m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_respects ?_) (R.exp_respects ?_))))
    · exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
    · exact RE.eqv [R.lnat m] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
  have hr0 : R.Le (R.ofQ 0) (r2 i * r2 m) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_nonneg hU hr0))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i, r2 m] (e1 := .mul (.const (mq 2)) (.mul (.const U) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.const U)) (.var 0)) (.var 1)) fun v => by qrh2

theorem q12m_le (m : Nat) : Q.Le (1 + mq 2 * mq m) (mq (m + 1) * mq (m + 1)) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring_nf
  have h := Int.natCast_nonneg (m ^ 2); push_cast at h; omega

/-- **The exponent on `u ≥ 3 + i`**: `≤ −40 − 2 log(i+1) − 2 log(m+1)`. -/
theorem tail_exp_u {x : R} {i : Nat} (hx : R.Le (R.ofQ (mq (3 + i))) x) (m : Nat) :
    R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
      (-R.ofQ (mq 40) + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))) := by
  have hpi : R.Le (R.ofQ 3) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) pi_ge_cert
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi
  have hm : R.Le (R.ofQ (1 + mq 2 * mq m)) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) :=
    R.le_trans (R.ofQ_le (q12m_le m)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1) * mq (m + 1)))
      (e2 := .mul (.const (mq (m + 1))) (.const (mq (m + 1)))) fun _ => Q.eqv_refl _))
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (1 + mq 2 * mq m)) := R.ofQ_le (q12m_nonneg m)
  have hM0 := R.le_trans hq0 hm
  -- `eˣ ≥ 16(x − 2)`
  have hx3 : R.Le (R.ofQ 0) (x + -R.ofQ (mq 3)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq 3)) (.neg (.const (mq 3))))
      fun v => by qr2)) (R.add_le_add (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right 3 i)))) hx)
        (R.le_refl _))) (R.le_refl _)
  have hex : R.Le (R.ofQ (mq 16) * (R.ofQ 1 + (x + -R.ofQ (mq 3)))) (R.exp x) := by
    have e : R.Eqv (R.exp x) (R.exp (R.ofQ (mq 3)) * R.exp (x + -R.ofQ (mq 3))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const (mq 3)) (.add (.var 0)
        (.neg (.const (mq 3))))) fun v => by qr2)) (R.exp_add _ _)
    have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + (x + -R.ofQ (mq 3))) := R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) hx3)
    exact R.le_trans (R.mul_le_mul_nonneg e3_ge16 h1x) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _)
      (R.one_add_le_exp hx3)) (R.le_of_eqv (R.eqv_symm e)))
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq 16) * (R.ofQ 1 + (x + -R.ofQ (mq 3)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 16)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) hx3))
  have hP : R.Le ((R.ofQ 3 * R.ofQ (1 + mq 2 * mq m)) * (R.ofQ (mq 16) * (R.ofQ 1 + (x + -R.ofQ (mq 3)))))
      (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hpi hq0) hy0) (R.le_trans (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' hpi0 hm) hy0) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hM0) hex))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  -- `x/4 − 48(1+2m)(x−2) = −189/4 − (191/4)(x − 3) − 96m − 96m(x − 3) − (191/4)·3 + ...`, rearranged
  have hli := R.lnat_le_nat i
  have hlm := R.lnat_le_nat m
  have hmx : R.Le (R.ofQ 0) (R.ofQ (mq m) * (x + -R.ofQ (mq 3))) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg m)) hx3
  have hxi : R.Le (R.ofQ (mq i)) (x + -R.ofQ (mq 3)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq i)) (e2 := .add (.const (mq (3 + i))) (.neg (.const (mq 3))))
      fun v => by qr2)) (R.add_le_add hx (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (1 + mq 2 * mq m)))
      (.mul (.const (mq 16)) (.add (.const 1) (.add (.var 0) (.neg (.const (mq 3)))))))))
    (e2 := .add (.add (.neg (.const (mq 40))) (.add (.neg (.mul (.const 2) (.add (.var 0) (.neg (.const (mq 3))))))
        (.neg (.mul (.const 2) (.const (mq m))))))
      (.add (.add (.neg (.const (mq 7 + invSucc 3)))
        (.neg (.mul (.const (mq 45 + invSucc 3 + invSucc 3 + invSucc 3)) (.add (.var 0) (.neg (.const (mq 3)))))))
        (.add (.neg (.mul (.const (mq 94)) (.const (mq m))))
          (.neg (.mul (.const (mq 96)) (.mul (.const (mq m)) (.add (.var 0) (.neg (.const (mq 3)))))))))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  have z0 : ∀ {a : R}, R.Le (R.ofQ 0) a → R.Le (-a) (R.ofQ 0) := fun h =>
    R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  have A : R.Le (-(R.ofQ 2 * (x + -R.ofQ (mq 3)))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans hli hxi))
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq m))) (-(R.ofQ 2 * R.lnat m)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hlm)
  have C1 := z0 (R.ofQ_le (show Q.Le 0 (mq 7 + invSucc 3) by unfold Q.Le mq ofInt invSucc; decide))
  have C2 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (mq 45 + invSucc 3 + invSucc 3 + invSucc 3) by
    unfold Q.Le mq ofInt invSucc; decide)) hx3)
  have C3 := z0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 94)) (R.ofQ_le (ofInt_nonneg m)))
  have C4 := z0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 96)) hmx)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add A B))
    (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i, R.ofQ 2 * R.lnat m]
    (e1 := .add (.add (.neg (.const (mq 40))) (.add (.neg (.var 0)) (.neg (.var 1))))
      (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (mq 40))) (.add (.neg (.var 0)) (.neg (.var 1)))) fun v => by qr2

/-- **`|ψ`-integrand| on `u ≥ 3 + i`**: `≤ 4·U40·(i+1)^{−2}`. -/
theorem GV_far_bd (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (3 + i))) u) :
    R.Le (norm (GV v15 u)) (R.ofQ (mq 4 * U40) * r2 i) := by
  have hx : R.Le (R.ofQ (mq (3 + i))) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hc : R.Le (R.ofQ 0) ((R.ofQ (mq 2) * R.ofQ U40) * r2 i) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (by unfold Q.Le; decide))) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (thTc_rpb (norm_le_cxM v15)) u) hc
    (fun m => thexp_term2 (tail_exp_u hx m) exp_m40_le)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.mul (.const (mq 2)) (.const U40)) (.var 0)) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq 4 * U40)) (.var 0)) fun v => by qrh2_xi15

/-- The half-line integrand's local uniform continuity, named. -/
abbrev hU15 := Gv_locuc v15 (norm_le_cxM v15)

theorem piece_far (i : Nat) : R.Le (norm (hpiece (GV v15) hU15 (3 + i))) (R.ofQ (mq 8 * U40) * r2 i) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U40) * r2 i) :=
    R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.exp_nonneg _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => GV_far_bd i _ (argR_ge (3 + i) τ))
    (R.le_trans (R.le_of_eqv (q10_eqv _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 2)) (.mul (.const (mq 4 * U40)) (.var 0)))
    (e2 := .mul (.const (mq 8 * U40)) (.var 0)) fun v => by qrh2_xi15

/-- **`I(v) ≈ ∫₀³`** within `16·U40`. -/
theorem Iw_far15 :
    R.Le (norm (Iw v15 + -intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (mq 16 * U40)) := by
  have hb := hpiece_bound hU15 (Gv_rdecay v15 (norm_le_cxM v15))
  have e := dLim_shiftM hb 3
  have hd := hpiece_dsum hU15 2
  have he3 : Eqv (esum (hpiece (GV v15) hU15) 3) (intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3)) :=
    eqv_trans (eqv_symm (dsum_esum _ 2)) hd
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 8 * U40)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have ht := dLim_norm_real (DBound_shift hb 3) hc piece_far
  have e2 : Eqv (Iw v15 + -intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3))
      (dLim (fun i => hpiece (GV v15) hU15 (3 + i)) (DBound_shift hb 3)) := by
    refine eqv_trans (add_respects e (neg_respects (eqv_symm he3))) ?_
    generalize dLim (fun i => hpiece (GV v15) hU15 (3 + i)) (DBound_shift hb 3) = T
    generalize esum (hpiece (GV v15) hU15) 3 = A
    exact ⟨RE.eqv [A.re, T.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2,
      RE.eqv [A.im, T.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2⟩
  refine R.le_of_eqv_of_le (norm_respects e2) (R.le_trans ht (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 8 * U40)) (.const (mq (0 + 2)))) (e2 := .const (mq 16 * U40)) fun v => by qrh2_xi15

/-! ## The truncated integrand -/

/-- **`g(u) = e^{vu⁺ − πe^{u⁺}} + e^{vu⁺ − 4πe^{u⁺}}`**. -/
abbrev g15 (u : R) : Cx := thTc v15 0 u + thTc v15 1 u

/-- The modulus of the `m`-th theta term. -/
abbrev thω (m : Nat) : Nat → Nat → Nat := fun A k =>
  Lg (cxM v15) (A + LmB m) * (cxM (exp (-(v15 * ofR (R.Lm m)))) * (k + 1) + 1)

theorem g15_uci : UCI g15 3 (fun k => thω 0 3 (2 * k + 1) + thω 1 3 (2 * k + 1)) :=
  uci_add ((thTc_locuc v15 0) 3) ((thTc_locuc v15 1) 3)

/-- **`I(1/4 + 15i/2) = ∫₀³ g + O(10^{−10})`.** -/
theorem Iw_trunc15 :
    R.Le (norm (Iw v15 + -intI g15 g15_uci (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (mq 16 * U40 + mq 24 * U27)) := by
  have hd := uci_add (hU15 3) (uci_neg g15_uci)
  have e1 := intI_add (hU15 3) (uci_neg g15_uci) hd (zero_abs_le 3) (mq_abs_le 3)
  have e2 := intI_neg g15_uci (uci_neg g15_uci) (zero_abs_le 3) (mq_abs_le 3)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U27)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have hb := intI_bound_R hd (zero_abs_le 3) (mq_abs_le 3) hC fun y _ => gv_split15 y
  have hdiff : R.Le (norm (intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3) +
      -intI g15 g15_uci (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (mq 24 * U27)) := by
    refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans hb (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 4 * U27)) (.const (Q.abs (mq 3 - 0))))
      (.mul (.const (mq 4 * U27)) (.const (Q.abs (mq 3 - 0))))) (e2 := .const (mq 24 * U27)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv Q.abs mq ofInt; decide
  refine R.le_trans (R.le_of_eqv (norm_respects (tri_alg _ _ (intI (GV v15) (hU15 3) (zero_abs_le 3) (mq_abs_le 3)))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add Iw_far15 hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

end Cx

end TDLean.Constructive
