/-
  TDLean.Constructive.CxThetaTrunc -- **W281 (part a): truncating `I(v)` for every `v` with `Re v ≤ 1/2`**,
  the generalisation of `Cx.Iw_trunc15` (which was for `v = 1/4 + 15i/2` only) to the whole box
  `Re w ∈ [0, 1/2]` of the polynomial model of `ξ`.

  The only place `v` entered the old proof was the real part of the theta exponent, `x/4 − π(m+1)²eˣ`.
  For `Re v ≤ 1/2` and `x ≥ 0` it is at most `x/2 − π(m+1)²eˣ` (`Cx.re_thV`), and the margins of the
  two tail estimates still hold with `x/2` (`Cx.tail_exp_mV`, `Cx.tail_exp_uV`). So

      |I(v) − ∫₀³ (e^{vu − πeᵘ} + e^{vu − 4πeᵘ}) du| ≤ 16·5·10⁻¹⁸ + 24·2·10⁻¹² < 10⁻¹⁰   (`Cx.Iw_truncV`),

  and (W566) with the tail exponent `≤ −(28 + 27q) − 2 log(i+1)` on `u ≥ q`, split at `q = 1/4`:
  `≤ 16·U40 + 2·U28 + 22·U34 ≈ 1.5·10⁻¹²` (`Cx.Iw_truncQ`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaCoef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `qrh2` without `Int.natCast_mul`, which overflows core's `simp` on the large denominators here. -/
macro "qrh2_th" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring))

namespace Cx

/-- **The real part of a theta exponent**, for `Re v ≤ 1/2` and `x ≥ 0`. -/
theorem re_thV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) (m : Nat) :
    R.Le (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re
      (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x)) := by
  show R.Le (v.re * x + -(v.im * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp x)) _
  refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_nonneg hv hx0) (R.le_refl _))
    (R.le_of_eqv (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _))))) (R.le_of_eqv ?_)
  exact RE.eqv [x, v.im, R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 2)))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 2))) fun v => by qrh2

/-- **Exponent ⇒ term**: `|thT_m(x)| ≤ 2e^{−A}·r(i)` from `Re ≤ −A − 2 log(i+1)`, `e^{−A} ≤ U`. -/
theorem thexp_termV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
      (-R.ofQ A + -(R.ofQ 2 * R.lnat i)))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (norm (thT (v) m x)) ((R.ofQ (mq 2) * R.ofQ U) * r2 i) := by
  have h1 := norm_exp_le2 (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re) (R.exp (-R.ofQ A) * r2 i) := by
    refine R.le_trans (R.exp_mono (R.le_trans (re_thV hv hx0 m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_respects ?_))
    exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
      (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_nonneg hU (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 2)) (.mul (.const U) (.var 0)))
    (e2 := .mul (.mul (.const (mq 2)) (.const U)) (.var 0)) fun v => by qrh2

/-- **The exponent for the theta tail** `m = 2 + i`, `x ≥ 0`: `≤ −27 − 2 log(i+1)`. -/
theorem tail_exp_mV {x : R} (h0 : R.Le (R.ofQ 0) x) (i : Nat) :
    R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (mq (2 + i + 1)) * R.ofQ (mq (2 + i + 1))) * R.exp x))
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
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (mq 9 + mq 6 * mq i)))
      (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (mq 27))) (.neg (.mul (.const 2) (.const (mq i)))))
      (.add (.add (.neg (.mul (.const (mq 26 + invSucc 1)) (.var 0))) (.neg (.mul (.const (mq 16)) (.const (mq i)))))
        (.neg (.mul (.const (mq 18)) (.mul (.const (mq i)) (.var 0)))))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq i))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hli)
  have C1 : R.Le (-(R.ofQ (mq 26 + invSucc 1) * x)) (R.ofQ 0) :=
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

/-- **The theta terms `m ≥ 2`**: `|Σ_{i} thT_{2+i}(u⁺)| ≤ 8·10^{−12}`. -/
theorem gv_tailV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (u : R) {K : Nat} (hf : DBound (fun i => thTc v (2 + i) u) K 0) :
    R.Le (norm (dLim (fun i => thTc v (2 + i) u) hf)) (R.ofQ (mq 4 * U27)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ U27) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (by unfold Q.Le; decide))
  refine R.le_trans (dLim_norm_real hf hc fun i => thexp_termV hv (rpos_nonneg u) (tail_exp_mV (rpos_nonneg u) i) exp_m27_le)
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const U27)) (.const (mq (0 + 2))))
    (e2 := .const (mq 4 * U27)) fun v => by qrh2_th

/-- **`ψ`-integrand minus its first two theta terms**: `≤ 8·10^{−12}` everywhere. -/
theorem gv_splitV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (u : R) :
    R.Le (norm (GV v u + -(thTc v 0 u + thTc v 1 u))) (R.ofQ (mq 4 * U27)) := by
  have hf := rpb_dbound (thTc_rpb (norm_le_cxM v)) u
  have e := dLim_shiftM hf 2
  have e2 : Eqv (GV v u + -(thTc v 0 u + thTc v 1 u)) (dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2)) := by
    refine eqv_trans (add_respects e (eqv_refl _)) ?_
    show Eqv (((ofR (R.ofQ 0) + thTc v 0 u) + thTc v 1 u) + dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2) +
      -(thTc v 0 u + thTc v 1 u)) _
    generalize dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2) = T
    generalize thTc v 0 u = A; generalize thTc v 1 u = B
    exact ⟨RE.eqv [A.re, B.re, T.re] (e1 := .add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2))
        (.neg (.add (.var 0) (.var 1)))) (e2 := .var 2) fun v => by qr2,
      RE.eqv [A.im, B.im, T.im] (e1 := .add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2))
        (.neg (.add (.var 0) (.var 1)))) (e2 := .var 2) fun v => by qr2⟩
  exact R.le_of_eqv_of_le (norm_respects e2) (gv_tailV hv u _)

/-- **Exponent ⇒ term**, with two decay factors. -/
theorem thexp_term2V {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) {m i : Nat} {A U : Q}
    (hE : R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
      (-R.ofQ A + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (norm (thT (v) m x)) (((R.ofQ (mq 2) * R.ofQ U) * r2 i) * r2 m) := by
  have h1 := norm_exp_le2 (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re)
      (R.exp (-R.ofQ A) * (r2 i * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_trans (re_thV hv hx0 m) hE)) (R.le_of_eqv ?_)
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

/-- **The exponent on `u ≥ 3 + i`**: `≤ −40 − 2 log(i+1) − 2 log(m+1)`. -/
theorem tail_exp_uV {x : R} {i : Nat} (hx : R.Le (R.ofQ (mq (3 + i))) x) (m : Nat) :
    R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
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
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (1 + mq 2 * mq m)))
      (.mul (.const (mq 16)) (.add (.const 1) (.add (.var 0) (.neg (.const (mq 3)))))))))
    (e2 := .add (.add (.neg (.const (mq 40))) (.add (.neg (.mul (.const 2) (.add (.var 0) (.neg (.const (mq 3))))))
        (.neg (.mul (.const 2) (.const (mq m))))))
      (.add (.add (.neg (.const (mq 6 + invSucc 1)))
        (.neg (.mul (.const (mq 45 + invSucc 1)) (.add (.var 0) (.neg (.const (mq 3)))))))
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
  have C1 := z0 (R.ofQ_le (show Q.Le 0 (mq 6 + invSucc 1) by unfold Q.Le mq ofInt invSucc; decide))
  have C2 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (mq 45 + invSucc 1) by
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
theorem GV_far_bdV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (3 + i))) u) :
    R.Le (norm (GV v u)) (R.ofQ (mq 4 * U40) * r2 i) := by
  have hx : R.Le (R.ofQ (mq (3 + i))) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hc : R.Le (R.ofQ 0) ((R.ofQ (mq 2) * R.ofQ U40) * r2 i) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (by unfold Q.Le; decide))) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (thTc_rpb (norm_le_cxM v)) u) hc
    (fun m => thexp_term2V hv (R.le_trans (R.ofQ_le (ofInt_nonneg _)) hx) (tail_exp_uV hx m) exp_m40_le)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.mul (.const (mq 2)) (.const U40)) (.var 0)) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq 4 * U40)) (.var 0)) fun v => by qrh2_th

/-- The half-line integrand's local uniform continuity, named. -/
abbrev hUV (v : Cx) := Gv_locuc v (norm_le_cxM v)

theorem piece_farV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (i : Nat) : R.Le (norm (hpiece (GV v) (hUV v) (3 + i))) (R.ofQ (mq 8 * U40) * r2 i) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U40) * r2 i) :=
    R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.exp_nonneg _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => GV_far_bdV hv i _ (argR_ge (3 + i) τ))
    (R.le_trans (R.le_of_eqv (q10_eqv _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 2)) (.mul (.const (mq 4 * U40)) (.var 0)))
    (e2 := .mul (.const (mq 8 * U40)) (.var 0)) fun v => by qrh2_th

/-- **`I(v) ≈ ∫₀³`** within `16·U40`. -/
theorem Iw_farV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (norm (Iw v + -intI (GV v) ((hUV v) 3) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (mq 16 * U40)) := by
  have hb := hpiece_bound (hUV v) (Gv_rdecay v (norm_le_cxM v))
  have e := dLim_shiftM hb 3
  have hd := hpiece_dsum (hUV v) 2
  have he3 : Eqv (esum (hpiece (GV v) (hUV v)) 3) (intI (GV v) ((hUV v) 3) (zero_abs_le 3) (mq_abs_le 3)) :=
    eqv_trans (eqv_symm (dsum_esum _ 2)) hd
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 8 * U40)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have ht := dLim_norm_real (DBound_shift hb 3) hc (piece_farV hv)
  have e2 : Eqv (Iw v + -intI (GV v) ((hUV v) 3) (zero_abs_le 3) (mq_abs_le 3))
      (dLim (fun i => hpiece (GV v) (hUV v) (3 + i)) (DBound_shift hb 3)) := by
    refine eqv_trans (add_respects e (neg_respects (eqv_symm he3))) ?_
    generalize dLim (fun i => hpiece (GV v) (hUV v) (3 + i)) (DBound_shift hb 3) = T
    generalize esum (hpiece (GV v) (hUV v)) 3 = A
    exact ⟨RE.eqv [A.re, T.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2,
      RE.eqv [A.im, T.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2⟩
  refine R.le_of_eqv_of_le (norm_respects e2) (R.le_trans ht (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 8 * U40)) (.const (mq (0 + 2)))) (e2 := .const (mq 16 * U40)) fun v => by qrh2_th

/-! ## The truncated integrand -/

/-- **`g_v(u) = e^{vu⁺ − πe^{u⁺}} + e^{vu⁺ − 4πe^{u⁺}}`**. -/
abbrev gT (v : Cx) (u : R) : Cx := thTc v 0 u + thTc v 1 u

/-- The modulus of the `m`-th theta term. -/
abbrev thωV (v : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  Lg (cxM v) (A + LmB m) * (cxM (exp (-(v * ofR (R.Lm m)))) * (k + 1) + 1)

theorem gT_uci (v : Cx) : UCI (gT v) 3 (fun k => thωV v 0 3 (2 * k + 1) + thωV v 1 3 (2 * k + 1)) :=
  uci_add ((thTc_locuc v 0) 3) ((thTc_locuc v 1) 3)

/-- **`I(v) = ∫₀³ g_v + O(10^{−10})`** for `Re v ≤ 1/2`. -/
theorem Iw_truncV {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (norm (Iw v + -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (mq 16 * U40 + mq 24 * U27)) := by
  have hd := uci_add (hUV v 3) (uci_neg (gT_uci v))
  have e1 := intI_add (hUV v 3) (uci_neg (gT_uci v)) hd (zero_abs_le 3) (mq_abs_le 3)
  have e2 := intI_neg (gT_uci v) (uci_neg (gT_uci v)) (zero_abs_le 3) (mq_abs_le 3)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U27)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have hb := intI_bound_R hd (zero_abs_le 3) (mq_abs_le 3) hC fun y _ => gv_splitV hv y
  have hdiff : R.Le (norm (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3) +
      -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (mq 24 * U27)) := by
    refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans hb (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 4 * U27)) (.const (Q.abs (mq 3 - 0))))
      (.mul (.const (mq 4 * U27)) (.const (Q.abs (mq 3 - 0))))) (e2 := .const (mq 24 * U27)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv Q.abs mq ofInt; decide
  refine R.le_trans (R.le_of_eqv (norm_respects (tri_alg _ _ (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3)))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (Iw_farV hv) hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

/-! ## W566: the sharper tail, split at `u = 1/4` -/

/-- `e^{−28} ≤ 7·10^{−13}` and `e^{−34} ≤ 2·10^{−15}`. -/
abbrev U28 : Q := ⟨7, 10 ^ 13, by decide⟩
abbrev U34 : Q := ⟨2, 10 ^ 15, by decide⟩

theorem e28_lo : Q.Le (⟨10 ^ 13, 7, by decide⟩ : Q) (tayLo 64 (mq 28) 120 + -(tm (mq (R.bound (R.ofQ (mq 28)))) 120)) := by
  decide +kernel

theorem e34_lo : Q.Le (⟨10 ^ 15, 2, by decide⟩ : Q) (tayLo 64 (mq 34) 140 + -(tm (mq (R.bound (R.ofQ (mq 34)))) 140)) := by
  decide +kernel

theorem exp_m28_le : R.Le (R.exp (-R.ofQ (mq 28))) (R.ofQ U28) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e28_lo) (exp_lo_pos (ofInt_nonneg 28) 64 (by decide)))
    (by unfold Q.Le; decide) (by unfold Q.Le; decide)

theorem exp_m34_le : R.Le (R.exp (-R.ofQ (mq 34))) (R.ofQ U34) :=
  exp_neg_hi (R.le_trans (R.ofQ_le e34_lo) (exp_lo_pos (ofInt_nonneg 34) 64 (by decide)))
    (by unfold Q.Le; decide) (by unfold Q.Le; decide)

/-- `3.12 ≤ π`. -/
theorem pi_ge_312 : R.Le (R.ofQ (⟨78, 25, by decide⟩ : Q)) R.pi :=
  R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) pi_ge_cert

/-- **The theta-tail exponent on `x ≥ q`**: `≤ −(28 + 27q) − 2 log(i+1)` for `m = 2 + i`, from
`x/2 − π(3+i)²eˣ ≤ x/2 − 3.12(9 + 6i)(1 + x)`. -/
theorem tail_exp_q {x : R} {q : Q} (hq0 : Q.Le 0 q) (hqx : R.Le (R.ofQ q) x) (i : Nat) :
    R.Le (R.ofQ (invSucc 1) * x + -(R.pi * (R.ofQ (mq (2 + i + 1)) * R.ofQ (mq (2 + i + 1))) * R.exp x))
      (-R.ofQ (mq 28 + mq 27 * q) + -(R.ofQ 2 * R.lnat i)) := by
  have h0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hq0) hqx
  have hpi := pi_ge_312
  have hm : R.Le (R.ofQ (mq 9 + mq 6 * mq i)) (R.ofQ (mq (2 + i + 1)) * R.ofQ (mq (2 + i + 1))) :=
    R.le_trans (R.ofQ_le (q96_le i)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (2 + i + 1) * mq (2 + i + 1)))
      (e2 := .mul (.const (mq (2 + i + 1))) (.const (mq (2 + i + 1)))) fun _ => Q.eqv_refl _))
  have he := R.one_add_le_exp h0
  have hq0' : R.Le (R.ofQ 0) (R.ofQ (mq 9 + mq 6 * mq i)) := R.ofQ_le (q96_nonneg i)
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) h0)
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi
  have hM0 := R.le_trans hq0' hm
  have hP : R.Le ((R.ofQ (⟨78, 25, by decide⟩ : Q) * R.ofQ (mq 9 + mq 6 * mq i)) * (R.ofQ 1 + x))
      (R.pi * (R.ofQ (mq (2 + i + 1)) * R.ofQ (mq (2 + i + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hpi hq0') h1x) (R.le_trans (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' hpi0 hm) h1x) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hM0) he))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hix : R.Le (R.ofQ 0) (R.ofQ (mq i) * x) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg i)) h0
  have hxq : R.Le (R.ofQ 0) (x + -R.ofQ q) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const q) (.neg (.const q))) fun v => by qr2))
      (R.add_le_add hqx (R.le_refl _))
  -- `x/2 − 3.12(9 + 6i)(1 + x) = −(28 + 27q) − 2i − (0.08 + 0.58q) − 27.58(x − q) − 16.72i − 18.72ix`
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.const (⟨78, 25, by decide⟩ : Q))
      (.const (mq 9 + mq 6 * mq i))) (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (mq 28 + mq 27 * q))) (.neg (.mul (.const 2) (.const (mq i)))))
      (.add (.add (.neg (.const ((⟨2, 25, by decide⟩ : Q) + (⟨29, 50, by decide⟩ : Q) * q)))
        (.neg (.mul (.const (⟨1379, 50, by decide⟩ : Q)) (.add (.var 0) (.neg (.const q))))))
        (.add (.neg (.mul (.const (⟨418, 25, by decide⟩ : Q)) (.const (mq i))))
          (.neg (.mul (.const (⟨468, 25, by decide⟩ : Q)) (.mul (.const (mq i)) (.var 0))))))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
      push_cast; iring)) ?_
  have z0 : ∀ {a : R}, R.Le (R.ofQ 0) a → R.Le (-a) (R.ofQ 0) := fun h =>
    R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq i))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hli)
  have C1 := z0 (R.ofQ_le (Q.add_nonneg (show Q.Le 0 (⟨2, 25, by decide⟩ : Q) by unfold Q.Le; decide)
    (Q.mul_nonneg (show Q.Le 0 (⟨29, 50, by decide⟩ : Q) by unfold Q.Le; decide) hq0)))
  have C2 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨1379, 50, by decide⟩ : Q) by unfold Q.Le; decide)) hxq)
  have C3 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨418, 25, by decide⟩ : Q) by unfold Q.Le; decide))
    (R.ofQ_le (ofInt_nonneg i)))
  have C4 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨468, 25, by decide⟩ : Q) by unfold Q.Le; decide)) hix)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) B) (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4)))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i] (e1 := .add (.add (.neg (.const (mq 28 + mq 27 * q))) (.neg (.var 0)))
    (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (mq 28 + mq 27 * q))) (.neg (.var 0))) fun v => by qr2

/-- **The theta terms `m ≥ 2` on `u ≥ q`**: `|Σ_i thT_{2+i}(u⁺)| ≤ 4U` when `e^{−(28+27q)} ≤ U`. -/
theorem gv_tailQ {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {q U : Q} (hq0 : Q.Le 0 q) (hU0 : Q.Le 0 U)
    (hU : R.Le (R.exp (-R.ofQ (mq 28 + mq 27 * q))) (R.ofQ U)) {u : R} (hu : R.Le (R.ofQ q) u) {K : Nat}
    (hf : DBound (fun i => thTc v (2 + i) u) K 0) :
    R.Le (norm (dLim (fun i => thTc v (2 + i) u) hf)) (R.ofQ (mq 4 * U)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ U) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le hU0)
  have hqx : R.Le (R.ofQ q) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  refine R.le_trans (dLim_norm_real hf hc fun i => thexp_termV hv (rpos_nonneg u) (tail_exp_q hq0 hqx i) hU)
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const U)) (.const (mq (0 + 2))))
    (e2 := .const (mq 4 * U)) fun v => by qrh2

/-- **`ψ`-integrand minus its first two theta terms on `u ≥ q`**: `≤ 4U`. -/
theorem gv_splitQ {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {q U : Q} (hq0 : Q.Le 0 q) (hU0 : Q.Le 0 U)
    (hU : R.Le (R.exp (-R.ofQ (mq 28 + mq 27 * q))) (R.ofQ U)) {u : R} (hu : R.Le (R.ofQ q) u) :
    R.Le (norm (GV v u + -(thTc v 0 u + thTc v 1 u))) (R.ofQ (mq 4 * U)) := by
  have hf := rpb_dbound (thTc_rpb (norm_le_cxM v)) u
  have e := dLim_shiftM hf 2
  have e2 : Eqv (GV v u + -(thTc v 0 u + thTc v 1 u)) (dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2)) := by
    refine eqv_trans (add_respects e (eqv_refl _)) ?_
    show Eqv (((ofR (R.ofQ 0) + thTc v 0 u) + thTc v 1 u) + dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2) +
      -(thTc v 0 u + thTc v 1 u)) _
    generalize dLim (fun i => thTc v (2 + i) u) (DBound_shift hf 2) = T
    generalize thTc v 0 u = A; generalize thTc v 1 u = B
    exact ⟨RE.eqv [A.re, B.re, T.re] (e1 := .add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2))
        (.neg (.add (.var 0) (.var 1)))) (e2 := .var 2) fun v => by qr2,
      RE.eqv [A.im, B.im, T.im] (e1 := .add (.add (.add (.add (.const 0) (.var 0)) (.var 1)) (.var 2))
        (.neg (.add (.var 0) (.var 1)))) (e2 := .var 2) fun v => by qr2⟩
  exact R.le_of_eqv_of_le (norm_respects e2) (gv_tailQ hv hq0 hU0 hU hu _)

theorem e28_q0 : R.Le (R.exp (-R.ofQ (mq 28 + mq 27 * 0))) (R.ofQ U28) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))) exp_m28_le

theorem e34_q4 : R.Le (R.exp (-R.ofQ (mq 28 + mq 27 * invSucc 3))) (R.ofQ U34) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))) exp_m34_le

theorem GV_resp_u (v : Cx) {x y : R} (h : R.Eqv x y) : Eqv (GV v x) (GV v y) :=
  dLim_congr _ _ fun m => thT_respects_u v m (R.rpos_respects h)

theorem gT_respT (v : Cx) {x y : R} (h : R.Eqv x y) : Eqv (gT v x) (gT v y) :=
  add_respects (thT_respects_u v 0 (R.rpos_respects h)) (thT_respects_u v 1 (R.rpos_respects h))

/-- A bound on `[a, b]` alone bounds `∫ₐᵇ h` (a copy of `Cx.intI_piece` of `CxDyadic`, which imports this
module), through the clamped integrand. -/
theorem intI_pieceT {h : R → Cx} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω)
    (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y)) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ t, R.Le (R.ofQ a) t → R.Le t (R.ofQ b) → R.Le (norm (h t)) C) :
    R.Le (norm (intI h hh ha hb)) (C * R.ofQ (Q.abs (b - a)) + C * R.ofQ (Q.abs (b - a))) := by
  have hc : UCI (fun t => h (R.clampQ a b t)) M ω := fun k x y _ _ hxy =>
    hh k _ _ (clamp_abs_le ha hb hab x) (clamp_abs_le ha hb hab y) (R.le_trans (R.abs_clampQ_sub a b x y) hxy)
  have e := intI_congr_on hh hc ha hb ha hb hab fun q h1 h2 =>
    hhe _ _ (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))
  exact R.le_of_eqv_of_le (norm_respects e) (intI_bound_R hc ha hb hC fun y _ =>
    hB _ (R.clampQ_lo a b y) (R.clampQ_hi hab y))

/-- **`I(v) = ∫₀³ g_v + O(1.5·10⁻¹²)`** for `Re v ≤ 1/2` (W566): the theta tail `m ≥ 2` is below
`4e^{−28}` on `[0, 1/4]` and below `4e^{−34.75}` on `[1/4, 3]`, against the uniform `4e^{−27}` of W281. -/
theorem Iw_truncQ {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (norm (Iw v + -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3)))
      (R.ofQ (mq 16 * U40 + (mq 2 * U28 + mq 22 * U34))) := by
  have hd := uci_add (hUV v 3) (uci_neg (gT_uci v))
  have e1 := intI_add (hUV v 3) (uci_neg (gT_uci v)) hd (zero_abs_le 3) (mq_abs_le 3)
  have e2 := intI_neg (gT_uci v) (uci_neg (gT_uci v)) (zero_abs_le 3) (mq_abs_le 3)
  have hresp : ∀ x y, R.Eqv x y → Eqv (GV v x + -gT v x) (GV v y + -gT v y) := fun x y h =>
    add_respects (GV_resp_u v h) (neg_respects (gT_respT v h))
  have hq : Q.Le (Q.abs (invSucc 3)) (mq 3) := by decide
  have sp := intI_split hd hresp (zero_abs_le 3) hq (mq_abs_le 3) (by decide) (by decide)
  have hC1 : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U28)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have hC2 : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U34)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have b1 := intI_pieceT hd hresp (by decide) (zero_abs_le 3) hq hC1 fun t h1 _ =>
    gv_splitQ hv (q := 0) (by decide) (by unfold Q.Le; decide) e28_q0 h1
  have b2 := intI_pieceT hd hresp (by decide) hq (mq_abs_le 3) hC2 fun t h1 _ =>
    gv_splitQ hv (q := invSucc 3) (by decide) (by unfold Q.Le; decide) e34_q4 h1
  have b1' : R.Le (norm (intI (fun x => GV v x + -gT v x) hd (zero_abs_le 3) hq)) (R.ofQ (mq 2 * U28)) :=
    R.le_trans b1 (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 4 * U28)) (.const (Q.abs (invSucc 3 - 0))))
      (.mul (.const (mq 4 * U28)) (.const (Q.abs (invSucc 3 - 0))))) (e2 := .const (mq 2 * U28)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv Q.abs mq ofInt invSucc; decide))
  have b2' : R.Le (norm (intI (fun x => GV v x + -gT v x) hd hq (mq_abs_le 3))) (R.ofQ (mq 22 * U34)) :=
    R.le_trans b2 (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 4 * U34)) (.const (Q.abs (mq 3 - invSucc 3))))
      (.mul (.const (mq 4 * U34)) (.const (Q.abs (mq 3 - invSucc 3))))) (e2 := .const (mq 22 * U34)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv Q.abs mq ofInt invSucc; decide))
  have hdiff : R.Le (norm (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3) +
      -intI (gT v) (gT_uci v) (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (mq 2 * U28 + mq 22 * U34)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_of_eqv_of_le (norm_respects sp) (normAddB b1' b2'))
  refine R.le_trans (R.le_of_eqv (norm_respects (tri_alg _ _ (intI (GV v) (hUV v 3) (zero_abs_le 3) (mq_abs_le 3)))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (Iw_farV hv) hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

end Cx

end TDLean.Constructive
