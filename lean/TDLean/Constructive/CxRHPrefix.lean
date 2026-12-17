/-
  TDLean.Constructive.CxRHPrefix -- **The verified prefix of the target, by proof.**

  `Cx.rh_prefix`: `rhTest n Kp = true` for every `n ≤ 46`, with one explicit closed level `Kp` — the first 47 searches
  of the target `Cx.rh_iff_halts` halt, unconditionally. Not by evaluating `rhTest` (hopeless in the kernel) but by a
  quantitative completeness lemma (`Cx.pfx_complete`: a lower bound on `‖(s−1)ζ(s)‖` on the box gives a passing level)
  and unconditional lower bounds on the box `Re s ≥ 1/2 + 1/94`, `‖s‖ ≤ 50`:

  * `Re s ≥ 6/5`: the Möbius-series bound `|ζ| ≥ 1/13` (`Cx.zeta_lower_mu`) and `|s − 1| ≥ 1/5` (`Cx.pfx_caseA`);
  * near `s = 1`: `(s−1)ζ(s) = 1 + (s−1)η(s)` with `‖η‖ ≤ etaB` (`Cx.pfx_caseC`);
  * `1/2 + 1/94 ≤ Re s ≤ 5/4`, `|Im s| ≤ 50`, away from `1`: the finite-height A2 bound `|ξ| ≥ δ/10⁸⁹` (W746,
    `Cx.xi_A2print`) divided by `|w π^{−w} Γ(w)|`, `w = s/2` (`Cx.pfx_caseB`).

  The prefix stops at `n = 46` because box `n` reaches `|Im s| ≤ n + 4`, and the A2 bound is proved only for
  `|Im s| ≤ 50`. RH remains open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHTarget
import TDLean.Constructive.CxA2Print
import TDLean.Constructive.CxEFRefl
import TDLean.Constructive.CxMolBd
import TDLean.Constructive.CxURegion
import TDLean.Constructive.CxKnDesc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## From `1 ≤ C·|z|²` to `1/(C+1) ≤ ‖z‖` -/

theorem pfx_q34 : Q.Le ((⟨3, 4, by decide⟩ : Q) + invSucc 3) 1 := by unfold Q.Le invSucc; decide

theorem pfx_qC (C : Nat) : Q.Le (invSucc C * mq C) 1 := by
  unfold Q.Le invSucc mq ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem pfx_qP (B : Nat) : Q.Le (invSucc (2 * B) * mq B) (invSucc 1) := by
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

/-- **`1 ≤ C·|z|²` gives `‖z‖ ≥ 1/(C+1)`** (for `C ≥ 1`). -/
theorem pfx_inv_norm {z : Cx} {C : Nat} (hC : 1 ≤ C) (h : R.Le (R.ofQ 1) (R.ofQ (mq C) * normSq z)) :
    R.Le (R.ofQ (invSucc C)) (norm z) := by
  have hy0 : R.Le (R.ofQ 0) (norm z) := norm_nonneg z
  have hc0 : Q.Le 0 (invSucc C) := invSucc_nonneg C
  by_cases hq : Q.Le ((norm z).seq 3) ⟨3, 4, by decide⟩
  · -- `‖z‖ ≤ 1`, so `|z|² ≤ ‖z‖² ≤ ‖z‖`
    have hy1 : R.Le (norm z) (R.ofQ 1) :=
      R.le_trans (seq_hi' _ 3) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _)) pfx_q34))
    have hsq : R.Le (normSq z) (norm z) :=
      R.le_trans (normSq_le_norm_sq z) (R.le_trans (R.mul_le_mul_nonneg hy1 hy0)
        (R.le_of_eqv (RE.eqv [norm z] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)))
    have h1 : R.Le (R.ofQ 1) (R.ofQ (mq C) * norm z) :=
      R.le_trans h (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hsq)
    -- `1/(C+1) ≤ (1/(C+1))·(C·y) = (C/(C+1))·y ≤ y`
    have h2 : R.Le (R.ofQ (invSucc C) * R.ofQ 1) (R.ofQ (invSucc C) * (R.ofQ (mq C) * norm z)) :=
      R.mul_le_mul_left' (R.ofQ_le hc0) h1
    have hcq : Q.Le (invSucc C * mq C) 1 := pfx_qC C
    have h3 : R.Le (R.ofQ (invSucc C) * (R.ofQ (mq C) * norm z)) (norm z) :=
      R.le_trans (R.le_of_eqv (RE.eqv [norm z] (e1 := .mul (.const (invSucc C)) (.mul (.const (mq C)) (.var 0)))
        (e2 := .mul (.const (invSucc C * mq C)) (.var 0)) fun v => by qr2))
        (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hcq) hy0)
          (R.le_of_eqv (RE.eqv [norm z] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc C)) (e2 := .mul (.const (invSucc C)) (.const 1))
      fun v => by qr2)) (R.le_trans h2 h3)
  · -- `‖z‖ ≥ 3/4 − 1/4 = 1/2 ≥ 1/(C+1)`
    have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
    refine R.le_trans ?_ (seq_lo' _ 3)
    refine R.ofQ_le (Q.le_trans ?_ (Q.add_le_add hlt (Q.le_refl _)))
    have : Q.Le (invSucc C) (invSucc 1) := invSucc_anti hC
    exact Q.le_trans this (by unfold Q.Le invSucc; decide)

/-! ## Right of `6/5` -/

/-- **`Re s ≥ 6/5`**: `‖(s−1)ζ(s)‖ ≥ 1/(KA+1)`. -/
def pfxKA : Nat := (2 * (4 + 1) * (4 + 1) + 1) * (2 * ((2 * (4 + 2) + 2 - 1) + 1) * ((2 * (4 + 2) + 2 - 1) + 1) + 1)

theorem pfx_caseA {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (h65 : R.Le (R.ofQ 1 + R.ofQ (invSucc 4)) s.re) :
    R.Le (R.ofQ (invSucc pfxKA)) (norm (zeta1 j S s hs hS)) := by
  have hz := zeta_lower_mu h65
  have hk : R.Le (R.ofQ (invSucc 4)) (norm (s + -ofR (R.ofQ 1))) := by
    have hre : R.Le (R.ofQ (invSucc 4)) (s + -ofR (R.ofQ 1)).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 4)) (e2 := .add (.add (.const 1) (.const (invSucc 4)))
        (.neg (.const 1))) fun v => by qr2)) (R.le_trans (R.add_le_add h65 (R.le_refl _)) (R.le_of_eqv (RE.eqv [s.re]
          (e1 := .add (.var 0) (.neg (.const 1))) (e2 := .add (.var 0) (.neg (.const 1))) fun v => by qr2)))
    exact R.le_trans hre (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  have h1 : ZStrip 1 s := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide : Q.Le (invSucc 1) (1 + invSucc 4)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + invSucc 4)) (e2 := .add (.const 1) (.const (invSucc 4)))
      fun _ => Q.eqv_refl _)) h65)
  have z1 : Eqv (zeta 4 s h65) (inv (s + -ofR (R.ofQ 1)) ⟨4, hk⟩ + eta 1 S s h1 hS) :=
    zeta_eqv_zetaC h65 h1 hS ⟨4, hk⟩
  have z2 : Eqv ((s + -ofR (R.ofQ 1)) * zeta 4 s h65) (zeta1 1 S s h1 hS) :=
    eqv_trans (mul_respects (eqv_refl _) z1) (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ _) (eqv_refl _)))
  have b := one_le_mul2 (one_le_nsq hk) (one_le_nsq hz)
  have b' : R.Le (R.ofQ 1) (R.ofQ (mq pfxKA) * normSq (zeta1 j S s hs hS)) :=
    R.le_trans b (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (normSq_mul _ _))
      (normSq_respects (eqv_trans z2 (zeta1_resp h1 hS hs hS (eqv_refl _)))))))
  exact pfx_inv_norm (by unfold pfxKA; omega) b'

/-! ## Near `s = 1` -/

/-- **Near `s = 1`**, for any bound `B` on `‖η‖`: `‖1 + (s−1)η‖ ≥ 1/2` for `‖s − 1‖ ≤ 1/(2B+1)`. -/
theorem pfx_caseC_gen {B : Nat} {x e : Cx} (he : R.Le (norm e) (R.ofQ (mq B)))
    (hn : R.Le (norm x) (R.ofQ (invSucc (2 * B)))) :
    R.Le (R.ofQ (invSucc 1)) (norm (ofR (R.ofQ 1) + x * e)) := by
  have hm : R.Le (norm (x * e)) (R.ofQ (invSucc 1)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hn he (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.ofQ_le (pfx_qP B))))
  have htri : R.Le (norm (ofR (R.ofQ 1))) (norm (ofR (R.ofQ 1) + x * e) + norm (-(x * e))) := by
    refine R.le_trans (R.le_of_eqv (norm_respects ?_)) (norm_add_le _ _)
    exact ⟨RE.eqv [R.ofQ 1, (x * e).re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qr2,
      RE.eqv [(ofR (R.ofQ 1)).im, (x * e).im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        fun v => by qr2⟩
  have h1n : R.Eqv (norm (ofR (R.ofQ 1))) (R.ofQ 1) :=
    R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide)))
  have h2 := R.le_trans (R.le_of_eqv (R.eqv_symm h1n)) htri
  have h3 := R.le_trans h2 (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_neg _)) hm))
  have h4 := le_sub_of h3
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) h4

/-- The radius around `1`: `1/(P0+1)` with `P0 = 2·etaB 1 50`. -/
def pfxP0 : Nat := 2 * etaB 1 50

/-- **Near `s = 1`**: `‖(s−1)ζ(s)‖ ≥ 1/2` for `‖s − 1‖ ≤ 1/(P0+1)`, `‖s‖ ≤ 50`. -/
theorem pfx_caseC {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (h1 : ZStrip 1 s) (h50 : R.Le (norm s) (R.ofQ (mq 50)))
    (hn : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc pfxP0))) :
    R.Le (R.ofQ (invSucc 1)) (norm (zeta1 j S s hs hS)) :=
  R.le_trans (pfx_caseC_gen (eta_norm_le h1 h50) hn) (R.le_of_eqv (norm_respects (zeta1_resp h1 h50 hs hS (eqv_refl _))))

/-! ## Left of `5/4`, away from `1`: through `ξ` and the finite-height A2 bound -/

/-- `2·10⁹¹ − 1`: `1/(M+1) = 10⁻⁸⁹ · 1/200`. -/
def pfxM : Nat := 2 * 10 ^ 91 - 1

theorem pfx_qM : Q.Le (invSucc pfxM) (a2p_qA * invSucc 199) := by unfold pfxM; decide +kernel

theorem pfx_mulq {a b c : Q} (h : Q.Le (a * b) c) : R.Le (R.ofQ a * R.ofQ b) (R.ofQ c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _))
    (R.ofQ_le h)

theorem pfx_lemulq {a b c : Q} (h : Q.Le c (a * b)) : R.Le (R.ofQ c) (R.ofQ a * R.ofQ b) :=
  R.le_trans (R.ofQ_le h) (R.le_of_eqv (RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b))
    fun _ => Q.eqv_refl _))

theorem pfx_GamB1 : 1 ≤ GamB 3 26 :=
  show 1 ≤ (4 * fact (26 + 2) + 4 * fact (26 + 2) * (0 + 1) + 2) +
      ((24 * (3 + 1) * (3 + 1) + 24 * (3 + 1) * (3 + 1) * (0 + 1)) + 2) from
    Nat.le_trans (show 1 ≤ 2 by decide) (Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_add_left _ _))

theorem pfx_KB1 (M G : Nat) (hG : 1 ≤ G) : 1 ≤ (2 * (M + 1) * (M + 1) + 1) * (26 * 26 * (G * G)) :=
  Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.mul_le_mul (show 1 ≤ 26 * 26 by decide) (Nat.mul_le_mul hG hG))

theorem pfx_mqmul (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a * b))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- The arithmetic of case B, for any bound `G` on `‖Γ‖`: `1 ≤ A·|ξ|²`, `|ξ|² = P·Z`, `P ≤ 26²·G²` give
  `1 ≤ A·26²·G²·Z`. -/
theorem pfx_combB {A G : Nat} {X P Z : R} (hX : R.Le (R.ofQ 1) (R.ofQ (mq A) * X)) (hXP : R.Eqv X (P * Z))
    (hP : R.Le P (R.ofQ (mq (26 * 26 * (G * G))))) (hZ : R.Le (R.ofQ 0) Z) :
    R.Le (R.ofQ 1) (R.ofQ (mq (A * (26 * 26 * (G * G)))) * Z) := by
  refine R.le_trans hX (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv hXP) (R.mul_le_mul_nonneg hP hZ))) (R.le_of_eqv ?_))
  exact RE.eqv [Z] (e1 := .mul (.const (mq A)) (.mul (.const (mq (26 * 26 * (G * G)))) (.var 0)))
    (e2 := .mul (.const (mq (A * (26 * 26 * (G * G))))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- The constant of case B. -/
def pfxKB : Nat := (2 * (pfxM + 1) * (pfxM + 1) + 1) * (26 * 26 * (GamB 3 26 * GamB 3 26))

/-- **`1/2 + 1/94 ≤ Re s ≤ 5/4`, `‖s‖ ≤ 50`, `‖s − 1‖ ≥ 1/(P+1)`**: `‖(s−1)ζ(s)‖ ≥ 1/(KB+1)`, from
  `|ξ(s/2)| ≥ 10⁻⁸⁹/200` (`Cx.xi_A2print`) and `ξ(w) = w π^{−w} Γ(w) · (s−1)ζ(s)`. -/
theorem pfx_caseB {j S P : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hre1 : R.Le (R.ofQ (invSucc 1 + invSucc 93)) s.re) (hre2 : R.Le s.re (R.ofQ ⟨5, 4, by decide⟩))
    (h50 : R.Le (norm s) (R.ofQ (mq 50))) (hk : R.Le (R.ofQ (invSucc P)) (norm (s + -ofR (R.ofQ 1)))) :
    R.Le (R.ofQ (invSucc pfxKB)) (norm (zeta1 j S s hs hS)) := by
  have ewr : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr
  have ewi : R.Eqv (hf * s).im (R.ofQ (invSucc 1) * s.im) :=
    RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .mul (.const (invSucc 1)) (.var 1)) fun v => by qrpr
  have hh0 : Q.Le 0 (invSucc 1) := invSucc_nonneg 1
  -- `Re w` and `Im w`
  have hwr1 : R.Le (R.ofQ (invSucc 3 + invSucc 187)) (hf * s).re := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ewr))
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le hh0) hre1)
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc 187)) (e2 := .mul (.const (invSucc 1))
      (.const (invSucc 1 + invSucc 93))) fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)
  have hwr2 : R.Le (hf * s).re (R.ofQ (mq 3 * invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv ewr) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hh0) hre2) ?_)
    exact pfx_mulq (by unfold Q.Le mq ofInt invSucc; decide)
  have hwr0 : R.Le (R.ofQ 0) (hf * s).re :=
    R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) hwr1
  have hq : R.Le (R.ofQ (invSucc 3)) (hf * s).re :=
    R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg _))) hwr1
  have hsi : R.Le (R.abs s.im) (R.ofQ (mq 50)) := R.le_trans (abs_im_le s) h50
  have hwi1 : R.Le (hf * s).im (R.ofQ (mq 25)) := by
    refine R.le_trans (R.le_of_eqv ewi) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hh0)
      (R.le_trans (R.le_abs_self' _) hsi)) ?_)
    exact pfx_mulq (by unfold Q.Le mq ofInt invSucc; decide)
  have hwi2 : R.Le (R.ofQ (-mq 25)) (hf * s).im := by
    have hn : R.Le (-s.im) (R.ofQ (mq 50)) := R.le_trans (R.le_trans (R.neg_le_neg (negabs_le _))
      (R.le_of_eqv (RE.eqv [R.abs s.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qr2))) hsi
    have h2 : R.Le (R.ofQ (invSucc 1) * -s.im) (R.ofQ (invSucc 1) * R.ofQ (mq 50)) := R.mul_le_mul_left' (R.ofQ_le hh0) hn
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ewi))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .const (-mq 25)) (e2 := .neg (.mul (.const (invSucc 1)) (.const (mq 50)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide
    · exact RE.eqv [s.im] (e1 := .neg (.mul (.const (invSucc 1)) (.neg (.var 0))))
        (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qr2
  have hwi : R.Le (R.abs (hf * s).im) (R.ofQ (mq 25)) := by
    refine R.abs_le_of_both hwi1 ?_
    refine R.le_trans (R.neg_le_neg hwi2) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .neg (.const (-mq 25))) (e2 := .const (mq 25)) fun v => by qr2
  have hw : R.Le (norm (hf * s)) (R.ofQ (mq 26)) :=
    R.le_trans (R.add_le_add (xe_abs_of hwr0 (R.le_trans hwr2 (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))) hwi)
      (R.le_of_eqv (xe_add_mq 1 25))
  -- `w` apart from `1/2`
  have ewh : Eqv (hf * s + -hf) (hf * (s + -ofR (R.ofQ 1))) :=
    ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.neg (.const (invSucc 1))))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const 1))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))) fun v => by qrpr,
     RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const 1))))) fun v => by qrpr⟩
  have hkw : R.Le (R.ofQ (invSucc (2 * P + 1))) (norm (hf * s + -hf)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects ewh) (norm_ofR_mul _ _))))
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.le_abs_self' _)) hk)
    refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le hh0))) (R.eqv_refl _)))
    refine pfx_lemulq ?_
    unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega
  -- the factorisation
  have hfd : FD 3 26 (2 * P + 1) (hf * s) := ⟨hq, hw, hkw⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨2 * P + 1, hc.2⟩
  have hX2 : Eqv (Xi (hf * s)) (((hf * s) * (exp (-((hf * s) * ofR R.lpi)) * Gam 3 26 (hf * s) hq hw)) *
      zeta1 3 (26 + 26) (hf * s + hf * s) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact _) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hN : R.Eqv (normSq (Xi (hf * s))) ((normSq (hf * s) * (normSq (exp (-((hf * s) * ofR R.lpi))) *
      normSq (Gam 3 26 (hf * s) hq hw))) * normSq (zeta1 3 (26 + 26) (hf * s + hf * s) hc.1.1 hc.1.2)) :=
    R.eqv_trans (normSq_respects hX2) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))) (R.eqv_refl _)))
  -- the lower bound on `ξ`
  have hδre : R.Le (R.ofQ (invSucc 199)) (R.abs ((hf * s).re + -R.ofQ (invSucc 3))) := by
    refine R.le_trans ?_ (R.le_abs_self' _)
    refine R.le_trans ?_ (R.add_le_add hwr1 (R.le_refl _))
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 199)) (e2 := .const (invSucc 199)) fun v => Q.eqv_refl _)
      (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide : Q.Le (invSucc 199) (invSucc 187)))
        (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 187))
          (e2 := .add (.const (invSucc 3 + invSucc 187)) (.neg (.const (invSucc 3)))) fun v => by qr2)))
  have hlo : R.Le (R.ofQ (-invSucc 3)) (hf * s).re := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) hwr0
  have hxi := xi_A2print (δ := invSucc 199) (invSucc_nonneg _) (invSucc_anti (by decide)) hδre hlo hwr2 hwi2 hwi1
  have hxi' : R.Le (R.ofQ (invSucc pfxM)) (norm (Xi (hf * s))) := R.le_trans (R.ofQ_le pfx_qM) hxi
  have hA := one_le_nsq hxi'
  -- the upper bounds on the factors
  have hb1 : R.Le (normSq (hf * s)) (R.ofQ (mq (26 * 26))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 hw hw (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (pfx_mqmul _ _)))
  have hb2 : R.Le (normSq (exp (-((hf * s) * ofR R.lpi)))) (R.ofQ 1) := by
    have e : R.Eqv ((-((hf * s) * ofR R.lpi)).re + (-((hf * s) * ofR R.lpi)).re)
        (-((hf * s).re * R.lpi) + -((hf * s).re * R.lpi)) :=
      RE.eqv [(hf * s).re, (hf * s).im, R.lpi] (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
          (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
        (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 0) (.var 2)))) fun v => by qringc
    have hp : R.Le (R.ofQ 0) ((hf * s).re * R.lpi) := R.mul_nonneg hwr0 R.lpi_nonneg
    have hle : R.Le (-((hf * s).re * R.lpi) + -((hf * s).re * R.lpi)) (R.ofQ 0) := by
      have := R.add_le_add (R.neg_le_neg hp) (R.neg_le_neg hp)
      exact R.le_trans this (R.le_of_eqv (RE.eqv [] (e1 := .add (.neg (.const 0)) (.neg (.const 0))) (e2 := .const 0)
        fun v => by qr2))
    exact R.le_trans (R.le_of_eqv (normSq_exp _)) (R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv e) hle))
      (R.le_of_eqv R.exp_zero))
  have hb3 : R.Le (normSq (Gam 3 26 (hf * s) hq hw)) (R.ofQ (mq (GamB 3 26 * GamB 3 26))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 (Gam_le hq hw) (Gam_le hq hw) (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (R.le_of_eqv (pfx_mqmul _ _)))
  have hP : R.Le (normSq (hf * s) * (normSq (exp (-((hf * s) * ofR R.lpi))) * normSq (Gam 3 26 (hf * s) hq hw)))
      (R.ofQ (mq (26 * 26 * (GamB 3 26 * GamB 3 26)))) := by
    have h23 : R.Le (normSq (exp (-((hf * s) * ofR R.lpi))) * normSq (Gam 3 26 (hf * s) hq hw))
        (R.ofQ (mq (GamB 3 26 * GamB 3 26))) :=
      R.le_trans (rmul_le2 hb2 hb3 (R.ofQ_le (by decide)) (normSq_nonneg' _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 1) (.const (mq (GamB 3 26 * GamB 3 26)))) (e2 := .const (mq (GamB 3 26 * GamB 3 26)))
        fun v => by qr2))
    exact R.le_trans (rmul_le2 hb1 h23 (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (normSq_nonneg' _) (normSq_nonneg' _))) (R.le_of_eqv (pfx_mqmul _ _))
  have hfin := pfx_combB hA hN hP (normSq_nonneg' _)
  have hz := pfx_inv_norm (C := pfxKB) (pfx_KB1 _ _ pfx_GamB1) hfin
  have ews : Eqv (hf * s + hf * s) s :=
    ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (e2 := .var 0) fun v => by qrpr,
     RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))) (e2 := .var 1) fun v => by qrpr⟩
  exact R.le_trans hz (R.le_of_eqv (norm_respects (zeta1_resp hc.1.1 hc.1.2 hs hS ews)))

/-! ## The box: three cases -/

/-- The level of the prefix. -/
def pfxK : Nat := pfxKA + pfxKB + 1

theorem pfx_qN1 (P : Nat) : Q.Le (invSucc (2 * P + 1) + invSucc (4 * P + 3)) (invSucc P) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast; iring_nf
  have h : (0 : Int) ≤ (P : Int) * (P : Int) := Int.mul_nonneg (Int.natCast_nonneg P) (Int.natCast_nonneg P)
  iring_nf at h ⊢; omega

theorem pfx_qN2 (P : Nat) : Q.Le (invSucc (4 * P + 3)) (invSucc (2 * P + 1) + -invSucc (4 * P + 3)) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring_nf; omega

/-- **The lower bound on the boxes `n ≤ 46`**: `‖(s−1)ζ(s)‖ ≥ 1/(K+1)` on `Re s ≥ 1/2 + 1/(2m+2)`, `‖s‖ ≤ S + 4`. -/
theorem pfx_region {m S : Nat} (hm : m ≤ 46) (hSm : S ≤ 46) {s : Cx} (hs : ZStrip 2 s)
    (hS : R.Le (norm s) (R.ofQ (mq (S + 4)))) (hre : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re) :
    R.Le (R.ofQ (invSucc pfxK)) (norm (zeta1 2 (S + 4) s hs hS)) := by
  have h50 : R.Le (norm s) (R.ofQ (mq 50)) :=
    R.le_trans hS (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  have hre1 : R.Le (R.ofQ (invSucc 1 + invSucc 93)) s.re :=
    R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl _) (invSucc_anti (by omega : 2 * m + 1 ≤ 93))))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc (2 * m + 1)))
        (e2 := .add (.const (invSucc 1)) (.const (invSucc (2 * m + 1)))) fun _ => Q.eqv_refl _)) hre)
  have h1 : ZStrip 1 s := R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg _))) hre1
  by_cases hq : Q.Le (s.re.seq 99) ⟨122, 100, by decide⟩
  · have hre2 : R.Le s.re (R.ofQ ⟨5, 4, by decide⟩) :=
      R.le_trans (seq_hi' _ 99) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _))
        (by unfold Q.Le invSucc; decide)))
    by_cases hq2 : Q.Le ((norm (s + -ofR (R.ofQ 1))).seq (4 * pfxP0 + 3)) (invSucc (2 * pfxP0 + 1))
    · -- near `1`
      have hn : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc pfxP0)) :=
        R.le_trans (seq_hi' _ _) (R.ofQ_le (Q.le_trans (Q.add_le_add hq2 (Q.le_refl _)) (pfx_qN1 pfxP0)))
      exact R.le_trans (R.ofQ_le (invSucc_anti (by unfold pfxK; omega))) (pfx_caseC hs hS h1 h50 hn)
    · -- away from `1`
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq2)
      have hk : R.Le (R.ofQ (invSucc (4 * pfxP0 + 3))) (norm (s + -ofR (R.ofQ 1))) :=
        R.le_trans (R.ofQ_le (Q.le_trans (pfx_qN2 pfxP0) (Q.add_le_add hlt (Q.le_refl _)))) (seq_lo' _ _)
      exact R.le_trans (R.ofQ_le (invSucc_anti (by unfold pfxK; omega))) (pfx_caseB hs hS hre1 hre2 h50 hk)
  · -- right of `6/5`
    have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
    have h65 : R.Le (R.ofQ 1 + R.ofQ (invSucc 4)) s.re := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 4)))
        (e2 := .const (1 + invSucc 4)) fun _ => Q.eqv_refl _)) (R.le_trans ?_ (seq_lo' _ 99))
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (by unfold pfxK; omega))) (pfx_caseA hs hS h65)

/-! ## Quantitative completeness and the prefix -/

/-- **Quantitative completeness**: a lower bound `1/(k₀+1)` on `‖(s−1)ζ(s)‖` on the box `(m, S)` gives a pass at level
  `3k₀ + 2`. -/
theorem pfx_complete {m S k0 : Nat}
    (hk0 : ∀ (s : Cx) (hs : ZStrip 2 s) (hS : R.Le (norm s) (R.ofQ (mq (S + 4)))),
      R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re → R.Le (R.ofQ (invSucc k0)) (norm (zeta1 2 (S + 4) s hs hS))) :
    rhTestMS m S (3 * k0 + 2) = true := by
  refine tgt_all_of _ _ (fun i _ => tgt_all_of _ _ (fun l _ => ?_))
  unfold tgt_pt
  by_cases hl : l ≤ tgt_Nl S (3 * k0 + 2)
  · rw [dif_pos hl]
    have hre : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) (tgt_w m S (3 * k0 + 2) i l).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc (2 * m + 1))))
        (e2 := .const (lσL m)) fun _ => Q.eqv_refl _)) (R.clampQ_lo _ _ _)
    exact apTest_complete (hk0 (tgt_w m S (3 * k0 + 2) i l) (tgt_hs m S (3 * k0 + 2) i l) (tgt_hS hl) hre)
  · rw [dif_neg hl]

/-- The level of the verified prefix: `Kp = 3K + 2`. -/
def pfxKp : Nat := 3 * pfxK + 2

/-- **The verified prefix of the target**: the first 47 searches halt, at the explicit level `Kp`, unconditionally. -/
theorem rh_prefix : ∀ n, n ≤ 46 → rhTest n pfxKp = true := fun n hn =>
  pfx_complete (m := n) (S := n) (k0 := pfxK) (fun _ hs hS hre => pfx_region hn hn hs hS hre)

end Cx

end TDLean.Constructive
