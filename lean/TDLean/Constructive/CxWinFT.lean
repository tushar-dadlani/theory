/-
  TDLean.Constructive.CxWinFT -- **W1160: the prime, `log π` and pole terms of the shifted weight `cos(uz)·ĝ` in
  closed form, for every real `u`** (move 18, the sliding-window form).

  * `Cx.cw_le_stable`, `Cx.cw_eqv_stable`, `Cx.cw_cx_stable`: order and equality of reals (and of complex numbers)
    are stable under double negation; `Cx.cw_sgn`: `¬¬(0 ≤ x ∨ x ≤ 0)`.
  * **`Cx.cw_ft`**: `∫ ĝ(x+i)e^{iv(x+i)} dx = 2π·g(v)` for **every** real `v` (no sign data: the tower's `spline_ft`
    needs the signs of `v + k`, `k = 0, ±1, ±2`, which are not decidable; the conclusion is ¬¬-stable).
  * `Cx.cw_line_pt`: `cos(uz)·ĝ(z)·e^{iLz} = ½(ĝ(z)e^{i(L+u)z} + ĝ(z)e^{i(L−u)z})`; `Cx.cw_lineA`.
  * **`Cx.primeW u m`** `= Λ(n)·n^{−1/2}·(π/2)·(g(log n + u) + g(log n − u))` (`n = m + 1`, real) and
    **`Cx.cw_prime : gwPrimeT (qAdm u) m = primeW u m`**.
  * **`Cx.cw_int0 : gwInt0 (qAdm u) = (π/2)(g(u) + g(−u))`**, so `gwLogPi (qAdm u) = −log π·(π/2)(g(u) + g(−u))`
    (`Cx.cw_logpi`).
  * **`Cx.poleW u`** `= π·(cosh(u/2)·ĝ(i/2) + cosh(u/2)·ĝ(−i/2))` with `ĝ(±i/2)` in the closed form of `Cx.spH_zp/zm`
    (`16(6 − 4(e^{½} + e^{−½}) + e + e^{−1})`, about `1.042453`), and **`Cx.cw_pole : gwPole (qAdm u) = poleW u`**.

  Units: Lean (`qSh = π·q`). These are explicit-formula terms; nothing here bears on RH. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShift
import TDLean.Constructive.CxSpecClosed1
import TDLean.Constructive.CxWeilPrime

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Double-negation stability -/

theorem cw_le_stable {x y : R} (h : ¬¬ R.Le x y) : R.Le x y :=
  R.le_of_not_lt fun hlt => h fun hle => R.not_lt_of_le hle hlt

theorem cw_eqv_stable {x y : R} (h : ¬¬ R.Eqv x y) : R.Eqv x y :=
  R.le_antisymm (cw_le_stable fun n => h fun e => n (R.le_of_eqv e))
    (cw_le_stable fun n => h fun e => n (R.le_of_eqv (R.eqv_symm e)))

theorem cw_cx_stable {a b : Cx} (h : ¬¬ Eqv a b) : Eqv a b :=
  ⟨cw_eqv_stable fun n => h fun e => n e.1, cw_eqv_stable fun n => h fun e => n e.2⟩

/-- **`¬¬(0 ≤ x ∨ x ≤ 0)`** (constructively valid). -/
theorem cw_sgn (x : R) : ¬¬ (R.Le (R.ofQ 0) x ∨ R.Le x (R.ofQ 0)) := fun h =>
  h (Or.inr (R.le_of_not_lt fun hlt => h (Or.inl (R.le_of_lt hlt))))

/-! ## The spline transform at every real frequency -/

/-- **`∫ ĝ(x+i)e^{iv(x+i)} dx = 2π·g(v)` for every real `v`.** -/
theorem cw_ft {v : R} {Bv : Nat} (hv : R.Le (R.abs v) (R.ofQ (mq Bv))) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (hLine v) ω) (hD : TDecay (hLine v) K) :
    Eqv (LInt (hLine v) hU hD) (ofR (R.ofQ (mq 2) * R.pi * gSpl v)) :=
  cw_cx_stable fun hn => cw_sgn v fun s0 => cw_sgn _ fun s1 => cw_sgn _ fun s2 => cw_sgn _ fun s3 => cw_sgn _ fun s4 =>
    hn (spline_ft hv s0 s1 s2 s3 s4 hU hD)

/-! ## The shifted weight on the line `Im z = 1` -/

theorem cw_negc (u : R) (z : Cx) : Eqv (-cIm u * z) (cIm (-u) * z) :=
  ⟨RE.eqv [u, z.re, z.im]
    (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.var 1))
      (.neg (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.var 2))))
    (e2 := .add (.mul (.add (.mul (.const 0) (.neg (.var 0))) (.neg (.mul (.const 1) (.const 0)))) (.var 1))
      (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.neg (.var 0)))) (.var 2)))) fun v => by qrc,
   RE.eqv [u, z.re, z.im]
    (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.var 2))
      (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.var 1)))
    (e2 := .add (.mul (.add (.mul (.const 0) (.neg (.var 0))) (.neg (.mul (.const 1) (.const 0)))) (.var 2))
      (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.neg (.var 0)))) (.var 1))) fun v => by qrc⟩

theorem cw_shiftP (u L : R) (z : Cx) : Eqv (paE (cIm u) z * eIm L z) (eIm (L + u) z) :=
  eqv_trans (mul_respects (eqv_symm (paE_eqv _ _)) (eqv_refl _)) (sp_shift L u z)

theorem cw_shiftM (u L : R) (z : Cx) : Eqv (paE (-cIm u) z * eIm L z) (eIm (L + -u) z) :=
  eqv_trans (mul_respects (eqv_trans (eqv_symm (paE_eqv _ _)) (exp_respects (cw_negc u z))) (eqv_refl _))
    (sp_shift L (-u) z)

theorem cw_alg (P M S E T E1 E2 : Cx) (hS : Eqv S T) (h1 : Eqv (P * E) E1) (h2 : Eqv (M * E) E2) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (P + M) * S * E) (ofR (R.ofQ (invSucc 1)) * (T * E1 + T * E2)) := by
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (add_respects (mul_respects hS h1) (mul_respects hS h2)))
  exact CE.eqv [P, M, S, E] (e1 := .mul (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.var 2)) (.var 3))
    (e2 := .mul (.const (invSucc 1)) (.add (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.var 2) (.mul (.var 1) (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **`cos(uz)·ĝ(z)·e^{iLz} = ½(ĝ(z)e^{i(L+u)z} + ĝ(z)e^{i(L−u)z})`** on `Im z = 1`. -/
theorem cw_line_pt (u L w : R) :
    Eqv (hLineA (qAdm u) L w) (ofR (R.ofQ (invSucc 1)) * (hLine (L + u) w + hLine (L + -u) w)) :=
  cw_alg _ _ _ _ _ _ _ (spH_S0_eq _) (cw_shiftP u L _) (cw_shiftM u L _)

theorem cw_abs_add {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (hb : R.Le (R.abs b) (R.ofQ (mq B))) :
    R.Le (R.abs (a + b)) (R.ofQ (mq (A + B))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv (mq_add _ _)))

theorem cw_abs_p {L u : R} {BL : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq BL))) :
    R.Le (R.abs (L + u)) (R.ofQ (mq (BL + R.bound u))) := cw_abs_add hL (R.abs_le_bound u)

theorem cw_abs_m {L u : R} {BL : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq BL))) :
    R.Le (R.abs (L + -u)) (R.ofQ (mq (BL + R.bound u))) :=
  cw_abs_add hL (R.le_trans (R.le_of_eqv (R.abs_neg_eqv u)) (R.abs_le_bound u))

/-- Line data of the combination. -/
def cwc_loc (u : R) {L : R} {BL : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq BL))) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun w => ofR (R.ofQ (invSucc 1)) * (hLine (L + u) w + hLine (L + -u) w)) ω :=
  ⟨_, locuc_cmul _ (locuc_add (hl_loc (cw_abs_p (u := u) hL)).2 (hl_loc (cw_abs_m (u := u) hL)).2)⟩

def cwc_dec (u : R) {L : R} {BL : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq BL))) :
    (K : Nat) ×' TDecay (fun w => ofR (R.ofQ (invSucc 1)) * (hLine (L + u) w + hLine (L + -u) w)) K :=
  ⟨_, decay_cmul _ (tdecay_add' (hl_dec (cw_abs_p (u := u) hL)).2 (hl_dec (cw_abs_m (u := u) hL)).2)⟩

/-- Line data of `cos(uz)·ĝ(z)·e^{iLz}`. -/
def cwl_loc (u : R) {L : R} {BL : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq BL))) :
    (ω : Nat → Nat → Nat) ×' LocUC (hLineA (qAdm u) L) ω :=
  ⟨_, locuc_congr (fun w => eqv_symm (cw_line_pt u L w)) (cwc_loc u hL).2⟩

def cwl_dec (u : R) {L : R} {BL : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq BL))) :
    (K : Nat) ×' TDecay (hLineA (qAdm u) L) K :=
  ⟨_, decay_congr (fun w => eqv_symm (cw_line_pt u L w)) (cwc_dec u hL).2⟩

theorem cw_half2 (P g1 g2 : R) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq 2) * P * g1) + ofR (R.ofQ (mq 2) * P * g2))) (ofR (P * (g1 + g2))) :=
  ⟨RE.eqv [P, g1, g2]
    (e1 := .add (.mul (.const (invSucc 1)) (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1))
      (.mul (.mul (.const (mq 2)) (.var 0)) (.var 2)))) (.neg (.mul (.const 0) (.add (.const 0) (.const 0)))))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qrc,
   RE.eqv [P, g1, g2]
    (e1 := .add (.mul (.const (invSucc 1)) (.add (.const 0) (.const 0))) (.mul (.const 0)
      (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.mul (.mul (.const (mq 2)) (.var 0)) (.var 2)))))
    (e2 := .const 0) fun v => by qrc⟩

/-- **`∫ cos(uz)ĝ(z)e^{iLz} dx = π·(g(L + u) + g(L − u))`** on `Im z = 1`, every real `u`, `L`. -/
theorem cw_lineA (u : R) {L : R} {BL : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq BL))) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (hLineA (qAdm u) L) ω) (hD : TDecay (hLineA (qAdm u) L) K) :
    Eqv (LInt (hLineA (qAdm u) L) hU hD) (ofR (R.pi * (gSpl (L + u) + gSpl (L + -u)))) := by
  have h1 := cw_abs_p (u := u) hL
  have h2 := cw_abs_m (u := u) hL
  have U1 := (hl_loc h1).2
  have D1 := (hl_dec h1).2
  have U2 := (hl_loc h2).2
  have D2 := (hl_dec h2).2
  have U12 := locuc_add U1 U2
  have D12 := tdecay_add' D1 D2
  have c1 := LInt_congr hU hD (cwc_loc u hL).2 (cwc_dec u hL).2 (cw_line_pt u L)
  have c2 := LInt_cmul (ofR (R.ofQ (invSucc 1))) U12 D12 (cwc_loc u hL).2 (cwc_dec u hL).2
  have c3 := LInt_add' U1 D1 U2 D2 U12 D12
  refine eqv_trans c1 (eqv_trans c2 (eqv_trans (mul_respects (eqv_refl _) (eqv_trans c3
    (add_respects (cw_ft h1 U1 D1) (cw_ft h2 U2 D2)))) (cw_half2 _ _ _)))

/-! ## The prime terms -/

/-- **The prime term of `cos(uz)·ĝ`** (real): `Λ(n)·e^{−log n/2}·½·π·(g(log n + u) + g(log n − u))`, `n = m + 1`. -/
abbrev primeW (u : R) (m : Nat) : R :=
  R.vonM (m + 1) * (R.exp (-(R.lnat m * R.ofQ (invSucc 1))) *
    (R.ofQ (invSucc 1) * (R.pi * (gSpl (R.lnat m + u) + gSpl (R.lnat m + -u)))))

theorem cw_ofR4 (a b c d : R) : Eqv (ofR a * (ofR b * (ofR c * ofR d))) (ofR (a * (b * (c * d)))) :=
  ⟨RE.eqv [a, b, c, d]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 3)))))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 3))))
        (.mul (.const 0) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) fun v => by qrc,
   RE.eqv [a, b, c, d]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 3))))
        (.mul (.const 0) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))))
      (.mul (.const 0) (.add (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 3))))))))
    (e2 := .const 0) fun v => by qrc⟩

/-- **`gwPrimeT (qAdm u) m = Λ(n)n^{−1/2}·(π/2)·(g(log n + u) + g(log n − u))`** for every real `u`. -/
theorem cw_prime (u : R) (m : Nat) : Eqv (gwPrimeT (qAdm u) m) (ofR (primeW u m)) := by
  have hL := lnat_absB m
  refine eqv_trans (gwPrimeT_line (qAdm u) m (cwl_loc u hL).2 (cwl_dec u hL).2) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (cw_lineA u hL _ _)))) (cw_ofR4 _ _ _ _)

/-! ## The `log π` term -/

theorem gspl_resp {a b : R} (h : R.Eqv a b) : R.Eqv (gSpl a) (gSpl b) := by
  have k : ∀ c : R, R.Eqv (mneg (a + c)) (mneg (b + c)) := fun c => mneg_resp' (R.add_respects h (R.eqv_refl c))
  have s : ∀ {x y : R}, R.Eqv x y → R.Eqv (spCub x) (spCub y) := fun e =>
    R.mul_respects (R.neg_respects (R.mul_respects (R.mul_respects e e) e)) (R.eqv_refl _)
  exact R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (s (mneg_resp' h)))
    (R.mul_respects (R.eqv_refl _) (s (k _)))) (R.mul_respects (R.eqv_refl _) (s (k _)))) (s (k _))) (s (k _))

theorem cw_zadd (u : R) : R.Eqv (R.lnat 0 + u) u :=
  R.eqv_trans (R.add_respects R.lnat_zero (R.eqv_refl u)) (RE.eqv [u] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
    fun v => by qrc)

theorem cw_int0_alg (P a b : R) : Eqv (ofR (R.ofQ (invSucc 1)) * ofR (P * (a + b)))
    (ofR (R.ofQ (invSucc 1) * (P * (a + b)))) :=
  ⟨RE.eqv [P, a, b] (e1 := .add (.mul (.const (invSucc 1)) (.mul (.var 0) (.add (.var 1) (.var 2))))
      (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.const (invSucc 1)) (.mul (.var 0) (.add (.var 1) (.var 2))))
      fun v => by qrc,
   RE.eqv [P, a, b] (e1 := .add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.mul (.var 0) (.add (.var 1) (.var 2)))))
      (e2 := .const 0) fun v => by qrc⟩

/-- **`gwInt0 (qAdm u) = (π/2)·(g(u) + g(−u))`** for every real `u`. -/
theorem cw_int0 (u : R) :
    Eqv (gwInt0 (qAdm u)) (ofR (R.ofQ (invSucc 1) * (R.pi * (gSpl u + gSpl (-u))))) := by
  have hU := locuc_congr (gw1_pt (qAdm u)) (gw0_loc (qAdm u)).2
  have hD := decay_congr (gw1_pt (qAdm u)) (gw0_dec (qAdm u))
  have c1 := LInt_congr (gw0_loc (qAdm u)).2 (gw0_dec (qAdm u)) hU hD (gw1_pt (qAdm u))
  have hL := lnat_absB 0
  have v := cw_lineA u hL (cwl_loc u hL).2 (cwl_dec u hL).2
  refine eqv_trans c1 (eqv_trans (gwP_line (qAdm u) 0 hU hD (cwl_loc u hL).2 (cwl_dec u hL).2)
    (eqv_trans (sp_int0_alg _ _ spc_e0) ?_))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans v (ofR_respR (R.mul_respects (R.eqv_refl _)
    (R.add_respects (gspl_resp (cw_zadd u)) (gspl_resp (cw_zadd (-u)))))))) (cw_int0_alg _ _ _)

/-- **`gwLogPi (qAdm u) = −log π·(π/2)·(g(u) + g(−u))`.** -/
theorem cw_logpi (u : R) :
    Eqv (gwLogPi (qAdm u)) (-(ofR R.lpi * ofR (R.ofQ (invSucc 1) * (R.pi * (gSpl u + gSpl (-u)))))) :=
  neg_respects (mul_respects (eqv_refl _) (cw_int0 u))

/-! ## The pole term -/

/-- `e^{w} = e^{Re w}` when `Im w = 0`. -/
theorem cw_exp_real {w : Cx} {x : R} (hr : R.Eqv w.re x) (hi : R.Eqv w.im (R.ofQ 0)) : Eqv (exp w) (ofR (R.exp x)) :=
  ⟨R.eqv_trans (R.mul_respects (R.exp_respects hr) (R.eqv_trans (R.cos_respects hi) R.cos_zero))
      (RE.eqv [R.exp x] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc),
   R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.sin_respects hi) R.sin_zero))
      (RE.eqv [R.exp w.re] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qrc)⟩

/-- `cosh(u/2)` as `½(e^{−u/2} + e^{u/2})`. -/
abbrev chW (u : R) : R := R.ofQ (invSucc 1) * (R.exp (-(u * R.ofQ (invSucc 1))) + R.exp (u * R.ofQ (invSucc 1)))

theorem cw_cos_alg (a b : R) : Eqv (ofR (R.ofQ (invSucc 1)) * (ofR a + ofR b)) (ofR (R.ofQ (invSucc 1) * (a + b))) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.neg (.mul (.const 0) (.add (.const 0)
      (.const 0))))) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) fun v => by qrc,
   RE.eqv [a, b] (e1 := .add (.mul (.const (invSucc 1)) (.add (.const 0) (.const 0))) (.mul (.const 0) (.add (.var 0) (.var 1))))
      (e2 := .const 0) fun v => by qrc⟩

/-- **`cos(u·i/2) = cosh(u/2)`.** -/
theorem cw_cos_zp (u : R) : Eqv (qsCos u zp) (ofR (chW u)) := by
  have e1 : Eqv (paE (cIm u) zp) (ofR (R.exp (-(u * R.ofQ (invSucc 1))))) :=
    eqv_trans (eqv_symm (paE_eqv _ _)) (cw_exp_real
      (RE.eqv [u] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.const 0))
        (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.const (invSucc 1)))))
        (e2 := .neg (.mul (.var 0) (.const (invSucc 1)))) fun v => by qrc)
      (RE.eqv [u] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.const (invSucc 1)))
        (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.const 0)))
        (e2 := .const 0) fun v => by qrc))
  have e2 : Eqv (paE (-cIm u) zp) (ofR (R.exp (u * R.ofQ (invSucc 1)))) :=
    eqv_trans (eqv_symm (paE_eqv _ _)) (cw_exp_real
      (RE.eqv [u] (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.const 0))
        (.neg (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.const (invSucc 1)))))
        (e2 := .mul (.var 0) (.const (invSucc 1))) fun v => by qrc)
      (RE.eqv [u] (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.const (invSucc 1)))
        (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.const 0)))
        (e2 := .const 0) fun v => by qrc))
  exact eqv_trans (mul_respects (eqv_refl _) (add_respects e1 e2)) (cw_cos_alg _ _)

/-- `½(e^{u/2} + e^{−u/2})`. -/
abbrev chWm (u : R) : R := R.ofQ (invSucc 1) * (R.exp (u * R.ofQ (invSucc 1)) + R.exp (-(u * R.ofQ (invSucc 1))))

/-- **`cos(−u·i/2) = cosh(u/2)`.** -/
theorem cw_cos_zm (u : R) : Eqv (qsCos u zm) (ofR (chWm u)) := by
  have e1 : Eqv (paE (cIm u) zm) (ofR (R.exp (u * R.ofQ (invSucc 1)))) :=
    eqv_trans (eqv_symm (paE_eqv _ _)) (cw_exp_real
      (RE.eqv [u] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.const 0))
        (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.const (-invSucc 1)))))
        (e2 := .mul (.var 0) (.const (invSucc 1))) fun v => by qrc)
      (RE.eqv [u] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.const (-invSucc 1)))
        (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.const 0)))
        (e2 := .const 0) fun v => by qrc))
  have e2 : Eqv (paE (-cIm u) zm) (ofR (R.exp (-(u * R.ofQ (invSucc 1))))) :=
    eqv_trans (eqv_symm (paE_eqv _ _)) (cw_exp_real
      (RE.eqv [u] (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.const 0))
        (.neg (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.const (-invSucc 1)))))
        (e2 := .neg (.mul (.var 0) (.const (invSucc 1)))) fun v => by qrc)
      (RE.eqv [u] (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.const (-invSucc 1)))
        (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.const 0)))
        (e2 := .const 0) fun v => by qrc))
  exact eqv_trans (mul_respects (eqv_refl _) (add_respects e1 e2)) (cw_cos_alg _ _)

/-- `ĝ(i/2)` in closed form (`Cx.spH_zp`). -/
abbrev ghP : R := R.ofQ (mq 16) * (spChP S0.L + R.ofQ (-(spM0q S0.L * mq 2)))

/-- `ĝ(−i/2)` in closed form (`Cx.spH_zm`). -/
abbrev ghM : R := R.ofQ (mq 16) * (spChM S0.L + R.ofQ (-(spM0q S0.L * mq 2)))

/-- **The pole term of `cos(uz)·ĝ`** (real): `π·(cosh(u/2)ĝ(i/2) + cosh(u/2)ĝ(−i/2))`. -/
abbrev poleW (u : R) : R := R.pi * (chW u * ghP + chWm u * ghM)

theorem cw_pole_alg (p a b c d : R) : Eqv (ofR p * (ofR a * ofR b + ofR c * ofR d)) (ofR (p * (a * b + c * d))) :=
  ⟨RE.eqv [p, a, b, c, d]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.var 3) (.var 4)) (.neg (.mul (.const 0) (.const 0))))))
      (.neg (.mul (.const 0) (.add (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2)))
        (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 4)))))))
    (e2 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4)))) fun v => by qrc,
   RE.eqv [p, a, b, c, d]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2)))
        (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 4)))))
      (.mul (.const 0) (.add (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.var 3) (.var 4)) (.neg (.mul (.const 0) (.const 0)))))))
    (e2 := .const 0) fun v => by qrc⟩

/-- **`gwPole (qAdm u) = π·cosh(u/2)·(ĝ(i/2) + ĝ(−i/2))`** for every real `u`. -/
theorem cw_pole (u : R) : Eqv (gwPole (qAdm u)) (ofR (poleW u)) := by
  refine eqv_trans (gwPole_val (qAdm u)) ?_
  have a0 : Eqv (adW (qAdm u) (ctr 0 0)) (qsCos u zp * spH S0.L zp) := adW_c0 (qAdm u)
  have a1 : Eqv (adW (qAdm u) (ctr hfQ 0)) (qsCos u zm * spH S0.L zm) := adW_c1 (qAdm u)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_trans a0 (mul_respects (cw_cos_zp u) (spH_zp S0)))
    (eqv_trans a1 (mul_respects (cw_cos_zm u) (spH_zm S0))))) (cw_pole_alg _ _ _ _ _)

end Cx

end TDLean.Constructive
