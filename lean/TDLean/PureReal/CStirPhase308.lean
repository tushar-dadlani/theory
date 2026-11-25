/-
  TDLean.PureReal.CStirPhase308 -- **H208: the phase of `π^{−w}Γ(w)` on the critical line, with no axioms at all** (the
  parts of `TDLean.Constructive.CxStirPhase` the height-308 chain uses): the Stirling constant is a positive real
  (`C.stirC_real`, `C.cStir`); on the line `w = ¼ + it/2`, `π^{−w}Γ(w) = C e^{E(t)}` (`C.zGam_phase`), hence
  `Ξ(t) = −p(t) C e^{Re E}·(cos(Im E) Re ζ − sin(Im E) Im ζ)` (`C.xi_phase`), and `Re(e^{iB}ζ) ≤ 0 ⇒ Ξ(t) ≥ 0`,
  `Re(e^{iB}ζ) ≥ 0 ⇒ Ξ(t) ≤ 0` (`C.xi_nonneg_of_phase`, `C.xi_nonpos_of_phase`).

  Guards: `TDLean/Audit/PureRealWave248.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirAll308
import TDLean.PureReal.CHardyZ
import TDLean.PureReal.CTheta1
import TDLean.PureReal.CXiEval
import TDLean.PureReal.CThetaEval
import TDLean.PureReal.CCircle

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem ph_re_alg (p c : R) (E Z : C) :
    R.Eqv ((ofR (-p) * ((ofR c * cexp E) * Z)).re)
      (-(p * (c * R.exp E.re)) * (R.cos E.im * Z.re + -(R.sin E.im * Z.im))) := by
  have hX : Eqv (cexp E) ⟨R.exp E.re * R.cos E.im, R.exp E.re * R.sin E.im⟩ := ⟨cexp_re_eqv E, cexp_im_eqv E⟩
  refine R.eqv_trans (mul_respects (eqv_refl (ofR (-p))) (mul_respects (mul_respects (eqv_refl (ofR c)) hX) (eqv_refl Z))).1 ?_
  exact RE.eqvQ [p, c, R.exp (E).re, R.cos (E).im, R.sin (E).im, (Z).re, (Z).im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 3))) (.neg (.mul (.const 0) (.mul (.var 2) (.var 4))))) (.var 5)) (.neg (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 4))) (.mul (.const 0) (.mul (.var 2) (.var 3)))) (.var 6))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 3))) (.neg (.mul (.const 0) (.mul (.var 2) (.var 4))))) (.var 6)) (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 4))) (.mul (.const 0) (.mul (.var 2) (.var 3)))) (.var 5)))))))
    (e2 := (.mul (.neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.add (.mul (.var 3) (.var 5)) (.neg (.mul (.var 4) (.var 6))))))
    (by decide +kernel)

theorem rs_im_alg (z L1 L2 : C) :
    R.Eqv (((z + ofR (R.ofQ qhalf)) * (L1 + -L2) + -ofR (R.ofQ 1)).im)
      ((z.re + R.ofQ qhalf) * (L1.im + -L2.im) + z.im * (L1.re + -L2.re)) :=
  RE.eqvQ [(z).re, (z).im, (L1).re, (L1).im, (L2).re, (L2).im, R.ofQ qhalf]
      (e1 := (.add (.add (.mul (.add (.var 0) (.var 6)) (.add (.var 3) (.neg (.var 5)))) (.mul (.add (.var 1) (.const 0)) (.add (.var 2) (.neg (.var 4))))) (.neg (.const 0))))
      (e2 := (.add (.mul (.add (.var 0) (.var 6)) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
      (by decide +kernel)

theorem phs_im_alg (Z L : C) :
    R.Eqv (((Z + -ofR (R.ofQ qhalf)) * L + -Z).im)
      ((Z.re + -R.ofQ qhalf) * L.im + Z.im * L.re + -Z.im) :=
  RE.eqvQ [(Z).re, (Z).im, (L).re, (L).im, R.ofQ qhalf]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 3)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2))) (.neg (.var 1))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1))))
      (by decide +kernel)

theorem wl_im_alg (w : C) (l : R) :
    R.Eqv ((-(w * ofR l)).im)
      (-(w.im * l)) :=
  RE.eqvQ [(w).re, (w).im, l]
    (e1 := (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))
    (e2 := (.neg (.mul (.var 1) (.var 2))))
    (by decide +kernel)


theorem xp_re1s (v0 : Q) :
    Q.Eqv (-(v0)) ((-1) * (v0)) := by pring

theorem xp_re2s (v0 : Q) :
    Q.Eqv ((-1) * (v0)) (-(v0)) := by pring

theorem ss_neg_resp {a b : R} (h : R.Eqv a b) : R.Eqv (-a) (-b) :=
  R.eqv_trans (RE.eqv [a] (e1 := .neg (.var 0)) (e2 := .mul (.const (-1)) (.var 0)) fun v => xp_re1s (v 0))
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) h) (RE.eqv [b] (e1 := .mul (.const (-1)) (.var 0)) (e2 := .neg (.var 0)) fun v => xp_re2s (v 0)))

theorem ss_zero_add_zero : R.Eqv (R.ofQ 0 + R.ofQ 0) (R.ofQ 0) :=
  RE.eqvQ [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (by decide +kernel)

theorem neg_real {X : C} (h : R.Eqv X.im (R.ofQ 0)) : Eqv (-X) (ofR (-X.re)) :=
  ⟨R.eqv_refl _, R.eqv_trans (ss_neg_resp h) (RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel))⟩

/-! ## The Stirling constant is a positive real -/

/-- `Im log z = 0` for real `z`. -/
theorem log_im_real {z : C} (hz : R.PosBound z.re) (h : R.Eqv z.im (R.ofQ 0)) : R.Eqv (C.log z hz).im (R.ofQ 0) :=
  R.eqv_trans (R.arctan_respects (R.eqv_trans (R.mul_respects h (R.eqv_refl _))
    (RE.eqvQ [R.inv z.re hz] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (by decide +kernel)))) R.arctan_zero

/-- `Im r(z) = 0` for real `z`. -/
theorem rS_im_real {e : Nat} {z : C} (hz : R.Le (R.ofQ (invSucc e)) z.re) (h : R.Eqv z.im (R.ofQ 0)) :
    R.Eqv (rS z hz).im (R.ofQ 0) := by
  have h1 : R.Eqv (lz (z + ofR (R.ofQ 1)) (re_succ1 hz)).im (R.ofQ 0) :=
    log_im_real _ (R.eqv_trans (R.add_respects h (R.eqv_refl _)) ss_zero_add_zero)
  have h2 : R.Eqv (lz z hz).im (R.ofQ 0) := log_im_real _ h
  refine R.eqv_trans (rs_im_alg z _ _) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects h1 (ss_neg_resp h2)))
    (R.mul_respects h (R.eqv_refl _))) ?_
  exact RE.eqvQ [z.re, (lz (z + ofR (R.ofQ 1)) (re_succ1 hz)).re + -(lz z hz).re, R.ofQ qhalf]
      (e1 := .add (.mul (.add (.var 0) (.var 2)) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.var 1)))
      (e2 := .const 0)
      (by decide +kernel)

theorem wk_im (w : C) (k : Nat) : R.Eqv (wk w k).im w.im :=
  RE.eqvQ [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel)

theorem rk_im_real {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hw : R.Eqv w.im (R.ofQ 0)) (k : Nat) :
    R.Eqv (rk w hd k).im (R.ofQ 0) :=
  R.eqv_trans (rk_eqv hd k).2 (rS_im_real _ (R.eqv_trans (wk_im w k) hw))

theorem rhoS_im_real {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hw : R.Eqv w.im (R.ofQ 0)) : R.Eqv (rhoS w hd hZ).im (R.ofQ 0) :=
  dLim_im_zero (rk_dbound hd hZ) (rk_im_real hd hw)

/-- `Im φ(w) = (Re w − ½) Im log w + Im w · Re log w − Im w`. -/
theorem xp_re3s (v0 v1 v2 v3 : Q) :
    Q.Eqv ((((((v0) + (qn 0)) + (-(qhalf))) * (v3)) + (((v1) + (0)) * (v2))) + (-((v1) + (0)))) (((((v0) + (-(qhalf))) * (v3)) + ((v1) * (v2))) + (-(v1))) := by pring

theorem phk0_im {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    R.Eqv (phk w hd 0).im ((w.re + -R.ofQ qhalf) * (lzk w hd 0).im + w.im * (lzk w hd 0).re + -w.im) := by
  refine R.eqv_trans (phs_im_alg _ _) ?_
  exact RE.eqv [w.re, w.im, (lzk w hd 0).re, (lzk w hd 0).im]
    (e1 := .add (.add (.mul (.add (.add (.var 0) (.const (qn 0))) (.neg (.const qhalf))) (.var 3)) (.mul (.add (.var 1) (.const 0)) (.var 2)))
      (.neg (.add (.var 1) (.const 0))))
    (e2 := .add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1))) fun v => xp_re3s (v 0) (v 1) (v 2) (v 3)

theorem phk0_im_real {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hw : R.Eqv w.im (R.ofQ 0)) :
    R.Eqv (phk w hd 0).im (R.ofQ 0) := by
  have hL : R.Eqv (lzk w hd 0).im (R.ofQ 0) := log_im_real _ (R.eqv_trans (wk_im w 0) hw)
  refine R.eqv_trans (phk0_im hd) ?_
  refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) hL) (R.mul_respects hw (R.eqv_refl _)))
    (ss_neg_resp hw)) ?_
  exact RE.eqvQ [w.re + -R.ofQ qhalf, (lzk w hd 0).re] (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (.neg (.const 0)))
    (e2 := .const 0) (by decide +kernel)

/-- `Z₀ ≤ ‖Z₀ + 1‖`. -/
theorem hZ0g : R.Le (R.ofQ (qn Z0)) (n1 (gpt Z0)) := R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _)

/-- `Im Sx(Z₀ + 1) = 0`. -/
theorem Sx_gpt_im : R.Eqv (Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g).im (R.ofQ 0) :=
  R.eqv_trans (R.add_respects (phk0_im_real _ (gpt_im Z0)) (rhoS_im_real _ _ (gpt_im Z0))) ss_zero_add_zero

theorem gpt_eqv_ofR (n : Nat) : Eqv (gpt n) (ofR (R.ofQ (qn (n + 1)))) := ⟨gpt_re n, gpt_im n⟩

/-- **`Γ(n+1) = n!`** at the integer points. -/
theorem gam_gpt_fact (j : Nat) : ∀ n (hs : ZStrip j (gpt n)) (hS : R.Le (n1 (gpt n)) (R.ofQ (qn (n + 1)))),
    Eqv (Gam j (n + 1) (gpt n) hs hS) (ofR (R.ofQ (qn (fact n))))
  | 0, hs, hS => eqv_trans (Gam_one hs hS) (ofR_respects' (R.ofQ_eqv (by decide)))
  | n + 1, hs, hS => by
    refine eqv_trans (Gam_succ (gpt_re_ge j n) (gpt_norm_le n) hs hS)
      (eqv_trans (mul_respects (gpt_eqv_ofR n) (gam_gpt_fact j n _ _)) ?_)
    exact eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (qn_mul_eqv (n + 1) (fact n)))

/-- **The Stirling constant as a real**: `C = Z₀! · e^{−Re Sx(Z₀+1)}`. -/
abbrev cStir : R := R.ofQ (qn (fact Z0)) * R.exp (-(Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g).re)

theorem cStir_nonneg : R.Le (R.ofQ 0) cStir := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)

/-- **`stirC = cStir`**: the constant of Stirling's formula is a positive real. -/
theorem stirC_real : Eqv stirC (ofR cStir) := by
  have h1 := gam_gpt_fact (2 * 1 + 1) Z0 (gpt_re_ge (2 * 1 + 1) Z0) (gpt_norm_le Z0)
  have h2 : Eqv (cexp (-Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g)) (ofR (R.exp (-(Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g).re))) :=
    eqv_trans (cexp_respects (neg_real Sx_gpt_im)) (cexp_ofR _)
  exact eqv_trans (mul_respects h1 h2) (eqv_symm (ofR_mul' _ _))

/-! ## The phase on the critical line -/

/-- `Re w = ¼ ≥ 1/(2·1+2)` on the line. -/
theorem wLine_hd (t : R) : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (wLine t).re := (FD_gd (wFD t)).1

/-- **The exponent of the Gamma factor on the line**: `E(t) = −w log π + φ(w) + ρ(w)`, `w = ¼ + it/2`. -/
abbrev phE (t : R) : C := -(wLine t * ofR R.lpi) + (phk (wLine t) (wLine_hd t) 0 + rhoA (wLine_hd t))

/-- **`π^{−w}Γ(w) = C · e^{E(t)}`.** -/
theorem zGam_phase (t : R) : Eqv (zGam t) (ofR cStir * cexp (phE t)) := by
  have hs := stirling_all (j := 1) (wLine_hd t) (FD_gd (wFD t)).2
  refine eqv_trans (mul_respects (eqv_refl (cexp (-(wLine t * ofR R.lpi)))) (eqv_trans hs (mul_respects stirC_real (eqv_refl _)))) ?_
  exact eqv_trans (stir_lcomm_alg _ _ _) (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (eqv_symm (cexp_add _ _))))

/-- **`Ξ(t) = −p(t)·C·e^{Re E}·(cos(Im E)·Re ζ − sin(Im E)·Im ζ)`**, `ζ = ζ(½ + it)`. -/
theorem xi_phase (t : R) : R.Eqv (RXi t)
    (-(pT t * (cStir * R.exp (phE t).re)) * (R.cos (phE t).im * (zLine t).re + -(R.sin (phE t).im * (zLine t).im))) := by
  have h := eqv_trans (Xi_zGam t) (mul_respects (eqv_refl (ofR (-pT t))) (mul_respects (zGam_phase t) (eqv_refl (zLine t))))
  exact R.eqv_trans h.1 (ph_re_alg (pT t) cStir (phE t) (zLine t))

theorem phK_nonneg (t : R) : R.Le (R.ofQ 0) (pT t * (cStir * R.exp (phE t).re)) :=
  R.mul_nonneg (R.le_trans (R.ofQ_le (Q.invSucc_nonneg 7)) (pT_ge t)) (R.mul_nonneg cStir_nonneg (R.exp_nonneg _))

/-- The rotated real part `cos(Im E)·Re ζ − sin(Im E)·Im ζ = Re(e^{i Im E} ζ(½+it))`. -/
abbrev phX (t : R) : R := R.cos (phE t).im * (zLine t).re + -(R.sin (phE t).im * (zLine t).im)

/-- **`Re(e^{iB}ζ) ≤ 0 ⇒ Ξ(t) ≥ 0`.** -/
theorem xi_nonneg_of_phase (t : R) (h : R.Le (phX t) (R.ofQ 0)) : R.Le (R.ofQ 0) (RXi t) := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (xi_phase t))
  have hn : R.Le (R.ofQ 0) (-phX t) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel))) (R.neg_le_neg h)
  refine R.le_trans (R.mul_nonneg (phK_nonneg t) hn) (R.le_of_eqv ?_)
  exact RE.eqvQ [pT t * (cStir * R.exp (phE t).re), phX t] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1))
    (by decide +kernel)

/-- **`Re(e^{iB}ζ) ≥ 0 ⇒ Ξ(t) ≤ 0`.** -/
theorem xi_nonpos_of_phase (t : R) (h : R.Le (R.ofQ 0) (phX t)) : R.Le (RXi t) (R.ofQ 0) := by
  refine R.le_of_eqv_of_le (xi_phase t) ?_
  have hp : R.Le (R.ofQ 0) (pT t * (cStir * R.exp (phE t).re) * phX t) := R.mul_nonneg (phK_nonneg t) h
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [pT t * (cStir * R.exp (phE t).re), phX t]
    (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) (by decide +kernel))) ?_
  exact R.le_trans (R.neg_le_neg hp) (R.le_of_eqv (RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)))

/-- **The phase `B(t) = Im E(t)`**: `−(t/2) log π + Im φ(w) + Im ρ(w)`. -/
theorem phE_im (t : R) : R.Eqv (phE t).im
    (-(R.ofQ (invSucc 1) * t * R.lpi) + ((phk (wLine t) (wLine_hd t) 0).im + (rhoA (wLine_hd t)).im)) :=
  R.add_respects (wl_im_alg _ _) (R.eqv_refl _)

end C

end TDLean.PureReal
