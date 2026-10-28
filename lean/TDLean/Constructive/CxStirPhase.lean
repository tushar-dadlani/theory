/-
  TDLean.Constructive.CxStirPhase -- **the phase of `π^{−w}Γ(w)` on the critical line**: the sign of `Ξ(t)` is the
  sign of `−Re(e^{iB(t)} ζ(½ + it))`.

  * The constant of Stirling's formula is a positive real: at the reference point `Z₀ + 1` the logarithms, `r`, the
    series `ρ` and `φ` are real (`Cx.log_im_real`, `Cx.rS_im_real`, `Cx.rhoS_im_real`, `Cx.phk0_im_real`,
    `Cx.Sx_gpt_im`), and `Γ(n+1) = n!` (`Cx.gam_gpt_fact`), so **`stirC = Z₀! e^{−Re Sx(Z₀+1)}`** (`Cx.stirC_real`,
    `Cx.cStir`).
  * On the line `w = ¼ + it/2`: **`π^{−w}Γ(w) = C e^{E(t)}`** with `E(t) = −w log π + φ(w) + ρ(w)` (`Cx.zGam_phase`,
    from `Cx.stirling_all`), hence **`Ξ(t) = −p(t) C e^{Re E}·(cos(Im E) Re ζ − sin(Im E) Im ζ)`** (`Cx.xi_phase`), and
    **`Re(e^{iB}ζ) ≤ 0 ⇒ Ξ(t) ≥ 0`, `Re(e^{iB}ζ) ≥ 0 ⇒ Ξ(t) ≤ 0`** (`Cx.xi_nonneg_of_phase`, `Cx.xi_nonpos_of_phase`),
    `B = Im E(t) = −(t/2) log π + Im φ(w) + Im ρ(w)` (`Cx.phE_im`, `Cx.phk0_im`), i.e. `−θ(t)` up to the sign
    convention: `Z(t) = e^{iθ}ζ(½+it)`.
  So a certificate for the sign of `Z(t)` is: rational bounds on `B(t)` (the logarithm and arctangent of `Cx.phk0_im`,
  `|Im ρ| ≤ rhoBd`) and a box for `ζ(½ + it)` (Euler–Maclaurin, `Cx.emtail_tay`) -- the next waves.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirAll
import TDLean.Constructive.CxHardyZ
import TDLean.Constructive.CxTheta1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ph_re_alg (p c : R) (E Z : Cx) :
    R.Eqv ((ofR (-p) * ((ofR c * exp E) * Z)).re)
      (-(p * (c * R.exp E.re)) * (R.cos E.im * Z.re + -(R.sin E.im * Z.im))) :=
  RE.eqv [p, c, R.exp (E).re, R.cos (E).im, R.sin (E).im, (Z).re, (Z).im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 3))) (.neg (.mul (.const 0) (.mul (.var 2) (.var 4))))) (.var 5)) (.neg (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 4))) (.mul (.const 0) (.mul (.var 2) (.var 3)))) (.var 6))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 3))) (.neg (.mul (.const 0) (.mul (.var 2) (.var 4))))) (.var 6)) (.mul (.add (.mul (.var 1) (.mul (.var 2) (.var 4))) (.mul (.const 0) (.mul (.var 2) (.var 3)))) (.var 5)))))))
    (e2 := (.mul (.neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.add (.mul (.var 3) (.var 5)) (.neg (.mul (.var 4) (.var 6))))))
    fun v => by qrh2

theorem rs_im_alg (z L1 L2 : Cx) :
    R.Eqv (((z + ofR (R.ofQ qhalf)) * (L1 + -L2) + -ofR (R.ofQ 1)).im)
      ((z.re + R.ofQ qhalf) * (L1.im + -L2.im) + z.im * (L1.re + -L2.re)) :=
  RE.eqv [(z).re, (z).im, (L1).re, (L1).im, (L2).re, (L2).im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.const qhalf)) (.add (.var 3) (.neg (.var 5)))) (.mul (.add (.var 1) (.const 0)) (.add (.var 2) (.neg (.var 4))))) (.neg (.const 0))))
    (e2 := (.add (.mul (.add (.var 0) (.const qhalf)) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
    fun v => by qrh2

theorem phs_im_alg (Z L : Cx) :
    R.Eqv (((Z + -ofR (R.ofQ qhalf)) * L + -Z).im)
      ((Z.re + -R.ofQ qhalf) * L.im + Z.im * L.re + -Z.im) :=
  RE.eqv [(Z).re, (Z).im, (L).re, (L).im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 3)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2))) (.neg (.var 1))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1))))
    fun v => by qrh2

theorem wl_im_alg (w : Cx) (l : R) :
    R.Eqv ((-(w * ofR l)).im)
      (-(w.im * l)) :=
  RE.eqv [(w).re, (w).im, l]
    (e1 := (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))
    (e2 := (.neg (.mul (.var 1) (.var 2))))
    fun v => by qrh2


theorem ss_neg_resp {a b : R} (h : R.Eqv a b) : R.Eqv (-a) (-b) :=
  R.eqv_trans (RE.eqv [a] (e1 := .neg (.var 0)) (e2 := .mul (.const (-1)) (.var 0)) fun v => by qrh2)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) h) (RE.eqv [b] (e1 := .mul (.const (-1)) (.var 0)) (e2 := .neg (.var 0)) fun v => by qrh2))

theorem ss_zero_add_zero : R.Eqv (R.ofQ 0 + R.ofQ 0) (R.ofQ 0) :=
  RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by qrh2

theorem neg_real {X : Cx} (h : R.Eqv X.im (R.ofQ 0)) : Eqv (-X) (ofR (-X.re)) :=
  ⟨R.eqv_refl _, R.eqv_trans (ss_neg_resp h) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by qrh2)⟩

/-! ## The Stirling constant is a positive real -/

/-- `Im log z = 0` for real `z`. -/
theorem log_im_real {z : Cx} (hz : R.PosBound z.re) (h : R.Eqv z.im (R.ofQ 0)) : R.Eqv (Cx.log z hz).im (R.ofQ 0) :=
  R.eqv_trans (R.arctan_respects (R.eqv_trans (R.mul_respects h (R.eqv_refl _))
    (RE.eqv [R.inv z.re hz] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qrh2))) R.arctan_zero

/-- `Im r(z) = 0` for real `z`. -/
theorem rS_im_real {e : Nat} {z : Cx} (hz : R.Le (R.ofQ (invSucc e)) z.re) (h : R.Eqv z.im (R.ofQ 0)) :
    R.Eqv (rS z hz).im (R.ofQ 0) := by
  have h1 : R.Eqv (lz (z + ofR (R.ofQ 1)) (re_succ1 hz)).im (R.ofQ 0) :=
    log_im_real _ (R.eqv_trans (R.add_respects h (R.eqv_refl _)) ss_zero_add_zero)
  have h2 : R.Eqv (lz z hz).im (R.ofQ 0) := log_im_real _ h
  refine R.eqv_trans (rs_im_alg z _ _) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects h1 (ss_neg_resp h2)))
    (R.mul_respects h (R.eqv_refl _))) ?_
  exact RE.eqv [z.re, (lz (z + ofR (R.ofQ 1)) (re_succ1 hz)).re + -(lz z hz).re]
    (e1 := .add (.mul (.add (.var 0) (.const qhalf)) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.var 1)))
    (e2 := .const 0) fun v => by qrh2

theorem wk_im (w : Cx) (k : Nat) : R.Eqv (wk w k).im w.im :=
  RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrh2

theorem rk_im_real {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hw : R.Eqv w.im (R.ofQ 0)) (k : Nat) :
    R.Eqv (rk w hd k).im (R.ofQ 0) :=
  R.eqv_trans (rk_eqv hd k).2 (rS_im_real _ (R.eqv_trans (wk_im w k) hw))

theorem rhoS_im_real {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hw : R.Eqv w.im (R.ofQ 0)) : R.Eqv (rhoS w hd hZ).im (R.ofQ 0) :=
  dLim_im_zero (rk_dbound hd hZ) (rk_im_real hd hw)

/-- `Im φ(w) = (Re w − ½) Im log w + Im w · Re log w − Im w`. -/
theorem phk0_im {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    R.Eqv (phk w hd 0).im ((w.re + -R.ofQ qhalf) * (lzk w hd 0).im + w.im * (lzk w hd 0).re + -w.im) := by
  refine R.eqv_trans (phs_im_alg _ _) ?_
  exact RE.eqv [w.re, w.im, (lzk w hd 0).re, (lzk w hd 0).im]
    (e1 := .add (.add (.mul (.add (.add (.var 0) (.const (mq 0))) (.neg (.const qhalf))) (.var 3)) (.mul (.add (.var 1) (.const 0)) (.var 2)))
      (.neg (.add (.var 1) (.const 0))))
    (e2 := .add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1))) fun v => by qrh2

theorem phk0_im_real {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hw : R.Eqv w.im (R.ofQ 0)) :
    R.Eqv (phk w hd 0).im (R.ofQ 0) := by
  have hL : R.Eqv (lzk w hd 0).im (R.ofQ 0) := log_im_real _ (R.eqv_trans (wk_im w 0) hw)
  refine R.eqv_trans (phk0_im hd) ?_
  refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) hL) (R.mul_respects hw (R.eqv_refl _)))
    (ss_neg_resp hw)) ?_
  exact RE.eqv [w.re + -R.ofQ qhalf, (lzk w hd 0).re] (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (.neg (.const 0)))
    (e2 := .const 0) fun v => by qrh2

/-- `Z₀ ≤ ‖Z₀ + 1‖`. -/
theorem hZ0g : R.Le (R.ofQ (mq Z0)) (norm (gpt Z0)) := R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _)

/-- `Im Sx(Z₀ + 1) = 0`. -/
theorem Sx_gpt_im : R.Eqv (Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g).im (R.ofQ 0) :=
  R.eqv_trans (R.add_respects (phk0_im_real _ (gpt_im Z0)) (rhoS_im_real _ _ (gpt_im Z0))) ss_zero_add_zero

theorem gpt_eqv_ofR (n : Nat) : Eqv (gpt n) (ofR (R.ofQ (mq (n + 1)))) := ⟨gpt_re n, gpt_im n⟩

/-- **`Γ(n+1) = n!`** at the integer points. -/
theorem gam_gpt_fact (j : Nat) : ∀ n (hs : ZStrip j (gpt n)) (hS : R.Le (norm (gpt n)) (R.ofQ (mq (n + 1)))),
    Eqv (Gam j (n + 1) (gpt n) hs hS) (ofR (R.ofQ (mq (fact n))))
  | 0, hs, hS => eqv_trans (Gam_one hs hS) (ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv fact mq ofInt; decide)))
  | n + 1, hs, hS => by
    refine eqv_trans (Gam_succ (gpt_re_ge j n) (gpt_norm_le n) hs hS)
      (eqv_trans (mul_respects (gpt_eqv_ofR n) (gam_gpt_fact j n _ _)) ?_)
    refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (RE.eqv [] (e1 := .mul (.const (mq (n + 1))) (.const (mq (fact n))))
      (e2 := .const (mq (fact (n + 1)))) fun _ => ?_))
    rw [show fact (n + 1) = (n + 1) * fact n from rfl]; qrh2

/-- **The Stirling constant as a real**: `C = Z₀! · e^{−Re Sx(Z₀+1)}`. -/
abbrev cStir : R := R.ofQ (mq (fact Z0)) * R.exp (-(Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g).re)

theorem cStir_nonneg : R.Le (R.ofQ 0) cStir := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)

/-- **`stirC = cStir`**: the constant of Stirling's formula is a positive real. -/
theorem stirC_real : Eqv stirC (ofR cStir) := by
  have h1 := gam_gpt_fact (2 * 1 + 1) Z0 (gpt_re_ge (2 * 1 + 1) Z0) (gpt_norm_le Z0)
  have h2 : Eqv (exp (-Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g)) (ofR (R.exp (-(Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) hZ0g).re))) :=
    eqv_trans (exp_respects (neg_real Sx_gpt_im)) (exp_ofR _)
  exact eqv_trans (mul_respects h1 h2) (eqv_symm (ofR_mul' _ _))

/-! ## The phase on the critical line -/

/-- `Re w = ¼ ≥ 1/(2·1+2)` on the line. -/
theorem wLine_hd (t : R) : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (wLine t).re := (FD_gd (wFD t)).1

/-- **The exponent of the Gamma factor on the line**: `E(t) = −w log π + φ(w) + ρ(w)`, `w = ¼ + it/2`. -/
abbrev phE (t : R) : Cx := -(wLine t * ofR R.lpi) + (phk (wLine t) (wLine_hd t) 0 + rhoA (wLine_hd t))

/-- **`π^{−w}Γ(w) = C · e^{E(t)}`.** -/
theorem zGam_phase (t : R) : Eqv (zGam t) (ofR cStir * exp (phE t)) := by
  have hs := stirling_all (j := 1) (wLine_hd t) (FD_gd (wFD t)).2
  refine eqv_trans (mul_respects (eqv_refl (exp (-(wLine t * ofR R.lpi)))) (eqv_trans hs (mul_respects stirC_real (eqv_refl _)))) ?_
  exact eqv_trans (stir_lcomm_alg _ _ _) (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (eqv_symm (exp_add _ _))))

/-- **`Ξ(t) = −p(t)·C·e^{Re E}·(cos(Im E)·Re ζ − sin(Im E)·Im ζ)`**, `ζ = ζ(½ + it)`. -/
theorem xi_phase (t : R) : R.Eqv (RXi t)
    (-(pT t * (cStir * R.exp (phE t).re)) * (R.cos (phE t).im * (zLine t).re + -(R.sin (phE t).im * (zLine t).im))) := by
  have h := eqv_trans (Xi_zGam t) (mul_respects (eqv_refl (ofR (-pT t))) (mul_respects (zGam_phase t) (eqv_refl (zLine t))))
  exact R.eqv_trans h.1 (ph_re_alg (pT t) cStir (phE t) (zLine t))

theorem phK_nonneg (t : R) : R.Le (R.ofQ 0) (pT t * (cStir * R.exp (phE t).re)) :=
  R.mul_nonneg (R.le_trans (R.ofQ_le (invSucc_nonneg 7)) (pT_ge t)) (R.mul_nonneg cStir_nonneg (R.exp_nonneg _))

/-- The rotated real part `cos(Im E)·Re ζ − sin(Im E)·Im ζ = Re(e^{i Im E} ζ(½+it))`. -/
abbrev phX (t : R) : R := R.cos (phE t).im * (zLine t).re + -(R.sin (phE t).im * (zLine t).im)

/-- **`Re(e^{iB}ζ) ≤ 0 ⇒ Ξ(t) ≥ 0`.** -/
theorem xi_nonneg_of_phase (t : R) (h : R.Le (phX t) (R.ofQ 0)) : R.Le (R.ofQ 0) (RXi t) := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (xi_phase t))
  have hn : R.Le (R.ofQ 0) (-phX t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by qrh2)) (R.neg_le_neg h)
  refine R.le_trans (R.mul_nonneg (phK_nonneg t) hn) (R.le_of_eqv ?_)
  exact RE.eqv [pT t * (cStir * R.exp (phE t).re), phX t] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1))
    fun v => by qrh2

/-- **`Re(e^{iB}ζ) ≥ 0 ⇒ Ξ(t) ≤ 0`.** -/
theorem xi_nonpos_of_phase (t : R) (h : R.Le (R.ofQ 0) (phX t)) : R.Le (RXi t) (R.ofQ 0) := by
  refine R.le_of_eqv_of_le (xi_phase t) ?_
  have hp : R.Le (R.ofQ 0) (pT t * (cStir * R.exp (phE t).re) * phX t) := R.mul_nonneg (phK_nonneg t) h
  refine R.le_trans (R.le_of_eqv (RE.eqv [pT t * (cStir * R.exp (phE t).re), phX t]
    (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrh2)) ?_
  exact R.le_trans (R.neg_le_neg hp) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by qrh2))

/-- **The phase `B(t) = Im E(t)`**: `−(t/2) log π + Im φ(w) + Im ρ(w)`. -/
theorem phE_im (t : R) : R.Eqv (phE t).im
    (-(R.ofQ (invSucc 1) * t * R.lpi) + ((phk (wLine t) (wLine_hd t) 0).im + (rhoA (wLine_hd t)).im)) :=
  R.add_respects (wl_im_alg _ _) (R.eqv_refl _)

end Cx

end TDLean.Constructive
