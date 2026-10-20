/-
  TDLean.Constructive.CxXiGamma -- **the `Γ`, `π^{−s/2}` and polynomial factors of `ξ`**, via Stirling.

  In `w = s/2`: `ξ(2w) = 2w(w − ½) · e^{−w log π} Γ(w) ζ_C(2w)` on the strip (`Cx.Xi_strip`) and
  `Γ(w) = K₀ e^{Sx(w)}` (`Cx.stirling_exp`), so where `w` and a rotation `u(w − ½)` lie in the log domain,
  **`ξ(2w)/ζ(2w) = K e^{L(w)}`** with the explicit continuous logarithm
  `L(w) = log w + log(u(w − ½)) − w log π + Sx(w)` (`Cx.Lxi`, `Cx.xi_ratio`). `L` moves by at most `1/2`
  over steps of size `1/(W₀+1)` (`Cx.Lxi_close`) and is bounded (`Cx.Lxi_bd`), so along any path in the
  region **`∫ ξ'/ξ − ∫ ζ'/ζ = L(end) − L(start)`** (`Cx.xi_zeta_path`, from `Cx.log_ratio_K`): the change of
  argument of `ξ` is that of `ζ` plus `Im ΔL`, with no derivative of `Γ` needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogRatio

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem xr_alg (P E G Z I : Cx) : Eqv ((P * ((E * G) * Z)) * I) ((P * (E * G)) * (Z * I)) :=
  ⟨RE.eqv [P.re, P.im, E.re, E.im, G.re, G.im, Z.re, Z.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7)))))) (.var 9)))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))) fun v => by qringc,
  RE.eqv [P.re, P.im, E.re, E.im, G.re, G.im, Z.re, Z.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))))) (.var 9)) (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7)))))) (.var 8))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) fun v => by qringc⟩

theorem rearr_alg (T u e1 e2 eP K0 eS : Cx) : Eqv ((T * (e1 * (u * e2))) * (eP * (K0 * eS))) ((T * u * K0) * (((e1 * e2) * eP) * eS)) :=
  ⟨RE.eqv [T.re, T.im, e1.re, e1.im, u.re, u.im, e2.re, e2.im, eP.re, eP.im, K0.re, K0.im, eS.re, eS.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))) (.add (.mul (.var 8) (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))) (.neg (.mul (.var 9) (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))))))) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) (.add (.mul (.var 8) (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))) (.mul (.var 9) (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))))))
    (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 11)))) (.add (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 12)) (.neg (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 13))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 10))) (.add (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 13)) (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 12))))))) fun v => by qringc,
  RE.eqv [T.re, T.im, e1.re, e1.im, u.re, u.im, e2.re, e2.im, eP.re, eP.im, K0.re, K0.im, eS.re, eS.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))) (.add (.mul (.var 8) (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))) (.mul (.var 9) (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))) (.add (.mul (.var 8) (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))) (.neg (.mul (.var 9) (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))))))))
    (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 11)))) (.add (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 13)) (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 12)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 10))) (.add (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9)))) (.var 12)) (.neg (.mul (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8))) (.var 13))))))) fun v => by qringc⟩

theorem uass_alg (ub u x : Cx) : Eqv (ub * (u * x)) ((ub * u) * x) :=
  ⟨RE.eqv [ub.re, ub.im, u.re, u.im, x.re, x.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))) fun v => by qringc,
  RE.eqv [ub.re, ub.im, u.re, u.im, x.re, x.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))) fun v => by qringc⟩

theorem l4_alg (a b c d a' b' c' d' : Cx) : Eqv ((((a + b) + c) + d) + -(((a' + b') + c') + d')) ((((a + -a') + (b + -b')) + (c + -c')) + (d + -d')) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im, a'.re, a'.im, b'.re, b'.im, c'.re, c'.im, d'.re, d'.im]
    (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.var 6)) (.neg (.add (.add (.add (.var 8) (.var 10)) (.var 12)) (.var 14)))))
    (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 8))) (.add (.var 2) (.neg (.var 10)))) (.add (.var 4) (.neg (.var 12)))) (.add (.var 6) (.neg (.var 14))))) fun v => by qringc,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im, a'.re, a'.im, b'.re, b'.im, c'.re, c'.im, d'.re, d'.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.var 7)) (.neg (.add (.add (.add (.var 9) (.var 11)) (.var 13)) (.var 15)))))
    (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 9))) (.add (.var 3) (.neg (.var 11)))) (.add (.var 5) (.neg (.var 13)))) (.add (.var 7) (.neg (.var 15))))) fun v => by qringc⟩

theorem negmul_sub_alg (w w' p : Cx) : Eqv (-(w * p) + -(-(w' * p))) (-((w + -w') * p)) :=
  ⟨RE.eqv [w.re, w.im, p.re, p.im, w'.re, w'.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.neg (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))))))
    (e2 := (.neg (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 3)))))) fun v => by qringc,
  RE.eqv [w.re, w.im, p.re, p.im, w'.re, w'.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.neg (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))))
    (e2 := (.neg (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 2))))) fun v => by qringc⟩

theorem usub_alg (u x y : Cx) : Eqv (u * x + -(u * y)) (u * (x + -y)) :=
  ⟨RE.eqv [u.re, u.im, x.re, x.im, y.re, y.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
  RE.eqv [u.re, u.im, x.re, x.im, y.re, y.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩

theorem R.lpi_le4 : R.Le R.lpi (R.ofQ (mq 4)) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv R.exp_lpi) (R.le_trans R.pi_le_four (R.le_trans
    (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.le_exp_self (R.ofQ_le (ofInt_nonneg 4))))))

/-- **The continuous logarithm of `ξ(2w)/ζ(2w)`** up to a constant:
  `log w + log(u(w − ½)) − w log π + Sx(w)`. -/
abbrev Lxi {j S e' S' : Nat} (u w : Cx) (h1 : LD (2 * j + 1) S w) (h2 : LD e' S' (u * (w + -hf)))
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) : Cx :=
  ((lgD (2 * j + 1) S w h1 + lgD e' S' (u * (w + -hf)) h2) + -(w * ofR R.lpi)) + Sx w h1.1 hZ

/-- **`ξ(2w)/ζ(2w) = K e^{L(w)}`** with `K = 2ū Γ(w₀)e^{−Sx(w₀)}`. -/
theorem xi_ratio {j S k e' S' j0 S0 : Nat} {u ub w w0 : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hw : FD (2 * j + 1) S k w) (h2 : LD e' S' (u * (w + -hf))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS0 : R.Le (norm w0) (R.ofQ (mq S0)))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0))
    (a : Apart0 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (Xi w * inv _ a) ((ofR (R.ofQ 2) * ub * (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * exp (-Sx w0 hd0 hZ0))) *
      exp (Lxi u w ⟨hw.1, hw.2.1⟩ h2 hZ)) := by
  have hx := Xi_strip hw
  have hG := stirling_exp (j := j) (j0 := j0) hw.1 hd0 hw.2.1 hS0 hZ hZ0
  have e1 := Cx.exp_log w (R.posBound_of_ge (2 * j + 1) hw.1)
  have e2 := Cx.exp_log (u * (w + -hf)) (R.posBound_of_ge e' h2.1)
  have hH : Eqv (w + -hf) (ub * exp (lgD e' S' _ h2)) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) e2) (eqv_trans (uass_alg _ _ _)
      (eqv_trans (mul_respects hu (eqv_refl _)) (one_mul_eqv' _))))
  have hL : Eqv (exp (Lxi u w ⟨hw.1, hw.2.1⟩ h2 hZ))
      (((exp (lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩) * exp (lgD e' S' _ h2)) * exp (-(w * ofR R.lpi))) *
        exp (Sx w hw.1 hZ)) :=
    eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _) (mul_respects (exp_add _ _) (eqv_refl _)))
      (eqv_refl _))
  refine eqv_trans (mul_respects hx (eqv_refl _)) (eqv_trans (xr_alg _ _ _ _ _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_inv _ a)) (eqv_trans (mul_one_eqv _) ?_)
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_symm e1) hH))
    (mul_respects (eqv_refl _) hG)) (eqv_trans (rearr_alg _ _ _ _ _ _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm hL)

/-- `Sx` respects equality. -/
theorem Sx_eqv {j S : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ' : R.Le (R.ofQ (mq Z0)) (norm w')) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w') (R.ofQ (mq S))) (h : Eqv w w') : Eqv (Sx w hd hZ) (Sx w' hd' hZ') :=
  conv_eqv (R.ofQ 1) fun k => R.le_trans (Sx_close hd hd' hZ hZ' hS hS' k
    (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_zero_of h))) (R.ofQ_le (invSucc_nonneg _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .mul (.const 1) (.const (invSucc k)))
      fun v => by first | qr2 | qrh2 | qringc))

theorem Lxi_respects {j S e' S' : Nat} {u w w' : Cx} (h : Eqv w w') (h1 : LD (2 * j + 1) S w)
    (h1' : LD (2 * j + 1) S w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e' S' (u * (w' + -hf)))
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (hZ' : R.Le (R.ofQ (mq Z0)) (norm w')) :
    Eqv (Lxi u w h1 h2 hZ) (Lxi u w' h1' h2' hZ') :=
  add_respects (add_respects (add_respects (lg_resp h1 h1' h)
    (lg_resp h2 h2' (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))))
    (neg_respects (mul_respects h (eqv_refl _)))) (Sx_eqv h1.1 h1'.1 hZ hZ' h1.2 h1'.2 h)

theorem norm_lpi_le : R.Le (norm (ofR R.lpi)) (R.ofQ (mq 4)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg R.lpi_nonneg)) R.lpi_le4

/-- The step size for `L` to move by at most `1/2`. -/
abbrev LW (j S e' S' : Nat) : Nat := (lgK (2 * j + 1) S + lgK e' S' + 4) * (3 + 1) + SxW j S 3

/-- **`L` moves by at most `1/2` over steps of size `1/(W₀+1)`.** -/
theorem Lxi_close {j S e' S' : Nat} {u w w' : Cx} (hU : R.Le (norm u) (R.ofQ (mq 1))) (h1 : LD (2 * j + 1) S w)
    (h1' : LD (2 * j + 1) S w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e' S' (u * (w' + -hf)))
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (hZ' : R.Le (R.ofQ (mq Z0)) (norm w'))
    (h : R.Le (norm (w + -w')) (R.ofQ (invSucc (LW j S e' S')))) :
    R.Le (norm (Lxi u w h1 h2 hZ + -Lxi u w' h1' h2' hZ')) (R.ofQ (invSucc 1)) := by
  have ha := lg_lip h1' h1
  have hb : R.Le (norm (lgD e' S' _ h2 + -lgD e' S' _ h2')) (R.ofQ (mq (lgK e' S')) * (R.ofQ (mq 1) * norm (w + -w'))) :=
    R.le_trans (lg_lip h2' h2) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le
      (norm_respects (eqv_trans (usub_alg _ _ _) (mul_respects (eqv_refl _) (sc_shift_alg _ _ _))))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hU (norm_nonneg _)))))
  have hc : R.Le (norm (-(w * ofR R.lpi) + -(-(w' * ofR R.lpi)))) (norm (w + -w') * R.ofQ (mq 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (negmul_sub_alg _ _ _)) (norm_neg _))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) norm_lpi_le))
  have hd := Sx_close h1.1 h1'.1 hZ hZ' h1.2 h1'.2 3 (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have hlin : R.Le (R.ofQ (mq (lgK (2 * j + 1) S)) * norm (w + -w') +
      R.ofQ (mq (lgK e' S')) * (R.ofQ (mq 1) * norm (w + -w')) + norm (w + -w') * R.ofQ (mq 4)) (R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (w + -w')]
      (e1 := .add (.add (.mul (.const (mq (lgK (2 * j + 1) S))) (.var 0))
        (.mul (.const (mq (lgK e' S'))) (.mul (.const (mq 1)) (.var 0)))) (.mul (.var 0) (.const (mq 4))))
      (e2 := .mul (.const (mq (lgK (2 * j + 1) S + lgK e' S' + 4))) (.var 0)) fun v => by
        generalize lgK (2 * j + 1) S = A; generalize lgK e' S' = B; qringc)) ?_
    exact small_mul (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  refine R.le_of_eqv_of_le (norm_respects (l4_alg _ _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add ha hb)) hc) hlin)) hd) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double 1))))))

/-- The bound of `L`. -/
abbrev BLx (j S e' S' : Nat) : Nat :=
  lgK (2 * j + 1) S * (S + 1) + lgK e' S' * (S' + 1) + S * 4 +
    ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1) + (rhoK j * 2 + 2))

theorem lgD_bdN {e T : Nat} {z : Cx} (hz : LD e T z) (hT : 1 ≤ T) :
    R.Le (norm (lgD e T z hz)) (R.ofQ (mq (lgK e T * (T + 1)))) :=
  R.le_trans (lgD_norm_le hz hT) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (lgK e T))) (.add (.const (mq T)) (.const (mq 1))))
    (e2 := .const (mq (lgK e T * (T + 1)))) fun v => by generalize lgK e T = A; qringc))

/-- **`L` is bounded** on the region. -/
theorem Lxi_bd {j S e' S' : Nat} {u w : Cx} (hS1 : 1 ≤ S) (hS1' : 1 ≤ S') (h1 : LD (2 * j + 1) S w)
    (h2 : LD e' S' (u * (w + -hf))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) :
    R.Le (norm (Lxi u w h1 h2 hZ)) (R.ofQ (mq (BLx j S e' S'))) := by
  have ha := lgD_bdN h1 hS1
  have hb := lgD_bdN h2 hS1'
  have hc : R.Le (norm (-(w * ofR R.lpi))) (R.ofQ (mq (S * 4))) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1.2 norm_lpi_le
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mq_mul _ _))))
  have h0 := wk_LD h1.1 h1.2 (k := 0) (N := 1) (Nat.zero_le _)
  have hl0 := lgD_bdN h0 (Nat.le_add_left 1 S)
  have hX : R.Le (norm (wk w 0 + -ofR (R.ofQ qhalf))) (R.ofQ (mq (S + 1 + 1))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h0.2 (R.le_of_eqv_of_le (norm_neg _) norm_half_le))
      (R.le_of_eqv (mq_addR _ _)))
  have hp : R.Le (norm (phk w h1.1 0)) (R.ofQ (mq ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1)))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _) (R.le_trans
      (rmul_le2 hX hl0 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mq_mul _ _))))
      (R.le_of_eqv_of_le (norm_neg _) h0.2)) (R.le_of_eqv (mq_addR _ _)))
  have hd : R.Le (norm (Sx w h1.1 hZ)) (R.ofQ (mq ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1) +
      (rhoK j * 2 + 2)))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hp (rhoS_bd h1.1 hZ)) (R.le_of_eqv (mq_addR _ _)))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv (mq_addR _ _)))) hc)) hd)
    (R.le_of_eqv (R.eqv_trans (R.add_respects (mq_addR _ _) (R.eqv_refl _)) (mq_addR _ _))))

/-- **Along a path in the region, `∫ ξ'/ξ − ∫ ζ'/ζ = L(end) − L(start)`**, for any path data `γ₁ = ξ ∘ γ`,
  `γ₂ = ζ ∘ 2γ` (`L` as in `Cx.Lxi`, with a fixed rotation `u` of `w − ½` into the log domain). -/
theorem xi_zeta_path {γ1 γ1' γ2 γ2' : R → Cx} {M : Nat} {ωd1 ωd2 ωg1 ωg2 : Nat → Nat} {c1 c2 B1 B2 B1' B2' : Nat}
    {a b : Q}
    (hd1 : HasDerivI γ1 γ1' a b ωd1) (hγe1 : ∀ x y, R.Eqv x y → Eqv (γ1 x) (γ1 y))
    (hlow1 : ∀ t, R.Le (R.ofQ (invSucc c1)) (norm (γ1 t)))
    (hB1 : ∀ t, R.Le (norm (γ1 t)) (R.ofQ (mq B1))) (hB1' : ∀ t, R.Le (norm (γ1' t)) (R.ofQ (mq B1')))
    (hgu1 : UCI (fun t => γ1' t * inv (γ1 t) ⟨c1, hlow1 t⟩) M ωg1)
    (hge1 : ∀ x y, R.Eqv x y → Eqv (γ1' x * inv (γ1 x) ⟨c1, hlow1 x⟩) (γ1' y * inv (γ1 y) ⟨c1, hlow1 y⟩))
    (hd2 : HasDerivI γ2 γ2' a b ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M)
    {γ : R → Cx} {j S k e' S' j0 S0 : Nat} {u ub w0 : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hU : R.Le (norm u) (R.ofQ (mq 1))) (hS1 : 1 ≤ S) (hS1' : 1 ≤ S')
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS0 : R.Le (norm w0) (R.ofQ (mq S0)))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0))
    (hw : ∀ s : Q, Q.Le a s → Q.Le s b → FD (2 * j + 1) S k (γ (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le a s → Q.Le s b → LD e' S' (u * (γ (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le a s → Q.Le s b → R.Le (R.ofQ (mq Z0)) (norm (γ (R.ofQ s))))
    (hγ : ∀ s t : Q, R.Le (norm (γ (R.ofQ t) + -γ (R.ofQ s))) (R.abs (R.ofQ t + -R.ofQ s)))
    (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
    (hX : ∀ s : Q, Q.Le a s → Q.Le s b → Eqv (γ1 (R.ofQ s)) (Xi (γ (R.ofQ s))))
    (hZt : ∀ (s : Q) (h1 : Q.Le a s) (h2 : Q.Le s b), Eqv (γ2 (R.ofQ s))
      (zetaC (2 * j + 1) (S + S) (γ (R.ofQ s) + γ (R.ofQ s)) (FD_cdom (hw s h1 h2)).1.1 (FD_cdom (hw s h1 h2)).1.2
        ⟨k, (FD_cdom (hw s h1 h2)).2⟩)) :
    Eqv (intI _ hgu1 ha hb + -intI _ hgu2 ha hb)
      (Lxi u (γ (R.ofQ b)) ⟨(hw b (Q.le_of_lt hab) (Q.le_refl b)).1, (hw b (Q.le_of_lt hab) (Q.le_refl b)).2.1⟩
          (hw2 b (Q.le_of_lt hab) (Q.le_refl b)) (hwZ b (Q.le_of_lt hab) (Q.le_refl b)) +
        -Lxi u (γ (R.ofQ a)) ⟨(hw a (Q.le_refl a) (Q.le_of_lt hab)).1, (hw a (Q.le_refl a) (Q.le_of_lt hab)).2.1⟩
          (hw2 a (Q.le_refl a) (Q.le_of_lt hab)) (hwZ a (Q.le_refl a) (Q.le_of_lt hab))) := by
  refine log_ratio_K hd1 hγe1 hlow1 hB1 hB1' hgu1 hge1 hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 hab ha hb hM
    (fun s h1 h2 => Lxi u (γ (R.ofQ s)) ⟨(hw s h1 h2).1, (hw s h1 h2).2.1⟩ (hw2 s h1 h2) (hwZ s h1 h2))
    (fun s t h1 h2 h3 h4 hst => Lxi_respects (hγe _ _ (R.ofQ_eqv hst)) _ _ _ _ _ _) (W0 := LW j S e' S')
    (fun s t h1 h2 h3 h4 hst => Lxi_close hU _ _ _ _ _ _ (R.le_trans (hγ s t)
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _)))
        (R.ofQ_le hst))))
    (fun s h1 h2 => Lxi_bd hS1 hS1' _ _ _)
    ((ofR (R.ofQ 2) * ub * (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * exp (-Sx w0 hd0 hZ0)))) ?_
  intro s h1 h2
  exact eqv_trans (mul_respects (hX s h1 h2) (inv_resp (hZt s h1 h2) _ _))
    (xi_ratio hu (hw s h1 h2) (hw2 s h1 h2) (hwZ s h1 h2) hd0 hS0 hZ0 (Apart0.congr ⟨c2, hlow2 _⟩ (hZt s h1 h2)))

end Cx

end TDLean.Constructive
