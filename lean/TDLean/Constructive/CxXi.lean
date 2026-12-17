/-
  TDLean.Constructive.CxXi -- **Riemann's `ξ`**: with `s = 2w`,
  `ξ(s) = s(s−1)Λ(s)/2 = 2w(w − 1/2)Λ₀(w) + 1/2` (`Cx.Xi`), since `2w(w − 1/2)` times the polar
  part is `1/2`. So `ξ` is **entire** (`Cx.Xi_holo`), **symmetric** `ξ(1 − s) = ξ(s)`
  (`Cx.Xi_symm`), `ξ(0) = ξ(1) = 1/2`, and `ξ(s) = s(s−1)/2 · π^{−s/2}Γ(s/2)ζ_C(s)` on the strip
  (`Cx.Xi_strip`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGammaLeft
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qrh2" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

namespace Cx

theorem xi_sym_alg (w : Cx) : Eqv ((hf + -w) * ((hf + -w) + -hf)) (w * (w + -hf)) :=
  ⟨RE.eqv [w.re, w.im]
      (e1 := (.add (.mul (.add (.const (invSucc 1)) (.neg (.var 0))) (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 1))))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.add (.add (.const 0) (.neg (.var 1))) (.neg (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0))))))) fun v => by qrh,
    RE.eqv [w.re, w.im]
      (e1 := (.add (.mul (.add (.const (invSucc 1)) (.neg (.var 0))) (.add (.add (.const 0) (.neg (.var 1))) (.neg (.const 0)))) (.mul (.add (.const 0) (.neg (.var 1))) (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 1)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))) fun v => by qrh⟩

theorem xi_pol_alg (w A B : Cx) :
    Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * (hf * (A + -B)))
      (w * (A * (w + -hf)) + -((w + -hf) * (B * w))) :=
  ⟨RE.eqv [w.re, w.im, A.re, A.im, B.re, B.im]
      (e1 := (.add (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))))) (.add (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 5))))))) (.neg (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0)))))))) (.add (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.var 5)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 4)))))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 3) (.add (.var 1) (.neg (.const 0))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 3) (.add (.var 0) (.neg (.const (invSucc 1))))))))) (.neg (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))))) fun v => by qrh2,
    RE.eqv [w.re, w.im, A.re, A.im, B.re, B.im]
      (e1 := (.add (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))))) (.add (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.var 5)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 4)))))) (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 1))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0)))))))) (.add (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 5)))))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 3) (.add (.var 0) (.neg (.const (invSucc 1))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.var 0) (.neg (.const (invSucc 1))))) (.neg (.mul (.var 3) (.add (.var 1) (.neg (.const 0)))))))) (.neg (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.add (.var 1) (.neg (.const 0))) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))))))) fun v => by qrh2⟩

theorem ldist_alg (x y z : Cx) : Eqv (x * (y + z)) (x * y + x * z) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) fun v => by qringc,
    RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))) fun v => by qringc⟩

/-- `Λ₀(w) = I(w) + I(1/2 − w)`, without bounds. -/
def Lz (w : Cx) : Cx := Iw w + Iw (hf + -w)

theorem Lz_respects {a b : Cx} (h : Eqv a b) : Eqv (Lz a) (Lz b) :=
  add_respects (Iw_respects h) (Iw_respects (add_respects (eqv_refl _) (neg_respects h)))

theorem Lz_symm (w : Cx) : Eqv (Lz (hf + -w)) (Lz w) :=
  eqv_trans (add_respects (eqv_refl _) (Iw_respects (fe_inv_alg w))) (add_comm' _ _)

/-- **`ξ(2w) = 2w(w − 1/2)Λ₀(w) + 1/2`**. -/
def Xi (w : Cx) : Cx := (ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w + hf

theorem Xi_respects {a b : Cx} (h : Eqv a b) : Eqv (Xi a) (Xi b) :=
  add_respects (mul_respects (mul_respects (eqv_refl _) (mul_respects h (add_respects h (eqv_refl _))))
    (Lz_respects h)) (eqv_refl _)

/-- **`ξ(1 − s) = ξ(s)`.** -/
theorem Xi_symm (w : Cx) : Eqv (Xi (hf + -w)) (Xi w) :=
  add_respects (mul_respects (mul_respects (eqv_refl _) (xi_sym_alg w)) (Lz_symm w)) (eqv_refl _)

/-- **`ξ` is entire**: holomorphic on every disk. -/
theorem Xi_holo (S : Nat) : HoloOn (Ball S) (fun w _ => Xi w) := by
  have hL : HoloOn (Ball S) (fun w _ => Lz w) := holo_add (Iw_holo S) (Iw_refl_holo S)
  have hp : HoloOn (Ball S) (fun w _ => ofR (R.ofQ 2) * (w * (w + -hf))) :=
    holo_mul (holo_const _ norm_two_le) (holo_mul (holo_id (fun z hz => hz))
      (holo_add (holo_id (fun z hz => hz)) (holo_const _ (bd_neg norm_hf_le))))
  exact holo_add (holo_mul hp hL) (holo_const _ norm_hf_le)

/-- `ξ(0) = 1/2`. -/
theorem Xi_zero : Eqv (Xi (ofR (R.ofQ 0))) hf := by
  unfold Xi
  have : Eqv (ofR (R.ofQ 2) * (ofR (R.ofQ 0) * (ofR (R.ofQ 0) + -hf))) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (eqv_refl _) (zero_mul_eqv _)) (mul_zero_eqv _)
  exact eqv_trans (add_respects (eqv_trans (mul_respects this (eqv_refl _)) (zero_mul_eqv _))
    (eqv_refl _)) (eqv_trans (add_comm' _ _) (eqv_symm (cz_eqv _)))

/-- **`ξ = s(s−1)/2 · Λ`** where `Λ` is defined (`w ≠ 0, 1/2`). -/
theorem Xi_eq {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) : Eqv (Xi w) ((ofR (R.ofQ 2) * (w * (w + -hf))) * LamC w hS a0 a1) := by
  unfold Xi LamC Pol
  have eL : Eqv (Lz w) (Lam0 w hS) := eqv_symm (Lam0_eq hS)
  have hp := eqv_trans (xi_pol_alg w (inv (w + -hf) a1) (inv w a0)) (add_respects
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_inv _ a1))) (mul_one_eqv _))
    (neg_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_inv _ a0)))
      (mul_one_eqv _))))
  have hw : Eqv (w + -(w + -hf)) hf :=
    ⟨RE.eqv [w.re] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const (invSucc 1))))))
        (e2 := .const (invSucc 1)) fun v => by qrh,
     RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const 0)))))
        (e2 := .const 0) fun v => by qrh⟩
  refine eqv_symm (eqv_trans (ldist_alg _ _ _) (add_respects (mul_respects (eqv_refl _) (eqv_symm eL))
    (eqv_trans hp hw)))

/-- **`ξ(s) = s(s−1)/2 · π^{−s/2}Γ(s/2)ζ_C(s)` on the strip.** -/
theorem Xi_strip {j S k : Nat} {w : Cx} (hw : FD j S k w) :
    Eqv (Xi w) ((ofR (R.ofQ 2) * (w * (w + -hf))) *
      ((exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
        zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :=
  eqv_trans (Xi_eq hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩)
    (mul_respects (eqv_refl _) (eqv_symm (zeta_strip hw)))

end Cx

end TDLean.Constructive
