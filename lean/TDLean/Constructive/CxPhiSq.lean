/-
  TDLean.Constructive.CxPhiSq -- **L2a (Selberg): the pair weights are `|φ(½+it)|²`**.

  With `φ(½+it) = Σ_{a ≤ N} β_a (a+1)^{−½−it}` (`Cx.molL`), `c_{ab} = β_aβ_b e^{−(ℓ_a+ℓ_b)/2}` (`Cx.cMol`) and
  `θ_{ab} = 2ℓ_b − 2ℓ_a`: each term is `c_{ab}e^{itθ_{ab}/2} = (β_a(a+1)^{−s})·conj(β_b(b+1)^{−s})` (`Cx.phi_term`), so
  **`Σ_{a,b} c_{ab}e^{itθ_{ab}/2} = φ·φ̄ = |φ(½+it)|²`** (`Cx.phi_sq`), and the mollified top is
  **`Σ_{a,b} c_{ab}e^{itθ_{ab}/2}·Top(t) = |φ|²·Top(t)`** (`Cx.F_fac`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBk
import TDLean.Constructive.CxDirPoly
import TDLean.Constructive.CxLine
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qphiL" : tactic => `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
  mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))

namespace Cx

/-- `s = ½ + it`. -/
abbrev sL (t : R) : Cx := ⟨R.ofQ (invSucc 1), t⟩

/-- **The mollifier on the line**: `φ(½ + it) = Σ_{a ≤ N} β_a (a+1)^{−½−it}`. -/
abbrev molL (β : Nat → R) (N : Nat) (t : R) : Cx := dsum (fun a => ofR (β a) * npow (sL t) a) N

theorem phi_exp_alg (t la lb : R) :
    Eqv (-(sL t * ofR la) + conj (-(sL t * ofR lb)))
      (ofR (-(R.ofQ (invSucc 1) * (la + lb))) + cHt t * ofR (lb + lb + -(la + la))) :=
  ⟨RE.eqv [t, la, lb] (e1 := .add (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.neg (.mul (.var 0) (.const 0)))))
        (.neg (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.var 0) (.const 0))))))
      (e2 := .add (.neg (.mul (.const (invSucc 1)) (.add (.var 1) (.var 2))))
        (.add (.mul (.const 0) (.add (.add (.var 2) (.var 2)) (.neg (.add (.var 1) (.var 1)))))
          (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0)))))
      fun _ => by qphiL,
   RE.eqv [t, la, lb] (e1 := .add (.neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.var 0) (.var 1))))
        (.neg (.neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.var 0) (.var 2))))))
      (e2 := .add (.const 0) (.add (.mul (.const 0) (.const 0))
        (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.add (.var 2) (.var 2)) (.neg (.add (.var 1) (.var 1)))))))
      fun _ => by qphiL⟩

theorem swap4C (A X B Y : Cx) : Eqv ((A * X) * (B * Y)) ((A * B) * (X * Y)) :=
  ⟨RE.eqv [A.re, A.im, X.re, X.im, B.re, B.im, Y.re, Y.im]
    (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
        (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))
      (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
        (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))) fun _ => by qringc,
   RE.eqv [A.re, A.im, X.re, X.im, B.re, B.im, Y.re, Y.im]
    (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
        (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))
      (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
        (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) fun _ => by qringc⟩

theorem ofR3_alg (x y z : R) (P : Cx) : Eqv (ofR (x * y * z) * P) ((ofR x * ofR y) * (ofR z * P)) :=
  ⟨RE.eqv [x, y, z, P.re, P.im]
    (e1 := .add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.neg (.mul (.const 0) (.var 4))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))
      (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))
        (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3)))))) fun _ => by qringc,
   RE.eqv [x, y, z, P.re, P.im]
    (e1 := .add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 4)) (.mul (.const 0) (.var 3)))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3))))
      (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))
        (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))) fun _ => by qringc⟩

theorem conj_ofR_mul (r : R) (Y : Cx) : Eqv (conj (ofR r * Y)) (ofR r * conj Y) :=
  ⟨RE.eqv [r, Y.re, Y.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.neg (.var 2))))) fun _ => by qringc,
   RE.eqv [r, Y.re, Y.im] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))))
      (e2 := .add (.mul (.var 0) (.neg (.var 2))) (.mul (.const 0) (.var 1))) fun _ => by qringc⟩

/-- **One term**: `c_{ab}e^{itθ_{ab}/2} = (β_a(a+1)^{−s})·conj(β_b(b+1)^{−s})`. -/
theorem phi_term (β : Nat → R) (t : R) (a b : Nat) :
    Eqv (ofR (cMol β a b) * phH t (θab a b)) ((ofR (β a) * npow (sL t) a) * conj (ofR (β b) * npow (sL t) b)) := by
  have e1 : Eqv (npow (sL t) a * conj (npow (sL t) b))
      (ofR (R.exp (-(R.ofQ (invSucc 1) * (R.lnat a + R.lnat b)))) * phH t (θab a b)) := by
    unfold npow
    refine eqv_trans (mul_respects (eqv_refl _) (conj_exp _)) (eqv_trans (eqv_symm (exp_add _ _)) ?_)
    exact eqv_trans (exp_respects (phi_exp_alg t (R.lnat a) (R.lnat b)))
      (eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (eqv_refl _)))
  refine eqv_trans (ofR3_alg _ _ _ _) ?_
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (conj_ofR_mul _ _)) (eqv_trans (swap4C _ _ _ _)
    (mul_respects (eqv_refl _) e1)))

/-- **`Σ_{a,b} c_{ab}e^{itθ_{ab}/2} = φ(½+it)·conj φ(½+it)`.** -/
theorem phi_sq (β : Nat → R) (N : Nat) (t : R) :
    Eqv (dsum (fun a => dsum (fun b => ofR (cMol β a b) * phH t (θab a b)) N) N) (molL β N t * conj (molL β N t)) := by
  refine eqv_trans (dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => phi_term β t a b) ?_
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (conj_dsum _ N)) ?_)
  refine eqv_trans (eqv_symm (dsum_mulr _ _ N)) (dsum_congr_le N fun a _ => ?_)
  exact eqv_symm (dsum_cmul _ _ N)

/-- **The mollified top factors**: `Σ_{a,b} c_{ab}(e^{itθ_{ab}/2}·X) = |φ(½+it)|²·X`. -/
theorem F_fac (β : Nat → R) (N : Nat) (t : R) (X : Cx) :
    Eqv (dsum (fun a => dsum (fun b => ofR (cMol β a b) * (phH t (θab a b) * X)) N) N)
      (ofR (normSq (molL β N t)) * X) := by
  refine eqv_trans (dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => eqv_symm (mul_assoc _ _ _)) ?_
  refine eqv_trans (dsum_congr_le N fun a _ => dsum_mulr _ _ N) (eqv_trans (dsum_mulr _ _ N) (mul_respects ?_ (eqv_refl _)))
  exact eqv_trans (phi_sq β N t) (mul_conj _)

end Cx

end TDLean.Constructive
