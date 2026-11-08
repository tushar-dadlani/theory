/-
  TDLean.PureReal.CStirPre308 -- **H205: small tools for the sharp Stirling remainder, with no axioms at all** (the parts
  of `TDLean.Constructive.CxPolyLine`, `CxZeta341`, `CxPolyLowAsm`, `CxZetaLip`, `CxBacklund`, `CxDirPoly` and
  `CxK2int` the height-308 chain uses): `(Im z)² ≤ |z|²`, `|1|² = 1`, `x² ≤ c² ⇒ x ≤ c` for `c ≥ 1`,
  `1/a − 1/b = (b − a)/(ab)`, uniform continuity of `1/f` and from a derivative bound (`C.uci_inv`,
  `C.uci_of_derivRM`), and monotonicity of the real part of the integral (`C.intI_re_monoM`).

  Guards: `TDLean/Audit/PureRealWave245.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLogHolo308
import TDLean.PureReal.CIntDom
import TDLean.PureReal.CGammaRec

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem im_sq_le (z : C) : R.Le (z.im * z.im) (normSq z) :=
  R.le_of_eqv_of_le (RE.eqvQ [z.im] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.const 0) (.mul (.var 0) (.var 0)))
    (by decide +kernel)) (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))

theorem normSq_one : R.Eqv (normSq (ofR (R.ofQ 1))) (R.ofQ 1) :=
  RE.eqvQ [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1) (by decide +kernel)

/-- `x² ≤ c² ⇒ x ≤ c` for `c ≥ 1`. -/
theorem R.le_of_sq_le_ge1 {x c : R} (hx : R.Le (R.ofQ 0) x) (hc : R.Le (R.ofQ 1) c) (h : R.Le (x * x) (c * c)) :
    R.Le x c :=
  R.le_of_le_imp fun hcx => by
    have hd := R.sub_nonneg hcx
    have h1' := R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.mul_le_mul_right_r hcx hx) h)) (RE.eqvQ [x, c]
        (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 1) (.var 0))))
        (e2 := .neg (.mul (.var 1) (.add (.var 0) (.neg (.var 1))))) (by decide +kernel))
    have h1 : R.Le (c * (x + -c)) (R.ofQ 0) :=
      R.le_of_eqv_of_le (RE.eqvQ [x, c] (e1 := .mul (.var 1) (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.const 0) (.neg (.neg (.mul (.var 1) (.add (.var 0) (.neg (.var 1))))))) (by decide +kernel))
        (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.neg_le_neg h1')) (RE.eqvQ [] (e1 := .add (.const 0) (.neg (.const 0)))
          (e2 := .const 0) (by decide +kernel)))
    have h2 : R.Le (x + -c) (c * (x + -c)) :=
      R.le_of_eqv_of_le (RE.eqvQ [x, c] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .mul (.const 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)) (R.mul_le_mul_right_r hc hd)
    exact R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans h2 h1)) (RE.eqvQ [x, c]
      (e1 := .add (.const 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .add (.var 1) (.neg (.var 0))) (by decide +kernel)))

def ivs_algL : CE := .mul (.mul (.var 0) (.var 1)) (.add (.var 3) (.neg (.var 2)))
def ivs_algR : CE := .add (.mul (.var 0) (.mul (.var 3) (.var 1))) (.neg (.mul (.var 1) (.mul (.var 2) (.var 0))))

theorem ivs_alg (Ia Ib a b : C) : Eqv ((Ia * Ib) * (b + -a)) (Ia * (b * Ib) + -(Ib * (a * Ia))) := by
  have e : Eqv (ivs_algL.toC [Ia, Ib, a, b]) (ivs_algR.toC [Ia, Ib, a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **`1/a − 1/b = (b − a)/(ab)`.** -/
theorem inv_sub (a b : C) (ha : Apart0 a) (hb : Apart0 b) :
    Eqv (invA a ha + -invA b hb) ((invA a ha * invA b hb) * (b + -a)) :=
  eqv_symm (eqv_trans (ivs_alg _ _ _ _) (add_respects (eqv_trans (mul_respects (eqv_refl _)
    (mul_invA b hb)) (mul_one_eqv _)) (neg_respects (eqv_trans (mul_respects (eqv_refl _)
      (mul_invA a ha)) (mul_one_eqv _)))))

theorem uci_inv_q (c k : Nat) :
    Q.Le (qn (2 * (c + 1)) * qn (2 * (c + 1)) * invSucc ((2 * (c + 1)) * (2 * (c + 1)) * (k + 1))) (invSucc k) :=
  Q.le_of_eqv_of_le (show Q.Eqv (qn ((2 * (c + 1)) * (2 * (c + 1))) * invSucc ((2 * (c + 1)) * (2 * (c + 1)) * (k + 1)))
      (qn (2 * (c + 1)) * qn (2 * (c + 1)) * invSucc ((2 * (c + 1)) * (2 * (c + 1)) * (k + 1))) by pring)
    (Q.ofNat_mul_invSucc_le (Nat.le_succ _))

/-- `1/f` is uniformly continuous where `|f| ≥ 1/(c+1)`. -/
theorem uci_inv {f : R → C} {M : Nat} {ω : Nat → Nat} {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (f t)))
    (hf : UCI f M ω) :
    UCI (fun t => invA (f t) ⟨c, hlow t⟩) M (fun k => ω ((2 * (c + 1)) * (2 * (c + 1)) * (k + 1))) := by
  intro k s t hs ht hst
  have e := hf _ s t hs ht hst
  have i1 := n1_invA_le (f s) ⟨c, hlow s⟩
  have i2 := n1_invA_le (f t) ⟨c, hlow t⟩
  refine R.le_trans (R.le_of_eqv (n1_respects (inv_sub _ _ _ _))) (R.le_trans (n1_mul_le _ _)
    (R.le_trans (rmul_le2 (R.le_trans (n1_mul_le _ _) (rmul_le2 i1 i2 (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))
      (R.le_trans (R.le_of_eqv (n1_sub_comm _ _)) e) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _)))
      (n1_nonneg _)) ?_))
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.ofQ_mulE _ _) (R.eqv_refl _)) (R.ofQ_mulE _ _)))
    (R.ofQ_le (uci_inv_q c k))

theorem udr_re1 (x y : R) : R.Eqv (y + (x + -y)) x :=
  RE.eqvQ [x, y] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) (by decide +kernel)

theorem udr_q (Bg w k : Nat) :
    Q.Le ((invSucc 0 + qn Bg) * invSucc (w + (Bg + 1) * (k + 1))) (invSucc k) :=
  Q.le_of_eqv_of_le (show Q.Eqv (qn (Bg + 1) * invSucc (w + (Bg + 1) * (k + 1)))
      ((invSucc 0 + qn Bg) * invSucc (w + (Bg + 1) * (k + 1))) by pring)
    (Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_add_left ((Bg + 1) * (k + 1)) w) (Nat.le_succ _)))

/-- **Uniform continuity from a derivative bound**. -/
theorem uci_of_derivRM {G g : R → C} {M : Nat} {ω : Nat → Nat} (hM : 1 ≤ M) (hG : HasDerivRM G g M ω)
    {Bg : Nat} (hg : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (n1 (g x)) (R.ofQ (qn Bg)))
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) :
    UCI G M (fun k => ω 0 + (Bg + 1) * (k + 1)) := by
  intro k x y hx hy hxy
  have h1 : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω 0))) := R.le_trans hxy (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right (ω 0) ((Bg + 1) * (k + 1)))))
  have hM' : R.Le (R.abs (x + -y)) (R.ofQ (qn M)) := R.le_trans h1 (R.le_trans (R.ofQ_le (Q.invSucc_le_one _))
    (R.ofQ_le (Q.le_trans (show Q.Le 1 (qn 1) by decide) (qn_le_of hM))))
  have D := hG 0 y (x + -y) hy hM' h1
  have hx' : Eqv (G (y + (x + -y))) (G x) := hGe _ _ (udr_re1 x y)
  have b : R.Le (n1 (G x + -G y)) ((R.ofQ (invSucc 0) + R.ofQ (qn Bg)) * R.abs (x + -y)) := by
    refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm hx') (eqv_refl _))) (R.le_of_eqv_of_le (n1_respects
      (diff_eqv _ _ (g y) (ofR (x + -y)))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add D (R.le_trans (n1_mul_le _ _)
        (R.mul_le_mul_right_r (hg y hy) (n1_nonneg _)))) (R.le_of_eqv ?_))))
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (n1_ofR _)))
      (RE.eqvQ [R.ofQ (qn Bg), R.abs (x + -y)] (e1 := .add (.mul (.const (invSucc 0)) (.var 1)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.add (.const (invSucc 0)) (.var 0)) (.var 1)) (by decide +kernel))
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 0) + R.ofQ (qn Bg)) :=
    R.le_trans (R.ofQ_le (Q.le_trans (Q.invSucc_nonneg 0) (q_le_add _ _ (Q.ofNat_nonneg Bg)))) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  have hxy' : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω 0 + (Bg + 1) * (k + 1)))) := hxy
  have m1 := R.mul_le_mul_left hc0 hxy'
  have q1 : R.Le ((R.ofQ (invSucc 0) + R.ofQ (qn Bg)) * R.ofQ (invSucc (ω 0 + (Bg + 1) * (k + 1)))) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_of_eqv (R.mul_respects R.ofQ_add (R.eqv_refl _))) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _))
      (R.ofQ_le (udr_q Bg (ω 0) k)))
  exact R.le_trans b (R.le_trans m1 q1)

/-- **`Re f ≤ Re g` on `[−M, M]` ⇒ `Re∫f ≤ Re∫g`.** -/
theorem intI_re_monoM {f g : R → C} {M : Nat} {ω1 ω2 : Nat → Nat} (hf : UCI f M ω1) (hg : UCI g M ω2)
    {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (hab : Q.Le a b)
    (hle : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (f y).re (g y).re) :
    R.Le (intI f hf ha hb).re (intI g hg ha hb).re := by
  have hn := uci_neg hf
  have hd := uci_add hg hn
  have h0 := intI_dom (uciC (ofR (R.ofQ 0)) M) hd ha hb hab (fun y hy =>
    R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_refl _))) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.sub_self_eqv (f y).re)))
      (R.add_le_add (hle y hy) (R.le_refl _))))
  have e := eqv_trans (intI_add hg hn hd ha hb) (add_respects (eqv_refl _) (intI_neg hf hn ha hb))
  have h0' : R.Le (R.ofQ 0) ((intI g hg ha hb).re + -(intI f hf ha hb).re) :=
    R.le_trans (n1_nonneg _) (R.le_trans h0 (R.le_of_eqv e.1))
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [(intI f hf ha hb).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    (by decide +kernel))) (R.le_trans (R.add_le_add (R.le_refl _) h0') (R.le_of_eqv ?_))
  exact RE.eqvQ [(intI f hf ha hb).re, (intI g hg ha hb).re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) (by decide +kernel)

end C

end TDLean.PureReal
