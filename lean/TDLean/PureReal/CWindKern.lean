/-
  TDLean.PureReal.CWindKern -- **H148: the truncated kernel `1/(z − p)`, Lipschitz with an explicit constant, with no
  axioms at all** (the parts of `TDLean.Constructive.CxWinding` the height-308 chain uses for the winding number of a
  function).

  * `|z − p|²` (`C.dsq`), the weight `m²/max(1, m²|z − p|²)` (`C.wK`, through `R.invC 0`) and **the kernel**
    `kern(z) = conj(z − p) · wK` (`C.kern`): `(z − p) · kern(z) = 1` where `m²|z − p|² ≥ 1` (`C.kern_mul`), so
    `kern = 1/(z − p)` there (`C.kern_eq_inv`).
  * On the box `|Re z − p_x|, |Im z − p_y| ≤ B` (`C.PBox`): `|wK| ≤ m²` (`C.wK_bd`), `wK` is Lipschitz
    (`C.wK_lip`), and **`kern` is Lipschitz with constant `kL m B = 2(m² + B·m⁴·2B)`** (`C.kern_lip`), hence
    uniformly continuous with the modulus as data (`C.kern_ucs`).

  Guards: `TDLean/Audit/PureRealWave188.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHoloBase308
import TDLean.PureReal.CArctan
import TDLean.PureReal.CBox
import TDLean.PureReal.CZetaMisc
import TDLean.PureReal.CLogHolo

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.invC0_respects {x y : R} (h : R.Eqv x y) : R.Eqv (R.invC 0 x) (R.invC 0 y) :=
  R.eqv_of_abs_sub_le_zero (R.le_trans (R.invC_lip 0 _ _) (R.le_of_eqv (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (R.eqv_trans
      (R.add_respects h (R.eqv_refl _)) (R.sub_self_eqv y))) (RE.eqv [] (e1 := .abs (.const 0))
        (e2 := .const 0) fun _ => (show Q.Eqv (Q.abs 0) 0 by decide))))
    (RE.eqvQ [] (e1 := .mul (.const (qn ((0 + 1) * (0 + 1)))) (.const 0)) (e2 := .const 0)
      (by decide +kernel)))))

namespace C

theorem rle_mul_r {a b c : R} (h : R.Le a b) (hb : R.Le (R.ofQ 0) b) (hc : R.Le (R.ofQ 0) c) :
    R.Le (a * c) (b * c) := rmul_le2 h (R.le_refl c) hb hc

/-- `|z − p|²`. -/
abbrev dsq (px py : Q) (z : C) : R :=
  (z.re + -R.ofQ px) * (z.re + -R.ofQ px) + (z.im + -R.ofQ py) * (z.im + -R.ofQ py)

/-- `m²/max(1, m²|z − p|²)`. -/
abbrev wK (px py : Q) (m : Nat) (z : C) : R :=
  R.ofQ (qn (m * m)) * R.invC 0 (R.ofQ (qn (m * m)) * dsq px py z)

/-- **The kernel** `conj(z − p) · m²/max(1, m²|z − p|²)`: `1/(z − p)` where `|z − p| ≥ 1/m`. -/
def kern (px py : Q) (m : Nat) (z : C) : C :=
  ⟨(z.re + -R.ofQ px) * wK px py m z, -((z.im + -R.ofQ py) * wK px py m z)⟩

theorem kern_mul {px py : Q} {m : Nat} {z : C}
    (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m * m)) * dsq px py z)) :
    Eqv ((z + -ctr px py) * kern px py m z) (ofR (R.ofQ 1)) :=
  ⟨R.eqv_trans (RE.eqvQ [z.re + -R.ofQ px, z.im + -R.ofQ py,
      R.invC 0 (R.ofQ (qn (m * m)) * dsq px py z), R.ofQ (qn (m * m))]
    (e1 := .add (.mul (.var 0) (.mul (.var 0) (.mul (.var 3) (.var 2))))
      (.neg (.mul (.var 1) (.neg (.mul (.var 1) (.mul (.var 3) (.var 2)))))))
    (e2 := .mul (.mul (.var 3) (.add (.mul (.var 0) (.var 0))
      (.mul (.var 1) (.var 1)))) (.var 2)) (by decide +kernel)) (R.mul_invC h),
   RE.eqvQ [z.re + -R.ofQ px, z.im + -R.ofQ py, R.invC 0 (R.ofQ (qn (m * m)) * dsq px py z), R.ofQ (qn (m * m))]
    (e1 := .add (.mul (.var 0) (.neg (.mul (.var 1) (.mul (.var 3) (.var 2)))))
      (.mul (.var 1) (.mul (.var 0) (.mul (.var 3) (.var 2)))))
    (e2 := .const 0) (by decide +kernel)⟩

/-- **`kern = 1/(z − p)`** where `m²|z − p|² ≥ 1`. -/
theorem kern_eq_inv {px py : Q} {m : Nat} {z : C}
    (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m * m)) * dsq px py z))
    (a : Apart0 (z + -ctr px py)) : Eqv (kern px py m z) (invA (z + -ctr px py) a) :=
  inv_unique (kern_mul h) (mul_invA _ a)

theorem kern_respects (px py : Q) (m : Nat) {a b : C} (h : Eqv a b) :
    Eqv (kern px py m a) (kern px py m b) := by
  have hw : R.Eqv (wK px py m a) (wK px py m b) := R.mul_respects (R.eqv_refl _)
    (R.invC0_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects
      (R.add_respects h.1 (R.eqv_refl _)) (R.add_respects h.1 (R.eqv_refl _))) (R.mul_respects
        (R.add_respects h.2 (R.eqv_refl _)) (R.add_respects h.2 (R.eqv_refl _))))))
  exact ⟨R.mul_respects (R.add_respects h.1 (R.eqv_refl _)) hw,
    R.neg_respects (R.mul_respects (R.add_respects h.2 (R.eqv_refl _)) hw)⟩

/-- The box `|Re z − p_x| ≤ B`, `|Im z − p_y| ≤ B`. -/
abbrev PBox (px py : Q) (B : Nat) (z : C) : Prop :=
  R.Le (R.abs (z.re + -R.ofQ px)) (R.ofQ (qn B)) ∧ R.Le (R.abs (z.im + -R.ofQ py)) (R.ofQ (qn B))

theorem qn_nn (m : Nat) : R.Le (R.ofQ 0) (R.ofQ (qn m)) := R.ofQ_le (Q.ofNat_nonneg m)

theorem wkb_alg (a : Nat) : Q.Eqv (qn a * qn (0 + 1)) (qn a) := by pring

theorem wK_bd (px py : Q) (m : Nat) (z : C) :
    R.Le (R.abs (wK px py m z)) (R.ofQ (qn (m * m))) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rle_mul_r (abs_ofQ_mq _) (qn_nn _)
    (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.invC_bound 0 _))
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (wkb_alg _))))))

theorem ssl_alg (B : Nat) (x : Q) : Q.Eqv (x * (qn B + qn B)) (qn (2 * B) * x) := by pring

/-- `|x² − y²| ≤ 2B |x − y|` for `|x|, |y| ≤ B`. -/
theorem sq_sub_le {x y : R} {B : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn B)))
    (hy : R.Le (R.abs y) (R.ofQ (qn B))) :
    R.Le (R.abs (x * x + -(y * y))) (R.ofQ (qn (2 * B)) * R.abs (x + -y)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [x, y]
    (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1))) (by decide +kernel)))
    (R.abs_mul_eqv _ _))) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.le_trans
      (R.abs_add_le _ _) (R.add_le_add hx hy))) (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
        (e1 := .mul (.var 0) (.add (.const (qn B)) (.const (qn B))))
        (e2 := .mul (.const (qn (2 * B))) (.var 0)) fun v => ssl_alg B (v 0))))

theorem prod_lip {a a' s s' : R} {B S : Nat} (ha' : R.Le (R.abs a') (R.ofQ (qn B)))
    (hs : R.Le (R.abs s) (R.ofQ (qn S))) :
    R.Le (R.abs (a * s + -(a' * s')))
      (R.ofQ (qn S) * R.abs (a + -a') + R.ofQ (qn B) * R.abs (s + -s')) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqvQ [a, a', s, s']
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))
      (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) (by decide +kernel))))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add
      (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_of_eqv_of_le (R.mul_comm _ _)
        (rle_mul_r hs (qn_nn _) (R.abs_nonneg _))))
      (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rle_mul_r ha' (qn_nn _) (R.abs_nonneg _)))))

theorem wkl_alg1 (B : Nat) (a b : Q) : Q.Eqv (qn (2 * B) * a + qn (2 * B) * b) (qn (2 * B) * (a + b)) := by pring

theorem wkl_alg2 (m B : Nat) (n : Q) :
    Q.Eqv (qn (m * m) * (qn ((0 + 1) * (0 + 1)) * (qn (m * m) * (qn (2 * B) * n))))
      (qn (m * m * (m * m) * (2 * B)) * n) := by pring

theorem wK_lip (px py : Q) (m : Nat) {B : Nat} {z w : C} (hz : PBox px py B z)
    (hw : PBox px py B w) :
    R.Le (R.abs (wK px py m z + -wK px py m w))
      (R.ofQ (qn (m * m * (m * m) * (2 * B))) * n1 (z + -w)) := by
  have hN : R.Le (R.abs (dsq px py z + -dsq px py w)) (R.ofQ (qn (2 * B)) * n1 (z + -w)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqvQ [z.re + -R.ofQ px, w.re + -R.ofQ px,
      z.im + -R.ofQ py, w.im + -R.ofQ py]
      (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2))) (.neg (.add
        (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3)))))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
        (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (by decide +kernel))))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (sq_sub_le hz.1 hw.1)
        (sq_sub_le hz.2 hw.2)) ?_))
    have e1 : R.Eqv (z.re + -R.ofQ px + -(w.re + -R.ofQ px)) (z + -w).re :=
      RE.eqvQ [z.re, w.re, R.ofQ px] (e1 := .add (.add (.var 0) (.neg (.var 2)))
        (.neg (.add (.var 1) (.neg (.var 2))))) (e2 := .add (.var 0) (.neg (.var 1)))
        (by decide +kernel)
    have e2 : R.Eqv (z.im + -R.ofQ py + -(w.im + -R.ofQ py)) (z + -w).im :=
      RE.eqvQ [z.im, w.im, R.ofQ py] (e1 := .add (.add (.var 0) (.neg (.var 2)))
        (.neg (.add (.var 1) (.neg (.var 2))))) (e2 := .add (.var 0) (.neg (.var 1)))
        (by decide +kernel)
    refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
      (R.abs_respects e1)) (R.mul_respects (R.eqv_refl _) (R.abs_respects e2))) ?_)
    exact RE.eqv [R.abs (z + -w).re, R.abs (z + -w).im]
      (e1 := .add (.mul (.const (qn (2 * B))) (.var 0)) (.mul (.const (qn (2 * B))) (.var 1)))
      (e2 := .mul (.const (qn (2 * B))) (.add (.var 0) (.var 1))) fun v => wkl_alg1 B (v 0) (v 1)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ
    [R.invC 0 (R.ofQ (qn (m * m)) * dsq px py z), R.invC 0 (R.ofQ (qn (m * m)) * dsq px py w), R.ofQ (qn (m * m))]
    (e1 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 2) (.var 1))))
    (e2 := .mul (.var 2) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)))
    (R.abs_mul_eqv _ _))) (R.le_trans (rle_mul_r (abs_ofQ_mq _) (qn_nn _) (R.abs_nonneg _))
      (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.invC_lip 0 _ _)) ?_))
  refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [dsq px py z, dsq px py w, R.ofQ (qn (m * m))]
      (e1 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 2) (.var 1))))
      (e2 := .mul (.var 2) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)))
      (R.abs_mul_eqv _ _))) (rle_mul_r (abs_ofQ_mq _) (qn_nn _) (R.abs_nonneg _))))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
    (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hN))) ?_
  exact R.le_of_eqv (RE.eqv [n1 (z + -w)]
    (e1 := .mul (.const (qn (m * m))) (.mul (.const (qn ((0 + 1) * (0 + 1)))) (.mul
      (.const (qn (m * m))) (.mul (.const (qn (2 * B))) (.var 0)))))
    (e2 := .mul (.const (qn (m * m * (m * m) * (2 * B)))) (.var 0)) fun v => wkl_alg2 m B (v 0))

/-- The Lipschitz constant of `kern` on the box of half-width `B`. -/
abbrev kL (m B : Nat) : Nat := 2 * (m * m + B * (m * m * (m * m) * (2 * B)))

theorem kl_alg (m B : Nat) (n : Q) :
    Q.Eqv ((qn (m * m) * n + qn B * (qn (m * m * (m * m) * (2 * B)) * n)) +
      (qn (m * m) * n + qn B * (qn (m * m * (m * m) * (2 * B)) * n))) (qn (kL m B) * n) := by
  show Q.Eqv _ (qn (2 * (m * m + B * (m * m * (m * m) * (2 * B)))) * n)
  pring

theorem kern_lip (px py : Q) (m : Nat) {B : Nat} {z w : C} (hz : PBox px py B z)
    (hw : PBox px py B w) :
    R.Le (n1 (kern px py m z + -kern px py m w)) (R.ofQ (qn (kL m B)) * n1 (z + -w)) := by
  have hl := wK_lip px py m hz hw
  have er : R.Eqv (z.re + -R.ofQ px + -(w.re + -R.ofQ px)) (z + -w).re :=
    RE.eqvQ [z.re, w.re, R.ofQ px] (e1 := .add (.add (.var 0) (.neg (.var 2)))
      (.neg (.add (.var 1) (.neg (.var 2))))) (e2 := .add (.var 0) (.neg (.var 1))) (by decide +kernel)
  have ei : R.Eqv (z.im + -R.ofQ py + -(w.im + -R.ofQ py)) (z + -w).im :=
    RE.eqvQ [z.im, w.im, R.ofQ py] (e1 := .add (.add (.var 0) (.neg (.var 2)))
      (.neg (.add (.var 1) (.neg (.var 2))))) (e2 := .add (.var 0) (.neg (.var 1))) (by decide +kernel)
  have hre : R.Le (R.abs (z.re + -R.ofQ px + -(w.re + -R.ofQ px))) (n1 (z + -w)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects er)) (abs_re_le _)
  have him : R.Le (R.abs (z.im + -R.ofQ py + -(w.im + -R.ofQ py))) (n1 (z + -w)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects ei)) (abs_im_le _)
  have p1 := R.le_trans (prod_lip (s' := wK px py m w) hw.1 (wK_bd px py m z))
    (R.add_le_add (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hre) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hl))
  have p2 := R.le_trans (prod_lip (s' := wK px py m w) hw.2 (wK_bd px py m z))
    (R.add_le_add (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) him) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hl))
  show R.Le (R.abs ((z.re + -R.ofQ px) * wK px py m z + -((w.re + -R.ofQ px) * wK px py m w)) +
    R.abs (-((z.im + -R.ofQ py) * wK px py m z) + - -((w.im + -R.ofQ py) * wK px py m w))) _
  refine R.le_trans (R.add_le_add p1 (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects
    (RE.eqvQ [(z.im + -R.ofQ py) * wK px py m z, (w.im + -R.ofQ py) * wK px py m w]
      (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (by decide +kernel))) (R.abs_neg_eqv _)) p2)) ?_
  exact R.le_of_eqv (RE.eqv [n1 (z + -w)]
    (e1 := .add (.add (.mul (.const (qn (m * m))) (.var 0)) (.mul (.const (qn B))
      (.mul (.const (qn (m * m * (m * m) * (2 * B)))) (.var 0)))) (.add (.mul (.const
      (qn (m * m))) (.var 0)) (.mul (.const (qn B)) (.mul (.const (qn (m * m * (m * m) *
      (2 * B)))) (.var 0)))))
    (e2 := .mul (.const (qn (kL m B))) (.var 0)) fun v => kl_alg m B (v 0))

/-- **`kern` is uniformly continuous on the box**, the modulus as data. -/
theorem kern_ucs (px py : Q) (m B : Nat) :
    UCS (PBox px py B) (kern px py m) (fun k => kL m B * (k + 1)) :=
  fun k _ _ hz hw h => R.le_trans (kern_lip px py m hz hw) (R.le_trans (R.mul_le_mul_ofQ
    (Q.ofNat_nonneg _) h) (R.le_of_eqv_of_le (R.ofQ_mulE _ _)
      (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))

end C

end TDLean.PureReal
