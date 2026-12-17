/-
  TDLean.Constructive.CxThreeStart -- **W411: the start of the three-circles chain for `(s−1)ζ(s)`**.

  * `Cx.TChain.re0_le`: if `|G(w)|² ≤ (n+1)|G(c₀)|²` on the first disk, then `Re L₀ ≤ log(n+1)` there.
  * `Cx.zeta1_mul_eq`: `zeta1 = (s−1)ζ(s)` on `Re s > 1`.
  * **`Cx.start_ratio`**: near `c₀ = 2 + iy₀` (`|w − c₀| ≤ 1/4`), `|G(w)|² ≤ 14112 |G(c₀)|²` for `G = (s−1)ζ(s)`,
    uniformly in the height `y₀`: the start bound `α₀ = log 14112` of the chain is absolute.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeIter
import TDLean.Constructive.CxEFRefl
import TDLean.Constructive.CxPolyLowAsm
import TDLean.Constructive.CxKnDesc
import TDLean.Constructive.CxZetaLowMu
import TDLean.Constructive.CxURegion
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrpN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try iring))


namespace TChain

variable (T : TChain)

theorem q_nsq_pos (k : Nat) : Q.Le (invSucc (2 * (k + 1) * (k + 1))) (invSucc 1 * (invSucc k * invSucc k)) := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

/-- `|G(c_i)|² ≥ 1/(2(k+1)²+1)`. -/
theorem nsq_pos (i : Nat) : R.Le (R.ofQ (invSucc (2 * (T.kc + 1) * (T.kc + 1)))) (normSq (T.G (T.c i))) := by
  have h := T.ap i
  refine R.le_trans ?_ (normSq_ge_half _)
  refine R.le_trans (R.ofQ_le (q_nsq_pos T.kc)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) ?_)
  exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
    (rmul_le2 h h (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))))

/-- **The start bound**: `|G(w)|² ≤ (n+1)|G(c₀)|²` on `D(c₀, 2R₁)` gives `Re L₀ ≤ log(n+1)` there. -/
theorem re0_le {n : Nat}
    (hM : ∀ w, R.Le (norm (w + -T.c 0)) (R.ofQ (mq 2 * T.R1)) →
      R.Le (normSq (T.G w)) (R.ofQ (mq (n + 1)) * normSq (T.G (T.c 0))))
    (w : Cx) (hw : R.Le (norm (w + -T.c 0)) (R.ofQ (mq 2 * T.R1))) : R.Le (T.L 0 w).re (R.lnat n) := by
  have e := T.nsq_eq 0 w (R.le_trans hw (R.ofQ_le (q24 _ T.hR1)))
  have hp := T.nsq_pos 0
  have hm := hM w hw
  have hX0 : R.Le (R.ofQ 0) (normSq (T.G (T.c 0))) := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hp
  generalize normSq (T.G (T.c 0)) = X at e hp hm hX0
  generalize (T.L 0 w).re = u at e
  generalize normSq (T.G w) = Y at e hm
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (n + 1))) := R.ofQ_le (one_le_mq_succ' n)
  have eL : R.Eqv (R.exp (R.lnat n + R.lnat n)) (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat n) (R.exp_lnat n))
  have hc : R.Le (X * R.exp (u + u)) (X * R.exp (R.lnat n + R.lnat n)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans hm ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const (mq (n + 1))) (.var 0))
      (e2 := .mul (.var 0) (.mul (.const (mq (n + 1))) (.const 1))) fun v => by qr2)) ?_
    refine R.le_trans (R.mul_le_mul_left' hX0 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1)) ?_
    exact R.mul_le_mul_left' hX0 (R.le_of_eqv (R.eqv_symm eL))
  have h2 := R.le_of_exp_le (R.le_cancel hp hc)
  refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    fun v => by qrp)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h2) (R.le_of_eqv ?_))
  exact RE.eqv [R.lnat n] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by qrp

end TChain

/-! ## `(s−1)ζ(s)` near `2 + iy₀` -/

/-- `zeta1 = (s−1)ζ(s)` on `Re s > 1`. -/
theorem zeta1_mul_eq {j j' S' k : Nat} {s : Cx} (hz : ZHalf j s) (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1))))
    (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    Eqv (zeta1 j' S' s hs' hS') ((s + -ofR (R.ofQ 1)) * zeta j s hz) := by
  have z1 : Eqv (zeta j s hz) (inv (s + -ofR (R.ofQ 1)) ⟨k, hk⟩ + eta j' S' s hs' hS') :=
    zeta_eqv_zetaC hz hs' hS' ⟨k, hk⟩
  exact eqv_symm (eqv_trans (mul_respects (eqv_refl _) z1) (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ _) (eqv_refl _))))

/-- `|a + b|² ≤ 2(|a|² + |b|²)`. -/
theorem nsq_add_le (a b : Cx) : R.Le (normSq (a + b)) (R.ofQ 2 * (normSq a + normSq b)) := by
  change R.Le ((a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im))
    (R.ofQ 2 * ((a.re * a.re + a.im * a.im) + (b.re * b.re + b.im * b.im)))
  have h1 := R.mul_self_nonneg (a.re + -b.re)
  have h2 := R.mul_self_nonneg (a.im + -b.im)
  refine R.le_trans (R.le_of_eqv (RE.eqv [a.re, b.re, a.im, b.im]
    (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))))
      (.const 0)) fun v => by qr2))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.add_nonneg' h1 h2)) (R.le_of_eqv ?_))
  exact RE.eqv [a.re, b.re, a.im, b.im]
    (e1 := .add (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))))
      (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))
        (.mul (.add (.var 2) (.neg (.var 3))) (.add (.var 2) (.neg (.var 3))))))
    (e2 := .mul (.const 2) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2)))
      (.add (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3))))) fun v => by qrp

theorem nsq_nonneg (z : Cx) : R.Le (R.ofQ 0) (normSq z) := R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)

theorem sub_split (w c u : Cx) : Eqv (w + -u) ((c + -u) + (w + -c)) :=
  ⟨RE.eqv [w.re, c.re, u.re] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2,
   RE.eqv [w.im, c.im, u.im] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2⟩

/-- `|c − 1|² ≥ 1` at `c = 2 + iy₀`. -/
theorem nsq_c_one (y0 : Q) {c : Cx} (hc : Eqv c (ctr 2 y0)) : R.Le (R.ofQ 1) (normSq (c + -ofR (R.ofQ 1))) := by
  refine R.le_trans ?_ (R.le_of_eqv (normSq_respects (add_respects (eqv_symm hc) (eqv_refl _))))
  change R.Le (R.ofQ 1) ((R.ofQ 2 + -R.ofQ 1) * (R.ofQ 2 + -R.ofQ 1) + (R.ofQ y0 + -R.ofQ 0) * (R.ofQ y0 + -R.ofQ 0))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.mul (.add (.const 2) (.neg (.const 1))) (.add (.const 2) (.neg (.const 1)))) (.const 0))
    fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

/-- **The start ratio**: for `G = (s−1)ζ(s)` and `|w − c₀| ≤ 1/4`, `c₀ = 2 + iy₀`: `|G(w)|² ≤ 14112 |G(c₀)|²`. -/
theorem start_ratio {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
    (hy : Q.Le (Q.abs y0) (mq Sy)) (h1 : Q.Le σL 1) {c w : Cx} (hc : Eqv c (ctr 2 y0))
    (hw : R.Le (norm (w + -c)) (R.ofQ (invSucc 3))) :
    R.Le (normSq (Gz hj h0 h3 hy w)) (R.ofQ (mq 14112) * normSq (Gz hj h0 h3 hy c)) := by
  have hre : R.Le (R.abs (w.re + -R.ofQ 2)) (R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hc.1)))))
      (R.le_trans (abs_re_le (w + -c)) hw)
  have him : R.Le (R.abs (w.im + -R.ofQ y0)) (R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hc.2)))))
      (R.le_trans (abs_im_le (w + -c)) hw)
  have lo := lo_of_absQ hre
  have hi := hi_of_absQ hre
  have hRw : Reg σL y0 w := ⟨R.le_trans (R.ofQ_le (Q.le_trans h1 (by decide))) lo,
    R.le_trans hi (R.ofQ_le (by decide)), R.le_trans him (R.ofQ_le (by decide))⟩
  have hc2 : Reg σL y0 (ctr 2 y0) :=
    ⟨R.ofQ_le (Q.le_trans h1 (by decide)), R.ofQ_le (by decide), R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (by decide))⟩
  have hRc : Reg σL y0 c := reg_resp (eqv_symm hc) hc2
  have hzw : ZHalf 1 w := R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' 1 (invSucc 1))))
    (R.le_trans (R.ofQ_le (by decide : Q.Le (1 + invSucc 1) (2 + -invSucc 3))) lo)
  have hzc : ZHalf 0 c := R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' 1 (invSucc 0))))
    (R.le_trans (R.ofQ_le (by decide : Q.Le (1 + invSucc 0) 2)) (R.le_of_eqv (R.eqv_symm hc.1)))
  have hkw : R.Le (R.ofQ (invSucc 1)) (norm (w + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
    show R.Le _ (w.re + -R.ofQ 1)
    refine R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 1) ((2 + -invSucc 3) + -1))) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .const ((2 + -invSucc 3) + -1)) (e2 := .add (.const (2 + -invSucc 3)) (.neg (.const 1)))
        fun _ => Q.eqv_refl _)) (R.add_le_add lo (R.le_refl _)))
  have hkc : R.Le (R.ofQ (invSucc 0)) (norm (c + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
    show R.Le _ (c.re + -R.ofQ 1)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 2) (.neg (.const 1)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.le_of_eqv (R.eqv_symm hc.1)) (R.le_refl _))
  have ew := (reg_edom hj h0 h3 hy hRw)
  have ec := (reg_edom hj h0 h3 hy hRc)
  have nW : R.Eqv (normSq (Gz hj h0 h3 hy w)) (normSq (w + -ofR (R.ofQ 1)) * normSq (zeta 1 w hzw)) :=
    R.eqv_trans (normSq_respects (eqv_trans (Gz_eq hj h0 h3 hy hRw ew.1 ew.2) (zeta1_mul_eq hzw hkw _ _))) (normSq_mul _ _)
  have nC : R.Eqv (normSq (Gz hj h0 h3 hy c)) (normSq (c + -ofR (R.ofQ 1)) * normSq (zeta 0 c hzc)) :=
    R.eqv_trans (normSq_respects (eqv_trans (Gz_eq hj h0 h3 hy hRc ec.1 ec.2) (zeta1_mul_eq hzc hkc _ _))) (normSq_mul _ _)
  have hz7 : R.Le (norm (zeta 1 w hzw)) (R.ofQ (mq 7)) := zeta_norm_le hzw
  have hZw : R.Le (normSq (zeta 1 w hzw)) (R.ofQ (mq 7) * R.ofQ (mq 7)) :=
    R.le_trans (normSq_le_norm_sq _) (rmul_le2 hz7 hz7 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hl : R.Le (R.ofQ (invSucc 5)) (norm (zeta 0 c hzc)) := zeta_lower_mu hzc
  have hZc : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc 5) * R.ofQ (invSucc 5))) (normSq (zeta 0 c hzc)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 hl hl (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))))
      (normSq_ge_half _)
  have hP := nsq_c_one y0 hc
  have hP0 : R.Le (R.ofQ 0) (normSq (c + -ofR (R.ofQ 1))) := nsq_nonneg _
  have hwc : R.Le (normSq (w + -c)) (normSq (c + -ofR (R.ofQ 1))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 hw hw (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 3 * invSucc 3) 1)) hP)))
  have hA : R.Le (normSq (w + -ofR (R.ofQ 1)))
      (R.ofQ 2 * (normSq (c + -ofR (R.ofQ 1)) + normSq (c + -ofR (R.ofQ 1)))) :=
    R.le_trans (R.le_of_eqv (normSq_respects (sub_split w c _))) (R.le_trans (nsq_add_le _ _)
      (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.add_le_add (R.le_refl _) hwc)))
  generalize normSq (c + -ofR (R.ofQ 1)) = P at hP hP0 hwc hA nC
  refine R.le_trans (R.le_of_eqv nW) (R.le_trans (rmul_le2 hA hZw (R.mul_nonneg (R.ofQ_le (by decide))
    (R.add_nonneg' hP0 hP0)) (nsq_nonneg _)) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' hP0 hZc)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm nC))))))
  exact RE.eqv [P] (e1 := .mul (.mul (.const 2) (.add (.var 0) (.var 0))) (.mul (.const (mq 7)) (.const (mq 7))))
    (e2 := .mul (.const (mq 14112)) (.mul (.var 0) (.mul (.const (invSucc 1)) (.mul (.const (invSucc 5)) (.const (invSucc 5))))))
    fun v => by qrpN

end Cx

end TDLean.Constructive
