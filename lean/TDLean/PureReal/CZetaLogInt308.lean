/-
  TDLean.PureReal.CZetaLogInt308 -- **H235: `log |g|` for a uniformly continuous `g`, and `ζ` along a horizontal
  segment, with no axioms at all** (the parts of `TDLean.Constructive.CxZetaLogInt` the height-308 chain uses):
  the clamped logarithm `R.logC`, `log |g| = ½ log |g|²` (`C.logAbsU`) uniformly continuous with an explicit modulus
  (`C.logAbsU_ucOn`); `ζ(σ + ih)` for `σ ∈ [½, 17/10]` clamped (`C.zseg`), uniformly continuous (`C.zseg_uc`) and
  bounded by the Euler–Maclaurin bound `zEB` (`C.zseg_upper`). The Lipschitz constant of `log` is the tower's
  `eB (M + c + 1)` (`R.log_lip`, H88) instead of the constructive Taylor-inverse constant.

  Guards: `TDLean/Audit/PureRealWave275.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMBridge308
import TDLean.PureReal.CEMBd308
import TDLean.PureReal.CZetaLine308
import TDLean.PureReal.CLogHolo
import TDLean.PureReal.CFTCReal
import TDLean.PureReal.CGamAll308
import TDLean.PureReal.RectInt

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- The logarithm clamped at `1/(c+1)`. -/
def R.logC (c : Nat) (y : R) : R := R.log (R.clampLo (invSucc c) y) (R.clampPB c y)

theorem R.logC_eqv {c : Nat} {y : R} (hy : R.PosBound y) (h : R.Le (R.ofQ (invSucc c)) y) :
    R.Eqv (R.logC c y) (R.log y hy) := R.log_respects _ _ (R.clamp_eqv h)

namespace C

/-- The lower index: `1/(c₂+1) = ½ (1/(c+1))²`. -/
abbrev c2i (c : Nat) : Nat := 2 * c * c + 4 * c + 1

theorem normSq_low {u : C} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) (n1 u)) :
    R.Le (R.ofQ (invSucc (c2i c))) (normSq u) := normSq_lower (z := u) ⟨c, h⟩

theorem nsq_diff_algZ (a b : C) :
    R.Eqv (normSq a + -normSq b) ((a.re + -b.re) * (a.re + b.re) + (a.im + -b.im) * (a.im + b.im)) :=
  RE.eqv [a.re, a.im, b.re, b.im] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.var 2)))
      (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.var 3)))) fun v => by pring

theorem zli_two (B : Nat) : R.Eqv (R.ofQ (qn B) + R.ofQ (qn B)) (R.ofQ (qn (2 * B))) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring))

/-- `|K(a) − K(b)| ≤ 2B ‖a − b‖` for `‖a‖, ‖b‖ ≤ B`. -/
theorem normSq_lip {a b : C} {B : Nat} (ha : R.Le (n1 a) (R.ofQ (qn B))) (hb : R.Le (n1 b) (R.ofQ (qn B))) :
    R.Le (R.abs (normSq a + -normSq b)) (R.ofQ (qn (2 * B)) * n1 (a + -b)) := by
  have hs1 : R.Le (R.abs (a.re + b.re)) (R.ofQ (qn (2 * B))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (abs_re_le a) ha) (R.le_trans (abs_re_le b) hb))
      (R.le_of_eqv (zli_two B)))
  have hs2 : R.Le (R.abs (a.im + b.im)) (R.ofQ (qn (2 * B))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (abs_im_le a) ha) (R.le_trans (abs_im_le b) hb))
      (R.le_of_eqv (zli_two B)))
  have hq : Q.Le 0 (qn (2 * B)) := Q.ofNat_nonneg _
  refine R.le_of_eqv_of_le (R.abs_respects (nsq_diff_algZ a b)) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.abs_mul_le_of hq hs1))
    (R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.abs_mul_le_of hq hs2))) ?_
  exact R.le_of_eqv (RE.eqv [R.abs (a.re + -b.re), R.abs (a.im + -b.im)]
    (e1 := .add (.mul (.const (qn (2 * B))) (.var 0)) (.mul (.const (qn (2 * B))) (.var 1)))
    (e2 := .mul (.const (qn (2 * B))) (.add (.var 0) (.var 1))) fun v => by pring)

/-! ## `log |g|` for a uniformly continuous `g` bounded above and below -/

/-- `log |g(x)| = ½ log |g(x)|²` (the logarithm clamped at `1/(c₂+1)`). -/
abbrev logAbsU (g : R → C) (c : Nat) (x : R) : R := R.ofQ (invSucc 1) * R.logC (c2i c) (normSq (g x))

/-- The Lipschitz constant of `log` on `[1/(c₂+1), B² + 1]`. -/
abbrev lgL (B c : Nat) : Nat := eB (B * B + c2i c + 1)

theorem zli_q (S k : Nat) : Q.Le (invSucc 1 * (qn S * invSucc (S * (k + 1)))) (invSucc k) := by
  have h1 : Q.Le (qn S * invSucc (S * (k + 1))) (invSucc k) := Q.ofNat_mul_invSucc_le (Nat.le_succ _)
  have h0 : Q.Le 0 (qn S * invSucc (S * (k + 1))) :=
    Q.le_of_eqv_of_le (by pring : Q.Eqv ((0 : Q) * 0) 0) (Q.mul_le_mul (Q.le_refl 0) (Q.ofNat_nonneg S) (Q.le_refl 0)
      (Q.invSucc_nonneg _))
  exact Q.le_of_le_of_eqv (Q.mul_le_mul (Q.invSucc_nonneg 1) (Q.invSucc_le_one 1) h0 h1) (by pring)

theorem zli_q2 (L B k : Nat) :
    Q.Le (invSucc 1 * (qn L * (qn (2 * B) * invSucc (L * (2 * B) * (k + 1))))) (invSucc k) :=
  Q.le_of_eqv_of_le (by pring) (zli_q (L * (2 * B)) k)

section Gen
variable {g : R → C} {c B : Nat} (hlow : ∀ x, R.Le (R.ofQ (invSucc c)) (n1 (g x)))
  (hup : ∀ x, R.Le (n1 (g x)) (R.ofQ (qn B)))

include hlow hup in
/-- **`log |g|` is uniformly continuous.** -/
theorem logAbsU_ucOn {ωg : Nat → Nat}
    (huc : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ωg k))) → R.Le (n1 (g x + -g y)) (R.ofQ (invSucc k)))
    (M : Nat) : R.UCOn (logAbsU g c) M (fun k => ωg (lgL B c * (2 * B) * (k + 1))) := fun k x x' _ _ hxx => by
  have hK := fun t => normSq_low (hlow t)
  have hKM : ∀ t, R.Le (R.abs (normSq (g t))) (R.ofQ (qn (B * B))) := fun t =>
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg' (normSq_nonneg _))) (R.le_trans (normSq_le_of_n1 (hup t))
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (Q.qn_mul B B)))))
  have hq : Q.Le 0 (invSucc 1) := Q.invSucc_nonneg 1
  have e1 := R.logC_eqv (R.posBound_of_ge _ (hK x)) (hK x)
  have e2 := R.logC_eqv (R.posBound_of_ge _ (hK x')) (hK x')
  have hL := R.log_lip (c := c2i c) (M := B * B) (R.posBound_of_ge _ (hK x')) (R.posBound_of_ge _ (hK x))
    (hK x') (hK x) (hKM x') (hKM x)
  have hγ := huc (lgL B c * (2 * B) * (k + 1)) x x' hxx
  have hN := normSq_lip (hup x) (hup x')
  have e : R.Eqv (logAbsU g c x + -logAbsU g c x')
      (R.ofQ (invSucc 1) * (R.log (normSq (g x)) (R.posBound_of_ge _ (hK x)) +
        -R.log (normSq (g x')) (R.posBound_of_ge _ (hK x')))) :=
    R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1) (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))
      (RE.eqv [R.log (normSq (g x)) (R.posBound_of_ge _ (hK x)), R.log (normSq (g x')) (R.posBound_of_ge _ (hK x'))]
        (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 1))))
        (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1)))) fun v => by pring)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hq
    (R.abs_ofQ_le (Q.le_of_eqv' (Q.abs_of_nonneg hq)))) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ hq (R.le_trans hL (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans hN
    (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hγ))))) ?_
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.ofQ_mulE _ _)) (R.ofQ_mulE _ _))) (R.ofQ_mulE _ _))) (R.ofQ_le (zli_q2 (lgL B c) B k))

end Gen


/-! ## `ζ` along a horizontal segment -/

/-- `17/10`. -/
def s17 : Q := Q.frac 17 9

theorem q_half_le_s17 : Q.Le (invSucc 1) s17 := by decide

section Seg
variable {h : Q} {H : Nat} (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (qn H))

/-- The segment point `σ + ih`, `σ` clamped to `[½, 17/10]`. -/
abbrev zsp (h : Q) (x : R) : C := hp h (invSucc 1) s17 x

theorem zsp_strip (h : Q) (x : R) : ZStrip 1 (zsp h x) := R.clampQ_lo _ _ x

include hhH in
theorem zsp_norm (x : R) : R.Le (n1 (zsp h x)) (R.ofQ (qn (H + 2))) := by
  have hc1 := R.clampQ_lo (invSucc 1) s17 x
  have hc2 := R.clampQ_hi q_half_le_s17 x
  have habs : R.Le (R.abs (R.clampQ (invSucc 1) s17 x)) (R.ofQ (qn 2)) :=
    R.abs_le_of_two (R.le_trans (R.ofQ_le (by decide : Q.Le (-qn 2) (invSucc 1))) hc1)
      (R.le_trans hc2 (R.ofQ_le (by decide)))
  exact R.le_trans (R.add_le_add habs (R.abs_ofQ_le hhH)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by pring))))

include hh1 in
theorem zsp_far (x : R) : R.Le (R.ofQ (invSucc 0)) (n1 (zsp h x + -ofR (R.ofQ 1))) := by
  refine R.le_trans ?_ (abs_im_le _)
  refine R.le_trans ?_ (R.le_abs_self' _)
  exact R.le_trans (R.ofQ_le (Q.le_trans (Q.invSucc_le_one 0) hh1))
    (R.le_of_eqv (RE.eqv [] (e1 := .const h) (e2 := .add (.const h) (.neg (.const 0))) fun _ => by pring))

/-- **`ζ(σ + ih)` along the segment**, `σ` clamped to `[½, 17/10]`. -/
def zseg (h : Q) (H : Nat) (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (qn H)) (x : R) : C :=
  zetaC 1 (H + 2) (zsp h x) (zsp_strip h x) (zsp_norm hhH x) ⟨0, zsp_far hh1 x⟩

include hh1 hhH in
theorem zsp_cdom (x : R) : CDom 1 (H + 2) 0 (zsp h x) := ⟨⟨zsp_strip h x, zsp_norm hhH x⟩, zsp_far hh1 x⟩

include hh1 hhH in
/-- **`ζ` is uniformly continuous along the segment.** -/
theorem zseg_uc : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (zLip 1 (H + 2) 0 * (k + 1) + 7))) →
    R.Le (n1 (zseg h H hh1 hhH x + -zseg h H hh1 hhH y)) (R.ofQ (invSucc k)) := fun k x y hxy => by
  have hs := zsp_cdom hh1 hhH y
  have e : Eqv (zsp h y + (zsp h x + -zsp h y)) (zsp h x) :=
    CE.eqvQ [zsp h y, zsp h x] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
      (by decide +kernel) (by decide +kernel)
  have hs' : CDom 1 (H + 2) 0 (zsp h y + (zsp h x + -zsp h y)) :=
    ⟨⟨R.le_of_le_of_eqv (zsp_strip h x) (R.eqv_symm e.1), R.le_of_eqv_of_le (n1_respects e) (zsp_norm hhH x)⟩,
     R.le_of_le_of_eqv (zsp_far hh1 x) (R.eqv_symm (n1_respects (add_respects e (eqv_refl _))))⟩
  have hd : R.Le (n1 (zsp h x + -zsp h y)) (R.abs (x + -y)) := n1_hp_sub _ _ _ x y
  have h7 : R.Le (n1 (zsp h x + -zsp h y)) (R.ofQ (invSucc (4 * 1 + 3))) :=
    R.le_trans hd (R.le_trans hxy (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have hL := zetaC_lip hs hs' h7
  have er := zetaC_resp hs' (zsp_cdom hh1 hhH x) e
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm er) (eqv_refl _))) (R.le_trans hL ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans hd hxy)) ?_
  refine R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le ?_)
  exact Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.invSucc_nonneg _)
    (Q.invSucc_anti (Nat.le_add_right _ _))) (Q.ofNat_mul_invSucc_le (Nat.le_succ _))

include hh1 hhH in
/-- **`|ζ| ≤ zEB`** along the segment, polynomial in the height (Euler–Maclaurin). -/
theorem zseg_upper (x : R) : R.Le (n1 (zseg h H hh1 hhH x)) (R.ofQ (qn (zEB (H + 2) 0 0 (H + 2)))) := by
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 0)) ((zsp h x).re + R.ofQ (qn 4)) :=
    R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le (by decide : Q.Le (1 + invSucc 0) (invSucc 1 + qn 4)))
      (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (zsp_strip h x) (R.le_refl _))))
  have hb := zetaE_bd (N0 := H + 2) (zsp_norm hhH x) (zsp_far hh1 x) hσ (Nat.le_refl _)
  have he := zetaE_eqv_zetaC (zsp_strip h x) (zsp_norm hhH x) ⟨0, zsp_far hh1 x⟩
    (emtail_dbound (N0 := H + 2) (zsp_norm hhH x) (zsp_far hh1 x) (Nat.le_refl _) hσ)
  exact R.le_of_eqv_of_le (n1_respects he) hb

end Seg

end C

end TDLean.PureReal
