/-
  TDLean.Constructive.CxTestFn -- **a test function for Weil's criterion: `h = |f̂|²` for the hat spline**
  (Move 7, stage 2, first part; W817).

  The spline is the hat `f(t) = (1 − |t|)₊` on `[−1, 1]` (degree 1, knots `−1, 0, 1`); it is real and even, so
  `f̃ = f`, `g = f ∗ f̃` is the cubic B-spline on `[−2, 2]`, and on the real line
    `f̂(x) = ∫ f(t) e^{−itx} dt = 2(1 − cos x)/x² = Σ_{k ≥ 0} (−1)ᵏ 2x^{2k}/(2k+2)!`,   `ĝ = f̂²`.
  Here:
  * `Cx.tfa`: the exact rational coefficients of `f̂` (`tfa 0 = 1`, `tfa 1 = 0`,
    `tfa (n+2) = −tfa n/((n+3)(n+4))`), of `exp` type (`Cx.tfa_exp`: `|tfa n| ≤ 1/n!`);
  * `Cx.tfS = f̂ = Σ tfaₙ zⁿ`, entire (`Cx.tfEnt`, from the generic `Cx.psumEnt`), and **`Cx.tfH = f̂²`**, entire
    (`Cx.tfHEnt`, from the product rule `Cx.Ent.mul`);
  * **`Cx.tfH_real`, `Cx.tfH_nonneg`**: on the real line `tfH x` is real and `≥ 0` (`f̂` has real coefficients, so
    `f̂(x)` is real and `tfH x = f̂(x)² = |f̂(x)|²`); `Cx.tfH_zero`: `tfH 0 = 1 = (∫ f)²`;
  * **the weight for `ξ`** (`Cx.tfW`): the zeros of `ξ` are in the variable `w = s/2`, and a zero `s = ½ + iγ` is
    `w = ¼ + iγ/2`; so `γ = −i(2w − ½) = −2i·w + i/2` (`Cx.gam_of_w`), and `tfW w = tfH(−2i·w + i/2)` is `h(γ)` at
    every zero. `Cx.tfWEnt` (the affine chain rule `Cx.Ent.affine`) gives `HoloR` data on every rectangle, and
    **`Cx.windh_tfW`** is the weighted argument principle for `ξ` with this weight:
    `∮ tfW ξ'/ξ = 2πi Σ h(γᵢ)` over listed zeros exhausting the winding number.

  The decay bound `|h(x+iy)| ≤ C e^{2|y|}/(1+x²)²` and the bridge `f̂ = ∫ f e^{−itz}` are the next part.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindWeight
import TDLean.Constructive.CxEntire
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxExpSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Entire functions: power series, products, affine changes of variable -/

theorem norm_h_le (z h : Cx) : R.Le (norm h) (norm (z + h) + norm z) :=
  R.le_of_eqv_of_le (norm_respects (CE.eqv [z, h] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
      (fun v => by cering) (fun v => by cering)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))

/-- **A power series of `exp` type is entire**, with explicit data. -/
def psumEnt {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) :
    Ent (psum a B hA) (psum (dCoeffs a) B (dCoeffs_exp hA)) where
  ω S := fun k => B * Cbd (2 * (2 * (2 * S + 1))) * (k + 1)
  B S := B * Cbd S + 2
  B' S := B * Cbd S + 2
  der S := fun k z h hz hzh hh =>
    psum_hasDeriv hA (M := 2 * S + 1) (Nat.le_add_left 1 _) k z h
      (R.le_trans hz (R.ofQ_le (mqw_mono (Nat.le_trans (Nat.le_mul_of_pos_left S (by decide)) (Nat.le_succ _)))))
      (R.le_trans (norm_h_le z h) (R.le_trans (R.add_le_add hzh hz) (R.le_trans (R.le_of_eqv R.ofQ_add)
        (R.ofQ_le (Q.le_trans (Q.le_of_eqv (mq_addQ S S)) (mqw_mono (by omega))))))) hh
  bF S w hw := psum_norm hA hw
  bF' S w hw := psum_norm (dCoeffs_exp hA) hw
  eF e := psum_respects hA e
  eF' e := psum_respects (dCoeffs_exp hA) e

/-- **The product of two entire functions is entire**, with the product rule. -/
def Ent.mul {F F' G G' : Cx → Cx} (E1 : Ent F F') (E2 : Ent G G') :
    Ent (fun z => F z * G z) (fun z => F' z * G z + F z * G' z) where
  ω S := fun k => E1.ω S (E2.B S * (3 * k + 2 + 1)) + E2.ω S (E1.B S * (3 * k + 2 + 1)) +
    E2.B' S * (E1.B' S + 1) * (3 * k + 2 + 1)
  B S := E1.B S * E2.B S
  B' S := E1.B' S * E2.B S + E1.B S * E2.B' S
  der S := mulD (E1.der S) (E2.der S) (fun z hz => E1.bF S z hz) (fun z hz => E1.bF' S z hz)
    (fun z hz => E2.bF S z hz) (fun z hz => E2.bF' S z hz)
  bF S w hw := bd_mul (E1.bF S w hw) (E2.bF S w hw)
  bF' S w hw := bd_add (bd_mul (E1.bF' S w hw) (E2.bF S w hw)) (bd_mul (E1.bF S w hw) (E2.bF' S w hw))
  eF e := mul_respects (E1.eF e) (E2.eF e)
  eF' e := add_respects (mul_respects (E1.eF' e) (E2.eF e)) (mul_respects (E1.eF e) (E2.eF' e))

theorem aff_der_alg (c d z h : Cx) : Eqv ((c * (z + h) + d) + -(c * z + d) + -(c * h)) (ofR (R.ofQ 0)) :=
  CE.eqv [c, d, z, h] (e1 := .add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.var 1))
      (.neg (.add (.mul (.var 0) (.var 2)) (.var 1)))) (.neg (.mul (.var 0) (.var 3))))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

theorem tf_ball_respects {S : Nat} {a b : Cx} (e : Eqv a b) (h : Ball S a) : Ball S b :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm e)) h

/-- **An affine change of variable keeps an entire function entire**: `w ↦ F(c w + d)`, derivative `F'(c w + d)·c`. -/
def Ent.affine {F F' : Cx → Cx} (E : Ent F F') (c d : Cx) {Bc Bd : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc)))
    (hd : R.Le (norm d) (R.ofQ (mq Bd))) : Ent (fun z => F (c * z + d)) (fun z => F' (c * z + d) * c) where
  ω S := fun k => (fun _ => 0) ((E.B' (Bc * S + Bd) + Bc) * (2 * k + 1 + 1)) +
    (E.B' (Bc * S + Bd) + Bc + 1) * (E.ω (Bc * S + Bd) ((E.B' (Bc * S + Bd) + Bc + 1) * (2 * k + 1 + 1)) + 1)
  B S := E.B (Bc * S + Bd)
  B' S := E.B' (Bc * S + Bd) * Bc
  der S := compD (E := Ball (Bc * S + Bd)) tf_ball_respects (E.der (Bc * S + Bd)) E.eF
    (K := fun z _ => c * z + d) (GK := fun _ _ => c) (ωK := fun _ => 0)
    (fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (aff_der_alg c d z h)))
      (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _)))
    (fun z hz => bd_add (bd_mul hc hz) hd)
    (fun z hz => R.le_trans (E.bF' _ _ (bd_add (bd_mul hc hz) hd)) (R.ofQ_le (mqw_mono (Nat.le_add_right _ _))))
    (fun z hz => R.le_trans hc (R.ofQ_le (mqw_mono (Nat.le_add_left _ _))))
  bF S w hw := E.bF _ _ (bd_add (bd_mul hc hw) hd)
  bF' S w hw := bd_mul (E.bF' _ _ (bd_add (bd_mul hc hw) hd)) hc
  eF e := E.eF (add_respects (mul_respects (eqv_refl _) e) (eqv_refl _))
  eF' e := mul_respects (E.eF' (add_respects (mul_respects (eqv_refl _) e) (eqv_refl _))) (eqv_refl _)

/-! ## The coefficients of `f̂` -/

/-- `f̂(z) = Σ tfaₙ zⁿ = Σ (−1)ᵏ 2 z^{2k}/(2k+2)!`. -/
def tfa : Nat → Q
  | 0 => 1
  | 1 => 0
  | n + 2 => -(tfa n * (invSucc (n + 2) * invSucc (n + 3)))

theorem tm_two (n : Nat) : Q.Eqv (tm (mq 1) (n + 2)) (tm (mq 1) n * (invSucc n * invSucc (n + 1))) := by
  show Q.Eqv (tm (mq 1) n * mq 1 * invSucc n * mq 1 * invSucc (n + 1)) _
  generalize tm (mq 1) n = T; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **`|tfaₙ| ≤ 1/n!`.** -/
theorem tfa_le : ∀ n, Q.Le (Q.abs (tfa n)) (tm (mq 1) n)
  | 0 => by decide
  | 1 => by unfold tfa tm; decide
  | n + 2 => by
    have ih := tfa_le n
    have hi : Q.Le (invSucc (n + 2) * invSucc (n + 3)) (invSucc n * invSucc (n + 1)) :=
      Q.mul_le_mul (invSucc_nonneg _) (invSucc_anti (by omega)) (invSucc_nonneg _) (invSucc_anti (by omega))
    show Q.Le (Q.abs (-(tfa n * (invSucc (n + 2) * invSucc (n + 3))))) _
    refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_neg _) (Q.eqv_trans (Q.abs_mul _ _)
      (Q.mul_respects (Q.eqv_refl _) (Q.abs_of_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))))) ?_
    exact Q.le_trans (Q.mul_le_mul (Q.abs_nonneg _) ih (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) hi)
      (Q.le_of_eqv (Q.eqv_symm (tm_two n)))

/-- The coefficients as complex numbers. -/
abbrev tfc (n : Nat) : Cx := ofR (R.ofQ (tfa n))

theorem tfa_exp : ExpCoeffs tfc 1 := fun n =>
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (RE.eqv [] (e1 := .abs (.const (tfa n))) (e2 := .const (Q.abs (tfa n)))
    fun _ => Q.eqv_refl _))) (R.ofQ_le (Q.le_of_le_of_eqv (tfa_le n) (by
      generalize tm (mq 1) n = T; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

/-- **`f̂`** for the hat spline. -/
def tfS (z : Cx) : Cx := psum tfc 1 tfa_exp z

/-- Its derivative. -/
def tfS' (z : Cx) : Cx := psum (dCoeffs tfc) 1 (dCoeffs_exp tfa_exp) z

def tfEnt : Ent tfS tfS' := psumEnt tfa_exp

/-- **The weight `h = f̂²`** (`= ĝ`, `g = f ∗ f̃` the cubic B-spline). -/
def tfH (z : Cx) : Cx := tfS z * tfS z

def tfH' (z : Cx) : Cx := tfS' z * tfS z + tfS z * tfS' z

def tfHEnt : Ent tfH tfH' := tfEnt.mul tfEnt

/-! ## On the real line -/

/-- A complex number with zero imaginary part. -/
abbrev IsReal (z : Cx) : Prop := R.Eqv z.im (R.ofQ 0)

theorem isReal_mul {u v : Cx} (hu : IsReal u) (hv : IsReal v) : IsReal (u * v) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hv) (R.mul_respects hu (R.eqv_refl _)))
    (RE.eqv [u.re, v.re] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
      fun v => by qrc)

theorem isReal_add {u v : Cx} (hu : IsReal u) (hv : IsReal v) : IsReal (u + v) :=
  R.eqv_trans (R.add_respects hu hv) (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)

theorem pow_real {x : Cx} (hx : IsReal x) : ∀ n, IsReal (pow x n)
  | 0 => R.eqv_refl _
  | n + 1 => isReal_mul (pow_real hx n) hx

theorem psumN_real {x : Cx} (hx : IsReal x) : ∀ N, IsReal (psumN tfc x N)
  | 0 => isReal_mul (R.eqv_refl _) (pow_real hx 0)
  | N + 1 => isReal_add (psumN_real hx N) (isReal_mul (R.eqv_refl _) (pow_real hx _))

/-- **`f̂(x)` is real for real `x`.** -/
theorem tfS_real {x : Cx} (hx : IsReal x) : IsReal (tfS x) := by
  refine R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hs := psum_spec tfa_exp x k _ (Nat.le_refl _)
  have hN := psumN_real hx (psumμ 1 (cxM x) k)
  generalize psumN tfc x (psumμ 1 (cxM x) k) = Sx at hs hN
  have e : Eqv (tfS x) (Sx + -(Sx + -tfS x)) :=
    CE.eqv [Sx, tfS x] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (R.abs_respects e.2)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects hN)
    (RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
    (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (abs_im_le _) hs))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const 0) (.const (invSucc k + invSucc k))) (e2 := .add (.const 0)
    (.const (mq 2 * invSucc k))) fun v => by qrc

/-- **`h(x)` is real for real `x`.** -/
theorem tfH_real {x : Cx} (hx : IsReal x) : IsReal (tfH x) := isReal_mul (tfS_real hx) (tfS_real hx)

/-- **`h(x) = f̂(x)² ≥ 0` for real `x`.** -/
theorem tfH_nonneg {x : Cx} (hx : IsReal x) : R.Le (R.ofQ 0) (tfH x).re := by
  have hs := tfS_real hx
  show R.Le (R.ofQ 0) ((tfS x).re * (tfS x).re + -((tfS x).im * (tfS x).im))
  refine R.le_trans (R.mul_self_nonneg (tfS x).re) (R.le_of_eqv ?_)
  refine R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects hs hs))) ?_)
  exact RE.eqv [(tfS x).re] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
    (e2 := .mul (.var 0) (.var 0)) fun v => by qrc

/-- `f̂(0) = 1 = ∫ f`, so `h(0) = 1`. -/
theorem tfS_zero : Eqv (tfS (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) := psum_at_zero tfa_exp

theorem tfH_zero : Eqv (tfH (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects tfS_zero tfS_zero) (one_mul_eqv _)

/-! ## The weight in the variable of `ξ` -/

/-- `c = −2i`. -/
abbrev wC : Cx := ⟨R.ofQ 0, R.ofQ (-mq 2)⟩
/-- `d = i/2`. -/
abbrev wD : Cx := ⟨R.ofQ 0, R.ofQ (invSucc 1)⟩

theorem norm_wC : R.Le (norm wC) (R.ofQ (mq 2)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const (-mq 2)))) (e2 := .const (mq 2))
    fun v => by simp only [RE.ev]; decide)

theorem norm_wD : R.Le (norm wD) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const (invSucc 1))))
    (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))

/-- **The coordinate**: for `w = ¼ + i t/2` (the zero `s = 2w = ½ + it`), `−2i·w + i/2 = t`. -/
theorem gam_of_w (t : R) : Eqv (wC * (⟨R.ofQ (invSucc 3), R.ofQ (invSucc 1) * t⟩ : Cx) + wD) (ofR t) :=
  ⟨RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.const (invSucc 3))) (.neg (.mul (.const (-mq 2))
      (.mul (.const (invSucc 1)) (.var 0))))) (.const 0)) (e2 := .var 0) fun v => by qrc,
   RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.mul (.const (invSucc 1)) (.var 0)))
      (.mul (.const (-mq 2)) (.const (invSucc 3)))) (.const (invSucc 1))) (e2 := .const 0) fun v => by qrc⟩

/-- **The weight for `ξ`**: `tfW w = h(−2i·w + i/2)`, which is `h(γ)` at `w = ¼ + iγ/2`. -/
def tfW (w : Cx) : Cx := tfH (wC * w + wD)

def tfW' (w : Cx) : Cx := tfH' (wC * w + wD) * wC

def tfWEnt : Ent tfW tfW' := tfHEnt.affine wC wD norm_wC norm_wD

/-- At a zero on the line, the weight is `h(γ)`, real and `≥ 0`. -/
theorem tfW_line (t : R) : Eqv (tfW ⟨R.ofQ (invSucc 3), R.ofQ (invSucc 1) * t⟩) (tfH (ofR t)) :=
  tfHEnt.eF (gam_of_w t)

theorem tfW_line_nonneg (t : R) : R.Le (R.ofQ 0) (tfW ⟨R.ofQ (invSucc 3), R.ofQ (invSucc 1) * t⟩).re :=
  R.le_trans (tfH_nonneg (x := ofR t) (R.eqv_refl _)) (R.le_of_eqv (eqv_symm (tfW_line t)).1)

/-- **The weighted argument principle for `ξ` with the test weight**: `∮_{∂r} tfW ξ'/ξ = 2πi Σ_{i<n} tfW(ρᵢ)`. -/
theorem windh_tfW {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r Xi c)
    (hn : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windh (tfWEnt.holo hM) (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * sumW tfW zs n) :=
  windh_exact_xi hM hM1 hin (tfWEnt.holo hM) n hMB (tfWEnt.holo hMB) zs h0s hap hlow hn

end Cx

end TDLean.Constructive
