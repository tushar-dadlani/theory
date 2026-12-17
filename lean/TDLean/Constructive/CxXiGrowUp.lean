/-
  TDLean.Constructive.CxXiGrowUp -- **(U) `ξ` on vertical strips at every height: `|ξ(w)|² ≤ e^{4k + B(X)}`**
  for `|Re w| ≤ X`, `|Im w| ≤ k` (a tool; no hypothesis).

  `Cx.Iw_bd` bounds the half-line integral `I(v) = ∫_0^∞ G_v` on a ball `‖v‖ ≤ S`, with a constant that grows like a
  factorial of `S`; so the bounds for `ξ` that come from it are useless at large heights. The strip principle of the
  monotonicity ladder (step M3) needs exponential type in the height at all heights. Here `I` is bounded on a
  vertical strip uniformly in the height: `G_{x+iy}(u) = e^{iyu} G_x(u)` for `u ≥ 0` (`Cx.Gv_shift`), `‖e^{iyu}‖ ≤ 2`
  (`Cx.norm_exp_le2`), and `G_x` decays with a constant that depends on a bound for `|x|` only (`Cx.Gv_rdecay`).
  Hence, in the coordinate `w = s/2` (`Xi w = ξ(2w)`):

  * `‖I(w)‖ ≤ 8·K(X)` for `|Re w| ≤ X`, at every height (`Cx.Iw_strip`), `K(X) = gvK X 0`;
  * `‖Λ₀(w)‖ ≤ C(X)` for `|Re w| ≤ X` (`Cx.Lz_strip`), `C(X) = lzS X = 8K(X) + 8K(X+1)`;
  * `‖ξ(w)‖ ≤ 2(X+k)(X+k+1)·C(X) + 1` for `|Re w| ≤ X`, `|Im w| ≤ k` (`Cx.xi_strip_norm`): polynomial growth;
  * **(U)** **`|ξ(w)|² ≤ e^{A·k + B}`** with `A = xiUpA = 4`, `B = xiUpB X = 4X + 4C(X) + 6`
    (`Cx.xi_strip_upE`; `Cx.xi_strip_up` is the same with `∃ A B`).

  Label: an unconditional tool (an upper bound; it says nothing about zeros).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiA1All
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The half-line integral on a vertical strip -/

/-- `i·Im w`. -/
abbrev imP (w : Cx) : Cx := ⟨R.ofQ 0, w.im⟩

theorem re_im_split (w : Cx) : Eqv w (ofR w.re + imP w) :=
  ⟨RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by qrh,
    RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by qrh⟩

/-- `‖e^{i y u}‖ ≤ 2` for real `y`, `u`. -/
theorem norm_exp_imP (w : Cx) (u : R) : R.Le (norm (exp (imP w * ofR u))) (R.ofQ (mq 2)) := by
  have hre : R.Eqv (imP w * ofR u).re (R.ofQ 0) :=
    RE.eqv [w.im, u] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.const 0))))
      (e2 := .const 0) fun _ => by qrh
  exact R.le_trans (norm_exp_le2 _) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.exp_respects hre) R.exp_zero)) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1))
      (e2 := .const (mq 2)) fun _ => by qr2)))

/-- The strip constant of `I`: `8·K(X)`. -/
def iwS (X : Nat) : Nat := 2 * gvK X 0 * 4

/-- **`‖I(w)‖ ≤ 8·K(X)` on the strip `|Re w| ≤ X`, at every height.** -/
theorem Iw_strip {X : Nat} {w : Cx} (hX : R.Le (R.abs w.re) (R.ofQ (mq X))) :
    R.Le (norm (Iw w)) (R.ofQ (mq (iwS X))) := by
  have hv : R.Le (norm (ofR w.re)) (R.ofQ (mq X)) := R.le_of_eqv_of_le (norm_ofR _) hX
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ (mq (gvK X 0))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have hb : ∀ n u, R.Le (R.ofQ (mq n)) u →
      R.Le (norm (GV w u)) ((R.ofQ (mq 2) * R.ofQ (mq (gvK X 0))) * r2 n) := by
    intro n u hu
    have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
    have e1 : Eqv (GV w u) (Gv (ofR w.re + imP w) (norm_le_cxM (ofR w.re + imP w)) u) :=
      Gv_congr (re_im_split w) _ _ u
    have e2 : Eqv (Gv (ofR w.re + imP w) (norm_le_cxM (ofR w.re + imP w)) u)
        (exp (imP w * ofR u) * Gv (ofR w.re) hv u) := Gv_shift hv _ hu0
    have hG : R.Le (norm (Gv (ofR w.re) hv u)) (R.ofQ (mq (gvK X 0)) * r2 n) :=
      Gv_rdecay (ofR w.re) hv n u hu
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 e2)) (R.le_trans (norm_mul_le _ _)
      (R.le_trans (rmul_le2 (norm_exp_imP w u) hG (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
    exact R.eqv_symm (R.mul_assoc _ _ _)
  have h : R.Le (norm (Iw w)) ((R.ofQ (mq 2) * R.ofQ (mq (gvK X 0))) * R.ofQ (mq 4)) :=
    HInt_le (Gv_locuc w (norm_le_cxM w)) (Gv_rdecay w (norm_le_cxM w)) hc hb
  refine R.le_trans h (R.le_of_eqv ?_)
  unfold iwS
  exact R.eqv_trans (R.mul_respects (mq_mul _ _) (R.eqv_refl _)) (mq_mul _ _)

/-- `|Re(½ − w)| ≤ 1 + X` from `|Re w| ≤ X`. -/
theorem abs_re_hfw {X : Nat} {w : Cx} (hX : R.Le (R.abs w.re) (R.ofQ (mq X))) :
    R.Le (R.abs (hf + -w).re) (R.ofQ (mq (1 + X))) := by
  have hv : R.Le (norm (ofR w.re)) (R.ofQ (mq X)) := R.le_of_eqv_of_le (norm_ofR _) hX
  have h : R.Le (R.abs (hf + -ofR w.re).re) (R.ofQ (mq (1 + X))) :=
    R.le_trans (abs_re_le (hf + -ofR w.re)) (norm_hfw hv)
  exact h

/-- The strip constant of `Λ₀(w) = I(w) + I(½ − w)`. -/
def lzS (X : Nat) : Nat := iwS X + iwS (1 + X)

/-- **`‖Λ₀(w)‖ ≤ C(X)` on the strip `|Re w| ≤ X`, at every height.** -/
theorem Lz_strip {X : Nat} {w : Cx} (hX : R.Le (R.abs w.re) (R.ofQ (mq X))) :
    R.Le (norm (Lz w)) (R.ofQ (mq (lzS X))) := by
  have h : R.Le (norm (Iw w + Iw (hf + -w))) (R.ofQ (mq (iwS X + iwS (1 + X)))) :=
    bd_add (Iw_strip hX) (Iw_strip (abs_re_hfw hX))
  exact h

/-! ## `ξ` on a vertical strip: polynomial growth -/

/-- The bound for `‖ξ(w)‖` on `|Re w| ≤ X`, `|Im w| ≤ k`: `2(X+k)(X+k+1)·C(X) + 1`. -/
def xiNB (X k : Nat) : Nat := 2 * ((X + k) * (X + k + 1)) * lzS X + 1

/-- **`‖ξ(w)‖ ≤ 2(X+k)(X+k+1)·C(X) + 1`** for `|Re w| ≤ X`, `|Im w| ≤ k`. -/
theorem xi_strip_norm {X k : Nat} {w : Cx} (hX : R.Le (R.abs w.re) (R.ofQ (mq X)))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) : R.Le (norm (Xi w)) (R.ofQ (mq (xiNB X k))) := by
  have hw : R.Le (norm w) (R.ofQ (mq (X + k))) :=
    R.le_trans (R.add_le_add hX hk) (R.le_of_eqv (mq_add _ _))
  have hP : R.Le (norm (ofR (R.ofQ 2) * (w * (w + -hf)))) (R.ofQ (mq (2 * ((X + k) * (X + k + 1))))) :=
    bd_mul norm_two_le (bd_mul hw (norm_whf hw))
  have h : R.Le (norm ((ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w + hf))
      (R.ofQ (mq (2 * ((X + k) * (X + k + 1)) * lzS X + 1))) :=
    bd_add (bd_mul hP (Lz_strip hX)) norm_hf_le
  exact h

/-! ## Exponential type -/

/-- `n ≤ eⁿ`. -/
theorem mq_le_exp (n : Nat) : R.Le (R.ofQ (mq n)) (R.exp (R.ofQ (mq n))) :=
  R.le_exp_self (R.ofQ_le (ofInt_nonneg _))

/-- `n·x ≤ e^{n+a}` from `0 ≤ x ≤ eᵃ`. -/
theorem mq_mul_le_exp {x : R} {n a : Nat} (hx0 : R.Le (R.ofQ 0) x) (hx : R.Le x (R.exp (R.ofQ (mq a)))) :
    R.Le (R.ofQ (mq n) * x) (R.exp (R.ofQ (mq (n + a)))) :=
  R.le_trans (rmul_le2 (mq_le_exp n) hx (R.exp_nonneg _) hx0)
    (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (mq_add _ _))))

theorem xiNB_le (X k : Nat) : xiNB X k ≤ (2 * lzS X + 1) * ((X + k + 1) * (X + k + 1)) := by
  unfold xiNB
  generalize lzS X = C
  have h1 : (X + k) * (X + k + 1) ≤ (X + k + 1) * (X + k + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h2 : 1 ≤ (X + k + 1) * (X + k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  generalize (X + k) * (X + k + 1) = p at h1 ⊢
  generalize (X + k + 1) * (X + k + 1) = q at h1 h2 ⊢
  have h3 : 2 * p * C ≤ 2 * q * C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
  have e : (2 * C + 1) * q = 2 * q * C + q := by iring
  omega

/-- The constants of (U): `|ξ(w)|² ≤ e^{xiUpA·k + xiUpB X}`. -/
def xiUpA : Nat := 4

def xiUpB (X : Nat) : Nat := 4 * X + 4 * lzS X + 6

/-- **(U), explicit.** `|ξ(w)|² ≤ e^{4k + B(X)}` for `|Re w| ≤ X`, `|Im w| ≤ k`. -/
theorem xi_strip_upE {X k : Nat} {w : Cx} (hX : R.Le (R.abs w.re) (R.ofQ (mq X)))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (normSq (Xi w)) (R.exp (R.ofQ (mq (xiUpA * k + xiUpB X)))) := by
  have hn : R.Le (norm (Xi w)) (R.ofQ (mq ((2 * lzS X + 1) * ((X + k + 1) * (X + k + 1))))) :=
    R.le_mq_up (xi_strip_norm hX hk) (xiNB_le X k)
  have hm : R.Le (R.ofQ (mq (X + k + 1)) * R.ofQ (mq (X + k + 1)))
      (R.exp (R.ofQ (mq ((X + k + 1) + (X + k + 1))))) :=
    mq_mul_le_exp (R.ofQ_le (ofInt_nonneg _)) (mq_le_exp _)
  have hc : R.Le (R.ofQ (mq (2 * lzS X + 1)) * (R.ofQ (mq (X + k + 1)) * R.ofQ (mq (X + k + 1))))
      (R.exp (R.ofQ (mq ((2 * lzS X + 1) + ((X + k + 1) + (X + k + 1)))))) :=
    mq_mul_le_exp (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) hm
  have hE : R.Le (norm (Xi w)) (R.exp (R.ofQ (mq ((2 * lzS X + 1) + ((X + k + 1) + (X + k + 1)))))) :=
    R.le_trans hn (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (mq_mul _ _)) (mq_mul _ _)))) hc)
  have hsq := rmul_le2 hE hE (R.exp_nonneg _) (norm_nonneg _)
  refine R.le_trans (normSq_le_norm_sq _) (R.le_trans hsq ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (mq_add _ _))))
    (R.exp_mono (mq_mono ?_))
  unfold xiUpA xiUpB
  generalize lzS X = C
  omega

/-- **(U)** For every `X` there are `A`, `B` with `|ξ(w)|² ≤ e^{A·k + B}` whenever `|Re w| ≤ X` and `|Im w| ≤ k`. -/
theorem xi_strip_up (X : Nat) : ∃ A B : Nat, ∀ (k : Nat) (w : Cx), R.Le (R.abs w.re) (R.ofQ (mq X)) →
    R.Le (R.abs w.im) (R.ofQ (mq k)) → R.Le (normSq (Xi w)) (R.exp (R.ofQ (mq (A * k + B)))) :=
  ⟨xiUpA, xiUpB X, fun _ _ hX hk => xi_strip_upE hX hk⟩

end Cx

end TDLean.Constructive
