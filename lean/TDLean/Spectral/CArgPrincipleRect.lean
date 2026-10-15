/-
  TDLean.Spectral.CArgPrincipleRect

  ORACLE: spectral-theory/CArgPrincipleRect.v

  What the Rocq file proves. The argument principle on an axis-parallel rectangle
  `[x0, x1] × [y0, y1]` (`arg_principle_rect`): if `F = prodfac l · G` with `G` holomorphic and
  zero-free on a convex open `U` containing the four corners, `F' = Fd`, `G' = Gd` on `U`, a
  globally `CcontC` function `h` equal to `Gd/G` on `U` and holomorphic there, and every point
  of `l` strictly inside the rectangle, then the counterclockwise boundary integral of `Fd/F`
  is `(length l) · 2πi`. Route: on each edge `F'/F = lsum l + h` (`edge_reduce`, from
  `CLogDerivList.logderiv_split`, only on the open parameter interval: `Cintf_ext_on`,
  `pathint_ext_on`); the pole sum gives one `2πi` per element (`lsum_rect`, from
  `RectWindingGen.rect_winding_interior` with `pathint_lsum_nil`/`_cons`, `lsum_seg_wit`,
  `edge_ne`); the cofactor loop vanishes (`CLoopCofactor.rect_loop_axis`). Repeats in `l`
  carry multiplicity. Non-vacuity: `F z = z` on `[-1, 1]²` gives `2πi` (`arg_principle_id`,
  with `Cvx`, `Opn`, `id_fac`).

  Transcription. `pathint`, `Cintf`, `seg`, `seg'`, `Ccont`, `CcontC`, `Convex`, `Open`,
  `lsum`, `prodfac` are the repository's (`CPathIntegral`, `CIntegral2`, `CSegInt`,
  `CPrimConv`, `CLogDerivList`, `JensenMultiZero`); `mkC x y` is `⟨x, y⟩`, `RtoC (INR n)` is
  `((n : ℝ) : ℂ)`. The four-edge sum is abbreviated `rectLoop x0 x1 y0 y1 f` (a definition
  unfolding to Rocq's nested `Cadd` of the edges `x1+iy0 → x1+iy1 → x0+iy1 → x0+iy0 → x1+iy0`).
  Lean's `pathint` takes no continuity witness: the Rocq witnesses (`Hf Hg` of `Cintf_ext_on`,
  `pathint_ext_on`; `Hc` of `pathint_lsum_cons`; `M`, `Lw`, `Hw` of `edge_reduce`;
  `H1`–`H4` of `lsum_rect`; `M1`–`M4` of `arg_principle_rect`, `arg_principle_id`) are
  dropped (the statements are stronger: `edge_reduce` derives `Lw`, `Hw` from its other
  hypotheses, and `M1`–`M4` are never needed since `Cintf` of the honest integrand `F'/F`
  only sees the open interval). The section variables `Hx`, `Hy` are unused in Rocq.

  mathlib identifications (beyond Rocq). `arg_principle_rect_logDeriv`: over mathlib's
  `Convex ℝ`, `IsOpen`, `DifferentiableOn`, `Continuous`, the integrand is
  `logDeriv (prodfac l · G)` and the value is `#l · 2πi`.

  Findings. All true as stated, none vacuous (`arg_principle_id`). The global `CcontC h`
  extension of `G'/G` off `U` and `Open U` are artifacts of the Goursat route
  (`CLoopCofactor`), not of the argument principle.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLoopCofactor
import TDLean.Spectral.CLogDerivList
import TDLean.Spectral.RectWindingGen

namespace TDLean.Spectral.CArgPrincipleRect

open Complex Set MeasureTheory
open TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CPrimConv
open TDLean.Spectral.CLogDerivList (lsum logderiv_split)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RectWindingGen (vseg_ne0 hseg_ne0 vseg_wit hseg_wit rect_winding_interior)

/-! ## Continuity of the pole sum along a segment -/

theorem continuous_lsum_seg (l : List ℂ) (P Q : ℂ)
    (Hne : ∀ w u, w ∈ l → seg P Q u - w ≠ 0) : Continuous fun u => lsum l (seg P Q u) := by
  induction l with
  | nil => exact continuous_const
  | cons w l ih =>
    change Continuous fun u => (seg P Q u - w)⁻¹ + lsum l (seg P Q u)
    exact (((Ccont_seg P Q).sub continuous_const).inv₀ fun u =>
      Hne w u List.mem_cons_self).add (ih fun v u hv => Hne v u (List.mem_cons_of_mem _ hv))

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : lsum_seg_wit. -/
theorem lsum_seg_wit (l : List ℂ) (P Q : ℂ) (Hne : ∀ w u, w ∈ l → seg P Q u - w ≠ 0) :
    Ccont fun u => lsum l (seg P Q u) * seg' P Q u :=
  (Ccont_iff _).2 ((continuous_lsum_seg l P Q Hne).mul (Ccont_seg' P Q))

/-! ## Extensionality on the open interval -/

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : Cintf_ext_on.
Integrands agreeing on `(a, b)` have the same `Cintf` (no integrability needed). -/
theorem Cintf_ext_on (f g : ℝ → ℂ) (a b : ℝ) (Hab : a ≤ b)
    (Heq : ∀ u, a < u ∧ u < b → f u = g u) : Cintf f a b = Cintf g a b := by
  have key : ∀ φ : ℂ → ℝ, ∫ x in a..b, φ (f x) = ∫ x in a..b, φ (g x) := by
    intro φ
    rw [intervalIntegral.integral_of_le Hab, intervalIntegral.integral_of_le Hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [Heq x hx]
  simp only [Cintf, key Complex.re, key Complex.im]

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : pathint_ext_on. -/
theorem pathint_ext_on (gam gam' : ℝ → ℂ) (f g : ℂ → ℂ) (a b : ℝ) (Hab : a ≤ b)
    (Heq : ∀ u, a < u ∧ u < b → f (gam u) = g (gam u)) :
    pathint gam gam' f a b = pathint gam gam' g a b :=
  Cintf_ext_on _ _ a b Hab fun u hu => by rw [Heq u hu]

/-! ## Splitting the pole sum off a path integral -/

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : pathint_lsum_nil. -/
theorem pathint_lsum_nil (gam gam' : ℝ → ℂ) (a b : ℝ) :
    pathint gam gam' (lsum []) a b = 0 := by
  simp [pathint, Cintf, lsum]; rfl

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : pathint_lsum_cons. -/
theorem pathint_lsum_cons (gam gam' : ℝ → ℂ) (w : ℂ) (l : List ℂ) (a b : ℝ)
    (Ha : Ccont fun u => (gam u - w)⁻¹ * gam' u) (Hb : Ccont fun u => lsum l (gam u) * gam' u)
    (_Hab : a ≤ b) :
    pathint gam gam' (lsum (w :: l)) a b =
      pathint gam gam' (fun z => (z - w)⁻¹) a b + pathint gam gam' (lsum l) a b := by
  have ha := (Ccont_iff _).1 Ha
  have hb := (Ccont_iff _).1 Hb
  have e : (fun u => lsum (w :: l) (gam u) * gam' u) =
      fun u => (gam u - w)⁻¹ * gam' u + lsum l (gam u) * gam' u := by
    funext u; simp only [lsum]; ring
  unfold pathint
  rw [e, Cintf_eq ((Ccont_iff (fun u => (gam u - w)⁻¹ * gam' u + lsum l (gam u) * gam' u)).2
    (ha.add hb)), Cintf_eq Ha, Cintf_eq Hb,
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]

/-! ## One edge -/

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : edge_reduce.
On an edge `[P, Q] ⊆ U` missing `l`, `∫ F'/F = ∫ lsum l + ∫ h` (Rocq's witnesses `M`, `Lw`,
`Hw` dropped; `Lw`, `Hw` are derived). -/
theorem edge_reduce (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h)
    (P Q : ℂ) (HU : Convex U) (HUP : U P) (HUQ : U Q)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFd : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGd : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹) (Hoff : ∀ w u, w ∈ l → seg P Q u - w ≠ 0) :
    pathint (seg P Q) (seg' P Q) (fun z => Fd z * (F z)⁻¹) 0 1 =
      pathint (seg P Q) (seg' P Q) (lsum l) 0 1 + pathint (seg P Q) (seg' P Q) h 0 1 := by
  have Lw := lsum_seg_wit l P Q Hoff
  have Hw : Ccont fun u => h (seg P Q u) * seg' P Q u :=
    (Ccont_iff _).2 ((continuous_seg_of_CcontC Hcont P Q).mul (Ccont_seg' P Q))
  have hl := (Ccont_iff _).1 Lw
  have hh := (Ccont_iff _).1 Hw
  unfold pathint
  rw [Cintf_ext_on _ (fun u => lsum l (seg P Q u) * seg' P Q u + h (seg P Q u) * seg' P Q u)
    0 1 zero_le_one ?_, Cintf_eq ((Ccont_iff (fun u =>
      lsum l (seg P Q u) * seg' P Q u + h (seg P Q u) * seg' P Q u)).2 (hl.add hh)),
    Cintf_eq Lw, Cintf_eq Hw,
    intervalIntegral.integral_add (hl.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  intro u hu
  have hUz := HU P Q HUP HUQ u ⟨hu.1.le, hu.2.le⟩
  beta_reduce
  rw [Hhag _ hUz, logderiv_split F G l (seg P Q u) (Fd _) (Gd _) Hfac
    (fun w hw heq => Hoff w u hw (by rw [heq, sub_self])) (HGne _ hUz) (HFd _ hUz)
    (HGd _ hUz)]
  ring

/-! ## The rectangle -/

/-- The counterclockwise boundary integral of `f` round `[x0, x1] × [y0, y1]`: Rocq's nested
sum of the four edges `x1+iy0 → x1+iy1 → x0+iy1 → x0+iy0 → x1+iy0` (`A → B → D → E → A`). -/
noncomputable def rectLoop (x0 x1 y0 y1 : ℝ) (f : ℂ → ℂ) : ℂ :=
  pathint (seg ⟨x1, y0⟩ ⟨x1, y1⟩) (seg' ⟨x1, y0⟩ ⟨x1, y1⟩) f 0 1
    + (pathint (seg ⟨x1, y1⟩ ⟨x0, y1⟩) (seg' ⟨x1, y1⟩ ⟨x0, y1⟩) f 0 1
    + (pathint (seg ⟨x0, y1⟩ ⟨x0, y0⟩) (seg' ⟨x0, y1⟩ ⟨x0, y0⟩) f 0 1
    + pathint (seg ⟨x0, y0⟩ ⟨x1, y0⟩) (seg' ⟨x0, y0⟩ ⟨x1, y0⟩) f 0 1))

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : Inside. The open rectangle. -/
def Inside (x0 x1 y0 y1 : ℝ) (w : ℂ) : Prop :=
  (x0 < w.re ∧ w.re < x1) ∧ (y0 < w.im ∧ w.im < y1)

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : edge_ne. No edge meets an interior point. -/
theorem edge_ne (x0 x1 y0 y1 : ℝ) (w : ℂ) (Hw : Inside x0 x1 y0 y1 w) (u : ℝ) :
    seg ⟨x1, y0⟩ ⟨x1, y1⟩ u - w ≠ 0 ∧ seg ⟨x1, y1⟩ ⟨x0, y1⟩ u - w ≠ 0 ∧
      seg ⟨x0, y1⟩ ⟨x0, y0⟩ u - w ≠ 0 ∧ seg ⟨x0, y0⟩ ⟨x1, y0⟩ u - w ≠ 0 := by
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := Hw
  exact ⟨vseg_ne0 w _ _ _ u (by linarith), hseg_ne0 w _ _ _ u (by linarith),
    vseg_ne0 w _ _ _ u (by linarith), hseg_ne0 w _ _ _ u (by linarith)⟩

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : lsum_rect.
The pole sum contributes `2πi` per element of `l` (all inside the rectangle). -/
theorem lsum_rect (x0 x1 y0 y1 : ℝ) (l : List ℂ) (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (lsum l) = ((l.length : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩ := by
  induction l with
  | nil => simp [rectLoop, pathint_lsum_nil]
  | cons w l ih =>
    have Htl : ∀ v ∈ l, Inside x0 x1 y0 y1 v := fun v hv => Hin v (List.mem_cons_of_mem _ hv)
    have Hw := Hin w List.mem_cons_self
    obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := Hw
    have key : rectLoop x0 x1 y0 y1 (lsum (w :: l)) =
        rectLoop x0 x1 y0 y1 (fun z => (z - w)⁻¹) + rectLoop x0 x1 y0 y1 (lsum l) := by
      simp only [rectLoop]
      rw [pathint_lsum_cons _ _ w l 0 1 (vseg_wit w x1 y0 y1 (by linarith))
          (lsum_seg_wit l _ _ fun v u hv => (edge_ne _ _ _ _ v (Htl v hv) u).1) zero_le_one,
        pathint_lsum_cons _ _ w l 0 1 (hseg_wit w x1 x0 y1 (by linarith))
          (lsum_seg_wit l _ _ fun v u hv => (edge_ne _ _ _ _ v (Htl v hv) u).2.1) zero_le_one,
        pathint_lsum_cons _ _ w l 0 1 (vseg_wit w x0 y1 y0 (by linarith))
          (lsum_seg_wit l _ _ fun v u hv => (edge_ne _ _ _ _ v (Htl v hv) u).2.2.1)
          zero_le_one,
        pathint_lsum_cons _ _ w l 0 1 (hseg_wit w x0 x1 y0 (by linarith))
          (lsum_seg_wit l _ _ fun v u hv => (edge_ne _ _ _ _ v (Htl v hv) u).2.2.2)
          zero_le_one]
      ring
    rw [key, ih Htl]
    have hw : rectLoop x0 x1 y0 y1 (fun z => (z - w)⁻¹) = ⟨0, 2 * Real.pi⟩ :=
      rect_winding_interior w x0 x1 y0 y1 h0 h1 h2 h3
    rw [hw, List.length_cons]; push_cast; ring

/-! ## The argument principle on a rectangle -/

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : arg_principle_rect.
For `F = prodfac l · G`, `G` holomorphic and zero-free on a convex open `U` containing the
corners, `h = G'/G` on `U` (globally `CcontC`, holomorphic on `U`) and `l` inside the
rectangle: `∮ F'/F = (length l) · 2πi`. (Rocq's witnesses `M1`–`M4` are not needed.) -/
theorem arg_principle_rect (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ)
    (l : List ℂ) (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFd : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGd : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (fun z => Fd z * (F z)⁻¹) =
      ((l.length : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩ := by
  have Hls := lsum_rect x0 x1 y0 y1 l Hin
  have Hcof := CLoopCofactor.rect_loop_axis U HU HO h Hcont Hhol x0 x1 y0 y1 HUA HUB HUD HUE
  simp only [rectLoop] at Hls ⊢
  rw [edge_reduce U F G Fd Gd h l Hcont _ _ HU HUA HUB Hfac HFd HGd HGne Hhag
      fun w u hw => (edge_ne _ _ _ _ w (Hin w hw) u).1,
    edge_reduce U F G Fd Gd h l Hcont _ _ HU HUB HUD Hfac HFd HGd HGne Hhag
      fun w u hw => (edge_ne _ _ _ _ w (Hin w hw) u).2.1,
    edge_reduce U F G Fd Gd h l Hcont _ _ HU HUD HUE Hfac HFd HGd HGne Hhag
      fun w u hw => (edge_ne _ _ _ _ w (Hin w hw) u).2.2.1,
    edge_reduce U F G Fd Gd h l Hcont _ _ HU HUE HUA Hfac HFd HGd HGne Hhag
      fun w u hw => (edge_ne _ _ _ _ w (Hin w hw) u).2.2.2]
  linear_combination Hls + Hcof

/-! ## Non-vacuity -/

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : Cvx. -/
theorem Cvx : Convex fun _ : ℂ => True := fun _ _ _ _ _ _ => trivial

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : Opn. -/
theorem Opn : Open fun _ : ℂ => True := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : id_fac. `u = prodfac [0] u · 1`. -/
theorem id_fac (u : ℂ) : u = prodfac [0] u * (fun _ => (1 : ℂ)) u := by
  simp [prodfac]

/-- ORACLE: spectral-theory/CArgPrincipleRect.v : arg_principle_id.
`∮ dz/z` round `[-1, 1]²` is `2πi`, as an instance of `arg_principle_rect` (`F z = z`,
`l = [0]`, cofactor `1`). -/
theorem arg_principle_id : rectLoop (-1) 1 (-1) 1 (fun z => 1 * z⁻¹) = ⟨0, 2 * Real.pi⟩ := by
  have h := arg_principle_rect (-1) 1 (-1) 1 (fun _ => True) (fun z => z) (fun _ => 1)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) [0] (CcontC_of_continuous continuous_const) Cvx Opn
    trivial trivial trivial trivial id_fac (fun z _ => hasDerivAt_id z)
    (fun z _ => hasDerivAt_const z 1) (fun _ _ => one_ne_zero)
    (fun z _ => ⟨0, hasDerivAt_const z 0⟩) (fun _ _ => by simp)
    (fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw
      simp only [Inside, zero_re, zero_im]; norm_num)
  rw [h]; simp

/-! ## Beyond Rocq: over mathlib's notions, with `logDeriv` -/

theorem differentiable_prodfac (l : List ℂ) : Differentiable ℂ (prodfac l) := by
  induction l with
  | nil => exact differentiable_const 1
  | cons w l ih =>
    change Differentiable ℂ fun z => (z - w) * prodfac l z
    exact (differentiable_id.sub_const w).mul ih

/-- The argument principle on a rectangle over mathlib's notions: `G` holomorphic and
zero-free on a convex open `U ∋` corners, `h` continuous and equal to `logDeriv G` on `U`;
then `∮ logDeriv (prodfac l · G) = #l · 2πi`. -/
theorem arg_principle_rect_logDeriv {x0 x1 y0 y1 : ℝ} {U : Set ℂ} (HU : _root_.Convex ℝ U)
    (HO : IsOpen U) {G h : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) (hne : ∀ z ∈ U, G z ≠ 0)
    (hc : Continuous h) (hh : EqOn h (logDeriv G) U) {l : List ℂ}
    (HUA : (⟨x1, y0⟩ : ℂ) ∈ U) (HUB : (⟨x1, y1⟩ : ℂ) ∈ U) (HUD : (⟨x0, y1⟩ : ℂ) ∈ U)
    (HUE : (⟨x0, y0⟩ : ℂ) ∈ U) (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (logDeriv fun u => prodfac l u * G u) =
      (l.length : ℂ) * (2 * Real.pi * I) := by
  set F : ℂ → ℂ := fun u => prodfac l u * G u with hF
  have hGa : ∀ z ∈ U, DifferentiableAt ℂ G z := fun z hz => hG.differentiableAt
    (HO.mem_nhds hz)
  have hld : DifferentiableOn ℂ (logDeriv G) U :=
    CLoopCofactor.logDeriv_differentiableOn HO hG hne
  have e : logDeriv F = fun z => deriv F z * (F z)⁻¹ := by
    funext z; rw [logDeriv_apply, div_eq_mul_inv]
  have key := arg_principle_rect x0 x1 y0 y1 (· ∈ U) F G (deriv F) (deriv G) h l
    (CcontC_of_continuous hc) ((Convex_iff U).2 HU) ((Open_iff U).2 HO) HUA HUB HUD HUE
    (fun _ => rfl)
    (fun z hz => (((differentiable_prodfac l) z).mul (hGa z hz)).hasDerivAt)
    (fun z hz => (hGa z hz).hasDerivAt)
    hne
    (fun z hz => ⟨_, (((hld z hz).differentiableAt (HO.mem_nhds hz)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (HO.mem_nhds hz) hh)).hasDerivAt⟩)
    (fun z hz => by rw [hh hz, logDeriv_apply, div_eq_mul_inv])
    Hin
  rw [e, key]
  apply Complex.ext <;> simp

end TDLean.Spectral.CArgPrincipleRect
