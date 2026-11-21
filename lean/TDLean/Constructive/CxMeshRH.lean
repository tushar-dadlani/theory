/-
  TDLean.Constructive.CxMeshRH -- **W1124: the fixed-mesh Toeplitz form at mesh 1, and RH ⇒ every section is PSD**
  (move 16, hypothesis H1, direct direction).

  Mesh `d = 1` throughout (the tower's hat on `[−1, 1]`, `g = f ∗ f̃` the cubic B-spline).
  * **`Cx.qM m := qSh m`** = `Re gWArith (cos(m z)·ĝ)`: π·q₁(m) in the units of `WArith`, the Weil functional of
    `(g(· − m) + g(· + m))/2`; `Cx.qM_zero : qM 0 = gZ0` (W925) and `Cx.qM_one : qM 1 = gW1` (W920).
  * **`Cx.meshT N`**: the Toeplitz section `[qM |i − j|]_{i,j < N}`; `qfC (meshT N) c c = Σ_{i,j} c_i c_j qM |i − j|`,
    which is `W(F ∗ F̃)` for the lattice spline `F = Σ_j c_j·hat(· − j)` (stated through the weights below).
  * `Cx.wQF js c is c`: the admissible weight `Σ_{i,j} c_i c_j cos((i − j) z)·ĝ(z)` built by `AdmW.lin2`;
    **`Cx.wQF_val`**: `gWArith (wQF …) = qfC (meshTL …) …` (linearity), **`Cx.wQF_line`**: on the real line the
    weight is `((Σ c_i cos(i t))² + (Σ c_i sin(i t))²)·ĝ(t) = |Σ c_j e^{ijt}|²·ĝ(t) ≥ 0` (**`Cx.wQF_linePos`**).
  * **`Cx.rh_mesh_psd : RiemannHypothesis → ∀ N (c : List R), 0 ≤ qfC (meshT N) c c`** via `Cx.grh_weil_nonneg`.

  The converse (“PSD at one fixed mesh ⇒ RH”, conjecture H1′ of move 16) is NOT proved and not claimed; only the dyadic
  family of meshes is RH-equivalent, and that converse is Weil's criterion, open in the tower. This module assumes RH
  in `rh_mesh_psd`; nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftR
import TDLean.Constructive.TrigId

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The Toeplitz sequence and its sections -/

/-- **`qM m = Re gWArith (cos(m z)·ĝ)`** (π·q₁(m), mesh 1). -/
abbrev qM (m : Nat) : R := qSh (R.ofQ (mq m))

/-- `|i − j|`. -/
abbrev mdist (i j : Nat) : Nat := i - j + (j - i)

/-- Row `i` of the Toeplitz matrix over the column indices `js`. -/
def meshRowL (js : List Nat) (i : Nat) : List R := js.map (fun j => qM (mdist i j))

/-- The Toeplitz matrix over row indices `is` and column indices `js`. -/
def meshTL (is js : List Nat) : List (List R) := is.map (fun i => meshRowL js i)

/-- **The section `T_N = [qM |i − j|]_{i,j < N}`.** -/
abbrev meshT (N : Nat) : List (List R) := meshTL (List.range N) (List.range N)

/-! ## `qM 0`, `qM 1` -/

theorem qsCos_resp {u u' : R} (h : R.Eqv u u') (z : Cx) : Eqv (qsCos u z) (qsCos u' z) :=
  mul_respects (eqv_refl _) (add_respects
    (expS_respects (add_respects (mul_respects (mul_respects (eqv_refl _) (ofR_respR h)) (eqv_refl _)) (eqv_refl _)))
    (expS_respects (add_respects (mul_respects (neg_respects (mul_respects (eqv_refl _) (ofR_respR h))) (eqv_refl _))
      (eqv_refl _))))

theorem qSh_resp {u u' : R} (h : R.Eqv u u') : R.Eqv (qSh u) (qSh u') :=
  (gWArith_congr (qAdm u) (qAdm u') (fun z => mul_respects (qsCos_resp h z) (eqv_refl _))).1

theorem qM_zero : R.Eqv (qM 0) gZ0 :=
  R.eqv_trans (qSh_resp (RE.eqv [] (e1 := .const (mq 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) qSh_zero

theorem mq1_cIm : Eqv (cIm (R.ofQ (mq 1))) cI :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const 0) (.const (mq 1))) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const (mq 1)))) (e2 := .const 1)
      fun v => by simp only [RE.ev]; decide⟩

theorem mq1_ncIm : Eqv (-cIm (R.ofQ (mq 1))) (-cI) := neg_respects mq1_cIm

theorem qsCos_one (z : Cx) : Eqv (qsCos (R.ofQ (mq 1)) z) (cosW z) :=
  mul_respects (eqv_refl _) (add_respects
    (eqv_trans (eqv_symm (paE_eqv _ z)) (exp_respects (mul_respects mq1_cIm (eqv_refl _))))
    (eqv_trans (eqv_symm (paE_eqv _ z)) (exp_respects (mul_respects mq1_ncIm (eqv_refl _)))))

theorem qM_one : R.Eqv (qM 1) gW1 :=
  (gWArith_congr (qAdm (R.ofQ (mq 1))) S1.adm (fun z =>
    eqv_trans (mul_respects (qsCos_one z) (spH_S0_eq z)) (eqv_symm (spH_S1_eq z)))).1

/-! ## The weight of the quadratic form -/

/-- The zero weight. -/
abbrev wZm : AdmW := AdmW.lin2 (ofR (R.ofQ 0)) (ofR (R.ofQ 0)) S0.adm S0.adm

/-- `Σ_j v_j cos((i − j) z)·ĝ(z)` over the column indices `js`. -/
def wRow (i : Nat) : List Nat → List R → AdmW
  | [], _ => wZm
  | _ :: _, [] => wZm
  | j :: js, b :: v => AdmW.lin2 (ofR b) (ofR (R.ofQ 1)) (qAdm (R.ofQ (mq (mdist i j)))) (wRow i js v)

/-- **`Σ_i u_i Σ_j v_j cos((i − j) z)·ĝ(z)`.** -/
def wQF (js : List Nat) (v : List R) : List Nat → List R → AdmW
  | [], _ => wZm
  | _ :: _, [] => wZm
  | i :: is, a :: u => AdmW.lin2 (ofR a) (ofR (R.ofQ 1)) (wRow i js v) (wQF js v is u)

theorem wZm_val : Eqv (gWArith wZm) (ofR (R.ofQ 0)) :=
  eqv_trans (gWArith_lin_re _ _ _ _ S0.adm S0.adm gWArith_S0' gWArith_S0')
    (ofR_respR (RE.eqv [gZ0] (e1 := .add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0)
      fun v => by qrc))

theorem mesh_lin_alg (b x s : R) : R.Eqv (b * x + R.ofQ 1 * s) (b * x + s) :=
  RE.eqv [b, x, s] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qrc

theorem wRow_val (i : Nat) : ∀ (js : List Nat) (v : List R), Eqv (gWArith (wRow i js v)) (ofR (innerC (meshRowL js i) v))
  | [], _ => wZm_val
  | _ :: _, [] => wZm_val
  | _ :: js, b :: v => eqv_trans (gWArith_lin_re b (R.ofQ 1) _ _ _ _ (qsQ_real _) (wRow_val i js v))
      (ofR_respR (mesh_lin_alg _ _ _))

/-- **Linearity: `gWArith` of the weight is the quadratic form of the Toeplitz matrix.** -/
theorem wQF_val (js : List Nat) (v : List R) : ∀ (is : List Nat) (u : List R),
    Eqv (gWArith (wQF js v is u)) (ofR (qfC (meshTL is js) v u))
  | [], _ => wZm_val
  | _ :: _, [] => wZm_val
  | i :: is, a :: u => eqv_trans (gWArith_lin_re a (R.ofQ 1) _ _ _ _ (wRow_val i js v) (wQF_val js v is u))
      (ofR_respR (mesh_lin_alg _ _ _))

/-! ## The weight on the real line -/

theorem ml_im (u t : R) : R.Eqv (cIm u * ofR t).im (u * t) :=
  RE.eqv [u, t] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.const 0))
      (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.var 1)))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

theorem ml_im' (u t : R) : R.Eqv (-cIm u * ofR t).im (-(u * t)) :=
  RE.eqv [u, t] (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.const 0))
      (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.var 1)))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc

theorem ml_exp (w : Cx) {a : R} (h0 : R.Eqv w.re (R.ofQ 0)) (h1 : R.Eqv w.im a) : Eqv (exp w) ⟨R.cos a, R.sin a⟩ :=
  ⟨R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_respects h0) R.exp_zero) (R.cos_respects h1))
      (RE.eqv [R.cos a] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc),
   R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_respects h0) R.exp_zero) (R.sin_respects h1))
      (RE.eqv [R.sin a] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)⟩

/-- **`cos(u t)` is real on the real line.** -/
theorem qsCos_line (u t : R) : Eqv (qsCos u (ofR t)) (ofR (R.cos (u * t))) := by
  have e1 : Eqv (paE (cIm u) (ofR t)) ⟨R.cos (u * t), R.sin (u * t)⟩ :=
    eqv_trans (eqv_symm (paE_eqv _ _)) (ml_exp _ (qs_line_re u t) (ml_im u t))
  have e2 : Eqv (paE (-cIm u) (ofR t)) ⟨R.cos (u * t), -R.sin (u * t)⟩ :=
    eqv_trans (eqv_symm (paE_eqv _ _)) (eqv_trans (ml_exp _ (qs_line_re' u t) (ml_im' u t))
      ⟨R.cos_neg _, R.sin_neg _⟩)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects e1 e2)) ⟨?_, ?_⟩
  · exact RE.eqv [R.cos (u * t), R.sin (u * t)]
      (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.var 1)))))) (e2 := .var 0) fun v => by qrc
  · exact RE.eqv [R.cos (u * t), R.sin (u * t)]
      (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 1))))
        (.mul (.const 0) (.add (.var 0) (.var 0)))) (e2 := .const 0) fun v => by qrc

/-- `ĝ(t)` (real part) on the real line. -/
abbrev hS (t : R) : R := (spH S0.L (ofR t)).re

theorem hS_eqv (t : R) : Eqv (spH S0.L (ofR t)) (ofR (hS t)) := by
  have hreal : IsReal (ofR t) := R.eqv_refl _
  exact ⟨R.eqv_refl _, R.eqv_trans (spH_S0_eq _).2 (tfH_real hreal)⟩

theorem hS_nonneg (t : R) : R.Le (R.ofQ 0) (hS t) := by
  have hreal : IsReal (ofR t) := R.eqv_refl _
  exact R.le_of_le_of_eqv (tfH_nonneg hreal) (R.eqv_symm (spH_S0_eq (ofR t)).1)

/-- The kernel `cos(|i − j| t)`. -/
abbrev kc (t : R) (i j : Nat) : R := R.cos (R.ofQ (mq (mdist i j)) * t)

/-- `cos(i t)` and `sin(i t)`. -/
abbrev cn (t : R) (i : Nat) : R := R.cos (R.ofQ (mq i) * t)
abbrev sn (t : R) (i : Nat) : R := R.sin (R.ofQ (mq i) * t)

theorem kc_up (t : R) (j d : Nat) : R.Eqv (kc t (j + d) j) (cn t (j + d) * cn t j + sn t (j + d) * sn t j) := by
  have hm : mdist (j + d) j = d := by
    show j + d - j + (j - (j + d)) = d
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right j d), Nat.add_zero]
  show R.Eqv (R.cos (R.ofQ (mq (mdist (j + d) j)) * t)) _
  rw [hm]
  refine R.eqv_trans (R.cos_respects ?_) (R.cos_sub _ _)
  exact RE.eqv [t] (e1 := .mul (.const (mq d)) (.var 0))
    (e2 := .add (.mul (.const (mq (j + d))) (.var 0)) (.neg (.mul (.const (mq j)) (.var 0)))) fun v => by qrc

theorem kc_dn (t : R) (i d : Nat) : R.Eqv (kc t i (i + d)) (cn t i * cn t (i + d) + sn t i * sn t (i + d)) := by
  have hm : mdist i (i + d) = d := by
    show i - (i + d) + (i + d - i) = d
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right i d), Nat.zero_add]
  show R.Eqv (R.cos (R.ofQ (mq (mdist i (i + d))) * t)) _
  rw [hm]
  refine R.eqv_trans (R.cos_respects ?_) (R.eqv_trans (R.cos_neg _) (R.cos_sub _ _))
  exact RE.eqv [t] (e1 := .mul (.const (mq d)) (.var 0))
    (e2 := .neg (.add (.mul (.const (mq i)) (.var 0)) (.neg (.mul (.const (mq (i + d))) (.var 0))))) fun v => by qrc

/-- **`cos((i − j) t) = cos(i t) cos(j t) + sin(i t) sin(j t)`.** -/
theorem kc_split (t : R) (i j : Nat) : R.Eqv (kc t i j) (cn t i * cn t j + sn t i * sn t j) := by
  rcases Nat.le_total j i with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact kc_up t j d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact kc_dn t i d

/-- `Σ_j v_j cos(j t)`, `Σ_j v_j sin(j t)`. -/
abbrev Cs (t : R) (js : List Nat) (v : List R) : R := innerC (js.map (cn t)) v
abbrev Sn (t : R) (js : List Nat) (v : List R) : R := innerC (js.map (sn t)) v

theorem row_split_alg (b k ci cj si sj C S : R) (hk : R.Eqv k (ci * cj + si * sj)) :
    R.Eqv (b * k + (ci * C + si * S)) (ci * (b * cj + C) + si * (b * sj + S)) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hk) (R.eqv_refl _))
    (RE.eqv [b, ci, cj, si, sj, C, S]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))))
        (.add (.mul (.var 1) (.var 5)) (.mul (.var 3) (.var 6))))
      (e2 := .add (.mul (.var 1) (.add (.mul (.var 0) (.var 2)) (.var 5)))
        (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.var 6)))) fun v => by qrc)

theorem row_split (t : R) (i : Nat) : ∀ (js : List Nat) (v : List R),
    R.Eqv (innerC (js.map (kc t i)) v) (cn t i * Cs t js v + sn t i * Sn t js v)
  | [], _ => RE.eqv [cn t i, sn t i] (e1 := .const 0)
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) fun v => by qrc
  | _ :: _, [] => RE.eqv [cn t i, sn t i] (e1 := .const 0)
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) fun v => by qrc
  | j :: js, b :: v => R.eqv_trans (R.add_respects (R.eqv_refl _) (row_split t i js v))
      (row_split_alg b _ _ _ _ _ _ _ (kc_split t i j))

theorem wz_line_alg (X : Cx) (h : R) : Eqv (ofR (R.ofQ 0) * X + ofR (R.ofQ 0) * X) (ofR (R.ofQ 0 * h)) :=
  ⟨RE.eqv [X.re, X.im, h]
    (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (e2 := .mul (.const 0) (.var 2)) fun v => by qrc,
   RE.eqv [X.re, X.im]
    (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0)))
      (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0)))) (e2 := .const 0) fun v => by qrc⟩

theorem lin_line_alg (b k s h : R) : Eqv (ofR b * ofR (k * h) + ofR (R.ofQ 1) * ofR (s * h)) (ofR ((b * k + s) * h)) :=
  ⟨RE.eqv [b, k, s, h]
    (e1 := .add (.add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.neg (.mul (.const 0) (.const 0))))
      (.add (.mul (.const 1) (.mul (.var 2) (.var 3))) (.neg (.mul (.const 0) (.const 0)))))
    (e2 := .mul (.add (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) fun v => by qrc,
   RE.eqv [b, k, s, h]
    (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.mul (.var 1) (.var 3))))
      (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.mul (.var 2) (.var 3))))) (e2 := .const 0) fun v => by qrc⟩

theorem ofR_mul_ofR (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc,
   RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0) fun v => by qrc⟩

/-- The shifted weight at a real point: `cos(|i − j| t)·ĝ(t)`. -/
theorem qAdm_line (t : R) (i j : Nat) :
    Eqv ((qAdm (R.ofQ (mq (mdist i j)))).H (ofR t)) (ofR (kc t i j * hS t)) :=
  eqv_trans (mul_respects (qsCos_line _ t) (hS_eqv t)) (ofR_mul_ofR _ _)

theorem wRow_line (t : R) (i : Nat) : ∀ (js : List Nat) (v : List R),
    Eqv ((wRow i js v).H (ofR t)) (ofR (innerC (js.map (kc t i)) v * hS t))
  | [], _ => wz_line_alg _ _
  | _ :: _, [] => wz_line_alg _ _
  | j :: js, _ :: v => eqv_trans (add_respects (mul_respects (eqv_refl _) (qAdm_line t i j))
      (mul_respects (eqv_refl _) (wRow_line t i js v))) (lin_line_alg _ _ _ _)

theorem qf_split_alg (a ci si C S C' S' X h : R) (hX : R.Eqv X (ci * C + si * S)) :
    R.Eqv ((a * X + (C' * C + S' * S)) * h) (((a * ci + C') * C + (a * si + S') * S) * h) :=
  R.eqv_trans (R.mul_respects (R.add_respects (R.mul_respects (R.eqv_refl _) hX) (R.eqv_refl _)) (R.eqv_refl _))
    (RE.eqv [a, ci, si, C, S, C', S', h]
      (e1 := .mul (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))))
        (.add (.mul (.var 5) (.var 3)) (.mul (.var 6) (.var 4)))) (.var 7))
      (e2 := .mul (.add (.mul (.add (.mul (.var 0) (.var 1)) (.var 5)) (.var 3))
        (.mul (.add (.mul (.var 0) (.var 2)) (.var 6)) (.var 4))) (.var 7)) fun v => by qrc)

theorem qf_zero_alg (C S h : R) : R.Eqv (R.ofQ 0 * h) ((R.ofQ 0 * C + R.ofQ 0 * S) * h) :=
  RE.eqv [C, S, h] (e1 := .mul (.const 0) (.var 2))
    (e2 := .mul (.add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 1))) (.var 2)) fun v => by qrc

/-- **The weight on the real line**: `(Σ_i u_i cos(i t)·Σ_j v_j cos(j t) + Σ_i u_i sin(i t)·Σ_j v_j sin(j t))·ĝ(t)`. -/
theorem wQF_line (t : R) (js : List Nat) (v : List R) : ∀ (is : List Nat) (u : List R),
    Eqv ((wQF js v is u).H (ofR t)) (ofR ((Cs t is u * Cs t js v + Sn t is u * Sn t js v) * hS t))
  | [], _ => eqv_trans (wz_line_alg _ (hS t)) (ofR_respR (qf_zero_alg _ _ _))
  | _ :: _, [] => eqv_trans (wz_line_alg _ (hS t)) (ofR_respR (qf_zero_alg _ _ _))
  | i :: is, _ :: u => eqv_trans (add_respects (mul_respects (eqv_refl _) (wRow_line t i js v))
      (mul_respects (eqv_refl _) (wQF_line t js v is u)))
      (eqv_trans (lin_line_alg _ _ _ _) (ofR_respR (qf_split_alg _ _ _ _ _ _ _ _ _ (row_split t i js v))))

/-- **The weight of `Σ c_i c_j cos((i − j) z)·ĝ` is `|Σ c_j e^{ijt}|²·ĝ(t) ≥ 0` on the real line.** -/
theorem wQF_linePos (js : List Nat) (c : List R) : GLinePos (wQF js c js c) := fun t =>
  R.le_trans (R.mul_nonneg (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)) (hS_nonneg t))
    (R.le_of_eqv (R.eqv_symm (wQF_line t js c js c).1))

/-! ## RH ⇒ every section is positive semidefinite -/

/-- **Under RH every finite Toeplitz section of `qM` is positive semidefinite**:
  `0 ≤ Σ_{i,j < N} c_i c_j·qM |i − j|` for every `N` and every real vector `c` (`qfC` = `Σ_i c_i Σ_j T_ij c_j`;
  a vector longer or shorter than `N` is truncated to the common length). RH is assumed, not proved; the converse at a
  fixed mesh is open (conjecture H1′). -/
theorem rh_mesh_psd (hRH : RiemannHypothesis) (N : Nat) (c : List R) : R.Le (R.ofQ 0) (qfC (meshT N) c c) :=
  R.le_trans (grh_weil_nonneg _ (wQF_linePos (List.range N) c) hRH)
    (R.le_of_eqv (wQF_val (List.range N) c (List.range N) c).1)

end Cx

end TDLean.Constructive
