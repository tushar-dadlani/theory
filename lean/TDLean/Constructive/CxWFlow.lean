/-
  TDLean.Constructive.CxWFlow -- **W1158: the Weil flow — finite real-shift vectors, the arithmetic pairing,
  translation invariance, `⟨T(u)g, g⟩ = q(u)` and `RH ↔ the pairing is positive` (a reformulation)** (move 17).

  RH is OPEN. Everything here is either a definition, an identity, a consequence of RH, or a reformulation of RH;
  nothing here is progress on RH.

  * `Cx.WV := List (R × R)`: a vector `F = Σ_j c_j δ_{x_j}` (pairs (shift `x_j`, coefficient `c_j`), all real),
    standing for the test function `Σ_j c_j f(· − x_j)`, `f` the hat on `[−1, 1]`.
  * **`Cx.wflowW F G`**: the combined admissible weight `Σ_{j,k} c_j b_k cos((x_j − y_k) z)·ĝ(z)` (`AdmW.lin2`,
    `qAdm`; `ĝ = |f̂|²` the hat weight `S0`, `spH S0.L = tfH`), and **`Cx.wflowP F G := Re gWArith (wflowW F G)`**:
    the arithmetic side of the explicit formula (pole, `log π`, Γ, primes — no zeros).
  * **`Cx.wflowT u F`**: translation, every shift `x_j ↦ x_j + u`.
  * `Cx.wflowP_val`: `wflowP F G = Σ_j c_j Σ_k b_k qSh(x_j − y_k)`; `Cx.qSh_neg` (`q` is even); **`Cx.wflowP_symm`**,
    `Cx.wflowP_append_l/r`, `Cx.wflowP_scale_l/r` (symmetric bilinear form);
  * **`Cx.wflowP_transl : wflowP (wflowT u F) (wflowT u G) = wflowP F G`** (the flow is an isometry of the pairing);
  * **`Cx.wflowP_unit : wflowP [(u, 1)] [(0, 1)] = qSh u`** (`⟨T(u)g, g⟩ = q(u)`, Lean units `qSh = π·q`);
  * **`Cx.wflowW_line`**: on the real line the weight is `(C_F C_G + S_F S_G)·ĝ(t)` with `C_F = Σ c_j cos(x_j t)`,
    `S_F = Σ c_j sin(x_j t)`; for `G = F` it is `|Σ c_j e^{i x_j t}|²·ĝ(t) ≥ 0` (`Cx.wflowW_linePos`);
  * `Cx.wflowP_pair : wflowP F F = 2(qSh 0 − qSh u)` for `F = δ_0 − δ_u`;
  * **`Cx.rh_iff_wflow_pos : RiemannHypothesis ↔ ∀ F, 0 ≤ wflowP F F`** — ⇒ by `Cx.grh_weil_nonneg`, ⇐ by the
    two-point vectors and `Cx.rh_iff_qshift`. A reformulation (Weil's criterion on finite shift combinations of one
    hat); RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshRH
import TDLean.Constructive.CxQShiftW

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `q` is even -/

theorem wf_cIm_neg (u : R) : Eqv (cIm (-u)) (-cIm u) :=
  ⟨RE.eqv [u] (e1 := .add (.mul (.const 0) (.neg (.var 0))) (.neg (.mul (.const 1) (.const 0))))
      (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) fun v => by qrc,
   RE.eqv [u] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.neg (.var 0))))
      (e2 := .neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) fun v => by qrc⟩

theorem wf_neg_neg (c : Cx) : Eqv (-(-c)) c :=
  CE.eqv [c] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem wf_paE_resp {c c' : Cx} (h : Eqv c c') (z : Cx) : Eqv (paE c z) (paE c' z) :=
  expS_respects (add_respects (mul_respects h (eqv_refl _)) (eqv_refl _))

/-- `cos(−u z) = cos(u z)`. -/
theorem qsCos_neg (u : R) (z : Cx) : Eqv (qsCos (-u) z) (qsCos u z) :=
  mul_respects (eqv_refl _) (eqv_trans (add_respects (wf_paE_resp (wf_cIm_neg u) z)
    (wf_paE_resp (eqv_trans (neg_respects (wf_cIm_neg u)) (wf_neg_neg _)) z)) (add_comm' _ _))

/-- **`q(−u) = q(u)`.** -/
theorem qSh_neg (u : R) : R.Eqv (qSh (-u)) (qSh u) :=
  (gWArith_congr (qAdm (-u)) (qAdm u) (fun z => mul_respects (qsCos_neg u z) (eqv_refl _))).1

/-! ## Vectors, the combined weight and the pairing -/

/-- A finite vector `Σ_j c_j δ_{x_j}`: a list of pairs (shift `x_j`, coefficient `c_j`). -/
abbrev WV : Type := List (R × R)

/-- `Σ_k b_k cos((x − y_k) z)·ĝ(z)`. -/
def wfRow (x : R) : WV → AdmW
  | [] => wZm
  | (y, b) :: G => AdmW.lin2 (ofR b) (ofR (R.ofQ 1)) (qAdm (x + -y)) (wfRow x G)

/-- `Σ_j c_j Σ_k b_k cos((x_j − y_k) z)·ĝ(z)` (recursion over `F`, `G` fixed). -/
def wfQF (G : WV) : WV → AdmW
  | [] => wZm
  | (x, c) :: F => AdmW.lin2 (ofR c) (ofR (R.ofQ 1)) (wfRow x G) (wfQF G F)

/-- **The combined weight of the pair `(F, G)`.** -/
abbrev wflowW (F G : WV) : AdmW := wfQF G F

/-- **The Weil pairing `⟨F, G⟩`**: the arithmetic side of the explicit formula at the combined weight. -/
abbrev wflowP (F G : WV) : R := (gWArith (wflowW F G)).re

/-- **The translation flow `T(u)`**: every shift moves by `u`. -/
def wflowT (u : R) (F : WV) : WV := F.map (fun p => (p.1 + u, p.2))

/-- Scaling the coefficients. -/
def wflowScale (a : R) (F : WV) : WV := F.map (fun p => (p.1, a * p.2))

/-! ## The value: a double sum of `qSh` -/

/-- `Σ_k b_k qSh(x − y_k)`. -/
def wfRS (x : R) : WV → R
  | [] => R.ofQ 0
  | (y, b) :: G => b * qSh (x + -y) + wfRS x G

/-- `Σ_j c_j Σ_k b_k qSh(x_j − y_k)`. -/
def wfS : WV → WV → R
  | [], _ => R.ofQ 0
  | (x, c) :: F, G => c * wfRS x G + wfS F G

theorem wfRow_val (x : R) : ∀ G : WV, Eqv (gWArith (wfRow x G)) (ofR (wfRS x G))
  | [] => wZm_val
  | (_, b) :: G => eqv_trans (gWArith_lin_re b (R.ofQ 1) _ _ _ _ (qsQ_real _) (wfRow_val x G))
      (ofR_respR (mesh_lin_alg _ _ _))

theorem wfQF_val (G : WV) : ∀ F : WV, Eqv (gWArith (wfQF G F)) (ofR (wfS F G))
  | [] => wZm_val
  | (x, c) :: F => eqv_trans (gWArith_lin_re c (R.ofQ 1) _ _ _ _ (wfRow_val x G) (wfQF_val G F))
      (ofR_respR (mesh_lin_alg _ _ _))

/-- **`⟨F, G⟩ = Σ_j c_j Σ_k b_k qSh(x_j − y_k)`.** -/
theorem wflowP_val (F G : WV) : R.Eqv (wflowP F G) (wfS F G) := (wfQF_val G F).1

/-! ## Translation invariance -/

theorem wf_tr_alg (x y u : R) : R.Eqv (x + u + -(y + u)) (x + -y) :=
  RE.eqv [x, y, u] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc

theorem wfRS_transl (x u : R) : ∀ G : WV, R.Eqv (wfRS (x + u) (wflowT u G)) (wfRS x G)
  | [] => R.eqv_refl _
  | (y, b) :: G => R.add_respects (R.mul_respects (R.eqv_refl b) (qSh_resp (wf_tr_alg x y u))) (wfRS_transl x u G)

theorem wfS_transl (u : R) (G : WV) : ∀ F : WV, R.Eqv (wfS (wflowT u F) (wflowT u G)) (wfS F G)
  | [] => R.eqv_refl _
  | (x, c) :: F => R.add_respects (R.mul_respects (R.eqv_refl c) (wfRS_transl x u G)) (wfS_transl u G F)

/-- **The flow is an isometry of the pairing**: `⟨T(u)F, T(u)G⟩ = ⟨F, G⟩`. -/
theorem wflowP_transl (u : R) (F G : WV) : R.Eqv (wflowP (wflowT u F) (wflowT u G)) (wflowP F G) :=
  R.eqv_trans (wflowP_val _ _) (R.eqv_trans (wfS_transl u G F) (R.eqv_symm (wflowP_val F G)))

/-! ## `⟨T(u)g, g⟩ = q(u)` -/

/-- **`⟨δ_u, δ_0⟩ = qSh u`**: the matrix coefficient of the flow at the hat is `q(u)` (Lean units `π·q`). -/
theorem wflowP_unit (u : R) : R.Eqv (wflowP [(u, R.ofQ 1)] [(R.ofQ 0, R.ofQ 1)]) (qSh u) := by
  refine R.eqv_trans (wflowP_val _ _) ?_
  show R.Eqv (R.ofQ 1 * (R.ofQ 1 * qSh (u + -R.ofQ 0) + R.ofQ 0) + R.ofQ 0) _
  have h : R.Eqv (qSh (u + -R.ofQ 0)) (qSh u) :=
    qSh_resp (RE.eqv [u] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) h)
    (R.eqv_refl _))) (R.eqv_refl _)) ?_
  exact RE.eqv [qSh u] (e1 := .add (.mul (.const 1) (.add (.mul (.const 1) (.var 0)) (.const 0))) (.const 0))
    (e2 := .var 0) fun v => by qrc

/-- The same with the flow written out: `⟨T(u)δ_0, δ_0⟩ = qSh u`. -/
theorem wflowP_unitT (u : R) :
    R.Eqv (wflowP (wflowT u [(R.ofQ 0, R.ofQ 1)]) [(R.ofQ 0, R.ofQ 1)]) (qSh u) := by
  refine R.eqv_trans (wflowP_val _ _) ?_
  show R.Eqv (R.ofQ 1 * (R.ofQ 1 * qSh (R.ofQ 0 + u + -R.ofQ 0) + R.ofQ 0) + R.ofQ 0) _
  have h : R.Eqv (qSh (R.ofQ 0 + u + -R.ofQ 0)) (qSh u) :=
    qSh_resp (RE.eqv [u] (e1 := .add (.add (.const 0) (.var 0)) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) h)
    (R.eqv_refl _))) (R.eqv_refl _)) ?_
  exact RE.eqv [qSh u] (e1 := .add (.mul (.const 1) (.add (.mul (.const 1) (.var 0)) (.const 0))) (.const 0))
    (e2 := .var 0) fun v => by qrc

/-! ## Symmetric bilinear form -/

theorem wfS_nil_r : ∀ F : WV, R.Eqv (wfS F []) (R.ofQ 0)
  | [] => R.eqv_refl _
  | (_, c) :: F => R.eqv_trans (R.add_respects (R.eqv_refl _) (wfS_nil_r F))
      (RE.eqv [c] (e1 := .add (.mul (.var 0) (.const 0)) (.const 0)) (e2 := .const 0) fun v => by qrc)

theorem wf_cons_alg (c b Q Q' R1 W T S : R) (hQ : R.Eqv Q Q') (hW : R.Eqv W (b * T + S)) :
    R.Eqv (c * (b * Q + R1) + W) (b * (c * Q' + T) + (c * R1 + S)) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) hQ)
    (R.eqv_refl _))) hW)
    (RE.eqv [c, b, Q', R1, T, S] (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
        (.add (.mul (.var 1) (.var 4)) (.var 5)))
      (e2 := .add (.mul (.var 1) (.add (.mul (.var 0) (.var 2)) (.var 4))) (.add (.mul (.var 0) (.var 3)) (.var 5)))
      fun v => by qrc)

theorem wf_swap (x y : R) : R.Eqv (qSh (x + -y)) (qSh (y + -x)) :=
  R.eqv_trans (R.eqv_symm (qSh_neg _)) (qSh_resp (RE.eqv [x, y] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
    (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc))

/-- Peeling one point off the second slot. -/
theorem wfS_cons_r (y b : R) (G : WV) : ∀ F : WV, R.Eqv (wfS F ((y, b) :: G)) (b * wfRS y F + wfS F G)
  | [] => RE.eqv [b] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.const 0)) fun v => by qrc
  | (x, c) :: F => wf_cons_alg c b _ _ _ _ _ _ (wf_swap x y) (wfS_cons_r y b G F)

theorem wfS_symm (F : WV) : ∀ G : WV, R.Eqv (wfS F G) (wfS G F)
  | [] => wfS_nil_r F
  | (y, b) :: G => R.eqv_trans (wfS_cons_r y b G F) (R.add_respects (R.eqv_refl _) (wfS_symm F G))

/-- **`⟨F, G⟩ = ⟨G, F⟩`.** -/
theorem wflowP_symm (F G : WV) : R.Eqv (wflowP F G) (wflowP G F) :=
  R.eqv_trans (wflowP_val F G) (R.eqv_trans (wfS_symm F G) (R.eqv_symm (wflowP_val G F)))

theorem wfS_append_l (G : WV) : ∀ F F' : WV, R.Eqv (wfS (F ++ F') G) (wfS F G + wfS F' G)
  | [], F' => RE.eqv [wfS F' G] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc
  | (x, c) :: F, F' => R.eqv_trans (R.add_respects (R.eqv_refl _) (wfS_append_l G F F'))
      (RE.eqv [c * wfRS x G, wfS F G, wfS F' G] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
        (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by qrc)

/-- **Additivity in the first slot.** -/
theorem wflowP_append_l (F F' G : WV) : R.Eqv (wflowP (F ++ F') G) (wflowP F G + wflowP F' G) :=
  R.eqv_trans (wflowP_val _ _) (R.eqv_trans (wfS_append_l G F F')
    (R.add_respects (R.eqv_symm (wflowP_val F G)) (R.eqv_symm (wflowP_val F' G))))

/-- **Additivity in the second slot.** -/
theorem wflowP_append_r (F G G' : WV) : R.Eqv (wflowP F (G ++ G')) (wflowP F G + wflowP F G') :=
  R.eqv_trans (wflowP_symm _ _) (R.eqv_trans (wflowP_append_l G G' F)
    (R.add_respects (wflowP_symm G F) (wflowP_symm G' F)))

theorem wfS_scale_l (a : R) (G : WV) : ∀ F : WV, R.Eqv (wfS (wflowScale a F) G) (a * wfS F G)
  | [] => RE.eqv [a] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) fun v => by qrc
  | (x, c) :: F => R.eqv_trans (R.add_respects (R.eqv_refl _) (wfS_scale_l a G F))
      (RE.eqv [a, c, wfRS x G, wfS F G] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3)))
        (e2 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3))) fun v => by qrc)

/-- **Homogeneity in the first slot.** -/
theorem wflowP_scale_l (a : R) (F G : WV) : R.Eqv (wflowP (wflowScale a F) G) (a * wflowP F G) :=
  R.eqv_trans (wflowP_val _ _) (R.eqv_trans (wfS_scale_l a G F) (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (wflowP_val F G))))

/-- **Homogeneity in the second slot.** -/
theorem wflowP_scale_r (a : R) (F G : WV) : R.Eqv (wflowP F (wflowScale a G)) (a * wflowP F G) :=
  R.eqv_trans (wflowP_symm _ _) (R.eqv_trans (wflowP_scale_l a G F) (R.mul_respects (R.eqv_refl _)
    (wflowP_symm G F)))

/-! ## The combined weight on the real line -/

/-- `Σ_k b_k cos((x − y_k) t)`. -/
def wfRK (t x : R) : WV → R
  | [] => R.ofQ 0
  | (y, b) :: G => b * R.cos ((x + -y) * t) + wfRK t x G

/-- `C_F(t) = Σ_j c_j cos(x_j t)`. -/
def wfC (t : R) : WV → R
  | [] => R.ofQ 0
  | (x, c) :: F => c * R.cos (x * t) + wfC t F

/-- `S_F(t) = Σ_j c_j sin(x_j t)`. -/
def wfSn (t : R) : WV → R
  | [] => R.ofQ 0
  | (x, c) :: F => c * R.sin (x * t) + wfSn t F

/-- The shifted weight at a real point: `cos(u t)·ĝ(t)`. -/
theorem qAdm_lineR (t u : R) : Eqv ((qAdm u).H (ofR t)) (ofR (R.cos (u * t) * hS t)) :=
  eqv_trans (mul_respects (qsCos_line _ t) (hS_eqv t)) (ofR_mul_ofR _ _)

theorem wfRow_line (t x : R) : ∀ G : WV, Eqv ((wfRow x G).H (ofR t)) (ofR (wfRK t x G * hS t))
  | [] => wz_line_alg _ _
  | (y, _) :: G => eqv_trans (add_respects (mul_respects (eqv_refl _) (qAdm_lineR t (x + -y)))
      (mul_respects (eqv_refl _) (wfRow_line t x G))) (lin_line_alg _ _ _ _)

/-- `cos((x − y) t) = cos(x t) cos(y t) + sin(x t) sin(y t)`. -/
theorem wf_kc (t x y : R) :
    R.Eqv (R.cos ((x + -y) * t)) (R.cos (x * t) * R.cos (y * t) + R.sin (x * t) * R.sin (y * t)) :=
  R.eqv_trans (R.cos_respects (RE.eqv [x, y, t] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) fun v => by qrc)) (R.cos_sub _ _)

theorem wfRK_split (t x : R) : ∀ G : WV,
    R.Eqv (wfRK t x G) (R.cos (x * t) * wfC t G + R.sin (x * t) * wfSn t G)
  | [] => RE.eqv [R.cos (x * t), R.sin (x * t)] (e1 := .const 0)
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) fun v => by qrc
  | (y, b) :: G => R.eqv_trans (R.add_respects (R.eqv_refl _) (wfRK_split t x G))
      (row_split_alg b _ _ _ _ _ _ _ (wf_kc t x y))

/-- **The combined weight on the real line**: `(C_F C_G + S_F S_G)·ĝ(t)`. -/
theorem wfQF_line (t : R) (G : WV) : ∀ F : WV,
    Eqv ((wfQF G F).H (ofR t)) (ofR ((wfC t F * wfC t G + wfSn t F * wfSn t G) * hS t))
  | [] => eqv_trans (wz_line_alg _ (hS t)) (ofR_respR (qf_zero_alg _ _ _))
  | (x, _) :: F => eqv_trans (add_respects (mul_respects (eqv_refl _) (wfRow_line t x G))
      (mul_respects (eqv_refl _) (wfQF_line t G F)))
      (eqv_trans (lin_line_alg _ _ _ _) (ofR_respR (qf_split_alg _ _ _ _ _ _ _ _ _ (wfRK_split t x G))))

/-- **`wflowW F G` on the real line.** -/
theorem wflowW_line (t : R) (F G : WV) :
    Eqv ((wflowW F G).H (ofR t)) (ofR ((wfC t F * wfC t G + wfSn t F * wfSn t G) * hS t)) := wfQF_line t G F

/-- **`wflowW F F = |Σ_j c_j e^{i x_j t}|²·ĝ(t) ≥ 0` on the real line.** -/
theorem wflowW_linePos (F : WV) : GLinePos (wflowW F F) := fun t =>
  R.le_trans (R.mul_nonneg (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)) (hS_nonneg t))
    (R.le_of_eqv (R.eqv_symm (wflowW_line t F F).1))

/-! ## RH ⇔ the pairing is positive -/

/-- **Under RH the pairing is positive semidefinite** (RH assumed, not proved). -/
theorem rh_wflow_pos (hRH : RiemannHypothesis) (F : WV) : R.Le (R.ofQ 0) (wflowP F F) :=
  grh_weil_nonneg (wflowW F F) (wflowW_linePos F) hRH

/-- The two-point vector `δ_0 − δ_u`. -/
abbrev wfPair (u : R) : WV := [(R.ofQ 0, R.ofQ 1), (u, R.ofQ (-1))]

/-- **`⟨δ_0 − δ_u, δ_0 − δ_u⟩ = 2(qSh 0 − qSh u)`.** -/
theorem wflowP_pair (u : R) : R.Eqv (wflowP (wfPair u) (wfPair u)) (R.ofQ (mq 2) * (qSh (R.ofQ 0) + -qSh u)) := by
  refine R.eqv_trans (wflowP_val _ _) ?_
  show R.Eqv (R.ofQ 1 * (R.ofQ 1 * qSh (R.ofQ 0 + -R.ofQ 0) + (R.ofQ (-1) * qSh (R.ofQ 0 + -u) + R.ofQ 0)) +
    (R.ofQ (-1) * (R.ofQ 1 * qSh (u + -R.ofQ 0) + (R.ofQ (-1) * qSh (u + -u) + R.ofQ 0)) + R.ofQ 0)) _
  have h1 : R.Eqv (qSh (R.ofQ 0 + -R.ofQ 0)) (qSh (R.ofQ 0)) :=
    qSh_resp (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have h2 : R.Eqv (qSh (R.ofQ 0 + -u)) (qSh u) :=
    R.eqv_trans (qSh_resp (RE.eqv [u] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qrc))
      (qSh_neg u)
  have h3 : R.Eqv (qSh (u + -R.ofQ 0)) (qSh u) :=
    qSh_resp (RE.eqv [u] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)
  have h4 : R.Eqv (qSh (u + -u)) (qSh (R.ofQ 0)) :=
    qSh_resp (RE.eqv [u] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)
  refine R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) h1)
      (R.add_respects (R.mul_respects (R.eqv_refl _) h2) (R.eqv_refl _))))
    (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) h3)
      (R.add_respects (R.mul_respects (R.eqv_refl _) h4) (R.eqv_refl _)))) (R.eqv_refl _))) ?_
  exact RE.eqv [qSh (R.ofQ 0), qSh u]
    (e1 := .add (.mul (.const 1) (.add (.mul (.const 1) (.var 0)) (.add (.mul (.const (-1)) (.var 1)) (.const 0))))
      (.add (.mul (.const (-1)) (.add (.mul (.const 1) (.var 1)) (.add (.mul (.const (-1)) (.var 0)) (.const 0))))
        (.const 0)))
    (e2 := .mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc

/-- Positivity on the two-point vectors gives `qSh u ≤ qSh 0`. -/
theorem wflow_pair_le (u : R) (h : R.Le (R.ofQ 0) (wflowP (wfPair u) (wfPair u))) : R.Le (qSh u) (qSh (R.ofQ 0)) := by
  have hX : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (qSh (R.ofQ 0) + -qSh u)) := R.le_trans h (R.le_of_eqv (wflowP_pair u))
  have hY := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hX
  refine R.le_trans (R.le_of_eqv (RE.eqv [qSh u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) hY) (R.le_of_eqv ?_))
  exact RE.eqv [qSh u, qSh (R.ofQ 0)]
    (e1 := .add (.var 0) (.mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 0))))))
    (e2 := .var 1) fun v => by qrc

/-- **`RiemannHypothesis ↔ ∀ F, 0 ≤ ⟨F, F⟩`** — RH is equivalent to positivity of the arithmetic Weil pairing on finite
  combinations of real shifts of the hat (equivalently: the translation flow is unitary after GNS). A reformulation
  with both directions proved (⇐ through `Cx.rh_iff_qshift`); RH stays open. -/
theorem rh_iff_wflow_pos : RiemannHypothesis ↔ ∀ F : WV, R.Le (R.ofQ 0) (wflowP F F) :=
  ⟨fun hRH F => rh_wflow_pos hRH F, fun h => rh_iff_qshift.2 (fun u _ => wflow_pair_le u (h (wfPair u)))⟩

end Cx

end TDLean.Constructive
