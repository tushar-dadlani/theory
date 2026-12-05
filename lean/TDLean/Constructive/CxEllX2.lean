/-
  TDLean.Constructive.CxEllX2 -- **C3-5, part 2: the lemniscatic function `X` as a theta quotient**
  (docs/c3_scoping.md §0, §1.1 step 3, §3), choice-free and division-free.

  `X(z) = (θ₃/θ₁)²(πz)` is represented by its numerator and denominator
  **`Cx.ellXN z = θ₃(πz)²`**, **`Cx.ellXD z = θ₁(πz)²`** (`X = XN/XD`; the normalisation of
  `scripts/explore/c3/mpc.py`, `X(z) = Pfun(πz)`, `P = (θ₃/θ₁)²`). Identities of `X` are stated between
  numerators and denominators, so no apartness is needed.
  * **DUP** (`Cx.ellX_dupN`, `Cx.ellX_dupD`): with `K = θ₃(0)⁶`, `G(N, D) = (N² + D²)²`,
    `F(N, D) = 4ND(N² − D²)`: `K·XN(2z) = G(XN(z), XD(z))`, `K·XD(2z) = F(XN(z), XD(z))`; hence
    `XN(2z)·F = XD(2z)·G` (`Cx.ellX_dup`), i.e. `X(2z)·4X(X²−1) = (X²+1)²`.
  * **Projective equality** `Cx.ellXEq z w`: `(XN z, XD z) = μ·(XN w, XD w)` with `μ` invertible; it is an
    equivalence relation (`ellXEq_refl`, `_symm`, `_trans`, `ellXEq_of_eqv`).
  * **Evenness** (`Cx.ellXEq_neg`) and **`L`-periodicity** (`Cx.ellXEq_add1`, `Cx.ellXEq_addI`,
    `Cx.ellXEq_lat`: `X(z + m + ni) = X(z)` projectively; the `τ`-shift multiplies `θ₃`, `θ₁` by the same
    `q^{-1}e^{-2ix}`).
  * **Orbit closure** (`Cx.ellX_close_pos`, `Cx.ellX_close_neg`): if `2^k w = ±w + γ`, `γ ∈ ℤ[i]`, then
    `X(2^k w) = X(w)` projectively (`Cx.ellD2 k w = 2^k w`, `Cx.ellX2pow_eq`).
  * **`X(v₀) = 0`** (`Cx.ellX_v0`, `v₀ = (1+i)/2`), **`ε = X(½) = 1`** (`Cx.ellX_half`: `XN(½) = XD(½)`),
    and the **half-period law** `X(z)X(z+v₀) = −1` (`Cx.ellX_v0law`: `XN(z)XN(z+v₀) = −XD(z)XD(z+v₀)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllX

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## Ring identities (generated, `CE.eqv`) -/

theorem elx2_pzz (p z : Cx) :
    Eqv (p * (z + z)) ((p * z) + (p * z)) :=
  CE.eqv [p, z]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 1)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_pneg (p z : Cx) :
    Eqv (p * (-z)) (-(p * z)) :=
  CE.eqv [p, z]
    (e1 := .mul (.var 0) (.neg (.var 1)))
    (e2 := .neg (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_nn (T : Cx) :
    Eqv ((-T) * (-T)) (T * T) :=
  CE.eqv [T]
    (e1 := .mul (.neg (.var 0)) (.neg (.var 0)))
    (e2 := .mul (.var 0) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elx2_p1 (p z : Cx) :
    Eqv (p * (z + (ofR (R.ofQ 1)))) ((p * z) + p) :=
  CE.eqv [p, z]
    (e1 := .mul (.var 0) (.add (.var 1) (.const 1)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elx2_pI (p z : Cx) :
    Eqv (p * (z + cI)) ((p * z) + (cI * p)) :=
  CE.eqv [p, z]
    (e1 := .mul (.var 0) (.add (.var 1) .ci))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul .ci (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_MM (M T : Cx) :
    Eqv ((M * T) * (M * T)) ((M * M) * (T * T)) :=
  CE.eqv [M, T]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_MMn (M T : Cx) :
    Eqv ((-(M * T)) * (-(M * T))) ((M * M) * (T * T)) :=
  CE.eqv [M, T]
    (e1 := .mul (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_t1 (a b c d : Cx) :
    Eqv ((a * b) * (c * d)) ((a * c) * (b * d)) :=
  CE.eqv [a, b, c, d]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_t2 (a b W : Cx) :
    Eqv (a * (b * W)) ((a * b) * W) :=
  CE.eqv [a, b, W]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem elx2_s (m n W : Cx) :
    Eqv (n * (m * W)) ((m * n) * W) :=
  CE.eqv [m, n, W]
    (e1 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem elx2_as (z a b : Cx) :
    Eqv ((z + a) + b) (z + (a + b)) :=
  CE.eqv [z, a, b]
    (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_ci (z a : Cx) :
    Eqv (z + (cI * (a + (ofR (R.ofQ 1))))) ((z + (cI * a)) + cI) :=
  CE.eqv [z, a]
    (e1 := .add (.var 0) (.mul .ci (.add (.var 1) (.const 1))))
    (e2 := .add (.add (.var 0) (.mul .ci (.var 1))) .ci)
    (fun v => by cering) (fun v => by cering)

theorem elx2_lc (z a b : Cx) :
    Eqv (z + (a + (cI * b))) ((z + a) + (cI * b)) :=
  CE.eqv [z, a, b]
    (e1 := .add (.var 0) (.add (.var 1) (.mul .ci (.var 2))))
    (e2 := .add (.add (.var 0) (.var 1)) (.mul .ci (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_v0a (p h z : Cx) :
    Eqv (p * (z + ((ofR (R.ofQ (invSucc 1))) + (cI * (ofR (R.ofQ (invSucc 1))))))) ((((p * z) + (cI * h)) + h) + ((p + (-(h + h))) * ((ofR (R.ofQ (invSucc 1))) + (cI * (ofR (R.ofQ (invSucc 1))))))) :=
  CE.eqv [p, h, z]
    (e1 := .mul (.var 0) (.add (.var 2) (.add (.const (invSucc 1)) (.mul .ci (.const (invSucc 1))))))
    (e2 := .add (.add (.add (.mul (.var 0) (.var 2)) (.mul .ci (.var 1))) (.var 1)) (.mul (.add (.var 0) (.neg (.add (.var 1) (.var 1)))) (.add (.const (invSucc 1)) (.mul .ci (.const (invSucc 1))))))
    (fun v => by cering) (fun v => by cering)

theorem elx2_ha (p h : Cx) :
    Eqv (p * (ofR (R.ofQ (invSucc 1)))) (((ofR (R.ofQ 0)) + h) + ((p + (-(h + h))) * (ofR (R.ofQ (invSucc 1))))) :=
  CE.eqv [p, h]
    (e1 := .mul (.var 0) (.const (invSucc 1)))
    (e2 := .add (.add (.const 0) (.var 1)) (.mul (.add (.var 0) (.neg (.add (.var 1) (.var 1)))) (.const (invSucc 1))))
    (fun v => by cering) (fun v => by cering)

theorem elx2_hp1 (E T : Cx) :
    Eqv ((cI * (E * T)) * (cI * (E * T))) (-((E * E) * (T * T))) :=
  CE.eqv [E, T]
    (e1 := .mul (.mul .ci (.mul (.var 0) (.var 1))) (.mul .ci (.mul (.var 0) (.var 1))))
    (e2 := .neg (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
    (fun v => by cering) (fun v => by cering)

theorem elx2_hp3 (N D E : Cx) :
    Eqv (N * (-((E * E) * D))) (-(D * ((E * E) * N))) :=
  CE.eqv [N, D, E]
    (e1 := .mul (.var 0) (.neg (.mul (.mul (.var 2) (.var 2)) (.var 1))))
    (e2 := .neg (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem elx2_dd (a w : Cx) :
    Eqv ((a * w) + (a * w)) ((a + a) * w) :=
  CE.eqv [a, w]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.add (.var 0) (.var 0)) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem elx2_pv (p z v : Cx) :
    Eqv (p * (z + v)) ((p * z) + (p * v)) :=
  CE.eqv [p, z, v]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem elx2_one (w : Cx) :
    Eqv w ((ofR (R.ofQ 1)) * w) :=
  CE.eqv [w]
    (e1 := .var 0)
    (e2 := .mul (.const 1) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elx2_sw (a K b : Cx) :
    Eqv (a * (K * b)) (b * (K * a)) :=
  CE.eqv [a, K, b]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 2) (.mul (.var 1) (.var 0)))
    (fun v => by cering) (fun v => by cering)


local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)

/-! ## Numerator and denominator of `X` -/

/-- **Numerator of `X(z) = (θ₃/θ₁)²(πz)`**: `θ₃(πz)²`. -/
def ellXN (z : Cx) : Cx := ellTh3 (ofR R.pi * z) * ellTh3 (ofR R.pi * z)

/-- **Denominator of `X`**: `θ₁(πz)²`. -/
def ellXD (z : Cx) : Cx := ellTh1 (ofR R.pi * z) * ellTh1 (ofR R.pi * z)

theorem ellXN_congr {z z' : Cx} (h : Eqv z z') : Eqv (ellXN z) (ellXN z') :=
  mul_respects (ellTh3_congr (mul_respects (eqv_refl _) h)) (ellTh3_congr (mul_respects (eqv_refl _) h))

theorem ellXD_congr {z z' : Cx} (h : Eqv z z') : Eqv (ellXD z) (ellXD z') :=
  mul_respects (ellTh1_congr (mul_respects (eqv_refl _) h)) (ellTh1_congr (mul_respects (eqv_refl _) h))

/-- `G(N, D) = (N² + D²)²`. -/
def ellG (n d : Cx) : Cx := (n * n + d * d) * (n * n + d * d)

/-- `F(N, D) = 4ND(N² − D²)`. -/
def ellF (n d : Cx) : Cx := ofZ 4 * (n * d) * (n * n + -(d * d))

/-! ## Duplication -/

/-- **DUP, numerator**: `θ₃(0)⁶·XN(2z) = (XN(z)² + XD(z)²)²`. -/
theorem ellX_dupN (z : Cx) : Eqv (elK * ellXN (z + z)) (ellG (ellXN z) (ellXD z)) := by
  have h := elx2_pzz (ofR R.pi) z
  unfold ellXN ellXD ellG
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (ellTh3_congr h) (ellTh3_congr h))) (elx_dupN _)

/-- **DUP, denominator**: `θ₃(0)⁶·XD(2z) = 4XN(z)XD(z)(XN(z)² − XD(z)²)`. -/
theorem ellX_dupD (z : Cx) : Eqv (elK * ellXD (z + z)) (ellF (ellXN z) (ellXD z)) := by
  have h := elx2_pzz (ofR R.pi) z
  unfold ellXN ellXD ellF
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (ellTh1_congr h) (ellTh1_congr h))) (elx_dupD _)

/-- **DUP, multiplied form**: `XN(2z)·F(XN, XD) = XD(2z)·G(XN, XD)`, i.e. `X(2z)·4X(X²−1) = (X²+1)²`. -/
theorem ellX_dup (z : Cx) :
    Eqv (ellXN (z + z) * ellF (ellXN z) (ellXD z)) (ellXD (z + z) * ellG (ellXN z) (ellXD z)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ellX_dupD z)))
    (eqv_trans (elx2_sw _ _ _) (mul_respects (eqv_refl _) (ellX_dupN z)))

/-! ## Projective equality -/

/-- `(XN z, XD z) = μ·(XN w, XD w)` with `μ` invertible: `X(z) = X(w)` without division. -/
def ellXEq (z w : Cx) : Prop :=
  ∃ μ ν : Cx, Eqv (μ * ν) c1 ∧ Eqv (ellXN z) (μ * ellXN w) ∧ Eqv (ellXD z) (μ * ellXD w)

theorem ellXEq_refl (z : Cx) : ellXEq z z :=
  ⟨c1, c1, one_mul_eqv _, eqv_symm (one_mul_eqv _), eqv_symm (one_mul_eqv _)⟩

theorem ellXEq_symm {z w : Cx} (h : ellXEq z w) : ellXEq w z := by
  obtain ⟨μ, ν, hμ, hN, hD⟩ := h
  refine ⟨ν, μ, eqv_trans (mul_comm _ _) hμ, ?_, ?_⟩
  · exact eqv_symm (eqv_trans (mul_respects (eqv_refl _) hN) (eqv_trans (elx2_s _ _ _)
      (eqv_trans (mul_respects hμ (eqv_refl _)) (one_mul_eqv _))))
  · exact eqv_symm (eqv_trans (mul_respects (eqv_refl _) hD) (eqv_trans (elx2_s _ _ _)
      (eqv_trans (mul_respects hμ (eqv_refl _)) (one_mul_eqv _))))

theorem ellXEq_trans {z w u : Cx} (h1 : ellXEq z w) (h2 : ellXEq w u) : ellXEq z u := by
  obtain ⟨μ1, ν1, hμ1, hN1, hD1⟩ := h1
  obtain ⟨μ2, ν2, hμ2, hN2, hD2⟩ := h2
  refine ⟨μ1 * μ2, ν1 * ν2, ?_, ?_, ?_⟩
  · exact eqv_trans (elx2_t1 _ _ _ _) (eqv_trans (mul_respects hμ1 hμ2) (one_mul_eqv _))
  · exact eqv_trans hN1 (eqv_trans (mul_respects (eqv_refl _) hN2) (elx2_t2 _ _ _))
  · exact eqv_trans hD1 (eqv_trans (mul_respects (eqv_refl _) hD2) (elx2_t2 _ _ _))

theorem ellXEq_of_eqv {z z' : Cx} (h : Eqv z z') : ellXEq z z' :=
  ⟨c1, c1, one_mul_eqv _, eqv_trans (ellXN_congr h) (eqv_symm (one_mul_eqv _)),
    eqv_trans (ellXD_congr h) (eqv_symm (one_mul_eqv _))⟩

/-! ## Evenness and periodicity -/

/-- **`X` is even.** -/
theorem ellXEq_neg (z : Cx) : ellXEq (-z) z := by
  have h := elx2_pneg (ofR R.pi) z
  refine ⟨c1, c1, one_mul_eqv _, ?_, ?_⟩
  · unfold ellXN
    exact eqv_trans (mul_respects (eqv_trans (ellTh3_congr h) (ellTh3_neg _))
      (eqv_trans (ellTh3_congr h) (ellTh3_neg _))) (eqv_symm (one_mul_eqv _))
  · unfold ellXD
    exact eqv_trans (mul_respects (eqv_trans (ellTh1_congr h) (ellTh1_neg _))
      (eqv_trans (ellTh1_congr h) (ellTh1_neg _))) (eqv_trans (elx2_nn _) (eqv_symm (one_mul_eqv _)))

/-- **`X(z + 1) = X(z)`.** -/
theorem ellXEq_add1 (z : Cx) : ellXEq (z + c1) z := by
  have h := elx2_p1 (ofR R.pi) z
  refine ⟨c1, c1, one_mul_eqv _, ?_, ?_⟩
  · unfold ellXN
    exact eqv_trans (mul_respects (eqv_trans (ellTh3_congr h) (ellTh3_pR _))
      (eqv_trans (ellTh3_congr h) (ellTh3_pR _))) (eqv_symm (one_mul_eqv _))
  · unfold ellXD
    exact eqv_trans (mul_respects (eqv_trans (ellTh1_congr h) (ellTh1_pR _))
      (eqv_trans (ellTh1_congr h) (ellTh1_pR _))) (eqv_trans (elx2_nn _) (eqv_symm (one_mul_eqv _)))

/-- The `τ`-multiplier `M(x) = q^{−1}e^{−2ix}` and its inverse. -/
abbrev elxM (x : Cx) : Cx := gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x
abbrev elxM' (x : Cx) : Cx := gq (R.ofQ (invSucc 3)) 4 * ellPh 2 x

theorem elxM_inv (x : Cx) : Eqv (elxM x * elxM' x) c1 := by
  refine eqv_trans (elx2_t1 _ _ _ _) ?_
  have hg : Eqv (gq (R.ofQ (invSucc 3)) (-4) * gq (R.ofQ (invSucc 3)) 4) c1 :=
    eqv_trans (gq_mul _ _ _) (eqv_trans (gq_congr _ (by decide)) (gq_zero _))
  have hp : Eqv (ellPh (-2) x * ellPh 2 x) c1 :=
    eqv_trans (eqv_symm (ellPh_addI _ _ _)) (eqv_trans (ellPh_idx x (by decide)) (eqv_trans (ellPh0 x) ofZ_one))
  exact eqv_trans (mul_respects hg hp) (one_mul_eqv _)

/-- **`X(z + i) = X(z)`** (both `θ₃²` and `θ₁²` pick up `M(πz)²`). -/
theorem ellXEq_addI (z : Cx) : ellXEq (z + cI) z := by
  have h := elx2_pI (ofR R.pi) z
  refine ⟨elxM (ofR R.pi * z) * elxM (ofR R.pi * z), elxM' (ofR R.pi * z) * elxM' (ofR R.pi * z), ?_, ?_, ?_⟩
  · exact eqv_trans (elx2_t1 _ _ _ _) (eqv_trans (mul_respects (elxM_inv _) (elxM_inv _)) (one_mul_eqv _))
  · unfold ellXN
    exact eqv_trans (mul_respects (eqv_trans (ellTh3_congr h) (ellTh3_pI _))
      (eqv_trans (ellTh3_congr h) (ellTh3_pI _))) (elx2_MM _ _)
  · unfold ellXD
    exact eqv_trans (mul_respects (eqv_trans (ellTh1_congr h) (ellTh1_pI _))
      (eqv_trans (ellTh1_congr h) (ellTh1_pI _))) (elx2_MMn _ _)

theorem elx2_ofZ_idx {a b : Int} (h : a = b) : Eqv (ofZ a) (ofZ b) := by rw [h]; exact eqv_refl _

theorem elx2_i1 (i : Int) : -i - 1 + 1 = -i := by omega

/-- `X(z + m) = X(z)`. -/
theorem ellXEq_addZ (z : Cx) (m : Int) : ellXEq (z + ofZ m) z := by
  induction m using Int.induction_on with
  | zero => exact ellXEq_of_eqv (eqv_trans (add_respects (eqv_refl _) (show Eqv (ofZ 0) c0 from eqv_refl _))
      (eqv_symm (add_zero' z)))
  | succ i ih =>
    have e : Eqv (z + ofZ ((i : Int) + 1)) ((z + ofZ (i : Int)) + c1) :=
      eqv_trans (add_respects (eqv_refl _) (eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (eqv_refl _) ofZ_one)))
        (eqv_symm (elx2_as _ _ _))
    exact ellXEq_trans (ellXEq_of_eqv e) (ellXEq_trans (ellXEq_add1 _) ih)
  | pred i ih =>
    have e : Eqv ((z + ofZ (-(i : Int) - 1)) + c1) (z + ofZ (-(i : Int))) :=
      eqv_trans (elx2_as _ _ _) (add_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _)
        (eqv_symm ofZ_one)) (eqv_trans (ofZ_add _ _) (elx2_ofZ_idx (elx2_i1 _)))))
    exact ellXEq_trans (ellXEq_symm (ellXEq_add1 _)) (ellXEq_trans (ellXEq_of_eqv e) ih)

/-- `X(z + ni) = X(z)`. -/
theorem ellXEq_addZI (z : Cx) (n : Int) : ellXEq (z + cI * ofZ n) z := by
  induction n using Int.induction_on with
  | zero => exact ellXEq_of_eqv (eqv_trans (add_respects (eqv_refl _)
      (eqv_trans (mul_respects (eqv_refl _) (show Eqv (ofZ 0) c0 from eqv_refl _)) (eqv_trans (mul_comm _ _) (zero_mul_eqv _))))
      (eqv_symm (add_zero' z)))
  | succ i ih =>
    have e : Eqv (z + cI * ofZ ((i : Int) + 1)) ((z + cI * ofZ (i : Int)) + cI) :=
      eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (eqv_refl _) ofZ_one)))) (elx2_ci _ _)
    exact ellXEq_trans (ellXEq_of_eqv e) (ellXEq_trans (ellXEq_addI _) ih)
  | pred i ih =>
    have e : Eqv ((z + cI * ofZ (-(i : Int) - 1)) + cI) (z + cI * ofZ (-(i : Int))) :=
      eqv_trans (eqv_symm (elx2_ci _ _)) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eqv_trans (add_respects (eqv_refl _) (eqv_symm ofZ_one)) (eqv_trans (ofZ_add _ _) (elx2_ofZ_idx (elx2_i1 _))))))
    exact ellXEq_trans (ellXEq_symm (ellXEq_addI _)) (ellXEq_trans (ellXEq_of_eqv e) ih)

/-- **`L`-periodicity**: `X(z + m + ni) = X(z)`. -/
theorem ellXEq_lat (z : Cx) (m n : Int) : ellXEq (z + (ofZ m + cI * ofZ n)) z :=
  ellXEq_trans (ellXEq_of_eqv (elx2_lc _ _ _)) (ellXEq_trans (ellXEq_addZI _ n) (ellXEq_addZ z m))

/-! ## Orbit closure -/

/-- `2^k w` (iterated doubling `w ↦ w + w`). -/
def ellD2 : Nat → Cx → Cx
  | 0, w => w
  | j + 1, w => ellD2 j w + ellD2 j w

theorem ellX2pow_eq (k : Nat) (w : Cx) : Eqv (ellD2 k w) (ofZ (2 ^ k) * w) := by
  induction k with
  | zero => exact eqv_trans (elx2_one w) (mul_respects (eqv_symm ofZ_one) (eqv_refl _))
  | succ j ih =>
    change Eqv (ellD2 j w + ellD2 j w) _
    refine eqv_trans (add_respects ih ih) (eqv_trans (elx2_dd _ _) (mul_respects ?_ (eqv_refl _)))
    exact eqv_trans (ofZ_add _ _) (elx2_ofZ_idx (by rw [pow_succ]; ring))

/-- **Orbit closure, `2^k w = w + γ`.** -/
theorem ellX_close_pos {k : Nat} {w : Cx} {m n : Int} (hw : Eqv (ellD2 k w) (w + (ofZ m + cI * ofZ n))) :
    ellXEq (ellD2 k w) w :=
  ellXEq_trans (ellXEq_of_eqv hw) (ellXEq_lat w m n)

/-- **Orbit closure, `2^k w = −w + γ`.** -/
theorem ellX_close_neg {k : Nat} {w : Cx} {m n : Int} (hw : Eqv (ellD2 k w) (-w + (ofZ m + cI * ofZ n))) :
    ellXEq (ellD2 k w) w :=
  ellXEq_trans (ellXEq_of_eqv hw) (ellXEq_trans (ellXEq_lat (-w) m n) (ellXEq_neg w))

/-! ## Special values -/

/-- `v₀ = (1+i)/2`. -/
def ellV0 : Cx := ofR (R.ofQ (invSucc 1)) + cI * ofR (R.ofQ (invSucc 1))

/-- `½`. -/
def ellHalf : Cx := ofR (R.ofQ (invSucc 1))

theorem elx2_pi : Eqv (ofR R.pi) (ofR R.piHalf + ofR R.piHalf) := ofR_add R.piHalf R.piHalf

theorem elx2_pi0 : Eqv (ofR R.pi + -(ofR R.piHalf + ofR R.piHalf)) c0 :=
  eqv_trans (add_respects elx2_pi (eqv_refl _)) (elx_sub0 _)

/-- `π(z + v₀) = (πz + iπ/2) + π/2`. -/
theorem elx2_pv0 (z : Cx) : Eqv (ofR R.pi * (z + ellV0)) ((ofR R.pi * z + ellHI) + ellHR) := by
  unfold ellV0
  exact eqv_trans (elx2_v0a _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects elx2_pi0
    (eqv_refl _)) (zero_mul_eqv _))) (eqv_symm (add_zero' _)))

/-- `π·½ = 0 + π/2`. -/
theorem elx2_phalf : Eqv (ofR R.pi * ellHalf) (c0 + ellHR) := by
  unfold ellHalf
  exact eqv_trans (elx2_ha _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects elx2_pi0
    (eqv_refl _)) (zero_mul_eqv _))) (eqv_symm (add_zero' _)))

/-- **`X(v₀) = 0`**: `θ₃(π(1+i)/2) = 0`. -/
theorem ellX_v0 : Eqv (ellXN ellV0) c0 := by
  have h : Eqv (ofR R.pi * ellV0) ((c0 + ellHI) + ellHR) :=
    eqv_trans (mul_respects (eqv_refl _) (zero_add' ellV0 |> eqv_symm)) (eqv_trans (elx2_pv0 c0)
      (add_respects (add_respects (eqv_trans (mul_comm _ _) (zero_mul_eqv _)) (eqv_refl _)) (eqv_refl _)))
  unfold ellXN
  exact eqv_trans (mul_respects (eqv_trans (ellTh3_congr h) ellTh3_hRI_zero) (eqv_trans (ellTh3_congr h)
    ellTh3_hRI_zero)) (zero_mul_eqv _)

/-- **`ε = X(½) = 1`**: `XN(½) = XD(½)` (`θ₄(0)² = θ₂(0)²`). -/
theorem ellX_half : Eqv (ellXN ellHalf) (ellXD ellHalf) := by
  have h := elx2_phalf
  unfold ellXN ellXD
  refine eqv_trans (mul_respects (eqv_trans (ellTh3_congr h) (ellTh3_hR _)) (eqv_trans (ellTh3_congr h) (ellTh3_hR _)))
    (eqv_trans (mul_respects (eqv_symm ell_eps) (eqv_symm ell_eps)) ?_)
  exact eqv_symm (mul_respects (eqv_trans (ellTh1_congr h) (ellTh1_hR _)) (eqv_trans (ellTh1_congr h) (ellTh1_hR _)))

/-- `XN(z + v₀) = −E²·XD(z)` and `XD(z + v₀) = E²·XN(z)`, `E = q^{−1/4}e^{−iπz}`. -/
theorem ellX_v0N (z : Cx) : Eqv (ellXN (z + ellV0))
    (-((ellE (ofR R.pi * z) * ellE (ofR R.pi * z)) * ellXD z)) := by
  have h := elx2_pv0 z
  unfold ellXN ellXD
  exact eqv_trans (mul_respects (eqv_trans (ellTh3_congr h) (ellTh3_hRI _))
    (eqv_trans (ellTh3_congr h) (ellTh3_hRI _))) (elx2_hp1 _ _)

theorem ellX_v0D (z : Cx) : Eqv (ellXD (z + ellV0))
    ((ellE (ofR R.pi * z) * ellE (ofR R.pi * z)) * ellXN z) := by
  have h := elx2_pv0 z
  unfold ellXN ellXD
  exact eqv_trans (mul_respects (eqv_trans (ellTh1_congr h) (eqv_trans (ellTh1_hR _) (ellTh2_hI _)))
    (eqv_trans (ellTh1_congr h) (eqv_trans (ellTh1_hR _) (ellTh2_hI _)))) (elx2_MM _ _)

/-- **Half-period law** `X(z)·X(z+v₀) = −1`: `XN(z)XN(z+v₀) = −XD(z)XD(z+v₀)`. -/
theorem ellX_v0law (z : Cx) : Eqv (ellXN z * ellXN (z + ellV0)) (-(ellXD z * ellXD (z + ellV0))) :=
  eqv_trans (mul_respects (eqv_refl _) (ellX_v0N z)) (eqv_trans (elx2_hp3 _ _ _)
    (neg_respects (mul_respects (eqv_refl _) (eqv_symm (ellX_v0D z)))))

end Cx

end TDLean.Constructive
