/-
  TDLean.Millennium.BSDCubeApFast3 -- **second-order telescoping for the `Λ'` tables** of `x³ + y³ = p`,
  `p ≡ 4, 7, 8 (mod 9)` (choice-free).

  The certificate `LamPED_one_geE` (`BSDCubeDer2`) bounds every head term through rational tables
  `Uₘ ≥ Tₘ(ε)`, `Lₘ ≤ Tₘ(−ε)` of the ray integrals `Tₘ(x) = ∫_0^∞ e^{xu − λₘeᵘ} du`, telescoped along the grid
  `λₘ = (m+1)/X` with the **first-order** bounds `e^{−a} − e^{−b} ≤ (b − a)e^{−a}` and `≥ (b − a)e^{−b}`
  (`telUE`, `telLE`). At small `m` that loses `Σ_{j ≥ m} (1/j − log(1 + 1/j)) ≈ 0.58` (`U`) and `≈ 0.42` (`L`),
  so the bound loses `≈ 0.74·X` in all, and the certificate fails when `L'(1) ≲ 1.5`
  (`docs/bsd_cube_frontier_model.md` §2.3: `p = 1129, 1489`). Here the same tables with **second-order** steps:

  * **`tel_pt2`** (midpoint and AM-GM, `2e^{−(a+b)/2} ≤ e^{−a} + e^{−b}`):
    `e^{−a} − e^{−b} ≤ (b − a)(¾e^{−a} + ¼e^{−b})` for `a ≤ b`;
  * **`tel_ptL2`** (`e^{d} ≥ (1 + d/2)²`): `e^{−a} − e^{−b} ≥ e^{−b}((b − a) + ¼(b − a)²)`;
  * integrated (`telG2`, `telGL2`) and on the grid (`telUE2`, `telLE2`):
    `Tₘ(x) ≤ Tₘ₊₁(x) + ¾(e^{−λₘ} + xTₘ(x))/(m+1) + ¼(e^{−λₘ₊₁} + xTₘ₊₁(x))/(m+2)` and
    `Tₘ(x) ≥ Tₘ₊₁(x) + Y/(m+2) + ¼((λₘ₊₁ − λₘ)e^{−λₘ₊₁} + (x+1)Y/(m+2))/(m+2)`, `Y = e^{−λₘ₊₁} + xTₘ₊₁(x)`;
  * **`TabsE2`** (the local checks with these steps) and **`chainUE2`**, **`chainLE2`**: `Tₘ(ε) ≤ Uₘ`,
    `Tₘ(−ε) ≥ Lₘ`;
  * **`LamPED_one_geE2`**: `LamPED_one_geE` with `TabsE2` in place of `TabsE` (through `TabsR`, the table
    bounds themselves, and copies `termTbR`, `head_sumR`, `tail_sumR` of the head and tail sums);
  * `PU2`, `PL2`, `chkU2`, `chkL2` (`chkU2_ok`, `chkL2_ok`): the checks in one pass with running powers, as
    `chkU`/`chkL` of `BSDCubeDerM`;
  * **`cube_der_apartCF2`**, **`cube_der_apartKF2`**: `cube_der_apartCF`/`KF` of `BSDCubeApFast` with `TabsE2`.

  The loss drops from `≈ 0.74·X` to `≈ 0.4·X` (measured on the integer design, head `4√N`, `k = 10⁶`):
  `Cc/I'(1)` at `p = 1129`: `−0.014 → +0.38`; at `p = 1489`: `−0.160 → +0.27`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeApFast

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. Pointwise second-order bounds -/

/-- **AM-GM for `e^{−x}`**: `2e^{−(A+B)/2} ≤ e^{−A} + e^{−B}`. -/
theorem amgm_exp2 (A B : R) :
    R.Le (R.exp (-(R.ofQ (invSucc 1) * (A + B))) + R.exp (-(R.ofQ (invSucc 1) * (A + B))))
      (R.exp (-A) + R.exp (-B)) := by
  have eA : R.Eqv (R.exp (-A)) (R.exp (-(R.ofQ (invSucc 1) * A)) * R.exp (-(R.ofQ (invSucc 1) * A))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [A] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0))))
      fun v => by qrc)) (R.exp_add _ _)
  have eB : R.Eqv (R.exp (-B)) (R.exp (-(R.ofQ (invSucc 1) * B)) * R.exp (-(R.ofQ (invSucc 1) * B))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [B] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0))))
      fun v => by qrc)) (R.exp_add _ _)
  have eC : R.Eqv (R.exp (-(R.ofQ (invSucc 1) * (A + B))))
      (R.exp (-(R.ofQ (invSucc 1) * A)) * R.exp (-(R.ofQ (invSucc 1) * B))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [A, B] (e1 := .neg (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))
      (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
      fun v => by qrc)) (R.exp_add _ _)
  generalize R.exp (-(R.ofQ (invSucc 1) * A)) = u at eA eC
  generalize R.exp (-(R.ofQ (invSucc 1) * B)) = w at eB eC
  have hs := R.add_le_add (R.mul_self_nonneg (u + -w)) (R.le_refl (u * w + u * w))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects eC eC) (RE.eqv [u, w]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .add (.const 0) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) fun v => by qrc)))
    (R.le_trans hs (R.le_of_eqv ?_))
  exact R.eqv_trans (RE.eqv [u, w]
    (e1 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))
      (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qrc)
    (R.add_respects (R.eqv_symm eA) (R.eqv_symm eB))

theorem subR_nonneg2 {A B : R} (h : R.Le A B) : R.Le (R.ofQ 0) (B + -A) :=
  R.le_trans (R.le_of_eqv (RE.eqv [A] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

/-- **`P e^{−A} − P e^{−B} ≤ P e^{−A}·¾(B − A) + P e^{−B}·¼(B − A)`** for `A ≤ B`, `P ≥ 0`. -/
theorem tel_pt2 {P A B : R} (hP : R.Le (R.ofQ 0) P) (hAB : R.Le A B) :
    R.Le (P * R.exp (-A) + -(P * R.exp (-B)))
      (P * R.exp (-A) * (R.ofQ (mq 3 * invSucc 3) * (B + -A)) + P * R.exp (-B) * (R.ofQ (invSucc 3) * (B + -A))) := by
  have h1 := tel_pt (A := A) (B := R.ofQ (invSucc 1) * (A + B)) hP
  have h2 := tel_pt (A := R.ofQ (invSucc 1) * (A + B)) (B := B) hP
  have hD := subR_nonneg2 hAB
  have hK : R.Le (R.ofQ 0) (P * (R.ofQ (invSucc 3) * (B + -A))) :=
    R.mul_nonneg hP (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) hD)
  have hm := R.mul_le_mul_left' hK (amgm_exp2 A B)
  generalize R.exp (-A) = a at h1 hm ⊢
  generalize R.exp (-B) = b at h2 hm ⊢
  generalize R.exp (-(R.ofQ (invSucc 1) * (A + B))) = c at h1 h2 hm
  have E1 : R.Eqv (P * a + -(P * b)) ((P * a + -(P * c)) + (P * c + -(P * b))) :=
    RE.eqv [P, a, b, c]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 3))))
        (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 0) (.var 2))))) fun v => by qrc
  have E2 : R.Eqv (P * a * (R.ofQ (invSucc 1) * (A + B) + -A) + P * c * (B + -(R.ofQ (invSucc 1) * (A + B))))
      (P * a * (R.ofQ (invSucc 1) * (B + -A)) + P * (R.ofQ (invSucc 3) * (B + -A)) * (c + c)) :=
    RE.eqv [P, a, c, A, B]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.const (invSucc 1)) (.add (.var 3) (.var 4)))
          (.neg (.var 3))))
        (.mul (.mul (.var 0) (.var 2)) (.add (.var 4) (.neg (.mul (.const (invSucc 1)) (.add (.var 3) (.var 4)))))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.add (.var 4) (.neg (.var 3)))))
        (.mul (.mul (.var 0) (.mul (.const (invSucc 3)) (.add (.var 4) (.neg (.var 3))))) (.add (.var 2) (.var 2))))
      fun v => by qrc
  have E3 : R.Eqv (P * a * (R.ofQ (invSucc 1) * (B + -A)) + P * (R.ofQ (invSucc 3) * (B + -A)) * (a + b))
      (P * a * (R.ofQ (mq 3 * invSucc 3) * (B + -A)) + P * b * (R.ofQ (invSucc 3) * (B + -A))) :=
    RE.eqv [P, a, b, A, B]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.add (.var 4) (.neg (.var 3)))))
        (.mul (.mul (.var 0) (.mul (.const (invSucc 3)) (.add (.var 4) (.neg (.var 3))))) (.add (.var 1) (.var 2))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 3 * invSucc 3)) (.add (.var 4) (.neg (.var 3)))))
        (.mul (.mul (.var 0) (.var 2)) (.mul (.const (invSucc 3)) (.add (.var 4) (.neg (.var 3))))))
      fun v => by qrc
  exact R.le_trans (R.le_of_eqv E1) (R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv E2)
    (R.le_trans (R.add_le_add (R.le_refl _) hm) (R.le_of_eqv E3))))

/-- **`P e^{−B}((B − A) + ¼(B − A)²) ≤ P e^{−A} − P e^{−B}`** for `A ≤ B`, `P ≥ 0`. -/
theorem tel_ptL2 {P A B : R} (hP : R.Le (R.ofQ 0) P) (hAB : R.Le A B) :
    R.Le (P * R.exp (-B) * (B + -A) + P * R.exp (-B) * (R.ofQ (invSucc 3) * ((B + -A) * (B + -A))))
      (P * R.exp (-A) + -(P * R.exp (-B))) := by
  have hD := subR_nonneg2 hAB
  have eA : R.Eqv (R.exp (-A)) (R.exp (-B) * (R.exp (R.ofQ (invSucc 1) * (B + -A)) *
      R.exp (R.ofQ (invSucc 1) * (B + -A)))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [A, B] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.var 1)) (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 0))))
        (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 0)))))) fun v => by qrc))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))
  have h1 := one_add_le_exp' (R.ofQ (invSucc 1) * (B + -A))
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc 1) * (B + -A)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add (R.ofQ_le (by decide)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) hD))
  have sq := rmul_le2 h1 h1 (R.exp_nonneg _) h0
  have hK : R.Le (R.ofQ 0) (P * R.exp (-B)) := R.mul_nonneg hP (R.exp_nonneg _)
  have hm := R.add_le_add (R.mul_le_mul_left' hK sq) (R.le_refl (-(P * R.exp (-B))))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hm (R.le_of_eqv ?_))
  · exact RE.eqv [P * R.exp (-B), A, B]
      (e1 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))
        (.mul (.var 0) (.mul (.const (invSucc 3)) (.mul (.add (.var 2) (.neg (.var 1))) (.add (.var 2) (.neg (.var 1)))))))
      (e2 := .add (.mul (.var 0) (.mul (.add (.const 1) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 1)))))
          (.add (.const 1) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 1)))))))
        (.neg (.var 0))) fun v => by qrc
  · refine R.add_respects ?_ (R.eqv_refl _)
    exact R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm eA))

/-- `e^{(x+2)t − Λeᵗ} = eˣᵗ e^{−Λeᵗ} eᵗ eᵗ`. -/
theorem exp_split2 (x : Q) (t Λ : R) :
    R.Eqv (R.exp (R.ofQ (x + 1 + 1) * t + -(Λ * R.exp t)))
      (R.exp (R.ofQ x * t) * R.exp (-(Λ * R.exp t)) * R.exp t * R.exp t) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [t, Λ * R.exp t]
    (e1 := .add (.mul (.const (x + 1 + 1)) (.var 0)) (.neg (.var 1)))
    (e2 := .add (.add (.add (.mul (.const x) (.var 0)) (.neg (.var 1))) (.var 0)) (.var 0)) fun v => by qrc)) ?_
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _))

/-! ## 2. Integrated -/

/-- **`T₁(x) − T₂(x) ≤ ¾(λ₂ − λ₁) T₁(x+1) + ¼(λ₂ − λ₁) T₂(x+1)`** for `λ₁ ≤ λ₂`. -/
theorem telG2 (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (h12 : R.Le (R.exp L1) (R.exp L2)) (x : Q) :
    R.Le ((TQ L1 hl1 x).re + -(TQ L2 hl2 x).re)
      (R.ofQ (mq 3 * invSucc 3) * ((R.exp L2 + -R.exp L1) * (TQ L1 hl1 (x + 1)).re) +
        R.ofQ (invSucc 3) * ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1)).re)) := by
  have hU1 := locuc_cmul (ofR (R.ofQ (mq 3 * invSucc 3) * (R.exp L2 + -R.exp L1)))
    (eE_locuc (vQ (x + 1)) (ofR (R.exp L1)))
  have hD1 := rdecay_cmul' (ofR (R.ofQ (mq 3 * invSucc 3) * (R.exp L2 + -R.exp L1)))
    (eE_rdecay (lam := ofR (R.exp L1)) (norm_le_cxM (vQ (x + 1))) hl1)
  have hU2 := locuc_cmul (ofR (R.ofQ (invSucc 3) * (R.exp L2 + -R.exp L1))) (eE_locuc (vQ (x + 1)) (ofR (R.exp L2)))
  have hD2 := rdecay_cmul' (ofR (R.ofQ (invSucc 3) * (R.exp L2 + -R.exp L1)))
    (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (x + 1))) hl2)
  have h := lin2 (locuc_add hU1 hU2) (rdecay_add hD1 hD2) L1 L2 hl1 hl2 x x (R.ofQ 1) (R.ofQ 1) fun u hu => by
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.add_respects
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L1) hu).1))
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L2) hu).1))))
    generalize R.abs u = t
    have hP := R.exp_nonneg (R.ofQ x * t)
    have hAB : R.Le (R.exp L1 * R.exp t) (R.exp L2 * R.exp t) := R.mul_le_mul_nonneg h12 (R.exp_nonneg t)
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_trans (one_mulR _) (exp_split x t _))
      (R.neg_respects (R.eqv_trans (one_mulR _) (exp_split x t _))))) ?_
    refine R.le_trans (tel_pt2 hP hAB) (R.le_of_eqv ?_)
    refine R.eqv_trans ?_ (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split1 x t _)))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (exp_split1 x t _))))
    exact RE.eqv [R.exp (R.ofQ x * t), R.exp (-(R.exp L1 * R.exp t)), R.exp (-(R.exp L2 * R.exp t)), R.exp t,
        R.exp L1, R.exp L2]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 3 * invSucc 3))
          (.add (.mul (.var 5) (.var 3)) (.neg (.mul (.var 4) (.var 3))))))
        (.mul (.mul (.var 0) (.var 2)) (.mul (.const (invSucc 3))
          (.add (.mul (.var 5) (.var 3)) (.neg (.mul (.var 4) (.var 3)))))))
      (e2 := .add (.mul (.mul (.const (mq 3 * invSucc 3)) (.add (.var 5) (.neg (.var 4))))
          (.mul (.mul (.var 0) (.var 1)) (.var 3)))
        (.mul (.mul (.const (invSucc 3)) (.add (.var 5) (.neg (.var 4)))) (.mul (.mul (.var 0) (.var 2)) (.var 3))))
      fun v => by qrc
  have e := (HInt_add hU1 hD1 hU2 hD2 (locuc_add hU1 hU2) (rdecay_add hD1 hD2)).1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h (R.le_of_eqv (R.eqv_trans e (R.eqv_trans
    (R.add_respects (HI_cmulQ _ L1 hl1 (x + 1)) (HI_cmulQ _ L2 hl2 (x + 1))) ?_))))
  · exact R.add_respects (R.eqv_symm (one_mulR _)) (R.neg_respects (R.eqv_symm (one_mulR _)))
  · exact RE.eqv [R.exp L1, R.exp L2, (TQ L1 hl1 (x + 1)).re, (TQ L2 hl2 (x + 1)).re]
      (e1 := .add (.mul (.mul (.const (mq 3 * invSucc 3)) (.add (.var 1) (.neg (.var 0)))) (.var 2))
        (.mul (.mul (.const (invSucc 3)) (.add (.var 1) (.neg (.var 0)))) (.var 3)))
      (e2 := .add (.mul (.const (mq 3 * invSucc 3)) (.mul (.add (.var 1) (.neg (.var 0))) (.var 2)))
        (.mul (.const (invSucc 3)) (.mul (.add (.var 1) (.neg (.var 0))) (.var 3)))) fun v => by qrc

/-- **`(λ₂ − λ₁) T₂(x+1) + ¼(λ₂ − λ₁)² T₂(x+2) ≤ T₁(x) − T₂(x)`** for `λ₁ ≤ λ₂`. -/
theorem telGL2 (L1 L2 : R) {K1 K2 : Nat} (hl1 : R.Le (R.ofQ (invSucc K1)) (R.exp L1))
    (hl2 : R.Le (R.ofQ (invSucc K2)) (R.exp L2)) (h12 : R.Le (R.exp L1) (R.exp L2)) (x : Q) :
    R.Le ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1)).re +
        R.ofQ (invSucc 3) * ((R.exp L2 + -R.exp L1) * ((R.exp L2 + -R.exp L1) * (TQ L2 hl2 (x + 1 + 1)).re)))
      ((TQ L1 hl1 x).re + -(TQ L2 hl2 x).re) := by
  have hU1 := locuc_cmul (ofR (R.exp L2 + -R.exp L1)) (eE_locuc (vQ (x + 1)) (ofR (R.exp L2)))
  have hD1 := rdecay_cmul' (ofR (R.exp L2 + -R.exp L1)) (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (x + 1))) hl2)
  have hU2 := locuc_cmul (ofR (R.ofQ (invSucc 3) * ((R.exp L2 + -R.exp L1) * (R.exp L2 + -R.exp L1))))
    (eE_locuc (vQ (x + 1 + 1)) (ofR (R.exp L2)))
  have hD2 := rdecay_cmul' (ofR (R.ofQ (invSucc 3) * ((R.exp L2 + -R.exp L1) * (R.exp L2 + -R.exp L1))))
    (eE_rdecay (lam := ofR (R.exp L2)) (norm_le_cxM (vQ (x + 1 + 1))) hl2)
  have h := lin2r (locuc_add hU1 hU2) (rdecay_add hD1 hD2) L1 L2 hl1 hl2 x x (R.ofQ 1) (R.ofQ 1) fun u hu => by
    refine R.le_of_eqv_of_le (R.add_respects
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1) (R.exp L2) hu).1))
      (R.eqv_trans (re_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) (eE_absQ (x + 1 + 1) (R.exp L2) hu).1))) ?_
    generalize R.abs u = t
    have hP := R.exp_nonneg (R.ofQ x * t)
    have hAB : R.Le (R.exp L1 * R.exp t) (R.exp L2 * R.exp t) := R.mul_le_mul_nonneg h12 (R.exp_nonneg t)
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (tel_ptL2 hP hAB) (R.le_of_eqv (R.add_respects
      (R.eqv_symm (R.eqv_trans (one_mulR _) (exp_split x t _)))
      (R.neg_respects (R.eqv_symm (R.eqv_trans (one_mulR _) (exp_split x t _)))))))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (exp_split1 x t _))
      (R.mul_respects (R.eqv_refl _) (exp_split2 x t _))) ?_
    exact RE.eqv [R.exp (R.ofQ x * t), R.exp (-(R.exp L2 * R.exp t)), R.exp t, R.exp L1, R.exp L2]
      (e1 := .add (.mul (.add (.var 4) (.neg (.var 3))) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
        (.mul (.mul (.const (invSucc 3)) (.mul (.add (.var 4) (.neg (.var 3))) (.add (.var 4) (.neg (.var 3)))))
          (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 2))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 3) (.var 2)))))
        (.mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 3))
          (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 3) (.var 2))))
            (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 3) (.var 2))))))))
      fun v => by qrc
  have e := (HInt_add hU1 hD1 hU2 hD2 (locuc_add hU1 hU2) (rdecay_add hD1 hD2)).1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans h (R.le_of_eqv ?_)))
  · refine R.eqv_trans ?_ (R.eqv_symm (R.add_respects (HI_cmulQ _ L2 hl2 (x + 1)) (HI_cmulQ _ L2 hl2 (x + 1 + 1))))
    exact RE.eqv [R.exp L1, R.exp L2, (TQ L2 hl2 (x + 1)).re, (TQ L2 hl2 (x + 1 + 1)).re]
      (e1 := .add (.mul (.add (.var 1) (.neg (.var 0))) (.var 2))
        (.mul (.const (invSucc 3)) (.mul (.add (.var 1) (.neg (.var 0))) (.mul (.add (.var 1) (.neg (.var 0))) (.var 3)))))
      (e2 := .add (.mul (.add (.var 1) (.neg (.var 0))) (.var 2))
        (.mul (.mul (.const (invSucc 3)) (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))))
          (.var 3))) fun v => by qrc
  · exact R.add_respects (one_mulR _) (R.neg_respects (one_mulR _))

/-! ## 3. The table conditions -/

/-- The upper step `m` of the tables: `U[m+1] + ¾(r^{m+1} + ε ιₘ⁺ r^{m+1})/(m+1) + ¼(r^{m+2} + ε ιₘ₊₁⁺ r^{m+2})/(m+2) ≤ U[m]`. -/
abbrev PU2 (g : GQ) (r : Q) (k : Nat) (U : List Q) (m : Nat) : Prop :=
  Q.Le (lgQ U (m + 1) + mq 3 * invSucc 3 * (invSucc m * (pwQ r (m + 1) + invSucc k * (UmE g m * pwQ r (m + 1)))) +
    invSucc 3 * (invSucc (m + 1) * (pwQ r (m + 2) + invSucc k * (UmE g (m + 1) * pwQ r (m + 2))))) (lgQ U m)

/-- The lower step `m` of the tables, with `Y = e₀^{m+2} − ε ιₘ₊₁⁺ r^{m+2}`:
  `L[m] ≤ L[m+1] + Y/(m+2) + ¼(q₀e₀^{m+2} + (1 − ε)Y/(m+2))/(m+2)`. -/
abbrev PL2 (g : GQ) (r e0 : Q) (k : Nat) (L : List Q) (m : Nat) : Prop :=
  Q.Le (lgQ L m) (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2)))) +
    invSucc 3 * (invSucc (m + 1) * (q0E g * pwQ e0 (m + 2) + (-invSucc k + 1) *
      (invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2))))))))

/-- **The tables' hypotheses with the second-order steps** (`TabsE` with `PU2`, `PL2`). -/
structure TabsE2 (g : GQ) (r e0 : Q) (k : Nat) (U L : List Q) (M : Nat) : Prop where
  hU : ∀ m, m < M → PU2 g r k U m
  hUe : Q.Le (UmE g M * pwQ r (M + 1)) (lgQ U M)
  hL : ∀ m, m < M → PL2 g r e0 k L m
  hLe : Q.Le (lgQ L M) 0

theorem negeps1_nonneg (k : Nat) : Q.Le 0 (-invSucc k + 1) := by
  unfold Q.Le invSucc
  simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; omega

section Grid2

variable (sc : ScaleE) (g : GQ) (hg : g.Ok sc)
include hg

/-! ## 4. On the grid -/

/-- `λₘ ≤ λₘ₊₁`. -/
theorem lam_monoE (m : Nat) : R.Le (R.exp (LbPE sc m)) (R.exp (LbPE sc (m + 1))) := by
  have e := lam_stepE sc g hg m
  have h0 : R.Le (R.ofQ 0) (R.exp (LbPE sc m) * R.ofQ (invSucc m)) :=
    R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (LbPE sc m)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans h0 (R.le_of_eqv (R.eqv_symm e))))
      (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (LbPE sc m), R.exp (LbPE sc (m + 1))] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) fun v => by qrc

/-- `(λₘ₊₁ − λₘ) Tₘ(x+1) = (e^{−λₘ} + x Tₘ(x))/(m+1)`. -/
theorem stepUE_eqv (m : Nat) (x : Q) :
    R.Eqv ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * (TQ (LbPE sc m) (hlamE sc g hg m) (x + 1)).re)
      (R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) + R.ofQ x * (TQ (LbPE sc m) (hlamE sc g hg m) x).re)) := by
  have hr := TQ_rec (LbPE sc m) (hlamE sc g hg m) (x + 1)
  have ex := TQ_congr (LbPE sc m) (hlamE sc g hg m) (x := x + 1 + -1) (y := x) (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring)
  refine R.eqv_trans (R.mul_respects (lam_stepE sc g hg m) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [R.exp (LbPE sc m), (TQ (LbPE sc m) (hlamE sc g hg m) (x + 1)).re]
    (e1 := .mul (.mul (.var 0) (.const (invSucc m))) (.var 1))
    (e2 := .mul (.const (invSucc m)) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
  refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
  refine R.mul_respects (R.ofQ_eqv ?_) ex
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; ring

/-- `(λₘ₊₁ − λₘ) Tₘ₊₁(x+1) = (e^{−λₘ₊₁} + x Tₘ₊₁(x))/(m+2)`. -/
theorem stepLE_eqv (m : Nat) (x : Q) :
    R.Eqv ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)).re)
      (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) +
        R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re)) := by
  have hr := TQ_rec (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)
  have ex := TQ_congr (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x := x + 1 + -1) (y := x) (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring)
  refine R.eqv_trans (R.mul_respects (lam_stepLE sc g hg m) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [R.exp (LbPE sc (m + 1)), (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)).re]
    (e1 := .mul (.mul (.var 0) (.const (invSucc (m + 1)))) (.var 1))
    (e2 := .mul (.const (invSucc (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
  refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
  refine R.mul_respects (R.ofQ_eqv ?_) ex
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; ring

/-- **`Tₘ(x) ≤ Tₘ₊₁(x) + ¾(e^{−λₘ} + x Tₘ(x))/(m+1) + ¼(e^{−λₘ₊₁} + x Tₘ₊₁(x))/(m+2)`.** -/
theorem telUE2 (m : Nat) (x : Q) :
    R.Le (TQ (LbPE sc m) (hlamE sc g hg m) x).re ((TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re +
      R.ofQ (mq 3 * invSucc 3) * (R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) +
        R.ofQ x * (TQ (LbPE sc m) (hlamE sc g hg m) x).re)) +
      R.ofQ (invSucc 3) * (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) +
        R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re))) := by
  have h := telG2 _ _ (hlamE sc g hg m) (hlamE sc g hg (m + 1)) (lam_monoE sc g hg m) x
  have e := R.add_respects (R.mul_respects (R.eqv_refl (R.ofQ (mq 3 * invSucc 3))) (stepUE_eqv sc g hg m x))
    (R.mul_respects (R.eqv_refl (R.ofQ (invSucc 3))) (stepLE_eqv sc g hg m x))
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) x).re = A at h e ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re = B at h e ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0)
    (.neg (.var 1)))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl B) (R.le_trans h (R.le_of_eqv e)))
      (R.le_of_eqv ?_))
  exact RE.eqv [B, R.ofQ (mq 3 * invSucc 3) * (R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) + R.ofQ x * A)),
      R.ofQ (invSucc 3) * (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * B))]
    (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by qrc

/-- **`Tₘ(x) ≥ Tₘ₊₁(x) + Y/(m+2) + ¼((λₘ₊₁ − λₘ)e^{−λₘ₊₁} + (x+1)Y/(m+2))/(m+2)`**,
  `Y = e^{−λₘ₊₁} + x Tₘ₊₁(x)`. -/
theorem telLE2 (m : Nat) (x : Q) :
    R.Le ((TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re +
        R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re) +
        R.ofQ (invSucc 3) * (R.ofQ (invSucc (m + 1)) * ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) *
          R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ (x + 1) * (R.ofQ (invSucc (m + 1)) *
            (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re)))))
      (TQ (LbPE sc m) (hlamE sc g hg m) x).re := by
  have h := telGL2 _ _ (hlamE sc g hg m) (hlamE sc g hg (m + 1)) (lam_monoE sc g hg m) x
  have ea := stepLE_eqv sc g hg m x
  have eb := stepLE_eqv sc g hg m (x + 1)
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) x).re = Tm at h ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re = T at h ea ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)).re = P1 at h ea eb ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1 + 1)).re = P2 at h eb ⊢
  generalize R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m) = D at h ea eb ⊢
  generalize R.exp (-R.exp (LbPE sc (m + 1))) = E at ea eb ⊢
  have e1 : R.Eqv (T + R.ofQ (invSucc (m + 1)) * (E + R.ofQ x * T) + R.ofQ (invSucc 3) * (R.ofQ (invSucc (m + 1)) *
      (D * E + R.ofQ (x + 1) * (R.ofQ (invSucc (m + 1)) * (E + R.ofQ x * T)))))
      (T + D * P1 + R.ofQ (invSucc 3) * (R.ofQ (invSucc (m + 1)) * (D * E + R.ofQ (x + 1) * (D * P1)))) :=
    R.add_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm ea)) (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm ea)))))
  have e2 : R.Eqv (T + D * P1 + R.ofQ (invSucc 3) * (R.ofQ (invSucc (m + 1)) * (D * E + R.ofQ (x + 1) * (D * P1))))
      (T + (D * P1 + R.ofQ (invSucc 3) * (D * (R.ofQ (invSucc (m + 1)) * (E + R.ofQ (x + 1) * P1))))) :=
    RE.eqv [T, D, P1, E]
      (e1 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.const (invSucc 3)) (.mul (.const (invSucc (m + 1)))
        (.add (.mul (.var 1) (.var 3)) (.mul (.const (x + 1)) (.mul (.var 1) (.var 2)))))))
      (e2 := .add (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.const (invSucc 3)) (.mul (.var 1)
        (.mul (.const (invSucc (m + 1))) (.add (.var 3) (.mul (.const (x + 1)) (.var 2))))))))
      fun v => by qrc
  have e3 : R.Eqv (T + (D * P1 + R.ofQ (invSucc 3) * (D * (R.ofQ (invSucc (m + 1)) * (E + R.ofQ (x + 1) * P1)))))
      (T + (D * P1 + R.ofQ (invSucc 3) * (D * (D * P2)))) :=
    R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm eb))))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans e1 (R.eqv_trans e2 e3))) (R.le_trans (R.add_le_add (R.le_refl T) h)
    (R.le_of_eqv ?_))
  exact RE.eqv [T, Tm] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qrc

/-- `q₀ ≤ λₘ₊₁ − λₘ`. -/
theorem q0_le_stepE (m : Nat) : R.Le (R.ofQ (q0E g)) (R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (q0E g))
    (e2 := .mul (.mul (.const (mq (m + 1 + 1))) (.const (q0E g))) (.const (invSucc (m + 1)))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg (lam_geE sc g hg (m + 1)) (R.ofQ_le (invSucc_nonneg _)))
      (R.le_of_eqv (R.eqv_symm (lam_stepLE sc g hg m))))

/-! ## 5. The chains -/

/-- **The upper chain**: `Tₘ(ε) ≤ Uₘ` for `m ≤ M`. -/
theorem chainUE2 {r : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r) (k : Nat) (U : List Q) (M : Nat)
    (hc : ∀ m, m < M → PU2 g r k U m) (he : Q.Le (UmE g M * pwQ r (M + 1)) (lgQ U M)) :
    ∀ d, d ≤ M → R.Le (TQ (LbPE sc (M - d)) (hlamE sc g hg (M - d)) (invSucc k)).re (R.ofQ (lgQ U (M - d)))
  | 0, _ => R.le_trans (TQ_le_oneE sc g hg M hG hr (invSucc_le1 k)) (R.ofQ_le he)
  | d + 1, hd => by
    have ih := chainUE2 hG hr k U M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telUE2 sc g hg m (invSucc k)
    have h1 := TQ_le_oneE sc g hg m hG hr (invSucc_le1 k)
    have h1' := TQ_le_oneE sc g hg (m + 1) hG hr (invSucc_le1 k)
    have hE := epsUE sc g hg hG hr m
    have hE' := epsUE sc g hg hG hr (m + 1)
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc m) := invSucc_nonneg _
    have hm'' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    have h34 : Q.Le 0 (mq 3 * invSucc 3) := by decide
    have h14 : Q.Le 0 (invSucc 3) := invSucc_nonneg _
    refine R.le_trans ht (R.le_trans ?_ (R.ofQ_le (hc m (by omega))))
    refine R.le_trans (R.add_le_add (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le h34)
      (R.mul_le_mul_left' (R.ofQ_le hm') (R.add_le_add hE (R.mul_le_mul_left' (R.ofQ_le hk) h1)))))
      (R.mul_le_mul_left' (R.ofQ_le h14) (R.mul_le_mul_left' (R.ofQ_le hm'')
        (R.add_le_add hE' (R.mul_le_mul_left' (R.ofQ_le hk) h1'))))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.add (.const (lgQ U (m + 1))) (.mul (.const (mq 3 * invSucc 3))
        (.mul (.const (invSucc m)) (.add (.const (pwQ r (m + 1)))
          (.mul (.const (invSucc k)) (.const (UmE g m * pwQ r (m + 1))))))))
        (.mul (.const (invSucc 3)) (.mul (.const (invSucc (m + 1))) (.add (.const (pwQ r (m + 1 + 1)))
          (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * pwQ r (m + 1 + 1))))))))
      (e2 := .const (lgQ U (m + 1) + mq 3 * invSucc 3 * (invSucc m * (pwQ r (m + 1) + invSucc k *
        (UmE g m * pwQ r (m + 1)))) + invSucc 3 * (invSucc (m + 1) * (pwQ r (m + 2) + invSucc k *
          (UmE g (m + 1) * pwQ r (m + 2))))))
      fun _ => Q.eqv_refl _

/-- **The lower chain**: `Tₘ(−ε) ≥ Lₘ` for `m ≤ M`. -/
theorem chainLE2 {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) (k : Nat) (L : List Q) (M : Nat)
    (hc : ∀ m, m < M → PL2 g r e0 k L m) (he : Q.Le (lgQ L M) 0) :
    ∀ d, d ≤ M → R.Le (R.ofQ (lgQ L (M - d))) (TQ (LbPE sc (M - d)) (hlamE sc g hg (M - d)) (-invSucc k)).re
  | 0, _ => R.le_trans (R.ofQ_le he) (TQ_nonneg _ _ _)
  | d + 1, hd => by
    have ih := chainLE2 hG hr he0 he00 k L M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telLE2 sc g hg m (-invSucc k)
    have h1 := TQ_le_oneE sc g hg (m + 1) hG hr (ninvSucc_le1 k)
    have hE := epsLgE sc g hg he0 he00 (m + 1)
    have hq := q0_le_stepE sc g hg m
    have hq0 : Q.Le 0 (q0E g) := Q.mul_nonneg (by unfold blo17; decide) hg.fL0
    have hδE := rmul_le2 hq hE (R.le_trans (R.ofQ_le hq0) hq) (R.ofQ_le (pwQ_nonneg he00 (m + 1 + 1)))
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    have h14 : Q.Le 0 (invSucc 3) := invSucc_nonneg _
    have hx1 := negeps1_nonneg k
    refine R.le_trans (R.ofQ_le (hc m (by omega))) (R.le_trans ?_ ht)
    generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (-invSucc k)).re = B at ih h1 ⊢
    have h2 : R.Le (R.ofQ (pwQ e0 (m + 1 + 1)) + -(R.ofQ (invSucc k) * R.ofQ (UmE g (m + 1) * pwQ r (m + 1 + 1))))
        (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ (-invSucc k) * B) :=
      R.le_trans (R.add_le_add hE (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk) h1))) (R.le_of_eqv
        (RE.eqv [R.exp (-R.exp (LbPE sc (m + 1))), B] (e1 := .add (.var 0) (.neg (.mul (.const (invSucc k))
          (.var 1)))) (e2 := .add (.var 0) (.mul (.const (-invSucc k)) (.var 1))) fun v => by qrc))
    have hA := R.mul_le_mul_left' (R.ofQ_le hm') h2
    have hC := R.mul_le_mul_left' (R.ofQ_le h14) (R.mul_le_mul_left' (R.ofQ_le hm')
      (R.add_le_add hδE (R.mul_le_mul_left' (R.ofQ_le hx1) hA)))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add ih hA) hC)
    exact RE.eqv [] (e1 := .const (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k *
        (UmE g (m + 1) * pwQ r (m + 2)))) + invSucc 3 * (invSucc (m + 1) * (q0E g * pwQ e0 (m + 2) +
          (-invSucc k + 1) * (invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2)))))))))
      (e2 := .add (.add (.const (lgQ L (m + 1))) (.mul (.const (invSucc (m + 1))) (.add (.const (pwQ e0 (m + 1 + 1)))
          (.neg (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * pwQ r (m + 1 + 1))))))))
        (.mul (.const (invSucc 3)) (.mul (.const (invSucc (m + 1))) (.add (.mul (.const (q0E g))
          (.const (pwQ e0 (m + 1 + 1)))) (.mul (.const (-invSucc k + 1)) (.mul (.const (invSucc (m + 1)))
            (.add (.const (pwQ e0 (m + 1 + 1)))
              (.neg (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * pwQ r (m + 1 + 1))))))))))))
      fun _ => Q.eqv_refl _

/-! ## 6. The certificate from the table bounds -/

/-- The table bounds themselves: `Tₘ(ε) ≤ Uₘ` and `Lₘ ≤ Tₘ(−ε)` for `m ≤ M`. -/
def TabsR (k : Nat) (U L : List Q) (M : Nat) : Prop :=
  ∀ m, m ≤ M → R.Le (TQ (LbPE sc m) (hlamE sc g hg m) (invSucc k)).re (R.ofQ (lgQ U m)) ∧
    R.Le (R.ofQ (lgQ L m)) (TQ (LbPE sc m) (hlamE sc g hg m) (-invSucc k)).re

/-- **`TabsE2` gives the table bounds.** -/
theorem tabsR_of_E2 {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE2 g r e0 k U L M) : TabsR sc g hg k U L M := fun m hm => by
  have hU := chainUE2 sc g hg hG hr k U M ht.hU ht.hUe (M - m) (by omega)
  have hL := chainLE2 sc g hg hG hr he0 he00 k L M ht.hL ht.hLe (M - m) (by omega)
  rw [show M - (M - m) = m by omega] at hU hL
  exact ⟨hU, hL⟩

section Cert2

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

theorem termTbR {k : Nat} {U L : List Q} {M : Nat} (ht : TabsR sc g hg k U L M) (A : List Int) (m : Nat)
    (hmM : m ≤ M) (hd : A.getD m 0 ≤ c (m + 1)) :
    R.Le (R.ofQ (hdE g U L A m)) (termDPE sc c hc m).re := by
  have hTU := (ht m hmM).1
  have hTL := (ht m hmM).2
  unfold hdE
  by_cases hn : A.getD m 0 < 0
  · rw [if_pos hn]
    have h := termNegJE sc g hg c hc m (-(A.getD m 0)).toNat k (by omega)
    refine R.le_trans ?_ h
    have hb := rmul_le2 (iotaUE sc g hg m) hTU (R.ofQ_le (UmE_nonneg sc g hg m)) (TQ_nonneg _ _ _)
    refine R.le_trans (R.le_of_eqv ?_) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb))
    exact RE.eqv [] (e1 := .const (-(mq (-(A.getD m 0)).toNat * (UmE g m * lgQ U m))))
      (e2 := .neg (.mul (.const (mq (-(A.getD m 0)).toNat)) (.mul (.const (UmE g m)) (.const (lgQ U m)))))
      fun _ => Q.eqv_refl _
  · rw [if_neg hn]
    have h := termPosJE sc g hg c hc m (A.getD m 0).toNat k (by omega)
    refine R.le_trans ?_ h
    have hb := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (iLoE_nonneg sc g hg m)) hTL)
      (R.mul_le_mul_nonneg (iota_geE sc g hg m) (TQ_nonneg _ _ _))
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb)
    exact RE.eqv [] (e1 := .const (mq (A.getD m 0).toNat * (iLoE g m * lgQ L m)))
      (e2 := .mul (.const (mq (A.getD m 0).toNat)) (.mul (.const (iLoE g m)) (.const (lgQ L m))))
      fun _ => Q.eqv_refl _

theorem head_sumR {k : Nat} {U L : List Q} {M : Nat} (ht : TabsR sc g hg k U L M) (A : List Int) (N0 : Nat)
    (hNM : N0 ≤ M) (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) :
    ∀ N, N ≤ N0 → R.Le (R.ofQ (LwE g U L A N)) (dsum (termDPE sc c hc) N).re
  | 0, _ => termTbR sc g hg c hc ht A 0 (by omega) (hlow 0 (by omega))
  | N + 1, h => by
    have ih := head_sumR ht A N0 hNM hlow N (by omega)
    have hl := hlow (N + 1) (by omega)
    show R.Le (R.ofQ (if A.getD (N + 1) 0 = 0 then LwE g U L A N else LwE g U L A N + hdE g U L A (N + 1)))
      ((dsum (termDPE sc c hc) N).re + (termDPE sc c hc (N + 1)).re)
    by_cases hz : A.getD (N + 1) 0 = 0
    · rw [if_pos hz]
      have ht0 := termZeroE sc g hg c hc (N + 1) k (by omega)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (LwE g U L A N))
        (e2 := .add (.const (LwE g U L A N)) (.const 0)) fun v => by qrc)) (R.add_le_add ih ht0)
    · rw [if_neg hz]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (LwE g U L A N + hdE g U L A (N + 1)))
        (e2 := .add (.const (LwE g U L A N)) (.const (hdE g U L A (N + 1)))) fun _ => Q.eqv_refl _))
        (R.add_le_add ih (termTbR sc g hg c hc ht A (N + 1) (by omega) hl))

theorem tail_sumR {a b : Nat} (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsR sc g hg k U L M) (A : List Int) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) {Bt : Nat} (hBt : CBd c Bt) :
    ∀ d, R.Le (R.ofQ (CcE g a b Bt U L A N0) + R.ofQ (Ktg a b * AtE g Bt (N0 + 1)) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))
      (dsum (termDPE sc c hc) (N0 + d)).re
  | 0 => by
    have h := head_sumR sc g hg c hc ht A N0 hNM hlow N0 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ (CcE g a b Bt U L A N0) + R.ofQ (Ktg a b * AtE g Bt (N0 + 1)) * R.ofQ (pwQ (rr a b) (N0 + 0 + 2)))
        (R.ofQ (LwE g U L A N0)) := by
      unfold CcE
      generalize LwE g U L A N0 = x
      generalize Ktg a b * AtE g Bt (N0 + 1) = k
      show R.Eqv (R.ofQ (x + -(k * pwQ (rr a b) (N0 + 2))) + R.ofQ k * R.ofQ (pwQ (rr a b) (N0 + 2))) (R.ofQ x)
      generalize pwQ (rr a b) (N0 + 2) = y
      exact RE.eqv [] (e1 := .add (.const (x + -(k * y))) (.mul (.const k) (.const y)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sumR hG ht A N0 hNM hlow hBt d
    have hT : R.Le (-(R.ofQ (AtE g Bt (N0 + 1)) * R.ofQ (pwQ (rr a b) (N0 + d + 2))))
        (termDPE sc c hc (N0 + d + 1)).re :=
      tail_termE sc g hg c hc hG (rr_nonneg a b) hBt (N := N0 + 1) (m := N0 + d + 1) (by omega)
    exact R.le_trans (R.le_of_eqv (tail_keyg a b (CcE g a b Bt U L A N0) (AtE g Bt (N0 + 1)) (pwQ (rr a b) (N0 + d + 2))))
      (R.add_le_add ih hT)

/-- **`Re Λ'(1) ≥ 2T`** for `Λ = LamPE sc (−1) c`, from the table bounds `TabsR`. -/
theorem LamPED_one_geR {a b : Nat} (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsR sc g hg k U L M) (A : List Int) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) {Bt : Nat} (hBt : CBd c Bt)
    {T : Q} (hC : Q.Le T (CcE g a b Bt U L A N0)) :
    R.Le (R.ofQ (T + T)) (LamPED sc (-1) c hc oneB).re := by
  have hI : R.Le (R.ofQ T) (IvCPE' sc c hc oneB).re := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCPE'_tsum sc c hc).1))
    refine dLim_re_ge _ N0 fun N hN => ?_
    obtain ⟨d, rfl⟩ : ∃ d, N = N0 + d := ⟨N - N0, by omega⟩
    refine R.le_trans (R.ofQ_le hC) (R.le_trans ?_ (tail_sumR sc g hg c hc hG ht A N0 hNM hlow hBt d))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (CcE g a b Bt U L A N0))
      (e2 := .add (.const (CcE g a b Bt U L A N0)) (.const 0)) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Ktg_nonneg a b) (AtE_nonneg sc g hg Bt (N0 + 1))))
        (R.ofQ_le (pwQ_nonneg (rr_nonneg a b) _))))
  exact R.le_trans (R.le_trans (R.le_of_eqv (ofQ_addG _ _)) (R.add_le_add hI hI))
    (R.le_of_eqv (R.eqv_symm (LamPED_one sc c hc).1))

/-- **`Re Λ'(1) ≥ 2T`** for `Λ = LamPE sc (−1) c`: `LamPED_one_geE` with the second-order tables `TabsE2`. -/
theorem LamPED_one_geE2 {a b : Nat} {e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ (rr a b)))
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE2 g (rr a b) e0 k U L M) (A : List Int) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) {Bt : Nat} (hBt : CBd c Bt)
    {T : Q} (hC : Q.Le T (CcE g a b Bt U L A N0)) :
    R.Le (R.ofQ (T + T)) (LamPED sc (-1) c hc oneB).re :=
  LamPED_one_geR sc g hg c hc hG (tabsR_of_E2 sc g hg hG (rr_nonneg a b) he0 he00 ht) A N0 hNM hlow hBt hC

end Cert2

end Grid2

end TDLean.Millennium.BSD.MCx

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx

/-! ## 7. The table checks in one pass with running powers -/

/-- `c` entries of `PU2` from `m`, with `pr = r^{m+1}` and `Us` the suffix of `U` at `m`. -/
def chkU2 (g : GQ) (r : Q) (k : Nat) : List Q → Nat → Q → Nat → Bool
  | _, _, _, 0 => true
  | Us, m, pr, c + 1 =>
    if Q.Le (Us.tail.headD 0 + mq 3 * invSucc 3 * (invSucc m * (pr + invSucc k * (UmE g m * pr))) +
        invSucc 3 * (invSucc (m + 1) * (pr * r + invSucc k * (UmE g (m + 1) * (pr * r))))) (Us.headD 0) then
      chkU2 g r k Us.tail (m + 1) (pr * r) c
    else false

/-- `c` entries of `PL2` from `m`, with `pe = e₀^{m+2}`, `pr = r^{m+2}`. -/
def chkL2 (g : GQ) (r e0 : Q) (k : Nat) : List Q → Nat → Q → Q → Nat → Bool
  | _, _, _, _, 0 => true
  | Ls, m, pe, pr, c + 1 =>
    if Q.Le (Ls.headD 0) (Ls.tail.headD 0 + invSucc (m + 1) * (pe + -(invSucc k * (UmE g (m + 1) * pr))) +
        invSucc 3 * (invSucc (m + 1) * (q0E g * pe + (-invSucc k + 1) *
          (invSucc (m + 1) * (pe + -(invSucc k * (UmE g (m + 1) * pr))))))) then
      chkL2 g r e0 k Ls.tail (m + 1) (pe * e0) (pr * r) c
    else false

theorem chkU2_ok (g : GQ) (r : Q) (k : Nat) (U : List Q) :
    ∀ (c m : Nat), chkU2 g r k (U.drop m) m (pwQ r (m + 1)) c = true → ∀ i, i < c → PU2 g r k U (m + i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c + 1, m, h, i, hi => by
    have e1 : (U.drop m).tail = U.drop (m + 1) := dropS_tail U m
    have e2 : (U.drop m).headD 0 = lgQ U m := dropS_head U m 0
    have e3 : (U.drop (m + 1)).headD 0 = lgQ U (m + 1) := dropS_head U (m + 1) 0
    unfold chkU2 at h
    rw [e1, e2, e3] at h
    split at h
    · rename_i hq
      cases i with
      | zero => exact hq
      | succ j =>
        have := chkU2_ok g r k U c (m + 1) h j (by omega)
        rwa [show m + 1 + j = m + (j + 1) by omega] at this
    · exact absurd h (by decide)

theorem chkL2_ok (g : GQ) (r e0 : Q) (k : Nat) (L : List Q) :
    ∀ (c m : Nat), chkL2 g r e0 k (L.drop m) m (pwQ e0 (m + 2)) (pwQ r (m + 2)) c = true →
      ∀ i, i < c → PL2 g r e0 k L (m + i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c + 1, m, h, i, hi => by
    have e1 : (L.drop m).tail = L.drop (m + 1) := dropS_tail L m
    have e2 : (L.drop m).headD 0 = lgQ L m := dropS_head L m 0
    have e3 : (L.drop (m + 1)).headD 0 = lgQ L (m + 1) := dropS_head L (m + 1) 0
    unfold chkL2 at h
    rw [e1, e2, e3] at h
    split at h
    · rename_i hq
      cases i with
      | zero => exact hq
      | succ j =>
        have := chkL2_ok g r e0 k L c (m + 1) h j (by omega)
        rwa [show m + 1 + j = m + (j + 1) by omega] at this
    · exact absurd h (by decide)

/-! ## 8. The certificates -/

section R1

variable {p : ℕ} (h5 : 5 ≤ p) {k : ℤ}

/-- **The `Λ'` certificate at `scC p`** (`p ≡ 4, 8 (mod 9)`), fast table, second-order tables `TabsE2`. -/
def cube_der_apartCF2 {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidC p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scC p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE2 g (rr a b) e0 kk U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (N0 : ℕ) (hNM : N0 ≤ M)
    (htb : ∀ m, m < N0 + 1 → TbOKF (4 * k + 1) tr st pd m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scC p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE2 (scC p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNF_list htb) (a_kX_bd k) hC))

/-- **The `Λ'` certificate at `scK p`** (`p ≡ 7 (mod 9)`), fast table, second-order tables `TabsE2`. -/
def cube_der_apartKF2 {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidK p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scK p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE2 g (rr a b) e0 kk U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (N0 : ℕ) (hNM : N0 ≤ M)
    (htb : ∀ m, m < N0 + 1 → TbOKF (4 * k + 1) tr st pd m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scK p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE2 (scK p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNF_list htb) (a_kX_bd k) hC))

end R1

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.MCx.tel_pt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tel_pt2

/-- info: 'TDLean.Millennium.BSD.MCx.tel_ptL2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tel_ptL2

/-- info: 'TDLean.Millennium.BSD.MCx.telG2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.telG2

/-- info: 'TDLean.Millennium.BSD.MCx.telGL2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.telGL2

/-- info: 'TDLean.Millennium.BSD.MCx.chainUE2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainUE2

/-- info: 'TDLean.Millennium.BSD.MCx.chainLE2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainLE2

/-- info: 'TDLean.Millennium.BSD.MCx.LamPED_one_geE2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPED_one_geE2

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chkU2_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chkU2_ok

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chkL2_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chkL2_ok

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCF2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCF2

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKF2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKF2
