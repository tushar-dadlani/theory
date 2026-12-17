/-
  TDLean.Constructive.CxEllLinkD -- **C3-4, the analytic link, part 1: the function
  `D = θ₁(πz)(Hs(z) − 2πi·Im z) − πθ₁′(πz)` off the lattice and its symmetries**, choice-free.

  Scales: the theta functions of `CxEllTheta` have periods `π`, `πτ = iπ` in the elliptic variable `x`;
  the split series `Hs` (`CxSplitH`) has periods `1`, `i`. We put `x = πz`:
  * `Cx.lnkT z = θ₁(πz)`, `Cx.lnkTd z = θ₁′(πz)`, and the multiplier `Cx.lnkK x = −q^{−1}e^{−2ix}`;
  * **the derivative of θ₁ transforms like θ₁** (termwise, one reindexing each):
    `θ₁′(x + π) = −θ₁′(x)` (`Cx.ellTh1d_pR`), `θ₁′(−x) = θ₁′(x)` (`Cx.ellTh1d_neg`),
    `θ₁′(x + πτ) = K(x)(θ₁′(x) − 2iθ₁(x))` (`Cx.ellTh1d_pI`);
  * **`Cx.lnkD k z hz := θ₁(πz)(ζ_H(z) − πz) − πθ₁′(πz)`** for `z` off `L` (`ζ_H = Hs + πz̄`), equal to
    `θ₁(πz)(Hs(z) − 2πi·Im z) − πθ₁′(πz)` (`Cx.lnkD_eq`), independent of the rate and the proof
    (`Cx.lnkD_congr`);
  * **symmetries**: `D(z + 1) = −D(z)` (`Cx.lnkD_add1`), `D(z + i) = K(πz)·D(z)` (`Cx.lnkD_addI`), and
    **`D` is even**, `D(−z) = D(z)` (`Cx.lnkD_neg`; `Hs` is odd and `θ₁` is odd).

  The link to be proved (C3-4) is `D ≡ 0` off `L`.

  **Step 0 decision (how to conclude `D ≡ 0`).** Neither (Div) nor a global (U₁) theta uniqueness:
  both need `D` (or `D/θ₁`) extended across the lattice as an entire function, i.e. a removable-singularity
  argument at every `γ ∈ L`. We use a **strip Fourier route** instead, which only needs `D` off `L`:
  `G_n(z) = D(z)e^{−πi(2n+1)z}` is `1`-periodic (`D(z+1) = −D(z)`); its row integrals
  `A_n(y) = ∫₀¹ G_n(u + iy) du` are constant on `0 < y < 1` and on `−1 < y < 0` (Cauchy on rectangles
  avoiding `L`), `A_n(y+1) = c_n A_{n+1}(y)` (`lnkD_addI`), `A_n(y) = A_{−n−1}(−y)` (`D` even), and
  `A_n(0⁺) = A_n(0⁻)` (the only singularities on `y = 0` are the integer points, where `D` stays bounded).
  The recursion then forces every coefficient to vanish, and Fejér uniqueness (`CxEllFejU`) gives
  `D = 0` on each strip, hence off `L`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSplitHSym
import TDLean.Constructive.CxEllDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `e^{ijπ}` for odd `j` -/

theorem lnk_pi_half : Eqv (ofR R.pi) (ellHR + ellHR) := ofR_add _ _

/-- `e^{i(2n+1)π} = −1`. -/
theorem lnk_ph_pi (n : Int) : Eqv (ellPh (2 * n + 1) (ofR R.pi)) (ofZ (-1)) := by
  refine eqv_trans (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) lnk_pi_half)))
    (eqv_trans (ellPh_add _ _ _) (eqv_trans (mul_respects (ellPh_hR_odd n) (ellPh_hR_odd n)) ?_))
  refine eqv_trans (CE.eqv [ofZ (bsgn n)] (e1 := .mul (.mul (.var 0) .ci) (.mul (.var 0) .ci))
    (e2 := .neg (.mul (.var 0) (.var 0))) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (neg_respects (ell_bb n)) (eqv_symm (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)))

/-! ## The derivative of `θ₁`: real period and parity -/

theorem lnk_m1_alg (s A T : Cx) : Eqv (s * (A * (T * ofZ (-1)))) (ofZ (-1) * (s * (A * T))) :=
  CE.eqv [s, A, T, ofZ (-1)] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.var 3) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **`θ₁′(x + π) = −θ₁′(x)`.** -/
theorem ellTh1d_pR (x : Cx) : Eqv (ellTh1d (x + ofR R.pi)) (-ellTh1d x) := by
  unfold ellTh1d ellD
  refine eqv_trans (neg_respects (mul_respects (eqv_refl _) (ell_map_id _ _ (ofZ (-1)) fun n => ?_)))
    (ell_negm1_alg _)
  show Eqv (ofZ (bsgn n) * ((ofZ (2 * n + 1) * cI) * ellTm 1 (2 * n + 1) (x + ofR R.pi)))
    (ofZ (-1) * (ofZ (bsgn n) * ((ofZ (2 * n + 1) * cI) * ellTm 1 (2 * n + 1) x)))
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (ellTm_add 1 _ x _)
    (mul_respects (eqv_refl _) (lnk_ph_pi n))))) ?_
  exact lnk_m1_alg _ _ _

theorem lnk_neg_alg (b J T : Cx) :
    Eqv ((ofZ (-1) * b) * ((J * cI) * T)) (ofR (R.ofQ 1) * (b * ((-J * cI) * T))) := by
  refine eqv_trans (mul_respects (mul_respects (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)) (eqv_refl _))
    (eqv_refl _)) ?_
  exact CE.eqv [b, J, T] (e1 := .mul (.mul (.neg (.const 1)) (.var 0)) (.mul (.mul (.var 1) .ci) (.var 2)))
    (e2 := .mul (.const 1) (.mul (.var 0) (.mul (.mul (.neg (.var 1)) .ci) (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- **`θ₁′` is even.** -/
theorem ellTh1d_neg (x : Cx) : Eqv (ellTh1d (-x)) (ellTh1d x) := by
  unfold ellTh1d ellD
  refine eqv_trans (neg_respects (mul_respects (eqv_refl _) (ell_map_r1 _ _ (ofR (R.ofQ 1)) fun n => ?_)))
    (neg_respects (mul_respects (eqv_refl _) (one_mul_eqv _)))
  show Eqv (ofZ (bsgn n) * ((ofZ (2 * n + 1) * cI) * ellTm 1 (2 * n + 1) (-x)))
    (ofR (R.ofQ 1) * (ofZ (bsgn (-n - 1)) * ((ofZ (2 * (-n - 1) + 1) * cI) * ellTm 1 (2 * (-n - 1) + 1) x)))
  have hT : Eqv (ellTm 1 (2 * n + 1) (-x)) (ellTm 1 (2 * (-n - 1) + 1) x) :=
    eqv_trans (ellTm_neg 1 _ x) (ellTm_idx 1 x (by iring))
  have hJ : Eqv (ofZ (2 * (-n - 1) + 1)) (-ofZ (2 * n + 1)) :=
    eqv_trans (by rw [show 2 * (-n - 1) + 1 = -(2 * n + 1) by iring]; exact eqv_refl _) (ofZ_negE _)
  refine eqv_trans (mul_respects (ell_ofZ_mulE (ell_sgn_r1 n)) (mul_respects (eqv_refl _) hT)) ?_
  refine eqv_trans (lnk_neg_alg _ _ _) ?_
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_symm hJ)
    (eqv_refl _)) (eqv_refl _)))

/-! ## The derivative of `θ₁`: the period `πτ` -/

/-- The multiplier `K(x) = −q^{−1}e^{−2ix}` of `θ₁(x + πτ) = K(x)θ₁(x)`. -/
abbrev lnkK (x : Cx) : Cx := -(gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x)

/-- `e^{−πj²/4}e^{ij(x+iπ)} = q^{−1}e^{−2ix}·e^{−π(j+2)²/4}e^{i(j+2)x}`. -/
theorem lnk_tm_pI (j : Int) (x : Cx) :
    Eqv (ellTm 1 j (x + cI * ofR R.pi)) ((gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x) * ellTm 1 (j + 2) x) := by
  refine eqv_trans (ellTm_congr 1 j (ell_pI x)) (eqv_trans (ellTm_hI j _) (eqv_trans (mul_respects (eqv_refl _)
    (ellTm_hI (j + 1) x)) ?_))
  refine eqv_trans (ell_pI_alg _ _ _) (mul_respects (ellE_two x) (ellTm_idx 1 x (by iring)))

theorem lnk_pI_alg (b J T Two Qx : Cx) :
    Eqv ((-ofR (R.ofQ 1) * b) * (((J + -Two) * cI) * (Qx * T)))
      ((-Qx) * (b * ((J * cI) * T) + -(Two * cI) * (b * T))) :=
  CE.eqv [b, J, T, Two, Qx]
    (e1 := .mul (.mul (.neg (.const 1)) (.var 0)) (.mul (.mul (.add (.var 1) (.neg (.var 3))) .ci)
      (.mul (.var 4) (.var 2))))
    (e2 := .mul (.neg (.var 4)) (.add (.mul (.var 0) (.mul (.mul (.var 1) .ci) (.var 2)))
      (.mul (.neg (.mul (.var 3) .ci)) (.mul (.var 0) (.var 2))))) (fun v => by cering) (fun v => by cering)

/-- The termwise form of `θ₁′(x + πτ)`. -/
theorem lnk_d_pI_t (x : Cx) (n : Int) :
    Eqv (ofZ (bsgn n) * ((ofZ (2 * n + 1) * cI) * ellTm 1 (2 * n + 1) (x + cI * ofR R.pi)))
      (lnkK x * (ofZ (bsgn (n + 1)) * ((ofZ (2 * (n + 1) + 1) * cI) * ellTm 1 (2 * (n + 1) + 1) x) +
        -(ofZ 2 * cI) * (ofZ (bsgn (n + 1)) * ellTm 1 (2 * (n + 1) + 1) x))) := by
  have hT : Eqv (ellTm 1 (2 * n + 1) (x + cI * ofR R.pi))
      ((gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x) * ellTm 1 (2 * (n + 1) + 1) x) :=
    eqv_trans (lnk_tm_pI _ x) (mul_respects (eqv_refl _) (ellTm_idx 1 x (by iring)))
  have hb : Eqv (ofZ (bsgn n)) (-ofR (R.ofQ 1) * ofZ (bsgn (n + 1))) :=
    eqv_trans (ell_ofZ_mulE (ell_sgn_s1 n)) (mul_respects (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one))
      (eqv_refl _))
  have hJ : Eqv (ofZ (2 * n + 1)) (ofZ (2 * (n + 1) + 1) + -ofZ 2) :=
    eqv_trans (by rw [show 2 * n + 1 = 2 * (n + 1) + 1 + -2 by iring]; exact eqv_refl _)
      (eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (eqv_refl _) (ofZ_negE 2)))
  refine eqv_trans (mul_respects hb (mul_respects (mul_respects hJ (eqv_refl _)) hT)) ?_
  exact lnk_pI_alg _ _ _ _ _

theorem lnk_pI_fin (K S1 S0 : Cx) :
    Eqv (-(cI * (K * (S1 + -(ofZ 2 * cI) * S0)))) (K * (-(cI * S1) + -(ofZ 2 * cI * -(cI * S0)))) :=
  CE.eqv [K, S1, S0, ofZ 2]
    (e1 := .neg (.mul .ci (.mul (.var 0) (.add (.var 1) (.mul (.neg (.mul (.var 3) .ci)) (.var 2))))))
    (e2 := .mul (.var 0) (.add (.neg (.mul .ci (.var 1))) (.neg (.mul (.mul (.var 3) .ci) (.neg (.mul .ci (.var 2)))))))
    (fun v => by cering) (fun v => by cering)

/-- **`θ₁′(x + πτ) = K(x)(θ₁′(x) − 2iθ₁(x))`.** -/
theorem ellTh1d_pI (x : Cx) :
    Eqv (ellTh1d (x + cI * ofR R.pi)) (lnkK x * (ellTh1d x + -(ofZ 2 * cI * ellTh1 x))) := by
  have h1 := zd_ellT ellF1 1 (imB_cxM x)
  have h0 := zd_ell1 (norm_le_cxM x)
  have hc := zd_cmul (-(ofZ 2 * cI)) h0
  have hs := zd_add h1 hc
  have e1 := ell_map_sh (zd_ellT ellF1 1 (imB_cxM (x + cI * ofR R.pi))) hs (lnkK x) 1 fun n => lnk_d_pI_t x n
  have e2 := bzs_add h1 hc hs
  have e3 := bzs_cmul (-(ofZ 2 * cI)) h0 hc
  unfold ellTh1d ellD ellTh1
  refine eqv_trans (neg_respects (mul_respects (eqv_refl _) (eqv_trans e1 (mul_respects (eqv_refl _)
    (eqv_trans e2 (add_respects (eqv_refl _) e3)))))) ?_
  exact lnk_pI_fin _ _ _

/-! ## Scaled theta functions -/

/-- `θ₁(πz)`. -/
abbrev lnkT (z : Cx) : Cx := ellTh1 (ofR R.pi * z)
/-- `θ₁′(πz)`. -/
abbrev lnkTd (z : Cx) : Cx := ellTh1d (ofR R.pi * z)

theorem lnk_sc_add1 (z : Cx) : Eqv (ofR R.pi * (z + ofR (R.ofQ 1))) (ofR R.pi * z + ofR R.pi) :=
  CE.eqv [ofR R.pi, z] (e1 := .mul (.var 0) (.add (.var 1) (.const 1))) (e2 := .add (.mul (.var 0) (.var 1)) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem lnk_sc_addI (z : Cx) : Eqv (ofR R.pi * (z + cI)) (ofR R.pi * z + cI * ofR R.pi) :=
  CE.eqv [ofR R.pi, z] (e1 := .mul (.var 0) (.add (.var 1) .ci)) (e2 := .add (.mul (.var 0) (.var 1)) (.mul .ci (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem lnk_sc_neg (z : Cx) : Eqv (ofR R.pi * -z) (-(ofR R.pi * z)) :=
  CE.eqv [ofR R.pi, z] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem lnkT_congr {z z' : Cx} (h : Eqv z z') : Eqv (lnkT z) (lnkT z') :=
  ellTh1_congr (mul_respects (eqv_refl _) h)
theorem lnkTd_congr {z z' : Cx} (h : Eqv z z') : Eqv (lnkTd z) (lnkTd z') :=
  ellTh1d_congr (mul_respects (eqv_refl _) h)

theorem lnkT_add1 (z : Cx) : Eqv (lnkT (z + ofR (R.ofQ 1))) (-lnkT z) :=
  eqv_trans (ellTh1_congr (lnk_sc_add1 z)) (ellTh1_pR _)
theorem lnkTd_add1 (z : Cx) : Eqv (lnkTd (z + ofR (R.ofQ 1))) (-lnkTd z) :=
  eqv_trans (ellTh1d_congr (lnk_sc_add1 z)) (ellTh1d_pR _)
theorem lnkT_neg (z : Cx) : Eqv (lnkT (-z)) (-lnkT z) :=
  eqv_trans (ellTh1_congr (lnk_sc_neg z)) (ellTh1_neg _)
theorem lnkTd_neg (z : Cx) : Eqv (lnkTd (-z)) (lnkTd z) :=
  eqv_trans (ellTh1d_congr (lnk_sc_neg z)) (ellTh1d_neg _)

theorem lnkT_addI (z : Cx) : Eqv (lnkT (z + cI)) (lnkK (ofR R.pi * z) * lnkT z) :=
  eqv_trans (ellTh1_congr (lnk_sc_addI z)) (eqv_trans (ellTh1_pI _)
    (CE.eqv [gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) (ofR R.pi * z), lnkT z]
      (e1 := .neg (.mul (.var 0) (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1))
      (fun v => by cering) (fun v => by cering)))

theorem lnkTd_addI (z : Cx) :
    Eqv (lnkTd (z + cI)) (lnkK (ofR R.pi * z) * (lnkTd z + -(ofZ 2 * cI * lnkT z))) :=
  eqv_trans (ellTh1d_congr (lnk_sc_addI z)) (ellTh1d_pI _)

/-! ## The function `D` -/

/-- **`D(z) = θ₁(πz)(ζ_H(z) − πz) − πθ₁′(πz)`** for `z` off the lattice. -/
def lnkD (k : Nat) (z : Cx) (hz : LA k z) : Cx :=
  lnkT z * (zH k z hz + -(ofR R.pi * z)) + -(ofR R.pi * lnkTd z)

/-- `π(z − z̄) = 2πi·Im z`. -/
theorem lnk_im (z : Cx) : Eqv (ofR R.pi * (z + -conj z)) (cI * ofR (R.ofQ 2 * R.pi * z.im)) :=
  ⟨RE.eqv [R.pi, z.re, z.im]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 1)))) (.neg (.mul (.const 0) (.add (.var 2) (.neg (.neg (.var 2)))))))
    (e2 := .add (.mul (.const 0) (.mul (.mul (.const 2) (.var 0)) (.var 2))) (.neg (.mul (.const 1) (.const 0))))
    fun v => by qrell,
   RE.eqv [R.pi, z.re, z.im]
    (e1 := .add (.mul (.var 0) (.add (.var 2) (.neg (.neg (.var 2))))) (.mul (.const 0) (.add (.var 1) (.neg (.var 1)))))
    (e2 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.mul (.mul (.const 2) (.var 0)) (.var 2))))
    fun v => by qrell⟩

theorem lnk_eq_alg (T H P z cz Td : Cx) :
    Eqv (T * (H + P * cz + -(P * z)) + -(P * Td)) (T * (H + -(P * (z + -cz))) + -(P * Td)) :=
  CE.eqv [T, H, P, z, cz, Td]
    (e1 := .add (.mul (.var 0) (.add (.add (.var 1) (.mul (.var 2) (.var 4))) (.neg (.mul (.var 2) (.var 3)))))
      (.neg (.mul (.var 2) (.var 5))))
    (e2 := .add (.mul (.var 0) (.add (.var 1) (.neg (.mul (.var 2) (.add (.var 3) (.neg (.var 4)))))))
      (.neg (.mul (.var 2) (.var 5)))) (fun v => by cering) (fun v => by cering)

/-- **`D(z) = θ₁(πz)(Hs(z) − 2πi·Im z) − πθ₁′(πz)`.** -/
theorem lnkD_eq (k : Nat) (z : Cx) (hz : LA k z) :
    Eqv (lnkD k z hz) (lnkT z * (Hs k z hz + -(cI * ofR (R.ofQ 2 * R.pi * z.im))) + -(ofR R.pi * lnkTd z)) :=
  eqv_trans (lnk_eq_alg _ _ _ _ _ _) (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
    (neg_respects (lnk_im z)))) (eqv_refl _))

/-- **`Hs` does not depend on the rate or the proof**, and respects equality. -/
theorem Hs_congr {k k' : Nat} {z z' : Cx} (e : Eqv z z') (hz : LA k z) (hz' : LA k' z') :
    Eqv (Hs k z hz) (Hs k' z' hz') := by
  have ew : ∀ a b, Eqv (z + lgm a b) (z' + lgm a b) := fun a b => add_respects e (eqv_refl _)
  have e1 : Eqv (Hs1 k z hz) (Hs1 k' z' hz') :=
    LS2_congr (hsT_dom k (norm_le_cxM z) hz) (hsT_dom k' (norm_le_cxM z') hz') fun a b => hsT_congr (ew a b) _ _
  have e2 : Eqv (Hs2 z) (Hs2 z') :=
    LS2_congr (duT_dom z) (duT_dom z') fun a b => mul_respects (eqv_refl _)
      (ee_respects (R.add_respects (R.mul_respects (R.eqv_refl _) e.1) (R.mul_respects (R.eqv_refl _) e.2)))
  exact add_respects e1 (neg_respects (mul_respects (eqv_refl _) e2))

theorem zH_congr {k k' : Nat} {z z' : Cx} (e : Eqv z z') (hz : LA k z) (hz' : LA k' z') :
    Eqv (zH k z hz) (zH k' z' hz') :=
  add_respects (Hs_congr e hz hz') (mul_respects (eqv_refl _) (sh_conj_resp e))

/-- **`D` does not depend on the rate or the proof**, and respects equality. -/
theorem lnkD_congr {k k' : Nat} {z z' : Cx} (e : Eqv z z') (hz : LA k z) (hz' : LA k' z') :
    Eqv (lnkD k z hz) (lnkD k' z' hz') :=
  add_respects (mul_respects (lnkT_congr e) (add_respects (zH_congr e hz hz') (neg_respects
    (mul_respects (eqv_refl _) e)))) (neg_respects (mul_respects (eqv_refl _) (lnkTd_congr e)))

/-! ## Symmetries of `D` -/

theorem lnkD_add1_alg (T Z Td z P : Cx) :
    Eqv (-T * (Z + P + -(P * (z + ofR (R.ofQ 1)))) + -(P * -Td)) (-(T * (Z + -(P * z)) + -(P * Td))) :=
  CE.eqv [T, Z, Td, z, P]
    (e1 := .add (.mul (.neg (.var 0)) (.add (.add (.var 1) (.var 4)) (.neg (.mul (.var 4) (.add (.var 3) (.const 1))))))
      (.neg (.mul (.var 4) (.neg (.var 2)))))
    (e2 := .neg (.add (.mul (.var 0) (.add (.var 1) (.neg (.mul (.var 4) (.var 3))))) (.neg (.mul (.var 4) (.var 2)))))
    (fun v => by cering) (fun v => by cering)

/-- **`D(z + 1) = −D(z)`.** -/
theorem lnkD_add1 (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + ofR (R.ofQ 1))) :
    Eqv (lnkD k (z + ofR (R.ofQ 1)) h1) (-lnkD k z hz) :=
  eqv_trans (add_respects (mul_respects (lnkT_add1 z) (add_respects (zH_add1 k z hz h1) (eqv_refl _)))
    (neg_respects (mul_respects (eqv_refl _) (lnkTd_add1 z)))) (lnkD_add1_alg _ _ _ _ _)

theorem lnkD_addI_alg (K T Z Td z P Two : Cx) :
    Eqv ((K * T) * (Z + -(P * cI) + -(P * (z + cI))) + -(P * (K * (Td + -(Two * cI * T)))))
      (K * (T * (Z + -(P * z)) + -(P * Td)) + (P * T) * (Two + -(ofR (R.ofQ 2))) * (K * cI)) :=
  CE.eqv [K, T, Z, Td, z, P, Two]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.add (.var 2) (.neg (.mul (.var 5) .ci)))
        (.neg (.mul (.var 5) (.add (.var 4) .ci)))))
      (.neg (.mul (.var 5) (.mul (.var 0) (.add (.var 3) (.neg (.mul (.mul (.var 6) .ci) (.var 1))))))))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 1) (.add (.var 2) (.neg (.mul (.var 5) (.var 4)))))
        (.neg (.mul (.var 5) (.var 3)))))
      (.mul (.mul (.mul (.var 5) (.var 1)) (.add (.var 6) (.neg (.const 2)))) (.mul (.var 0) .ci)))
    (fun v => by cering) (fun v => by cering)

theorem lnk_ofZ2 : Eqv (ofZ 2 + -ofR (R.ofQ 2)) (ofR (R.ofQ 0)) := sub_self_zero _

/-- **`D(z + i) = K(πz)·D(z)`**, `K(x) = −q^{−1}e^{−2ix}`. -/
theorem lnkD_addI (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + cI)) :
    Eqv (lnkD k (z + cI) h1) (lnkK (ofR R.pi * z) * lnkD k z hz) := by
  refine eqv_trans (add_respects (mul_respects (lnkT_addI z) (add_respects (zH_addI k z hz h1) (eqv_refl _)))
    (neg_respects (mul_respects (eqv_refl _) (lnkTd_addI z)))) (eqv_trans (lnkD_addI_alg _ _ _ _ _ _ _) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (mul_respects (eqv_refl _) lnk_ofZ2)
    (eqv_refl _)) (eqv_trans (mul_respects (mul_zero_eqv _) (eqv_refl _)) (zero_mul_eqv _)))) ?_
  exact eqv_symm (add_zero' _)

theorem lnkD_neg_alg (T Z Td z P : Cx) :
    Eqv (-T * (-Z + -(P * -z)) + -(P * Td)) (T * (Z + -(P * z)) + -(P * Td)) :=
  CE.eqv [T, Z, Td, z, P]
    (e1 := .add (.mul (.neg (.var 0)) (.add (.neg (.var 1)) (.neg (.mul (.var 4) (.neg (.var 3))))))
      (.neg (.mul (.var 4) (.var 2))))
    (e2 := .add (.mul (.var 0) (.add (.var 1) (.neg (.mul (.var 4) (.var 3))))) (.neg (.mul (.var 4) (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- **`D` is even**: `D(−z) = D(z)`. -/
theorem lnkD_neg (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (-z)) : Eqv (lnkD k (-z) h1) (lnkD k z hz) :=
  eqv_trans (add_respects (mul_respects (lnkT_neg z) (add_respects (zH_neg k z hz h1) (eqv_refl _)))
    (neg_respects (mul_respects (eqv_refl _) (lnkTd_neg z)))) (lnkD_neg_alg _ _ _ _ _)

end Cx

end TDLean.Constructive
