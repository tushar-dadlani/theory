/-
  TDLean.Constructive.CxPKInst -- **G2 (Selberg): the small-box mean square with the multiplier, `Pᴷ`, instantiated**.

  `Cx.D_num_g` (the dyadic chain with abstract inner bounds) is applied on the small box `A_D` with `β = β_M(η, N)`,
  `η = 1/(m+1)`, `S′ = (N₀+1)2^{J+1}`, and its inner bounds are supplied by `Cx.inner_mol` on `[0, N₀+1]` with the
  dyadic scales `x_i = (n₁+1)2^i`, `x_{I+1} = N₀+1`, for the multiplier `m_h` itself: `‖m_h‖ ≤ 4h` (`Cx.mh_le_h`) and
  `|x|‖m_h(x)‖ ≤ 8` (`Cx.mh_le_x`). The pair exponents must now satisfy `x_{I+1} + ℓ_{ab,a′b′} ≤ 0`, i.e.
  **`ℓ_c + 8log(N+1) + (N₀+1) ≤ 0`** (`Cx.ellc_eight'`), which follows from `2(N+1)⁸E₁^{N₀+1} ≤ T+1`.
  Result (`Cx.PK_inst`): **`Re∫_{−S′}^{S′}|K·m_h(clamp x)|² ≤ 2·inn + 2·64e·(2/(N₀+1))·(U + V)`** (`Cx.pKE`), with
  `inn = (4h)²·blk(0, x₀) + Σ_i (64/x_i²)·blk(x_i, x_{i+1})` (`Cx.innE`). `Cx.ellc_par` packages the choice of
  `ℓ_c = log(2cos y)` with all its bounds, shared with `Cx.Q2K_inst`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQ2Inst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `H = 4h`, the bound for `‖m_h‖` of `Cx.mh_le_h`. -/
abbrev HmE (hq : Q) : R := R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0))

/-- The inner-region bound of `Cx.inner_mol`: `H²·blk(0, x₀) + Σ_{i<I} (64/x_i²)·blk(x_i, x_{i+1})`. -/
abbrev innE (hq : Q) (Bk ℓc : R) (η : Q) (N N1 Rb n1 I : Nat) : R :=
  HmE hq * HmE hq * blkR Bk ℓc η N N1 Rb 0 (mq (Pmd n1 0 + 1)) +
    R.sumR (fun j => R.ofQ (invSucc (Pmd n1 j * Pmd n1 j + 2 * Pmd n1 j)) *
      (R.ofQ (mq 64) * blkR Bk ℓc η N N1 Rb (mq (Pmd n1 j + 1)) (mq (Pmd n1 (j + 1) + 1)))) I

/-- The value of `Pᴷ`: `2·inn + 2·64e·(2/(N₀+1))·(U + V)`. -/
abbrev pKE (hq : Q) (Bk ℓc : R) (η : Q) (N N1 Rb n1 I N0 S0 L : Nat) (Sb : R) : R :=
  innE hq Bk ℓc η N N1 Rb n1 I + innE hq Bk ℓc η N N1 Rb n1 I +
    R.ofQ (mq 2) * (R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0))) *
      (thU Bk ℓc η N (4 * (L + 1)) Sb + thV Bk η N N1 S0 (4 * (L + 1)) Rb))

/-- Changing the (equal) upper limit of an integral inside a bound. -/
theorem intI_re_le_cast {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) {a b b' : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hb' : Q.Le (Q.abs b') (mq M)) (e : b = b') {X : R}
    (h : R.Le (intI f hf ha hb).re X) : R.Le (intI f hf ha hb').re X := by
  subst e; exact h

/-- **`ℓ_c + 8log(N+1) + X ≤ 0`** when `e^{ℓ_c} = 2cos y`, `cos y ≤ 1/(T+1)` and `2(N+1)⁸E₁^X ≤ T+1`. -/
theorem ellc_eight' {ℓc : R} {yq : Q} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq))) {T N X : Nat}
    (hcT : R.Le (R.cos (R.ofQ yq)) (R.ofQ (invSucc T))) (hNT : 2 * (N + 1) ^ 8 * E1 ^ X ≤ T + 1) :
    R.Le (ℓc + R.ofQ (mq 8) * R.lnat N + R.ofQ (mq X)) (R.ofQ 0) := by
  have hKE : R.Le (R.ofQ (mq (2 * (N + 1) ^ 8 * E1 ^ X))) (R.ofQ (mq (T + 1))) :=
    R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hNT))
  have hqKE : Q.Eqv (mq (2 * (N + 1) ^ 8 * E1 ^ X)) (mq 2 * mq ((N + 1) ^ 8) * mq (E1 ^ X)) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have eKE : R.Eqv (R.ofQ (mq 2) * R.ofQ (mq ((N + 1) ^ 8)) * R.ofQ (mq (E1 ^ X))) (R.ofQ (mq (2 * (N + 1) ^ 8 * E1 ^ X))) :=
    R.eqv_symm (R.eqv_trans (R.ofQ_eqv hqKE) (R.eqv_trans (ofQ_mulA _ _) (R.mul_respects (ofQ_mulA _ _) (R.eqv_refl _))))
  have hq1 : Q.Eqv (invSucc T * mq (T + 1)) 1 := by
    unfold Q.Eqv invSucc mq ofInt
    simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have e1v : R.Eqv (R.ofQ (invSucc T) * R.ofQ (mq (T + 1))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_eqv hq1)
  have hT0 : R.Le (R.ofQ 0) (R.ofQ (invSucc T)) := R.ofQ_le (invSucc_nonneg T)
  have a1 : R.Le (R.exp ℓc) (R.ofQ (mq 2) * R.ofQ (invSucc T)) := R.le_of_eqv_of_le hℓc (R.mul_le_mul_left' (mq_nn 2) hcT)
  have a3 : R.Le (R.exp (R.ofQ (mq X))) (R.ofQ (mq (E1 ^ X))) :=
    R.le_trans (exp_le_E1 X) (R.le_of_eqv (R.eqv_symm (mq_pow E1 X)))
  have sa : R.Le (R.exp ℓc * R.exp (R.ofQ (mq 8) * R.lnat N)) (R.ofQ (mq 2) * R.ofQ (invSucc T) * R.ofQ (mq ((N + 1) ^ 8))) :=
    R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.exp_mul_lnat N 8)) (R.mul_le_mul_nonneg a1 (mq_nn _))
  have hnn : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ (invSucc T) * R.ofQ (mq ((N + 1) ^ 8))) :=
    R.mul_nonneg (R.mul_nonneg (mq_nn 2) hT0) (mq_nn _)
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg sa (R.exp_nonneg _)) (R.le_trans (R.mul_le_mul_left' hnn a3) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq 2), R.ofQ (invSucc T), R.ofQ (mq ((N + 1) ^ 8)), R.ofQ (mq (E1 ^ X))]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (e2 := .mul (.var 1) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
    fun _ => by qfm)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) eKE)) (R.le_trans (R.mul_le_mul_left' hT0 hKE) ?_)
  exact R.le_trans (R.le_of_eqv e1v) (R.le_of_eqv (R.eqv_symm R.exp_zero))

/-- **The choice of `ℓ_c = log(2cos y)` with all its bounds**: `cos y ≥ 0`, `|sin y| ≥ ½`, `e^{ℓ_c} = 2cos y`,
`−log(C₀+1) ≤ ℓ_c ≤ 0`, `|ℓ_c| ≤ log(C₀+1)` and `ℓ_c + 8log(N+1) + X ≤ 0`. -/
theorem ellc_par {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
    (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
    {m : Nat} {y1 : Q} (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (yq : Q) (hyq0 : Q.Le 0 yq) (hyy : Q.Le yq y1) {T : Nat}
    (hT1 : 1 ≤ T) (hyπ : R.Le (R.ofQ yq) R.piHalf) (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T))) {N X : Nat}
    (hNT : 2 * (N + 1) ^ 8 * E1 ^ X ≤ T + 1) :
    R.Le (R.ofQ 0) (R.cos (R.ofQ yq)) ∧ R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))) ∧
    ∃ ℓc : R, R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)) ∧ R.Le ℓc (R.ofQ 0) ∧ R.Le (-R.lnat C0) ℓc ∧
      R.Le (R.abs ℓc) (R.lnat C0) ∧ R.Le (ℓc + R.ofQ (mq 8) * R.lnat N + R.ofQ (mq X)) (R.ofQ 0) := by
  have hyy0 : Q.Le yq y0 :=
    Q.le_trans hyy (Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg m))) hy1)
  have hny : Q.Le (-y0) yq := Q.le_trans (negq_nonpos hy0) hyq0
  have hc : R.Le (R.ofQ (invSucc C0)) (R.cos (R.ofQ yq)) := hcos (R.ofQ yq) (R.ofQ_le hny) (R.ofQ_le hyy0)
  have hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq)) := R.le_trans (R.ofQ_le (invSucc_nonneg C0)) hc
  obtain ⟨hd0, hdT, hcT⟩ := cos_le_gap hyπ hpi
  have hd1 : R.Le (R.abs (R.piHalf + -R.ofQ yq)) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg hd0) (R.le_trans hdT (R.ofQ_le (invSucc_anti hT1)))
  have hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))) :=
    sin_half_of (R.le_trans hd1 (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)))
  obtain ⟨ℓc, hℓc, hℓc0, hℓge, hℓabs⟩ := ellc_ex hc hd1
  exact ⟨hcy, hsy, ℓc, hℓc, hℓc0, hℓge, hℓabs, ellc_eight' hℓc hcT hNT⟩

section PI
variable {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {m : Nat} {y1 : Q} (hm : 3 ≤ m) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hm hy1 in
/-- **`Pᴷ` instantiated**: `Re∫_{−S′}^{S′}|K·m_h(clamp x)|² ≤ pKE` on the small box `A_D`, `S′ = (N₀+1)2^{J+1}`,
`x_{I+1} = (n₁+1)2^{I+1} = N₀+1`, with `ℓ_c = log(2cos y)`, `−log(C₀+1) ≤ ℓ_c ≤ 0`. -/
theorem PK_inst (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq0 : Q.Le 0 yq) (hyy : Q.Le yq y1) {AD AD' : Nat}
    (hAD : AD' + 1 ≤ AD) {mη : Nat} (N N1 : Nat) {k kc Rb : Nat} (hNk : N + 1 ≤ 2 ^ k) (hC0 : C0 + 1 ≤ 2 ^ kc)
    (hRb : kc + 8 * k ≤ Rb) (hN1 : (N + 1) * (N + 1) ≤ N1 + 1) {T : Nat} (hT1 : 1 ≤ T)
    (hyπ : R.Le (R.ofQ yq) R.piHalf) (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T)))
    -- the dyadic scales: `x₀ = n₁+1`, `x_{I+1} = N₀+1`, `S′ = (N₀+1)2^{J+1}`
    {n1 I N0 J : Nat} (hN0 : (n1 + 1) * 2 ^ (I + 1) = N0 + 1) (hN0m : 2 * mη + 1 ≤ N0)
    (hNT : 2 * (N + 1) ^ 8 * E1 ^ (N0 + 1) ≤ T + 1)
    {S' S0 L : Nat} (hS'E : S' = Pmd N0 (J + 1) + 1) (hSS0 : S' < S0) (hS0K : S0 < 4 * (L + 1)) (hS02 : 2 * Rb ≤ S0)
    (hS7 : 7 * Rb + 5 ≤ 4 * (L + 1)) (hSKA : 4 * (L + 1) + Rb ≤ AD') {j : Nat}
    (hNj : (N + 1) * (N + 1) + 1 ≤ 2 ^ j) (hj : j ≤ 3 * (mη + 1))
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S')) {MD : Nat} (hSMD : S' ≤ MD) {ωP : Nat → Nat}
    (hkkP : UCI (fun u => kmol AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N S' hq hbS u *
      conj (kmol AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N S' hq hbS u)) MD ωP) :
    ∃ ℓc : R, R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)) ∧ R.Le ℓc (R.ofQ 0) ∧ R.Le (-R.lnat C0) ℓc ∧
      R.Le (intI _ hkkP (negmq_abs_le' hSMD) (mq_abs_le' hSMD)).re
        (pKE hq (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc (invSucc mη) N N1 Rb n1 I N0 S0 L (SbE mη)) := by
  subst hS'E
  obtain ⟨ωHD, hHD⟩ := HT_hasDeriv AD hy0 hcos hy
  have mqm : ∀ {a c : Nat}, a ≤ c → R.Le (R.ofQ (mq a)) (R.ofQ (mq c)) := fun h => R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))
  obtain ⟨hcy, hsy, ℓc, hℓc, hℓc0, hℓge, hℓabs, h8X⟩ := ellc_par hy0 hcos hy1 yq hyq0 hyy hT1 hyπ hpi hNT
  -- the scales
  have hP0 : Pmd N0 0 = N0 := by
    show (N0 + 1) * 2 ^ 0 - 1 = N0
    rw [Nat.pow_zero, Nat.mul_one]; omega
  have hPI : Pmd n1 (I + 1) = N0 := by
    show (n1 + 1) * 2 ^ (I + 1) - 1 = N0
    omega
  have hPI' : Pmd n1 (I + 1) = Pmd N0 0 := by omega
  have hN01 : 1 ≤ N0 := by omega
  have hS0 : Pmd N0 (J + 1) + 1 < S0 := hSS0
  have hx1 : N0 + 1 ≤ Pmd N0 (J + 1) + 1 := by have := Pmd_mono N0 (Nat.zero_le (J + 1)); omega
  have hIS : Pmd n1 (I + 1) + 1 ≤ 4 * (L + 1) := by omega
  have hS1 : 1 ≤ Pmd N0 (J + 1) + 1 := Nat.succ_pos _
  -- the shifts and the pair exponents
  have hlC : R.Le (R.lnat C0) (R.ofQ (mq kc)) := R.le_trans (R.lnat_le (Nat.le_sub_one_of_lt hC0)) (lnat_bits_le kc)
  have hlN : R.Le (R.lnat N) (R.ofQ (mq k)) := R.le_trans (R.lnat_le (Nat.le_sub_one_of_lt hNk)) (lnat_bits_le k)
  have hRbQ : R.Le (R.lnat C0 + R.ofQ (mq 8) * R.lnat N) (R.ofQ (mq Rb)) :=
    R.le_trans (R.add_le_add hlC (R.mul_le_mul_left' (mq_nn 8) hlN))
      (R.le_trans (R.le_of_eqv (R.eqv_symm (mq_amul kc 8 k))) (mqm hRb))
  have hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)) := fun a b ha hb =>
    R.le_trans (θab_bits hNk a b ha hb) (mqm (by omega))
  have hcB : ∀ a b, R.Le (R.abs (cMol (betaM (invSucc mη) N) a b)) (R.ofQ (mq 1)) := fun a b =>
    cMol_betaM_bd (invSucc_nonneg mη) N a b
  have hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)) :=
    fun a b a' b' ha hb ha' hb' => R.le_trans (ellPP_abs ℓc ha hb ha' hb')
      (R.le_trans (R.add_le_add hℓabs (R.le_refl _)) hRbQ)
  have h8 : R.Le (ℓc + R.ofQ (mq 8) * R.lnat N) (R.ofQ 0) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [ℓc + R.ofQ (mq 8) * R.lnat N] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun _ => by qfm)) (R.add_le_add (R.le_refl _) (mq_nn _))) h8X
  have hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0) :=
    fun a b a' b' ha hb ha' hb' => R.le_trans (ellPP_le ℓc ha hb ha' hb') h8
  have hbl : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N →
      R.Le (R.ofQ (mq (Pmd n1 (I + 1) + 1)) + ellPP ℓc a b a' b') (R.ofQ 0) := by
    rw [hPI]
    intro a b a' b' ha hb ha' hb'
    refine R.le_trans (R.add_le_add (R.le_refl _) (ellPP_le ℓc ha hb ha' hb')) (R.le_trans (R.le_of_eqv ?_) h8X)
    exact RE.eqv [R.ofQ (mq (N0 + 1)), ℓc, R.lnat N] (e1 := .add (.var 0) (.add (.var 1) (.mul (.const (mq 8)) (.var 2))))
      (e2 := .add (.add (.var 1) (.mul (.const (mq 8)) (.var 2))) (.var 0)) fun _ => by qfm
  have hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1 :=
    fun a b a' b' ha hb ha' hb' => RpP_pos hN1 ha hb ha' hb'
  -- `B_k` and `S_b`
  have hyq' : Q.Le (Q.abs (-yq)) y1 := Q.le_trans (Q.le_of_eqv (Q.abs_neg yq)) hyq
  have hSA0 : S0 + Rb ≤ AD' := by omega
  have h00 : R.Le (R.ofQ 0) (R.ofQ (mq 0)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have hBkp : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N y) +
        norm (K3T AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N N1 y))
        (BkE AD C0 (invSucc mη) N N1 S0 Rb) := fun y h0 h2 =>
    Bk_bd AD hy0 hcos hy hm hAD hy1 yq hyq _ _ N N1 hθ hSA0 y (R.le_trans h00 h0) h2
  have hBkn : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f (-yq) (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N y) +
        norm (K3T AD hy0 hcos (-yq) (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N N1 y))
        (BkE AD C0 (invSucc mη) N N1 S0 Rb) := fun y h0 h2 =>
    Bk_bd AD hy0 hcos hy hm hAD hy1 (-yq) hyq' _ _ N N1 hθ hSA0 y (R.le_trans h00 h0) h2
  have hL : R.Le (R.lnat ((N + 1) * (N + 1))) (R.ofQ (mq (3 * (mη + 1)))) :=
    R.le_trans (R.lnat_le (Nat.le_sub_one_of_lt hNj)) (R.le_trans (lnat_bits_le j) (mqm hj))
  have hSb : ∀ i, i ≤ J → R.Le (R.abs (Seps (invSucc (Pmd N0 i)) (invSucc mη) N)) (SbE mη) := fun i _ =>
    Seps_le (invSucc_nonneg _) (two_invSucc_le (by have := Pmd_mono N0 (Nat.zero_le i); omega)) N hL
  -- the kernel on `[−4(L+1), 4(L+1)]`, both signs of `y`
  have hKp := Kmol_uci AD hy0 hcos hy hHD hm hAD hy1 yq hyq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N hθ hSKA
  have hKn := Kmol_uci AD hy0 hcos hy hHD hm hAD hy1 (-yq) hyq' (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N hθ hSKA
  have ecos : R.Eqv (R.cos (R.ofQ (-yq))) (R.cos (R.ofQ yq)) :=
    R.eqv_trans (R.cos_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.cos_neg _)
  have hℓc' : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ (-yq))) :=
    R.eqv_trans hℓc (R.mul_respects (R.eqv_refl _) (R.eqv_symm ecos))
  have hcy' : R.Le (R.ofQ 0) (R.cos (R.ofQ (-yq))) := R.le_trans hcy (R.le_of_eqv (R.eqv_symm ecos))
  have hsy' : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ (-yq)))) := R.le_trans hsy (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.sin_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.sin_neg _))) (R.abs_neg_eqv _))))
  -- the multiplier on the inner region
  have hxS : ∀ u : R, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (Pmd n1 (I + 1) + 1))) →
      R.Le (R.abs u) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) := fun u h0 h2 =>
    R.le_of_eqv_of_le (R.abs_of_nonneg h0) (R.le_trans h2 (mqm (by omega)))
  have mhS_resp : ∀ {x x' : R}, R.Eqv x x' → Eqv (mhS (Pmd N0 (J + 1) + 1) hq hbS x) (mhS (Pmd N0 (J + 1) + 1) hq hbS x') :=
    fun e => intI_congr _ _ (zero_abs_le _) hbS (zero_abs_le _) hbS (fun v => phH_resp2 v (R.clampQ_respects _ _ e))
  have hm0p : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (Pmd n1 0 + 1))) →
      R.Le (norm (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))) (HmE hq) := fun u _ _ => mh_le_h _ hbS _
  have hm0n : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (Pmd n1 0 + 1))) →
      R.Le (norm (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))) (HmE hq) :=
    fun u _ _ => mh_le_h _ hbS _
  have hmxp : ∀ u, R.Le (R.ofQ (mq (Pmd n1 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd n1 (I + 1) + 1))) →
      R.Le (R.abs u * norm (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))) (R.ofQ (mq 8)) := fun u h1 h2 => by
    have hu := hxS u (R.le_trans (mq_nn _) h1) h2
    have e1 : R.Eqv (clM (Pmd N0 (J + 1) + 1) u) u := clM_id hu
    have e2 : R.Eqv (clM (Pmd N0 (J + 1) + 1) (clM (Pmd N0 (J + 1) + 1) u)) u :=
      R.eqv_trans (clM_id (R.le_of_eqv_of_le (R.abs_respects e1) hu)) e1
    exact R.le_of_eqv_of_le (R.mul_respects (R.abs_respects (R.eqv_symm e2)) (R.eqv_refl _)) (mh_le_x _ hS1 hbS _)
  have hmxn : ∀ u, R.Le (R.ofQ (mq (Pmd n1 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd n1 (I + 1) + 1))) →
      R.Le (R.abs u * norm (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))) (R.ofQ (mq 8)) :=
    fun u h1 h2 => by
    have hu := hxS u (R.le_trans (mq_nn _) h1) h2
    have hnu : R.Eqv (R.ofQ 0 + -u) (-u) := RE.eqv [u] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun _ => by qfm
    have hau : R.Le (R.abs (R.ofQ 0 + -u)) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) :=
      R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects hnu) (R.abs_neg_eqv u)) hu
    have e1 : R.Eqv (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)) (R.ofQ 0 + -u) := clM_id hau
    have e2 : R.Eqv (clM (Pmd N0 (J + 1) + 1) (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u))) (R.ofQ 0 + -u) :=
      R.eqv_trans (clM_id (R.le_of_eqv_of_le (R.abs_respects e1) hau)) e1
    have e3 : R.Eqv (R.abs (clM (Pmd N0 (J + 1) + 1) (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))) (R.abs u) :=
      R.eqv_trans (R.abs_respects (R.eqv_trans e2 hnu)) (R.abs_neg_eqv u)
    exact R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm e3) (R.eqv_refl _)) (mh_le_x _ hS1 hbS _)
  have hBki : ∀ y, R.Le (R.ofQ 0) y → R.Le y (R.ofQ (mq (Pmd n1 (I + 1) + 1))) →
      R.Le (norm (K1f yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N y) +
        norm (K3T AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N N1 y))
        (BkE AD C0 (invSucc mη) N N1 S0 Rb) := fun y h1 h2 => hBkp y (R.le_trans h00 h1) (R.le_trans h2 (mqm (by omega)))
  have hBki' : ∀ y, R.Le (R.ofQ 0) y → R.Le y (R.ofQ (mq (Pmd n1 (I + 1) + 1))) →
      R.Le (norm (K1f (-yq) (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N y) +
        norm (K3T AD hy0 hcos (-yq) (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N N1 y))
        (BkE AD C0 (invSucc mη) N N1 S0 Rb) := fun y h1 h2 => hBkn y (R.le_trans h00 h1) (R.le_trans h2 (mqm (by omega)))
  have hbox : 4 * (L + 1) + Rb ≤ AD := by omega
  have h1K : 1 ≤ 4 * (L + 1) := by omega
  have hIp : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u)) * conj (Kmol AD hy0 hcos yq (cMol (betaM (invSucc mη) N))
        (fun a b => θab a b) N u * mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))) (4 * (L + 1)) ω),
      R.Le (intI _ h (zero_abs_le (4 * (L + 1))) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K) (Nat.zero_le _)))).re
        (innE hq (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc (invSucc mη) N N1 Rb n1 I) := fun {ω} h => by
    have r := inner_mol AD hy0 hcos yq hℓc hcy hsy (invSucc mη) N N1 h1K hbox n1 I hIS hℓb hbl hRp hKp hBki
      (fun u => mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u)) hm0p hmxp h
      (fun x y e => mulconj_resp (mul_respects (Kmol_resp AD hy0 hcos yq _ _ N e) (mhS_resp (R.clampQ_respects _ _ e))))
    exact intI_re_le_cast h _ _ _ (congrArg (fun x => mq (x + 1)) hPI') r
  have hIn : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol AD hy0 hcos (-yq) (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u))) * conj (Kmol AD hy0 hcos (-yq)
        (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))) (4 * (L + 1)) ω),
      R.Le (intI _ h (zero_abs_le (4 * (L + 1))) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K) (Nat.zero_le _)))).re
        (innE hq (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc (invSucc mη) N N1 Rb n1 I) := fun {ω} h => by
    have r := inner_mol AD hy0 hcos (-yq) hℓc' hcy' hsy' (invSucc mη) N N1 h1K hbox n1 I hIS hℓb hbl hRp hKn hBki'
      (fun u => mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u))) hm0n hmxn h
      (fun x y e => mulconj_resp (mul_respects (Kmol_resp AD hy0 hcos (-yq) _ _ N e)
        (mhS_resp (R.clampQ_respects _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects e))))))
    exact intI_re_le_cast h _ _ _ (congrArg (fun x => mq (x + 1)) hPI') r
  -- assemble
  refine ⟨ℓc, hℓc, hℓc0, hℓge, ?_⟩
  exact D_num_g AD hy0 hcos hy hHD hm hAD hy1 yq hyq hyq' (invSucc mη) N N1 hθ hcB N0 J S0 L hN01 hS0 hS0K hSKA hS02 hS7
    (MA := AD) (by omega) (Nat.le_refl AD) hℓc hℓc0 hcy hsy hℓb hℓ0 hRp hBkp hBkn hSb hq hbS hSMD hkkP hIp hIn

end PI

end Cx

end TDLean.Constructive
