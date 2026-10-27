/-
  TDLean.Constructive.CxQ2Inst -- **G1 (Selberg): the small-box mean square `Q₂ᴷ` instantiated**.

  `Cx.M2_mol` (W535/W549) is applied on the small box `A_D` with `β = β_M(η, N)`, `η = 1/(m+1)`, and every side
  condition is discharged: `|θ_{ab}| ≤ 2k ≤ R_b` (`N+1 ≤ 2^k`, `Cx.θab_bits`); `ℓ_c = log(2cos y)` with
  `−log(C₀+1) ≤ ℓ_c ≤ 0` (`Cx.ellc_ex`); `|ℓ_{ab,a′b′}| ≤ log(C₀+1) + 8log(N+1) ≤ R_b` (`Cx.ellPP_abs`);
  `ℓ_{ab,a′b′} ≤ ℓ_c + 8log(N+1) ≤ 0` (`Cx.ellPP_le`, `Cx.ellc_eight`: `2cos y ≤ 2(π/2 − y) ≤ 2/(T+1)` and
  `2(N+1)⁸ ≤ T+1`); `R_p ≥ 1` (`Cx.RpP_pos`); `|sin y| ≥ ½` (`Cx.sin_half_of`); `‖K₁‖ + ‖K₃‖ ≤ B_k` (`Cx.Bk_bd`);
  `|S(ε)| ≤ S_b` (`Cx.Seps_le`, `ε = 1/(e+1) ≤ η/2`); `εS′/2 ≤ 1`.
  Result (`Cx.Q2K_inst`): **`Re∫_{−S′}^{S′}|K(clamp x)|² ≤ 2e((e+1)U + V)`**, `U = thU`, `V = thV` explicit
  (`Cx.q2K`), with `B_k = Cx.BkE` and `S_b = Cx.SbE`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelCond
import TDLean.Constructive.CxBk
import TDLean.Constructive.CxSbound

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The bound `B_k` of `Cx.Bk_bd` for the mollified kernel: `Σ|c|e^{θ/4} + Σ|c|·2e^{(S₀+R_b)/4}·(K+1)/(N₁+1)`. -/
abbrev BkE (A C0 : Nat) (η : Q) (N N1 S0 Rb : Nat) : R :=
  R.sumR (fun a => R.sumR (fun b => R.abs (cMol (betaM η N) a b) * R.exp (R.ofQ (invSucc 3) * θab a b)) N) N +
    R.sumR (fun a => R.sumR (fun b => R.abs (cMol (betaM η N) a b) *
      (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * R.ofQ (mq (S0 + Rb))))) N) N *
      (R.ofQ (mq (bK A C0 + 1)) * R.ofQ (invSucc N1))

/-- The bound `S_b` of `Cx.Seps_le`: `4K₀²e^{1537}/(m+1)`. -/
abbrev SbE (m : Nat) : R := R.ofQ (mq 4) * (KS0 * KS0) * R.exp (R.ofQ (mq 1537)) * R.ofQ (invSucc m)

/-- The value of `Q₂ᴷ`: `2e((e+1)U + V)`. -/
abbrev q2K (e : Nat) (Bk ℓc : R) (η : Q) (N N1 S0 L Rb : Nat) (Sb : R) : R :=
  R.ofQ (mq 2) * (R.ofQ (mq eN1) * (R.ofQ (mq (e + 1)) * thU Bk ℓc η N (4 * (L + 1)) Sb +
    thV Bk η N N1 S0 (4 * (L + 1)) Rb))

/-- `εS/2 ≤ 1` for `ε = 1/(e+1)`, `S ≤ 2(e+1)`. -/
theorem hqe_mul_le_of {e S : Nat} (h : S ≤ 2 * (e + 1)) : R.Le (R.ofQ (hqe e) * R.ofQ (mq S)) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_le (by
    unfold Q.Le hqe invSucc mq ofInt
    simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega))

theorem negq_nonpos {a : Q} (h : Q.Le 0 a) : Q.Le (-a) 0 := by
  unfold Q.Le at h ⊢
  simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h ⊢
  omega

/-- `2/(e+1) ≤ 1/(m+1)` for `2m+1 ≤ e`. -/
theorem two_invSucc_le {e m : Nat} (h : 2 * m + 1 ≤ e) : Q.Le (invSucc e + invSucc e) (invSucc m) :=
  Q.le_trans (Q.add_le_add (invSucc_anti h) (invSucc_anti h)) (Q.le_of_eqv (invSucc_double m))

/-- **`ℓ_c + 8log(N+1) ≤ 0`** when `e^{ℓ_c} = 2cos y`, `cos y ≤ 1/(T+1)` and `2(N+1)⁸ ≤ T+1`. -/
theorem ellc_eight {ℓc : R} {yq : Q} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq))) {T N : Nat}
    (hcT : R.Le (R.cos (R.ofQ yq)) (R.ofQ (invSucc T))) (hNT : 2 * (N + 1) ^ 8 ≤ T + 1) :
    R.Le (ℓc + R.ofQ (mq 8) * R.lnat N) (R.ofQ 0) := by
  have hK : R.Le (R.ofQ (mq 2) * R.ofQ (invSucc T) * R.ofQ (mq ((N + 1) ^ 8))) (R.ofQ 1) := by
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const (invSucc T))) (.const (mq ((N + 1) ^ 8))))
      (e2 := .const (mq 2 * invSucc T * mq ((N + 1) ^ 8))) fun _ => by qfm) (R.ofQ_le ?_)
    generalize (N + 1) ^ 8 = K at hNT ⊢
    unfold Q.Le invSucc mq ofInt
    simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects hℓc (R.exp_mul_lnat N 8)))) ?_)
  exact R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (mq_nn 2) hcT) (mq_nn _))
    (R.le_trans hK (R.le_of_eqv (R.eqv_symm R.exp_zero)))

/-- **`cos y ≤ 1/(T+1)`** for `π/2 − 1/(T+1) ≤ y ≤ π/2`. -/
theorem cos_le_gap {yq : Q} {T : Nat} (hyπ : R.Le (R.ofQ yq) R.piHalf)
    (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T))) :
    R.Le (R.ofQ 0) (R.piHalf + -R.ofQ yq) ∧ R.Le (R.piHalf + -R.ofQ yq) (R.ofQ (invSucc T)) ∧
      R.Le (R.cos (R.ofQ yq)) (R.ofQ (invSucc T)) := by
  have hd0 : R.Le (R.ofQ 0) (R.piHalf + -R.ofQ yq) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun _ => by qfm))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg hyπ))
  have hdT : R.Le (R.piHalf + -R.ofQ yq) (R.ofQ (invSucc T)) :=
    R.le_trans (R.add_le_add hpi (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.ofQ yq, R.ofQ (invSucc T)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun _ => by qfm))
  have hd1 : R.Le (R.abs (R.piHalf + -R.ofQ yq)) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg hd0) (R.le_trans hdT (R.ofQ_le (by
      unfold Q.Le; change (1 : Int) * 1 ≤ 1 * ((T + 1 : Nat) : Int); push_cast; omega)))
  refine ⟨hd0, hdT, ?_⟩
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.sin_piHalf_sub _))) (R.le_trans (R.le_abs_self' _) ?_)
  exact R.le_trans (R.abs_sin_le_abs (le_refl 1) hd1) (R.le_of_eqv_of_le (R.abs_of_nonneg hd0) hdT)

section QI
variable {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {m : Nat} {y1 : Q} (hm : 3 ≤ m) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hm hy1 in
/-- **`Q₂ᴷ` instantiated**: `Re∫_{−S′}^{S′}|K(clamp x)|² ≤ 2e((e+1)U + V)` on the small box `A_D`, with
`ℓ_c = log(2cos y)`, `−log(C₀+1) ≤ ℓ_c ≤ 0`. -/
theorem Q2K_inst (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq0 : Q.Le 0 yq) (hyy : Q.Le yq y1) {AD AD' : Nat}
    (hAD : AD' + 1 ≤ AD) {mη : Nat} (N N1 : Nat) {k kc Rb : Nat} (hNk : N + 1 ≤ 2 ^ k) (hC0 : C0 + 1 ≤ 2 ^ kc)
    (hRb : kc + 8 * k ≤ Rb) (hN1 : (N + 1) * (N + 1) ≤ N1 + 1) {T : Nat} (hT1 : 1 ≤ T) (hNT : 2 * (N + 1) ^ 8 ≤ T + 1)
    (hyπ : R.Le (R.ofQ yq) R.piHalf) (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T)))
    {S' S0 L : Nat} (hS'1 : 1 ≤ S') (hSS0 : S' < S0) (hS0K : S0 < 4 * (L + 1)) (hS02 : 2 * Rb ≤ S0)
    (hS7 : 7 * Rb + 5 ≤ 4 * (L + 1)) (hSKA : 4 * (L + 1) + Rb ≤ AD') {e : Nat} (hem : 2 * mη + 1 ≤ e)
    (hSe : S' ≤ 2 * (e + 1)) {j : Nat} (hNj : (N + 1) * (N + 1) + 1 ≤ 2 ^ j) (hj : j ≤ 3 * (mη + 1))
    {MD : Nat} (hSMD : S' ≤ MD) {ωD : Nat → Nat}
    (hkkD : UCI (fun u => kK AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N S' u *
      conj (kK AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N S' u)) MD ωD) :
    ∃ ℓc : R, R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)) ∧ R.Le ℓc (R.ofQ 0) ∧ R.Le (-R.lnat C0) ℓc ∧
      R.Le (intI _ hkkD (negmq_abs_le' hSMD) (mq_abs_le' hSMD)).re
        (q2K e (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc (invSucc mη) N N1 S0 L Rb (SbE mη)) := by
  obtain ⟨ωHD, hHD⟩ := HT_hasDeriv AD hy0 hcos hy
  have mqm : ∀ {a c : Nat}, a ≤ c → R.Le (R.ofQ (mq a)) (R.ofQ (mq c)) := fun h => R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))
  -- `cos y` at `y`
  have hyy0 : Q.Le yq y0 := Q.le_trans hyy (Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg m))) hy1)
  have hny : Q.Le (-y0) yq := Q.le_trans (negq_nonpos hy0) hyq0
  have hc : R.Le (R.ofQ (invSucc C0)) (R.cos (R.ofQ yq)) := hcos (R.ofQ yq) (R.ofQ_le hny) (R.ofQ_le hyy0)
  have hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq)) := R.le_trans (R.ofQ_le (invSucc_nonneg C0)) hc
  obtain ⟨hd0, hdT, hcT⟩ := cos_le_gap hyπ hpi
  have hd1 : R.Le (R.abs (R.piHalf + -R.ofQ yq)) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg hd0) (R.le_trans hdT (R.ofQ_le (invSucc_anti hT1)))
  have hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))) :=
    sin_half_of (R.le_trans hd1 (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)))
  obtain ⟨ℓc, hℓc, hℓc0, hℓge, hℓabs⟩ := ellc_ex hc hd1
  -- the shifts and the pair exponents
  have hlC : R.Le (R.lnat C0) (R.ofQ (mq kc)) := R.le_trans (R.lnat_le (Nat.le_sub_one_of_lt hC0)) (lnat_bits_le kc)
  have hlN : R.Le (R.lnat N) (R.ofQ (mq k)) := R.le_trans (R.lnat_le (Nat.le_sub_one_of_lt hNk)) (lnat_bits_le k)
  have hRbQ : R.Le (R.lnat C0 + R.ofQ (mq 8) * R.lnat N) (R.ofQ (mq Rb)) :=
    R.le_trans (R.add_le_add hlC (R.mul_le_mul_left' (mq_nn 8) hlN))
      (R.le_trans (R.le_of_eqv (R.eqv_symm (mq_amul kc 8 k))) (mqm hRb))
  have hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)) := fun a b ha hb =>
    R.le_trans (θab_bits hNk a b ha hb) (mqm (by omega))
  have hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)) :=
    fun a b a' b' ha hb ha' hb' => R.le_trans (ellPP_abs ℓc ha hb ha' hb')
      (R.le_trans (R.add_le_add hℓabs (R.le_refl _)) hRbQ)
  have h8 := ellc_eight hℓc hcT hNT
  have hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0) :=
    fun a b a' b' ha hb ha' hb' => R.le_trans (ellPP_le ℓc ha hb ha' hb') h8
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
  have hSb : R.Le (R.abs (Seps (invSucc e) (invSucc mη) N)) (SbE mη) :=
    Seps_le (invSucc_nonneg e) (two_invSucc_le hem) N hL
  -- assemble
  refine ⟨ℓc, hℓc, hℓc0, hℓge, ?_⟩
  exact M2_mol AD hy0 hcos hy hHD hm hAD hy1 yq hyq hyq' (invSucc mη) N N1 hθ e (by omega) S' S0 L (by omega) hSS0 hS0K
    hSKA hS02 hS7 (MA := AD) (by omega) (Nat.le_refl AD) hℓc hℓc0 hcy hsy hℓb hℓ0 hRp hBkp hBkn hSb (hqe_mul_le_of hSe)
    hSMD hkkD

end QI

end Cx

end TDLean.Constructive
