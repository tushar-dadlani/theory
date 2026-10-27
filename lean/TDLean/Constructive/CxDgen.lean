/-
  TDLean.Constructive.CxDgen -- **Fx6 (Selberg): the mean-square chain with an abstract inner region**.

  `Cx.dyad_k_g` and `Cx.D_split_g` are `Cx.dyad_k` and `Cx.D_split` with `∫_0^{x₀}|Km|²` bounded by a hypothesis
  (`I₊`, `I₋`), to be supplied by `Cx.inner_dyad` with Selberg's saving.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDinner

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`pos_dyad` for any `k` with `|k|² = |Km|²` on `[0, x_{J+1}]`.** -/
theorem dyad_k_g {k K m : R → Cx} {M M' : Nat} {ω1 ω2 ωk : Nat → Nat} {ωw : Nat → Nat → Nat}
    (hkk : UCI (fun u => k u * conj (k u)) M' ωk)
    (hk : UCI (fun u => (K u * m u) * conj (K u * m u)) M ω1)
    (hke : ∀ x y, R.Eqv x y → Eqv ((K x * m x) * conj (K x * m x)) ((K y * m y) * conj (K y * m y)))
    (hK0 : UCI (fun u => K u * conj (K u)) M ω2)
    (hKw : ∀ e, UCI (fun u => ofR (wv e u) * (K u * conj (K u))) M (ωw e))
    (hwe : ∀ e x y, R.Eqv x y → Eqv (ofR (wv e x) * (K x * conj (K x))) (ofR (wv e y) * (K y * conj (K y))))
    (hM : 1 ≤ M) (N0 J S0 : Nat) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0M : S0 ≤ M) (hXM' : Pmd N0 (J + 1) + 1 ≤ M') {H : R}
    (hIn : R.Le (intI _ hk (zero_abs_le M) (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.zero_le _)))).re H)
    (hmx : ∀ u, R.Le (R.ofQ (mq (Pmd N0 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd N0 (J + 1) + 1))) →
      R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8)))
    (T : Nat → R) (hT : ∀ j, j ≤ J → R.Le (intI _ (hKw (Pmd N0 j)) (zero_abs_le M) (mq_abs_le' hS0M)).re (T j))
    (heq : ∀ q, Q.Le 0 q → Q.Le q (mq (Pmd N0 (J + 1) + 1)) →
      Eqv (k (R.ofQ q) * conj (k (R.ofQ q))) ((K (R.ofQ q) * m (R.ofQ q)) * conj (K (R.ofQ q) * m (R.ofQ q)))) :
    R.Le (intI _ hkk (zero_abs_le M') (mq_abs_le' hXM')).re
      (H +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * T j)) J) :=
  R.le_of_eqv_of_le (intI_congr_on hkk hk (zero_abs_le M') (mq_abs_le' hXM') (zero_abs_le M)
    (mq_abs_le' (Pmd_bd hS0 hS0M (Nat.le_refl _))) (ofInt_nonneg _) heq).1
    (pos_dyad_g hk hke hK0 hKw hwe hM N0 J S0 hS0 hS0M hIn hmx T hT)

section Dsg
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hH hm hA hy1 in
/-- **`∫_{−S}^{S}|k|²` split into the two dyadic halves.** -/
theorem D_split_g (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (β : Nat → R) (N : Nat) {Rb Cb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (cMol β a b)) (R.ofQ (mq Cb)))
    (N0 J S0 SK : Nat) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0K : S0 ≤ SK) (hSKA : SK + Rb ≤ A') (h1K : 1 ≤ SK)
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq (Pmd N0 (J + 1) + 1))) {M : Nat} (hSM : Pmd N0 (J + 1) + 1 ≤ M) {ωk : Nat → Nat}
    (hkk : UCI (fun u => kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u *
      conj (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u)) M ωk)
    (Tp Tn : Nat → R)
    (hTp : ∀ j, j ≤ J → R.Le (intI _ (uci_mulB (rexp_uci' (-(hqe (Pmd N0 j))) h1K)
      (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hSKA)))
        (zero_abs_le SK) (mq_abs_le' hS0K)).re (Tp j))
    (hTn : ∀ j, j ≤ J → R.Le (intI _ (uci_mulB (rexp_uci' (-(hqe (Pmd N0 j))) h1K)
      (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol β) (fun a b => θab a b) N hθ hSKA)))
        (zero_abs_le SK) (mq_abs_le' hS0K)).re (Tn j))
    {Ip In : R}
    (hIp : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u)) * conj (Kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))) SK ω),
      R.Le (intI _ h (zero_abs_le SK) (mq_abs_le' (Pmd_bd hS0 hS0K (Nat.zero_le _)))).re Ip)
    (hIn : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol A hy0 hcos (-yq) (cMol β) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u))) * conj (Kmol A hy0 hcos (-yq) (cMol β)
        (fun a b => θab a b) N u * mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))) SK ω),
      R.Le (intI _ h (zero_abs_le SK) (mq_abs_le' (Pmd_bd hS0 hS0K (Nat.zero_le _)))).re In) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re
      ((In +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * Tn j)) J) +
       (Ip +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) * Tp j)) J)) := by
  -- names
  have hS1 : 1 ≤ Pmd N0 (J + 1) + 1 := Nat.succ_pos _
  have hKp := Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hSKA
  have hKn := Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol β) (fun a b => θab a b) N hθ hSKA
  have hmS := mhS_uci (Pmd N0 (J + 1) + 1) hq hbS
  have hmp := uci_of_clamp hmS SK
  have hmn := uci_refl0 hmp
  have hmresp : ∀ x y : R, R.Eqv x y →
      Eqv (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) x)) (mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) y)) :=
    fun x y e => uci_eqv hmS (clM_abs _ _) (clM_abs _ _) (R.clampQ_respects _ _ e)
  have hSA : Pmd N0 (J + 1) + 1 + Rb ≤ A' := by omega
  -- k respects equality
  have hkresp : ∀ x y : R, R.Eqv x y →
      Eqv (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS x *
        conj (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS x))
      (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS y *
        conj (kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS y)) :=
    fun x y e => mulconj_resp (mul_respects (Kmol_resp A hy0 hcos yq _ _ N (R.clampQ_respects _ _ e)) (hmresp x y e))
  have hnS : Q.Lt (-(mq (Pmd N0 (J + 1) + 1))) 0 := by
    unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega
  have hsp := intI_split hkk hkresp (negmq_abs_le' hSM) (zero_abs_le M) (mq_abs_le' hSM) hnS (mq_lt (Nat.succ_pos _))
  have hng := intI_negside hkk hkresp hSM
  have en : ∀ u : R, R.Eqv (R.ofQ 0 + -u) (-u) := fun u => RE.eqv [u] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun _ => by simp only [RE.ev]; qeqA
  -- the negative half
  have hkn := uci_refl0 hkk
  have hkmn := uci_sqB (uci_mulB hKn hmn)
  have hkmp := uci_sqB (uci_mulB hKp hmp)
  have Dn := dyad_k_g (k := fun u => kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS (R.ofQ 0 + -u))
    (K := Kmol A hy0 hcos (-yq) (cMol β) (fun a b => θab a b) N)
    (m := fun u => mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))
    hkn hkmn
    (fun x y e => mulconj_resp (mul_respects (Kmol_resp A hy0 hcos (-yq) _ _ N e)
      (hmresp _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects e)))))
    (uci_sqB hKn) (fun e => uci_mulB (rexp_uci' (-(hqe e)) h1K) (uci_sqB hKn))
    (fun e x y h => mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h)))
      (mulconj_resp (Kmol_resp A hy0 hcos (-yq) _ _ N h)))
    h1K N0 J S0 hS0 hS0K hSM (hIn hkmn)
    (fun u h1 h2 => by
      have h0 : R.Le (R.ofQ 0) u := R.le_trans (mq_nn _) h1
      have hu : R.Le (R.abs u) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) := R.le_of_eqv_of_le (R.abs_of_nonneg h0) h2
      have hw : R.Le (R.abs (R.ofQ 0 + -u)) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) :=
        R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (en u)) (R.abs_neg_eqv u)) hu
      refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.eqv_trans (R.abs_respects (R.eqv_trans (clM_id (clM_abs _ _))
        (R.eqv_trans (clM_id hw) (en u)))) (R.abs_neg_eqv u))) (R.eqv_refl _)) (mh_le_x _ hS1 hbS _))
    Tn hTn (fun q h0q hqS => kmol_neg_pt A hy0 hcos hy hm hA hy1 yq hyq' β N _ hq hbS hθ hSA (R.ofQ_le h0q) (R.ofQ_le hqS))
  -- the positive half
  have Dp := dyad_k_g (k := kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS)
    (K := Kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N)
    (m := fun u => mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))
    hkk hkmp
    (fun x y e => mulconj_resp (mul_respects (Kmol_resp A hy0 hcos yq _ _ N e) (hmresp _ _ e)))
    (uci_sqB hKp) (fun e => uci_mulB (rexp_uci' (-(hqe e)) h1K) (uci_sqB hKp))
    (fun e x y h => mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h)))
      (mulconj_resp (Kmol_resp A hy0 hcos yq _ _ N h)))
    h1K N0 J S0 hS0 hS0K hSM (hIp hkmp)
    (fun u h1 h2 => by
      have h0 : R.Le (R.ofQ 0) u := R.le_trans (mq_nn _) h1
      have hu : R.Le (R.abs u) (R.ofQ (mq (Pmd N0 (J + 1) + 1))) := R.le_of_eqv_of_le (R.abs_of_nonneg h0) h2
      refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (R.abs_respects (R.eqv_trans (clM_id (clM_abs _ _))
        (clM_id hu)))) (R.eqv_refl _)) (mh_le_x _ hS1 hbS _))
    Tp hTp (fun q h0q hqS => kmol_pos_pt A hy0 hcos yq _ _ N _ hq hbS (R.ofQ_le (Q.le_trans (by
      unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; omega) h0q)) (R.ofQ_le hqS))
  exact R.le_of_eqv_of_le hsp.1 (R.add_le_add (R.le_of_eqv_of_le hng.1 Dn) Dp)

end Dsg

section Dm2g
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hH hm hA hy1 in
/-- **`∫_{−S}^{S}|k|²` for the mollified kernel, all pieces inserted.** -/
theorem D_mol_g (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (η : Q) (N N1 : Nat) {Rb Cb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)))
    (hcB : ∀ a b, R.Le (R.abs (cMol (betaM η N) a b)) (R.ofQ (mq Cb)))
    (N0 J S0 L : Nat) (hN0 : 1 ≤ N0) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0K : S0 < 4 * (L + 1))
    (hSKA : 4 * (L + 1) + Rb ≤ A') (hS02 : 2 * Rb ≤ S0) (hS7 : 7 * Rb + 5 ≤ 4 * (L + 1)) {MA : Nat}
    (hSMA : 4 * (L + 1) + (Rb + 1) ≤ MA) (hMA : MA ≤ A)
    {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))))
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1)
    {Bk : R}
    (hBkp : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hBkn : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f (-yq) (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos (-yq) (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq (Pmd N0 (J + 1) + 1))) {M : Nat} (hSM : Pmd N0 (J + 1) + 1 ≤ M) {ωk : Nat → Nat}
    (hkk : UCI (fun u => kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u *
      conj (kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u)) M ωk)
    {Ip In : R}
    (hIp : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u)) * conj (Kmol A hy0 hcos yq (cMol (betaM η N))
        (fun a b => θab a b) N u * mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))) (4 * (L + 1)) ω),
      R.Le (intI _ h (zero_abs_le (4 * (L + 1))) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K) (Nat.zero_le _)))).re Ip)
    (hIn : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol A hy0 hcos (-yq) (cMol (betaM η N)) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u))) * conj (Kmol A hy0 hcos (-yq) (cMol (betaM η N))
        (fun a b => θab a b) N u * mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))) (4 * (L + 1)) ω),
      R.Le (intI _ h (zero_abs_le (4 * (L + 1))) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K) (Nat.zero_le _)))).re In) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re
      ((In +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) *
          thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)) J) +
       (Ip +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) *
          thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)) J)) := by
  have h1K : 1 ≤ 4 * (L + 1) := by omega
  have h1S0 : 1 ≤ S0 := by omega
  have hKp := Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol (betaM η N)) (fun a b => θab a b) N hθ hSKA
  have hKn := Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol (betaM η N)) (fun a b => θab a b) N hθ hSKA
  -- the height −y
  have ecos : R.Eqv (R.cos (R.ofQ (-yq))) (R.cos (R.ofQ yq)) := R.eqv_trans (R.cos_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.cos_neg _)
  have hℓc' : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ (-yq))) :=
    R.eqv_trans hℓc (R.mul_respects (R.eqv_refl _) (R.eqv_symm ecos))
  have hcy' : R.Le (R.ofQ 0) (R.cos (R.ofQ (-yq))) := R.le_trans hcy (R.le_of_eqv (R.eqv_symm ecos))
  have hsy' : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ (-yq)))) := R.le_trans hsy (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.sin_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.sin_neg _))) (R.abs_neg_eqv _))))
  have hx0 : Pmd N0 0 + 1 ≤ S0 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Pmd_mono N0 (Nat.zero_le _))) hS0)
  have D := D_split_g A hy0 hcos hy hH hm hA hy1 yq hyq hyq' (betaM η N) N hθ hcB N0 J S0 (4 * (L + 1)) hS0
    (Nat.le_of_lt hS0K) hSKA h1K hq hbS hSM hkk (fun j => thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)
    (fun j => thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)
    (fun j _ => by
      have h := K_theta' A hy0 hcos (Pmd N0 j) (Pmd_pos hN0 j) yq hℓc hcy hsy η N N1 hS02 h1S0 hS0K hS7 hSMA hMA hℓb hℓ0 hRp
        hKp hBkp
      exact h)
    (fun j _ => by
      have h := K_theta' A hy0 hcos (Pmd N0 j) (Pmd_pos hN0 j) (-yq) hℓc' hcy' hsy' η N N1 hS02 h1S0 hS0K hS7 hSMA hMA hℓb hℓ0
        hRp hKn hBkn
      exact h) hIp hIn
  exact D

end Dm2g

section Dng
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hH hm hA hy1 in
/-- **`∫_{−S}^{S}|k|²` with the dyadic series summed**: `≤ 2(H²·blkR + 64e·(2/x₀)(U + V))`. -/
theorem D_num_g (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (η : Q) (N N1 : Nat) {Rb Cb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)))
    (hcB : ∀ a b, R.Le (R.abs (cMol (betaM η N) a b)) (R.ofQ (mq Cb)))
    (N0 J S0 L : Nat) (hN0 : 1 ≤ N0) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0K : S0 < 4 * (L + 1))
    (hSKA : 4 * (L + 1) + Rb ≤ A') (hS02 : 2 * Rb ≤ S0) (hS7 : 7 * Rb + 5 ≤ 4 * (L + 1)) {MA : Nat}
    (hSMA : 4 * (L + 1) + (Rb + 1) ≤ MA) (hMA : MA ≤ A)
    {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq))) (hℓc0 : R.Le ℓc (R.ofQ 0))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))))
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1)
    {Bk Sb : R}
    (hBkp : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hBkn : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f (-yq) (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos (-yq) (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hSb : ∀ j, j ≤ J → R.Le (R.abs (Seps (invSucc (Pmd N0 j)) η N)) Sb)
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq (Pmd N0 (J + 1) + 1))) {M : Nat} (hSM : Pmd N0 (J + 1) + 1 ≤ M) {ωk : Nat → Nat}
    (hkk : UCI (fun u => kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u *
      conj (kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u)) M ωk)
    {Ip In : R}
    (hIp : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u)) * conj (Kmol A hy0 hcos yq (cMol (betaM η N))
        (fun a b => θab a b) N u * mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) u))) (4 * (L + 1)) ω),
      R.Le (intI _ h (zero_abs_le (4 * (L + 1))) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K) (Nat.zero_le _)))).re Ip)
    (hIn : ∀ {ω : Nat → Nat} (h : UCI (fun u => (Kmol A hy0 hcos (-yq) (cMol (betaM η N)) (fun a b => θab a b) N u *
        mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u))) * conj (Kmol A hy0 hcos (-yq) (cMol (betaM η N))
        (fun a b => θab a b) N u * mhS (Pmd N0 (J + 1) + 1) hq hbS (clM (Pmd N0 (J + 1) + 1) (R.ofQ 0 + -u)))) (4 * (L + 1)) ω),
      R.Le (intI _ h (zero_abs_le (4 * (L + 1))) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K) (Nat.zero_le _)))).re In) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re
      (In + Ip + R.ofQ (mq 2) * (R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0))) *
          (thU Bk ℓc η N (4 * (L + 1)) Sb + thV Bk η N N1 S0 (4 * (L + 1)) Rb))) := by
  have D := D_mol_g A hy0 hcos hy hH hm hA hy1 yq hyq hyq' η N N1 hθ hcB N0 J S0 L hN0 hS0 hS0K hSKA hS02 hS7 hSMA hMA
    hℓc hcy hsy hℓb hℓ0 hRp hBkp hBkn hq hbS hSM hkk hIp hIn
  have hSb0 : R.Le (R.ofQ 0) Sb := R.le_trans (R.abs_nonneg _) (hSb 0 (Nat.zero_le _))
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 64 * mq eN1)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
  have S := dyad_sum N0 J hc (thU_nonneg Bk ℓc η N (4 * (L + 1)) hSb0) (thV_nonneg Bk η N N1 S0 (4 * (L + 1)) Rb)
    (fun j => thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)
    (fun j hj => thR_split (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb hℓc0 (hSb j hj))
  refine R.le_trans D (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl In) S) (R.add_le_add (R.le_refl Ip) S)) (R.le_of_eqv ?_))
  generalize R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0))) *
    (thU Bk ℓc η N (4 * (L + 1)) Sb + thV Bk η N N1 S0 (4 * (L + 1)) Rb) = Y
  exact RE.eqv [In, Ip, Y] (e1 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
    (e2 := .add (.add (.var 0) (.var 1)) (.mul (.const (mq 2)) (.var 2))) fun _ => by simp only [RE.ev]; qeqA

end Dng

section Inner
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **The inner region for the mollified kernel**: `∫_0^{x_{I+1}}|Km|² ≤ H²·blk(0, x₀) + Σ_i (64/x_i²)·blk(x_i, x_{i+1})`,
  `x_i = (n₁+1)2^i`, for any multiplier with `|m| ≤ H` on `[0, x₀]` and `|x|·|m(x)| ≤ 8` beyond. -/
theorem inner_mol (yq : Q) {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq)))) (η : Q) (N N1 : Nat)
    {SK Rb : Nat} (h1S : 1 ≤ SK) (hbox : SK + Rb ≤ A) (n1 I : Nat) (hIS : Pmd n1 (I + 1) + 1 ≤ SK)
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hbl : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.ofQ (mq (Pmd n1 (I + 1) + 1)) + ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1) {ωK : Nat → Nat}
    (hK : UCI (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N) SK ωK) {Bk : R}
    (hBk : ∀ y, R.Le (R.ofQ 0) y → R.Le y (R.ofQ (mq (Pmd n1 (I + 1) + 1))) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (m : R → Cx) {H : R} (hm0 : ∀ u, R.Le (R.ofQ 0) u → R.Le u (R.ofQ (mq (Pmd n1 0 + 1))) → R.Le (norm (m u)) H)
    (hmx : ∀ u, R.Le (R.ofQ (mq (Pmd n1 0 + 1))) u → R.Le u (R.ofQ (mq (Pmd n1 (I + 1) + 1))) →
      R.Le (R.abs u * norm (m u)) (R.ofQ (mq 8)))
    {ω : Nat → Nat} (hk : UCI (fun u => (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N u * m u) *
      conj (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N u * m u)) SK ω)
    (hke : ∀ x y, R.Eqv x y → Eqv ((Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x * m x) *
      conj (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x * m x))
      ((Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N y * m y) *
      conj (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N y * m y))) :
    R.Le (intI _ hk (zero_abs_le SK) (mq_abs_le' hIS)).re
      (H * H * blkR Bk ℓc η N N1 Rb 0 (mq (Pmd n1 0 + 1)) +
        R.sumR (fun j => R.ofQ (invSucc (Pmd n1 j * Pmd n1 j + 2 * Pmd n1 j)) *
          (R.ofQ (mq 64) * blkR Bk ℓc η N N1 Rb (mq (Pmd n1 j + 1)) (mq (Pmd n1 (j + 1) + 1)))) I) := by
  have hqb : ∀ j, j ≤ I + 1 → Q.Le (Q.abs (mq (Pmd n1 j + 1))) (mq SK) := fun j hj =>
    mq_abs_le' (Nat.le_trans (Nat.succ_le_succ (Pmd_mono n1 hj)) hIS)
  have hle : ∀ j, j ≤ I + 1 → R.Le (R.ofQ (mq (Pmd n1 j + 1))) (R.ofQ (mq (Pmd n1 (I + 1) + 1))) := fun j hj =>
    R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.succ_le_succ (Pmd_mono n1 hj))))
  have hblj : ∀ j, j ≤ I + 1 → ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N →
      R.Le (R.ofQ (mq (Pmd n1 j + 1)) + ellPP ℓc a b a' b') (R.ofQ 0) := fun j hj a b a' b' ha hb ha' hb' =>
    R.le_trans (R.add_le_add (hle j hj) (R.le_refl _)) (hbl a b a' b' ha hb ha' hb')
  have hI := inner_dyad hk hke (uci_sqB hK) h1S n1 I hqb hm0 hmx
    (fun j => blkR Bk ℓc η N N1 Rb (mq (Pmd n1 j + 1)) (mq (Pmd n1 (j + 1) + 1)))
    (fun j hj => K_blk A hy0 hcos yq hℓc hcy hsy η N N1 h1S (hqb j (Nat.le_succ_of_le hj)) (hqb (j + 1) (Nat.succ_le_succ hj))
      (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr (Nat.succ_le_succ (Pmd_mono n1 (Nat.le_succ j))))) hbox hℓb
      (hblj (j + 1) (Nat.succ_le_succ hj)) hRp hK (fun y h1 h2 => hBk y (R.le_trans (mq_nn _) h1) (R.le_trans h2 (hle (j + 1) (Nat.succ_le_succ hj)))))
  have hB0 := K_blk A hy0 hcos yq hℓc hcy hsy η N N1 h1S (zero_abs_le SK) (hqb 0 (Nat.zero_le _)) (Q.le_refl 0) (ofInt_nonneg _)
    hbox hℓb (hblj 0 (Nat.zero_le _)) hRp hK (fun y h1 h2 => hBk y h1 (R.le_trans h2 (hle 0 (Nat.zero_le _))))
  refine R.le_trans hI (R.add_le_add (R.mul_le_mul_left' (R.mul_self_nonneg H) hB0) (R.le_refl _))

end Inner

end Cx

end TDLean.Constructive
