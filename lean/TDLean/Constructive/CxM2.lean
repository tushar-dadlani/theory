/-
  TDLean.Constructive.CxM2 -- **M2 (Selberg): the second moment, `∫_{−S}^{S}|K|²` with no multiplier**.

  For the counting step one needs `∫|F|² ≪ T^{1/2}`, i.e. Plancherel (W496) with `k = K` (clamped) and a bound for
  `∫_{−S}^{S}|K|²`. With one weight `ε = 1/(e+1)`, `εS/2 ≤ 1`: `|K|² ≤ e·e^{−εx/2}|K|²` on `[0, S]` (W527), so
  **`Re∫_{−S}^{S}|K(clamp x)|² ≤ e(T⁺ + T⁻)`** with `T^±` bounds on `Re∫_0^{S₀}e^{−εx/2}|K_{±y}|²` (`Cx.M2_split`), and
  for the mollified kernel **`≤ 2e((e+1)U + V)`** (`Cx.M2_mol`, via W532–W533).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDnum

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Re∫_a^r f ≤ Re∫_a^b f`** for `a < r < b`, `Re f ≥ 0`. -/
theorem intI_sub_le0 {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    (hM : 1 ≤ M) {a r b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hr : Q.Le (Q.abs r) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (har : Q.Lt a r) (hrb : Q.Lt r b) (h0 : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (R.ofQ 0) (f y).re) :
    R.Le (intI f hf ha hr).re (intI f hf ha hb).re := by
  have s := intI_split hf hfe ha hr hb har hrb
  have n := intI_re_nonneg hf hM hr hb (Q.le_of_lt hrb) (fun y h1 h2 => h0 y (R.le_trans (R.ofQ_le (Q.le_of_lt har)) h1) h2)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm s.1))
  refine R.le_trans (R.le_of_eqv (RE.eqv [(intI f hf ha hr).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by
    simp only [RE.ev]; qeqA)) (R.add_le_add (R.le_refl _) n)

/-- **One half**: `Re∫_0^X|k|² ≤ e·T` when `|k|² = |K|²` on `[0, X]`, `εX/2 ≤ 1`, `X < S₀`. -/
theorem M2_half {k K : R → Cx} {M M' : Nat} {ωk ω2 ωw : Nat → Nat} (e : Nat)
    (hkk : UCI (fun u => k u * conj (k u)) M' ωk) (hK : UCI (fun u => K u * conj (K u)) M ω2)
    (hKw : UCI (fun u => ofR (wv e u) * (K u * conj (K u))) M ωw)
    (hwe : ∀ x y, R.Eqv x y → Eqv (ofR (wv e x) * (K x * conj (K x))) (ofR (wv e y) * (K y * conj (K y))))
    (hM : 1 ≤ M) (X S0 : Nat) (h0X : 0 < X) (hXS : X < S0) (hS0M : S0 ≤ M) (hXM' : X ≤ M')
    (hε : R.Le (R.ofQ (hqe e) * R.ofQ (mq X)) (R.ofQ 1)) {T : R}
    (hT : R.Le (intI _ hKw (zero_abs_le M) (mq_abs_le' hS0M)).re T)
    (heq : ∀ q, Q.Le 0 q → Q.Le q (mq X) → Eqv (k (R.ofQ q) * conj (k (R.ofQ q))) (K (R.ofQ q) * conj (K (R.ofQ q)))) :
    R.Le (intI _ hkk (zero_abs_le M') (mq_abs_le' hXM')).re (R.ofQ (mq eN1) * T) := by
  have hXM : X ≤ M := by omega
  have c1 := intI_congr_on hkk hK (zero_abs_le M') (mq_abs_le' hXM') (zero_abs_le M) (mq_abs_le' hXM) (ofInt_nonneg _) heq
  have hc := uci_cmul (ofR (R.ofQ (mq eN1))) hKw
  have c2 := intI_re_mono' hK hc hM (zero_abs_le M) (mq_abs_le' hXM) (ofInt_nonneg _) fun u h1 h2 => by
    have hu : R.Le (R.ofQ (hqe e) * u) (R.ofQ 1) := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (hqe_nn e)) h2) hε
    refine R.le_trans (K_le_wv e hu (K u)) (R.le_of_eqv ?_)
    exact RE.eqv [(ofR (wv e u) * (K u * conj (K u))).re, (ofR (wv e u) * (K u * conj (K u))).im]
      (e1 := .mul (.const (mq eN1)) (.var 0)) (e2 := .add (.mul (.const (mq eN1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      fun _ => by simp only [RE.ev]; qeqA
  have c3 := intI_re_cmul _ hKw hc (zero_abs_le M) (mq_abs_le' hXM)
  have c4 := intI_sub_le0 hKw hwe hM (zero_abs_le M) (mq_abs_le' hXM) (mq_abs_le' hS0M) (mq_lt h0X) (mq_lt hXS)
    (fun y _ _ => re_ofR_sq_nonneg _ (wv_nonneg e y) (K y))
  exact R.le_of_eqv_of_le c1.1 (R.le_trans c2 (R.le_of_eqv_of_le c3 (R.mul_le_mul_left' (mq_nn _) (R.le_trans c4 hT))))

/-- The clamped kernel with no multiplier. -/
abbrev kK (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
    (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
    (yq : Q) (c θ : Nat → Nat → R) (N S : Nat) (u : R) : Cx :=
  Kmol A hy0 hcos yq c θ N (clM S u)

section M2s
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hH hm hA hy1 in
/-- **`Re∫_{−S}^{S}|K(clamp x)|² ≤ e(T⁻ + T⁺)`.** -/
theorem M2_split (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (β : Nat → R) (N : Nat) {Rb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (e S S0 SK : Nat) (h0S : 0 < S) (hSS0 : S < S0) (hS0K : S0 ≤ SK)
    (hSKA : SK + Rb ≤ A') (h1K : 1 ≤ SK) (hε : R.Le (R.ofQ (hqe e) * R.ofQ (mq S)) (R.ofQ 1)) {M : Nat} (hSM : S ≤ M)
    {ωk : Nat → Nat}
    (hkk : UCI (fun u => kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S u *
      conj (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S u)) M ωk) {Tp Tn : R}
    (hTp : R.Le (intI _ (uci_mulB (rexp_uci' (-(hqe e)) h1K)
      (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hSKA)))
        (zero_abs_le SK) (mq_abs_le' hS0K)).re Tp)
    (hTn : R.Le (intI _ (uci_mulB (rexp_uci' (-(hqe e)) h1K)
      (uci_sqB (Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol β) (fun a b => θab a b) N hθ hSKA)))
        (zero_abs_le SK) (mq_abs_le' hS0K)).re Tn) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re (R.ofQ (mq eN1) * Tn + R.ofQ (mq eN1) * Tp) := by
  have hKp := Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol β) (fun a b => θab a b) N hθ hSKA
  have hKn := Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol β) (fun a b => θab a b) N hθ hSKA
  have hSA : S + Rb ≤ A' := by omega
  have hkresp : ∀ x y : R, R.Eqv x y →
      Eqv (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S x * conj (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S x))
        (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S y * conj (kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S y)) :=
    fun x y e => mulconj_resp (Kmol_resp A hy0 hcos yq _ _ N (R.clampQ_respects _ _ e))
  have hnS : Q.Lt (-(mq S)) 0 := by
    unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega
  have hsp := intI_split hkk hkresp (negmq_abs_le' hSM) (zero_abs_le M) (mq_abs_le' hSM) hnS (mq_lt h0S)
  have hng := intI_negside hkk hkresp hSM
  have hkn := uci_refl0 hkk
  have en : ∀ u : R, R.Eqv (R.ofQ 0 + -u) (-u) := fun u => RE.eqv [u] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun _ => by simp only [RE.ev]; qeqA
  have Mn := M2_half (k := fun u => kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S (R.ofQ 0 + -u))
    (K := Kmol A hy0 hcos (-yq) (cMol β) (fun a b => θab a b) N) e hkn (uci_sqB hKn)
    (uci_mulB (rexp_uci' (-(hqe e)) h1K) (uci_sqB hKn))
    (fun x y h => mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h)))
      (mulconj_resp (Kmol_resp A hy0 hcos (-yq) _ _ N h)))
    h1K S S0 h0S hSS0 hS0K hSM hε hTn (fun q h0q hqS => by
      have h0 := R.ofQ_le h0q
      have h2 := R.ofQ_le hqS
      have l1 : R.Le (R.ofQ (-(mq S))) (R.ofQ 0 + -R.ofQ q) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S)))
        (e2 := .neg (.const (mq S))) fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv (R.eqv_symm (en _))))
      have l2 : R.Le (R.ofQ 0 + -R.ofQ q) (R.ofQ (mq S)) := R.le_trans (R.le_of_eqv (en _)) (R.le_trans (R.neg_le_neg h0)
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
          simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)) (mq_nn S)))
      have hu : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (R.abs_of_nonneg h0) h2
      have hx : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (R.ofQ q + θab a b)) (R.ofQ (mq A')) := fun a b ha hb =>
        R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu (hθ a b ha hb))
          (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
      exact mulconj_resp (eqv_trans (Kmol_resp A hy0 hcos yq _ _ N (R.eqv_trans (R.clampQ_eqv l1 l2) (en _)))
        (Kmol_negM A hy0 hcos hy hm hA hy1 yq hyq' β N _ hx)))
  have Mp := M2_half (k := kK A hy0 hcos yq (cMol β) (fun a b => θab a b) N S)
    (K := Kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N) e hkk (uci_sqB hKp)
    (uci_mulB (rexp_uci' (-(hqe e)) h1K) (uci_sqB hKp))
    (fun x y h => mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h)))
      (mulconj_resp (Kmol_resp A hy0 hcos yq _ _ N h)))
    h1K S S0 h0S hSS0 hS0K hSM hε hTp (fun q h0q hqS => mulconj_resp (Kmol_resp A hy0 hcos yq _ _ N (R.clampQ_eqv
      (R.ofQ_le (Q.le_trans (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; omega) h0q)) (R.ofQ_le hqS))))
  exact R.le_of_eqv_of_le hsp.1 (R.add_le_add (R.le_of_eqv_of_le hng.1 Mn) Mp)

include hy hH hm hA hy1 in
/-- **The second moment for the mollified kernel**: `Re∫_{−S}^{S}|K(clamp x)|² ≤ 2e((e+1)U + V)`. -/
theorem M2_mol (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (η : Q) (N N1 : Nat) {Rb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb))) (e : Nat) (he : 1 ≤ e) (S S0 L : Nat) (h0S : 0 < S)
    (hSS0 : S < S0) (hS0K : S0 < 4 * (L + 1)) (hSKA : 4 * (L + 1) + Rb ≤ A') (hS02 : 2 * Rb ≤ S0)
    (hS7 : 7 * Rb + 5 ≤ 4 * (L + 1)) {MA : Nat} (hSMA : 4 * (L + 1) + (Rb + 1) ≤ MA) (hMA : MA ≤ A)
    {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq))) (hℓc0 : R.Le ℓc (R.ofQ 0))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))))
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1) {Bk Sb : R}
    (hBkp : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hBkn : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f (-yq) (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos (-yq) (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hSb : R.Le (R.abs (Seps (invSucc e) η N)) Sb) (hε : R.Le (R.ofQ (hqe e) * R.ofQ (mq S)) (R.ofQ 1))
    {M : Nat} (hSM : S ≤ M) {ωk : Nat → Nat}
    (hkk : UCI (fun u => kK A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N S u *
      conj (kK A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N S u)) M ωk) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re
      (R.ofQ (mq 2) * (R.ofQ (mq eN1) * (R.ofQ (mq (e + 1)) * thU Bk ℓc η N (4 * (L + 1)) Sb +
        thV Bk η N N1 S0 (4 * (L + 1)) Rb))) := by
  have h1K : 1 ≤ 4 * (L + 1) := by omega
  have h1S0 : 1 ≤ S0 := by omega
  have hKp := Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol (betaM η N)) (fun a b => θab a b) N hθ hSKA
  have hKn := Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol (betaM η N)) (fun a b => θab a b) N hθ hSKA
  have ecos : R.Eqv (R.cos (R.ofQ (-yq))) (R.cos (R.ofQ yq)) :=
    R.eqv_trans (R.cos_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.cos_neg _)
  have hℓc' : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ (-yq))) :=
    R.eqv_trans hℓc (R.mul_respects (R.eqv_refl _) (R.eqv_symm ecos))
  have hcy' : R.Le (R.ofQ 0) (R.cos (R.ofQ (-yq))) := R.le_trans hcy (R.le_of_eqv (R.eqv_symm ecos))
  have hsy' : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ (-yq)))) := R.le_trans hsy (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.sin_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.sin_neg _))) (R.abs_neg_eqv _))))
  have Tp := K_theta' A hy0 hcos e he yq hℓc hcy hsy η N N1 hS02 h1S0 hS0K hS7 hSMA hMA hℓb hℓ0 hRp hKp hBkp
  have Tn := K_theta' A hy0 hcos e he (-yq) hℓc' hcy' hsy' η N N1 hS02 h1S0 hS0K hS7 hSMA hMA hℓb hℓ0 hRp hKn hBkn
  have Mb := M2_split A hy0 hcos hy hH hm hA hy1 yq hyq hyq' (betaM η N) N hθ e S S0 (4 * (L + 1)) h0S hSS0
    (Nat.le_of_lt hS0K) hSKA h1K hε hSM hkk Tp Tn
  have sp := thR_split e Bk ℓc η N N1 S0 (4 * (L + 1)) Rb hℓc0 hSb
  have hc := mq_nn eN1
  refine R.le_trans Mb (R.le_trans (R.add_le_add (R.mul_le_mul_left' hc sp) (R.mul_le_mul_left' hc sp)) (R.le_of_eqv ?_))
  generalize R.ofQ (mq (e + 1)) * thU Bk ℓc η N (4 * (L + 1)) Sb + thV Bk η N N1 S0 (4 * (L + 1)) Rb = X
  exact RE.eqv [R.ofQ (mq eN1), X] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA

end M2s

end Cx

end TDLean.Constructive
