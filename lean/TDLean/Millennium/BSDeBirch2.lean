import TDLean.Millennium.BSDeBirch1

/-!
# Birch's formula for `L(E_{2p}, 1)` and `L(E_{2pq}, 1)`, unconditionally, choice-free

With `χ = χ₈χ_p` (resp. `χ₈χ_pχ_q`), primitive of conductor `N = 8p` (resp. `8pq`), and Birch's Gaussian
integer sum
  **`S2P p = Σ_{a<8p} χ(a) κ(4a/8p)`**, **`S2PQ p q = Σ_{a<8pq} χ(a) κ(4a/8pq)`** (`K41.kappa`, computable),
* **`birch2P`**: `τ · (e^{lB − log N} e^{d}) · Λ_{2p}(1) = S2P p · Φ̂`, where `d = log N − ℓ ≥ 0`
  (`ℓ = log p + (1/2) log 2`, `sc2`), `τ` the Gauss sum of `χ` (`gauss8m_xy`), `Λ_{2p} = LamE2P`, and
  `Φ̂ = e^{lB} Λ_{32}(1)` with `Re Φ̂ ≥ 1/4`. Proof: the fold `P_ℓ(−u) + P_ℓ(u) = 2P_ℓ(0)` from `ThetaFE2P`
  (`PZ41_fold`), moved to the scale `log N = ℓ + d` by `PZ41_shift`, is the fold of `birchGs` about `d`;
  `Λ(1) = 2I(1) = 2P_ℓ(0)` (`IvCP_one_PZE`);
* **`LamE2P_one_apart`**: `S2P p ≠ 0 → Λ_{2p}(1)` apart from `0`;
* the same for `2pq`: **`birch2PQ`**, **`LamE2PQ_one_apart`**.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## Birch's sums -/

/-- The character `χ₈χ_p` mod `8p`. -/
def chi2P (p a : Nat) : Int := CF.chi8 a * chiP p a

/-- The character `χ₈χ_pχ_q` mod `8pq`. -/
def chi2PQ (p q a : Nat) : Int := CF.chi8 a * chiN p q a

/-- `Σ_{a=1}^{k} χ(a) κ(4a/n)` for a table `χ`. -/
def S2sum (χ : Nat → Int) (n : Nat) : Nat → K41.GI
  | 0 => (0, 0)
  | k + 1 => let s := S2sum χ n k; let c := K41.kappa (k + 1) n
    (s.1 + χ (k + 1) * c.1, s.2 + χ (k + 1) * c.2)

/-- **Birch's sum of `E_{2p}`**: `Σ_{a<8p} χ₈(a)(a/p) κ(4a/8p)`. -/
def S2P (p : Nat) : K41.GI := S2sum (chi2P p) (8 * p) (8 * p - 1)

/-- **Birch's sum of `E_{2pq}`**: `Σ_{a<8pq} χ₈(a)(a/p)(a/q) κ(4a/8pq)`. -/
def S2PQ (p q : Nat) : K41.GI := S2sum (chi2PQ p q) (8 * (p * q)) (8 * (p * q) - 1)

theorem S2sum_esum (χ : Nat → Int) (h0 : χ 0 = 0) (n : Nat) : ∀ m,
    Eqv (gZ41 (S2sum χ n m)) (esum (fun a => ofZ (χ a) * gZ41 (K41.kappa a n)) (m + 1))
  | 0 => by
    show Eqv (gZ41 (0, 0)) (ofR (R.ofQ 0) + ofZ (χ 0) * gZ41 (K41.kappa 0 n))
    rw [h0]
    exact ⟨RE.eqv [(gZ41 (K41.kappa 0 n)).re, (gZ41 (K41.kappa 0 n)).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        fun v => by qrc,
      RE.eqv [(gZ41 (K41.kappa 0 n)).re, (gZ41 (K41.kappa 0 n)).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 1)) (.mul (.const 0) (.var 0))))
        fun v => by qrc⟩
  | m + 1 => by
    have ih := S2sum_esum χ h0 n m
    show Eqv (gZ41 ((S2sum χ n m).1 + χ (m + 1) * (K41.kappa (m + 1) n).1,
      (S2sum χ n m).2 + χ (m + 1) * (K41.kappa (m + 1) n).2))
      (esum (fun a => ofZ (χ a) * gZ41 (K41.kappa a n)) (m + 1) + ofZ (χ (m + 1)) * gZ41 (K41.kappa (m + 1) n))
    exact eqv_trans (gZ41_step _ _ _) (add_respects ih (eqv_refl _))

/-! ## Generic assembly -/

theorem chi8_bdZ (a : Nat) : -1 ≤ CF.chi8 a ∧ CF.chi8 a ≤ 1 := by
  have := chi8_bd a; constructor <;> omega

theorem LamPE_one_two (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) :
    Eqv (LamPE sc 1 c hc oneB) (IvCPE sc c hc oneB + IvCPE sc c hc oneB) :=
  add_respects (eqv_refl _) (eqv_trans (oneMulP _) (IvCP_respectsE sc c hc two_one_B))

/-- `1/(2M+1) ≤ e^{−ℓ}` for the scale `sc2 M`. -/
theorem sc2_inv (M : Nat) (h1 : 1 ≤ M) : R.Le (R.ofQ (invSucc (2 * M))) (R.exp (-(sc2 M h1).ℓ)) := by
  show R.Le _ (R.exp (-(R.lnat (M - 1) + R.ofQ (invSucc 1) * R.lnat 1)))
  have e1 : R.Eqv (R.exp (-(R.lnat (M - 1) + R.ofQ (invSucc 1) * R.lnat 1)))
      (R.exp (-R.lnat (M - 1)) * R.exp (-(R.ofQ (invSucc 1) * R.lnat 1))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat (M - 1), R.ofQ (invSucc 1) * R.lnat 1]
      (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qrc))
      (R.exp_add _ _)
  have h2 : R.Le (R.ofQ (invSucc 1)) (R.exp (-(R.ofQ (invSucc 1) * R.lnat 1))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat 1))) (R.exp_mono (R.neg_le_neg (half_leE (R.lnat_nonneg 1))))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e1))
  refine R.le_trans ?_ (rmul_le2 (R.le_of_eqv (R.eqv_symm (R.exp_neg_lnat (M - 1)))) h2
    (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast
  have : ((M - 1 : Nat) : Int) + 1 = M := by omega
  rw [this]; omega

/-- `log N = ℓ + d` and `d ≥ 0` for `N = 8M`, `ℓ = log M + (1/2) log 2`. -/
theorem d8_nonneg (M : Nat) (h1 : 1 ≤ M) :
    R.Le (R.ofQ 0) (R.lnat (8 * M - 1) + -(sc2 M h1).ℓ) := by
  show R.Le _ (R.lnat (8 * M - 1) + -(R.lnat (M - 1) + R.ofQ (invSucc 1) * R.lnat 1))
  have e1 := lnat_add 7 (M - 1)
  rw [show (7 + 1) * (M - 1 + 1) - 1 = 8 * M - 1 by omega] at e1
  have e2 := lnat_add 1 3
  rw [show (1 + 1) * (3 + 1) - 1 = 7 by rfl] at e2
  have h3 := R.lnat_nonneg 3
  have hh := half_leE (R.lnat_nonneg 1)
  refine R.le_trans ?_ (R.le_of_eqv (R.add_respects (R.eqv_trans (R.add_respects e2 (R.eqv_refl _)) e1)
    (R.eqv_refl _)))
  refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.lnat 1, R.lnat 3, R.lnat (M - 1), R.ofQ (invSucc 1) * R.lnat 1]
    (e1 := .add (.add (.var 1) (.add (.var 0) (.neg (.var 3)))) (.const 0))
    (e2 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.add (.var 2) (.var 3)))) fun v => by qrc))
  refine R.le_trans ?_ (le_add_nnE (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add h3 ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 1) * R.lnat 1] (e1 := .const 0)
    (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc)) (R.add_le_add hh (R.le_refl _))

/-- **Birch's formula at a general scale**: if `Λ = LamPE (sc2 M) 1 c hc` has the theta transformation, and `c`
is the `χ`-twist of `32a2` for a character `χ` mod `N = 8M` with the twist identity, then
`τ (e^{lB − log N} e^{d}) Λ(1) = S Φ̂`. -/
theorem birch2Gen {M : Nat} (h1 : 1 ≤ M) (χ : Nat → Int) (hχ : ∀ a, -1 ≤ χ a ∧ χ a ≤ 1) (hχ0 : χ 0 = 0)
    (τ : Cx) (hg : ∀ m, Eqv (gaussG (8 * M - 1) χ m) (ofZ (χ m) * τ)) (c : Nat → Int) {B : Nat} (hcb : CBd c B)
    (hca : ∀ m, c (m + 1) = χ (m + 1) * CF.aN CF.W32 (m + 1)) (S : K41.GI)
    (hS : Eqv (gZ41 S) (esum (fun a => ofZ (χ a) * gZ41 (K41.kappa a (8 * M - 1 + 1))) (8 * M - 1 + 1)))
    (hΘ : ThetaFEPE (sc2 M h1) 1 c hcb) :
    Eqv (τ * ((ofR (R.exp (lB + -R.lnat (8 * M - 1))) * ofR (R.exp (R.lnat (8 * M - 1) + -(sc2 M h1).ℓ))) *
      LamPE (sc2 M h1) 1 c hcb oneB)) (gZ41 S * PhZ41) := by
  set ℓ := (sc2 M h1).ℓ
  set Ln := R.lnat (8 * M - 1)
  set d := Ln + -ℓ
  have hLn : R.Eqv Ln (ℓ + d) := RE.eqv [Ln, ℓ] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qrc
  have hd0 : R.Le (R.ofQ 0) d := d8_nonneg M h1
  have hP : ∀ x, Eqv (PZ41 c hcb Ln x) (ofR (R.exp d) * PZ41 c hcb ℓ (x + -d)) := fun x =>
    eqv_trans (PZ41_respL c hcb hLn x) (PZ41_shift c hcb ℓ d x)
  have hF0 := PZ41_fold hcb ℓ (fun u => eqv_trans (hΘ u) (oneMulP _))
  have hfold : ∀ u, Eqv (PZ41 c hcb Ln (-u) + PZ41 c hcb Ln (u + (d + d)))
      (PZ41 c hcb Ln d + PZ41 c hcb Ln d) := fun u => by
    refine eqv_trans (add_respects (hP _) (hP _)) ?_
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) (PZ41_respects c hcb ℓ (u := -u + -d) (u' := -(u + d))
      (RE.eqv [u, d] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1)))
        fun v => by qrc)))
      (mul_respects (eqv_refl _) (PZ41_respects c hcb ℓ (u := u + (d + d) + -d) (u' := u + d)
      (RE.eqv [u, d] (e1 := .add (.add (.var 0) (.add (.var 1) (.var 1))) (.neg (.var 1)))
        (e2 := .add (.var 0) (.var 1)) fun v => by qrc)))) ?_
    refine eqv_trans (eqv_symm (ldist_alg _ _ _)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (hF0 (u + d))) ?_
    refine eqv_trans (ldist_alg _ _ _) (eqv_symm (add_respects (eqv_trans (hP d) ?_) (eqv_trans (hP d) ?_)))
    · exact mul_respects (eqv_refl _) (PZ41_respects c hcb ℓ (RE.eqv [d] (e1 := .add (.var 0) (.neg (.var 0)))
        (e2 := .const 0) fun v => by qrc))
    · exact mul_respects (eqv_refl _) (PZ41_respects c hcb ℓ (RE.eqv [d] (e1 := .add (.var 0) (.neg (.var 0)))
        (e2 := .const 0) fun v => by qrc))
  have hD : R.Le (R.ofQ 0) (d + d) := R.le_trans hd0 (le_add_nnE hd0)
  have hn : 8 * M - 1 + 1 = 8 * M := by omega
  have hB := birchGs (n := 8 * M - 1) χ hχ hχ0 τ hg c hcb hca S hS (d + d) d hD hfold
  refine eqv_trans ?_ hB
  have hI := IvCP_one_PZE (sc2 M h1) (sc2_inv M h1) c hcb
  have hPd : Eqv (PZ41 c hcb Ln d) (ofR (R.exp d) * IvCPE (sc2 M h1) c hcb oneB) :=
    eqv_trans (hP d) (mul_respects (eqv_refl _) (eqv_trans (PZ41_respects c hcb ℓ (RE.eqv [d]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)) (eqv_symm hI)))
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (LamPE_one_two _ _ _))) ?_
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects hPd hPd))) ?_)
  generalize IvCPE (sc2 M h1) c hcb oneB = I
  exact CE.eqv [τ, ofR (R.exp (lB + -Ln)), ofR (R.exp d), I]
    (e1 := .mul (.var 0) (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3)))))
    (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.add (.var 3) (.var 3)))) (fun v => by cering) (fun v => by cering)

/-! ## `E_{2p}` -/

theorem chiP_mulE {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (a b : Nat) : chiP p (a * b) = chiP p a * chiP p b := by
  rw [← chiP_mod p (a * b), ← CF.leg_chiP hp h3, ← chiP_mod p a, ← CF.leg_chiP hp h3, ← chiP_mod p b,
    ← CF.leg_chiP hp h3]
  push_cast; exact CF.leg_mul hp h3 _ _

theorem chi_prod_bd {a b : Int} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) : -1 ≤ a * b ∧ a * b ≤ 1 := by
  rcases Int.le_total 0 a with h | h
  · constructor
    · have := Int.mul_le_mul_of_nonneg_left hb.1 h; omega
    · have := Int.mul_le_mul_of_nonneg_left hb.2 h; omega
  · constructor
    · have := Int.mul_le_mul_of_nonpos_left h hb.2; omega
    · have := Int.mul_le_mul_of_nonpos_left h hb.1; omega

theorem S2P_esum (p : Nat) (hp1 : 1 ≤ p) :
    Eqv (gZ41 (S2P p)) (esum (fun a => ofZ (chi2P p a) * gZ41 (K41.kappa a (8 * p - 1 + 1))) (8 * p - 1 + 1)) := by
  have h := S2sum_esum (chi2P p) (by unfold chi2P; rw [chiP_zeroP, Int.mul_zero]) (8 * p) (8 * p - 1)
  rw [show 8 * p - 1 + 1 = 8 * p by omega] at h ⊢
  exact h

/-- The Gauss sum of `χ₈χ_p` mod `8p`. -/
def tau2P (p : Nat) : Cx :=
  ofZ (CF.chi8 (7 * (p * p + 3 * p + 3)) * chiP p (((p + 1) / 2) ^ 3)) * (tauGc 7 CF.chi8 * tauGc (p - 1) (chiP p))

theorem gauss2P {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (k : Nat) :
    Eqv (gaussG (8 * p - 1) (chi2P p) k) (ofZ (chi2P p k) * tau2P p) := by
  obtain ⟨M, rfl⟩ : ∃ M, p = M + 1 := ⟨p - 1, by omega⟩
  have hm : (M + 1) % 2 = 1 := CF.prime_odd hp h3
  have hb := bez8 (m := M + 1) hm
  rw [show M + 1 - 1 + 1 = M + 1 by omega] at hb
  have h := gauss8m_xy (M := M) (n := 8 * (M + 1) - 1) hm (by omega) hb (chiP (M + 1)) (chiP_mod (M + 1))
    (chiP_mulE hp h3) (tauGc M (chiP (M + 1))) (gaussP hp h3) k
  exact h

/-- **Birch's formula for `L(E_{2p}, 1)`**, `p ≡ 1 (mod 4)` prime (unconditional):
  `τ_{2p} (e^{lB − log 8p} e^{d}) Λ_{2p}(1) = S2P p · Φ̂`. -/
theorem birch2P {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 1) :
    Eqv (tau2P p * ((ofR (R.exp (lB + -R.lnat (8 * p - 1))) *
      ofR (R.exp (R.lnat (8 * p - 1) + -(sc2 p (by have := hp.1; omega)).ℓ))) *
      LamE2P p (by have := hp.1; omega) oneB)) (gZ41 (S2P p) * PhZ41) := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  exact birch2Gen (M := p) (by omega) (chi2P p) (fun a => chi_prod_bd (chi8_bdZ a) (chiP_bdZp p a))
    (by unfold chi2P; rw [chiP_zeroP, Int.mul_zero]) (tau2P p) (gauss2P hp h3) (CF.c2P p) (c2P_bd (by omega))
    (fun m => by unfold CF.c2P chi2P; rw [chiP_mod]) (S2P p) (S2P_esum p (by omega)) (ThetaFE2P hp h4)

/-- **`S2P p ≠ 0` ⇒ `Λ_{2p}(1)` is apart from `0`**, `p ≡ 1 (mod 4)` prime. -/
def LamE2P_one_apart {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 1) (hS : S2P p ≠ (0, 0)) :
    Apart0 (LamE2P p (by have := hp.1; omega) oneB) := by
  have h := lower_of_birchP (norm_le_cxM _) (birch2P hp h4) (normSPh_geP _ hS)
  exact ⟨_, h⟩

/-! ## `E_{2pq}` -/

theorem S2PQ_esum (p q : Nat) (hpq1 : 1 ≤ p * q) :
    Eqv (gZ41 (S2PQ p q)) (esum (fun a => ofZ (chi2PQ p q a) * gZ41 (K41.kappa a (8 * (p * q) - 1 + 1)))
      (8 * (p * q) - 1 + 1)) := by
  have h := S2sum_esum (chi2PQ p q) (by unfold chi2PQ; rw [chiN_zero, Int.mul_zero]) (8 * (p * q)) (8 * (p * q) - 1)
  rw [show 8 * (p * q) - 1 + 1 = 8 * (p * q) by omega] at h ⊢
  exact h

/-- The Gauss sum of `χ₈χ_pχ_q` mod `8pq`. -/
def tau2PQ (p q : Nat) : Cx :=
  ofZ (CF.chi8 (7 * ((p * q) * (p * q) + 3 * (p * q) + 3)) * chiN p q (((p * q + 1) / 2) ^ 3)) *
    (tauGc 7 CF.chi8 * tauGc (p * q - 1) (chiN p q))

theorem gauss2PQ {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q) (k : Nat) :
    Eqv (gaussG (8 * (p * q) - 1) (chi2PQ p q) k) (ofZ (chi2PQ p q k) * tau2PQ p q) := by
  have hn := pq_posN h3 hq3
  have hm : (p * q - 1 + 1) % 2 = 1 := by
    rw [hn, Nat.mul_mod, CF.prime_odd hp h3, CF.prime_odd hq hq3]
  have hb := bez8 (m := p * q - 1 + 1) hm
  rw [show p * q - 1 + 1 - 1 + 1 = p * q - 1 + 1 by omega] at hb
  have hper : ∀ a, chiN p q (a % (p * q - 1 + 1)) = chiN p q a := fun a => by
    rw [hn]; unfold chiN
    rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.mod_mod_of_dvd _ ⟨p, Nat.mul_comm p q⟩]
  have hmul : ∀ a b, chiN p q (a * b) = chiN p q a * chiN p q b := fun a b => by
    unfold chiN
    rw [chiP_mod, chiP_mod, chiP_mod, chiP_mod, chiP_mod, chiP_mod, chiP_mulE hp h3, chiP_mulE hq hq3]
    ring
  have hg : ∀ j, Eqv (gaussG (p * q - 1) (chiN p q) j) (ofZ (chiN p q j) * tauGc (p * q - 1) (chiN p q)) :=
    gaussN hp hq h3 hq3 (not_dvd_primeN hp hq hpq) (not_dvd_primeN hq hp (Ne.symm hpq)) hn
  have h := gauss8m_xy (M := p * q - 1) (n := 8 * (p * q) - 1) hm (by omega) hb (chiN p q) hper hmul
    (tauGc (p * q - 1) (chiN p q)) hg k
  rw [hn] at h
  exact h

/-- **Birch's formula for `L(E_{2pq}, 1)`**, `p ≠ q` primes `≡ 1 (mod 4)` (unconditional). -/
theorem birch2PQ {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q) :
    Eqv (tau2PQ p q * ((ofR (R.exp (lB + -R.lnat (8 * (p * q) - 1))) *
      ofR (R.exp (R.lnat (8 * (p * q) - 1) + -(sc2 (p * q) (Nat.mul_pos (by have := hp.1; omega)
        (by have := hq.1; omega))).ℓ))) *
      LamE2PQ p q (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)) (by have := hp.1; omega) oneB))
      (gZ41 (S2PQ p q) * PhZ41) := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  have hq3 : 3 ≤ q := by have := hq.1; omega
  exact birch2Gen (M := p * q) (Nat.mul_pos (by omega) (by omega)) (chi2PQ p q)
    (fun a => chi_prod_bd (chi8_bdZ a) (chiN_bd p q a))
    (by unfold chi2PQ; rw [chiN_zero, Int.mul_zero]) (tau2PQ p q) (gauss2PQ hp hq h3 hq3 hpq) (CF.c2PQ p q)
    (c2PQ_bd (by omega)) (fun m => by unfold CF.c2PQ chi2PQ chiN; ring) (S2PQ p q)
    (S2PQ_esum p q (Nat.mul_pos (by omega) (by omega))) (ThetaFE2PQ hp hq hp4 hq4 hpq)

/-- **`S2PQ p q ≠ 0` ⇒ `Λ_{2pq}(1)` is apart from `0`.** -/
def LamE2PQ_one_apart {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1)
    (hpq : p ≠ q) (hS : S2PQ p q ≠ (0, 0)) :
    Apart0 (LamE2PQ p q (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega))
      (by have := hp.1; omega) oneB) := by
  have h := lower_of_birchP (norm_le_cxM _) (birch2PQ hp hq hp4 hq4 hpq) (normSPh_geP _ hS)
  exact ⟨_, h⟩

/-! ## Sanity: `n = 10` -/

theorem S2P_5 : S2P 5 = (16, 0) := by decide +kernel

end TDLean.Millennium.BSD.MCx
