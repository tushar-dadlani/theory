import TDLean.Millennium.BSDeTheta1
import TDLean.Millennium.BSDnTheta3
import TDLean.Millennium.BSDeCoeff

/-!
# `L(E_{2p}, s)` and `L(E_{2pq}, s)`: entire continuation and functional equation (root number `+1`),
unconditionally, choice-free

For a prime `p ≡ 1 (mod 4)` (`M = p`, `χ = χ_p`) and distinct primes `p, q ≡ 1 (mod 4)` (`M = pq`,
`χ = χ_pχ_q`):

* **`termN2`**, `cGL2_eq_tcP`: the lattice coefficient of `T2GN M χ` is `χ₈(n) χ(n mod M) tcP n`
  (on a primary `x + yi`, `χ₈(x² + y²) = (−1)^{y/2}`, from `x² ≡ 1`, `y² ≡ 0, 4 (mod 8)`), so
  `c2P p (m+1) = cUP (4p) (T2GN p χ_p) (m+1)` (`c2P_eq_L`) and `c2PQ_eq_L`;
* `rhat2P`, `scale2P`: the mod-`p` inputs of `Cx.LatG2N_transform` for `χ_p` (from `rhatP`, `leg_scaleP`);
  for `χ_{pq}` they are `rhatPQ`, `scalePQ`; so **`LatPoisson2P`**, **`LatPoisson2PQ`**;
* **`ThetaFE2P`**, **`ThetaFE2PQ`**: `ThetaFEPE (sc2 M) 1 c hc` (root number `sgnP M = 1` for `M ≡ 1 mod 4`);
* **`L_W2p_cf`**, **`L_W2pq_cf`**: `Λ(w) = I(w) + I(2 − w)` (`LamE2P`, `LamE2PQ`) is entire,
  `Λ(2 − w) = Λ(w)`, and `Λ(w) = e^{−w(lB − ℓ)} Γ(w) Σ aₙ(E) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`, with
  `ℓ = log M + (1/2) log 2` and `aₙ(E) = c(n)` (`CF.c2P_eq_aN`, `CF.c2PQ_eq_aN`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## Squares mod 8 -/

theorem sq8_aux : ∀ r : Nat, r < 8 →
    ((r : Int) * r) % 8 = (if r % 2 = 1 then 1 else if r % 4 = 0 then 0 else 4) := by decide

theorem sq8E (x : Int) :
    (x * x) % 8 = (if (x % 8).toNat % 2 = 1 then 1 else if (x % 8).toNat % 4 = 0 then 0 else 4) := by
  have h8 : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have hm : (x * x) % 8 = ((x % 8) * (x % 8)) % 8 := Int.mul_emod _ _ _
  have k := sq8_aux (x % 8).toNat (by omega)
  rw [Int.toNat_of_nonneg h8] at k
  rw [hm, k]

theorem sq8_odd {x : Int} (h : x % 2 = 1) : (x * x) % 8 = 1 := by
  rw [sq8E, if_pos (by omega)]

theorem sq8_zero {y : Int} (h : y % 4 = 0) : (y * y) % 8 = 0 := by
  rw [sq8E, if_neg (by omega), if_pos (by omega)]

theorem sq8_two {y : Int} (h : y % 4 = 2) : (y * y) % 8 = 4 := by
  rw [sq8E, if_neg (by omega), if_neg (by omega)]

/-! ## The coefficients are the lattice coefficients -/

theorem termN2 (M : Nat) (χ : Nat → Int) (n : Nat) (hM : 0 < M) (x y : Int) :
    (if x * x + y * y = (n : Int) then
      T2GN M χ (x % (4 * M : Nat)).toNat (y % (4 * M : Nat)).toNat * x else 0) =
      CF.chi8 n * χ (n % M) * CF.tcQw n (fun x _ => x) x y := by
  unfold CF.tcQw
  have hN4 : 0 < 4 * M := by omega
  have d4 : ((4 : Nat) : Int) ∣ ((4 * M : Nat) : Int) := ⟨M, by push_cast; ring⟩
  have dp : ((M : Nat) : Int) ∣ ((4 * M : Nat) : Int) := ⟨4, by push_cast; ring⟩
  have ha4 := toNat_mod_dvdP x (4 * M) 4 hN4 d4
  have hb4 := toNat_mod_dvdP y (4 * M) 4 hN4 d4
  have hap := toNat_mod_dvdP x (4 * M) M hN4 dp
  have hbp := toNat_mod_dvdP y (4 * M) M hN4 dp
  generalize (x % (4 * M : Nat)).toNat = a at ha4 hap ⊢
  generalize (y % (4 * M : Nat)).toNat = b at hb4 hbp ⊢
  by_cases hN : x * x + y * y = (n : Int)
  · rw [if_pos hN]
    have hN2 : x ^ 2 + y ^ 2 = (n : Int) := by rw [← hN]; ring
    unfold T2GN P2E CGN
    rw [sqmodP M n hM x y a b hap hbp hN]
    push_cast at ha4 hb4
    by_cases hp : y % 2 = 0 ∧ (x + y) % 4 = 1
    · have c1 : a % 4 % 2 = 1 := by have := hp.1; have := hp.2; omega
      have c2 : b % 4 % 2 = 0 := by have := hp.1; have := hp.2; omega
      have c3 : (a % 4 + b % 4) % 4 = 1 := by have := hp.1; have := hp.2; omega
      rw [if_pos (show a % 4 % 2 = 1 ∧ b % 4 % 2 = 0 ∧ (a % 4 + b % 4) % 4 = 1 from ⟨c1, c2, c3⟩),
        if_pos (show y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int) from ⟨hp.1, hp.2, hN2⟩)]
      have hx : x % 2 = 1 := by have := hp.1; have := hp.2; omega
      have kx := sq8_odd hx
      have hn8 : (n : Int) % 8 = (x * x % 8 + y * y % 8) % 8 := by rw [← hN, Int.add_emod]
      unfold CF.chi8 CF.chi8r
      by_cases h4 : y % 4 = 0
      · have ky := sq8_zero h4
        have hb : b % 4 % 4 = 0 := by omega
        have hn : n % 8 = 1 := by omega
        rw [if_pos hb, hn, if_pos (by decide : (1 = 1 ∨ 1 = 7))]
      · have h42 : y % 4 = 2 := by have := hp.1; omega
        have ky := sq8_two h42
        have hb : ¬ b % 4 % 4 = 0 := by omega
        have hn : n % 8 = 5 := by omega
        rw [if_neg hb, hn, if_neg (by decide : ¬ (5 = 1 ∨ 5 = 7)), if_pos (by decide : (5 = 3 ∨ 5 = 5))]
    · have c : ¬ (a % 4 % 2 = 1 ∧ b % 4 % 2 = 0 ∧ (a % 4 + b % 4) % 4 = 1) := fun h => by
        have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
        exact hp ⟨by omega, by omega⟩
      rw [if_neg c, if_neg (fun h => hp ⟨h.1, h.2.1⟩)]
      ring
  · rw [if_neg hN]
    have hN2 : ¬ (y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)) := fun h =>
      hN (by rw [← h.2.2]; ring)
    rw [if_neg hN2, Int.mul_zero]

/-- The lattice coefficient of the table `T2GN M χ`. -/
def cGL2 (M : Nat) (χ : Nat → Int) (n : Nat) : Int :=
  chIsum (fun i => chIsum (fun j =>
    if ((i : Int) - n) * ((i : Int) - n) + ((j : Int) - n) * ((j : Int) - n) = (n : Int)
    then T2GN M χ (((i : Int) - n) % (4 * M : Nat)).toNat (((j : Int) - n) % (4 * M : Nat)).toNat
      * ((i : Int) - n)
    else 0) (2 * n + 1))
    (2 * n + 1)

theorem cGL2_eq (M : Nat) (χ : Nat → Int) (n : Nat) : cGL2 M χ n = cUP (4 * M) (T2GN M χ) n := rfl

theorem cGL2_eq_tcP {M : Nat} (χ : Nat → Int) (hM : 0 < M) (n : Nat) :
    cGL2 M χ n = CF.chi8 n * χ (n % M) * CF.tcP n := by
  unfold cGL2 CF.tcP CF.tcBox
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun i _ => ?_
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun j _ => ?_
  exact termN2 M χ n hM _ _

/-- **`c2P p (m+1)` is the lattice coefficient of `T2GN p χ_p`.** -/
theorem c2P_eq_L {p : Nat} (hp0 : 0 < p) (m : Nat) :
    CF.c2P p (m + 1) = cUP (4 * p) (T2GN p (chiP p)) (m + 1) := by
  rw [← cGL2_eq, cGL2_eq_tcP _ hp0]
  unfold CF.c2P
  rw [CF.aN_W32_eq _ (Nat.succ_pos m), CF.thetaCoeff_eq_tcP]

/-- **`c2PQ p q (m+1)` is the lattice coefficient of `T2GN (pq) χ_{pq}`.** -/
theorem c2PQ_eq_L {p q : Nat} (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (m : Nat) :
    CF.c2PQ p q (m + 1) = cUP (4 * (p * q)) (T2GN (p * q) (chiPQN p q)) (m + 1) := by
  rw [← cGL2_eq, cGL2_eq_tcP _ (Nat.mul_pos (by omega) (by omega))]
  unfold CF.c2PQ chiPQN
  rw [CF.aN_W32_eq _ (Nat.succ_pos m), CF.thetaCoeff_eq_tcP, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩,
    Nat.mod_mod_of_dvd _ ⟨p, Nat.mul_comm p q⟩]

theorem chi8_bd (n : Nat) : (CF.chi8 n).natAbs ≤ 1 := by
  unfold CF.chi8 CF.chi8r
  by_cases h1 : n % 8 = 1 ∨ n % 8 = 7
  · rw [if_pos h1]; decide
  · rw [if_neg h1]
    by_cases h3 : n % 8 = 3 ∨ n % 8 = 5
    · rw [if_pos h3]; decide
    · rw [if_neg h3]; decide

/-- `|c2P p (m+1)| ≤ 6(m+1)`. -/
theorem c2P_bd {p : Nat} (hp0 : 0 < p) : CBd (CF.c2P p) 6 := fun m => by
  rw [show CF.c2P p (m + 1) = CF.chi8 (m + 1) * cP p (m + 1) by unfold CF.c2P cP; ring, Int.natAbs_mul]
  have := Nat.mul_le_mul (chi8_bd (m + 1)) (cP_bd (p := p) hp0 m)
  rw [Nat.one_mul] at this
  exact this

/-- `|c2PQ p q (m+1)| ≤ 6(m+1)`. -/
theorem c2PQ_bd {p q : Nat} (hp0 : 0 < p) : CBd (CF.c2PQ p q) 6 := fun m => by
  rw [show CF.c2PQ p q (m + 1) = CF.chi8 (m + 1) * CF.cPQ p q (m + 1) by unfold CF.c2PQ CF.cPQ; ring,
    Int.natAbs_mul]
  have := Nat.mul_le_mul (chi8_bd (m + 1)) (cPQ_bd (p := p) (q := q) hp0 m)
  rw [Nat.one_mul] at this
  exact this

/-! ## The lattice Poisson identities -/

theorem rhat2P (q : Nat) (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (K L : Nat) :
    Eqv (esum (fun v => esum (fun w => fBN q (chiP (q + 1)) K L v w) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * chiP (q + 1) ((K * K + L * L) % (q + 1)))) := by
  have h := rhatP q hp h3 K L
  have e := CF.leg_chiP hp h3 (K * K + L * L)
  rw [show (K : Int) ^ 2 + (L : Int) ^ 2 = ((K * K + L * L : Nat) : Int) by push_cast; ring, e] at h
  exact h

theorem scale2P (q : Nat) (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (k l : Nat) :
    chiP (q + 1) (((c4P q * k) * (c4P q * k) + (c4P q * l) * (c4P q * l)) % (q + 1)) =
      chiP (q + 1) ((k * k + l * l) % (q + 1)) := by
  rw [← leg_scaleP hp h3 k l, ← CF.leg_chiP hp h3]
  congr 1; push_cast; ring

/-- **The lattice Poisson identity of `E_{2p}`**, sign `sgnP p`. -/
theorem LatPoisson2P {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : LatPoisson2N p (chiP p) (sgnP p) := fun u => by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : q % 2 = 0 := by have := CF.prime_odd hp h3; omega
  exact LatG2N_transform q (chiP (q + 1)) hq (rhat2P q hp h3) (scale2P q hp h3) u

/-- **The lattice Poisson identity of `E_{2pq}`**, sign `sgnP (pq)`. -/
theorem LatPoisson2PQ {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : p ≠ q) : LatPoisson2N (p * q) (chiPQN p q) (sgnP (p * q)) := fun u => by
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  obtain ⟨S, rfl⟩ : ∃ S, q = S + 1 := ⟨q - 1, by omega⟩
  obtain ⟨q0, h0⟩ := pq_predN hp3 hq3
  have hodd : q0 % 2 = 0 := by
    have h1 := CF.prime_odd hp hp3
    have h2 := CF.prime_odd hq hq3
    have : ((P + 1) * (S + 1)) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
    omega
  have T := LatG2N_transform q0 (chiPQN (P + 1) (S + 1)) hodd (rhatPQ hp hq hp3 hq3 hpq h0)
    (scalePQ hp hq hp3 hq3 h0 hodd) u
  rw [h0] at T
  exact T

/-! ## The theta transformations and the continuations -/

/-- **The theta transformation of `E_{2p}`** (root number `+1`), `p ≡ 1 (mod 4)` prime. -/
theorem ThetaFE2P {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 1) :
    ThetaFEPE (sc2 p (by have := hp.1; omega)) 1 (CF.c2P p) (c2P_bd (by have := hp.1; omega)) := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  have h := Phi2_feq (M := p) h3 (chiP_bd p) (LatPoisson2P hp h3) (c2P_eq_L (by omega))
    (c2P_bd (p := p) (by omega))
  rw [show sgnP p = 1 by unfold sgnP; rw [if_pos h4]] at h
  exact h

/-- **The theta transformation of `E_{2pq}`** (root number `+1`), `p ≠ q` primes `≡ 1 (mod 4)`. -/
theorem ThetaFE2PQ {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1)
    (hpq : p ≠ q) :
    ThetaFEPE (sc2 (p * q) (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega))) 1
      (CF.c2PQ p q) (c2PQ_bd (by have := hp.1; omega)) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq3 : 3 ≤ q := by have := hq.1; omega
  have h := Phi2_feq (M := p * q) (Nat.le_trans hp3 (Nat.le_mul_of_pos_right p (by omega)))
    (chiPQN_bd p q) (LatPoisson2PQ hp hq hp3 hq3 hpq) (c2PQ_eq_L hp3 hq3) (c2PQ_bd (p := p) (q := q) (by omega))
  rw [show sgnP (p * q) = 1 by unfold sgnP; rw [if_pos (by rw [Nat.mul_mod, hp4, hq4])]] at h
  exact h

/-- **`Λ_{2p}`**, the tower's completed `L`-function of `y² = x³ − (2p)²x` (root number `+1`). -/
abbrev LamE2P (p : Nat) (h1 : 1 ≤ p) : Cx → Cx :=
  LamPE (sc2 p h1) 1 (CF.c2P p) (c2P_bd (by omega))

/-- **`Λ_{2pq}`**, the tower's completed `L`-function of `y² = x³ − (2pq)²x` (root number `+1`). -/
abbrev LamE2PQ (p q : Nat) (h1 : 1 ≤ p * q) (hp1 : 1 ≤ p) : Cx → Cx :=
  LamPE (sc2 (p * q) h1) 1 (CF.c2PQ p q) (c2PQ_bd (by omega))

/-- **`L(y² = x³ − (2p)²x, s)`: coefficients, entire continuation and functional equation (root number
`+1`), for every prime `p ≡ 1 (mod 4)`, unconditionally.** -/
theorem L_W2p_cf {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 1) :
    (∀ m, CF.c2P p (m + 1) = CF.aN (CF.Wp (2 * p)) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamE2P p (by have := hp.1; omega) w)) ∧
    (∀ w : Cx, Eqv (LamE2P p (by have := hp.1; omega) (two + -w)) (ofZ 1 * LamE2P p (by have := hp.1; omega) w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamE2P p (by have := hp.1; omega) w)
        ((exp (-(w * ofR (lB + -(sc2 p (by have := hp.1; omega)).ℓ))) * Gam 1 S w (zstripB hσ) hS) *
          LB (CF.c2P p) (c2P_bd (by have := hp.1; omega)) hσ) :=
  ⟨CF.c2P_eq_aN hp h4, LamP_continuationE _ 1 _ _ rfl (ThetaFE2P hp h4)⟩

/-- **`L(y² = x³ − (2pq)²x, s)`: coefficients, entire continuation and functional equation (root number
`+1`), for distinct primes `p, q ≡ 1 (mod 4)`, unconditionally.** -/
theorem L_W2pq_cf {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 1) (hq4 : q % 4 = 1)
    (hpq : p ≠ q) :
    (∀ m, CF.c2PQ p q (m + 1) = CF.aN (CF.Wp (2 * (p * q))) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamE2PQ p q (Nat.mul_pos (by have := hp.1; omega)
      (by have := hq.1; omega)) (by have := hp.1; omega) w)) ∧
    (∀ w : Cx, Eqv (LamE2PQ p q (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega))
        (by have := hp.1; omega) (two + -w))
      (ofZ 1 * LamE2PQ p q (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega))
        (by have := hp.1; omega) w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamE2PQ p q (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega))
          (by have := hp.1; omega) w)
        ((exp (-(w * ofR (lB + -(sc2 (p * q) (Nat.mul_pos (by have := hp.1; omega)
          (by have := hq.1; omega))).ℓ))) * Gam 1 S w (zstripB hσ) hS) *
          LB (CF.c2PQ p q) (c2PQ_bd (by have := hp.1; omega)) hσ) :=
  ⟨CF.c2PQ_eq_aN hp hq hp4 hq4, LamP_continuationE _ 1 _ _ rfl (ThetaFE2PQ hp hq hp4 hq4 hpq)⟩

end TDLean.Millennium.BSD.MCx
