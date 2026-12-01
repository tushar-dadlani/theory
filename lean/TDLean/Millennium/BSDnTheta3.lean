/-
  TDLean.Millennium.BSDnTheta3 -- **the theta transformation of `E_{pq} : y² = x³ − (pq)²x`, unconditionally**,
  for distinct primes `p, q ≡ 3 (mod 4)` (root number `+1` needs `p, q ≡ 3 mod 8`), choice-free.

  With `χ_{pq} = Cx.chiPQN p q` (Jacobi symbol) and `M = pq`:
  * **`LatPQ_transform`**: the lattice Poisson identity `LatPoissonN (pq) χ_{pq} (sgnP (pq))`, from
    `Cx.LatGN_transform` with the CRT inputs `Cx.rhatPQ`, `Cx.scalePQ`;
  * `chiPQN_bd`, `chiMul2PQ`: `|χ_{pq}| ≤ 1` and `χ_{pq}(2n) = χ_{pq}(2) χ_{pq}(n)`;
  * `cPQ_eq_L`: `cPQ p q (m+1) = cUP (4pq) (TGN (pq) χ_{pq}) (m+1)` (the lattice coefficient is
    `χ_{pq}(n) tcP n`, Hecke's `aₙ(32a2) = tcP n`);
  * **`ThetaFEPQ_holds`**: `MCx.ThetaFEPQ p q` for `p ≡ q ≡ 3 (mod 8)`, `p ≠ q` (root number
    `sgnP(pq) χ_{pq}(2) = 1`);
  * **`L_Wpq_cf`**: the entire continuation and functional equation of `L(E_{pq}, s)`, unconditionally.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDnTheta2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The lattice Poisson identity for `χ_{pq}` -/

theorem pq_predN {p q : Nat} (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) : ∃ q0, q0 + 1 = p * q :=
  ⟨p * q - 1, by have : 1 ≤ p * q := Nat.le_trans (show 1 ≤ q by omega) (Nat.le_mul_of_pos_left q (by omega)); omega⟩

/-- **The lattice Poisson identity of `E_{pq}`**, sign `sgnP (pq)`. -/
theorem LatPQ_transform {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : p ≠ q) : LatPoissonN (p * q) (chiPQN p q) (sgnP (p * q)) := fun u => by
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  obtain ⟨S, rfl⟩ : ∃ S, q = S + 1 := ⟨q - 1, by omega⟩
  obtain ⟨q0, h0⟩ := pq_predN hp3 hq3
  have hodd : q0 % 2 = 0 := by
    have h1 := CF.prime_odd hp hp3
    have h2 := CF.prime_odd hq hq3
    have : ((P + 1) * (S + 1)) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
    omega
  have T := LatGN_transform q0 (chiPQN (P + 1) (S + 1)) hodd (rhatPQ hp hq hp3 hq3 hpq h0)
    (scalePQ hp hq hp3 hq3 h0 hodd) u
  rw [h0] at T
  exact T

/-! ## The character -/

theorem chiPQN_bd (p q : Nat) (x : Nat) : (chiPQN p q x).natAbs ≤ 1 := by
  unfold chiPQN
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (chiP_abs _ _) (chiP_abs _ _)) (by decide)

theorem chZN_leg {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (n : Int) :
    chZN (p * q) (chiPQN p q) n = CF.leg p n * CF.leg q n := by
  unfold chZN
  rw [chiPQN_leg hp hq hp3 hq3]
  have hM : (0 : Int) < ((p * q : Nat) : Int) := by
    have : 0 < p * q := Nat.mul_pos (by omega) (by omega)
    omega
  have e : (((n % ((p * q : Nat) : Int)).toNat : Nat) : Int) = n % ((p * q : Nat) : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [e]
  have hd : ∀ r : Nat, (r : Int) ∣ ((p * q : Nat) : Int) → CF.leg r (n % ((p * q : Nat) : Int)) = CF.leg r n :=
    fun r hr => CF.leg_congr r (by
      obtain ⟨c, hc⟩ := hr
      exact ⟨-(c * (n / ((p * q : Nat) : Int))), by
        have := Int.emod_add_ediv n ((p * q : Nat) : Int)
        rw [hc] at this ⊢
        linear_combination this⟩)
  rw [hd p ⟨q, by push_cast; ring⟩, hd q ⟨p, by push_cast; ring⟩]

/-- **`χ_{pq}(2n) = χ_{pq}(2) χ_{pq}(n)`.** -/
theorem chiMul2PQ {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) :
    ChiMul2N (p * q) (chiPQN p q) := fun n => by
  rw [chZN_leg hp hq hp3 hq3, chZN_leg hp hq hp3 hq3, chiPQN_leg hp hq hp3 hq3, CF.leg_mul hp hp3,
    CF.leg_mul hq hq3]
  push_cast; ring

/-! ## The coefficients are the lattice coefficients -/

theorem termN (M : Nat) (χ : Nat → Int) (n : Nat) (hM : 0 < M) (x y : Int) :
    (if x * x + y * y = (n : Int) then
      TGN M χ (x % (4 * M : Nat)).toNat (y % (4 * M : Nat)).toNat * x else 0) =
      χ (n % M) * CF.tcQw n (fun x _ => x) x y := by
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
    unfold TGN P41 CGN
    rw [sqmodP M n hM x y a b hap hbp hN]
    push_cast at ha4 hb4
    by_cases hp : y % 2 = 0 ∧ (x + y) % 4 = 1
    · have c1 : a % 4 % 2 = 1 := by have := hp.1; have := hp.2; omega
      have c2 : b % 4 % 2 = 0 := by have := hp.1; have := hp.2; omega
      have c3 : (a % 4 + b % 4) % 4 = 1 := by have := hp.1; have := hp.2; omega
      rw [if_pos ⟨c1, c2, c3⟩, if_pos ⟨hp.1, hp.2, hN2⟩]
      ring
    · have c : ¬ (a % 4 % 2 = 1 ∧ b % 4 % 2 = 0 ∧ (a % 4 + b % 4) % 4 = 1) := fun h => by
        have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
        exact hp ⟨by omega, by omega⟩
      rw [if_neg c, if_neg (fun h => hp ⟨h.1, h.2.1⟩)]
      ring
  · rw [if_neg hN]
    have hN2 : ¬ (y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)) := fun h =>
      hN (by rw [← h.2.2]; ring)
    rw [if_neg hN2, Int.mul_zero]

/-- The lattice coefficient of the table `TGN M χ`. -/
def cGL (M : Nat) (χ : Nat → Int) (n : Nat) : Int :=
  chIsum (fun i => chIsum (fun j =>
    if ((i : Int) - n) * ((i : Int) - n) + ((j : Int) - n) * ((j : Int) - n) = (n : Int)
    then TGN M χ (((i : Int) - n) % (4 * M : Nat)).toNat (((j : Int) - n) % (4 * M : Nat)).toNat
      * ((i : Int) - n)
    else 0) (2 * n + 1))
    (2 * n + 1)

theorem cGL_eq (M : Nat) (χ : Nat → Int) (n : Nat) : cGL M χ n = cUP (4 * M) (TGN M χ) n := rfl

theorem cGL_eq_tcP {M : Nat} (χ : Nat → Int) (hM : 0 < M) (n : Nat) : cGL M χ n = χ (n % M) * CF.tcP n := by
  unfold cGL CF.tcP CF.tcBox
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun i _ => ?_
  rw [← CF.tcS_mul, cs_tcS41]
  refine CF.tcS_congr _ fun j _ => ?_
  exact termN M χ n hM _ _

/-- **`cPQ p q (m+1)` is the lattice coefficient of `TGN (pq) χ_{pq}`.** -/
theorem cPQ_eq_L {p q : Nat} (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (m : Nat) :
    CF.cPQ p q (m + 1) = cUP (4 * (p * q)) (TGN (p * q) (chiPQN p q)) (m + 1) := by
  rw [← cGL_eq, cGL_eq_tcP _ (Nat.mul_pos (by omega) (by omega))]
  unfold CF.cPQ chiPQN
  rw [CF.aN_W32_eq _ (Nat.succ_pos m), CF.thetaCoeff_eq_tcP, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩,
    Nat.mod_mod_of_dvd _ ⟨p, Nat.mul_comm p q⟩]

/-! ## The theta transformation -/

theorem rootPQ_one {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    sgnP (p * q) * chiPQN p q 2 = 1 := by
  unfold sgnP chiPQN
  rw [if_pos (by rw [Nat.mul_mod]; rw [show p % 4 = 3 by omega, show q % 4 = 3 by omega]),
    Nat.mod_eq_of_lt (show 2 < p by omega), Nat.mod_eq_of_lt (show 2 < q by omega),
    CF.chiPQ_two hp hq hp8 hq8]
  rfl

/-- **The theta transformation of `E_{pq}` holds** (root number `+1`), for distinct primes `p, q ≡ 3 (mod 8)`. -/
theorem ThetaFEPQ_holds {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) : ThetaFEPQ p q (by omega) := by
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have h := PhiN_feq (M := p * q) (χ := chiPQN p q)
    (Nat.le_trans hp3 (Nat.le_mul_of_pos_right p (by omega))) (chiPQN_bd p q)
    (chiMul2PQ hp hq hp3 hq3) (LatPQ_transform hp hq hp3 hq3 hpq) (cPQ_eq_L hp3 hq3)
    (cPQ_bd (p := p) (q := q) (by omega))
  rw [rootPQ_one hp hq hp8 hq8] at h
  exact h

/-- **`L(y² = x³ − (pq)²x, s)`: coefficients, entire continuation and functional equation (root number
`+1`), for distinct primes `p, q ≡ 3 (mod 8)`, unconditionally.** -/
theorem L_Wpq_cf {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) :
    (∀ m, CF.cPQ p q (m + 1) = CF.aN (CF.Wp (p * q)) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamPQ p q (by omega) w)) ∧
    (∀ w : Cx, Eqv (LamPQ p q (by omega) (two + -w)) (ofZ 1 * LamPQ p q (by omega) w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamPQ p q (by omega) w)
        ((exp (-(w * ofR (lB + -R.lnat (p * q - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (CF.cPQ p q) (cPQ_bd (by omega)) hσ) :=
  L_Wpq_cf_of_theta hp hq (by omega) (by omega) (ThetaFEPQ_holds hp hq hp8 hq8 hpq)

end TDLean.Millennium.BSD.MCx
