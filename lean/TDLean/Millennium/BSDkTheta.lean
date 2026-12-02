/-
  TDLean.Millennium.BSDkTheta -- **the theta transformation of `E_n : y² = x³ − n²x`, unconditionally**, for
  `n = ∏ ps` a product of distinct primes `≡ 3 (mod 8)` (root number `+1`), choice-free.

  With `χ_n = Cx.chiK ps` (Jacobi symbol) and `M = n`:
  * **`LatK_transform`**: the lattice Poisson identity `LatPoissonN n χ_n (sgnP n)`, from `Cx.LatGN_transform`
    with the inputs `Cx.rhatK`, `Cx.scaleK` (CRT, by induction on the primes);
  * `chiMul2K`: `χ_n(2m) = χ_n(2) χ_n(m)`;
  * `cK_eq_L`: `cK ps (m+1)` is the lattice coefficient `cUP (4n) (TGN n χ_n) (m+1)`;
  * `rootK`: `sgnP(n) χ_n(2) = 1` (`n ≡ 3^k`, `χ_n(2) = (−1)^k`);
  * **`ThetaFEK_holds`**: `MCx.ThetaFEK ps`;
  * **`L_Wk_cf`**: the entire continuation and functional equation of `L(E_n, s)`, unconditionally.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDkCoeff
import TDLean.Millennium.BSDnTheta3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

/-- Products of primes `≡ 3 (mod 8)`. -/
abbrev Mod8Primes (ps : List Nat) : Prop := ∀ p ∈ ps, IsPrime p ∧ p % 8 = 3

theorem oddPrimes_of8 {ps : List Nat} (h : Mod8Primes ps) : OddPrimes ps :=
  fun p hp => ⟨(h p hp).1, by have := (h p hp).2; omega⟩

theorem prod_ge3K {ps : List Nat} (h : Mod8Primes ps) (hne : ps ≠ []) : 3 ≤ ps.prod := by
  obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.prod_cons]
  have h1 : 3 ≤ p := by have := (h p List.mem_cons_self).2; omega
  have h2 : 0 < ps'.prod := CF.prod_posK ps' fun x hx => (h x (List.mem_cons_of_mem _ hx)).1.1
  exact Nat.le_trans h1 (Nat.le_mul_of_pos_right p h2)

/-- **The lattice Poisson identity of `E_n`**, sign `sgnP n`. -/
theorem LatK_transform {ps : List Nat} (hps : OddPrimes ps) (hnd : ps.Pairwise (fun a b => a ≠ b)) :
    LatPoissonN ps.prod (chiK ps) (sgnP ps.prod) := fun u => by
  have hodd : ps.prod % 2 = 1 := CF.prod_oddK ps fun x hx => CF.prime_odd (hps x hx).1 (hps x hx).2
  have hM0 : 0 < ps.prod := by omega
  obtain ⟨q0, h0⟩ : ∃ q0, q0 + 1 = ps.prod := ⟨ps.prod - 1, by omega⟩
  have hq0 : q0 % 2 = 0 := by omega
  have T := LatGN_transform q0 (chiK ps) hq0 (rhatK ps hps hnd q0 h0) (scaleK hps h0 hq0) u
  rw [h0] at T
  exact T

theorem chZK {ps : List Nat} (h0 : 0 < ps.prod) (n : Int) : chZN ps.prod (chiK ps) n = legK ps n := by
  unfold chZN chiK
  have e : (((n % ((ps.prod : Nat) : Int)).toNat : Nat) : Int) = n % ((ps.prod : Nat) : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [e]
  refine legK_congr ps ⟨-(n / ((ps.prod : Nat) : Int)), ?_⟩
  have := Int.emod_add_ediv n ((ps.prod : Nat) : Int)
  linear_combination this

/-- **`χ_n(2m) = χ_n(2) χ_n(m)`.** -/
theorem chiMul2K {ps : List Nat} (hps : OddPrimes ps) : ChiMul2N ps.prod (chiK ps) := fun n => by
  have h0 : 0 < ps.prod := CF.prod_posK ps fun x hx => (hps x hx).1.1
  rw [chZK h0, chZK h0, legK_mul hps]
  rfl

/-- **`cK ps (m+1)` is the lattice coefficient of `TGN n χ_n`.** -/
theorem cK_eq_L {ps : List Nat} (hps : OddPrimes ps) (m : Nat) :
    CF.cK ps (m + 1) = cUP (4 * ps.prod) (TGN ps.prod (chiK ps)) (m + 1) := by
  have hM0 : 0 < ps.prod := CF.prod_posK ps fun x hx => (hps x hx).1.1
  rw [← cGL_eq, cGL_eq_tcP _ hM0]
  unfold CF.cK
  rw [CF.aN_W32_eq _ (Nat.succ_pos m), CF.thetaCoeff_eq_tcP]
  unfold chiK
  rw [legK_mod ps _ _ (Int.dvd_refl _)]

theorem root_auxK : ∀ ps : List Nat, Mod8Primes ps →
    (ps.prod % 4 = 1 ∧ legK ps 2 = 1) ∨ (ps.prod % 4 = 3 ∧ legK ps 2 = -1)
  | [], _ => Or.inl ⟨rfl, rfl⟩
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := root_auxK ps fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hl : CF.leg p 2 = -1 := CF.leg_twoPQ hp.1 hp.2
    show ((p * ps.prod) % 4 = 1 ∧ CF.leg p 2 * legK ps 2 = 1) ∨
      ((p * ps.prod) % 4 = 3 ∧ CF.leg p 2 * legK ps 2 = -1)
    rw [hl, Nat.mul_mod, show p % 4 = 3 by omega]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · left; rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- **The root number `sgnP(n) χ_n(2) = 1`** for `n` a product of primes `≡ 3 (mod 8)`. -/
theorem rootK {ps : List Nat} (h : Mod8Primes ps) : sgnP ps.prod * chiK ps 2 = 1 := by
  unfold sgnP chiK
  rcases root_auxK ps h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1]; push_cast; rw [h2]; rfl
  · rw [if_neg (by omega)]; push_cast; rw [h2]; rfl

/-- **The theta transformation of `E_n` holds** (root number `+1`), `n = ∏ ps`, distinct primes `≡ 3 mod 8`. -/
theorem ThetaFEK_holds {ps : List Nat} (h8 : Mod8Primes ps) (hnd : ps.Pairwise (fun a b => a ≠ b))
    (hne : ps ≠ []) : ThetaFEK ps (oddPrimes_of8 h8) := by
  have hps := oddPrimes_of8 h8
  have h := PhiN_feq (M := ps.prod) (χ := chiK ps) (prod_ge3K h8 hne) (chiK_natAbs hps)
    (chiMul2K hps) (LatK_transform hps hnd) (cK_eq_L hps) (cK_bd hps)
  rw [rootK h8] at h
  exact h

/-- **`L(y² = x³ − n²x, s)`: coefficients, entire continuation and functional equation (root number
`+1`), `n = ∏ ps` for distinct primes `≡ 3 (mod 8)`, unconditionally.** -/
theorem L_Wk_cf {ps : List Nat} (h8 : Mod8Primes ps) (hnd : ps.Pairwise (fun a b => a ≠ b))
    (hne : ps ≠ []) :
    (∀ m, CF.cK ps (m + 1) = CF.aN (CF.Wp ps.prod) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamK ps (oddPrimes_of8 h8) w)) ∧
    (∀ w : Cx, Eqv (LamK ps (oddPrimes_of8 h8) (two + -w)) (ofZ 1 * LamK ps (oddPrimes_of8 h8) w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamK ps (oddPrimes_of8 h8) w)
        ((exp (-(w * ofR (lB + -R.lnat (ps.prod - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (CF.cK ps) (cK_bd (oddPrimes_of8 h8)) hσ) :=
  L_Wk_cf_of_theta (oddPrimes_of8 h8) (ThetaFEK_holds h8 hnd hne)

end TDLean.Millennium.BSD.MCx
