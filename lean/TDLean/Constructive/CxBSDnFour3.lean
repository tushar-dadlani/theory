/-
  TDLean.Constructive.CxBSDnFour3 -- **the mod-`pq` inputs of the Fourier identity for `E_{pq}`**: the transform
  of `χ_{pq}(v² + w²)` mod `pq` is `pq·χ_{pq}(K² + L²)` (`rhatPQ`), and `χ_{pq}` is invariant under scaling by
  `4⁻¹ mod pq` (`scalePQ`), for distinct odd primes `p, q`; choice-free.

  `rhatPQ`: split each exponential by CRT (`eQ_splitN`, `x = q⁻¹ mod p`, `y = p⁻¹ mod q`), factor
  `χ_{pq}(v² + w²) = χ_p(v² + w²) χ_q(v² + w²)`, reindex `(ℤ/pq)² = (ℤ/p)² × (ℤ/q)²` (`crt_prodN`), and apply
  the prime transform `rhatP` at `(xK, xL)` mod `p` and `(yK, yL)` mod `q`; `χ_p(x²(K² + L²)) = χ_p(K² + L²)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDnFour2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

open TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

/-- `χ_{pq}(X) = (X/p)(X/q)`. -/
theorem chiPQN_leg {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (X : Nat) :
    chiPQN p q X = leg p (X : Int) * leg q (X : Int) := by
  unfold chiPQN
  rw [chiP_legP hp hp3, chiP_legP hq hq3, natmod_castP, natmod_castP, ← leg_periodic, ← leg_periodic]

/-- Reduction mod a multiple. -/
theorem leg_mod_mulN (p M Y : Nat) (hd : (p : Int) ∣ (M : Int)) : leg p ((Y % M : Nat) : Int) = leg p (Y : Int) := by
  refine leg_congr p ?_
  obtain ⟨k, hk⟩ := nmodN Y M
  obtain ⟨c, hc⟩ := hd
  rw [hk]
  exact ⟨-(c * k), by rw [hc]; iring⟩

theorem unit_of_bezN {p a b : Nat} (h3 : 3 ≤ p) (h : (p : Int) ∣ (a : Int) * (b : Int) - 1) : ¬ (p : Int) ∣ (b : Int) := by
  intro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := h
  exact not_dvd_small h3 (n := 1) (by decide) (by decide) ⟨a * c - d, by rw [hc] at hd; ilinear_combination -hd⟩

/-- `χ_p((xK)² + (xL)²) = χ_p(K² + L²)` for a unit `x`. -/
theorem leg_scaleN {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {x : Nat} (hx : ¬ (p : Int) ∣ (x : Int)) (K L : Nat) :
    leg p (((x * K : Nat) : Int) ^ 2 + ((x * L : Nat) : Int) ^ 2) = leg p ((K * K + L * L : Nat) : Int) := by
  rw [show ((x * K : Nat) : Int) ^ 2 + ((x * L : Nat) : Int) ^ 2 = (x : Int) ^ 2 * ((K * K + L * L : Nat) : Int) by
    push_cast; iring]
  exact leg_sq_mul hp h3 _ _ hx

theorem sq_modN (v w p : Nat) : ((v % p) * (v % p) + (w % p) * (w % p)) % p = (v * v + w * w) % p := by
  rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem fB_alg (a b A1 B1 A2 B2 : Int) (eA1 eB1 eA2 eB2 : Cx) :
    Eqv (ofZ (a * b) * ((eA1 * eB1) * (eA2 * eB2))) ((ofZ a * (eA1 * eA2)) * (ofZ b * (eB1 * eB2))) :=
  eqv_trans (mul_respects (ofZ_mul a b) (eqv_refl _))
    (CE.eqv [ofZ a, ofZ b, eA1, eB1, eA2, eB2]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.mul (.var 4) (.var 5))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 4))) (.mul (.var 1) (.mul (.var 3) (.var 5))))
      (fun v => by cering) (fun v => by cering))

/-- **The transform of `χ_{pq}(v² + w²)` mod `pq`**: `Σ_{v,w<pq} χ_{pq}(v² + w²) e(Kv/pq) e(Lw/pq) =
pq·χ_{pq}(K² + L²)`. -/
theorem rhatPQ {P S q0 : Nat} (hp : IsPrime (P + 1)) (hq : IsPrime (S + 1)) (hp3 : 3 ≤ P + 1) (hq3 : 3 ≤ S + 1)
    (hpq : P + 1 ≠ S + 1) (h0 : q0 + 1 = (P + 1) * (S + 1)) (K L : Nat) :
    Eqv (esum (fun v => esum (fun w => fBN q0 (chiPQN (P + 1) (S + 1)) K L v w) (q0 + 1)) (q0 + 1))
      (ofZ (((q0 + 1 : Nat) : Int) * chiPQN (P + 1) (S + 1) ((K * K + L * L) % (q0 + 1)))) := by
  have hb := bezN hp hq hpq
  generalize hx : invp (P + 1) (S + 1) = x at hb
  generalize hy : invp (S + 1) (P + 1) = y at hb
  have hxu : ¬ ((P + 1 : Nat) : Int) ∣ (x : Int) := by
    have := invp_mul hp (S + 1) (not_dvd_primeN hq hp (Ne.symm hpq)); rw [hx] at this
    exact unit_of_bezN hp3 this
  have hyu : ¬ ((S + 1 : Nat) : Int) ∣ (y : Int) := by
    have := invp_mul hq (P + 1) (not_dvd_primeN hp hq hpq); rw [hy] at this
    exact unit_of_bezN hq3 this
  have hdp : ((P + 1 : Nat) : Int) ∣ ((q0 + 1 : Nat) : Int) := ⟨((S + 1 : Nat) : Int), by rw [h0]; push_cast; iring⟩
  have hdq : ((S + 1 : Nat) : Int) ∣ ((q0 + 1 : Nat) : Int) := ⟨((P + 1 : Nat) : Int), by rw [h0]; push_cast; iring⟩
  have hb' : (((P + 1) * (S + 1) : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1 := by
    have e : (S + 1) * x + (P + 1) * y = (S + 1) * x + (P + 1) * y := rfl
    rw [Nat.mul_comm (S + 1) x, Nat.mul_comm (P + 1) y] at hb ⊢; exact hb
  -- pointwise factorisation
  have pt : ∀ v w, Eqv (fBN q0 (chiPQN (P + 1) (S + 1)) K L v w)
      (fBP P (x * K) (x * L) (v % (P + 1)) (w % (P + 1)) * fBP S (y * K) (y * L) (v % (S + 1)) (w % (S + 1))) := by
    intro v w
    have eK := eqv_trans (eqv_symm (eQ_mod q0 (K * v))) (eQ_splitN P S q0 x y h0 hb' (K * v))
    have eL := eqv_trans (eqv_symm (eQ_mod q0 (L * w))) (eQ_splitN P S q0 x y h0 hb' (L * w))
    rw [mredqP, mredqP] at eK eL
    have hc : CGN (q0 + 1) (chiPQN (P + 1) (S + 1)) v w = CP (P + 1) (v % (P + 1)) (w % (P + 1)) *
        CP (S + 1) (v % (S + 1)) (w % (S + 1)) := by
      unfold CGN chiPQN CP
      rw [sq_modN, sq_modN, Nat.mod_mod_of_dvd _ ⟨S + 1, h0⟩,
        Nat.mod_mod_of_dvd _ ⟨P + 1, by rw [h0, Nat.mul_comm]⟩]
    show Eqv (ofZ (CGN (q0 + 1) _ v w) * (eQ q0 ((K * v) % (q0 + 1)) * eQ q0 ((L * w) % (q0 + 1)))) _
    rw [hc]
    exact eqv_trans (mul_respects (eqv_refl _) (mul_respects eK eL)) (fB_alg _ _ 0 0 0 0 _ _ _ _)
  rw [show q0 + 1 = (P + 1) * (S + 1) from h0] at *
  refine eqv_trans (esum_respects' fun v _ => esum_respects' fun w _ => pt v w) ?_
  refine eqv_trans (crt_prodN hp hq hpq (fBP P (x * K) (x * L)) (fBP S (y * K) (y * L))) ?_
  refine eqv_trans (mul_respects (rhatP P hp hp3 _ _) (rhatP S hq hq3 _ _)) ?_
  refine eqv_trans (eqv_symm (ofZ_mul _ _)) (eqv_of_eqP (congrArg ofZ ?_))
  rw [leg_scaleN hp hp3 hxu, leg_scaleN hq hq3 hyu, chiPQN_leg hp hq hp3 hq3,
    leg_mod_mulN _ _ _ (by rw [← h0]; exact hdp), leg_mod_mulN _ _ _ (by rw [← h0]; exact hdq)]
  push_cast; iring

/-- **`χ_{pq}` is invariant under scaling by `c = 4⁻¹ mod pq`.** -/
theorem scalePQ {P S q0 : Nat} (hp : IsPrime (P + 1)) (hq : IsPrime (S + 1)) (hp3 : 3 ≤ P + 1) (hq3 : 3 ≤ S + 1)
    (h0 : q0 + 1 = (P + 1) * (S + 1)) (hq0 : q0 % 2 = 0) (k l : Nat) :
    chiPQN (P + 1) (S + 1) (((c4P q0 * k) * (c4P q0 * k) + (c4P q0 * l) * (c4P q0 * l)) % (q0 + 1)) =
      chiPQN (P + 1) (S + 1) ((k * k + l * l) % (q0 + 1)) := by
  obtain ⟨m, hm⟩ := c4P_spec q0 hq0
  have hdp : ((P + 1 : Nat) : Int) ∣ ((q0 + 1 : Nat) : Int) := ⟨((S + 1 : Nat) : Int), by rw [h0]; push_cast; iring⟩
  have hdq : ((S + 1 : Nat) : Int) ∣ ((q0 + 1 : Nat) : Int) := ⟨((P + 1 : Nat) : Int), by rw [h0]; push_cast; iring⟩
  have hu : ∀ {r : Nat}, 3 ≤ r → (r : Int) ∣ ((q0 + 1 : Nat) : Int) → ¬ (r : Int) ∣ (c4P q0 : Int) := by
    intro r hr3 hd
    obtain ⟨c, hc⟩ := hd
    exact unit_of_bezN (a := 4) hr3 ⟨m * c, by push_cast at hm hc ⊢; rw [hm, hc]; iring⟩
  rw [chiPQN_leg hp hq hp3 hq3, chiPQN_leg hp hq hp3 hq3, leg_mod_mulN _ _ _ hdp, leg_mod_mulN _ _ _ hdq,
    leg_mod_mulN _ _ _ hdp, leg_mod_mulN _ _ _ hdq]
  have e : (((c4P q0 * k) * (c4P q0 * k) + (c4P q0 * l) * (c4P q0 * l) : Nat) : Int) =
      (c4P q0 : Int) ^ 2 * ((k * k + l * l : Nat) : Int) := by push_cast; iring
  rw [e, leg_sq_mul hp hp3 _ _ (hu hp3 hdp), leg_sq_mul hq hq3 _ _ (hu hq3 hdq)]

end Cx

end TDLean.Constructive
