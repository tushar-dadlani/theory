/-
  TDLean.Millennium.BSDpZeroCx1 -- **the Gauss sum of `χ_p`, uniform in the odd prime `p`**, choice-free.

  For an odd prime `p = q + 1` and `χ = χ_p` (`Cx.chiP`, the Euler-criterion Legendre symbol):
  * `fibP_mulP`: the fibres of `r ↦ mr mod p` weighted by `χ(r)` are `χ(m)χ(t)` (one solution `r = t m⁻¹`
    when `p ∤ m`, `Σ_r χ(r) = 0` when `m = 0`);
  * **`gaussP`**: `Σ_{a<p} χ(a) e(ma/p) = χ(m) τ_p`, `τ_p = Σ_{a<p} χ(a) e(a/p)` (`Cx.gauss_table`);
  * **`tauP_sq`**: `τ_p² = χ(−1) p` (`χ(−1) = χ(p − 1)`): `τ² = Σ_t N(t) e(t/p)` with
    `N(t) = Σ_j χ(j)χ(t − j) = χ(−1) Σ_j χ(j(j − t))`, which is `χ(−1)(p − 1)` at `t = 0` and `−χ(−1)` otherwise
    (`sum_leg_sq`, `sum_leg_quad`), and `Σ_t N(t) e(t/p) = N(0) − N(1)` (`Cx.sum_fconstP`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpFour3
import TDLean.Constructive.CxDirMul
import TDLean.Constructive.CxPoisson2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.CF (leg leg_congr leg_mul sumZ sumZ_congr sumZ_single sumZ_mul_left sum_leg
  sum_leg_quad sum_leg_sq invp invp_mul invp_lt eq_of_dvd_lt not_dvd_of_lt zdvd_mul)
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## Residues -/

theorem chiP_modP (p r : Nat) : chiP p (r % p) = chiP p r := by
  unfold chiP; rw [Nat.mod_mod]

theorem chiP_zeroP (p : Nat) : chiP p 0 = 0 := by
  unfold chiP; rw [if_pos (Nat.zero_mod p)]

theorem chiP_oneP {p : Nat} (h3 : 3 ≤ p) : chiP p 1 = 1 := by
  unfold chiP
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, if_neg (by decide), Nat.one_pow, if_pos h1]

theorem chiP_valsP (p r : Nat) : chiP p r = -1 ∨ chiP p r = 0 ∨ chiP p r = 1 := by
  unfold chiP
  by_cases h1 : r % p = 0
  · rw [if_pos h1]; exact Or.inr (Or.inl rfl)
  · rw [if_neg h1]
    by_cases h2 : (r % p) ^ ((p - 1) / 2) % p = 1
    · rw [if_pos h2]; exact Or.inr (Or.inr rfl)
    · rw [if_neg h2]; exact Or.inl rfl

theorem chiP_mulLP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (a b : Nat) :
    chiP p (a * b) = chiP p a * chiP p b := by
  rw [chiP_legP hp h3, chiP_legP hp h3, chiP_legP hp h3, ← leg_mul hp h3]; push_cast; rfl

/-- `X mod p = t` iff `p ∣ X − t` (`t < p`). -/
theorem mod_iff_dvdP {p X t : Nat} (ht : t < p) : X % p = t ↔ (p : Int) ∣ (X : Int) - (t : Int) := by
  have hc : (((X % p : Nat)) : Int) = (X : Int) % (p : Int) := natmod_castP X p
  have hd := Int.emod_add_ediv (X : Int) (p : Int)
  constructor
  · intro h
    rw [h] at hc
    exact ⟨(X : Int) / p, by rw [hc]; linear_combination -hd⟩
  · intro ⟨k, hk⟩
    have hp0 : (0 : Int) < p := by omega
    have e : (X : Int) % p = (t : Int) := by
      rw [show (X : Int) = (t : Int) + p * k by linear_combination hk, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg t) (by omega)
    rw [e] at hc
    generalize X % p = A at hc ⊢
    omega

/-- A fibre with a single point. -/
theorem fibZ_singleP (g : Nat → Int) (σ : Nat → Nat) (n t r0 : Nat) (hr0 : r0 < n)
    (key : ∀ r, r < n → (σ r = t ↔ r = r0)) : fibZ g σ n t = g r0 := by
  unfold fibZ
  rw [chIsum_sumZP, sumZ_congr n (h := fun r => if r = r0 then g r else 0) fun r hr => ?_]
  · exact sumZ_single g r0 n hr0
  · dsimp only
    by_cases h : r = r0
    · rw [if_pos ((key r hr).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((key r hr).1 h')), if_neg h]

/-! ## The fibres of `r ↦ mr` -/

theorem chiP_invP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {m : Nat} (hm0 : 0 < m) (hm : m < p) :
    chiP p (invp p m) = chiP p m := by
  have hd := invp_mul hp m (not_dvd_of_lt hm0 hm)
  have h1 : (m * invp p m) % p = 1 := (mod_iff_dvdP (by omega)).2 (by push_cast; exact hd)
  have hm1 : chiP p m * chiP p (invp p m) = 1 := by
    rw [← chiP_mulLP hp h3, ← chiP_modP, h1, chiP_oneP h3]
  rcases chiP_valsP p m with ha | ha | ha <;> rcases chiP_valsP p (invp p m) with hb | hb | hb <;>
    rw [ha, hb] at hm1 ⊢ <;> first | rfl | (exfalso; revert hm1; decide)

/-- **The fibres of `r ↦ mr mod p`**, weighted by `χ(r)`: `χ(m)χ(t)`. -/
theorem fibP_mulP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) :
    ∀ m, m < q + 1 → ∀ t, t < q + 1 →
      fibZ (chiP (q + 1)) (fun r => (m * r) % (q + 1)) (q + 1) t = chiP (q + 1) m * chiP (q + 1) t := by
  intro m hm t ht
  rcases Nat.eq_zero_or_pos m with h0 | hm0
  · subst h0
    rw [chiP_zeroP, Int.zero_mul]
    unfold fibZ
    rw [chIsum_sumZP]
    by_cases htz : t = 0
    · subst htz
      rw [sumZ_congr (q + 1) (h := fun r => leg (q + 1) (r : Int)) fun r _ => by
        dsimp only
        rw [if_pos (by rw [Nat.zero_mul]; exact Nat.zero_mod _), chiP_legP hp h3]]
      exact sum_leg hp
    · rw [sumZ_congr (q + 1) (h := fun _ => 0) fun r _ => by
        dsimp only
        rw [if_neg (by rw [Nat.zero_mul, Nat.zero_mod]; exact fun h => htz h.symm)]]
      exact TDLean.Millennium.BSD.CF.sumZ_zero _
  · have hmd := invp_mul hp m (not_dvd_of_lt hm0 hm)
    have hr0 := Nat.mod_lt (t * invp (q + 1) m) (show 0 < q + 1 by omega)
    have hc0 : (((t * invp (q + 1) m) % (q + 1) : Nat) : Int) = ((t * invp (q + 1) m : Nat) : Int) % ((q + 1 : Nat) : Int) :=
      natmod_castP _ _
    have hd0 := Int.emod_add_ediv ((t * invp (q + 1) m : Nat) : Int) ((q + 1 : Nat) : Int)
    -- `m r₀ ≡ t`
    have hmr0 : ((q + 1 : Nat) : Int) ∣ ((m * ((t * invp (q + 1) m) % (q + 1)) : Nat) : Int) - (t : Int) := by
      obtain ⟨c, hc⟩ := hmd
      refine ⟨t * c - m * (((t * invp (q + 1) m : Nat) : Int) / ((q + 1 : Nat) : Int)), ?_⟩
      push_cast at hc0 hd0 hc ⊢
      rw [hc0]
      linear_combination (m : Int) * hd0 + (t : Int) * hc
    rw [fibZ_singleP _ _ _ t _ hr0 fun r hr => ?_]
    · rw [chiP_modP, chiP_mulLP hp h3, chiP_invP hp h3 hm0 hm, Int.mul_comm]
    · constructor
      · intro h
        have h1 := (mod_iff_dvdP ht).1 h
        have h2 : ((q + 1 : Nat) : Int) ∣ (m : Int) * ((r : Int) - (((t * invp (q + 1) m) % (q + 1) : Nat) : Int)) := by
          have := Int.dvd_sub h1 hmr0
          push_cast at this ⊢
          have e : (m : Int) * r - t - ((m : Int) * (((t * invp (q + 1) m : Nat) : Int) % ((q + 1 : Nat) : Int)) - t) =
              (m : Int) * ((r : Int) - ((t * invp (q + 1) m : Nat) : Int) % ((q + 1 : Nat) : Int)) := by ring
          push_cast at e
          rw [← e]; exact this
        rcases zdvd_mul hp _ _ h2 with h | h
        · exact absurd h (not_dvd_of_lt hm0 hm)
        · exact eq_of_dvd_lt hr hr0 h
      · intro h
        subst h
        exact (mod_iff_dvdP ht).2 hmr0

/-- **The twisted Gauss sums**: `Σ_{a<p} χ(a) e(ma/p) = χ(m) τ_p`. -/
theorem gaussP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (m : Nat) :
    Eqv (gaussG q (chiP (q + 1)) m) (ofZ (chiP (q + 1) m) * tauGc q (chiP (q + 1))) := by
  have h := gauss_table q (chiP (q + 1)) (fibP_mulP hp h3) m
  rw [chiP_modP] at h
  exact h

/-! ## `τ_p² = χ(−1) p` -/

theorem tau_pairP (x y : Int) (X Y : Cx) : Eqv ((ofZ x * X) * (ofZ y * Y)) (ofZ (x * y) * (X * Y)) :=
  eqv_trans (CE.eqv [ofZ x, X, ofZ y, Y] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))
    (mul_respects (eqv_symm (ofZ_mul x y)) (eqv_refl _))

theorem mod2P {x p : Nat} (hx : x < p + p) : (x < p ∧ x % p = x) ∨ (p ≤ x ∧ x % p = x - p) := by
  rcases Nat.lt_or_ge x p with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-- The shift `l ↦ (j + l) mod p` has the inverse `t ↦ (t + p − j) mod p`. -/
theorem shift_keyP {p j t : Nat} (hj : j < p) (ht : t < p) :
    ∀ l, l < p → ((j + l) % p = t ↔ l = (t + p - j) % p) := by
  intro l hl
  have h1 := mod2P (p := p) (x := j + l) (by omega)
  have h2 := mod2P (p := p) (x := t + p - j) (by omega)
  generalize (j + l) % p = A at h1 ⊢
  generalize (t + p - j) % p = B at h2 ⊢
  constructor
  · intro h; omega
  · intro h; omega

/-- The pair count `N(t) = Σ_j χ(j) χ(t − j)`. -/
abbrev NtP (p t : Nat) : Int := chIsum (fun j => chiP p j * chiP p ((t + p - j) % p)) p

theorem NtP_legP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) {t : Nat} (ht : t < q + 1) :
    NtP (q + 1) t = chiP (q + 1) q * sumZ (fun j => leg (q + 1) (((j : Int) + 0) * ((j : Int) + -(t : Int)))) (q + 1) := by
  unfold NtP
  rw [chIsum_sumZP, ← sumZ_mul_left]
  refine sumZ_congr (q + 1) fun j hj => ?_
  have hc := natmod_castP (t + q + 1 - j) (q + 1)
  have hd := Int.emod_add_ediv ((t + q + 1 - j : Nat) : Int) ((q + 1 : Nat) : Int)
  have hcast : ((t + q + 1 - j : Nat) : Int) = (t : Int) + q + 1 - j := by omega
  rw [chiP_legP hp h3, chiP_legP hp h3, chiP_legP hp h3, ← leg_mul hp h3, ← leg_mul hp h3]
  apply leg_congr
  refine ⟨(j : Int) * (1 - ((t + q + 1 - j : Nat) : Int) / ((q + 1 : Nat) : Int)) - (j : Int) * ((j : Int) - t), ?_⟩
  rw [show t + (q + 1) - j = t + q + 1 - j by omega, hc]
  push_cast at hd hcast ⊢
  rw [hcast] at hd ⊢
  linear_combination (j : Int) * hd

theorem legm1P {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) : chiP (q + 1) q = leg (q + 1) (-1) := by
  rw [chiP_legP hp h3]
  exact leg_congr _ ⟨1, by push_cast; ring⟩

theorem NtP_zeroP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) :
    NtP (q + 1) 0 = chiP (q + 1) q * (q : Int) := by
  rw [NtP_legP hp h3 (by omega)]
  have e := sum_leg_sq hp h3 0
  rw [sumZ_congr (q + 1) (h := fun a => leg (q + 1) (((a : Int) + 0) * ((a : Int) + 0))) fun j _ => by
    rw [show -((0 : Nat) : Int) = 0 by rfl], e]
  push_cast; ring

theorem NtP_posP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) {t : Nat} (ht : t < q + 1) (ht0 : 0 < t) :
    NtP (q + 1) t = -chiP (q + 1) q := by
  rw [NtP_legP hp h3 ht, sum_leg_quad hp h3 0 (-(t : Int)) (by
    rw [show (0 : Int) - -(t : Int) = (t : Int) by ring]; exact not_dvd_of_lt ht0 ht)]
  ring

theorem evenqP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) : q = 2 ∨ q = 4 ∨ 6 ≤ q := by
  have : (q + 1) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (q + 1) with h | h
    · exfalso
      rcases hp.2 2 ⟨(q + 1) / 2, by omega⟩ with h' | h'
      · omega
      · omega
    · exact h
  omega

/-- **`τ_p² = χ_p(−1) p`** (`χ_p(−1) = χ_p(p − 1)`). -/
theorem tauP_sq {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) :
    Eqv (tauGc q (chiP (q + 1)) * tauGc q (chiP (q + 1))) (ofZ (chiP (q + 1) q * ((q + 1 : Nat) : Int))) := by
  have e1 := esum_mul_esum (fun t => ofZ (chiP (q + 1) t) * eQ q t) (fun t => ofZ (chiP (q + 1) t) * eQ q t)
    (q + 1) (q + 1)
  have e2 : Eqv (esum (fun j => esum (fun l => (ofZ (chiP (q + 1) j) * eQ q j) * (ofZ (chiP (q + 1) l) * eQ q l))
      (q + 1)) (q + 1))
      (esum (fun j => esum (fun t => ofZ (chiP (q + 1) j * chiP (q + 1) ((t + (q + 1) - j) % (q + 1))) * eQ q t)
        (q + 1)) (q + 1)) := by
    refine esum_respects' fun j hj => ?_
    have ea : Eqv (esum (fun l => (ofZ (chiP (q + 1) j) * eQ q j) * (ofZ (chiP (q + 1) l) * eQ q l)) (q + 1))
        (esum (fun l => ofZ ((fun l => chiP (q + 1) j * chiP (q + 1) l) l) * eQ q ((fun l => (j + l) % (q + 1)) l))
          (q + 1)) :=
      esum_respects' fun l _ => eqv_trans (tau_pairP _ _ _ _) (mul_respects (eqv_refl _) (eQ_mulm41 q j l))
    refine eqv_trans ea (eqv_trans (esum_fiber _ _ (eQ q) (q + 1) (q + 1) fun r _ => Nat.mod_lt _ (by omega))
      (esum_respects' fun t ht => ?_))
    rw [fibZ_singleP _ _ _ t _ (Nat.mod_lt _ (by omega)) (shift_keyP hj ht)]
    exact eqv_refl _
  have e3 := esum_swap (fun j t => ofZ (chiP (q + 1) j * chiP (q + 1) ((t + (q + 1) - j) % (q + 1))) * eQ q t)
    (q + 1) (q + 1)
  have e4 : Eqv (esum (fun t => esum (fun j => ofZ (chiP (q + 1) j * chiP (q + 1) ((t + (q + 1) - j) % (q + 1))) *
      eQ q t) (q + 1)) (q + 1)) (esum (fun t => ofZ (NtP (q + 1) t) * eQ q t) (q + 1)) :=
    esum_respects' fun t _ => eqv_trans (esum_mul_right _ _ _) (mul_respects (esum_ofZ _ _) (eqv_refl _))
  have e5 := sum_fconstP q (evenqP hp h3) (NtP (q + 1)) fun t ht ht0 => by
    rw [NtP_posP hp h3 ht ht0, NtP_posP hp h3 (by omega) (by decide)]
  rw [NtP_zeroP hp h3, NtP_posP hp h3 (by omega) (by decide)] at e5
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 (eqv_trans e5 ?_))))
  rw [show chiP (q + 1) q * (q : Int) - -chiP (q + 1) q = chiP (q + 1) q * ((q + 1 : Nat) : Int) by push_cast; ring]
  exact eqv_refl _

end TDLean.Millennium.BSD.MCx
