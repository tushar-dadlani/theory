/-
  TDLean.Millennium.BSDnGauss1 -- **the Gauss sum of the Jacobi symbol `χ_{pq} = (·/pq)` mod `pq`**, `p ≠ q` odd
  primes, choice-free.

  With `χ_{pq}(a) = χ_p(a) χ_q(a)` (`chiN`, the product of the Euler-criterion Legendre symbols; `cPQ p q n =
  chiN p q n · aₙ(32a2)`), `n + 1 = pq` and `τ_{pq} = Σ_{a<pq} χ_{pq}(a) e(a/pq)` (`tauGc n (chiN p q)`):
  * `perm_modN`: `a ↦ ma + b mod p` permutes `ℤ/p` for `p ∤ m`;
  * **`crtN`**: the CRT reindexing `Σ_{r<pq} F(r mod p, r mod q) = Σ_{u<p} Σ_{v<q} F(u, v)`;
  * `eQ_crtN`, `eQ_splitN`: `e(m r/pq) = e(m q' r/p) e(m p' r/q)` (`q' = q⁻¹ mod p`, `p' = p⁻¹ mod q`);
  * **`gaussN_K`**: `Σ_{r<pq} χ_{pq}(r) e(mr/pq) = χ_{pq}(m) · χ_p(q) χ_q(p) τ_p τ_q` for **every** `m`
    (including `p ∣ m` or `q ∣ m`, where both sides vanish);
  * **`tauN_eq`**: `τ_{pq} = χ_p(q) χ_q(p) τ_p τ_q`; **`gaussN`**: `Σ_{r<pq} χ_{pq}(r) e(mr/pq) = χ_{pq}(m) τ_{pq}`;
  * **`tauN_sq`**: `τ_{pq}² = χ_p(−1) χ_q(−1) · pq`, and `= pq` for `p ≡ q ≡ 3 (mod 4)` (`tauN_sq_pq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpBirch
import TDLean.Millennium.BSDnCoeff

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.CF (invp invp_mul invp_lt eq_of_dvd_lt not_dvd_of_lt zdvd_mul cast_nat_mod)
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-- **The Jacobi symbol `(a/pq) = χ_p(a) χ_q(a)`**. -/
abbrev chiN (p q a : Nat) : Int := chiP p (a % p) * chiP q (a % q)

theorem cPQ_chiN (p q n : Nat) : CF.cPQ p q n = chiN p q n * CF.aN CF.W32 n := rfl

/-! ## Permutations of `ℤ/p` and CRT -/

/-- `a ↦ ma + b mod p` permutes `ℤ/p` for `p ∤ m`. -/
theorem perm_modN {p : Nat} (hp : IsPrime p) (H : Nat → Cx) (m b : Nat) (hm : ¬ (p : Int) ∣ (m : Int)) :
    Eqv (esum (fun a => H ((m * a + b) % p)) p) (esum H p) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hf : ∀ t, t < p → fibZ (fun _ => 1) (fun a => (m * a + b) % p) p t = 1 := by
    intro t ht
    have hd := invp_mul hp m hm
    obtain ⟨c, hc⟩ := hd
    have hr0 := Nat.mod_lt (invp p m * (t + (p - 1) * b)) hp0
    obtain ⟨k, hk⟩ := cast_nat_mod (invp p m * (t + (p - 1) * b)) p
    have hp1 : (((p - 1 : Nat)) : Int) = (p : Int) - 1 := by omega
    have hmr0 : (p : Int) ∣ ((m * ((invp p m * (t + (p - 1) * b)) % p) + b : Nat) : Int) - (t : Int) := by
      refine ⟨b + c * (t + ((p : Int) - 1) * b) - m * k, ?_⟩
      push_cast at hk hp1 ⊢
      rw [hk, hp1]
      linear_combination ((t : Int) + ((p : Int) - 1) * b) * hc
    refine fibZ_singleP _ _ _ t _ hr0 fun r hr => ?_
    constructor
    · intro h
      have h1 := (mod_iff_dvdP ht).1 h
      have h2 : (p : Int) ∣ (m : Int) * ((r : Int) - (((invp p m * (t + (p - 1) * b)) % p : Nat) : Int)) := by
        have := Int.dvd_sub h1 hmr0
        push_cast at this ⊢
        have e : (m : Int) * r + b - t - ((m : Int) * (((invp p m * (t + (p - 1) * b) : Nat) : Int) % (p : Int)) + b - t) =
            (m : Int) * ((r : Int) - ((invp p m * (t + (p - 1) * b) : Nat) : Int) % (p : Int)) := by ring
        push_cast at e
        rw [← e]; exact this
      rcases zdvd_mul hp _ _ h2 with h | h
      · exact absurd h hm
      · exact eq_of_dvd_lt hr hr0 h
    · intro h
      subst h
      exact (mod_iff_dvdP ht).2 hmr0
  have h1 := esum_fiber (fun _ => 1) (fun a => (m * a + b) % p) H p p (fun r _ => Nat.mod_lt _ hp0)
  refine eqv_trans ?_ (eqv_trans h1 ?_)
  · exact esum_respects' fun a _ => eqv_symm (one_mul41 _)
  · refine esum_respects' fun t ht => ?_
    show Eqv (ofZ (fibZ _ _ p t) * H t) _
    rw [hf t ht]; exact one_mul41 _

/-- **CRT**: `Σ_{r<pq} F(r mod p, r mod q) = Σ_{u<p} Σ_{v<q} F(u, v)` (`p` prime, `p ∤ q`). -/
theorem crtN {p q : Nat} (hp : IsPrime p) (hpq : ¬ (p : Int) ∣ (q : Int)) (F : Nat → Nat → Cx) :
    Eqv (esum (fun r => F (r % p) (r % q)) (p * q)) (esum (fun u => esum (fun v => F u v) q) p) := by
  have h2 := esum_blk41 (fun r => F (r % p) (r % q)) q p
  rw [Nat.mul_comm q p] at h2
  refine eqv_trans (eqv_symm h2) ?_
  refine eqv_trans (esum_respects' (g := fun a => esum (fun b => F ((q * a + b) % p) b) q)
    fun a _ => esum_respects' fun b hb => ?_) ?_
  · show Eqv (F ((q * a + b) % p) ((q * a + b) % q)) _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    exact eqv_refl _
  · refine eqv_trans (esum_swap _ q p) ?_
    refine eqv_trans (esum_respects' fun b _ => perm_modN hp (fun u => F u b) q b hpq) ?_
    exact esum_swap (fun b u => F u b) p q

/-! ## Roots of unity mod `pq` -/

/-- `e(a/p) e(b/q) = e((qa + pb)/pq)`, `n + 1 = pq`. -/
theorem eQ_crtN {p q n : Nat} (hp0 : 0 < p) (hq0 : 0 < q) (hn : n + 1 = p * q) (a b : Nat) :
    Eqv (eQ (p - 1) a * eQ (q - 1) b) (eQ n (q * a + p * b)) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have e : (p' + 1) * (q' + 1) = p' * q' + p' + q' + 1 := by ring
  obtain rfl : n = p' * q' + p' + q' := by omega
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  unfold eQ
  exact eqv_trans (ee_add _ _) (ee_respects (RE.eqv [] (e1 := .add (.const (mq a * invSucc p')) (.const (mq b * invSucc q')))
    (e2 := .const (mq ((q' + 1) * a + (p' + 1) * b) * invSucc (p' * q' + p' + q'))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; ring))

/-- `p ∣ X`, `q ∣ X` ⇒ `pq ∣ X` for distinct primes. -/
theorem dvd_mulN {p q : Nat} (hq : IsPrime q) (hqp : ¬ (q : Int) ∣ (p : Int)) {X : Int}
    (h1 : (p : Int) ∣ X) (h2 : (q : Int) ∣ X) : ((p * q : Nat) : Int) ∣ X := by
  obtain ⟨w, rfl⟩ := h1
  rcases zdvd_mul hq _ _ h2 with h | ⟨w', rfl⟩
  · exact absurd h hqp
  · exact ⟨w', by push_cast; ring⟩

/-- The CRT index: `q·(m q' r mod p) + p·(m p' r mod q) ≡ m r (mod pq)`. -/
theorem crt_idxN {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : ¬ (p : Int) ∣ (q : Int))
    (hqp : ¬ (q : Int) ∣ (p : Int)) (hn : n + 1 = p * q) (m r : Nat) :
    (q * (m * invp p q * (r % p)) + p * (m * invp q p * (r % q))) % (n + 1) = (m * r) % (n + 1) := by
  rw [hn]
  apply TDLean.Constructive.Cx.nat_mod_eq_of_dvdP
  obtain ⟨c1, hc1⟩ := invp_mul hp q hpq
  obtain ⟨c2, hc2⟩ := invp_mul hq p hqp
  obtain ⟨k1, hk1⟩ := cast_nat_mod r p
  obtain ⟨k2, hk2⟩ := cast_nat_mod r q
  generalize r % p = rp at hk1 ⊢
  generalize r % q = rq at hk2 ⊢
  refine dvd_mulN hq hqp ⟨m * c1 * (rp : Int) - m * k1 + m * (invp q p : Int) * (rq : Int), ?_⟩
    ⟨m * c2 * (rq : Int) - m * k2 + m * (invp p q : Int) * (rp : Int), ?_⟩
  · push_cast
    linear_combination (m : Int) * (rp : Int) * hc1 + (m : Int) * hk1
  · push_cast
    linear_combination (m : Int) * (rq : Int) * hc2 + (m : Int) * hk2

/-- **`e(mr/pq) = e(m q' (r mod p)/p) · e(m p' (r mod q)/q)`**. -/
theorem eQ_splitN {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : ¬ (p : Int) ∣ (q : Int))
    (hqp : ¬ (q : Int) ∣ (p : Int)) (hn : n + 1 = p * q) (m r : Nat) :
    Eqv (eQ n (m * r)) (eQ (p - 1) (m * invp p q * (r % p)) * eQ (q - 1) (m * invp q p * (r % q))) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hq0 : 0 < q := by have := hq.1; omega
  refine eqv_trans (eQ_mod n _) (eqv_symm (eqv_trans (eQ_crtN hp0 hq0 hn _ _) (eqv_trans (eQ_mod n _) ?_)))
  rw [crt_idxN hp hq hpq hqp hn m r]
  exact eqv_refl _

/-! ## Characters -/

theorem zdvd_of_modN {p q : Nat} (h : q % p = 0) : (p : Int) ∣ (q : Int) := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  exact ⟨k, by rw [hk]; push_cast; rfl⟩

theorem invp_modN (p q : Nat) : invp p q = invp p (q % p) := by
  unfold invp; rw [Nat.pow_mod]

/-- `χ_p(q⁻¹) = χ_p(q)`. -/
theorem chiP_invN {p q : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (hpq : ¬ (p : Int) ∣ (q : Int)) :
    chiP p (invp p q) = chiP p q := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q % p := by
    rcases Nat.eq_zero_or_pos (q % p) with h | h
    · exfalso; exact hpq (zdvd_of_modN h)
    · exact h
  rw [invp_modN, chiP_invP hp h3 hq0 (Nat.mod_lt _ hp0), chiP_modP]

/-- `χ_p(q)² = 1` for `p ∤ q`. -/
theorem chiP_sqN {p q : Nat} (hpq : ¬ (p : Int) ∣ (q : Int)) : chiP p q * chiP p q = 1 := by
  have hz : chiP p q ≠ 0 := by
    unfold chiP
    rw [if_neg (fun h => hpq (zdvd_of_modN h))]
    split <;> decide
  rcases chiP_valsP p q with h | h | h
  · rw [h]; decide
  · exact absurd h hz
  · rw [h]; decide

/-! ## The Gauss sum -/

/-- `χ_p(u) e(c u/p)`. -/
abbrev gtN (p c u : Nat) : Cx := ofZ (chiP p u) * eQ (p - 1) (c * u)

/-- **The twisted Gauss sums mod `pq`**: `Σ_{r<pq} χ_{pq}(r) e(mr/pq) = χ_{pq}(m) · χ_p(q)χ_q(p) τ_p τ_q`. -/
theorem gaussN_K {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : ¬ (p : Int) ∣ (q : Int)) (hqp : ¬ (q : Int) ∣ (p : Int)) (hn : n + 1 = p * q) (m : Nat) :
    Eqv (gaussG n (chiN p q) m)
      (ofZ (chiN p q m) * (ofZ (chiP p q * chiP q p) * (tauGc (p - 1) (chiP p) * tauGc (q - 1) (chiP q)))) := by
  unfold gaussG
  rw [hn]
  have e1 : Eqv (esum (fun r => ofZ (chiN p q r) * eQ n (m * r)) (p * q))
      (esum (fun r => (fun u v => gtN p (m * invp p q) u * gtN q (m * invp q p) v) (r % p) (r % q)) (p * q)) :=
    esum_respects' fun r _ => eqv_trans (mul_respects (eqv_refl _) (eQ_splitN hp hq hpq hqp hn m r))
      (eqv_symm (tau_pairP _ _ _ _))
  have e2 := crtN hp hpq (fun u v => gtN p (m * invp p q) u * gtN q (m * invp q p) v)
  have e3 := eqv_symm (esum_mul_esum (gtN p (m * invp p q)) (gtN q (m * invp q p)) q p)
  have e4 := mul_respects (gaussPP hp h3 (m * invp p q)) (gaussPP hq hq3 (m * invp q p))
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 (eqv_trans (tau_pairP _ _ _ _) ?_))))
  have hc : chiP p (m * invp p q) * chiP q (m * invp q p) = chiN p q m * (chiP p q * chiP q p) := by
    rw [chiP_mulLP hp h3, chiP_mulLP hq hq3, chiP_invN hp h3 hpq, chiP_invN hq hq3 hqp, chiN, chiP_modP,
      chiP_modP]
    ring
  rw [hc]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _)

theorem chiN_one {p q : Nat} (h3 : 3 ≤ p) (hq3 : 3 ≤ q) : chiN p q 1 = 1 := by
  unfold chiN; rw [chiP_modP, chiP_modP, chiP_oneP h3, chiP_oneP hq3]; rfl

/-- **`τ_{pq} = χ_p(q) χ_q(p) τ_p τ_q`**. -/
theorem tauN_eq {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : ¬ (p : Int) ∣ (q : Int)) (hqp : ¬ (q : Int) ∣ (p : Int)) (hn : n + 1 = p * q) :
    Eqv (tauGc n (chiN p q)) (ofZ (chiP p q * chiP q p) * (tauGc (p - 1) (chiP p) * tauGc (q - 1) (chiP q))) := by
  have e : Eqv (tauGc n (chiN p q)) (gaussG n (chiN p q) 1) :=
    esum_respects' fun r _ => by
      show Eqv (ofZ (chiN p q r) * eQ n r) (ofZ (chiN p q r) * eQ n (1 * r))
      rw [Nat.one_mul]; exact eqv_refl _
  refine eqv_trans e (eqv_trans (gaussN_K hp hq h3 hq3 hpq hqp hn 1) ?_)
  rw [chiN_one h3 hq3]
  exact one_mul41 _

/-- **The twist identity mod `pq`**: `Σ_{r<pq} χ_{pq}(r) e(mr/pq) = χ_{pq}(m) τ_{pq}` for every `m`. -/
theorem gaussN {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : ¬ (p : Int) ∣ (q : Int)) (hqp : ¬ (q : Int) ∣ (p : Int)) (hn : n + 1 = p * q) (m : Nat) :
    Eqv (gaussG n (chiN p q) m) (ofZ (chiN p q m) * tauGc n (chiN p q)) :=
  eqv_trans (gaussN_K hp hq h3 hq3 hpq hqp hn m)
    (mul_respects (eqv_refl _) (eqv_symm (tauN_eq hp hq h3 hq3 hpq hqp hn)))

/-- **`τ_{pq}² = χ_p(−1) χ_q(−1) · pq`**. -/
theorem tauN_sq {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : ¬ (p : Int) ∣ (q : Int)) (hqp : ¬ (q : Int) ∣ (p : Int)) (hn : n + 1 = p * q) :
    Eqv (tauGc n (chiN p q) * tauGc n (chiN p q))
      (ofZ (chiP p (p - 1) * chiP q (q - 1) * ((p * q : Nat) : Int))) := by
  have et := tauN_eq hp hq h3 hq3 hpq hqp hn
  refine eqv_trans (mul_respects et et) (eqv_trans (tau_pairP _ _ _ _) ?_)
  have hk : chiP p q * chiP q p * (chiP p q * chiP q p) = 1 := by
    have h1 := chiP_sqN hpq
    have h2 := chiP_sqN hqp
    calc chiP p q * chiP q p * (chiP p q * chiP q p) = (chiP p q * chiP p q) * (chiP q p * chiP q p) := by ring
      _ = 1 := by rw [h1, h2]; rfl
  rw [hk]
  refine eqv_trans (one_mul41 _) ?_
  refine eqv_trans (CE.eqv [tauGc (p - 1) (chiP p), tauGc (q - 1) (chiP q)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (tauP_sqP hp h3) (tauP_sqP hq hq3)) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
  rw [show chiP p (p - 1) * (p : Int) * (chiP q (q - 1) * (q : Int)) =
    chiP p (p - 1) * chiP q (q - 1) * ((p * q : Nat) : Int) by push_cast; ring]
  exact eqv_refl _

/-- **`τ_{pq}² = pq`** for `p ≡ q ≡ 3 (mod 4)` (`χ_{pq}(−1) = 1`). -/
theorem tauN_sq_pq {p q n : Nat} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hpq : ¬ (p : Int) ∣ (q : Int)) (hqp : ¬ (q : Int) ∣ (p : Int)) (hn : n + 1 = p * q) :
    Eqv (tauGc n (chiN p q) * tauGc n (chiN p q)) (ofZ ((p * q : Nat) : Int)) := by
  have h := tauN_sq hp hq (by omega) (by omega) hpq hqp hn
  rw [CF.chiPQ_neg_one hp hq hp4 hq4, Int.one_mul] at h
  exact h

/-- Distinct primes do not divide each other. -/
theorem not_dvd_primeN {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) : ¬ (p : Int) ∣ (q : Int) := by
  intro h
  have h' : p ∣ q := by
    have := Int.natAbs_dvd_natAbs.2 h
    exact this
  rcases hq.2 p h' with h1 | h1
  · have := hp.1; omega
  · exact hpq h1

end TDLean.Millennium.BSD.MCx
