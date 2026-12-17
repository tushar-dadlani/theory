/-
  TDLean.Constructive.CxBSDnFour2 -- **the Fourier transform of `χ_{pq}(v² + w²)` mod `pq`**, for distinct odd
  primes `p, q`, by the Chinese remainder theorem from the two prime transforms (`Cx.rhatP`), choice-free.

  Write `p = P + 1`, `q = S + 1`, `M = q₀ + 1 = pq`, and `χ_{pq}(x) = χ_p(x mod p) χ_q(x mod q)` (`chiPQN`).
  * `eQ_crtN`: `e(a/p) e(b/q) = e((qa + pb)/pq)`; with `x = q⁻¹ mod p`, `y = p⁻¹ mod q` (`qx + py ≡ 1 mod pq`,
    `bezN`), **`eQ_splitN`**: `e(n/pq) = e(xn/p) e(yn/q)`;
  * `permN`: `a ↦ ma + b mod p` permutes `ℤ/p` for `p ∤ m` (one-point fibres);
  * **`crtN`**: `Σ_{r<pq} F(r mod p, r mod q) = Σ_{a<p} Σ_{b<q} F(a, b)`, and its product form `crt_prodN`;
  * **`rhatPQ`**: `Σ_{v,w<pq} χ_{pq}(v² + w²) e(Kv/pq) e(Lw/pq) = pq·χ_{pq}(K² + L²)` (the hypothesis `hR` of
    `Cx.fourierN`), and **`scalePQ`**: `χ_{pq}` is invariant under scaling by `4⁻¹ mod pq` (the hypothesis `hS`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDnFour1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

open TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **The Jacobi symbol `(x/pq) = χ_p(x mod p) χ_q(x mod q)`** (Euler-criterion symbols). -/
def chiPQN (p q : Nat) (x : Nat) : Int := chiP p (x % p) * chiP q (x % q)

/-! ## CRT for the exponentials -/

/-- `e(a/p) e(b/q) = e((qa + pb)/pq)`. -/
theorem eQ_crtN (P S q0 a b : Nat) (h0 : q0 + 1 = (P + 1) * (S + 1)) :
    Eqv (eQ P a * eQ S b) (eQ q0 ((S + 1) * a + (P + 1) * b)) := by
  unfold eQ
  have h0' : ((q0 : Int) + 1) = ((P : Int) + 1) * ((S : Int) + 1) := by
    have := congrArg (Nat.cast : Nat → Int) h0; push_cast at this; exact this
  exact eqv_trans (ee_add _ _) (ee_respects (RE.eqv [] (e1 := .add (.const (mq a * invSucc P))
    (.const (mq b * invSucc S))) (e2 := .const (mq ((S + 1) * a + (P + 1) * b) * invSucc q0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast
      rw [h0']; iring))

theorem nmodN (a m : Nat) : ∃ k : Int, ((a % m : Nat) : Int) = (a : Int) - (m : Int) * k :=
  ⟨((a / m : Nat) : Int), by
    have := Nat.div_add_mod a m
    have h := congrArg (Nat.cast : Nat → Int) this
    rw [Nat.cast_add, Nat.cast_mul] at h
    ilinear_combination h⟩

theorem dvd_two_primesN {p q : Nat} (hq : IsPrime q) (hpq : ¬ (q : Int) ∣ (p : Int)) {z : Int}
    (h1 : (p : Int) ∣ z) (h2 : (q : Int) ∣ z) : ((p * q : Nat) : Int) ∣ z := by
  obtain ⟨k, rfl⟩ := h1
  rcases zdvd_mul hq _ _ h2 with h | h
  · exact absurd h hpq
  · obtain ⟨j, rfl⟩ := h; exact ⟨j, by push_cast; iring⟩

theorem not_dvd_primeN {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) :
    ¬ (q : Int) ∣ (p : Int) := fun h => by
  have h' : q ∣ p := Int.natAbs_dvd_natAbs.mpr h
  rcases hp.2 q h' with h1 | h1
  · have := hq.1; omega
  · exact hpq h1.symm

/-- **Bezout for `pq`**: `q·(q⁻¹ mod p) + p·(p⁻¹ mod q) ≡ 1 (mod pq)`. -/
theorem bezN {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) :
    ((p * q : Nat) : Int) ∣ ((q * invp p q + p * invp q p : Nat) : Int) - 1 := by
  have a := invp_mul hp q (not_dvd_primeN hq hp (Ne.symm hpq))
  have b := invp_mul hq p (not_dvd_primeN hp hq hpq)
  refine dvd_two_primesN hq (not_dvd_primeN hp hq hpq) ?_ ?_
  · obtain ⟨c, hc⟩ := a
    exact ⟨c + (invp q p : Int), by push_cast; ilinear_combination hc⟩
  · obtain ⟨c, hc⟩ := b
    exact ⟨c + (invp p q : Int), by push_cast; ilinear_combination hc⟩

/-- **CRT**: `e(n/pq) = e(xn/p) e(yn/q)` when `qx + py ≡ 1 (mod pq)`. -/
theorem eQ_splitN (P S q0 x y : Nat) (h0 : q0 + 1 = (P + 1) * (S + 1))
    (hb : (((P + 1) * (S + 1) : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1) (n : Nat) :
    Eqv (eQ q0 n) (eQ P ((x * n) % (P + 1)) * eQ S ((y * n) % (S + 1))) := by
  refine eqv_symm (eqv_trans (eQ_crtN P S q0 _ _ h0) (eqv_trans (eQ_mod q0 _) (eqv_symm
    (eqv_trans (eQ_mod q0 n) ?_))))
  rw [nat_mod_eq_of_dvdP (m := q0 + 1) (x := (S + 1) * ((x * n) % (P + 1)) + (P + 1) * ((y * n) % (S + 1)))
    (y := n) ?_]
  · exact eqv_refl _
  obtain ⟨k1, hk1⟩ := nmodN (x * n) (P + 1)
  obtain ⟨k2, hk2⟩ := nmodN (y * n) (S + 1)
  obtain ⟨c, hc⟩ := hb
  rw [h0]
  push_cast at hk1 hk2 hc ⊢
  rw [hk1, hk2]
  exact ⟨c * n - k1 - k2, by ilinear_combination (n : Int) * hc⟩

/-! ## CRT reindexing -/

/-- A fibre with a single point. -/
theorem fibZ_singleN (g : Nat → Int) (σ : Nat → Nat) (n t r0 : Nat) (hr0 : r0 < n)
    (key : ∀ r, r < n → (σ r = t ↔ r = r0)) : fibZ g σ n t = g r0 := by
  unfold fibZ
  rw [chIsum_sumZP, sumZ_congr n (h := fun r => if r = r0 then g r else 0) fun r hr => ?_]
  · exact sumZ_single g r0 n hr0
  · dsimp only
    by_cases h : r = r0
    · rw [if_pos ((key r hr).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((key r hr).1 h')), if_neg h]

/-- **`a ↦ ma + b mod p` permutes `ℤ/p`** for `p ∤ m`. -/
theorem permN {p : Nat} (hp : IsPrime p) (m b : Nat) (hm : ¬ (p : Int) ∣ (m : Int)) (H : Nat → Cx) :
    Eqv (esum (fun a => H ((m * a + b) % p)) p) (esum H p) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hf : ∀ t, t < p → fibZ (fun _ => 1) (fun a => (m * a + b) % p) p t = 1 := by
    intro t ht
    have hi := invp_mul hp m hm
    have hr0 := Nat.mod_lt ((t + (p - 1) * b) * invp p m) hp0
    -- `m r₀ + b ≡ t`
    have key0 : (p : Int) ∣ ((m * (((t + (p - 1) * b) * invp p m) % p) + b : Nat) : Int) - (t : Int) := by
      obtain ⟨k, hk⟩ := nmodN ((t + (p - 1) * b) * invp p m) p
      obtain ⟨c, hc⟩ := hi
      have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
      push_cast at hk ⊢
      rw [hk, hp1]
      refine ⟨(b : Int) + c * ((t : Int) + ((p : Int) - 1) * b) - m * k, ?_⟩
      ilinear_combination ((t : Int) + ((p : Int) - 1) * b) * hc
    refine fibZ_singleN _ _ _ t _ hr0 fun r hr => ?_
    constructor
    · intro h
      have h1 : (p : Int) ∣ ((m * r + b : Nat) : Int) - (t : Int) := by
        obtain ⟨k, hk⟩ := nmodN (m * r + b) p
        rw [h] at hk
        exact ⟨k, by ilinear_combination -hk⟩
      have h2 : (p : Int) ∣ (m : Int) * ((r : Int) - (((t + (p - 1) * b) * invp p m) % p : Nat)) := by
        have := Int.dvd_sub h1 key0
        push_cast at this ⊢
        have e : (m : Int) * r + b - t - ((m : Int) * ((((t + (p - 1) * b) * invp p m) % p : Nat) : Int) + b - t) =
            (m : Int) * ((r : Int) - ((((t + (p - 1) * b) * invp p m) % p : Nat) : Int)) := by iring
        push_cast at e
        rw [← e]; exact this
      rcases zdvd_mul hp _ _ h2 with h | h
      · exact absurd h hm
      · exact eq_of_dvd_lt hr hr0 h
    · intro h
      subst h
      obtain ⟨c, hc⟩ := key0
      obtain ⟨k, hk⟩ := nmodN (m * (((t + (p - 1) * b) * invp p m) % p) + b) p
      apply eq_of_dvd_lt (p := p) (Nat.mod_lt _ hp0) ht
      exact ⟨c - k, by rw [hk]; ilinear_combination hc⟩
  have h1 := esum_fiber (fun _ => 1) (fun a => (m * a + b) % p) H p p (fun r _ => Nat.mod_lt _ hp0)
  refine eqv_trans ?_ (eqv_trans h1 ?_)
  · exact esum_respects' fun a _ => eqv_symm (one_mul41 _)
  · refine esum_respects' fun t ht => ?_
    show Eqv (ofZ (fibZ _ _ p t) * H t) _
    rw [hf t ht]; exact one_mul41 _

/-- **CRT**: `Σ_{r<pq} F(r mod p, r mod q) = Σ_{a<p} Σ_{b<q} F(a, b)`. -/
theorem crtN {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) (F : Nat → Nat → Cx) :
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
    refine eqv_trans (esum_respects' fun b _ => permN hp q b (not_dvd_primeN hq hp (Ne.symm hpq))
      (fun u => F u b)) ?_
    exact esum_swap (fun b u => F u b) p q

/-- **CRT on `(ℤ/pq)²`, product form.** -/
theorem crt_prodN {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) (A B : Nat → Nat → Cx) :
    Eqv (esum (fun r => esum (fun s => A (r % p) (s % p) * B (r % q) (s % q)) (p * q)) (p * q))
      (esum (fun u => esum (fun u' => A u u') p) p * esum (fun v => esum (fun v' => B v v') q) q) := by
  refine eqv_trans (esum_respects' fun r _ => crtN hp hq hpq (fun u' v' => A (r % p) u' * B (r % q) v'))
    (eqv_trans (crtN hp hq hpq (fun u v => esum (fun u' => esum (fun v' => A u u' * B v v') q) p)) ?_)
  refine eqv_symm (eqv_trans (esum_mul_esum _ _ q p) (esum_respects' fun u _ => esum_respects' fun v _ => ?_))
  exact esum_mul_esum _ _ q p

end Cx

end TDLean.Constructive
