/-
  TDLean.Constructive.CxBSDkFour -- **the Jacobi symbol `χ_n = (·/n)` of a squarefree odd `n = ∏ ps` and the
  mod-`n` inputs of the Fourier identity**, by induction on the list of primes with the Chinese remainder theorem
  for a coprime pair `(p, n')`; choice-free.

  * `legK ps z = ∏_{p ∈ ps} (z/p)` (Euler-criterion symbols `CF.leg`), `chiK ps x = legK ps x` on `ℕ`;
    multiplicative (`legK_mul`), periodic mod `∏ ps` (`legK_congr`, `legK_mod`), invariant under unit squares
    (`legK_sq_mul`), `|legK| ≤ 1`;
  * `bezK`: `n' x ≡ 1 (mod p)` and `p y ≡ 1 (mod n')` for `p ∤ n'`; `crt_prodK`: CRT on `(ℤ/pn')²`;
  * **`rhatK`**: `Σ_{v,w<n} χ_n(v² + w²) e(Kv/n) e(Lw/n) = n·χ_n(K² + L²)` (the hypothesis `hR` of
    `Cx.fourierN`/`Cx.LatGN_transform`), for distinct odd primes `ps`, by induction from `rhatP`;
  * **`scaleK`**: `χ_n` is invariant under scaling by `4⁻¹ mod n` (the hypothesis `hS`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDnFour3
import TDLean.Millennium.BSDnGauss1
import TDLean.Millennium.BSDkGenocchi

namespace TDLean.Constructive

open Q

namespace Cx

open TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The Jacobi symbol of `∏ ps` -/

/-- `∏_{p ∈ ps} (z/p)`. -/
def legK : List Nat → Int → Int
  | [], _ => 1
  | p :: ps, z => leg p z * legK ps z

/-- **The Jacobi symbol `(x/n)`, `n = ∏ ps`**, on natural numbers. -/
def chiK (ps : List Nat) (x : Nat) : Int := legK ps (x : Int)

/-- The hypotheses on the list: odd primes (at least `3`). -/
abbrev OddPrimes (ps : List Nat) : Prop := ∀ p ∈ ps, IsPrime p ∧ 3 ≤ p

theorem legK_congr : ∀ (ps : List Nat) {u v : Int}, ((ps.prod : Nat) : Int) ∣ u - v → legK ps u = legK ps v
  | [], _, _, _ => rfl
  | p :: ps, u, v, h => by
    rw [List.prod_cons, Nat.cast_mul] at h
    show leg p u * legK ps u = leg p v * legK ps v
    rw [leg_congr p (Int.dvd_trans ⟨_, rfl⟩ h), legK_congr ps (Int.dvd_trans ⟨(p : Int), Int.mul_comm _ _⟩ h)]

theorem legK_mod (ps : List Nat) (Y M : Nat) (hd : ((ps.prod : Nat) : Int) ∣ (M : Int)) :
    legK ps ((Y % M : Nat) : Int) = legK ps (Y : Int) := by
  refine legK_congr ps ?_
  obtain ⟨k, hk⟩ := nmodN Y M
  obtain ⟨c, hc⟩ := hd
  rw [hk]
  exact ⟨-(c * k), by rw [hc]; ring⟩

theorem legK_mul : ∀ {ps : List Nat}, OddPrimes ps → ∀ u v : Int, legK ps (u * v) = legK ps u * legK ps v
  | [], _, _, _ => rfl
  | p :: ps, h, u, v => by
    show leg p (u * v) * legK ps (u * v) = (leg p u * legK ps u) * (leg p v * legK ps v)
    rw [leg_mul (h p List.mem_cons_self).1 (h p List.mem_cons_self).2,
      legK_mul (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    ring

theorem legK_sq_mul : ∀ {ps : List Nat}, OddPrimes ps → ∀ t u : Int, (∀ p ∈ ps, ¬ (p : Int) ∣ t) →
    legK ps (t ^ 2 * u) = legK ps u
  | [], _, _, _, _ => rfl
  | p :: ps, h, t, u, ht => by
    show leg p (t ^ 2 * u) * legK ps (t ^ 2 * u) = leg p u * legK ps u
    rw [leg_sq_mul (h p List.mem_cons_self).1 (h p List.mem_cons_self).2 _ _ (ht p List.mem_cons_self),
      legK_sq_mul (fun x hx => h x (List.mem_cons_of_mem _ hx)) t u
        (fun x hx => ht x (List.mem_cons_of_mem _ hx))]

theorem legK_bd : ∀ {ps : List Nat}, OddPrimes ps → ∀ z : Int, -1 ≤ legK ps z ∧ legK ps z ≤ 1
  | [], _, _ => by show (-1 : Int) ≤ 1 ∧ (1 : Int) ≤ 1; exact ⟨by decide, by decide⟩
  | p :: ps, h, z => by
    show -1 ≤ leg p z * legK ps z ∧ leg p z * legK ps z ≤ 1
    have h1 := leg_le (h p List.mem_cons_self).1 (h p List.mem_cons_self).2 z
    have h2 := legK_bd (fun x hx => h x (List.mem_cons_of_mem _ hx)) z
    rcases (show leg p z = -1 ∨ leg p z = 0 ∨ leg p z = 1 by omega) with e | e | e <;>
      rcases (show legK ps z = -1 ∨ legK ps z = 0 ∨ legK ps z = 1 by omega) with e' | e' | e' <;>
      rw [e, e'] <;> exact ⟨by decide, by decide⟩

theorem chiK_natAbs {ps : List Nat} (h : OddPrimes ps) (x : Nat) : (chiK ps x).natAbs ≤ 1 := by
  have := legK_bd h (x : Int)
  unfold chiK
  omega

/-- A divisor of an element of the list divides the product. -/
theorem dvd_prod_of_memK : ∀ {ps : List Nat} {r : Nat}, r ∈ ps → r ∣ ps.prod
  | [], _, h => absurd h List.not_mem_nil
  | p :: ps, r, h => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with e | e
    · subst e; exact ⟨ps.prod, rfl⟩
    · exact Nat.dvd_trans (dvd_prod_of_memK e) ⟨p, Nat.mul_comm _ _⟩

/-- Units mod `∏ ps` are units mod each `p`. -/
theorem unitK {ps : List Nat} (h : OddPrimes ps) {a b M : Nat} (hM : ((ps.prod : Nat) : Int) ∣ (M : Int))
    (hb : (M : Int) ∣ (a : Int) * (b : Int) - 1) : ∀ p ∈ ps, ¬ (p : Int) ∣ (b : Int) := fun p hp => by
  obtain ⟨c, hc⟩ := dvd_prod_of_memK hp
  have hd : (p : Int) ∣ ((ps.prod : Nat) : Int) := ⟨(c : Int), by rw [hc, Nat.cast_mul]⟩
  exact unit_of_bezN (h p hp).2 (Int.dvd_trans (Int.dvd_trans hd hM) hb)

/-! ## Bezout and CRT for a coprime pair `(p, M)` -/

/-- `M x ≡ 1 (mod p)` and `p y ≡ 1 (mod M)` for a prime `p ∤ M`. -/
theorem bezK {p M : Nat} (hp : IsPrime p) (hpM : ¬ (p : Int) ∣ (M : Int)) (hM : 0 < M) :
    ∃ x y : Nat, (p : Int) ∣ (M : Int) * (x : Int) - 1 ∧ (M : Int) ∣ (p : Int) * (y : Int) - 1 := by
  obtain ⟨t, ht⟩ := invp_mul hp M hpM
  refine ⟨invp p M, ((((M : Int) - 1) * t) % (M : Int)).toNat, ⟨t, ht⟩, ?_⟩
  have hM' : (0 : Int) < (M : Int) := by omega
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]
  exact ⟨(M : Int) * (invp p M : Int) - 1 - (invp p M : Int) - (p : Int) * ((((M : Int) - 1) * t) / (M : Int)),
    by linear_combination (-((M : Int) - 1)) * ht⟩

/-- **CRT on `(ℤ/pM)²`, product form**, for a prime `p ∤ M`. -/
theorem crt_prodK {p M : Nat} (hp : IsPrime p) (hpM : ¬ (p : Int) ∣ (M : Int)) (A B : Nat → Nat → Cx) :
    Eqv (esum (fun r => esum (fun s => A (r % p) (s % p) * B (r % M) (s % M)) (p * M)) (p * M))
      (esum (fun u => esum (fun u' => A u u') p) p * esum (fun v => esum (fun v' => B v v') M) M) := by
  refine eqv_trans (esum_respects' fun r _ => TDLean.Millennium.BSD.MCx.crtN hp hpM (fun u' v' => A (r % p) u' * B (r % M) v'))
    (eqv_trans (TDLean.Millennium.BSD.MCx.crtN hp hpM (fun u v => esum (fun u' => esum (fun v' => A u u' * B v v') M) p)) ?_)
  refine eqv_symm (eqv_trans (esum_mul_esum _ _ M p) (esum_respects' fun u _ => esum_respects' fun v _ => ?_))
  exact esum_mul_esum _ _ M p

theorem not_dvd_prodK {p : Nat} (hp : IsPrime p) {ps : List Nat} (hps : ∀ r ∈ ps, IsPrime r) (hpn : p ∉ ps) :
    ¬ (p : Int) ∣ ((ps.prod : Nat) : Int) := fun h =>
  hpn (mem_of_dvd_prodK hp ps hps (Int.natAbs_dvd_natAbs.mpr h))

theorem eQ_oneK (n : Nat) : Eqv (eQ 0 n) (ofR (R.ofQ 1)) :=
  eqv_trans (eQ_mod 0 n) (by rw [Nat.mod_one]; exact eQ_zeroP 0)

/-! ## The transform of `χ_n(v² + w²)` mod `n` -/

/-- **The transform of `χ_n(v² + w²)` mod `n = ∏ ps`**:
`Σ_{v,w<n} χ_n(v² + w²) e(Kv/n) e(Lw/n) = n·χ_n(K² + L²)`, for distinct odd primes `ps`. -/
theorem rhatK : ∀ ps : List Nat, OddPrimes ps → ps.Pairwise (fun a b => a ≠ b) → ∀ q0 : Nat,
    q0 + 1 = ps.prod → ∀ K L : Nat,
    Eqv (esum (fun v => esum (fun w => fBN q0 (chiK ps) K L v w) (q0 + 1)) (q0 + 1))
      (ofZ (((q0 + 1 : Nat) : Int) * chiK ps ((K * K + L * L) % (q0 + 1))))
  | [], _, _, q0, h0, K, L => by
    rw [List.prod_nil] at h0
    obtain rfl : q0 = 0 := by omega
    show Eqv (ofR (R.ofQ 0) + (ofR (R.ofQ 0) + fBN 0 (chiK []) K L 0 0)) _
    refine eqv_trans (zero_add' _) (eqv_trans (zero_add' _) ?_)
    show Eqv (ofZ 1 * (eQ 0 ((K * 0) % (0 + 1)) * eQ 0 ((L * 0) % (0 + 1)))) (ofZ (((0 + 1 : Nat) : Int) * 1))
    rw [show (((0 + 1 : Nat) : Int) * 1) = 1 by rfl]
    refine eqv_trans (one_mul41 _) (eqv_trans (mul_respects (eQ_oneK _) (eQ_oneK _)) ?_)
    exact eqv_trans (mul_respects (eqv_symm ofZ_one) (eqv_refl _)) (eqv_trans (one_mul41 _) (eqv_symm ofZ_one))
  | p :: ps, hps, hnd, q0, h0, K, L => by
    have hp := (hps p List.mem_cons_self).1
    have hp3 := (hps p List.mem_cons_self).2
    have hps' : OddPrimes ps := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hnd' := (List.pairwise_cons.mp hnd).2
    have hpn : p ∉ ps := fun hm => (List.pairwise_cons.mp hnd).1 p hm rfl
    have hM0 : 0 < ps.prod := prod_posK ps fun x hx => by have := (hps' x hx).2; omega
    have hpM := not_dvd_prodK hp (fun x hx => (hps' x hx).1) hpn
    obtain ⟨S, hS⟩ : ∃ S, S + 1 = ps.prod := ⟨ps.prod - 1, by omega⟩
    have ih := rhatK ps hps' hnd' S hS
    rw [List.prod_cons, ← hS] at h0
    rw [← hS] at hpM hM0
    obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
    obtain ⟨x, y, hx, hy⟩ := bezK hp hpM hM0
    have hxu : ¬ ((P + 1 : Nat) : Int) ∣ (x : Int) := unit_of_bezN hp3 hx
    have hdS : ((ps.prod : Nat) : Int) ∣ ((S + 1 : Nat) : Int) := by rw [hS]
    have hyu : ∀ r ∈ ps, ¬ (r : Int) ∣ (y : Int) := unitK hps' hdS hy
    have hdp : ((P + 1 : Nat) : Int) ∣ ((q0 + 1 : Nat) : Int) := ⟨((S + 1 : Nat) : Int), by rw [h0]; push_cast; ring⟩
    have hdq : ((ps.prod : Nat) : Int) ∣ ((q0 + 1 : Nat) : Int) :=
      Int.dvd_trans hdS ⟨((P + 1 : Nat) : Int), by rw [h0]; push_cast; ring⟩
    have hb' : (((P + 1) * (S + 1) : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1 := by
      have h1 : ((P + 1 : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1 := by
        obtain ⟨c, hc⟩ := hx
        exact ⟨c + (y : Int), by push_cast at hc ⊢; linear_combination hc⟩
      have h2 : ((S + 1 : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1 := by
        obtain ⟨c, hc⟩ := hy
        exact ⟨c + (x : Int), by push_cast at hc ⊢; linear_combination hc⟩
      have := TDLean.Millennium.BSD.MCx.dvd_mulN hp hpM h2 h1
      rw [Nat.mul_comm] at this
      exact this
    -- pointwise factorisation
    have pt : ∀ v w, Eqv (fBN q0 (chiK ((P + 1) :: ps)) K L v w)
        (fBP P (x * K) (x * L) (v % (P + 1)) (w % (P + 1)) *
          fBN S (chiK ps) (y * K) (y * L) (v % (S + 1)) (w % (S + 1))) := by
      intro v w
      have eK := eqv_trans (eqv_symm (eQ_mod q0 (K * v))) (eQ_splitN P S q0 x y h0 hb' (K * v))
      have eL := eqv_trans (eqv_symm (eQ_mod q0 (L * w))) (eQ_splitN P S q0 x y h0 hb' (L * w))
      rw [mredqP, mredqP] at eK eL
      have hc : CGN (q0 + 1) (chiK ((P + 1) :: ps)) v w = CP (P + 1) (v % (P + 1)) (w % (P + 1)) *
          CGN (S + 1) (chiK ps) (v % (S + 1)) (w % (S + 1)) := by
        unfold CGN chiK CP
        show leg (P + 1) _ * legK ps _ = _
        rw [sq_modN, sq_modN, TDLean.Millennium.BSD.MCx.chiP_modP, chiP_legP hp hp3, leg_mod_mulN _ _ _ hdp, legK_mod ps _ _ hdq,
          legK_mod ps _ _ hdS]
      show Eqv (ofZ (CGN (q0 + 1) _ v w) * (eQ q0 ((K * v) % (q0 + 1)) * eQ q0 ((L * w) % (q0 + 1)))) _
      rw [hc]
      exact eqv_trans (mul_respects (eqv_refl _) (mul_respects eK eL)) (fB_alg _ _ 0 0 0 0 _ _ _ _)
    rw [show q0 + 1 = (P + 1) * (S + 1) from h0] at *
    refine eqv_trans (esum_respects' fun v _ => esum_respects' fun w _ => pt v w) ?_
    refine eqv_trans (crt_prodK hp hpM (fBP P (x * K) (x * L)) (fBN S (chiK ps) (y * K) (y * L))) ?_
    refine eqv_trans (mul_respects (rhatP P hp hp3 _ _) (ih _ _)) ?_
    refine eqv_trans (eqv_symm (ofZ_mul _ _)) (eqv_of_eqP (congrArg ofZ ?_))
    have hyK : legK ps ((((y * K) * (y * K) + (y * L) * (y * L)) % (S + 1) : Nat) : Int) =
        legK ps ((K * K + L * L : Nat) : Int) := by
      rw [legK_mod ps _ _ hdS, show (((y * K) * (y * K) + (y * L) * (y * L) : Nat) : Int) =
        (y : Int) ^ 2 * ((K * K + L * L : Nat) : Int) by push_cast; ring]
      exact legK_sq_mul hps' _ _ hyu
    unfold chiK
    show _ = _ * (leg (P + 1) _ * legK ps _)
    rw [hyK, leg_scaleN hp hp3 hxu, leg_mod_mulN _ _ _ (by rw [← h0]; exact hdp),
      legK_mod ps _ _ (by rw [← h0]; exact hdq)]
    push_cast; ring

/-- **`χ_n` is invariant under scaling by `c = 4⁻¹ mod n`.** -/
theorem scaleK {ps : List Nat} (hps : OddPrimes ps) {q0 : Nat} (h0 : q0 + 1 = ps.prod) (hq0 : q0 % 2 = 0)
    (k l : Nat) :
    chiK ps (((c4P q0 * k) * (c4P q0 * k) + (c4P q0 * l) * (c4P q0 * l)) % (q0 + 1)) =
      chiK ps ((k * k + l * l) % (q0 + 1)) := by
  obtain ⟨m, hm⟩ := c4P_spec q0 hq0
  have hd : ((ps.prod : Nat) : Int) ∣ ((q0 + 1 : Nat) : Int) := by rw [h0]
  have hu : ((q0 + 1 : Nat) : Int) ∣ ((4 : Nat) : Int) * (c4P q0 : Int) - 1 := ⟨m, by push_cast at hm ⊢; rw [hm]; ring⟩
  unfold chiK
  rw [legK_mod ps _ _ hd, legK_mod ps _ _ hd]
  have e : (((c4P q0 * k) * (c4P q0 * k) + (c4P q0 * l) * (c4P q0 * l) : Nat) : Int) =
      (c4P q0 : Int) ^ 2 * ((k * k + l * l : Nat) : Int) := by push_cast; ring
  rw [e]
  exact legK_sq_mul hps _ _ (unitK hps hd hu)

end Cx

end TDLean.Constructive
