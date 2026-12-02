import TDLean.Millennium.BSDeGenocchiPQ
import TDLean.Audit.BridgeBSDnRank

/-!
# Bridge: `y² = x³ − (2p)²x` and `y² = x³ − (2pq)²x` have rank `0` over `ℚ`, with global minimal
model `y² = x³ − n²x` (classical)

The choice-free descents `CF.curve_points2P` (Genocchi, `p ≡ 5 mod 8`) and `CF.curve_points2PQ`
(Bastien, `p ≠ q ≡ 5 mod 8`) are the hypothesis `PtsTors` of `BridgeBSDnRank.EN_rank`:

* **`E2p_rank`**, **`E2pq_rank`**: `Module.rank ℤ (Ep n)(ℚ) = 0` for `n = 2p`, `n = 2pq`;
* **`no_odd_disc`**: no integral Weierstrass model has `c₆ = 0` and odd discriminant (`a₁` even gives
  `16 ∣ c₄`, so `2¹² ∣ c₄³ = 1728Δ`; `a₁` odd gives `c₄` odd);
* **`W2N_minimal`**: for odd `m`, `CF.Wp (2m) : y² = x³ − 4m²x` (`Δ = 2¹²m⁶`) is a global minimal model of
  `Ep (2m)` when every odd prime has valuation `≤ 6` in `Δ`. At `2` the valuation is `12`, so
  `WN_minimal` does not apply: a model `W'` with `v₂(Δ') < 12` has `v₂(u) = −1`, `v₂(Δ') = 0` and
  `c₆(W') = u⁶ c₆(E) = 0`, which `no_odd_disc` excludes;
* **`W2p_minimal`**, **`W2pq_minimal`**, **`rank_E2p`**, **`rank_E2pq`**.

Classical tier (mathlib's `ℚ`, point group, `Module.rank`, `padicValRat`).
-/

namespace TDLean.Audit.BridgeBSDeRank

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDnRank
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **`y² = x³ − (2p)²x` has rank `0` over `ℚ` for every prime `p ≡ 5 (mod 8)`.** -/
theorem E2p_rank {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) :
    Module.rank ℤ (Ep (2 * p)).toAffine.Point = 0 :=
  EN_rank (CF.curve_points2P hp h8)

/-- **`y² = x³ − (2pq)²x` has rank `0` over `ℚ` for distinct primes `p, q ≡ 5 (mod 8)`.** -/
theorem E2pq_rank {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p ≠ q) : Module.rank ℤ (Ep (2 * (p * q))).toAffine.Point = 0 :=
  EN_rank (CF.curve_points2PQ hp hq hp8 hq8 hpq)

/-! ## The minimal model at `2` -/

/-- **No integral model has `c₆ = 0` and odd discriminant.** -/
theorem no_odd_disc (W : WeierstrassCurve ℤ) (h6 : W.c₆ = 0) (hΔ : ¬ (2 : ℤ) ∣ W.Δ) : False := by
  have hrel := W.c_relation
  rw [h6] at hrel
  have hodd : W.Δ % 2 = 1 := by omega
  obtain ⟨s, hs | hs⟩ := Int.even_or_odd' W.a₁
  · have hc : W.c₄ = 16 * ((s ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + s * W.a₃)) := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hs]; ring
    rw [hc] at hrel
    have e : 1728 * W.Δ = 4096 * ((s ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + s * W.a₃)) ^ 3 := by
      rw [hrel]; ring
    generalize ((s ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + s * W.a₃)) ^ 3 = K at e
    omega
  · set T : ℤ := 2 * s ^ 2 + 2 * s + 2 * W.a₂
    set X : ℤ := 2 * T ^ 2 + 2 * T - 12 * (2 * W.a₄ + (2 * s + 1) * W.a₃)
    have hc : W.c₄ = 2 * X + 1 := by
      simp only [X, T, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hs]; ring
    have e : 1728 * W.Δ = 2 * (4 * X ^ 3 + 6 * X ^ 2 + 3 * X) + 1 := by rw [hrel, hc]; ring
    generalize 4 * X ^ 3 + 6 * X ^ 2 + 3 * X = K at e
    omega

theorem Ep_c6 (N : ℕ) : (Ep N).c₆ = 0 := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, Ep]
  ring

/-- **`y² = x³ − 4m²x` over `ℤ` is a global minimal model of `Ep (2m)`** for odd `m`, when every odd
prime has valuation at most `6` in `Δ = 2¹²m⁶`. -/
theorem W2N_minimal {m : ℕ} (hm2 : m % 2 = 1)
    (hle : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → padicValNat q (2 ^ 6 * (2 * m) ^ 6) ≤ 6) :
    IsMinimalModel (CF.Wp (2 * m)) (Ep (2 * m)) := by
  refine ⟨Wp_model _, fun W' ⟨C, hC⟩ q hq => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, Ep_disc, WeierstrassCurve.baseChange, map_Δ] at hΔ
  have h6 := congrArg WeierstrassCurve.c₆ hC
  rw [variableChange_c₆, Ep_c6, WeierstrassCurve.baseChange, map_c₆, mul_zero] at h6
  have hW6 : W'.c₆ = 0 := by
    have : ((W'.c₆ : ℤ) : ℚ) = 0 := (eq_intCast (algebraMap ℤ ℚ) W'.c₆).symm.trans h6.symm
    exact_mod_cast this
  set N : ℕ := 2 * m
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hD : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * ((2 ^ 6 * N ^ 6 : ℕ) : ℚ) := by
    rw [show ((W'.Δ : ℤ) : ℚ) = algebraMap ℤ ℚ W'.Δ from (eq_intCast _ _).symm, ← hΔ]
    push_cast; ring
  have hN0 : N ≠ 0 := by omega
  have hN' : (2 ^ 6 * N ^ 6 : ℕ) ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hN0)
  have hΔ0 : W'.Δ ≠ 0 := by
    intro h0
    rw [h0] at hD
    have : u ^ 12 * ((2 ^ 6 * N ^ 6 : ℕ) : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hu) (by exact_mod_cast hN')
    exact this (by rw [← hD]; simp)
  have hv := congrArg (padicValRat q) hD
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by exact_mod_cast hN'),
    padicValRat.pow hu, padicValRat.of_nat] at hv
  have hW : padicValInt q (CF.Wp N).Δ = padicValNat q (2 ^ 6 * N ^ 6) := by
    rw [CF.Wp_disc, show (2 : ℤ) ^ 6 * (N : ℤ) ^ 6 = ((2 ^ 6 * N ^ 6 : ℕ) : ℤ) by push_cast; rfl,
      padicValInt.of_nat]
  rw [hW]
  by_cases hq2 : q = 2
  · subst hq2
    have h12 : padicValNat 2 (2 ^ 6 * N ^ 6) = 12 := by
      have hm0 : m ≠ 0 := by omega
      rw [show 2 ^ 6 * N ^ 6 = 2 ^ 12 * m ^ 6 by simp only [N]; ring,
        padicValNat.mul (by norm_num) (pow_ne_zero _ hm0), padicValNat.prime_pow,
        padicValNat.pow _ hm0, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ m)]
    rw [h12] at hv ⊢
    by_contra hlt
    push_neg at hlt
    have hz : (0 : ℤ) ≤ (padicValInt 2 W'.Δ : ℤ) := Int.natCast_nonneg _
    have h0 : padicValInt 2 W'.Δ = 0 := by omega
    refine no_odd_disc W' hW6 fun hd => ?_
    have h1 : 1 ≤ padicValNat 2 W'.Δ.natAbs :=
      one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hΔ0) (by
        have := Int.natAbs_dvd_natAbs.mpr hd; simpa using this)
    rw [padicValInt] at h0
    omega
  · have hle' := hle q hq2
    have hu0 : 0 ≤ padicValRat q u := by
      by_contra h
      push_neg at h
      have : (0 : ℤ) ≤ (padicValInt q W'.Δ : ℤ) := Int.natCast_nonneg _
      omega
    omega

lemma val_disc_le2 {m : ℕ} (hle : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → padicValNat l (m ^ 6) ≤ 6)
    (hm0 : m ≠ 0) (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) : padicValNat l (2 ^ 6 * (2 * m) ^ 6) ≤ 6 := by
  rw [show 2 ^ 6 * (2 * m) ^ 6 = 2 ^ 12 * m ^ 6 by ring, padicValNat.mul (by norm_num) (pow_ne_zero _ hm0),
    padicValNat.pow _ (by norm_num), val_prime_leP l 2 Nat.prime_two, if_neg hl]
  have := hle l hl
  omega

/-- **`y² = x³ − (2p)²x` is a global minimal model of `Ep (2p)`** for an odd prime `p`. -/
theorem W2p_minimal {p : ℕ} (hp : IsPrime p) (hp2 : p % 2 = 1) :
    IsMinimalModel (CF.Wp (2 * p)) (Ep (2 * p)) :=
  W2N_minimal hp2 (val_disc_le2 (fun l _ _ => by
    rw [padicValNat.pow _ (isPrime_nat hp).ne_zero, val_prime_leP l p (isPrime_nat hp)]
    split_ifs <;> omega) (isPrime_nat hp).ne_zero)

/-- **`y² = x³ − (2pq)²x` is a global minimal model of `Ep (2pq)`** for distinct odd primes. -/
theorem W2pq_minimal {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp2 : p % 2 = 1) (hq2 : q % 2 = 1)
    (hpq : p ≠ q) : IsMinimalModel (CF.Wp (2 * (p * q))) (Ep (2 * (p * q))) := by
  have hp0 := (isPrime_nat hp).ne_zero
  have hq0 := (isPrime_nat hq).ne_zero
  refine W2N_minimal (by rw [Nat.mul_mod, hp2, hq2]) (val_disc_le2 (fun l _ _ => ?_)
    (Nat.mul_ne_zero hp0 hq0))
  rw [mul_pow, padicValNat.mul (pow_ne_zero _ hp0) (pow_ne_zero _ hq0), padicValNat.pow _ hp0,
    padicValNat.pow _ hq0, val_prime_leP l p (isPrime_nat hp), val_prime_leP l q (isPrime_nat hq)]
  split_ifs with h1 h2 <;> omega

/-- **Rank `0` for `y² = x³ − (2p)²x`, `p ≡ 5 (mod 8)` prime**: a global minimal model exists and
`rank E(ℚ) = 0`. -/
theorem rank_E2p {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep (2 * p)) ∧
      Module.rank ℤ (Ep (2 * p)).toAffine.Point = 0 :=
  ⟨CF.Wp (2 * p), W2p_minimal hp (by omega), E2p_rank hp h8⟩

/-- **Rank `0` for `y² = x³ − (2pq)²x`, `p ≠ q` primes `≡ 5 (mod 8)`.** -/
theorem rank_E2pq {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p ≠ q) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep (2 * (p * q))) ∧
      Module.rank ℤ (Ep (2 * (p * q))).toAffine.Point = 0 :=
  ⟨CF.Wp (2 * (p * q)), W2pq_minimal hp hq (by omega) (by omega) hpq, E2pq_rank hp hq hp8 hq8 hpq⟩

/-- Sanity instance: `10 = 2 · 5` is not a congruent number. -/
theorem rank_E10 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep (2 * 5)) ∧
    Module.rank ℤ (Ep (2 * 5)).toAffine.Point = 0 :=
  rank_E2p (Nat.prime_def.mp (by decide)) (by decide)

end TDLean.Audit.BridgeBSDeRank

/-- info: 'TDLean.Audit.BridgeBSDeRank.rank_E2p' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeRank.rank_E2p

/-- info: 'TDLean.Audit.BridgeBSDeRank.rank_E2pq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeRank.rank_E2pq
