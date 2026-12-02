import TDLean.Millennium.BSDkGenocchi
import TDLean.Audit.BridgeBSDnRank

/-!
# Bridge: Iskra's `y² = x³ − n²x` has rank `0` over `ℚ` (classical)

For `n = p₁⋯p_k` with `Iskra [p₁, …, p_k]` (primes `≡ 3 (mod 8)`, `(p_j/p_i) = −1` for `j < i`),
the choice-free `CF.curve_pointsK` (integer projective points are 2-torsion) gives, for mathlib's
curve `Ep n : y² = x³ − n²x` over `ℚ`:

* **`Ek_rank`**: `Module.rank ℤ (Ep n)(ℚ) = 0` (`n` is not a congruent number, Iskra 1996);
* **`Wk_minimal`**: `CF.Wp n : y² = x³ − n²x` over `ℤ` is a global minimal model of `Ep n`
  (`n` squarefree and odd, so every valuation of `Δ = 2⁶n⁶` is at most `6`);
* **`rank_Ek`**: `∃ W, IsMinimalModel W (Ep n) ∧ Module.rank ℤ (Ep n)(ℚ) = 0`.

Classical tier (mathlib's `ℚ`, point group, `Module.rank`, `padicValNat`).
-/

namespace TDLean.Audit.BridgeBSDkRank

open WeierstrassCurve TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Factor.EuclidLoop (IsPrime isPrime_iff)

/-- **Iskra: `y² = x³ − n²x` has rank `0` over `ℚ`.** -/
theorem Ek_rank {ps : List ℕ} (hI : CF.Iskra ps) : Module.rank ℤ (Ep ps.prod).toAffine.Point = 0 :=
  BridgeBSDnRank.EN_rank (CF.curve_pointsK hI)

/-- Valuations of a product of distinct odd primes: at most `1`, and `0` at `2`. -/
theorem val_prodK (l : ℕ) [hl : Fact l.Prime] : ∀ ps : List ℕ, (∀ r ∈ ps, IsPrime r ∧ r % 2 = 1) →
    ps.Pairwise (fun a b => a ≠ b) → padicValNat l ps.prod ≤ 1 ∧ (l = 2 → padicValNat l ps.prod = 0)
  | [], _, _ => by simp
  | r :: ps, hps, hnd => by
    have hr := (hps r List.mem_cons_self)
    have hrP : r.Prime := (isPrime_iff r).1 hr.1
    have hps' : ∀ x ∈ ps, IsPrime x ∧ x % 2 = 1 := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hrn : r ∉ ps := fun hm => (List.pairwise_cons.mp hnd).1 r hm rfl
    have hP0 : ps.prod ≠ 0 := Nat.pos_iff_ne_zero.mp
      (CF.prod_posK ps fun x hx => (hps' x hx).1.1)
    have ih := val_prodK l ps hps' (List.pairwise_cons.mp hnd).2
    rw [List.prod_cons, padicValNat.mul hrP.ne_zero hP0, val_prime_leP l r hrP]
    by_cases h : l = r
    · subst h
      have h0 : padicValNat l ps.prod = 0 := padicValNat.eq_zero_of_not_dvd fun hd =>
        hrn (CF.mem_of_dvd_prodK hr.1 ps (fun x hx => (hps' x hx).1) hd)
      rw [if_pos rfl, h0]
      exact ⟨le_refl _, fun h2 => by omega⟩
    · rw [if_neg h]
      exact ⟨by omega, fun h2 => by rw [ih.2 h2]⟩

/-- **`y² = x³ − n²x` is a global minimal model of `Ep n`** for Iskra's `n`. -/
theorem Wk_minimal {ps : List ℕ} (hI : CF.Iskra ps) : IsMinimalModel (CF.Wp ps.prod) (Ep ps.prod) := by
  have hps : ∀ x ∈ ps, IsPrime x ∧ x % 2 = 1 := fun x hx => ⟨(hI.1 x hx).1, by have := (hI.1 x hx).2; omega⟩
  have hP0 : ps.prod ≠ 0 := Nat.pos_iff_ne_zero.mp (CF.prod_posK ps fun x hx => (hps x hx).1.1)
  refine BridgeBSDnRank.WN_minimal hP0 fun l _ => ?_
  have v := val_prodK l ps hps (CF.nodup_of_iskra hI)
  rw [padicValNat.mul (by norm_num) (pow_ne_zero _ hP0), padicValNat.pow _ (by norm_num),
    padicValNat.pow _ hP0, val_prime_leP l 2 Nat.prime_two]
  split_ifs with h
  · rw [v.2 h]
  · omega

/-- **Rank `0` for Iskra's `y² = x³ − n²x`**, in the form of `rank_Ep`. -/
theorem rank_Ek {ps : List ℕ} (hI : CF.Iskra ps) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep ps.prod) ∧
      Module.rank ℤ (Ep ps.prod).toAffine.Point = 0 :=
  ⟨CF.Wp ps.prod, Wk_minimal hI, Ek_rank hI⟩

end TDLean.Audit.BridgeBSDkRank

/-- info: 'TDLean.Audit.BridgeBSDkRank.Ek_rank' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDkRank.Ek_rank

/-- info: 'TDLean.Audit.BridgeBSDkRank.rank_Ek' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDkRank.rank_Ek
