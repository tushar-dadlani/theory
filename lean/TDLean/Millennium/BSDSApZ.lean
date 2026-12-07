import TDLean.Millennium.BSDSAp

/-!
# Sextic twists: `a_p = 0` at the inert and the bad primes, choice-free

For every integer `D` and `E_D : y² = x³ + D`:

* **`ap_ED_inert`**: `a_p = 0` at every prime `p ≡ 2 (mod 3)` (the cube map is a bijection of
  `ℤ/p`, `x ↦ x^{(2p−1)/3}` is its inverse; `sumN_perm` reindexes a sum over `[0, p)` along any
  bijection mod `p`);
* **`ap_ED_bad`**: `a_p = 0` at every odd prime `p ∣ D` (`((x³)/p) = (x/p)`);
* `ap_ED_two`, `ap_ED_three`: `a₂ = a₃ = 0` (kernel checks on `D mod p`).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false
set_option linter.style.show false

theorem sumN_eq_gs17 (g : ℕ → ℕ) : ∀ n, sumN g n = gs17 g n
  | 0 => rfl
  | n + 1 => by show sumN g n + g n = gs17 g n + g n; rw [sumN_eq_gs17 g n]

theorem cast_eq_of_dvd {p : ℕ} {a b : ℤ} (h : (p : ℤ) ∣ a - b) : ((a : ℤ) : ZMod p) = ((b : ℤ) : ZMod p) := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + p * k by linear_combination hk]
  push_cast; rw [ZMod.natCast_self, zero_mul, add_zero]

theorem val_eq_emod {p : ℕ} [NeZero p] (z : ℤ) : (((z : ZMod p)).val : ℤ) = z % p := by
  have hp0 : (0 : ℤ) < p := by have := NeZero.ne p; omega
  exact ((emod_eq_iff p z _ (by omega) (by have := ZMod.val_lt (z : ZMod p); omega)).mpr (by
    obtain ⟨k, hk⟩ := zval_cong17 (p := p) z; exact ⟨-k, by linear_combination -hk⟩)).symm

/-- **Reindexing a sum over `[0, p)` along a bijection mod `p`.** -/
theorem sumN_perm {p : ℕ} (hp0 : 0 < p) (g : ℤ → ℕ) (hg : ∀ z, g z = g (z % p)) (σ τ : ℤ → ℤ)
    (hσ : ∀ a b, (p : ℤ) ∣ a - b → (p : ℤ) ∣ σ a - σ b)
    (hτ : ∀ a b, (p : ℤ) ∣ a - b → (p : ℤ) ∣ τ a - τ b)
    (h1 : ∀ x, (p : ℤ) ∣ τ (σ x) - x) (h2 : ∀ x, (p : ℤ) ∣ σ (τ x) - x) :
    sumN (fun x => g (σ x)) p = sumN (fun x => g x) p := by
  haveI : NeZero p := ⟨by omega⟩
  have hG : ∀ z : ℤ, g ((((z : ZMod p)).val : ℤ)) = g z := fun z => by
    rw [val_eq_emod, ← hg]
  have conv : ∀ f : ℤ → ℕ, (∀ z, f z = f (z % p)) →
      sumN (fun x => f x) p = zs17 (fun t : ZMod p => f (t.val : ℤ)) := fun f hf => by
    rw [sumN_eq_gs17]; unfold zs17
    refine gs17_congr p fun i hi => ?_
    show f i = f (((i : ZMod p)).val : ℤ)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  have hgσ : ∀ z, g (σ z) = g (σ (z % p)) := fun z => by
    rw [hg (σ z), hg (σ (z % p))]
    congr 1
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (hσ z (z % p) (dvd_sub_emod p z)))
  rw [conv _ hgσ, conv _ hg]
  have p1 : ∀ t : ZMod p, ((τ (((σ (t.val : ℤ) : ℤ) : ZMod p).val : ℤ) : ℤ) : ZMod p) = t := fun t => by
    have e := zval_cong17 (p := p) (σ (t.val : ℤ))
    have := cast_eq_of_dvd (p := p) (a := τ (((σ (t.val : ℤ) : ℤ) : ZMod p).val : ℤ)) (b := (t.val : ℤ))
      (by obtain ⟨a, ha⟩ := hτ _ _ e; obtain ⟨b, hb⟩ := h1 (t.val : ℤ)
          exact ⟨a + b, by linear_combination ha + hb⟩)
    rw [this, Int.cast_natCast, ZMod.natCast_zmod_val]
  have p2 : ∀ t : ZMod p, ((σ (((τ (t.val : ℤ) : ℤ) : ZMod p).val : ℤ) : ℤ) : ZMod p) = t := fun t => by
    have e := zval_cong17 (p := p) (τ (t.val : ℤ))
    have := cast_eq_of_dvd (p := p) (a := σ (((τ (t.val : ℤ) : ℤ) : ZMod p).val : ℤ)) (b := (t.val : ℤ))
      (by obtain ⟨a, ha⟩ := hσ _ _ e; obtain ⟨b, hb⟩ := h2 (t.val : ℤ)
          exact ⟨a + b, by linear_combination ha + hb⟩)
    rw [this, Int.cast_natCast, ZMod.natCast_zmod_val]
  calc zs17 (fun t : ZMod p => g (σ (t.val : ℤ)))
      = zs17 (fun t : ZMod p => (fun s : ZMod p => g (s.val : ℤ)) (((σ (t.val : ℤ) : ℤ) : ZMod p))) :=
        zs17_congr fun t => (hG _).symm
    _ = zs17 (fun t : ZMod p => g (t.val : ℤ)) :=
        zs17_perm (fun s : ZMod p => g (s.val : ℤ)) (fun t => ((σ (t.val : ℤ) : ℤ) : ZMod p))
          (fun t => ((τ (t.val : ℤ) : ℤ) : ZMod p)) p1 p2

/-- **`a_p = 0` at every prime `p ≡ 2 (mod 3)`.** -/
theorem ap_ED_inert (D : ℤ) {p : ℕ} (hp : IsPrime p) (h2 : p % 3 = 2) : apZ (ED D) p = 0 := by
  have hp2 := hp.1
  have hp0 : 0 < p := by omega
  set k := (2 * p - 1) / 3 with hk
  have h3k : 3 * k = 2 * p - 1 := by omega
  have hcube : ∀ x : ℤ, (p : ℤ) ∣ (x ^ k) ^ 3 - x := fun x => by
    rw [← pow_mul, show k * 3 = p + (p - 1) by omega, pow_add]
    obtain ⟨a, ha⟩ := flt hp x
    have ex : x * x ^ (p - 1) = x ^ p := by rw [← pow_succ']; congr 1; omega
    exact ⟨a * x ^ (p - 1) + a, by linear_combination x ^ (p - 1) * ha + ha + ex⟩
  have hcube' : ∀ x : ℤ, (p : ℤ) ∣ (x ^ 3) ^ k - x := fun x => by
    rw [← pow_mul, mul_comm, pow_mul]; exact hcube x
  have hc : cntW (ED D) p = p := by
    unfold cntW
    rw [sumN_congr p (h := fun x => (fun z => sqc p (z + D)) ((fun z : ℤ => z ^ 3) (x : ℤ)))
      fun x _ => cntY_ED D p x]
    have hgp : ∀ z : ℤ, (fun z => sqc p (z + D)) z = (fun z => sqc p (z + D)) (z % p) := fun z =>
      sqc_congr p (by obtain ⟨a, ha⟩ := dvd_sub_emod p z; exact ⟨a, by linear_combination ha⟩)
    rw [sumN_perm hp0 (fun z => sqc p (z + D)) hgp (fun z => z ^ 3) (fun z => z ^ k)
      (fun a b h => dvd_trans h (pow_sub_dvd17 a b 3)) (fun a b h => dvd_trans h (pow_sub_dvd17 a b k))
      hcube' hcube]
    rw [sumN_perm hp0 (fun z => sqc p z) (fun z => sqc_periodic p z) (fun z => z + D) (fun z => z - D)
      (fun a b h => by obtain ⟨c, hc⟩ := h; exact ⟨c, by linear_combination hc⟩)
      (fun a b h => by obtain ⟨c, hc⟩ := h; exact ⟨c, by linear_combination hc⟩)
      (fun x => ⟨0, by ring⟩) (fun x => ⟨0, by ring⟩)]
    exact sqc_sum hp0
  unfold apZ; rw [hc]; ring

/-- **`a_p = 0` at every odd prime `p ∣ D`.** -/
theorem ap_ED_bad (D : ℤ) {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hD : (p : ℤ) ∣ D) :
    apZ (ED D) p = 0 := by
  rw [ap_ED_leg]
  have e : sumZ (fun x => leg p ((x : ℤ) ^ 3 + D)) p = sumZ (fun x => leg p (x : ℤ)) p :=
    sumZ_congr p fun x _ => by
      rw [leg_congr p (show (p : ℤ) ∣ ((x : ℤ) ^ 3 + D) - (x : ℤ) ^ 3 by
        obtain ⟨c, hc⟩ := hD; exact ⟨c, by linear_combination hc⟩)]
      rw [show (x : ℤ) ^ 3 = (x : ℤ) * (x : ℤ) ^ 2 by ring, leg_mul hp h3]
      by_cases hx : (p : ℤ) ∣ (x : ℤ)
      · rw [leg_dvd hp hx, Int.zero_mul]
      · rw [leg_sq hp h3 _ hx, Int.mul_one]
  rw [e, sum_leg hp]; rfl

theorem ap_ED_two_tab : apZ (ED 0) 2 = 0 ∧ apZ (ED 1) 2 = 0 := by decide +kernel
theorem ap_ED_three_tab : apZ (ED 0) 3 = 0 ∧ apZ (ED 1) 3 = 0 ∧ apZ (ED 2) 3 = 0 := by decide +kernel

/-- `a₂ = 0`. -/
theorem ap_ED_two (D : ℤ) : apZ (ED D) 2 = 0 := by
  rcases Int.emod_two_eq_zero_or_one D with h | h
  · rw [apZ_ED_congr (D' := 0) (by obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
                                   exact ⟨c, by push_cast; linear_combination hc⟩)]
    exact ap_ED_two_tab.1
  · rw [apZ_ED_congr (D' := 1) ⟨D / 2, by push_cast; omega⟩]
    exact ap_ED_two_tab.2

/-- `a₃ = 0`. -/
theorem ap_ED_three (D : ℤ) : apZ (ED D) 3 = 0 := by
  have h0 : 0 ≤ D % 3 := Int.emod_nonneg D (by decide)
  have h1 : D % 3 < 3 := Int.emod_lt_of_pos D (by decide)
  have hd : ((3 : ℕ) : ℤ) ∣ D - D % 3 := dvd_sub_emod 3 D
  rcases Int.lt_or_le (D % 3) 1 with e | e
  · rw [apZ_ED_congr hd, show D % 3 = 0 by omega]; exact ap_ED_three_tab.1
  rcases Int.lt_or_le (D % 3) 2 with e' | e'
  · rw [apZ_ED_congr hd, show D % 3 = 1 by omega]; exact ap_ED_three_tab.2.1
  · rw [apZ_ED_congr hd, show D % 3 = 2 by omega]; exact ap_ED_three_tab.2.2

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED_inert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_ED_inert

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_ED_bad

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_ED_two

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_ED_three

end TDLean.Millennium.BSD.SX
