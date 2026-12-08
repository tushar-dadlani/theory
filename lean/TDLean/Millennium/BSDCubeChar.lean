import TDLean.Millennium.BSDSXCont
import TDLean.Millennium.BSDSXHecke

/-!
# Cube sums `x³ + y³ = p`, functional equation I: the Hecke character and a linear theta table,
choice-free

For an odd prime `p ≡ 2 (mod 3)` the curve `x³ + y³ = p` has minimal model `y² + y = x³ + k`,
`4k + 1 = −27p²` (`BridgeBSDCubeRank.Ecs_minimal`), whose Hecke character is `χ̃_E` of
`BSDSXChar` with `E = −27p²`. Here:

* **`chiX_cube`**: `χ̃_{−27p²}(α) = χ_p(α) = chiI p α` for primary `α` (the cubic residue symbol
  at the inert prime `p`; the factors at `3` cancel); so `thetaG (chiX (−27p²)) = thetaG (chiI p)`;
* `chiI_cj`: `χ_p(ᾱ) = conj χ_p(α)` (Frobenius), hence **`sIm_zero`**: `Σ_{α primary, Nα = m}
  Im ψ(α) = 0` (the sum is invariant under `α ↦ ᾱ`);
* the unit `λ(β) = conj χ_p(uβ) u` (`u = uW (kP β)`, `uβ` primary) of the table `tabG`;
  `λ = η · conj χ_p` with `η(β) = conj χ_p(u) u` depending on `β mod 3` (`lamC_eq`), and `λ` is
  periodic mod `3p` (`lamC_congr`);
* **the linear table** `TC p r s = [r ≡ s (2)] Re λ((r + s)/2 + sω)` on `(ℤ/144p)²`, `|TC| ≤ 1`.
  `Re λ = [λ = 1] + [λ = 1 + ω] − [λ = −1] − [λ = −1 − ω]`, and `[λ = c] = tabG (c χ_p)`, so `TC`
  is a combination of four tables of `BSDSXTable`; **`cUK_TC`**:
  `cUK 0 2 (144p) TC (4m) = 3 · thetaG (chiI p) m`, and `cUK_TC_off`.

Its Fourier transform is computed by Gauss sums (`BSDCubeGauss`): `Re λ` has only the characters
`λ`, `λ̄` in it, unlike the indicator `tabG`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false

/-! ## 1. Least factors of `27p²` -/

theorem lf_eq {n l : ℕ} (hn : 2 ≤ n) (hl2 : 2 ≤ l) (hd : l ∣ n) (hmin : ∀ d, 2 ≤ d → d < l → ¬ d ∣ n) :
    TDLean.Factor.EuclidLoop.lf n = l := by
  obtain ⟨h2, hdn, hm⟩ := TDLean.Factor.EuclidLoop.lf_spec hn
  rcases Nat.lt_or_ge (TDLean.Factor.EuclidLoop.lf n) l with h | h
  · exact absurd hdn (hmin _ h2 h)
  · rcases Nat.lt_or_ge l (TDLean.Factor.EuclidLoop.lf n) with h' | h'
    · exact absurd hd (hm l hl2 h')
    · omega

theorem pf_peel {M : Type*} [CommRing M] (g : ℕ → M) {n l : ℕ} (hn : 2 ≤ n)
    (hl : TDLean.Factor.EuclidLoop.lf n = l) : pf g n n = g l * pf g (n / l) (n / l) := by
  obtain ⟨-, hl2, -, hlt, -⟩ := TDLean.Millennium.BSD.QT.lf_facts hn
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  have e : pf g (f + 1) (f + 1) = if 2 ≤ f + 1 then g (TDLean.Factor.EuclidLoop.lf (f + 1)) *
      pf g f ((f + 1) / TDLean.Factor.EuclidLoop.lf (f + 1)) else 1 := rfl
  rw [e, if_pos hn, hl]
  rw [hl] at hlt
  rw [pf_fuelX g f ((f + 1) / l) _ (by omega) (le_refl _)]

theorem pf_one' {M : Type*} [CommRing M] (g : ℕ → M) : pf g 1 1 = 1 := by
  unfold pf; rw [if_neg (by decide)]

theorem small_ndvd_p {p : ℕ} (hp : IsPrime p) : ∀ d, 2 ≤ d → d < p → ¬ d ∣ p * p := by
  intro d hd2 hdp hd
  have hq := TDLean.Factor.EuclidLoop.lf_prime hd2
  obtain ⟨hq2, hqd, -⟩ := TDLean.Factor.EuclidLoop.lf_spec hd2
  have hqp : TDLean.Factor.EuclidLoop.lf d ∣ p * p := Nat.dvd_trans hqd hd
  have hz : ((TDLean.Factor.EuclidLoop.lf d : ℕ) : ℤ) ∣ ((p * p : ℕ) : ℤ) := Int.ofNat_dvd.mpr hqp
  rw [Int.natCast_mul] at hz
  have hq' : TDLean.Factor.EuclidLoop.lf d ∣ p := by
    rcases zdvd_mul hq _ _ hz with h | h
    · exact Int.ofNat_dvd.mp h
    · exact Int.ofNat_dvd.mp h
  have hle := Nat.le_of_dvd (by omega) hqd
  rcases hp.2 _ hq' with h | h
  · rw [h] at hq2; exact absurd hq2 (by decide)
  · rw [h] at hle; exact Nat.lt_irrefl p (Nat.lt_of_le_of_lt hle hdp)

theorem small_ndvd_p1 {p : ℕ} (hp : IsPrime p) : ∀ d, 2 ≤ d → d < p → ¬ d ∣ p := fun d h1 h2 h =>
  small_ndvd_p hp d h1 h2 (Nat.dvd_trans h (Nat.dvd_mul_right p p))

/-- `pf g (27p²) = g(3)³ g(p)²` for an odd prime `p ≠ 3`. -/
theorem pf_27p2 {M : Type*} [CommRing M] (g : ℕ → M) {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    pf g (27 * (p * p)) (27 * (p * p)) = g 3 ^ 3 * g p ^ 2 := by
  have hp5 : 5 ≤ p := by
    have := hp.1
    rcases Nat.lt_or_ge p 5 with h | h
    · exfalso
      have e : p = 4 := by omega
      subst e
      have := hp.2 2 ⟨2, rfl⟩; omega
    · exact h
  have hodd : p % 2 = 1 := TDLean.Millennium.BSD.CF.prime_odd hp (by omega)
  have hpp : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
  have n2 : ∀ k, (k * (p * p)) % 2 = k % 2 := fun k => by rw [Nat.mul_mod, hpp, Nat.mul_one, Nat.mod_mod]
  have m3 : ∀ k, ¬ 2 ∣ (2 * k + 1) * (p * p) := fun k h => by
    have := n2 (2 * k + 1); omega
  have hpp2 : 2 ≤ p * p := Nat.le_trans (by omega : 2 ≤ p * 1) (Nat.mul_le_mul_left p (by omega))
  rw [pf_peel g (by omega) (lf_eq (n := 27 * (p * p)) (l := 3) (by omega) (by decide) ⟨9 * (p * p), by ring⟩
      fun d hd hd3 => by
      have : d = 2 := by omega
      subst this; exact m3 13)]
  rw [show 27 * (p * p) / 3 = 9 * (p * p) by omega]
  rw [pf_peel g (by omega) (lf_eq (n := 9 * (p * p)) (l := 3) (by omega) (by decide) ⟨3 * (p * p), by ring⟩
      fun d hd hd3 => by
      have : d = 2 := by omega
      subst this; exact m3 4)]
  rw [show 9 * (p * p) / 3 = 3 * (p * p) by omega]
  rw [pf_peel g (by omega) (lf_eq (n := 3 * (p * p)) (l := 3) (by omega) (by decide) ⟨p * p, by ring⟩
      fun d hd hd3 => by
      have : d = 2 := by omega
      subst this; exact m3 1)]
  rw [show 3 * (p * p) / 3 = p * p by omega]
  rw [pf_peel g hpp2 (lf_eq (n := p * p) (l := p) hpp2 (by omega) ⟨p, rfl⟩ (small_ndvd_p hp))]
  rw [Nat.mul_div_cancel _ (by omega)]
  rw [pf_peel g (by omega) (lf_eq (n := p) (l := p) (by omega) (by omega) (dvd_refl p) (small_ndvd_p1 hp))]
  rw [Nat.div_self (by omega), pf_one']
  ring


/-! ## 2. `χ̃_{−27p²}` is the cubic residue symbol at `p` -/

/-- `E = −27p²`. -/
abbrev Ec (p : ℕ) : ℤ := -(27 * ((p : ℤ) * p))

theorem Ec_natAbs (p : ℕ) : (Ec p).natAbs = 27 * (p * p) := by
  unfold Ec
  rw [Int.natAbs_neg, show (27 : ℤ) * ((p : ℤ) * p) = ((27 * (p * p) : ℕ) : ℤ) by push_cast; ring,
    Int.natAbs_natCast]

theorem om_cube (a : ℕ) : om a ^ 3 = 1 := by
  rw [show om a ^ 3 = om a * om a * om a by ring, ← om_add, ← om_add, ← om_mod,
    show (a + a + a) % 3 = 0 by omega]; rfl

theorem chiKI_cases {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) (z : ZW) :
    chiKI p z = 0 ∨ chiKI p z = 2 ∨ chiKI p z = 4 ∨ chiKI p z = 6 := by
  by_cases hz : z.re % (p : ℤ) = 0 ∧ z.im % (p : ℤ) = 0
  · exact Or.inr (Or.inr (Or.inr (chiKI_dvd hp hp3 (cond_iff.mp hz))))
  · rcases (chiKI_spec hp hp3 (fun h => hz (cond_iff.mpr h))).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

theorem cj_sq_uW : ∀ k, k < 7 → (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6) → cjW (uW k ^ 2) = uW k := by decide +kernel

section Cube

variable {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) (h2 : p ≠ 2)
include hp hp3 h2

theorem p_ne3 : p ≠ 3 := fun e => by rw [e] at hp3; exact absurd hp3 (by decide)

/-- **`χ̃_{−27p²}(α) = χ_p(α)`** for primary `α`. -/
theorem chiX_cube {z : ZW} (hz : Prim z) : chiX (Ec p) z = chiI p z := by
  have h3 := p_ne3 hp hp3 h2
  have hp5 : 3 ≤ p := prime_ge3 hp h2
  unfold chiX qX cubX
  rw [Ec_natAbs, pf_27p2 _ hp h2 h3, pf_27p2 _ hp h2 h3]
  have hN : nW z % 3 = 1 := prim_norm hz.1 hz.2
  have hl3 : leg 3 (nW z) = 1 := by
    rw [leg_congr 3 (show (3 : ℤ) ∣ nW z - 1 by omega)]; exact leg_one isPrime3 (le_refl 3)
  have hc3 : chiL' 3 z = chi3S z := by unfold chiL'; rw [if_pos rfl]
  have hcp : chiL' p z = chiI p z := by
    unfold chiL' chiL; rw [if_neg h3, if_neg (by omega), if_pos hp3]
  rw [hl3, hc3, hcp]
  have h3S : chi3S z ^ 3 = 1 := om_cube _
  rw [h3S, one_mul]
  by_cases hd' : nW z % (p : ℤ) = 0
  · have hd : (p : ℤ) ∣ nW z := Int.dvd_of_emod_eq_zero hd'
    have hq : (1 : ℤ) ^ 3 * leg p (nW z) ^ 2 = 0 := by rw [leg_dvd hp hd]; rfl
    rw [hq, Int.cast_zero, zero_mul, chiI_dvd hp hp3 (inert_dvd_norm hp hp3 hd)]
  · have hd : ¬ (p : ℤ) ∣ nW z := fun h => hd' (Int.emod_eq_zero_of_dvd h)
    have hq : (1 : ℤ) ^ 3 * leg p (nW z) ^ 2 = 1 := by
      rcases leg_unit hp hp5 _ hd with h | h <;> rw [h] <;> rfl
    rw [hq, Int.cast_one, one_mul]
    have hc := chiKI_cases hp hp3 z
    unfold chiI
    exact cj_sq_uW (chiKI p z) (by omega) hc

/-- `thetaG χ̃_{−27p²} = thetaG χ_p`. -/
theorem thetaG_cube (m : ℕ) : thetaG (chiX (Ec p)) m = thetaG (chiI p) m := by
  unfold thetaG
  exact tsW_congr fun x y hx hy _ => by
    unfold psiG; rw [chiX_cube hp hp3 h2 (z := ⟨x, y⟩) ⟨hx, hy⟩]

end Cube

/-! ## 3. Conjugation -/

theorem bI_cj (l : ℕ) (z : ZW) : bI l (cjW z) = cjW (bI l z) := by
  unfold bI; rw [cjW_mul, cjW_pow, cjW_pow, nW_cjW, cjW_intCast]

theorem uW_cj024'' : ∀ k, k < 6 → (k = 0 ∨ k = 2 ∨ k = 4) → cjW (uW k) = uW ((6 - k) % 6) := by decide +kernel

theorem uW_cj024' (k : ℕ) (h : k = 0 ∨ k = 2 ∨ k = 4) : cjW (uW k) = uW ((6 - k) % 6) :=
  uW_cj024'' k (by omega) h

section Conj

variable {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2)
include hp hp3

/-- **`χ_p(ᾱ) = conj χ_p(α)`**. -/
theorem chiI_cj (z : ZW) : chiI p (cjW z) = cjW (chiI p z) := by
  by_cases hz' : z.re % (p : ℤ) = 0 ∧ z.im % (p : ℤ) = 0
  · have hz := cond_iff.mp hz'
    rw [chiI_dvd hp hp3 hz, chiI_dvd hp hp3 (wdvd_cj hz)]; rfl
  · have hz : ¬ WDvd p z := fun h => hz' (cond_iff.mpr h)
    obtain ⟨hk, hb⟩ := chiKI_spec hp hp3 hz
    have hk' : (6 - chiKI p z) % 6 = 0 ∨ (6 - chiKI p z) % 6 = 2 ∨ (6 - chiKI p z) % 6 = 4 := by
      rcases hk with h | h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    have e := chiKI_of hp hp3 (z := cjW z) hk' (by
      rw [bI_cj, ← uW_cj024' _ hk, ← cjW_sub]; exact wdvd_cj hb)
    unfold chiI; rw [e, uW_cj024' _ hk]

theorem psiG_cj (z : ZW) : psiG (chiI p) (cjW z) = cjW (psiG (chiI p) z) := by
  unfold psiG; rw [chiI_cj hp hp3, cjW_mul, cjW_cjW]

/-- **`Σ_{α primary, Nα = m} Im ψ(α) = 0`**. -/
theorem sIm_zero (m : ℕ) : tcBox m (tsW m fun x y => (psiG (chiI p) ⟨x, y⟩).im) = 0 := by
  have h : tcBox m (tsW m fun x y => (psiG (chiI p) ⟨x, y⟩).im) =
      tcBox m (tsW m fun x y => -(psiG (chiI p) ⟨x, y⟩).im) := by
    refine tcBox_reindex (fun a c => a - c) (fun _ c => -c) (fun a c => a - c) (fun _ c => -c) ?_ ?_
    · intro a c hF
      obtain ⟨h1, h2, h3⟩ := tsW_ne hF
      have h3' : (a - c) ^ 2 - (a - c) * -c + (-c) ^ 2 = (m : ℤ) := by rw [← h3]; ring
      obtain ⟨b1, b2⟩ := nbox h3'
      refine ⟨b1, b2, by ring, by ring, ?_⟩
      rw [tsW_pos ⟨by omega, by omega, h3'⟩, tsW_pos ⟨h1, h2, h3⟩]
      have e : (⟨a - c, -c⟩ : ZW) = cjW ⟨a, c⟩ := rfl
      rw [e, psiG_cj hp hp3]; exact neg_neg _
    · intro x y hG
      obtain ⟨h1, h2, h3⟩ := tsW_ne hG
      have h3' : (x - y) ^ 2 - (x - y) * -y + (-y) ^ 2 = (m : ℤ) := by rw [← h3]; ring
      obtain ⟨b1, b2⟩ := nbox h3'
      refine ⟨b1, b2, by ring, by ring, ?_⟩
      rw [tsW_pos ⟨by omega, by omega, h3'⟩, tsW_pos ⟨h1, h2, h3⟩]
      have e : (⟨x - y, -y⟩ : ZW) = cjW ⟨x, y⟩ := rfl
      rw [e, psiG_cj hp hp3]; rfl
  have h2 : tcBox m (tsW m fun x y => -(psiG (chiI p) ⟨x, y⟩).im) =
      -tcBox m (tsW m fun x y => (psiG (chiI p) ⟨x, y⟩).im) := by
    rw [← Int.neg_one_mul, ← tcBox_mul]
    exact tcBox_congr fun x y _ _ => by unfold tsW; split <;> ring
  omega

end Conj

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.chiX_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.chiX_cube

/-- info: 'TDLean.Millennium.BSD.SX.CS.thetaG_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.thetaG_cube

/-- info: 'TDLean.Millennium.BSD.SX.CS.chiI_cj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.chiI_cj

/-- info: 'TDLean.Millennium.BSD.SX.CS.sIm_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.sIm_zero
