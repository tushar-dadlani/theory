import TDLean.Millennium.BSDSLat

/-!
# Sextic twists: `aₙ(y² = x³ + D)` are the Hecke coefficients of `ψ_D`, for every `D ≠ 0`,
choice-free

With `ψ_D(α) = conj χ_D(α) · α` (`psiS D`, `BSDSChar`) and the lattice sum of `BSDSLat`,

    thetaS D n = Σ_{α primary, N α = n} Tr ψ_D(α)        (Tr z = z + z̄ = trW z)

Hecke's relations (as in `BSDQHecke`, now over `ℤ[ω]`):

* `p ≡ 1 (3)`, `p ∤ D`, `π = a + bω` primary of norm `p`: `Tr ψ_D(π) · P(m) = P(pm) + R(m)`
  (`thetaS_hecke1`), using `ψ_D(π̄) = conj ψ_D(π)` (`psi_conj`: both have norm `p` and trace
  `a_p`, and `π̄` is not an associate of `π`), `R(m) = 0` for `p ∤ m`, `R(pm) = p P(m)`
  (`ψ_D(p) = p`, `chiD_int`);
* `p ≡ 2 (3)` odd, `p ∤ D`: `P(pm) = 0` for `p ∤ m`, `P(p²m) = ψ_D(−p) P(m) = −p P(m)`;
* `p = 3`: `P(3m) = 0` (primary norms are `≡ 1 mod 3`); `p ∣ 2D`: `P(pm) = 0` (`chiD_bad`);
  at these primes `a_p = 0` and `p ∣ Δ = −432 D²`.

With `ap_ED_psiS` (`a_p = Tr ψ_D(π)` at the good split primes) and `P(1) = Tr ψ_D(1) = 2`:

**`thetaS_eq_aN`**: `thetaS D n = 2 aₙ(y² = x³ + D)` for every `D ≠ 0`, `n ≥ 1`;
**`aN_ED`**: `aₙ(y² = x³ + D) = heckeS D n = Σ_{α primary, N α = n} ψ_D(α)` (`= thetaS D n / 2`).
Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Constructive TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (tcBox tcIn tcBox_congr tcBox_add tcBox_mul tcBox_zero tcBox_one
  zdvd_of_emod emod_of_zdvd aN apkZ apZ goodZ goodZ_iff)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. The coefficients -/

/-- The weight `Tr ψ_D(x + yω)`. -/
abbrev wT (D : ℤ) (x y : ℤ) : ℤ := trW (psiS D ⟨x, y⟩)

/-- **The trace Hecke coefficients** `Σ_{α primary, N α = n} Tr ψ_D(α)`. -/
def thetaS (D : ℤ) (n : ℕ) : ℤ := tcBox n (tsW n (wT D))

/-- **The Hecke coefficients of `ψ_D`**: `Σ_{α primary, N α = n} ψ_D(α) = thetaS D n / 2`. -/
def heckeS (D : ℤ) (n : ℕ) : ℤ := thetaS D n / 2

/-- `Σ Re-coordinate of ψ_D(α)`. -/
def sRe (D : ℤ) (n : ℕ) : ℤ := tcBox n (tsW n fun x y => (psiS D ⟨x, y⟩).re)

/-- `Σ ω-coordinate of ψ_D(α)`. -/
def sIm (D : ℤ) (n : ℕ) : ℤ := tcBox n (tsW n fun x y => (psiS D ⟨x, y⟩).im)

/-- `R(m) = Σ_{N β = pm, p ∣ β} Tr ψ_D(β)`. -/
def tRS (D : ℤ) (p m : ℕ) : ℤ :=
  tcBox (p * m) (fun x y => if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tsW (p * m) (wT D) x y
    else 0)

/-- `Σ_{N α = m} Tr(c ψ_D(α)) = (2c₁ − c₂) Σ Re + (−c₁ − c₂) Σ Im`. -/
theorem sum_cmul (D : ℤ) (c : ZW) (m : ℕ) :
    tcBox m (tsW m fun u v => trW (c * psiS D ⟨u, v⟩)) =
      (2 * c.re - c.im) * sRe D m + (-c.re - c.im) * sIm D m := by
  unfold sRe sIm
  rw [← tsW_mul, ← tsW_mul, ← tsW_add]
  exact tsW_congr fun x y _ _ _ => by
    unfold trW; rw [re_mul, im_mul]; ring

theorem thetaS_split (D : ℤ) (m : ℕ) : thetaS D m = 2 * sRe D m + (-1) * sIm D m := by
  unfold thetaS sRe sIm
  rw [← tsW_mul, ← tsW_mul, ← tsW_add]
  exact tsW_congr fun x y _ _ _ => by unfold wT trW; ring

/-! ## 2. Norm and trace -/

/-- Two elements of `ℤ[ω]` with the same trace and norm are equal or conjugate. -/
theorem quad_roots {x y : ZW} (ht : trW x = trW y) (hn : nW x = nW y) : y = x ∨ y = cjW x := by
  have e1 : x + cjW x = (trW x : ZW) := (trW_eq x).symm
  have e2 : y + cjW y = (trW y : ZW) := (trW_eq y).symm
  have e3 : x * cjW x = (nW x : ZW) := mul_cjW x
  have e4 : y * cjW y = (nW y : ZW) := mul_cjW y
  have h0 : (y - x) * (y - cjW x) = 0 := by
    calc (y - x) * (y - cjW x) = y * y - y * (x + cjW x) + x * cjW x := by ring
      _ = y * y - y * (y + cjW y) + y * cjW y := by rw [e1, e3, ht, hn, ← e2, ← e4]
      _ = 0 := by ring
  rcases zw_mul_eq_zero h0 with h | h
  · left; rw [← sub_add_cancel y x, h, zero_add]
  · right; rw [← sub_add_cancel y (cjW x), h, zero_add]

theorem nW_unit_mul {k : ℕ} (hk : k < 6) (z : ZW) : nW (cjW (uW k) * z) = nW z := by
  rw [nW_mul, nW_cjW, uW_norm k hk, one_mul]

/-! ## 3. The split primes -/

section SplitPrime

variable {D : ℤ} (hD0 : D ≠ 0) {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) (hpD : ¬ (p : ℤ) ∣ D)
  {w a b : ℤ} (hw : (p : ℤ) ∣ w ^ 2 + w + 1) (ha : a % 3 = 1) (hb : b % 3 = 0)
  (hab : a ^ 2 - a * b + b ^ 2 = (p : ℤ)) (hπ : (p : ℤ) ∣ a + b * w)
include hD0 hp h1 hpD hw ha hb hab hπ

theorem h5S : 5 ≤ p := by have := p7_of hp h1; omega

theorem h4D : ¬ (p : ℤ) ∣ 4 * D := fun h => by
  have h7 := p7_of hp h1
  rcases CF.zdvd_mul hp _ _ h with h' | h'
  · exact CF.not_dvd_of_lt (p := p) (x := 4) (by decide) (by omega) h'
  · exact hpD h'

/-- `a_p = Tr ψ_D(π)` for the primary `π = a + bω`. -/
theorem ap_pi : apZ (ED D) p = trW (psiS D ⟨a, b⟩) := by
  have e : (⟨a, b⟩ : ZW) = -⟨-a, -b⟩ := ZW.ext (by show a = -(-a); ring) (by show b = -(-b); ring)
  rw [e]
  refine ap_ED_psiS hp h1 hw (by rw [← hab]; unfold nW; ring) (by omega) (by omega) ?_ hpD
  obtain ⟨c, hc⟩ := hπ; exact ⟨-c, by linear_combination -hc⟩

/-- `χ_D(π)` is a unit. -/
theorem chi_pi_unit : ∃ k, k < 6 ∧ chiD D ⟨a, b⟩ = uW k := by
  have e : (⟨a, b⟩ : ZW) = -⟨-a, -b⟩ := ZW.ext (by show a = -(-a); ring) (by show b = -(-b); ring)
  refine ⟨chiK6 p w (4 * D), chi6_unit hp h1 hw (h4D hD0 hp h1 hpD hw ha hb hab hπ), ?_⟩
  rw [e, chiD_prime hp h1 hw (by rw [← hab]; unfold nW; ring) (by omega) (by omega)
    (by obtain ⟨c, hc⟩ := hπ; exact ⟨-c, by linear_combination -hc⟩) hpD]
  rfl

/-- `π̄ = (a − b) − bω` is primary of norm `p`, with root `−1 − w`. -/
theorem conj_data :
    (a - b) % 3 = 1 ∧ (-b) % 3 = 0 ∧ (a - b) ^ 2 - (a - b) * (-b) + (-b) ^ 2 = (p : ℤ) ∧
      (p : ℤ) ∣ (a - b) + (-b) * (-1 - w) := by
  refine ⟨by omega, by omega, by rw [← hab]; ring, ?_⟩
  obtain ⟨c, hc⟩ := hπ; exact ⟨c, by linear_combination hc⟩

/-- **`ψ_D(π̄) = conj ψ_D(π)`.** -/
theorem psi_conj : psiS D ⟨a - b, -b⟩ = cjW (psiS D ⟨a, b⟩) := by
  have h5 := h5S hD0 hp h1 hpD hw ha hb hab hπ
  obtain ⟨c1, c2, c3, c4⟩ := conj_data hD0 hp h1 hpD hw ha hb hab hπ
  have hw2 := hw' hp h5 hw
  obtain ⟨k, hk, hck⟩ := chi_pi_unit hD0 hp h1 hpD hw ha hb hab hπ
  obtain ⟨k', hk', hck'⟩ := chi_pi_unit hD0 hp h1 hpD hw2 c1 c2 c3 c4
  have ht : trW (psiS D ⟨a, b⟩) = trW (psiS D ⟨a - b, -b⟩) := by
    rw [← ap_pi hD0 hp h1 hpD hw ha hb hab hπ, ← ap_pi hD0 hp h1 hpD hw2 c1 c2 c3 c4]
  have hn : nW (psiS D ⟨a, b⟩) = nW (psiS D ⟨a - b, -b⟩) := by
    unfold psiS; rw [hck, hck', nW_unit_mul hk, nW_unit_mul hk']
    show a ^ 2 - a * b + b ^ 2 = (a - b) ^ 2 - (a - b) * (-b) + (-b) ^ 2
    ring
  rcases quad_roots ht hn with h | h
  · exfalso
    unfold psiS at h
    rw [hck, hck'] at h
    -- `π̄ = u π` for a unit `u`
    have h' : (⟨a - b, -b⟩ : ZW) = (uW k' * cjW (uW k)) * ⟨a, b⟩ := by
      have hu : uW k' * cjW (uW k') = 1 := by rw [mul_cjW, uW_norm k' hk']; rfl
      calc (⟨a - b, -b⟩ : ZW) = (uW k' * cjW (uW k')) * ⟨a - b, -b⟩ := by rw [hu, one_mul]
        _ = uW k' * (cjW (uW k') * ⟨a - b, -b⟩) := by ring
        _ = uW k' * (cjW (uW k) * ⟨a, b⟩) := by rw [h]
        _ = _ := by ring
    obtain ⟨r, hr⟩ := rhoW_mul hw (uW k' * cjW (uW k)) ⟨a, b⟩
    rw [← h'] at hr
    obtain ⟨s, hs⟩ := hπ
    have hr' : rhoW w (⟨a - b, -b⟩ : ZW) = (a - b) + (-b) * w := rfl
    have hrr : rhoW w (⟨a, b⟩ : ZW) = a + b * w := rfl
    rw [hr', hrr] at hr
    generalize rhoW w (uW k' * cjW (uW k)) = R at hr
    have hb2 : (p : ℤ) ∣ b * (2 * w + 1) :=
      ⟨s - r - R * s, by linear_combination hs - hr - R * hs⟩
    have hbp : (p : ℤ) ∣ b := (CF.zdvd_mul hp _ _ hb2).resolve_right (not_dvd_2w1 hp h5 hw)
    obtain ⟨b', hb'⟩ := hbp
    have hap : (p : ℤ) ∣ a := ⟨s - b' * w, by rw [hb'] at hs; linear_combination hs⟩
    obtain ⟨a', ha'⟩ := hap
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have e : (p : ℤ) * 1 = p * (p * (a' ^ 2 - a' * b' + b' ^ 2)) := by
      rw [ha', hb'] at hab; linear_combination -hab
    have e1 := Int.eq_of_mul_eq_mul_left hp0 e
    have := Int.le_of_dvd (by decide) ⟨_, e1⟩
    omega
  · exact h

/-- The conjugate weight. -/
theorem sum_conj (m : ℕ) :
    tcBox m (tsW m fun u v => trW (cjW (psiS D ⟨a, b⟩) * psiS D ⟨u, v⟩)) +
      tcBox m (tsW m fun u v => trW (psiS D ⟨a, b⟩ * psiS D ⟨u, v⟩)) =
      trW (psiS D ⟨a, b⟩) * thetaS D m := by
  rw [sum_cmul, sum_cmul, thetaS_split]
  unfold trW cjW
  ring

/-- `Σ_{N β = pm, π ∣ β} Tr ψ_D(β) = Σ_{N α = m} Tr(ψ_D(π) ψ_D(α))`. -/
theorem sum_pi (m : ℕ) :
    tcBox (p * m) (fun x y => if (x + y * w) % p = 0 then tsW (p * m) (wT D) x y else 0) =
      tcBox m (tsW m fun u v => trW (psiS D ⟨a, b⟩ * psiS D ⟨u, v⟩)) := by
  rw [tsW_pi hp (h5S hD0 hp h1 hpD hw ha hb hab hπ) hw ha hb hab hπ]
  exact tsW_congr fun u v hu hv _ => by
    show trW (psiS D (⟨a, b⟩ * ⟨u, v⟩)) = _
    rw [psiS_mul D (z := ⟨a, b⟩) (u := ⟨u, v⟩) ⟨ha, hb⟩ ⟨hu, hv⟩]

/-- **Hecke relation at `p ≡ 1 (mod 3)`, `p ∤ D`**: `Tr ψ_D(π) P(m) = P(pm) + R(m)`. -/
theorem thetaS_hecke1 (m : ℕ) :
    trW (psiS D ⟨a, b⟩) * thetaS D m = thetaS D (p * m) + tRS D p m := by
  have h5 := h5S hD0 hp h1 hpD hw ha hb hab hπ
  obtain ⟨c1, c2, c3, c4⟩ := conj_data hD0 hp h1 hpD hw ha hb hab hπ
  have hw2 := hw' hp h5 hw
  have A := sum_pi hD0 hp h1 hpD hw ha hb hab hπ m
  have B := sum_pi hD0 hp h1 hpD hw2 c1 c2 c3 c4 m
  rw [psi_conj hD0 hp h1 hpD hw ha hb hab hπ] at B
  have S := tcBox_add (p * m)
    (fun x y => if (x + y * w) % p = 0 then tsW (p * m) (wT D) x y else 0)
    (fun x y => if (x + y * (-1 - w)) % p = 0 then tsW (p * m) (wT D) x y else 0)
  rw [tcBox_congr (G := fun x y => tsW (p * m) (wT D) x y +
      (if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tsW (p * m) (wT D) x y else 0))
      (fun x y _ _ => tsW_split hp h5 hw (wT D) m x y), tcBox_add, A, B] at S
  rw [← sum_conj hD0 hp h1 hpD hw ha hb hab hπ m]
  unfold thetaS tRS
  rw [S]; ring

end SplitPrime

theorem tRS_zero {D : ℤ} {p m : ℕ} (hp2 : 2 ≤ p) (hm : ¬ p ∣ m) : tRS D p m = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases c : x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0
    · rw [if_pos c]
      by_cases hQ : tsW (p * m) (wT D) x y = 0
      · exact hQ
      · exfalso
        obtain ⟨-, -, c3⟩ := tsW_ne hQ
        exact hm (dvd_m_of3 hp2 (zdvd_of_emod c.1) (zdvd_of_emod c.2) c3)
    · rw [if_neg c]

/-- `ψ_D(k) = k` for `k ∈ ℤ`, odd, prime to `D`. -/
theorem psiS_int {D k : ℤ} (h2 : k % 2 = 1)
    (hk : ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ k) : psiS D (k : ZW) = (k : ZW) := by
  unfold psiS; rw [chiD_int D h2 hk, cjW_one, one_mul]

/-- `Σ_{N α = m} Tr ψ_D(kα) = k P(m)` for `k ≡ 1 (3)` odd and prime to `D`. -/
theorem thetaS_scaled {D k : ℤ} (hk3 : k % 3 = 1) (h2 : k % 2 = 1)
    (hk : ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ k) (m : ℕ) :
    tcBox m (tsW m fun u v => wT D (k * u) (k * v)) = k * thetaS D m := by
  unfold thetaS
  rw [← tsW_mul]
  exact tsW_congr fun u v hu hv _ => by
    have hkp : Prim (k : ZW) := ⟨by rw [re_intCast]; exact hk3, by rw [im_intCast]; rfl⟩
    have e : (⟨k * u, k * v⟩ : ZW) = (k : ZW) * ⟨u, v⟩ :=
      ZW.ext (by rw [re_mul, re_intCast, im_intCast]; ring)
        (by rw [im_mul, re_intCast, im_intCast]; ring)
    show trW (psiS D ⟨k * u, k * v⟩) = k * trW (psiS D ⟨u, v⟩)
    rw [e, psiS_mul D hkp ⟨hu, hv⟩, psiS_int h2 hk]
    unfold trW; rw [re_mul, im_mul, re_intCast, im_intCast]; ring

theorem coprime_prime3 {D : ℤ} {p : ℕ} (hp : IsPrime p) (hpD : ¬ (p : ℤ) ∣ D) :
    ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ (p : ℤ) := by
  intro l hl hlD hlp
  rcases hp.2 l (Int.ofNat_dvd.mp hlp) with e | e
  · have := hl.1; omega
  · subst e; exact hpD hlD

theorem coprime_negp3 {D : ℤ} {p : ℕ} (hp : IsPrime p) (hpD : ¬ (p : ℤ) ∣ D) :
    ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ -(p : ℤ) :=
  fun l hl hlD hlp => coprime_prime3 hp hpD l hl hlD (Int.dvd_neg.mp hlp)

theorem tRS_mul {D : ℤ} {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) (hpD : ¬ (p : ℤ) ∣ D)
    (m : ℕ) : tRS D p (p * m) = p * thetaS D m := by
  have h7 := p7_of hp h1
  unfold tRS
  rw [show p * (p * m) = (p * p) * m by rw [Nat.mul_assoc]]
  rw [tsW_scale (wT D) (k := (p : ℤ)) (by omega) (by omega) (q := p * p) (by push_cast; rfl) m]
  exact thetaS_scaled (by omega) (by omega) (coprime_prime3 hp hpD) m

/-! ## 4. Inert, ramified and bad primes -/

theorem thetaS_2zero {D : ℤ} {p m : ℕ} (hp : IsPrime p) (h2 : p % 3 = 2) (hm : ¬ p ∣ m) :
    thetaS D (p * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tsW (p * m) (wT D) x y = 0
    · exact hQ
    · exfalso
      obtain ⟨-, -, c3⟩ := tsW_ne hQ
      have : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
      obtain ⟨hx, hy⟩ := inert_xy hp h2 this
      exact hm (dvd_m_of3 hp.1 hx hy c3)

theorem thetaS_2mul {D : ℤ} {p : ℕ} (hp : IsPrime p) (h2 : p % 3 = 2) (hodd : p % 2 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) (m : ℕ) : thetaS D (p * p * m) = -(p : ℤ) * thetaS D m := by
  rw [← thetaS_scaled (k := -(p : ℤ)) (by omega) (by omega) (coprime_negp3 hp hpD) m,
    ← tsW_scale (wT D) (k := -(p : ℤ)) (by omega)
    (by have := hp.1; omega) (q := p * p) (by push_cast; ring) m]
  unfold thetaS
  exact tcBox_congr fun x y _ _ => by
    by_cases hQ : tsW (p * p * m) (wT D) x y = 0
    · rw [hQ]; split <;> rfl
    · obtain ⟨-, -, c3⟩ := tsW_ne hQ
      have : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := ⟨p * m, by rw [c3]; push_cast; ring⟩
      obtain ⟨hx, hy⟩ := inert_xy hp h2 this
      rw [if_pos ⟨emod_of_zdvd (Int.neg_dvd.mpr hx), emod_of_zdvd (Int.neg_dvd.mpr hy)⟩]

theorem thetaS_3 (D : ℤ) (m : ℕ) : thetaS D (3 * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tsW (3 * m) (wT D) x y = 0
    · exact hQ
    · exfalso
      obtain ⟨c1, c2, c3⟩ := tsW_ne hQ
      have h := prim_norm c1 c2
      rw [c3] at h
      push_cast at h
      omega

/-- `P(ℓm) = 0` for a prime `ℓ ∣ 2D`. -/
theorem thetaS_bad {D : ℤ} (hD0 : D ≠ 0) {l : ℕ} (hl : IsPrime l) (hlD : (l : ℤ) ∣ 2 * D)
    (m : ℕ) : thetaS D (l * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tsW (l * m) (wT D) x y = 0
    · exact hQ
    · obtain ⟨c1, c2, c3⟩ := tsW_ne hQ
      have h : (l : ℤ) ∣ nW ⟨x, y⟩ := ⟨m, by show x ^ 2 - x * y + y ^ 2 = _; rw [c3]; push_cast; rfl⟩
      rw [tsW_pos ⟨c1, c2, c3⟩]
      show trW (cjW (chiD D ⟨x, y⟩) * ⟨x, y⟩) = 0
      rw [chiD_bad hD0 hl hlD h, show cjW 0 = 0 from rfl, zero_mul]
      rfl

/-! ## 5. The curve side -/

theorem bad_ED {D : ℤ} {l : ℕ} (hl : (l : ℤ) ∣ 6 * D) : (l : ℤ) ∣ (ED D).Δ := by
  obtain ⟨r, hr⟩ := hl
  exact ⟨-72 * r * D, by rw [ED_disc]; linear_combination (-72 * D) * hr⟩

theorem good_ED {D : ℤ} {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hpD : ¬ (p : ℤ) ∣ D) :
    goodZ (ED D) p = true := by
  rw [goodZ_iff, ED_disc]
  intro h
  have n2 : ¬ (p : ℤ) ∣ 2 ^ 4 := CF.dvd_two_pow hp (CF.not_dvd_of_lt (p := p) (x := 2) (by decide)
    (by omega)) 4
  have n3 : ¬ (p : ℤ) ∣ 3 ^ 3 := CF.dvd_two_pow hp (CF.not_dvd_of_lt (p := p) (x := 3) (by decide)
    (by omega)) 3
  rw [show -432 * D ^ 2 = (2 ^ 4 * 3 ^ 3) * (-D ^ 2) by ring] at h
  rcases CF.zdvd_mul hp _ _ h with h | h
  · rcases CF.zdvd_mul hp _ _ h with h | h
    · exact n2 h
    · exact n3 h
  · exact CF.dvd_two_pow hp hpD 2 (Int.dvd_neg.mp h)

/-- At a bad prime with `a_p = 0`, `P(pᵏ m) = a_{pᵏ} P(m)` reduces to `P(p · _) = 0`. -/
theorem thetaS_pow_bad {D : ℤ} {p : ℕ} (hbad : (p : ℤ) ∣ (ED D).Δ) (ha : apZ (ED D) p = 0)
    (hz : ∀ m, thetaS D (p * m) = 0) (m : ℕ) :
    ∀ k, thetaS D (p ^ k * m) = apkZ (ED D) p k * thetaS D m
  | 0 => by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm
  | k + 1 => by
    rw [CF.apkZ_bad (ED D) p hbad, ha, zero_pow (Nat.succ_ne_zero k), Int.zero_mul,
      show p ^ (k + 1) * m = p * (p ^ k * m) by ring]
    exact hz _

/-- **`P(pᵏm) = a_{pᵏ} P(m)`** for `p ∤ m`. -/
theorem thetaS_pow {D : ℤ} (hD0 : D ≠ 0) {p : ℕ} (hp : IsPrime p) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ k, thetaS D (p ^ k * m) = apkZ (ED D) p k * thetaS D m := by
  by_cases h2 : p = 2
  · subst h2
    exact thetaS_pow_bad (bad_ED ⟨3 * D, by ring⟩) (ap_ED_two D)
      (thetaS_bad hD0 isPrime2 ⟨D, rfl⟩) m
  by_cases h3 : p = 3
  · subst h3
    exact thetaS_pow_bad (bad_ED ⟨2 * D, by ring⟩) (ap_ED_three D) (thetaS_3 D) m
  have hp3 : 3 ≤ p := prime_ge3 hp h2
  by_cases hpD : (p : ℤ) ∣ D
  · exact thetaS_pow_bad (bad_ED (by obtain ⟨r, hr⟩ := hpD; exact ⟨6 * r, by rw [hr]; ring⟩))
      (ap_ED_bad D hp hp3 hpD)
      (thetaS_bad hD0 hp (by obtain ⟨r, hr⟩ := hpD; exact ⟨2 * r, by rw [hr]; ring⟩)) m
  have h5 : 5 ≤ p := by
    rcases Nat.lt_or_ge p 4 with h | h
    · exfalso; exact h3 (by omega)
    · rcases Nat.lt_or_ge p 5 with h' | h'
      · exfalso
        have e : p = 4 := by omega
        subst e
        rcases hp.2 2 (by decide) with e | e
        · exact absurd e (by decide)
        · exact absurd e (by decide)
      · exact h'
  have hodd : p % 2 = 1 := by
    by_cases h : p % 2 = 0
    · exfalso
      rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with e | e
      · exact absurd e (by decide)
      · exact h2 e.symm
    · omega
  have hg := good_ED hp h5 hpD
  have hrec : ∀ k, apkZ (ED D) p (k + 1 + 1) =
      apZ (ED D) p * apkZ (ED D) p (k + 1) - p * apkZ (ED D) p k := fun k => by
    show apZ (ED D) p * apkZ (ED D) p (k + 1) - (if goodZ (ED D) p then (p : ℤ) else 0) *
      apkZ (ED D) p k = _
    rw [if_pos hg]
  have h1' : apkZ (ED D) p 1 = apZ (ED D) p := rfl
  suffices HH : ∀ k, thetaS D (p ^ k * m) = apkZ (ED D) p k * thetaS D m ∧
      thetaS D (p ^ (k + 1) * m) = apkZ (ED D) p (k + 1) * thetaS D m from
    fun k => (HH k).1
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    rcases Nat.lt_or_ge (p % 3) 1 with h | h
    · exfalso
      rcases hp.2 3 (Nat.dvd_of_mod_eq_zero (by omega)) with e | e
      · exact absurd e (by decide)
      · exact h3 e.symm
    · rcases Nat.lt_or_ge (p % 3) 2 with h' | h'
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  rcases hmod with h1 | h1
  · obtain ⟨w, a0, b0, hw, hN, ha0, hb0, hπ0⟩ := prim_exists hp h1
    have hab : (-a0) ^ 2 - (-a0) * (-b0) + (-b0) ^ 2 = (p : ℤ) := by
      rw [← hN]; unfold nW; ring
    have hπ : (p : ℤ) ∣ -a0 + -b0 * w := by
      obtain ⟨c, hc⟩ := hπ0; exact ⟨-c, by linear_combination -hc⟩
    have ha : (-a0) % 3 = 1 := by omega
    have hb : (-b0) % 3 = 0 := by omega
    have hap := ap_pi hD0 hp h1 hpD hw ha hb hab hπ
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
      have HK := thetaS_hecke1 hD0 hp h1 hpD hw ha hb hab hπ m
      rw [tRS_zero hp.1 hm, Int.add_zero] at HK
      rw [Nat.zero_add, pow_one, h1', hap]; exact HK.symm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have HK := thetaS_hecke1 hD0 hp h1 hpD hw ha hb hab hπ (p ^ (k + 1) * m)
      have e1 : p * (p ^ (k + 1) * m) = p ^ (k + 1 + 1) * m := by ring
      have e2 : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
      have R := tRS_mul (D := D) hp h1 hpD (p ^ k * m)
      rw [← e2] at R
      rw [e1, R, ih.1, ih.2] at HK
      rw [hrec, hap]
      linear_combination -1 * HK
  · intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
      rw [Nat.zero_add, pow_one, thetaS_2zero hp h1 hm, h1', ap_ED_inert D hp h1, Int.zero_mul]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show p ^ (k + 1 + 1) * m = p * p * (p ^ k * m) by ring, thetaS_2mul hp h1 hodd hpD,
        ih.1, hrec, ap_ED_inert D hp h1]
      ring

theorem thetaS_one (D : ℤ) : thetaS D 1 = 2 := by
  unfold thetaS
  rw [tcBox_one (x0 := 1) (y0 := 0) (by unfold tcIn; decide) (by unfold tcIn; decide)
    (fun x y hx hy hne => by
      unfold tcIn at hx hy
      unfold tsW
      split
      · next c =>
        exfalso
        have ex : x = 1 := by push_cast at hx; omega
        have ey : y = 0 := by push_cast at hy; omega
        exact hne ⟨ex, ey⟩
      · rfl)]
  rw [tsW_pos (by decide)]
  show trW (psiS D ((1 : ℤ) : ZW)) = 2
  rw [psiS_int (by decide) fun l hl _ hl1 => by
    have := Int.le_of_dvd (by decide) hl1; have := hl.1; omega]
  rfl

/-- **`P(n) = 2 aₙ(y² = x³ + D)`** for every `D ≠ 0` and `n ≥ 1`. -/
theorem thetaS_eq_aN (D : ℤ) (hD0 : D ≠ 0) (n : ℕ) (hn : 0 < n) :
    thetaS D n = 2 * aN (ED D) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [show aN (ED D) 1 = 1 from TDLean.Constructive.Cx.mulN_at_one _ (fun _ => rfl), thetaS_one]; rfl
    · obtain ⟨i, -, hi⟩ := CF.exists_exp_pos (show 2 ≤ n by omega)
      have hdvd : nthPrime i ∣ n := by
        have := ZGraph.prime_dvd_eval hi; rwa [eval_ofNat n hn] at this
      have hp := CF.isPrime_nth i
      obtain ⟨k, m, e, hm0, hm⟩ := CF.tc_decomp hp.1 n hn
      have hk : k ≠ 0 := by
        rintro rfl; rw [pow_zero, Nat.one_mul] at e; subst e; exact hm hdvd
      have hmn : m < n := by
        have h2 : nthPrime i ≤ nthPrime i ^ k := Nat.le_self_pow hk _
        have h3 : 2 * m ≤ nthPrime i ^ k * m := Nat.mul_le_mul_right m (by have := hp.1; omega)
        omega
      rw [e, CF.aN_split (ED D) hm0 hm, thetaS_pow hD0 hp hm, ih m hmn hm0]
      ring

/-- **The L-series coefficients of every sextic twist `y² = x³ + D` are the Hecke coefficients of
`ψ_D(α) = conj χ_D(α) α`**: `aₙ(E_D) = Σ_{α primary, N α = n} ψ_D(α)` for all `n ≥ 1`, every
`D ≠ 0`, choice-free. -/
theorem aN_ED (D : ℤ) (hD0 : D ≠ 0) (n : ℕ) (hn : 0 < n) : aN (ED D) n = heckeS D n := by
  unfold heckeS
  rw [thetaS_eq_aN D hD0 n hn]
  exact (Int.mul_ediv_cancel_left _ (by decide)).symm

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.psi_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.psi_conj

/-- info: 'TDLean.Millennium.BSD.SX.thetaS_hecke1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.thetaS_hecke1

/-- info: 'TDLean.Millennium.BSD.SX.thetaS_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.thetaS_pow

/-- info: 'TDLean.Millennium.BSD.SX.thetaS_eq_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.thetaS_eq_aN

/-- info: 'TDLean.Millennium.BSD.SX.aN_ED' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.aN_ED
