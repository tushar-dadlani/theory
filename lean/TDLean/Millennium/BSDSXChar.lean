import TDLean.Millennium.BSDSTable

/-!
# Sextic twists, the class `D ≡ 16 (mod 64)`: the Hecke character unramified at `2`, choice-free

For `D = 16E`, `E ≡ 1 (mod 4)`, the curve `y² = x³ + D` is `y² + y = x³ + k` (`E = 4k + 1`), good
at `2`. Its Hecke character is `ψ_D` with the `2`-part removed:

* `qX E t = Π_{ℓ^e ∥ |E|} (t/ℓ)^e` (Legendre symbols only: no `χ₄`, `χ₈` factors);
* `cubX E α = Π_{ℓ^e ∥ |E|} χ_ℓ(α)^e` (no `χ₂`);
* `chiX E α = qX E (Nα) · conj cubX E α`, `psiX E α = conj chiX E α · α`.

Then:

* **`chiX_eq_chiD`**: `chiX E α = χ_{16E}(α)` whenever `Nα` is odd (`χ₂⁶ = 1`, `χ₈⁴ = 1`, and the
  `χ₄` factors cancel exactly because `E ≡ 1 mod 4`);
* **`chiX_neg2`**: `chiX E (−2α) = chiX E α` for primary `α` (`(4/ℓ) = 1`, `χ_ℓ(−2) = 1` for odd
  `ℓ ≠ 3`, `χ₃(−2) = 1`): `χ̃(−2) = 1`, so `ψ̃(−2) = −2`, i.e. the Euler factor `1 + 2·4^{−s}` at `2`;
* `chiX_congr` (periodic mod `72E`, hence mod `72 · 16E`), `chiX_isU` (values `0` or units).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW GRR

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. `pf` at powers of two -/

section PF2

variable {M : Type*} [CommRing M]

theorem pf_fuelX (g : ℕ → M) : ∀ f f' n : ℕ, n ≤ f → n ≤ f' → pf g f n = pf g f' n
  | 0, f', n, hn, _ => by
    have e : n = 0 := by omega
    subst e
    cases f' with
    | zero => rfl
    | succ f' => unfold pf; rw [if_neg (by decide)]
  | f + 1, 0, n, _, hn => by
    have e : n = 0 := by omega
    subst e; unfold pf; rw [if_neg (by decide)]
  | f + 1, f' + 1, n, hn, hn' => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos h2]
      obtain ⟨-, -, -, hlt, -⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      rw [pf_fuelX g f f' _ (by omega) (by omega)]
    · rw [if_neg h2, if_neg h2]

theorem lf_evenX {n : ℕ} (hn : 0 < n) : TDLean.Factor.EuclidLoop.lf (2 * n) = 2 := by
  obtain ⟨h2, -, hmin⟩ := TDLean.Factor.EuclidLoop.lf_spec (show 2 ≤ 2 * n by omega)
  rcases Nat.lt_or_ge 2 (TDLean.Factor.EuclidLoop.lf (2 * n)) with h | h
  · exact absurd ⟨n, rfl⟩ (hmin 2 (Nat.le_refl 2) h)
  · omega

theorem pf_twoX (g : ℕ → M) (f : ℕ) {n : ℕ} (hn : 0 < n) :
    pf g (f + 1) (2 * n) = g 2 * pf g f n := by
  conv_lhs => unfold pf
  rw [if_pos (by omega), lf_evenX hn, Nat.mul_div_cancel_left n (by decide)]

theorem pf_pow2X (g : ℕ → M) {n : ℕ} (hn : 0 < n) :
    ∀ j f f' : ℕ, 2 ^ j * n ≤ f → n ≤ f' → pf g f (2 ^ j * n) = g 2 ^ j * pf g f' n
  | 0, f, f', h, h' => by
    rw [pow_zero, Nat.one_mul] at h ⊢
    rw [pow_zero, one_mul]; exact pf_fuelX g f f' n h h'
  | j + 1, f, f', h, h' => by
    have hX : 0 < 2 ^ j * n := Nat.mul_pos (Nat.two_pow_pos j) hn
    have e : 2 ^ (j + 1) * n = 2 * (2 ^ j * n) := by rw [pow_succ]; ring
    rw [e] at h ⊢
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    rw [pf_twoX g f0 hX, pf_pow2X g hn j f0 f' (by omega) h', pow_succ]
    ring

end PF2

/-! ## 2. The character -/

/-- The quadratic part `Π_{ℓ^e ∥ |E|} (t/ℓ)^e`. -/
def qX (E : ℤ) (t : ℤ) : ℤ := pf (fun l => leg l t) E.natAbs E.natAbs

/-- The cubic part `Π_{ℓ^e ∥ |E|} χ_ℓ(α)^e`. -/
def cubX (E : ℤ) (z : ZW) : ZW := pf (fun l => chiL' l z) E.natAbs E.natAbs

/-- **The sextic character unramified at `2`**: `χ̃_E(α) = qX E (Nα) · conj cubX E α`. -/
def chiX (E : ℤ) (z : ZW) : ZW := ((qX E (nW z) : ℤ) : ZW) * cjW (cubX E z)

/-- **The Hecke character of `y² + y = x³ + k`** (`E = 4k + 1`): `ψ̃(α) = conj χ̃(α) · α`. -/
def psiX (E : ℤ) (z : ZW) : ZW := cjW (chiX E z) * z

/-! ## 3. Agreement with `χ_{16E}` on odd elements -/

theorem natAbs16 (E : ℤ) : (16 * E).natAbs = 2 ^ 4 * E.natAbs := by
  rw [Int.natAbs_mul]; rfl

theorem natAbs64 (E : ℤ) : 4 * (16 * E).natAbs = 2 ^ 6 * E.natAbs := by
  rw [natAbs16]; ring

theorem not_wdvd2 {z : ZW} (hz : nW z % 2 = 1) : ¬ WDvd 2 z := fun h => by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := wdvd_iff.mp h
  have e : nW z = 2 * (2 * (a ^ 2 - a * b + b ^ 2)) := by unfold nW; rw [ha, hb]; ring
  rw [e, Int.mul_emod_right] at hz
  exact absurd hz (by decide)

theorem uW_sixX : ∀ k, (k = 0 ∨ k = 2 ∨ k = 4) → uW k ^ 6 = 1 := by
  intro k hk; rcases hk with rfl | rfl | rfl <;> decide

theorem chiL'_two_six {z : ZW} (hz : nW z % 2 = 1) : chiL' 2 z ^ 6 = 1 := by
  unfold chiL' chiL
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  exact uW_sixX _ (chiKI_spec isPrime2 (by decide) (not_wdvd2 hz)).1

theorem cubD_16 {E : ℤ} (hE0 : E ≠ 0) {z : ZW} (hz : nW z % 2 = 1) :
    cubD (16 * E) z = cubX E z := by
  unfold cubD cubX
  rw [natAbs64, pf_pow2X _ (natAbs_pos hE0) 6 _ E.natAbs (Nat.le_refl _) (Nat.le_refl _),
    chiL'_two_six hz, one_mul]

theorem c8s_four {t : ℤ} (ht : t % 2 = 1) : c8s t ^ 4 = 1 := by
  rw [show c8s t ^ 4 = (c8s t * c8s t) * (c8s t * c8s t) by ring, ← c8s_mul, c8s_sq ht]; rfl

theorem chi4s_pm {t : ℤ} (ht : t % 2 = 1) : chi4s t = 1 ∨ chi4s t = -1 := by
  unfold chi4s
  rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

theorem chi4s_nat1 {n : ℕ} (h : n % 4 = 1) : chi4s (n : ℤ) = 1 := by
  unfold chi4s; rw [show (n : ℤ) % 4 = 1 by omega]; rfl

theorem chi4s_nat3 {n : ℕ} (h : n % 4 = 3) : chi4s (n : ℤ) = -1 := by
  unfold chi4s; rw [show (n : ℤ) % 4 = 3 by omega]; rfl

theorem odd_of_dvd_odd {l n : ℕ} (hl : IsPrime l) (hd : l ∣ n) (hn : n % 2 = 1) : l % 2 = 1 := by
  rcases Nat.lt_or_ge (l % 2) 1 with h | h
  · exfalso
    obtain ⟨c, rfl⟩ := hd
    have : (l * c) % 2 = 0 := by rw [Nat.mul_mod, show l % 2 = 0 by omega, Nat.zero_mul]
    omega
  · omega

/-- The `χ₄` factors of `Q_{16E}` at odd `t`. -/
theorem pf_chi4 {E : ℤ} (hE : E % 4 = 1) {t : ℤ} (ht : t % 2 = 1) :
    (if E < 0 then chi4s t else 1) *
      pf (fun l => if l % 4 = 1 then (1 : ℤ) else chi4s t) E.natAbs E.natAbs = 1 := by
  have hE0 : E ≠ 0 := fun e => by rw [e] at hE; exact absurd hE (by decide)
  have hodd : E.natAbs % 2 = 1 := by omega
  rw [pf_eval (φ := fun n : ℕ => if chi4s t = 1 then (1 : ℤ) else chi4s (n : ℤ))
    (by show (if chi4s t = 1 then (1 : ℤ) else chi4s ((1 : ℕ) : ℤ)) = 1; split <;> rfl)
    (fun x y => by
      show (if chi4s t = 1 then (1 : ℤ) else chi4s ((x * y : ℕ) : ℤ)) =
        (if chi4s t = 1 then (1 : ℤ) else chi4s (x : ℤ)) *
          (if chi4s t = 1 then (1 : ℤ) else chi4s (y : ℤ))
      split
      · rfl
      · rw [Nat.cast_mul, chi4s_mul])
    _ _ (Nat.le_refl _) (natAbs_pos hE0) (fun l hl hd => ?_)]
  · show (if E < 0 then chi4s t else 1) *
      (if chi4s t = 1 then (1 : ℤ) else chi4s (E.natAbs : ℤ)) = 1
    rcases chi4s_pm ht with h | h
    · rw [if_pos h]
      by_cases hn : E < 0
      · rw [if_pos hn, h]; rfl
      · rw [if_neg hn]; rfl
    · rw [if_neg (show ¬ chi4s t = 1 by rw [h]; decide)]
      by_cases hn : E < 0
      · rw [if_pos hn, h, chi4s_nat3 (by omega)]; rfl
      · rw [if_neg hn, chi4s_nat1 (by omega)]; rfl
  · have hl2 := odd_of_dvd_odd hl hd hodd
    show (if l % 4 = 1 then (1 : ℤ) else chi4s t) =
      (if chi4s t = 1 then (1 : ℤ) else chi4s (l : ℤ))
    rcases chi4s_pm ht with h | h
    · rw [if_pos h]
      by_cases h4 : l % 4 = 1
      · rw [if_pos h4]
      · rw [if_neg h4, h]
    · rw [if_neg (show ¬ chi4s t = 1 by rw [h]; decide)]
      by_cases h4 : l % 4 = 1
      · rw [if_pos h4, chi4s_nat1 h4]
      · rw [if_neg h4, h, chi4s_nat3 (by omega)]

theorem qD_16 {E : ℤ} (hE : E % 4 = 1) {t : ℤ} (ht : t % 2 = 1) : qD (16 * E) t = qX E t := by
  have hE0 : E ≠ 0 := fun e => by rw [e] at hE; exact absurd hE (by decide)
  have hodd : E.natAbs % 2 = 1 := by omega
  unfold qD qX
  rw [natAbs16, pf_pow2X _ (natAbs_pos hE0) 4 _ E.natAbs (Nat.le_refl _) (Nat.le_refl _)]
  rw [pf_congr (h := fun l => leg l t * (if l % 4 = 1 then (1 : ℤ) else chi4s t)) _ _
    (Nat.le_refl _) (fun l hl hd => by
      have hl2 := odd_of_dvd_odd hl hd hodd
      show qL l t = leg l t * (if l % 4 = 1 then (1 : ℤ) else chi4s t)
      unfold qL
      rw [if_neg (by omega)]
      by_cases h4 : l % 4 = 1
      · rw [if_pos h4, if_pos h4, mul_one]
      · rw [if_neg h4, if_neg h4]), pf_mul]
  have h2 : qL 2 t ^ 4 = 1 := by unfold qL; rw [if_pos rfl]; exact c8s_four ht
  have hc := pf_chi4 hE ht
  have hneg : (if 16 * E < 0 then chi4s t else 1) = (if E < 0 then chi4s t else 1) := by
    by_cases hn : E < 0
    · rw [if_pos (show 16 * E < 0 by omega), if_pos hn]
    · rw [if_neg (show ¬ 16 * E < 0 by omega), if_neg hn]
  rw [hneg, h2]
  generalize pf (fun l => leg l t) E.natAbs E.natAbs = A
  generalize pf (fun l => if l % 4 = 1 then (1 : ℤ) else chi4s t) E.natAbs E.natAbs = B at hc ⊢
  generalize (if E < 0 then chi4s t else 1) = C at hc ⊢
  linear_combination A * hc

/-- **`χ̃_E = χ_{16E}` on elements of odd norm**, `E ≡ 1 (mod 4)`. -/
theorem chiX_eq_chiD {E : ℤ} (hE : E % 4 = 1) {z : ZW} (hz : nW z % 2 = 1) :
    chiX E z = chiD (16 * E) z := by
  have hE0 : E ≠ 0 := fun e => by rw [e] at hE; exact absurd hE (by decide)
  unfold chiX chiD
  rw [qD_16 hE hz, cubD_16 hE0 hz]

/-! ## 4. The value at `−2` -/

theorem nW_neg2 (z : ZW) : nW (((-2 : ℤ) : ZW) * z) = 4 * nW z := by
  rw [nW_mul]; rfl

theorem prim_neg2 : Prim ((-2 : ℤ) : ZW) := ⟨by decide, by decide⟩

theorem leg_four {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) (t : ℤ) : leg l (4 * t) = leg l t := by
  have n2 : ¬ (l : ℤ) ∣ 2 := not_dvd_of_lt (p := l) (x := 2) (by decide) (by omega)
  rw [show (4 : ℤ) * t = 2 ^ 2 * t by ring, leg_mul hl h3, leg_sq hl h3 2 n2, one_mul]

/-- **`χ̃_E(−2α) = χ̃_E(α)`** for primary `α`, `E` odd. -/
theorem chiX_neg2 {E : ℤ} (hE : E % 2 = 1) {z : ZW} (hz : Prim z) :
    chiX E (((-2 : ℤ) : ZW) * z) = chiX E z := by
  have hodd : E.natAbs % 2 = 1 := by omega
  have hq : pf (fun l => leg l (4 * nW z)) E.natAbs E.natAbs =
      pf (fun l => leg l (nW z)) E.natAbs E.natAbs := by
    refine pf_congr _ _ (Nat.le_refl _) (fun l hl hd => ?_)
    have hl2 := odd_of_dvd_odd hl hd hodd
    exact leg_four hl (prime_ge3 hl (by omega)) _
  have hc : pf (fun l => chiL' l (((-2 : ℤ) : ZW) * z)) E.natAbs E.natAbs =
      pf (fun l => chiL' l z) E.natAbs E.natAbs := by
    refine pf_congr _ _ (Nat.le_refl _) (fun l hl hd => ?_)
    have hl2 := odd_of_dvd_odd hl hd hodd
    show chiL' l (((-2 : ℤ) : ZW) * z) = chiL' l z
    rw [chiL'_mul hl prim_neg2 hz]
    have h1 : chiL' l ((-2 : ℤ) : ZW) = 1 := by
      unfold chiL'
      by_cases h3 : l = 3
      · rw [if_pos h3]; rfl
      · rw [if_neg h3]
        refine chiL_int hl h3 (fun hd2 => ?_)
        have h3' := prime_ge3 hl (by omega)
        exact not_dvd_of_lt (p := l) (x := 2) (by decide) (by omega) (Int.dvd_neg.mp hd2)
    rw [h1, one_mul]
  unfold chiX qX cubX
  rw [nW_neg2, hq, hc]

/-- **`ψ̃_E(−2α) = −2 ψ̃_E(α)`** for primary `α`. -/
theorem psiX_neg2 {E : ℤ} (hE : E % 2 = 1) {z : ZW} (hz : Prim z) :
    psiX E (((-2 : ℤ) : ZW) * z) = ((-2 : ℤ) : ZW) * psiX E z := by
  unfold psiX; rw [chiX_neg2 hE hz]; ring

/-! ## 5. Periodicity and values -/

theorem dvd_natAbsX {E : ℤ} {l : ℕ} (hd : l ∣ E.natAbs) : (l : ℤ) ∣ E := natAbs_dvd_of hd

/-- **`χ̃_E` is periodic mod `72E`.** -/
theorem chiX_congr (E : ℤ) {z u : ZW} (h : WDvd (72 * E) (z - u)) : chiX E z = chiX E u := by
  have hN := nW_sub_dvd h
  have hq : pf (fun l => leg l (nW z)) E.natAbs E.natAbs =
      pf (fun l => leg l (nW u)) E.natAbs E.natAbs :=
    pf_congr _ _ (Nat.le_refl _) (fun l _ hd =>
      leg_congr l (dvd_trans (dvd_trans (dvd_natAbsX hd) ⟨72, by ring⟩) hN))
  have hc : pf (fun l => chiL' l z) E.natAbs E.natAbs = pf (fun l => chiL' l u) E.natAbs E.natAbs := by
    refine pf_congr _ _ (Nat.le_refl _) (fun l hl hd => ?_)
    unfold chiL'
    by_cases h3 : l = 3
    · rw [if_pos h3, if_pos h3]
      exact chi3S_congr (by
        have := (wdvd_iff.mp (wdvd_of_dvd (l := 9) ⟨8 * E, by ring⟩ h)).2
        rwa [im_sub] at this)
    · rw [if_neg h3, if_neg h3]
      exact chiL_congr hl h3 (wdvd_of_dvd (dvd_trans (dvd_natAbsX hd) ⟨72, by ring⟩) h)
  unfold chiX qX cubX
  rw [hq, hc]

/-- Periodic mod `72 · 16E` (the modulus of the `E_{16E}` table). -/
theorem chiX_congr16 (E : ℤ) {z u : ZW} (h : WDvd (72 * (16 * E)) (z - u)) :
    chiX E z = chiX E u :=
  chiX_congr E (wdvd_of_dvd ⟨16, by ring⟩ h)

theorem qX_t3 (E t : ℤ) : T3 (qX E t) :=
  pf_closed T3 (Or.inr (Or.inr rfl)) (fun _ _ => t3_mul) _ (fun l hl => leg_t3 hl t) _ _

/-- **`χ̃_E(z)` is `0` or a unit.** -/
theorem chiX_isU (E : ℤ) (z : ZW) : IsUW (chiX E z) := by
  unfold chiX cubX
  exact isU_mul (isU_t3 (qX_t3 E _)) (isU_cj (pf_closed IsUW isU_one (fun _ _ => isU_mul) _
    (fun l _ => chiL'_isU z) _ _))

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.chiX_eq_chiD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiX_eq_chiD

/-- info: 'TDLean.Millennium.BSD.SX.chiX_neg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiX_neg2

/-- info: 'TDLean.Millennium.BSD.SX.psiX_neg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.psiX_neg2

/-- info: 'TDLean.Millennium.BSD.SX.chiX_congr16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiX_congr16

/-- info: 'TDLean.Millennium.BSD.SX.chiX_isU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiX_isU
