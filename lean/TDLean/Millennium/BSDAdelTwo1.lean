import TDLean.Millennium.BSDAdelChi1

/-!
# Adelic-lite layer over `ℤ[ω]`, place `2`, I: the twelve classes of `λ_2`, choice-free

`λ_2 = lam2 D` (`BSDAdelChi1`) is `q₂(Nz) · P₂(z)` with `q₂ = q2 D` a character mod `8` of `ℤ` and
`P₂(z) = χ_2(z)^{2 + v₂(D)}` (`pt2`). Without factorising `D` we read off three invariants:

* `cl3 D`, `cl5 D ∈ {0, 1}`: `q₂(3) = (−1)^{cl3}`, `q₂(5) = (−1)^{cl5}` (`q2_three`, `q2_five`; `q₂(1) = 1`,
  `q₂(t)² = 1` for odd `t`);
* `clk D ∈ {0, 1, 2}`: `P₂(ω) = ω^{clk}` (`P₂(ω)³ = P₂(1) = 1`, `pt2_om`).

**`lam2_cls`**: `λ_2(z) = lam2c (cl3 D) (cl5 D) (clk D) z` with the explicit

    lam2c i3 i5 k z = tQ2 i3 i5 (Nz) · tP2 k z,
    tQ2 i3 i5 t = (−1)^{i3 [t ≡ 3 (4)]} (−1)^{i5 [t ≡ 5, 7 (8)]},
    tP2 k z = 0, 1, ω^k, ω^{2k}   for   z ≡ 0, 1, ω, 1 + ω  (mod 2).

`lam2c i3 i5 k` is periodic mod `2^{e2c}` (`lam2c_per`), where the conductor exponent is

    e2c i3 i5 k = 3 if i5 = 1;  2 if i5 = 0, i3 = 1;  1 if i5 = i3 = 0, k ≠ 0;  0 if i5 = i3 = k = 0.

(In terms of `D = 2^v D'`: `i5 ≡ v`, `i3 ≡ v + [D' ≡ 3 (4)]`, `k ≡ 2 + v (mod 3)`; numerically checked
in `scripts/explore/adelic/place2_check.py` against `hecke.py`.) In the class `e2c = 0`
(`v ≡ 4 (mod 6)`, `D' ≡ 1 (mod 4)`), `λ_2` is the *principal* character mod `2` (`lam2_good`): it is
not primitive and `λ_D` is not the primitive Hecke character at `2` (use `lamX`, `lamX_regroup`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The explicit class characters -/

/-- `Q(t) = (−1)^{i3 [t ≡ 3 (4)]} (−1)^{i5 [t ≡ 5, 7 (8)]}`. -/
def tQ2 (i3 i5 : ℕ) (t : ℤ) : ℤ :=
  (if i3 = 1 ∧ t % 4 = 3 then -1 else 1) * (if i5 = 1 ∧ (t % 8 = 5 ∨ t % 8 = 7) then -1 else 1)

/-- `P(z) = 0, 1, ω^k, ω^{2k}` for `z ≡ 0, 1, ω, 1 + ω (mod 2)`. -/
def tP2 (k : ℕ) (z : ZW) : ZW :=
  if z.re % 2 = 0 ∧ z.im % 2 = 0 then 0
  else if z.im % 2 = 0 then 1
  else if z.re % 2 = 0 then uW ((2 * k) % 6)
  else uW ((4 * k) % 6)

/-- **The class character** `λ_2 = Q(Nz) P(z)`. -/
def lam2c (i3 i5 k : ℕ) (z : ZW) : ZW := ((tQ2 i3 i5 (nW z) : ℤ) : ZW) * tP2 k z

/-- **The conductor exponent of the class.** -/
def e2c (i3 i5 k : ℕ) : ℕ := if i5 = 1 then 3 else if i3 = 1 then 2 else if k = 0 then 0 else 1

/-! ## 2. Periodicity of the class characters -/

theorem emod2_eqP2 {a b : ℤ} (h : (2 : ℤ) ∣ a - b) : a % 2 = b % 2 := by
  obtain ⟨c, hc⟩ := h; omega

theorem tP2_congr (k : ℕ) {z z' : ZW} (h : WDvd 2 (z - z')) : tP2 k z = tP2 k z' := by
  obtain ⟨h1, h2⟩ := wdvd_iff.mp h
  rw [ZW.re_sub] at h1; rw [ZW.im_sub] at h2
  unfold tP2
  rw [emod2_eqP2 h1, emod2_eqP2 h2]

theorem tQ2_congr8 (i3 i5 : ℕ) {t t' : ℤ} (h : (8 : ℤ) ∣ t - t') : tQ2 i3 i5 t = tQ2 i3 i5 t' := by
  obtain ⟨c, hc⟩ := h
  have e4 : t % 4 = t' % 4 := by omega
  have e8 : t % 8 = t' % 8 := by omega
  unfold tQ2; rw [e4, e8]

theorem tQ2_congr4 (i3 : ℕ) {t t' : ℤ} (h : (4 : ℤ) ∣ t - t') : tQ2 i3 0 t = tQ2 i3 0 t' := by
  obtain ⟨c, hc⟩ := h
  have e4 : t % 4 = t' % 4 := by omega
  unfold tQ2
  rw [e4, if_neg (show ¬ (0 = 1 ∧ (t % 8 = 5 ∨ t % 8 = 7)) from fun h => absurd h.1 (by decide)),
    if_neg (show ¬ (0 = 1 ∧ (t' % 8 = 5 ∨ t' % 8 = 7)) from fun h => absurd h.1 (by decide))]

theorem tQ2_00 (t : ℤ) : tQ2 0 0 t = 1 := by
  unfold tQ2
  rw [if_neg (fun h => absurd h.1 (by decide)), if_neg (fun h => absurd h.1 (by decide))]; rfl

theorem wdvd_of_powP2 {e e' : ℕ} (he : e' ≤ e) {z : ZW} (h : WDvd ((2 ^ e : ℕ) : ℤ) z) :
    WDvd ((2 ^ e' : ℕ) : ℤ) z :=
  wdvd_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 he)) h

/-- **`lam2c` is periodic mod `2^{e2c}`.** -/
theorem lam2c_per {i3 i5 k : ℕ} (hi3 : i3 < 2) (hi5 : i5 < 2) {z z' : ZW}
    (h : WDvd ((2 ^ e2c i3 i5 k : ℕ) : ℤ) (z - z')) (h0 : e2c i3 i5 k ≠ 0) :
    lam2c i3 i5 k z = lam2c i3 i5 k z' := by
  unfold lam2c
  have h1 : 1 ≤ e2c i3 i5 k := Nat.pos_of_ne_zero h0
  rw [tP2_congr k (wdvd_of_powP2 (e' := 1) h1 h)]
  have hq : tQ2 i3 i5 (nW z) = tQ2 i3 i5 (nW z') := by
    unfold e2c at h h0
    by_cases h5 : i5 = 1
    · rw [if_pos h5] at h
      exact tQ2_congr8 i3 i5 (nW_sub_dvd h)
    · rw [if_neg h5] at h
      have e5 : i5 = 0 := by omega
      subst e5
      by_cases h3 : i3 = 1
      · rw [if_pos h3] at h
        exact tQ2_congr4 i3 (nW_sub_dvd h)
      · have e3 : i3 = 0 := by omega
        subst e3
        rw [tQ2_00, tQ2_00]
  rw [hq]

/-! ## 3. The invariants of `D` -/

/-- `P₂(z) = χ_2(z)^{2 + v₂(D)}`. -/
def pt2 (D : ℤ) (z : ZW) : ZW := pf (fun l => if l = 2 then chiL 2 z else 1) (4 * D.natAbs) (4 * D.natAbs)

/-- `q₂(3) = (−1)^{cl3 D}`. -/
def cl3 (D : ℤ) : ℕ := if q2 D 3 = 1 then 0 else 1

/-- `q₂(5) = (−1)^{cl5 D}`. -/
def cl5 (D : ℤ) : ℕ := if q2 D 5 = 1 then 0 else 1

/-- `P₂(ω) = ω^{clk D}`. -/
def clk (D : ℤ) : ℕ := if pt2 D (uW 2) = uW 0 then 0 else if pt2 D (uW 2) = uW 2 then 1 else 2

/-- **The conductor exponent of `λ_2` at `2`.** -/
def e2 (D : ℤ) : ℕ := e2c (cl3 D) (cl5 D) (clk D)

/-- The unit `s₂ = τ₂ / conj f₂` (it is `1` in every class). -/
def s2 (_D : ℤ) : ZW := 1

theorem s2_UZ (D : ℤ) : UZ (s2 D) ∧ s2 D ≠ 0 := ⟨uz_one, fun h => zw_zero_ne_one h.symm⟩

theorem cl3_lt (D : ℤ) : cl3 D < 2 := by unfold cl3; split_ifs <;> decide
theorem cl5_lt (D : ℤ) : cl5 D < 2 := by unfold cl5; split_ifs <;> decide
theorem clk_lt (D : ℤ) : clk D < 3 := by unfold clk; split_ifs <;> decide

theorem lam2_eq (D : ℤ) (z : ZW) : lam2 D z = ((q2 D (nW z) : ℤ) : ZW) * pt2 D z := rfl

/-! ## 4. `q₂` on odd numbers -/

theorem q2_one (D : ℤ) : q2 D 1 = 1 := by
  unfold q2
  have h : pf (fun l => if l = 2 then c8s 1 else if l % 4 = 3 then chi4s 1 else 1) D.natAbs D.natAbs = 1 :=
    pf_prop (fun x : ℤ => x = 1) rfl (fun a b ha hb => by rw [ha, hb]; rfl) _ _ _ (le_refl _)
      (fun l _ _ => by
        show (if l = 2 then c8s 1 else if l % 4 = 3 then chi4s 1 else 1) = 1
        split_ifs <;> rfl)
  rw [h]
  split_ifs <;> rfl

theorem int_unit_of_sqP2 {x : ℤ} (h3 : x = 1 ∨ x = -1 ∨ x = 0) (h : x * x = 1) : x = 1 ∨ x = -1 := by
  rcases h3 with h3 | h3 | h3
  · exact Or.inl h3
  · exact Or.inr h3
  · exfalso; rw [h3] at h; exact absurd h (by decide)

theorem q2_valP2 (D t : ℤ) : q2 D t = 1 ∨ q2 D t = -1 ∨ q2 D t = 0 := by
  unfold q2
  have hP := pf_prop (fun x : ℤ => x = 1 ∨ x = -1 ∨ x = 0) (Or.inl rfl) (fun a b ha hb => by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    (fun l => if l = 2 then c8s t else if l % 4 = 3 then chi4s t else 1) D.natAbs D.natAbs (le_refl _)
    (fun l _ _ => by
      beta_reduce
      split_ifs
      · exact c8s_val t
      · exact chi4s_val t
      · exact Or.inl rfl)
  have hA : (if D < 0 then chi4s t else 1) = 1 ∨ (if D < 0 then chi4s t else 1) = -1 ∨
      (if D < 0 then chi4s t else 1) = 0 := by
    split_ifs
    · exact chi4s_val t
    · exact Or.inl rfl
  generalize (if D < 0 then chi4s t else 1) = A at hA ⊢
  generalize pf (fun l => if l = 2 then c8s t else if l % 4 = 3 then chi4s t else 1) D.natAbs D.natAbs = B at hP ⊢
  rcases hA with rfl | rfl | rfl <;> rcases hP with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem q2_sq_oddP2 (D : ℤ) {t : ℤ} (h : t % 8 = 3 ∨ t % 8 = 5) : q2 D t * q2 D t = 1 := by
  rw [← q2_mul, q2_congr D (t := t * t) (s := 1) ?_, q2_one]
  rcases h with h | h
  · obtain ⟨c, hc⟩ : (8 : ℤ) ∣ t - 3 := ⟨t / 8, by omega⟩
    exact ⟨c * c * 8 + 6 * c + 1, by rw [show t = 8 * c + 3 by omega]; ring⟩
  · obtain ⟨c, hc⟩ : (8 : ℤ) ∣ t - 5 := ⟨t / 8, by omega⟩
    exact ⟨c * c * 8 + 10 * c + 3, by rw [show t = 8 * c + 5 by omega]; ring⟩

theorem q2_three (D : ℤ) : q2 D 3 = if cl3 D = 1 then -1 else 1 := by
  unfold cl3
  rcases int_unit_of_sqP2 (q2_valP2 D 3) (q2_sq_oddP2 D (Or.inl rfl)) with h | h
  · rw [h]; decide
  · rw [h]; decide

theorem q2_five (D : ℤ) : q2 D 5 = if cl5 D = 1 then -1 else 1 := by
  unfold cl5
  rcases int_unit_of_sqP2 (q2_valP2 D 5) (q2_sq_oddP2 D (Or.inr rfl)) with h | h
  · rw [h]; decide
  · rw [h]; decide

theorem tQ2_tab : ∀ a, a < 2 → ∀ b, b < 2 → tQ2 a b 1 = 1 ∧ tQ2 a b 3 = (if a = 1 then -1 else 1) ∧
    tQ2 a b 5 = (if b = 1 then -1 else 1) ∧
    tQ2 a b 7 = (if a = 1 then -1 else 1) * (if b = 1 then -1 else 1) := by decide +kernel

theorem odd8_casesP2 {s : ℤ} (h0 : 0 ≤ s) (h8 : s < 8) (h2 : s % 2 = 1) {P : ℤ → Prop} (h1 : P 1) (h3 : P 3)
    (h5 : P 5) (h7 : P 7) : P s := by
  rcases Int.lt_or_le s 2 with a | a
  · rw [show s = 1 by omega]; exact h1
  rcases Int.lt_or_le s 4 with b | b
  · rw [show s = 3 by omega]; exact h3
  rcases Int.lt_or_le s 6 with c | c
  · rw [show s = 5 by omega]; exact h5
  · rw [show s = 7 by omega]; exact h7

/-- **`q₂` on odd numbers is the class character `tQ2`.** -/
theorem q2_odd (D : ℤ) {t : ℤ} (ht : t % 2 = 1) : q2 D t = tQ2 (cl3 D) (cl5 D) t := by
  rw [q2_congr D (t := t) (s := t % 8) ⟨t / 8, by omega⟩,
    tQ2_congr8 (cl3 D) (cl5 D) (t := t) (t' := t % 8) ⟨t / 8, by omega⟩]
  have h0 : 0 ≤ t % 8 := Int.emod_nonneg _ (by decide)
  have h8 : t % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have h2 : t % 8 % 2 = 1 := by omega
  generalize t % 8 = s at h0 h8 h2 ⊢
  have c3 := cl3_lt D
  have c5 := cl5_lt D
  have q3 := q2_three D
  have q5 := q2_five D
  generalize cl3 D = a at c3 q3 ⊢
  generalize cl5 D = b at c5 q5 ⊢
  have T := tQ2_tab a c3 b c5
  refine odd8_casesP2 h0 h8 h2 (P := fun s => q2 D s = tQ2 a b s) ?_ ?_ ?_ ?_
  · show q2 D 1 = tQ2 a b 1
    rw [q2_one, T.1]
  · show q2 D 3 = tQ2 a b 3
    rw [q3, T.2.1]
  · show q2 D 5 = tQ2 a b 5
    rw [q5, T.2.2.1]
  · show q2 D 7 = tQ2 a b 7
    rw [q2_congr D (t := 7) (s := 3 * 5) ⟨-1, by decide⟩, q2_mul, q3, q5, T.2.2.2]

/-! ## 5. `P₂` -/

theorem pt2_mul (D : ℤ) (z w : ZW) : pt2 D (z * w) = pt2 D z * pt2 D w := by
  unfold pt2
  exact pf_mulF (fun l z => if l = 2 then chiL 2 z else 1) (le_refl _) (fun l _ _ => by
    beta_reduce
    by_cases h2 : l = 2
    · rw [if_pos h2, if_pos h2, if_pos h2, chiL_mul isPrime2 (by decide)]
    · rw [if_neg h2, if_neg h2, if_neg h2]; ring)

theorem pt2_congr (D : ℤ) {z z' : ZW} (h : WDvd 2 (z - z')) : pt2 D z = pt2 D z' := by
  unfold pt2
  rw [chiL_congr isPrime2 (by decide) h]

theorem chiL2_one : chiL 2 1 = 1 := by decide +kernel

theorem pt2_one (D : ℤ) : pt2 D 1 = 1 := by
  unfold pt2
  exact pf_prop (fun x : ZW => x = 1) rfl (fun a b ha hb => by rw [ha, hb, _root_.mul_one]) _ _ _ (le_refl _)
    (fun l _ _ => by
      show (if l = 2 then chiL 2 1 else 1) = 1
      split_ifs
      · exact chiL2_one
      · rfl)

theorem pt2_zero {D : ℤ} (hD : D ≠ 0) {z : ZW} (h : WDvd 2 z) : pt2 D z = 0 := by
  unfold pt2
  have e := pf_pow2X (fun l => if l = 2 then chiL 2 z else 1) (natAbs_pos hD) 2 (4 * D.natAbs) D.natAbs
    (by omega) (le_refl _)
  rw [show 2 ^ 2 * D.natAbs = 4 * D.natAbs by ring] at e
  rw [e]
  show (if (2 : ℕ) = 2 then chiL 2 z else 1) ^ 2 * _ = 0
  rw [if_pos rfl]
  obtain ⟨w, hw⟩ := h
  have h0 : chiL 2 z = 0 := chiL_dvdN isPrime2 (by decide) (z := z) (by
    rw [hw, nW_mul]; exact ⟨2 * nW w, by
      rw [show nW ((2 : ℤ) : ZW) = 4 by decide]; ring⟩)
  rw [h0]; ring

theorem pt2_UZ (D : ℤ) (z : ZW) : UZ (pt2 D z) := by
  unfold pt2
  refine uz_pf _ (le_refl _) fun l _ _ => ?_
  show UZ (if l = 2 then chiL 2 z else 1)
  split_ifs
  · exact uz_chiLa 2 z
  · exact uz_one

theorem uW_cubeP2 : ∀ j, j < 6 → uW j * (uW j * uW j) = 1 → uW j = uW 0 ∨ uW j = uW 2 ∨ uW j = uW 4 := by
  decide +kernel

theorem pt2_cube (D : ℤ) : pt2 D (uW 2) = uW 0 ∨ pt2 D (uW 2) = uW 2 ∨ pt2 D (uW 2) = uW 4 := by
  have h3 : pt2 D (uW 2) * (pt2 D (uW 2) * pt2 D (uW 2)) = 1 := by
    rw [← pt2_mul, ← pt2_mul, show uW 2 * (uW 2 * uW 2) = 1 by decide, pt2_one]
  rcases pt2_UZ D (uW 2) with h | ⟨j, hj, h⟩
  · exfalso; rw [h, MulZeroClass.zero_mul] at h3; exact zw_zero_ne_one h3
  · rw [h] at h3 ⊢; exact uW_cubeP2 j hj h3

theorem pt2_om (D : ℤ) : pt2 D (uW 2) = uW ((2 * clk D) % 6) := by
  unfold clk
  rcases pt2_cube D with h | h | h
  · rw [if_pos h, h]
  · rw [if_neg (by rw [h]; decide), if_pos h, h]
  · rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), h]

theorem wdvd2_ofP2 {z w : ZW} (h1 : z.re % 2 = w.re % 2) (h2 : z.im % 2 = w.im % 2) : WDvd 2 (z - w) :=
  wdvd_iff.mpr ⟨by rw [ZW.re_sub]; exact Int.dvd_of_emod_eq_zero (by omega),
    by rw [ZW.im_sub]; exact Int.dvd_of_emod_eq_zero (by omega)⟩

theorem uW_sq_kP2 : ∀ k, k < 3 → uW ((2 * k) % 6) * uW ((2 * k) % 6) = uW ((4 * k) % 6) := by decide +kernel

theorem emod2_oneP2 {x : ℤ} (h : ¬ x % 2 = 0) : x % 2 = 1 % 2 := by omega

theorem emod2_m1P2 {x : ℤ} (h : ¬ x % 2 = 0) : x % 2 = (-1) % 2 := by omega

/-- **`P₂` is the class function `tP2`.** -/
theorem pt2_cls {D : ℤ} (hD : D ≠ 0) (z : ZW) : pt2 D z = tP2 (clk D) z := by
  unfold tP2
  by_cases h0 : z.re % 2 = 0 ∧ z.im % 2 = 0
  · rw [if_pos h0]
    exact pt2_zero hD (wdvd_iff.mpr ⟨Int.dvd_of_emod_eq_zero h0.1, Int.dvd_of_emod_eq_zero h0.2⟩)
  rw [if_neg h0]
  by_cases hi : z.im % 2 = 0
  · have hr : ¬ z.re % 2 = 0 := fun e => h0 ⟨e, hi⟩
    rw [if_pos hi, pt2_congr D (z' := 1) (wdvd2_ofP2 (emod2_oneP2 hr) (by rw [hi]; rfl)), pt2_one]
  rw [if_neg hi]
  by_cases hr : z.re % 2 = 0
  · rw [if_pos hr, pt2_congr D (z' := uW 2) (wdvd2_ofP2 (by rw [hr]; rfl) (emod2_oneP2 hi)), pt2_om]
  · rw [if_neg hr, pt2_congr D (z' := uW 2 * uW 2) (wdvd2_ofP2 (emod2_m1P2 hr) (emod2_m1P2 hi)), pt2_mul, pt2_om,
      uW_sq_kP2 _ (clk_lt D)]

/-! ## 6. The class formula -/

theorem nW_oddP2 (z : ZW) (h : ¬ (z.re % 2 = 0 ∧ z.im % 2 = 0)) : nW z % 2 = 1 := by
  unfold nW
  obtain ⟨a, ha⟩ : ∃ a, z.re = 2 * a + z.re % 2 := ⟨z.re / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b + z.im % 2 := ⟨z.im / 2, by omega⟩
  have r0 : 0 ≤ z.re % 2 := Int.emod_nonneg _ (by decide)
  have r1 : z.re % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  have s0 : 0 ≤ z.im % 2 := Int.emod_nonneg _ (by decide)
  have s1 : z.im % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  generalize z.re % 2 = r at ha r0 r1 h
  generalize z.im % 2 = s at hb s0 s1 h
  rw [ha, hb]
  have e : (2 * a + r) ^ 2 - (2 * a + r) * (2 * b + s) + (2 * b + s) ^ 2 =
      (r * r - r * s + s * s) + 2 * (2 * a * a + 2 * a * r - 2 * a * b - a * s - r * b + 2 * b * b + 2 * b * s) := by
    ring
  rw [e, Int.add_mul_emod_self_left]
  rcases Int.lt_or_le r 1 with hr | hr <;> rcases Int.lt_or_le s 1 with hs | hs
  · exfalso; exact h ⟨by omega, by omega⟩
  · rw [show r = 0 by omega, show s = 1 by omega]; decide
  · rw [show r = 1 by omega, show s = 0 by omega]; decide
  · rw [show r = 1 by omega, show s = 1 by omega]; decide

/-- **`λ_2` is the class character**: `lam2 D = lam2c (cl3 D) (cl5 D) (clk D)`. -/
theorem lam2_cls {D : ℤ} (hD : D ≠ 0) (z : ZW) : lam2 D z = lam2c (cl3 D) (cl5 D) (clk D) z := by
  rw [lam2_eq, pt2_cls hD]
  unfold lam2c
  by_cases h0 : z.re % 2 = 0 ∧ z.im % 2 = 0
  · have e : tP2 (clk D) z = 0 := by unfold tP2; rw [if_pos h0]
    rw [e, MulZeroClass.mul_zero, MulZeroClass.mul_zero]
  · rw [q2_odd D (nW_oddP2 z h0)]

/-- `λ_2(1) = 1`. -/
theorem lam2_one (D : ℤ) : lam2 D 1 = 1 := by
  rw [lam2_eq, pt2_one, q2_congr D (t := nW 1) (s := 1) ⟨0, by decide⟩, q2_one]; rfl

/-- `λ_2` is periodic mod `2^{e2 D}` (for `e2 D ≠ 0`). -/
theorem lam2_per {D : ℤ} (hD : D ≠ 0) (h0 : e2 D ≠ 0) {z z' : ZW} (h : WDvd ((2 ^ e2 D : ℕ) : ℤ) (z - z')) :
    lam2 D z = lam2 D z' := by
  rw [lam2_cls hD, lam2_cls hD]
  exact lam2c_per (cl3_lt D) (cl5_lt D) h h0

/-- **The unramified class** `e2 D = 0`: `λ_2` is the principal character mod `2`. -/
theorem lam2_good {D : ℤ} (hD : D ≠ 0) (h0 : e2 D = 0) (z : ZW) :
    lam2 D z = if z.re % 2 = 0 ∧ z.im % 2 = 0 then 0 else 1 := by
  rw [lam2_cls hD]
  unfold e2 e2c at h0
  have a5 : cl5 D = 0 := by
    by_cases h5 : cl5 D = 1
    · rw [if_pos h5] at h0; exact absurd h0 (by decide)
    · have := cl5_lt D; omega
  rw [if_neg (by rw [a5]; decide)] at h0
  have a3 : cl3 D = 0 := by
    by_cases h3 : cl3 D = 1
    · rw [if_pos h3] at h0; exact absurd h0 (by decide)
    · have := cl3_lt D; omega
  rw [if_neg (by rw [a3]; decide)] at h0
  have ak : clk D = 0 := by
    by_cases hk : clk D = 0
    · exact hk
    · rw [if_neg hk] at h0; exact absurd h0 (by decide)
  unfold lam2c tP2
  rw [a3, a5, ak, tQ2_00]
  split_ifs <;> decide

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_cls

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_per

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_good

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_one
