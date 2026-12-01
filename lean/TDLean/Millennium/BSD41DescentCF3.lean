import TDLean.Millennium.BSD41DescentCF2
import TDLean.Millennium.BSD800DescentCF4

/-!
# `y² = x³ − 1681x`: weighted naive heights on integer triples, choice-free

For a reduced triple `R = (a, b, d)` with weighted height `H = ht41 R = max(|a|, 41d²)`:

* `bd_le41`: `6|bd| ≤ H²` (`41(bd)² = 41d²·a·(a² − 1681d⁴) ≤ H⁴`);
* **`ht_add41`**: if `R₂` is reduced with `x(R₂) = x(R + S)`, `S = (α/δ², β/δ³)`, then
  `ht(R₂) ≤ K H²` whenever `246K ≥ 6(|α| + 41δ²)² + 82|β||δ|` and `41K ≥ (|α| + 41δ²)²`;
* **`dbl_low41`**: if `41 ∤ a`, `b ≠ 0` and `R₂` is reduced with `x(R₂) = x(2R)`, then
  `H⁴ ≤ 4 ht(R₂)` and `41 ∤ a(R₂)`;
* `b0_small41`: a reduced 2-torsion triple has height `41`;
* `drop41`: `h⁴ ≤ 4 · 218160180 H²` and `H ≥ 29541` force `h < H`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF41

open CF800 (Cop800 Tr800 XE800 cop_symm800 cop_dvd800 cop_mul800 cop_pow800 cop_add_mul800
  cop_of_dvd800 cop_of_eq800 pow_ne_zero800 sq_pos800 sq_nonneg800 cop2800 par800 odd_sq800
  even_sq800 not_both_even800 natAbs_sub_le800 natAbs_sq_cast800 le_of_sq_le800)

theorem natAbs_four_cast41 (x : ℤ) : 1681 * x ^ 4 = ((((41 * x.natAbs ^ 2) ^ 2 : ℕ)) : ℤ) := by
  rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow, Int.natAbs_sq]; ring

/-! ## Upper bounds -/

/-- **`6|bd| ≤ H²`.** -/
theorem bd_le41 {t : Tr800} (h : OnC41 t) : 6 * (t.b * t.d).natAbs ≤ ht41 t ^ 2 := by
  obtain ⟨hA, hD⟩ := ht_ge41 t
  generalize ht41 t = H at hA hD
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hb, -⟩ := h
  simp only at hA hD hb ⊢
  have hsq : (b * d) ^ 2 = d ^ 2 * a * (a ^ 2 - 1681 * d ^ 4) := by rw [mul_pow, hb]; ring
  have hM : (a ^ 2 - 1681 * d ^ 4).natAbs ≤ H ^ 2 := by
    rw [natAbs_sq_cast800 a, natAbs_four_cast41 d]
    have h1 : a.natAbs ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hA 2
    have h2 : (41 * d.natAbs ^ 2) ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hD 2
    exact natAbs_sub_le800 h1 h2
  have key : (6 * (b * d).natAbs) ^ 2 ≤ (H ^ 2) ^ 2 := by
    have e1 : (b * d).natAbs ^ 2 = d.natAbs ^ 2 * a.natAbs * (a ^ 2 - 1681 * d ^ 4).natAbs := by
      rw [← Int.natAbs_pow, hsq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    have e2 : 41 * (d.natAbs ^ 2 * a.natAbs * (a ^ 2 - 1681 * d ^ 4).natAbs) ≤ H * H * H ^ 2 := by
      calc 41 * (d.natAbs ^ 2 * a.natAbs * (a ^ 2 - 1681 * d ^ 4).natAbs)
          = (41 * d.natAbs ^ 2) * a.natAbs * (a ^ 2 - 1681 * d ^ 4).natAbs := by ring
        _ ≤ H * H * H ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hD hA) hM
    have e3 : (6 * (b * d).natAbs) ^ 2 = 36 * (b * d).natAbs ^ 2 := by ring
    have e4 : (H ^ 2) ^ 2 = H * H * H ^ 2 := by ring
    rw [e3, e4, e1]
    omega
  exact le_of_sq_le800 key

theorem eG_le41 (s t : Tr800) :
    41 * (eG41 s t).natAbs ≤ (s.a.natAbs + 41 * s.d.natAbs ^ 2) * ht41 t := by
  obtain ⟨hA, hD⟩ := ht_ge41 t
  generalize ht41 t = H at hA hD
  unfold eG41
  calc 41 * (t.a * s.d ^ 2 - s.a * t.d ^ 2).natAbs
      ≤ 41 * ((t.a * s.d ^ 2).natAbs + (s.a * t.d ^ 2).natAbs) :=
        Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)
    _ = 41 * s.d.natAbs ^ 2 * t.a.natAbs + s.a.natAbs * (41 * t.d.natAbs ^ 2) := by
        simp only [Int.natAbs_mul, Int.natAbs_pow]; ring
    _ ≤ 41 * s.d.natAbs ^ 2 * H + s.a.natAbs * H :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ hD)
    _ = (s.a.natAbs + 41 * s.d.natAbs ^ 2) * H := by ring

theorem nG_le41 {t : Tr800} (h : OnC41 t) (s : Tr800) :
    246 * (nG41 s t).natAbs ≤ (6 * (s.a.natAbs + 41 * s.d.natAbs ^ 2) ^ 2 +
      82 * s.b.natAbs * s.d.natAbs) * ht41 t ^ 2 := by
  have hbd := bd_le41 h
  obtain ⟨hA, hD⟩ := ht_ge41 t
  generalize ht41 t = H at hA hD hbd
  generalize hc : s.a.natAbs + 41 * s.d.natAbs ^ 2 = C
  unfold nG41
  have hX : (t.a * s.a - 1681 * t.d ^ 2 * s.d ^ 2).natAbs ≤ C * H := by
    calc (t.a * s.a - 1681 * t.d ^ 2 * s.d ^ 2).natAbs
        ≤ (t.a * s.a).natAbs + (1681 * t.d ^ 2 * s.d ^ 2).natAbs := Int.natAbs_sub_le _ _
      _ = t.a.natAbs * s.a.natAbs + 41 * (41 * t.d.natAbs ^ 2) * s.d.natAbs ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]; ring
      _ ≤ H * s.a.natAbs + 41 * H * s.d.natAbs ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hA)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD))
      _ = C * H := by rw [← hc]; ring
  have hY : 41 * (t.a * s.d ^ 2 + s.a * t.d ^ 2).natAbs ≤ C * H := by
    calc 41 * (t.a * s.d ^ 2 + s.a * t.d ^ 2).natAbs
        ≤ 41 * ((t.a * s.d ^ 2).natAbs + (s.a * t.d ^ 2).natAbs) :=
          Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)
      _ = 41 * s.d.natAbs ^ 2 * t.a.natAbs + s.a.natAbs * (41 * t.d.natAbs ^ 2) := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]; ring
      _ ≤ 41 * s.d.natAbs ^ 2 * H + s.a.natAbs * H :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ hD)
      _ = C * H := by rw [← hc]; ring
  rw [show 2 * t.b * s.b * t.d * s.d = (2 * s.b * s.d) * (t.b * t.d) by ring]
  have hXY := Nat.mul_le_mul hX hY
  have hB := Nat.mul_le_mul_left (82 * s.b.natAbs * s.d.natAbs) hbd
  generalize (t.a * s.a - 1681 * t.d ^ 2 * s.d ^ 2) = X at hXY ⊢
  generalize (t.a * s.d ^ 2 + s.a * t.d ^ 2) = Y at hXY ⊢
  calc 246 * (X * Y - 2 * s.b * s.d * (t.b * t.d)).natAbs
      ≤ 246 * ((X * Y).natAbs + (2 * s.b * s.d * (t.b * t.d)).natAbs) :=
        Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)
    _ = 6 * (X.natAbs * (41 * Y.natAbs)) +
          82 * s.b.natAbs * s.d.natAbs * (6 * (t.b * t.d).natAbs) := by
        simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]; ring
    _ ≤ 6 * (C * H * (C * H)) + 82 * s.b.natAbs * s.d.natAbs * H ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left 6 hXY) hB
    _ = (6 * C ^ 2 + 82 * s.b.natAbs * s.d.natAbs) * H ^ 2 := by ring

/-- **The height of `R + S`.** -/
theorem ht_add41 {t t2 s : Tr800} (h : Red41 t) (h2 : Red41 t2) (e : XE800 t2 (addG41 s t))
    (hE : eG41 s t ≠ 0) {K : ℕ}
    (hK1 : 6 * (s.a.natAbs + 41 * s.d.natAbs ^ 2) ^ 2 + 82 * s.b.natAbs * s.d.natAbs ≤ 246 * K)
    (hK2 : (s.a.natAbs + 41 * s.d.natAbs ^ 2) ^ 2 ≤ 41 * K) :
    ht41 t2 ≤ K * ht41 t ^ 2 := by
  have hM := sq_pos800 hE
  obtain ⟨h1, h2'⟩ := red_le41 h2 hM e
  have hN := nG_le41 h.1 s
  have hE' := eG_le41 s t
  simp only [addG41] at h1 h2'
  rw [Int.natAbs_pow] at h2'
  generalize ht41 t = H at hN hE'
  apply Nat.max_le.mpr
  constructor
  · have := Nat.le_trans hN (Nat.mul_le_mul_right (H ^ 2) hK1)
    have h3 : 246 * t2.a.natAbs ≤ 246 * (K * H ^ 2) := by
      calc 246 * t2.a.natAbs ≤ 246 * (nG41 s t).natAbs := Nat.mul_le_mul_left _ h1
        _ ≤ 246 * K * H ^ 2 := this
        _ = 246 * (K * H ^ 2) := by ring
    omega
  · have hsq : (41 * (eG41 s t).natAbs) ^ 2 ≤ ((s.a.natAbs + 41 * s.d.natAbs ^ 2) * H) ^ 2 :=
      Nat.pow_le_pow_left hE' 2
    have h3 : 41 * (41 * t2.d.natAbs ^ 2) ≤ 41 * (K * H ^ 2) := by
      calc 41 * (41 * t2.d.natAbs ^ 2) ≤ 41 * 41 * (eG41 s t).natAbs ^ 2 := by
            have := Nat.mul_le_mul_left (41 * 41) h2'; rw [← Nat.mul_assoc]; exact this
        _ = (41 * (eG41 s t).natAbs) ^ 2 := by ring
        _ ≤ ((s.a.natAbs + 41 * s.d.natAbs ^ 2) * H) ^ 2 := hsq
        _ = (s.a.natAbs + 41 * s.d.natAbs ^ 2) ^ 2 * H ^ 2 := by ring
        _ ≤ 41 * K * H ^ 2 := Nat.mul_le_mul_right _ hK2
        _ = 41 * (K * H ^ 2) := by ring
    omega

/-- The height of a point with the same `x` as `R`. -/
theorem ht_xe_self41 {t t2 : Tr800} (h : Red41 t) (h2 : Red41 t2) (e : XE800 t2 t) :
    ht41 t2 ≤ ht41 t := by
  obtain ⟨h1, h2'⟩ := red_le41 h2 (sq_pos800 h.1.2) e
  obtain ⟨hA, hD⟩ := ht_ge41 t
  rw [Int.natAbs_pow] at h2'
  exact Nat.max_le.mpr ⟨Nat.le_trans h1 hA, Nat.le_trans (Nat.mul_le_mul_left 41 h2') hD⟩

/-! ## The doubling lower bound -/

theorem cop_F41 {a d : ℤ} (hc : Cop800 a d) (h41 : ¬ (41 : ℤ) ∣ a) :
    Cop800 (a ^ 2 + 1681 * d ^ 4) a ∧ Cop800 (a ^ 2 + 1681 * d ^ 4) d := by
  have h25 : Cop800 a 1681 :=
    cop_of_eq800 (cop_pow800 (cop_symm800 (cop41 h41)) 2) (by ring)
  constructor
  · exact cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_mul800 h25 (cop_pow800 hc 4)) a)
      (by ring))
  · exact cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_pow800 (cop_symm800 hc) 2)
      (1681 * d ^ 3)) (by ring))

theorem F_par41 {a d F : ℤ} (hcop : Cop800 a d) (hF : a ^ 2 + 1681 * d ^ 4 = F)
    (hp : F % 2 = 0) : F % 8 = 2 := by
  have e4 : d ^ 4 = (d ^ 2) ^ 2 := by ring
  rw [e4] at hF
  rcases par800 a with ha | ha <;> rcases par800 d with hd | hd
  · exact absurd (not_both_even800 hcop ha hd) id
  · have h1 := even_sq800 ha
    have h3 := odd_sq800 (m := d ^ 2) (by have := odd_sq800 hd; omega)
    generalize (d ^ 2) ^ 2 = B at h3 hF
    generalize a ^ 2 = A at h1 hF
    omega
  · have h1 := odd_sq800 ha
    have h3 := even_sq800 (m := d ^ 2) (by have := even_sq800 hd; omega)
    generalize (d ^ 2) ^ 2 = B at h3 hF
    generalize a ^ 2 = A at h1 hF
    omega
  · have h1 := odd_sq800 ha
    have h3 := odd_sq800 (m := d ^ 2) (by have := odd_sq800 hd; omega)
    generalize (d ^ 2) ^ 2 = B at h3 hF
    generalize a ^ 2 = A at h1 hF
    omega

/-- **The height of `2R`**: `H⁴ ≤ 4 ht(2R)` and `41 ∤ a(2R)`, for `41 ∤ a`. -/
theorem dbl_low41 {t t2 : Tr800} (h : Red41 t) (hb : t.b ≠ 0) (h41 : ¬ (41 : ℤ) ∣ t.a)
    (h2 : Red41 t2) (e : XE800 t2 (dbl41 t)) :
    ht41 t ^ 4 ≤ 4 * ht41 t2 ∧ ¬ (41 : ℤ) ∣ t2.a := by
  obtain ⟨hA2, -⟩ := ht_ge41 t2
  have hHdef : ht41 t = max t.a.natAbs (41 * t.d.natAbs ^ 2) := rfl
  generalize ht41 t = H at hHdef
  generalize ht41 t2 = H2 at hA2
  obtain ⟨a, b, d⟩ := t
  obtain ⟨⟨hc, hd⟩, -, hcop⟩ := h
  simp only at hb h41 hc hd hcop hHdef
  unfold XE800 at e
  simp only [dbl41] at e
  obtain ⟨hFa, hFd⟩ := cop_F41 hcop h41
  generalize hF : a ^ 2 + 1681 * d ^ 4 = F at hFa hFd e
  have hG : (2 * b * d) ^ 2 = 4 * (a * d ^ 2 * (a ^ 2 - 1681 * d ^ 4)) := by
    rw [mul_pow, mul_pow, hc]; ring
  rw [hG] at e
  have hd2 : t2.d ≠ 0 := h2.1.2
  have hdiv : F ^ 2 ∣ 4 * t2.a := by
    rcases par800 F with hp | hp
    · have h8 := F_par41 hcop hF hp
      obtain ⟨F1, rfl⟩ : (2 : ℤ) ∣ F := Int.dvd_of_emod_eq_zero hp
      have hF1 : F1 % 2 = 1 := by omega
      have c1 : Cop800 F1 a := cop_of_dvd800 hFa ⟨2, by ring⟩
      have c2 : Cop800 F1 d := cop_of_dvd800 hFd ⟨2, by ring⟩
      have c3 : Cop800 F1 (a ^ 2 - 1681 * d ^ 4) := by
        have := cop_add_mul800 (cop_mul800 (cop_symm800 (cop2800 hF1)) (cop_pow800 c1 2)) (-2)
        exact cop_of_eq800 this (by linear_combination hF)
      have cG : Cop800 (F1 ^ 2) (a * d ^ 2 * (a ^ 2 - 1681 * d ^ 4)) :=
        cop_symm800 (cop_pow800 (cop_symm800 (cop_mul800 (cop_mul800 c1 (cop_pow800 c2 2)) c3)) 2)
      obtain ⟨k, hk⟩ := cop_dvd800 (z := t2.a) cG ⟨t2.d ^ 2, by
        apply Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0); linear_combination e⟩
      exact ⟨k, by rw [hk]; ring⟩
    · have c3 : Cop800 F (a ^ 2 - 1681 * d ^ 4) := by
        have := cop_add_mul800 (cop_mul800 (cop_symm800 (cop2800 hp)) (cop_pow800 hFa 2)) (-1)
        exact cop_of_eq800 this (by linear_combination hF)
      have cG : Cop800 (F ^ 2) (a * d ^ 2 * (a ^ 2 - 1681 * d ^ 4)) :=
        cop_symm800 (cop_pow800 (cop_symm800 (cop_mul800 (cop_mul800 hFa (cop_pow800 hFd 2)) c3)) 2)
      exact cop_dvd800 (z := 4 * t2.a) cG ⟨t2.d ^ 2, by linear_combination e⟩
  have hFpos : 0 < F := by
    rw [← hF]
    have := sq_pos800 (pow_ne_zero800 hd 2)
    have := sq_nonneg800 a
    have e4 : d ^ 4 = (d ^ 2) ^ 2 := by ring
    omega
  have ha2 : t2.a ≠ 0 := by
    intro h0
    rw [h0, Int.zero_mul] at e
    have := Int.mul_ne_zero (pow_ne_zero800 (Int.ne_of_gt hFpos) 2) (pow_ne_zero800 hd2 2)
    exact this e.symm
  constructor
  · have h4 : (F ^ 2).natAbs ≤ (4 * t2.a).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (Int.mul_ne_zero (by decide) ha2))
        (Int.natAbs_dvd_natAbs.mpr hdiv)
    rw [Int.natAbs_mul, Int.natAbs_pow] at h4
    have hHF : H ^ 2 ≤ F.natAbs := by
      have e1 : F = ((a.natAbs ^ 2 + (41 * d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) := by
        rw [← hF]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natAbs_sq,
          Nat.cast_ofNat]
        ring
      rw [e1, Int.natAbs_natCast]
      rcases Nat.le_total a.natAbs (41 * d.natAbs ^ 2) with hl | hl
      · have : H = 41 * d.natAbs ^ 2 := by omega
        rw [this]; omega
      · have : H = a.natAbs := by omega
        rw [this]; omega
    calc H ^ 4 = (H ^ 2) ^ 2 := by ring
      _ ≤ F.natAbs ^ 2 := Nat.pow_le_pow_left hHF 2
      _ ≤ 4 * t2.a.natAbs := h4
      _ ≤ 4 * H2 := Nat.mul_le_mul_left _ hA2
  · intro h5'
    have hd' : t2.a ∣ F ^ 2 := red_dvd41 h2 e
    have h5F : (41 : ℤ) ∣ F := dvd_sq41 (Int.dvd_trans h5' hd')
    apply h41
    apply dvd_sq41
    obtain ⟨c, hc'⟩ := h5F
    exact ⟨c - 41 * d ^ 4, by linear_combination hc' + hF⟩

/-! ## Small cases and the height drop -/

theorem d_one41 {a d : ℤ} (hc : Cop800 a d) (hda : d ∣ a) : d.natAbs = 1 := by
  obtain ⟨u, v, h⟩ := hc
  obtain ⟨k, rfl⟩ := hda
  have : d ∣ 1 := ⟨u * k + v, by linear_combination -h⟩
  exact Nat.dvd_one.mp (by have := Int.natAbs_dvd_natAbs.mpr this; exact this)

/-- **A reduced 2-torsion triple has height `41`.** -/
theorem b0_small41 {t : Tr800} (h : Red41 t) (hb : t.b = 0) : ht41 t ≤ 41 := by
  obtain ⟨⟨hc, -⟩, -, hcop⟩ := h
  rw [hb] at hc
  have e : t.a * ((t.a - 41 * t.d ^ 2) * (t.a + 41 * t.d ^ 2)) = 0 := by linear_combination -hc
  unfold ht41
  rcases Int.mul_eq_zero.mp e with h0 | h0
  · have := d_one41 hcop ⟨0, by rw [h0, Int.mul_zero]⟩
    rw [h0, this]; decide
  · have hcases : t.a = 41 * t.d ^ 2 ∨ t.a = -(41 * t.d ^ 2) := by
      rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (by linear_combination h0)
      · exact Or.inr (by linear_combination h0)
    have hd : t.d ∣ t.a := by
      rcases hcases with e' | e' <;> rw [e']
      · exact ⟨41 * t.d, by ring⟩
      · exact ⟨-(41 * t.d), by ring⟩
    have h1 := d_one41 hcop hd
    have ha : t.a.natAbs = 41 := by
      rcases hcases with e' | e' <;> rw [e'] <;>
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, h1] <;> rfl
    rw [ha, h1]; decide

/-- **The height drops.** -/
theorem drop41 {H H2 h : ℕ} (hH : 29541 ≤ H) (h1 : h ^ 4 ≤ 4 * H2)
    (h2 : H2 ≤ 218160180 * H ^ 2) : h < H := by
  rcases Nat.lt_or_ge h H with hl | hl
  · exact hl
  · exfalso
    have a1 : H ^ 4 ≤ h ^ 4 := Nat.pow_le_pow_left hl 4
    have a2 : H ^ 2 * H ^ 2 ≤ H ^ 2 * 872640720 := by
      have : H ^ 4 = H ^ 2 * H ^ 2 := by ring
      have : 4 * (218160180 * H ^ 2) = H ^ 2 * 872640720 := by ring
      have := Nat.mul_le_mul_left 4 h2
      omega
    have a3 : H ^ 2 ≤ 872640720 := Nat.le_of_mul_le_mul_left a2 (Nat.pow_pos (by omega : 0 < H))
    have a4 : 29541 ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hH 2
    omega

/-! ## The constants of the sixteen translates -/

/-- `6(|α| + 41δ²)² + 82|β||δ| ≤ 246 K` and `(|α| + 41δ²)² ≤ 41K` for `K = 218160180`. -/
def kOK41 (s : Tr800) : Bool :=
  decide (6 * (s.a.natAbs + 41 * s.d.natAbs ^ 2) ^ 2 + 82 * s.b.natAbs * s.d.natAbs ≤
      246 * 218160180) &&
    decide ((s.a.natAbs + 41 * s.d.natAbs ^ 2) ^ 2 ≤ 41 * 218160180)

theorem kOK_all41 : ∀ k, k < 4 → ∀ c, c < 4 → kOK41 (spPt41 k c) = true := by decide

/-- **The height of `R + (Tₖ + S_c)`.** -/
theorem ht_sp41 {t t2 : Tr800} (h : Red41 t) (h2 : Red41 t2) {k c : ℕ} (hk : k < 4) (hc : c < 4)
    (e : XE800 t2 (addG41 (spPt41 k c) t)) (hE : eG41 (spPt41 k c) t ≠ 0) :
    ht41 t2 ≤ 218160180 * ht41 t ^ 2 := by
  have hK := kOK_all41 k hk c hc
  simp only [kOK41, Bool.and_eq_true, decide_eq_true_eq] at hK
  exact ht_add41 h h2 e hE hK.1 hK.2

end TDLean.Millennium.BSD.CF41
