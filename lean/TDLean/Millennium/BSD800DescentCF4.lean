import TDLean.Millennium.BSD800DescentCF3

/-!
# `y² = x³ − 25x`: naive heights on integer triples, choice-free

For a reduced triple `R = (a, b, d)` with `H = ht800 R = max(|a|, d²)`:

* `bd_le800`: `|bd| ≤ 5H²` (`y d⁴` is the classical `c` with `c² = d² a (a² − 25d⁴)`);
* **`ht_xS800`**: if `R₂` is reduced with `x(R₂) = nG/eG² = x(R + S)` for `S = (α/δ², β/δ³)`, then
  `ht(R₂) ≤ K H²` for `K ≥ (|α| + 25δ²)(δ² + |α|) + 10|β||δ|, (δ² + |α|)²`;
* **`dbl_low800`**: if `5 ∤ a`, `b ≠ 0` and `R₂` is reduced with `x(R₂) = x(2R)`, then
  `H⁴ ≤ 4 ht(R₂)` and `5 ∤ a(R₂)` (`(a² + 25d⁴)²` divides `4 a(R₂)`);
* `b0_small800`: a reduced 2-torsion triple has height `≤ 5`;
* `eG_ne800`: `x(R) ≠ x(S)` once `ht(R) > 45` (for the small `S` used);
* `drop800`: `ht(R'')⁴ ≤ 4 · 6220 H²` and `H ≥ 158` force `ht(R'') < H`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF800

/-! ## `natAbs` helpers -/

theorem natAbs_sub_le800 {P Q B : ℕ} (hP : P ≤ B) (hQ : Q ≤ B) : ((P : ℤ) - Q).natAbs ≤ B := by
  apply Int.ofNat_le.mp
  rcases Int.natAbs_eq ((P : ℤ) - Q) with e | e <;> omega

theorem natAbs_sq_cast800 (x : ℤ) : x ^ 2 = ((x.natAbs ^ 2 : ℕ) : ℤ) := by
  rw [Int.natCast_pow, Int.natAbs_sq]

theorem natAbs_four_cast800 (x : ℤ) : x ^ 4 = (((x.natAbs ^ 2) ^ 2 : ℕ) : ℤ) := by
  rw [Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq]; ring

theorem le_of_sq_le800 {x y : ℕ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  rw [pow_two, pow_two] at h
  exact Nat.mul_self_le_mul_self_iff.mp h

/-! ## Upper bounds -/

/-- **`|bd| ≤ 5H²`.** -/
theorem bd_le800 {t : Tr800} (h : OnC800 t) : (t.b * t.d).natAbs ≤ 5 * ht800 t ^ 2 := by
  obtain ⟨hA, hD⟩ := ht_ge800 t
  generalize ht800 t = H at hA hD
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hb, -⟩ := h
  simp only at hA hD hb ⊢
  have hsq : (b * d) ^ 2 = d ^ 2 * a * (a ^ 2 - 25 * d ^ 4) := by rw [mul_pow, hb]; ring
  have hM : (a ^ 2 - 25 * d ^ 4).natAbs ≤ 25 * H ^ 2 := by
    rw [natAbs_sq_cast800 a, natAbs_four_cast800 d,
      show (25 : ℤ) * (((d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) = ((25 * (d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) by
        rw [Int.natCast_mul]; rfl]
    have h1 : a.natAbs ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hA 2
    have h2 : (d.natAbs ^ 2) ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hD 2
    exact natAbs_sub_le800 (by omega) (by omega)
  have key : (b * d).natAbs ^ 2 ≤ (5 * H ^ 2) ^ 2 := by
    rw [← Int.natAbs_pow, hsq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    calc d.natAbs ^ 2 * a.natAbs * (a ^ 2 - 25 * d ^ 4).natAbs ≤ H * H * (25 * H ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hD hA) hM
      _ = (5 * H ^ 2) ^ 2 := by ring
  exact le_of_sq_le800 key

theorem eG_le800 (t : Tr800) (α δ : ℤ) :
    (eG800 α δ t).natAbs ≤ (δ.natAbs ^ 2 + α.natAbs) * ht800 t := by
  obtain ⟨hA, hD⟩ := ht_ge800 t
  generalize ht800 t = H at hA hD
  unfold eG800
  calc (t.a * δ ^ 2 - α * t.d ^ 2).natAbs ≤ (t.a * δ ^ 2).natAbs + (α * t.d ^ 2).natAbs :=
        Int.natAbs_sub_le _ _
    _ = t.a.natAbs * δ.natAbs ^ 2 + α.natAbs * t.d.natAbs ^ 2 := by
        simp only [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ H * δ.natAbs ^ 2 + α.natAbs * H :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_left _ hD)
    _ = (δ.natAbs ^ 2 + α.natAbs) * H := by ring

theorem nG_le800 {t : Tr800} (h : OnC800 t) (α β δ : ℤ) :
    (nG800 α β δ t).natAbs ≤ ((α.natAbs + 25 * δ.natAbs ^ 2) * (δ.natAbs ^ 2 + α.natAbs) +
      10 * β.natAbs * δ.natAbs) * ht800 t ^ 2 := by
  have hbd := bd_le800 h
  obtain ⟨hA, hD⟩ := ht_ge800 t
  generalize ht800 t = H at hA hD hbd
  unfold nG800
  have hX : (t.a * α - 25 * t.d ^ 2 * δ ^ 2).natAbs ≤ (α.natAbs + 25 * δ.natAbs ^ 2) * H := by
    calc (t.a * α - 25 * t.d ^ 2 * δ ^ 2).natAbs ≤ (t.a * α).natAbs + (25 * t.d ^ 2 * δ ^ 2).natAbs :=
          Int.natAbs_sub_le _ _
      _ = t.a.natAbs * α.natAbs + 25 * t.d.natAbs ^ 2 * δ.natAbs ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]; rfl
      _ ≤ H * α.natAbs + 25 * H * δ.natAbs ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hA)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD))
      _ = (α.natAbs + 25 * δ.natAbs ^ 2) * H := by ring
  have hY : (t.a * δ ^ 2 + α * t.d ^ 2).natAbs ≤ (δ.natAbs ^ 2 + α.natAbs) * H := by
    calc (t.a * δ ^ 2 + α * t.d ^ 2).natAbs ≤ (t.a * δ ^ 2).natAbs + (α * t.d ^ 2).natAbs :=
          Int.natAbs_add_le _ _
      _ = t.a.natAbs * δ.natAbs ^ 2 + α.natAbs * t.d.natAbs ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ H * δ.natAbs ^ 2 + α.natAbs * H :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_left _ hD)
      _ = (δ.natAbs ^ 2 + α.natAbs) * H := by ring
  rw [show 2 * t.b * β * t.d * δ = (2 * β * δ) * (t.b * t.d) by ring]
  calc ((t.a * α - 25 * t.d ^ 2 * δ ^ 2) * (t.a * δ ^ 2 + α * t.d ^ 2) -
        2 * β * δ * (t.b * t.d)).natAbs
      ≤ ((t.a * α - 25 * t.d ^ 2 * δ ^ 2) * (t.a * δ ^ 2 + α * t.d ^ 2)).natAbs +
          (2 * β * δ * (t.b * t.d)).natAbs := Int.natAbs_sub_le _ _
    _ = (t.a * α - 25 * t.d ^ 2 * δ ^ 2).natAbs * (t.a * δ ^ 2 + α * t.d ^ 2).natAbs +
          2 * β.natAbs * δ.natAbs * (t.b * t.d).natAbs := by
        simp only [Int.natAbs_mul]; rfl
    _ ≤ (α.natAbs + 25 * δ.natAbs ^ 2) * H * ((δ.natAbs ^ 2 + α.natAbs) * H) +
          2 * β.natAbs * δ.natAbs * (5 * H ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul hX hY) (Nat.mul_le_mul_left _ hbd)
    _ = _ := by ring

/-- **The height of `R + S`.** -/
theorem ht_xS800 {t t2 s : Tr800} (h : Red800 t) (h2 : Red800 t2) (e : XE800 t2 (xS800 s t))
    (hE : eG800 s.a s.d t ≠ 0) {K : ℕ}
    (hK1 : (s.a.natAbs + 25 * s.d.natAbs ^ 2) * (s.d.natAbs ^ 2 + s.a.natAbs) +
      10 * s.b.natAbs * s.d.natAbs ≤ K) (hK2 : (s.d.natAbs ^ 2 + s.a.natAbs) ^ 2 ≤ K) :
    ht800 t2 ≤ K * ht800 t ^ 2 := by
  have hM := sq_pos800 hE
  obtain ⟨h1, h2'⟩ := red_le800 h2 hM e
  have hN := nG_le800 h.1 s.a s.b s.d
  have hE' := eG_le800 t s.a s.d
  simp only [xS800] at h1 h2'
  apply Nat.max_le.mpr
  constructor
  · exact Nat.le_trans h1 (Nat.le_trans hN (Nat.mul_le_mul_right _ hK1))
  · rw [Int.natAbs_pow] at h2'
    refine Nat.le_trans h2' (Nat.le_trans (Nat.pow_le_pow_left hE' 2) ?_)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hK2

/-- The height of a point with the same `x` as `R`. -/
theorem ht_xe_self800 {t t2 : Tr800} (h : Red800 t) (h2 : Red800 t2) (e : XE800 t2 t) :
    ht800 t2 ≤ ht800 t := by
  obtain ⟨h1, h2'⟩ := red_le800 h2 (sq_pos800 h.1.2) e
  obtain ⟨hA, hD⟩ := ht_ge800 t
  rw [Int.natAbs_pow] at h2'
  exact Nat.max_le.mpr ⟨Nat.le_trans h1 hA, Nat.le_trans h2' hD⟩

/-! ## The doubling lower bound -/

theorem cop_F800 {a d : ℤ} (hc : Cop800 a d) (h5 : ¬ (5 : ℤ) ∣ a) :
    Cop800 (a ^ 2 + 25 * d ^ 4) a ∧ Cop800 (a ^ 2 + 25 * d ^ 4) d := by
  have h25 : Cop800 a 25 := cop_of_eq800 (cop_pow800 (cop_symm800 (cop5800 h5)) 2) (by ring)
  constructor
  · exact cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_mul800 h25 (cop_pow800 hc 4)) a) (by ring))
  · exact cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_pow800 (cop_symm800 hc) 2) (25 * d ^ 3))
      (by ring))

theorem F_par800 {a d F : ℤ} (hcop : Cop800 a d) (hF : a ^ 2 + 25 * d ^ 4 = F) (hp : F % 2 = 0) :
    F % 8 = 2 := by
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

/-- **The height of `2R`**: `H⁴ ≤ 4 ht(2R)` and `5 ∤ a(2R)`, for `5 ∤ a`. -/
theorem dbl_low800 {t t2 : Tr800} (h : Red800 t) (hb : t.b ≠ 0) (h5 : ¬ (5 : ℤ) ∣ t.a)
    (h2 : Red800 t2) (e : XE800 t2 (dbl800 t)) :
    ht800 t ^ 4 ≤ 4 * ht800 t2 ∧ ¬ (5 : ℤ) ∣ t2.a := by
  obtain ⟨hA, hD⟩ := ht_ge800 t
  obtain ⟨hA2, -⟩ := ht_ge800 t2
  have hHdef : ht800 t = max t.a.natAbs (t.d.natAbs ^ 2) := rfl
  generalize ht800 t = H at hA hD hHdef
  generalize ht800 t2 = H2 at hA2
  obtain ⟨a, b, d⟩ := t
  obtain ⟨⟨hc, hd⟩, -, hcop⟩ := h
  simp only at hA hD hb h5 hc hd hcop hHdef
  unfold XE800 at e
  simp only [dbl800] at e
  obtain ⟨hFa, hFd⟩ := cop_F800 hcop h5
  generalize hF : a ^ 2 + 25 * d ^ 4 = F at hFa hFd e
  have hG : (2 * b * d) ^ 2 = 4 * (a * d ^ 2 * (a ^ 2 - 25 * d ^ 4)) := by rw [mul_pow, mul_pow, hc]; ring
  rw [hG] at e
  have hd2 : t2.d ≠ 0 := h2.1.2
  -- `F² ∣ 4 a₂`
  have hdiv : F ^ 2 ∣ 4 * t2.a := by
    rcases par800 F with hp | hp
    · -- `F = 2F₁`, `F₁` odd
      have h8 := F_par800 hcop hF hp
      obtain ⟨F1, rfl⟩ : (2 : ℤ) ∣ F := Int.dvd_of_emod_eq_zero hp
      have hF1 : F1 % 2 = 1 := by omega
      have c1 : Cop800 F1 a := cop_of_dvd800 hFa ⟨2, by ring⟩
      have c2 : Cop800 F1 d := cop_of_dvd800 hFd ⟨2, by ring⟩
      have c3 : Cop800 F1 (a ^ 2 - 25 * d ^ 4) := by
        have := cop_add_mul800 (cop_mul800 (cop_symm800 (cop2800 hF1)) (cop_pow800 c1 2)) (-2)
        exact cop_of_eq800 this (by linear_combination hF)
      have cG : Cop800 (F1 ^ 2) (a * d ^ 2 * (a ^ 2 - 25 * d ^ 4)) :=
        cop_symm800 (cop_pow800 (cop_symm800 (cop_mul800 (cop_mul800 c1 (cop_pow800 c2 2)) c3)) 2)
      obtain ⟨k, hk⟩ := cop_dvd800 (z := t2.a) cG ⟨t2.d ^ 2, by
        apply Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0); linear_combination e⟩
      exact ⟨k, by rw [hk]; ring⟩
    · have c3 : Cop800 F (a ^ 2 - 25 * d ^ 4) := by
        have := cop_add_mul800 (cop_mul800 (cop_symm800 (cop2800 hp)) (cop_pow800 hFa 2)) (-1)
        exact cop_of_eq800 this (by linear_combination hF)
      have cG : Cop800 (F ^ 2) (a * d ^ 2 * (a ^ 2 - 25 * d ^ 4)) :=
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
  · -- `H⁴ ≤ F² ≤ 4|a₂|`
    have h4 : (F ^ 2).natAbs ≤ (4 * t2.a).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (Int.mul_ne_zero (by decide) ha2))
        (Int.natAbs_dvd_natAbs.mpr hdiv)
    rw [Int.natAbs_mul, Int.natAbs_pow] at h4
    have hHF : H ^ 2 ≤ F.natAbs := by
      have e1 : F = ((a.natAbs ^ 2 + 25 * (d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) := by
        rw [← hF]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natAbs_sq, Nat.cast_ofNat]
        ring
      rw [e1, Int.natAbs_natCast]
      rcases Nat.le_total a.natAbs (d.natAbs ^ 2) with hl | hl
      · have : H = d.natAbs ^ 2 := by omega
        rw [this]; omega
      · have : H = a.natAbs := by omega
        rw [this]; omega
    calc H ^ 4 = (H ^ 2) ^ 2 := by ring
      _ ≤ F.natAbs ^ 2 := Nat.pow_le_pow_left hHF 2
      _ ≤ 4 * t2.a.natAbs := h4
      _ ≤ 4 * H2 := Nat.mul_le_mul_left _ hA2
  · intro h5'
    have hd : t2.a ∣ F ^ 2 := red_dvd800 h2 e
    have h5F : (5 : ℤ) ∣ F := five_dvd_sq800 (Int.dvd_trans h5' hd)
    apply h5
    apply five_dvd_sq800
    obtain ⟨c, hc'⟩ := h5F
    exact ⟨c - 5 * d ^ 4, by linear_combination hc' + hF⟩

/-! ## Small cases and the height drop -/

theorem d_one800 {a d : ℤ} (hc : Cop800 a d) (hda : d ∣ a) : d.natAbs = 1 := by
  obtain ⟨u, v, h⟩ := hc
  obtain ⟨k, rfl⟩ := hda
  have : d ∣ 1 := ⟨u * k + v, by linear_combination -h⟩
  exact Nat.dvd_one.mp (by have := Int.natAbs_dvd_natAbs.mpr this; exact this)

/-- **A reduced 2-torsion triple has height `≤ 5`.** -/
theorem b0_small800 {t : Tr800} (h : Red800 t) (hb : t.b = 0) : ht800 t ≤ 5 := by
  obtain ⟨⟨hc, -⟩, -, hcop⟩ := h
  rw [hb] at hc
  have e : t.a * ((t.a - 5 * t.d ^ 2) * (t.a + 5 * t.d ^ 2)) = 0 := by linear_combination -hc
  unfold ht800
  rcases Int.mul_eq_zero.mp e with h0 | h0
  · have := d_one800 hcop ⟨0, by rw [h0, Int.mul_zero]⟩
    rw [h0, this]; decide
  · have hcases : t.a = 5 * t.d ^ 2 ∨ t.a = -(5 * t.d ^ 2) := by
      rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (by linear_combination h0)
      · exact Or.inr (by linear_combination h0)
    have hd : t.d ∣ t.a := by
      rcases hcases with e' | e' <;> rw [e']
      · exact ⟨5 * t.d, by ring⟩
      · exact ⟨-(5 * t.d), by ring⟩
    have h1 := d_one800 hcop hd
    have ha : t.a.natAbs = 5 := by
      rcases hcases with e' | e' <;> rw [e'] <;>
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, h1] <;> rfl
    rw [ha, h1]; decide

/-- `x(R) ≠ x(S)` for `ht(R) > 45` and the small `S`. -/
theorem eG_ne800 {t : Tr800} (h : Red800 t) (hH : 45 < ht800 t) {α δ : ℤ} (hδ : δ ≠ 0)
    (hα : α.natAbs ≤ 45) (hδ9 : δ.natAbs ^ 2 ≤ 45) : eG800 α δ t ≠ 0 := by
  intro h0
  have e : t.a * δ ^ 2 = α * t.d ^ 2 := by unfold eG800 at h0; linear_combination h0
  obtain ⟨h1, h2⟩ := red_le800 h (sq_pos800 hδ) e
  rw [Int.natAbs_pow] at h2
  unfold ht800 at hH
  omega

/-- **The height drops.** -/
theorem drop800 {H H2 h : ℕ} (hH : 158 ≤ H) (h1 : h ^ 4 ≤ 4 * H2) (h2 : H2 ≤ 6220 * H ^ 2) :
    h < H := by
  rcases Nat.lt_or_ge h H with hl | hl
  · exact hl
  · exfalso
    have a1 : H ^ 4 ≤ h ^ 4 := Nat.pow_le_pow_left hl 4
    have a2 : H ^ 2 * H ^ 2 ≤ H ^ 2 * 24880 := by
      have : H ^ 4 = H ^ 2 * H ^ 2 := by ring
      have : 4 * (6220 * H ^ 2) = H ^ 2 * 24880 := by ring
      have := Nat.mul_le_mul_left 4 h2
      omega
    have a3 : H ^ 2 ≤ 24880 := Nat.le_of_mul_le_mul_left a2 (Nat.pow_pos (by omega : 0 < H))
    have a4 : 158 ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hH 2
    omega

end TDLean.Millennium.BSD.CF800
