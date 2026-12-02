import TDLean.Millennium.BSDp5Desc2
import TDLean.Millennium.BSD800DescentCF4

/-!
# `E_p : y² = x³ − p²x`: naive heights of sums and doubles, choice-free

For triples `R = (a, b, d)` on `E_p` (`p` an odd prime) with naive height `H = ht800 R = max(|a|, d²)`:

* `xSP p s t`: the `x`-coordinate `nG/eG²` of `R + S`, `S = (α/δ², β/δ³)`
  (`nGP p α β δ t = (aα − p²d²δ²)(aδ² + αd²) − 2bβdδ`, `eG = aδ² − αd²`); `xDP p t`: the
  `x`-coordinate `(a² + p²d⁴)²/(2bd)²` of `2R`;
* `bd_leP`: `|bd| ≤ pH²`;
* **`ht_xSP`**: if `R₂` is reduced with `x(R₂) = x(R + S)` then `ht(R₂) ≤ K H²` for
  `K ≥ (|α| + p²δ²)(δ² + |α|) + 2p|β||δ|, (δ² + |α|)²`;
* **`dbl_lowP`**: if `p ∤ a`, `b ≠ 0` and `R₂` is reduced with `x(R₂) = x(2R)`, then `H⁴ ≤ 4 ht(R₂)`
  and `p ∤ a(R₂)`;
* **`tstarP`**: if `p ∣ a` (`b ≠ 0`), some 2-torsion translate `R + Tₖ` (`k ∈ {1, 2, 3}`,
  `T₁ = (0, 0)`, `T₂ = (p, 0)`, `T₃ = (−p, 0)`) has `p ∤ a` in reduced form;
* `dropP`: `h⁴ ≤ 4H₂`, `H₂ ≤ KH²`, `4K < H²` force `h < H`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CFp5

open TDLean.Factor.EuclidLoop (IsPrime)
open CF800 (Tr800 Cop800 Eqv800 XE800 ht800 eG800 cop_symm800 cop_dvd800 cop_mul800 cop_pow800
  cop_add_mul800 cop_left_mul800 cop_right_mul800 cop_of_dvd800 cop_neg800 cop_of_eq800
  pow_ne_zero800 sq_pos800 sq_nonneg800 par800 odd_sq800 even_sq800 not_both_even800 cop2800
  natAbs_sub_le800 natAbs_sq_cast800 natAbs_four_cast800 le_of_sq_le800 ht_ge800 eG_le800)

/-- Numerator of `x(R + S)` on `E_p`, `S = (α/δ², β/δ³)`. -/
def nGP (p : ℕ) (α β δ : ℤ) (t : Tr800) : ℤ :=
  (t.a * α - (p : ℤ) ^ 2 * t.d ^ 2 * δ ^ 2) * (t.a * δ ^ 2 + α * t.d ^ 2) - 2 * t.b * β * t.d * δ

/-- `x(R + S) = nG/eG²` (only the `x`-coordinate). -/
def xSP (p : ℕ) (s t : Tr800) : Tr800 := ⟨nGP p s.a s.b s.d t, 0, eG800 s.a s.d t⟩

/-- `x(2R) = (a² + p²d⁴)²/(2bd)²` (only the `x`-coordinate). -/
def xDP (p : ℕ) (t : Tr800) : Tr800 := ⟨(t.a ^ 2 + (p : ℤ) ^ 2 * t.d ^ 4) ^ 2, 0, 2 * t.b * t.d⟩

/-- The 2-torsion points `T₁ = (0, 0)`, `T₂ = (p, 0)`, `T₃ = (−p, 0)` as triples. -/
def tPP (p : ℕ) : ℕ → Tr800
  | 2 => ⟨(p : ℤ), 0, 1⟩
  | 3 => ⟨-(p : ℤ), 0, 1⟩
  | _ => ⟨0, 0, 1⟩

/-! ## Upper bounds -/

/-- **`|bd| ≤ pH²`** (`p ≥ 1`). -/
theorem bd_leP {p : ℕ} (hp1 : 1 ≤ p) {t : Tr800} (h : OnCp p t) :
    (t.b * t.d).natAbs ≤ p * ht800 t ^ 2 := by
  obtain ⟨hA, hD⟩ := ht_ge800 t
  generalize ht800 t = H at hA hD
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hb, -⟩ := h
  simp only at hA hD hb ⊢
  have hsq : (b * d) ^ 2 = d ^ 2 * a * (a ^ 2 - (p : ℤ) ^ 2 * d ^ 4) := by rw [mul_pow, hb]; ring
  have hM : (a ^ 2 - (p : ℤ) ^ 2 * d ^ 4).natAbs ≤ p ^ 2 * H ^ 2 := by
    rw [natAbs_sq_cast800 a, natAbs_four_cast800 d,
      show ((p : ℤ)) ^ 2 * (((d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) = ((p ^ 2 * (d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) by
        rw [Int.natCast_mul (p ^ 2), Int.natCast_pow p]]
    have h1 : a.natAbs ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hA 2
    have h2 : (d.natAbs ^ 2) ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hD 2
    have h3 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp1
    have h4 : H ^ 2 ≤ p ^ 2 * H ^ 2 := Nat.le_mul_of_pos_left _ h3
    have h5 : p ^ 2 * (d.natAbs ^ 2) ^ 2 ≤ p ^ 2 * H ^ 2 := Nat.mul_le_mul_left _ h2
    exact natAbs_sub_le800 (Nat.le_trans h1 h4) h5
  have key : (b * d).natAbs ^ 2 ≤ (p * H ^ 2) ^ 2 := by
    rw [← Int.natAbs_pow, hsq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    calc d.natAbs ^ 2 * a.natAbs * (a ^ 2 - (p : ℤ) ^ 2 * d ^ 4).natAbs ≤ H * H * (p ^ 2 * H ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hD hA) hM
      _ = (p * H ^ 2) ^ 2 := by ring
  exact le_of_sq_le800 key

theorem nG_leP {p : ℕ} (hp1 : 1 ≤ p) {t : Tr800} (h : OnCp p t) (α β δ : ℤ) :
    (nGP p α β δ t).natAbs ≤ ((α.natAbs + p ^ 2 * δ.natAbs ^ 2) * (δ.natAbs ^ 2 + α.natAbs) +
      2 * p * β.natAbs * δ.natAbs) * ht800 t ^ 2 := by
  have hbd := bd_leP hp1 h
  obtain ⟨hA, hD⟩ := ht_ge800 t
  generalize ht800 t = H at hA hD hbd
  unfold nGP
  have hX : (t.a * α - (p : ℤ) ^ 2 * t.d ^ 2 * δ ^ 2).natAbs ≤
      (α.natAbs + p ^ 2 * δ.natAbs ^ 2) * H := by
    calc (t.a * α - (p : ℤ) ^ 2 * t.d ^ 2 * δ ^ 2).natAbs ≤
          (t.a * α).natAbs + ((p : ℤ) ^ 2 * t.d ^ 2 * δ ^ 2).natAbs := Int.natAbs_sub_le _ _
      _ = t.a.natAbs * α.natAbs + p ^ 2 * t.d.natAbs ^ 2 * δ.natAbs ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ H * α.natAbs + p ^ 2 * H * δ.natAbs ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hA)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD))
      _ = (α.natAbs + p ^ 2 * δ.natAbs ^ 2) * H := by ring
  have hY : (t.a * δ ^ 2 + α * t.d ^ 2).natAbs ≤ (δ.natAbs ^ 2 + α.natAbs) * H := by
    calc (t.a * δ ^ 2 + α * t.d ^ 2).natAbs ≤ (t.a * δ ^ 2).natAbs + (α * t.d ^ 2).natAbs :=
          Int.natAbs_add_le _ _
      _ = t.a.natAbs * δ.natAbs ^ 2 + α.natAbs * t.d.natAbs ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ H * δ.natAbs ^ 2 + α.natAbs * H :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_left _ hD)
      _ = (δ.natAbs ^ 2 + α.natAbs) * H := by ring
  rw [show 2 * t.b * β * t.d * δ = (2 * β * δ) * (t.b * t.d) by ring]
  calc ((t.a * α - (p : ℤ) ^ 2 * t.d ^ 2 * δ ^ 2) * (t.a * δ ^ 2 + α * t.d ^ 2) -
        2 * β * δ * (t.b * t.d)).natAbs
      ≤ ((t.a * α - (p : ℤ) ^ 2 * t.d ^ 2 * δ ^ 2) * (t.a * δ ^ 2 + α * t.d ^ 2)).natAbs +
          (2 * β * δ * (t.b * t.d)).natAbs := Int.natAbs_sub_le _ _
    _ = (t.a * α - (p : ℤ) ^ 2 * t.d ^ 2 * δ ^ 2).natAbs * (t.a * δ ^ 2 + α * t.d ^ 2).natAbs +
          2 * β.natAbs * δ.natAbs * (t.b * t.d).natAbs := by
        simp only [Int.natAbs_mul]; rfl
    _ ≤ (α.natAbs + p ^ 2 * δ.natAbs ^ 2) * H * ((δ.natAbs ^ 2 + α.natAbs) * H) +
          2 * β.natAbs * δ.natAbs * (p * H ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul hX hY) (Nat.mul_le_mul_left _ hbd)
    _ = _ := by ring

/-- **The height of `R + S`.** -/
theorem ht_xSP {p : ℕ} (hp1 : 1 ≤ p) {t t2 s : Tr800} (h : OnCp p t) (h2 : RedP p t2)
    (e : XE800 t2 (xSP p s t)) (hE : eG800 s.a s.d t ≠ 0) {K : ℕ}
    (hK1 : (s.a.natAbs + p ^ 2 * s.d.natAbs ^ 2) * (s.d.natAbs ^ 2 + s.a.natAbs) +
      2 * p * s.b.natAbs * s.d.natAbs ≤ K) (hK2 : (s.d.natAbs ^ 2 + s.a.natAbs) ^ 2 ≤ K) :
    ht800 t2 ≤ K * ht800 t ^ 2 := by
  have hM := sq_pos800 hE
  obtain ⟨h1, h2'⟩ := red_leP h2.2.2 h2.1.2 hM e
  have hN := nG_leP hp1 h s.a s.b s.d
  have hE' := eG_le800 t s.a s.d
  simp only [xSP] at h1 h2'
  apply Nat.max_le.mpr
  constructor
  · exact Nat.le_trans h1 (Nat.le_trans hN (Nat.mul_le_mul_right _ hK1))
  · rw [Int.natAbs_pow] at h2'
    refine Nat.le_trans h2' (Nat.le_trans (Nat.pow_le_pow_left hE' 2) ?_)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hK2

/-! ## The doubling lower bound -/

theorem cop_FP {P a d : ℤ} (hP : PrimeZ P) (hc : Cop800 a d) (h5 : ¬ P ∣ a) :
    Cop800 (a ^ 2 + P ^ 2 * d ^ 4) a ∧ Cop800 (a ^ 2 + P ^ 2 * d ^ 4) d := by
  have h25 : Cop800 a (P ^ 2) := cop_pow800 (cop_symm800 (hP.cop h5)) 2
  constructor
  · exact cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_mul800 h25 (cop_pow800 hc 4)) a)
      (by ring))
  · exact cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_pow800 (cop_symm800 hc) 2)
      (P ^ 2 * d ^ 3)) (by ring))

theorem odd_sq_mul {P M : ℤ} (hP : P % 2 = 1) : (P ^ 2 * M) % 8 = M % 8 := by
  rw [Int.mul_emod, odd_sq800 hP, Int.one_mul, Int.emod_emod_of_dvd _ (by decide)]

theorem F_parP {P a d F : ℤ} (hPo : P % 2 = 1) (hcop : Cop800 a d)
    (hF : a ^ 2 + P ^ 2 * d ^ 4 = F) (hp : F % 2 = 0) : F % 8 = 2 := by
  have e4 : d ^ 4 = (d ^ 2) ^ 2 := by ring
  rw [e4] at hF
  have hm := odd_sq_mul (M := (d ^ 2) ^ 2) hPo
  generalize P ^ 2 * (d ^ 2) ^ 2 = Q at hF hm
  rcases par800 a with ha | ha <;> rcases par800 d with hd | hd
  · exact absurd (not_both_even800 hcop ha hd) id
  · have h1 := even_sq800 ha
    have h3 := odd_sq800 (m := d ^ 2) (by have := odd_sq800 hd; omega)
    generalize (d ^ 2) ^ 2 = B at h3 hm
    generalize a ^ 2 = A at h1 hF
    omega
  · have h1 := odd_sq800 ha
    have h3 := even_sq800 (m := d ^ 2) (by have := even_sq800 hd; omega)
    generalize (d ^ 2) ^ 2 = B at h3 hm
    generalize a ^ 2 = A at h1 hF
    omega
  · have h1 := odd_sq800 ha
    have h3 := odd_sq800 (m := d ^ 2) (by have := odd_sq800 hd; omega)
    generalize (d ^ 2) ^ 2 = B at h3 hm
    generalize a ^ 2 = A at h1 hF
    omega

/-- **The height of `2R`**: `H⁴ ≤ 4 ht(2R)` and `p ∤ a(2R)`, for `p ∤ a`. -/
theorem dbl_lowP {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) {t t2 : Tr800} (h : RedP p t)
    (hb : t.b ≠ 0) (h5 : ¬ (p : ℤ) ∣ t.a) (h2 : RedP p t2) (e : XE800 t2 (xDP p t)) :
    ht800 t ^ 4 ≤ 4 * ht800 t2 ∧ ¬ (p : ℤ) ∣ t2.a := by
  have hP := primeZ hp
  have hPo : (p : ℤ) % 2 = 1 := by omega
  obtain ⟨hA, hD⟩ := ht_ge800 t
  obtain ⟨hA2, -⟩ := ht_ge800 t2
  have hHdef : ht800 t = max t.a.natAbs (t.d.natAbs ^ 2) := rfl
  generalize ht800 t = H at hA hD hHdef
  generalize ht800 t2 = H2 at hA2
  have hd2 : t2.d ≠ 0 := h2.1.2
  have hc2 := h2.2.2
  unfold XE800 at e
  simp only [xDP] at e
  unfold RedP OnCp at h
  generalize (p : ℤ) = P at hP hPo h5 e h ⊢
  obtain ⟨a, b, d⟩ := t
  obtain ⟨⟨hc, hd⟩, -, hcop⟩ := h
  simp only at hA hD hb h5 hc hd hcop hHdef e
  obtain ⟨hFa, hFd⟩ := cop_FP hP hcop h5
  generalize hF : a ^ 2 + P ^ 2 * d ^ 4 = F at hFa hFd e
  have hG : (2 * b * d) ^ 2 = 4 * (a * d ^ 2 * (a ^ 2 - P ^ 2 * d ^ 4)) := by
    rw [mul_pow, mul_pow, hc]; ring
  rw [hG] at e
  have hdiv : F ^ 2 ∣ 4 * t2.a := by
    rcases par800 F with hp | hp
    · have h8 := F_parP hPo hcop hF hp
      obtain ⟨F1, rfl⟩ : (2 : ℤ) ∣ F := Int.dvd_of_emod_eq_zero hp
      have hF1 : F1 % 2 = 1 := by omega
      have c1 : Cop800 F1 a := cop_of_dvd800 hFa ⟨2, by ring⟩
      have c2 : Cop800 F1 d := cop_of_dvd800 hFd ⟨2, by ring⟩
      have c3 : Cop800 F1 (a ^ 2 - P ^ 2 * d ^ 4) := by
        have := cop_add_mul800 (cop_mul800 (cop_symm800 (cop2800 hF1)) (cop_pow800 c1 2)) (-2)
        exact cop_of_eq800 this (by linear_combination hF)
      have cG : Cop800 (F1 ^ 2) (a * d ^ 2 * (a ^ 2 - P ^ 2 * d ^ 4)) :=
        cop_symm800 (cop_pow800 (cop_symm800 (cop_mul800 (cop_mul800 c1 (cop_pow800 c2 2)) c3)) 2)
      obtain ⟨k, hk⟩ := cop_dvd800 (z := t2.a) cG ⟨t2.d ^ 2, by
        apply Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0); linear_combination e⟩
      exact ⟨k, by rw [hk]; ring⟩
    · have c3 : Cop800 F (a ^ 2 - P ^ 2 * d ^ 4) := by
        have := cop_add_mul800 (cop_mul800 (cop_symm800 (cop2800 hp)) (cop_pow800 hFa 2)) (-1)
        exact cop_of_eq800 this (by linear_combination hF)
      have cG : Cop800 (F ^ 2) (a * d ^ 2 * (a ^ 2 - P ^ 2 * d ^ 4)) :=
        cop_symm800 (cop_pow800 (cop_symm800 (cop_mul800 (cop_mul800 hFa (cop_pow800 hFd 2)) c3)) 2)
      exact cop_dvd800 (z := 4 * t2.a) cG ⟨t2.d ^ 2, by linear_combination e⟩
  have hFpos : 0 < F := by
    rw [← hF]
    have h1 := sq_pos800 (pow_ne_zero800 hd 2)
    have h2 := sq_nonneg800 a
    have h3 : 0 < P ^ 2 := sq_pos800 hP.ne
    have h4 := Int.mul_pos h3 h1
    have e4 : d ^ 4 = (d ^ 2) ^ 2 := by ring
    rw [e4]; omega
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
      have hP1 : 1 ≤ P.natAbs ^ 2 := Nat.one_le_pow _ _ (Int.natAbs_pos.mpr hP.ne)
      have e1 : F = ((a.natAbs ^ 2 + P.natAbs ^ 2 * (d.natAbs ^ 2) ^ 2 : ℕ) : ℤ) := by
        rw [← hF]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natAbs_sq]
        ring
      rw [e1, Int.natAbs_natCast]
      have hq : (d.natAbs ^ 2) ^ 2 ≤ P.natAbs ^ 2 * (d.natAbs ^ 2) ^ 2 :=
        Nat.le_mul_of_pos_left _ hP1
      rcases Nat.le_total a.natAbs (d.natAbs ^ 2) with hl | hl
      · have : H = d.natAbs ^ 2 := by omega
        rw [this]
        have := Nat.zero_le (a.natAbs ^ 2)
        rw [pow_two (d.natAbs ^ 2)] at hq ⊢
        omega
      · have : H = a.natAbs := by omega
        rw [this]; omega
    calc H ^ 4 = (H ^ 2) ^ 2 := by ring
      _ ≤ F.natAbs ^ 2 := Nat.pow_le_pow_left hHF 2
      _ ≤ 4 * t2.a.natAbs := h4
      _ ≤ 4 * H2 := Nat.mul_le_mul_left _ hA2
  · intro h5'
    have hd : t2.a ∣ F ^ 2 := red_dvdP hc2 e
    have h5F : P ∣ F := hP.dsq (Int.dvd_trans h5' hd)
    apply h5
    apply hP.dsq
    obtain ⟨c, hc'⟩ := h5F
    exact ⟨c - P * d ^ 4, by linear_combination hc' + hF⟩

/-! ## Moving a half to `p ∤ a` -/

/-- **`T*`**: if `p ∣ a` (and `b ≠ 0`), the reduced form of some `R + Tₖ` has `p ∤ a`. -/
theorem tstarP {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) {R : Tr800} (h : RedP p R)
    (hb : R.b ≠ 0) (h5 : (p : ℤ) ∣ R.a) :
    ∃ k, (k = 1 ∨ k = 2 ∨ k = 3) ∧
      ∀ t, RedP p t → XE800 t (xSP p (tPP p k) R) → ¬ (p : ℤ) ∣ t.a := by
  have hP := primeZ hp
  obtain ⟨ha0, ha5, ha5'⟩ := a_neP h.1 hb
  obtain ⟨p1, hp1⟩ := h5
  have h5d := hP.not_d h.2.2 ⟨p1, hp1⟩
  have hPo : (p : ℤ) % 2 = 1 := by omega
  have h5d2 : ¬ (p : ℤ) ∣ 2 * R.d ^ 2 := by
    intro h'
    rcases hP.dm h' with h' | h'
    · obtain ⟨c, hc⟩ := h'
      have := hp.1
      have hc' : (2 : ℤ) = p * c := hc
      rcases Int.lt_or_le c 1 with hc1 | hc1
      · have : c ≤ 0 := by omega
        have := Int.mul_le_mul_of_nonneg_left this (by omega : (0 : ℤ) ≤ p)
        omega
      · have := Int.mul_le_mul_of_nonneg_left hc1 (by omega : (0 : ℤ) ≤ p)
        omega
    · exact h5d (hP.dsq h')
  have hP4 : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero800 hP.ne 4
  rcases fiveP hp h hp1 with h1 | h1 | h1
  · obtain ⟨p2, hp2⟩ := h1
    refine ⟨1, Or.inl rfl, fun t ht e h5t => ?_⟩
    have e1 := e
    unfold XE800 at e1
    simp only [xSP, nGP, eG800, tPP] at e1
    rw [hp1, hp2] at e1
    have hp20 : p2 ≠ 0 := by intro h0; apply ha0; rw [hp1, hp2, h0]; ring
    have e2 : t.a * p2 = (-(R.d ^ 2)) * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hP4 hp20)
      linear_combination e1
    have hd := red_dvdP ht.2.2 e2
    apply h5d; apply hP.dsq
    exact Int.dvd_neg.mp (Int.dvd_trans h5t hd)
  · obtain ⟨e1', he⟩ := h1
    have hp' : p1 = R.d ^ 2 + (p : ℤ) * e1' := by linear_combination he
    subst hp'
    refine ⟨2, Or.inr (Or.inl rfl), fun t ht e h5t => ?_⟩
    have e1 := e
    unfold XE800 at e1
    simp only [xSP, nGP, eG800, tPP] at e1
    rw [hp1] at e1
    have he0 : e1' ≠ 0 := by intro h0; apply ha5; rw [hp1, h0]; ring
    have e2 : t.a * e1' = (2 * R.d ^ 2 + (p : ℤ) * e1') * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hP4 he0)
      linear_combination e1
    have hd := red_dvdP ht.2.2 e2
    obtain ⟨c, hc⟩ := Int.dvd_trans h5t hd
    exact h5d2 ⟨c - e1', by linear_combination hc⟩
  · obtain ⟨e1', he⟩ := h1
    have hp' : p1 = (p : ℤ) * e1' - R.d ^ 2 := by linear_combination he
    subst hp'
    refine ⟨3, Or.inr (Or.inr rfl), fun t ht e h5t => ?_⟩
    have e1 := e
    unfold XE800 at e1
    simp only [xSP, nGP, eG800, tPP] at e1
    rw [hp1] at e1
    have he0 : e1' ≠ 0 := by intro h0; apply ha5'; rw [hp1, h0]; ring
    have e2 : t.a * e1' = (2 * R.d ^ 2 - (p : ℤ) * e1') * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hP4 he0)
      linear_combination e1
    have hd := red_dvdP ht.2.2 e2
    obtain ⟨c, hc⟩ := Int.dvd_trans h5t hd
    exact h5d2 ⟨c + e1', by linear_combination hc⟩

/-! ## The height drop -/

/-- **The height drops**: `h⁴ ≤ 4H₂`, `H₂ ≤ KH²` and `4K < H²` give `h < H`. -/
theorem dropP {H H2 h K : ℕ} (hH : 4 * K < H ^ 2) (h1 : h ^ 4 ≤ 4 * H2) (h2 : H2 ≤ K * H ^ 2) :
    h < H := by
  rcases Nat.lt_or_ge h H with hl | hl
  · exact hl
  · exfalso
    have a1 : H ^ 4 ≤ h ^ 4 := Nat.pow_le_pow_left hl 4
    have a2 : H ^ 2 * H ^ 2 ≤ H ^ 2 * (4 * K) := by
      have e1 : H ^ 4 = H ^ 2 * H ^ 2 := by ring
      have e2 : 4 * (K * H ^ 2) = H ^ 2 * (4 * K) := by ring
      have := Nat.mul_le_mul_left 4 h2
      omega
    have hH0 : 0 < H ^ 2 := by omega
    have a3 : H ^ 2 ≤ 4 * K := Nat.le_of_mul_le_mul_left a2 hH0
    omega

end TDLean.Millennium.BSD.CFp5

/-- info: 'TDLean.Millennium.BSD.CFp5.ht_xSP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.ht_xSP

/-- info: 'TDLean.Millennium.BSD.CFp5.dbl_lowP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.dbl_lowP

/-- info: 'TDLean.Millennium.BSD.CFp5.tstarP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.tstarP

/-- info: 'TDLean.Millennium.BSD.CFp5.dropP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.dropP
