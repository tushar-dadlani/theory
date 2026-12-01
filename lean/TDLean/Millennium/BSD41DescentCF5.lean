import TDLean.Millennium.BSD41DescentCF4

/-!
# `y² = x³ − 1681x`: every rational point descends to the small points, choice-free

* **`small41`**: a reduced triple of weighted height `≤ 29540` with `y ≠ 0` has
  `x ∈ {841, 1681/9, 1025/16, 18081/400, −9, −656/25, −64/25, −16400/441}` (the kernel
  enumeration of `BSD41Descent`);
* **`desc41`**: every reduced integer triple `R = (a, b, d)` (a rational point `(a/d², b/d³)` of
  `E : y² = x³ − 1681x` in lowest terms) carries a finite descent certificate `Desc41 R`: it is
  2-torsion, or one of the eight small points, or, after the 2-torsion translate
  `R₀ ≅ R + Tₖ` (`trT41 k`), `R₀` is twice a reduced point `R''` of smaller height with a
  certificate, or for one of `S₁ = P₂`, `S₂ = P₁ + T₁`, `S₃ = P₁ − P₂ + T₁` (`sPt41 c`) either
  `x(R₀) = x(S_c)`, or `R₀ + S_c` is 2-torsion, or `R₀ + S_c` (`addS41 c`) is twice a reduced
  point `R''` of smaller height with a certificate.

This is the integer content of `E(ℚ) = ℤP₁ ⊕ ℤP₂ ⊕ E[2]` (the upper bound `rank ≤ 2`); the group
law enters only through the explicit formulas. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF41

open CF800 (Tr800 Eqv800 sq_nonneg800 gcd_of_cop800)

/-- The eight small points `(a, d)`. -/
def SmallX41 (a d : ℤ) : Prop :=
  (a = 841 ∧ d = 1) ∨ (a = 1681 ∧ d = 3) ∨ (a = 1025 ∧ d = 4) ∨ (a = 18081 ∧ d = 20) ∨
    (a = -9 ∧ d = 1) ∨ (a = -656 ∧ d = 5) ∨ (a = -64 ∧ d = 5) ∨ (a = -16400 ∧ d = 21)

theorem natAbs_sq41 (n : ℤ) : (n ^ 2).natAbs = n.natAbs * n.natAbs := by
  rw [Int.natAbs_pow, pow_two]

/-- **Points of weighted height `≤ 29540`** with `y ≠ 0`. -/
theorem small41 {t : Tr800} (h : Red41 t) (hH : ht41 t ≤ 29540) (hb : t.b ≠ 0) :
    SmallX41 t.a t.d := by
  obtain ⟨ha0, ha5, ha5'⟩ := a_ne_of_b41 h.1 hb
  have hcls := uclass41 h ha0
  obtain ⟨⟨hc, -⟩, hd0, hcop⟩ := h
  have hg := gcd_of_cop800 hcop
  unfold ht41 at hH
  obtain ⟨a, b, d⟩ := t
  simp only at *
  have hA : a.natAbs ≤ 29540 := Nat.le_trans (Nat.le_max_left _ _) hH
  have hShape : Shape41 a.natAbs := by
    obtain ⟨n, hn | hn | hn | hn⟩ := hcls
    · have e : a.natAbs = n.natAbs * n.natAbs := by rw [hn, natAbs_sq41]
      refine ⟨n.natAbs, Or.inl ⟨e, ?_⟩⟩
      rcases Nat.lt_or_ge n.natAbs 172 with h' | h'
      · omega
      · exfalso; have := Nat.mul_le_mul h' h'; omega
    · have e : a.natAbs = n.natAbs * n.natAbs := by rw [hn, Int.natAbs_neg, natAbs_sq41]
      refine ⟨n.natAbs, Or.inl ⟨e, ?_⟩⟩
      rcases Nat.lt_or_ge n.natAbs 172 with h' | h'
      · omega
      · exfalso; have := Nat.mul_le_mul h' h'; omega
    · have e : a.natAbs = 41 * (n.natAbs * n.natAbs) := by
        rw [hn, Int.natAbs_mul, natAbs_sq41]; rfl
      refine ⟨n.natAbs, Or.inr ⟨e, ?_⟩⟩
      rcases Nat.lt_or_ge n.natAbs 27 with h' | h'
      · omega
      · exfalso; have := Nat.mul_le_mul h' h'; omega
    · have e : a.natAbs = 41 * (n.natAbs * n.natAbs) := by
        rw [hn, Int.natAbs_neg, Int.natAbs_mul, natAbs_sq41]; rfl
      refine ⟨n.natAbs, Or.inr ⟨e, ?_⟩⟩
      rcases Nat.lt_or_ge n.natAbs 27 with h' | h'
      · omega
      · exfalso; have := Nat.mul_le_mul h' h'; omega
  have hdd : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (Int.le_of_lt hd0)
  generalize d.natAbs = D at hdd hH hg
  subst hdd
  have hD1 : 1 ≤ D := by omega
  have hD26 : D ≤ 26 := by
    rcases Nat.lt_or_ge D 27 with h' | h'
    · omega
    · exfalso; have := Nat.pow_le_pow_left h' 2; omega
  have hbb : b ^ 2 = ((b.natAbs * b.natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_mul, ← pow_two, Int.natAbs_sq]
  have hD4 : (1681 : ℤ) * (D : ℤ) ^ 4 = ((41 * D ^ 2) * (41 * D ^ 2) : ℕ) := by
    push_cast; ring
  rcases Int.lt_or_gt_of_ne ha0 with hneg | hpos
  · have ha : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
    generalize a.natAbs = A at ha hA hg hShape
    have ha' : a = -(A : ℤ) := by omega
    subst ha'
    have hA0 : A ≠ 0 := by omega
    have hA1 : A * A ≠ 1681 * D ^ 4 := by
      intro e
      have e' : A * A = (41 * D ^ 2) * (41 * D ^ 2) := by rw [e]; ring
      have := Nat.mul_self_inj.mp e'
      apply ha5'
      rw [this]; push_cast; ring
    have hle : A * A ≤ 1681 * D ^ 4 := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
      have := sq_nonneg800 b
      rw [hc] at this
      rcases Int.lt_or_le (1681 * (D : ℤ) ^ 4) ((A : ℤ) * A) with h' | h'
      · exfalso
        have hA0' : (0 : ℤ) < A := by omega
        have := Int.mul_pos hA0' (by omega : (0 : ℤ) < (A : ℤ) * A - 1681 * (D : ℤ) ^ 4)
        have e : (-(A : ℤ)) ^ 3 - 1681 * -(A : ℤ) * (D : ℤ) ^ 4 =
            -((A : ℤ) * ((A : ℤ) * A - 1681 * (D : ℤ) ^ 4)) := by ring
        omega
      · exact h'
    have hk : A * (1681 * D ^ 4 - A * A) = b.natAbs * b.natAbs := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_mul, Int.natCast_sub hle, ← hbb, hc, Int.natCast_mul, Int.natCast_mul,
        Int.natCast_pow]
      ring
    have hg' := small_neg41 hShape hD1 hD26 hA0 hA1 hg hle hk
    simp only [goodN41, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg'
    unfold SmallX41
    rcases hg' with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> subst h1 <;> subst h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
  · have ha : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    generalize a.natAbs = A at ha hA hg hShape
    subst ha
    have hA0 : A ≠ 0 := by omega
    have hA1 : A * A ≠ 1681 * D ^ 4 := by
      intro e
      have e' : A * A = (41 * D ^ 2) * (41 * D ^ 2) := by rw [e]; ring
      have := Nat.mul_self_inj.mp e'
      apply ha5
      rw [this]; push_cast; ring
    have hle : 1681 * D ^ 4 ≤ A * A := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
      have := sq_nonneg800 b
      rw [hc] at this
      rcases Int.lt_or_le ((A : ℤ) * A) (1681 * (D : ℤ) ^ 4) with h' | h'
      · exfalso
        have := Int.mul_pos hpos (by omega : (0 : ℤ) < 1681 * (D : ℤ) ^ 4 - (A : ℤ) * A)
        have e : (A : ℤ) ^ 3 - 1681 * (A : ℤ) * (D : ℤ) ^ 4 =
            -((A : ℤ) * (1681 * (D : ℤ) ^ 4 - (A : ℤ) * A)) := by ring
        omega
      · exact h'
    have hk : A * (A * A - 1681 * D ^ 4) = b.natAbs * b.natAbs := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_mul, Int.natCast_sub hle, ← hbb, hc, Int.natCast_mul, Int.natCast_mul,
        Int.natCast_pow]
      ring
    have hg' := small_pos41 hShape hD1 hD26 hA0 hA1 hg hle hk
    simp only [goodP41, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg'
    unfold SmallX41
    rcases hg' with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> subst h1 <;> subst h2
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- **A descent certificate for a rational point of `y² = x³ − 1681x`.** -/
inductive Desc41 : Tr800 → Prop
  | tors {t : Tr800} : t.b = 0 → Desc41 t
  | small {t : Tr800} : ht41 t ≤ 29540 → SmallX41 t.a t.d → Desc41 t
  | half {t R0 R'' : Tr800} {k : ℕ} : k < 4 → Red41 R0 → Eqv800 R0 (trT41 k t) →
      Red41 R'' → ht41 R'' < ht41 t → HalfOf41 R0 R'' → Desc41 R'' → Desc41 t
  | onS {t R0 : Tr800} {k c : ℕ} : k < 4 → c < 4 → c ≠ 0 → Red41 R0 → Eqv800 R0 (trT41 k t) →
      eG41 (sPt41 c) R0 = 0 → Desc41 t
  | torsS {t R0 : Tr800} {k c : ℕ} : k < 4 → c < 4 → c ≠ 0 → Red41 R0 →
      Eqv800 R0 (trT41 k t) → eG41 (sPt41 c) R0 ≠ 0 → (addS41 c R0).b = 0 → Desc41 t
  | halfS {t R0 R'' : Tr800} {k c : ℕ} : k < 4 → c < 4 → c ≠ 0 → Red41 R0 →
      Eqv800 R0 (trT41 k t) → eG41 (sPt41 c) R0 ≠ 0 → Red41 R'' → ht41 R'' < ht41 t →
      HalfOf41 (addS41 c R0) R'' → Desc41 R'' → Desc41 t

/-- **Every reduced point of `y² = x³ − 1681x` descends to the small points.** -/
theorem desc41 : ∀ t : Tr800, Red41 t → Desc41 t := by
  have key : ∀ n : ℕ, ∀ t : Tr800, Red41 t → ht41 t = n → Desc41 t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t h hn
      by_cases hb : t.b = 0
      · exact Desc41.tors hb
      rcases Nat.lt_or_ge (ht41 t) 29541 with hs | hs
      · exact Desc41.small (by omega) (small41 h (by omega) hb)
      obtain ⟨k, hk, R0, h0, -, e0, hc⟩ := step41 h hb hs
      rcases hc with ⟨R'', h'', -, hlt, hh⟩ | ⟨c, hc, hc0, hE | ⟨hE, hbQ⟩ | ⟨hE, R'', h'', -, hlt, hh⟩⟩
      · exact Desc41.half hk h0 e0 h'' hlt hh (ih _ (hn ▸ hlt) R'' h'' rfl)
      · exact Desc41.onS hk hc hc0 h0 e0 hE
      · exact Desc41.torsS hk hc hc0 h0 e0 hE hbQ
      · exact Desc41.halfS hk hc hc0 h0 e0 hE h'' hlt hh (ih _ (hn ▸ hlt) R'' h'' rfl)
  intro t h
  exact key _ t h rfl

end TDLean.Millennium.BSD.CF41
