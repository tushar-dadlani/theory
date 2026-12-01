import TDLean.Millennium.BSD41DescentCF5

/-!
# `y² = x³ − 1681x`: generators, 2-torsion and the fifteen non-doubles, choice-free

The integer content of the lower bound `rank ≥ 2` and of the 2-torsion, on triples `(a, b, d)`
(`x = a/d²`, `y = b/d³`):

* the generators `P₁ = (−9, 120)` (`P1t41`), `P₂ = (841, 24360)` (`P2t41`), `P₁ + P₂` (`P12t41`,
  by the formula `addG41`) and `P₁ − P₂` (`P1m2t41`), with their curve and nondegeneracy facts
  (`gens41`); `sA_xe41`, `sC_xe41`: `x(S₂) = x(P₁ + T₁)`, `x(S₃) = x((P₁ − P₂) + T₁)`;
* **`tors41`**: a reduced triple with `b = 0` is `T₁ = (0, 0)`, `T₂ = (41, 0)` or `T₃ = (−41, 0)`;
* **`dbl_sq41`**: if `x(Q) = x(2R)` (`XE800 Q (dbl41 R)`, `R` on the curve, `y(R) ≠ 0`) then `Q.a`
  and `Q.a − 41 Q.d²` are perfect squares;
* **`no_half41`**: the explicit triples `cls41 j k` of the classes `ε₁P₁ + ε₂P₂ + Tₖ`
  (`j = 0`: `Tₖ`; `j = 1`: `P₁ + Tₖ`; `j = 2`: `P₂ + Tₖ`; `j = 3`: `P₁ + P₂ + Tₖ`, computed by
  `trT41`, `addG41`) are not doubles (the kernel certificate `cls_ok41`: in each case `a` or
  `a − 41d²` is negative or not a square);
* `small_cls41`: each of the eight small points of `small41` is `±(S_c − Tₖ)`, as an `x`-identity;
* **`algebraic41`**: the headline, with `desc41`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF41

open CF800 (Tr800 Eqv800 XE800 Cop800 notSq notSq_spec isq800 sq_nonneg800)

/-! ## Generators -/

/-- `P₁ = (−9, 120)`. -/
def P1t41 : Tr800 := ⟨-9, 120, 1⟩
/-- `P₂ = (841, 24360)`. -/
def P2t41 : Tr800 := ⟨841, 24360, 1⟩
/-- `−R`. -/
def negT41 (t : Tr800) : Tr800 := ⟨t.a, -t.b, t.d⟩
/-- `P₁ + P₂`. -/
def P12t41 : Tr800 := addG41 P2t41 P1t41
/-- `P₁ − P₂`. -/
def P1m2t41 : Tr800 := addG41 (negT41 P2t41) P1t41

/-- **The generators are reduced points with `y ≠ 0`; `P₁ ± P₂` are defined.** -/
theorem gens41 : (Red41 P1t41 ∧ P1t41.b ≠ 0) ∧ (Red41 P2t41 ∧ P2t41.b ≠ 0) ∧
    (OnC41 (negT41 P2t41) ∧ eG41 P2t41 P1t41 ≠ 0 ∧ eG41 (negT41 P2t41) P1t41 ≠ 0) ∧
    (OnC41 P12t41 ∧ P12t41.b ≠ 0) ∧ (OnC41 P1m2t41 ∧ P1m2t41.b ≠ 0) :=
  ⟨⟨⟨⟨by decide, by decide⟩, by decide, ⟨0, 1, by decide⟩⟩, by decide⟩,
    ⟨⟨⟨by decide, by decide⟩, by decide, ⟨0, 1, by decide⟩⟩, by decide⟩,
    ⟨⟨by decide, by decide⟩, by decide, by decide⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩⟩

/-- `x(S₂) = x(P₁ + T₁)`. -/
theorem sA_xe41 : XE800 (sPt41 2) (trT41 1 P1t41) := by unfold XE800; decide +kernel

/-- `x(S₃) = x((P₁ − P₂) + T₁)`. -/
theorem sC_xe41 : XE800 (sPt41 3) (trT41 1 P1m2t41) := by unfold XE800; decide +kernel

/-! ## 2-torsion -/

theorem d_eq_one41 {d : ℤ} (hd : 0 < d) (h : d.natAbs = 1) : d = 1 := by
  have := Int.natAbs_of_nonneg (Int.le_of_lt hd)
  rw [h] at this
  exact this.symm

/-- **The 2-torsion triples**: a reduced triple with `b = 0` is `T₁`, `T₂` or `T₃`. -/
theorem tors41 {t : Tr800} (h : Red41 t) (hb : t.b = 0) :
    t = tPt41 1 ∨ t = tPt41 2 ∨ t = tPt41 3 := by
  obtain ⟨⟨hc, -⟩, hd0, hcop⟩ := h
  rw [hb] at hc
  have e : t.a * ((t.a - 41 * t.d ^ 2) * (t.a + 41 * t.d ^ 2)) = 0 := by linear_combination -hc
  rcases Int.mul_eq_zero.mp e with h0 | h0
  · have hd1 := d_eq_one41 hd0 (d_one41 hcop ⟨0, by rw [h0, Int.mul_zero]⟩)
    obtain ⟨a, b, d⟩ := t
    simp only at h0 hb hd1
    subst h0 hb hd1
    exact Or.inl rfl
  · have hcases : t.a = 41 * t.d ^ 2 ∨ t.a = -(41 * t.d ^ 2) := by
      rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (by linear_combination h0)
      · exact Or.inr (by linear_combination h0)
    have hd : t.d ∣ t.a := by
      rcases hcases with e' | e' <;> rw [e']
      · exact ⟨41 * t.d, by ring⟩
      · exact ⟨-(41 * t.d), by ring⟩
    have hd1 := d_eq_one41 hd0 (d_one41 hcop hd)
    obtain ⟨a, b, d⟩ := t
    simp only at hcases hb hd1
    subst hb hd1
    rcases hcases with e' | e'
    · have : a = 41 := by rw [e']; decide
      subst this; exact Or.inr (Or.inl rfl)
    · have : a = -41 := by rw [e']; decide
      subst this; exact Or.inr (Or.inr rfl)

/-! ## Doubles -/

/-- **The `x`-coordinate of a double**: `x(Q) = x(2R)` ⇒ `Q.a = r²`, `Q.a − 41 Q.d² = s²`. -/
theorem dbl_sq41 {Q R : Tr800} (hR : OnC41 R) (hb : R.b ≠ 0) (e : XE800 Q (dbl41 R)) :
    (∃ r : ℤ, Q.a = r ^ 2) ∧ ∃ s : ℤ, Q.a - 41 * Q.d ^ 2 = s ^ 2 := by
  obtain ⟨a, b, d⟩ := R
  obtain ⟨hc, hd⟩ := hR
  simp only at hb hc hd
  unfold XE800 dbl41 at e
  simp only at e
  have hM : 2 * b * d ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd
  exact ⟨isq800 hM (N := (a ^ 2 + 1681 * d ^ 4) * Q.d) (by rw [e]; ring),
    isq800 hM (N := (a ^ 2 - 82 * a * d ^ 2 - 1681 * d ^ 4) * Q.d)
      (by linear_combination e - 164 * d ^ 2 * Q.d ^ 2 * hc)⟩

/-- `A` is negative or not a square (a kernel-checkable certificate). -/
def nsqZ41 (A : ℤ) : Bool := decide (A < 0) || notSq A.toNat

theorem nsqZ_spec41 {A : ℤ} (h : nsqZ41 A = true) (r : ℤ) : A ≠ r ^ 2 := by
  intro e
  have hr := sq_nonneg800 r
  simp only [nsqZ41, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [e] at h
    generalize r ^ 2 = X at h hr
    omega
  · apply notSq_spec h r.natAbs
    have h1 : ((A.toNat : ℕ) : ℤ) = A := Int.toNat_of_nonneg (by rw [e]; exact hr)
    have h2 : ((r.natAbs * r.natAbs : ℕ) : ℤ) = r ^ 2 := by
      rw [Int.natCast_mul, Int.natAbs_mul_self', pow_two]
    exact Int.ofNat_inj.mp (by rw [h2, h1, e])

/-- `x(Q)` or `x(Q) − 41` is negative or not a square. -/
def nhOK41 (Q : Tr800) : Bool := nsqZ41 Q.a || nsqZ41 (Q.a - 41 * Q.d ^ 2)

/-- **A certified triple is not (`x`-equal to) a double.** -/
theorem nh_of_ok41 {Q : Tr800} (hQ : nhOK41 Q = true) {R : Tr800} (hR : OnC41 R) (hb : R.b ≠ 0) :
    ¬ XE800 Q (dbl41 R) := by
  intro e
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := dbl_sq41 hR hb e
  simp only [nhOK41, Bool.or_eq_true] at hQ
  rcases hQ with h | h
  · exact nsqZ_spec41 h r hr
  · exact nsqZ_spec41 h s hs

/-! ## The fifteen classes -/

/-- The class `ε₁P₁ + ε₂P₂ + Tₖ`: `j = 0`: `Tₖ` (`k = 0` gives `T₁` again); `j = 1`: `P₁ + Tₖ`;
`j = 2`: `P₂ + Tₖ`; `j = 3`: `P₁ + P₂ + Tₖ`. -/
def cls41 : ℕ → ℕ → Tr800
  | 0, k => tPt41 k
  | 1, k => trT41 k P1t41
  | 2, k => trT41 k P2t41
  | _, k => trT41 k P12t41

/-- The kernel certificate: every class has `a` or `a − 41d²` negative or a non-square. -/
theorem cls_ok41 : ∀ j, j < 4 → ∀ k, k < 4 → nhOK41 (cls41 j k) = true := by decide +kernel

/-- **The fifteen nonzero classes `ε₁P₁ + ε₂P₂ + Tₖ` are not doubles.** -/
theorem no_half41 {j k : ℕ} (hj : j < 4) (hk : k < 4) {R : Tr800} (hR : OnC41 R) (hb : R.b ≠ 0) :
    ¬ XE800 (cls41 j k) (dbl41 R) :=
  nh_of_ok41 (cls_ok41 j hj k hk) hR hb

/-! ## The eight small points -/

/-- **Each small point is `±S_c` after a 2-torsion translate.** -/
theorem small_cls41 {t : Tr800} (hs : SmallX41 t.a t.d) :
    ∃ k c : ℕ, k < 4 ∧ c < 4 ∧ c ≠ 0 ∧ XE800 (trT41 k t) (sPt41 c) := by
  obtain ⟨a, b, d⟩ := t
  simp only [SmallX41] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by simp only [XE800, trT41, sPt41]⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by simp only [XE800, trT41, sPt41]⟩
  · exact ⟨2, 2, by decide, by decide, by decide, by
      (simp only [XE800, trT2_41, sPt41]; decide)⟩
  · exact ⟨2, 1, by decide, by decide, by decide, by
      (simp only [XE800, trT2_41, sPt41]; decide)⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by
      (simp only [XE800, trT1_41, sPt41]; decide)⟩
  · exact ⟨3, 2, by decide, by decide, by decide, by
      (simp only [XE800, trT3_41, sPt41]; decide)⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by
      (simp only [XE800, trT1_41, sPt41]; decide)⟩
  · exact ⟨3, 1, by decide, by decide, by decide, by
      (simp only [XE800, trT3_41, sPt41]; decide)⟩

/-! ## The headline -/

/-- **The algebraic side of rank-2 BSD for `y² = x³ − 1681x`, choice-free**: the descent
certificate of every reduced point, the generators, the 2-torsion, the halving criterion and the
fifteen non-doubles. -/
theorem algebraic41 :
    (∀ t : Tr800, Red41 t → Desc41 t) ∧
    ((Red41 P1t41 ∧ P1t41.b ≠ 0) ∧ (Red41 P2t41 ∧ P2t41.b ≠ 0)) ∧
    (∀ t : Tr800, Red41 t → t.b = 0 → t = tPt41 1 ∨ t = tPt41 2 ∨ t = tPt41 3) ∧
    (∀ Q R : Tr800, OnC41 R → R.b ≠ 0 → XE800 Q (dbl41 R) →
      (∃ r : ℤ, Q.a = r ^ 2) ∧ ∃ s : ℤ, Q.a - 41 * Q.d ^ 2 = s ^ 2) ∧
    (∀ j k : ℕ, j < 4 → k < 4 → ∀ R : Tr800, OnC41 R → R.b ≠ 0 → ¬ XE800 (cls41 j k) (dbl41 R)) :=
  ⟨desc41, ⟨gens41.1, gens41.2.1⟩, fun _ h hb => tors41 h hb, fun _ _ hR hb e => dbl_sq41 hR hb e,
    fun _ _ hj hk _ hR hb => no_half41 hj hk hR hb⟩

end TDLean.Millennium.BSD.CF41
