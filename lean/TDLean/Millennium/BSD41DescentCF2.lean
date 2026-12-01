import TDLean.Millennium.BSD41DescentCF1

/-!
# `y² = x³ − 1681x`: the group law on integer triples, choice-free

The group law as explicit integer maps on weighted triples `(a, b, d)` (`x = a/d²`, `y = b/d³`):

* `addG41 s t` (`R ↦ R + S` for `S = (α/δ², β/δ³)`: `x = nG/eG²`, `y = yG/eG³`), `dbl41` (`R ↦ 2R`),
  `trT41 k` (translation by `T₁ = (0, 0)`, `T₂ = (41, 0)`, `T₃ = (−41, 0)`; `trT41 0 = id`),
  `addS41 c` (addition of `S₁ = (841, 24360)`, `S₂ = (1681/9, 67240/27)`,
  `S₃ = (42025/64, 8598315/512)`), and the composites `spPt41 k c = Tₖ + S_c`;
* `onc_*`: the formulas map the curve to itself; `eqv_*`: they respect `Eqv800`;
* **`line0_41`, `line41_41`**: the line identity
  `(x(R + S) − e)(x(R) − e)(x(S) − e) = □` at the roots `e = 0, 41`, as an integer identity;
* **`mob41`**: `x(2(R + Tₖ)) = x(2R)`; **`assoc41`**: `x((R + Tₖ) + S_c) = x(R + spPt41 k c)`;
* `eGrel41`: `x(R) = x(Tₖ + S_c)` forces `x(R + Tₖ) = x(S_c)`;
* **`halve41`**: if `a = r₁²`, `a − 41d² = r₂²`, `b ≠ 0`, then `(a, b, d)` is an explicit double;
* **`sq_sum41`**: if `x(R)` and `x(S)` are squares and `x(R) − 41`, `x(S) − 41` lie in the same
  square class, then `x(R + S)` and `x(R + S) − 41` are squares.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF41

open CF800 (Cop800 Tr800 Eqv800 XE800 scale800 eqv_map800 pow_ne_zero800 isq800 sq_pos800
  dvd_of_sq_dvd800)

/-- Numerator of `x(R + S)`. -/
def nG41 (s t : Tr800) : ℤ :=
  (t.a * s.a - 1681 * t.d ^ 2 * s.d ^ 2) * (t.a * s.d ^ 2 + s.a * t.d ^ 2) - 2 * t.b * s.b * t.d * s.d

/-- `x(R + S) = nG/eG²`. -/
def eG41 (s t : Tr800) : ℤ := t.a * s.d ^ 2 - s.a * t.d ^ 2

/-- `y(R + S) = yG/eG³`. -/
def yG41 (s t : Tr800) : ℤ :=
  t.a ^ 3 * s.b * s.d ^ 3 + 3 * t.a ^ 2 * t.d ^ 2 * s.a * s.b * s.d -
    3 * t.a * t.b * t.d * s.a ^ 2 * s.d ^ 2 + 1681 * t.a * t.b * t.d * s.d ^ 6 -
    5043 * t.a * t.d ^ 4 * s.b * s.d ^ 3 - t.b * t.d ^ 3 * s.a ^ 3 +
    5043 * t.b * t.d ^ 3 * s.a * s.d ^ 4 - 1681 * t.d ^ 6 * s.a * s.b * s.d

/-- `R + S`. -/
def addG41 (s t : Tr800) : Tr800 := ⟨nG41 s t, yG41 s t, eG41 s t⟩

/-- Doubling. -/
def dbl41 (t : Tr800) : Tr800 :=
  ⟨(t.a ^ 2 + 1681 * t.d ^ 4) ^ 2,
    -((3 * t.a ^ 2 - 1681 * t.d ^ 4) * ((t.a ^ 2 + 1681 * t.d ^ 4) ^ 2 - 4 * t.a * t.b ^ 2) +
      8 * t.b ^ 4),
    2 * t.b * t.d⟩

/-- The 2-torsion points `T₁ = (0, 0)` (also the default), `T₂ = (41, 0)`, `T₃ = (−41, 0)`. -/
def tPt41 : ℕ → Tr800
  | 2 => ⟨41, 0, 1⟩
  | 3 => ⟨-41, 0, 1⟩
  | _ => ⟨0, 0, 1⟩

/-- Translation by `Tₖ` (`k = 0`: the identity). -/
def trT41 : ℕ → Tr800 → Tr800
  | 0, t => t
  | k + 1, t => addG41 (tPt41 (k + 1)) t

/-- `S₁ = P₂ = (841, 24360)`, `S₂ = P₁ + T₁ = (1681/9, 67240/27)`,
`S₃ = P₁ − P₂ + T₁ = (42025/64, 8598315/512)` (the default). -/
def sPt41 : ℕ → Tr800
  | 1 => ⟨841, 24360, 1⟩
  | 2 => ⟨1681, 67240, 3⟩
  | _ => ⟨42025, 8598315, 8⟩

/-- Addition of `S_c`. -/
def addS41 (c : ℕ) (t : Tr800) : Tr800 := addG41 (sPt41 c) t

/-- The composites `Tₖ + S_c` (`k = 0`: `S_c`; `c = 0`: `Tₖ`). -/
def spPt41 : ℕ → ℕ → Tr800
  | 0, c => sPt41 c
  | 1, 1 => ⟨(-1681), 1412040, 29⟩
  | 1, 2 => ⟨(-9), 120, 1⟩
  | 1, 3 => ⟨(-64), 8184, 5⟩
  | 2, 1 => ⟨18081, (-1023729), 20⟩
  | 2, 2 => ⟨1025, (-25215), 4⟩
  | 2, 3 => ⟨44649, (-4437840), 31⟩
  | 3, 1 => ⟨(-16400), (-974980), 21⟩
  | 3, 2 => ⟨(-656), (-20172), 5⟩
  | 3, 3 => ⟨(-39401), (-4168880), 33⟩
  | k, _ => tPt41 k

theorem lt4_41 {k : ℕ} (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

/-! ## The formulas preserve the curve -/

theorem a_ne_of_b41 {t : Tr800} (h : OnC41 t) (hb : t.b ≠ 0) :
    t.a ≠ 0 ∧ t.a - 41 * t.d ^ 2 ≠ 0 ∧ t.a + 41 * t.d ^ 2 ≠ 0 := by
  have e : t.b ^ 2 = t.a * ((t.a - 41 * t.d ^ 2) * (t.a + 41 * t.d ^ 2)) := by rw [h.1]; ring
  have hb2 := pow_ne_zero800 hb 2
  refine ⟨fun h0 => hb2 (by rw [e, h0]; ring), fun h0 => hb2 (by rw [e, h0]; ring),
    fun h0 => hb2 (by rw [e, h0]; ring)⟩

/-- **`R + S` is on the curve.** -/
theorem onc_addG41 {s t : Tr800} (hS : OnC41 s) (hT : OnC41 t) (hE : eG41 s t ≠ 0) :
    OnC41 (addG41 s t) := by
  obtain ⟨al, be, de⟩ := s
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hs, -⟩ := hS
  obtain ⟨ht, -⟩ := hT
  simp only at hs ht
  refine ⟨?_, hE⟩
  simp only [addG41, nG41, eG41, yG41]
  linear_combination (9 * a ^ 2 * d ^ 2 * al ^ 4 * de ^ 4 - 10086 * a ^ 2 * d ^ 2 * al ^ 2 * de ^ 8 - 12 * a ^ 2 * d ^ 2 * al * be ^ 2 * de ^ 4 + 2825761 * a ^ 2 * d ^ 2 * de ^ 12 + 6 * a * d ^ 4 * al ^ 5 * de ^ 2 - 33620 * a * d ^ 4 * al ^ 3 * de ^ 6 - 12 * a * d ^ 4 * al ^ 2 * be ^ 2 * de ^ 2 + 16954566 * a * d ^ 4 * al * de ^ 10 + 20172 * a * d ^ 4 * be ^ 2 * de ^ 6 + 8 * b * d ^ 3 * be ^ 3 * de ^ 3 + d ^ 6 * al ^ 6 - 10086 * d ^ 6 * al ^ 4 * de ^ 4 + 25431849 * d ^ 6 * al ^ 2 * de ^ 8 + 20172 * d ^ 6 * al * be ^ 2 * de ^ 4) * ht + (a ^ 6 * de ^ 6 - 6 * a ^ 5 * d ^ 2 * al * de ^ 4 - 3 * a ^ 4 * d ^ 4 * al ^ 2 * de ^ 2 + 10086 * a ^ 4 * d ^ 4 * de ^ 6 + 8 * a ^ 3 * b * d ^ 3 * be * de ^ 3 + 6724 * a ^ 3 * d ^ 6 * al * de ^ 4 + 10086 * a ^ 2 * d ^ 8 * al ^ 2 * de ^ 2 - 8477283 * a ^ 2 * d ^ 8 * de ^ 6 - 13448 * a * b * d ^ 7 * be * de ^ 3 - 16954566 * a * d ^ 10 * al * de ^ 4 + 2825761 * d ^ 12 * al ^ 2 * de ^ 2) * hs

theorem onc_dbl41 {t : Tr800} (h : OnC41 t) (hb : t.b ≠ 0) : OnC41 (dbl41 t) := by
  obtain ⟨a, b, d⟩ := t
  obtain ⟨h, hd⟩ := h
  simp only at hb h hd
  refine ⟨?_, ?_⟩
  · simp only [dbl41]
    linear_combination (-8 * a ^ 9 - 53792 * a ^ 7 * d ^ 4 + 64 * a ^ 6 * b ^ 2 - 135636528 * a ^ 5 * d ^ 8 + 215168 * a ^ 4 * b ^ 2 * d ^ 4 - 128 * a ^ 3 * b ^ 4 - 152003335712 * a ^ 3 * d ^ 12 + 180848704 * a ^ 2 * b ^ 2 * d ^ 8 - 63879401832968 * a * d ^ 16 + 64 * b ^ 6) * h
  · simp only [dbl41]
    exact Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd

theorem onc_tPt41 (k : ℕ) : OnC41 (tPt41 k) := by
  unfold tPt41; split <;> exact ⟨by decide, by decide⟩

theorem onc_sPt41 (c : ℕ) : OnC41 (sPt41 c) := by
  unfold sPt41; split <;> exact ⟨by decide, by decide⟩

theorem trT1_41 (t : Tr800) : trT41 1 t = ⟨-1681 * t.a * t.d ^ 2, 1681 * t.a * t.b * t.d, t.a⟩ := by
  simp only [trT41, addG41, nG41, eG41, yG41, tPt41, Tr800.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem trT2_41 (t : Tr800) : trT41 2 t = ⟨41 * (t.a ^ 2 - 1681 * t.d ^ 4),
    -(3362 * t.b * t.d * (t.a - 41 * t.d ^ 2)), t.a - 41 * t.d ^ 2⟩ := by
  simp only [trT41, addG41, nG41, eG41, yG41, tPt41, Tr800.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem trT3_41 (t : Tr800) : trT41 3 t = ⟨-(41 * (t.a ^ 2 - 1681 * t.d ^ 4)),
    -(3362 * t.b * t.d * (t.a + 41 * t.d ^ 2)), t.a + 41 * t.d ^ 2⟩ := by
  simp only [trT41, addG41, nG41, eG41, yG41, tPt41, Tr800.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem onc_tr41 {t : Tr800} (h : OnC41 t) (hb : t.b ≠ 0) {k : ℕ} (hk : k < 4) :
    OnC41 (trT41 k t) ∧ (trT41 k t).b ≠ 0 := by
  obtain ⟨h0, h5, h5'⟩ := a_ne_of_b41 h hb
  have hd := h.2
  rcases lt4_41 hk with rfl | rfl | rfl | rfl
  · exact ⟨h, hb⟩
  · refine ⟨onc_addG41 (onc_tPt41 1) h ?_, ?_⟩
    · simp only [eG41, tPt41]; intro h'; apply h0; linear_combination h'
    · rw [trT1_41]
      exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) h0) hb) hd
  · refine ⟨onc_addG41 (onc_tPt41 2) h ?_, ?_⟩
    · simp only [eG41, tPt41]; intro h'; apply h5; linear_combination h'
    · rw [trT2_41]
      exact Int.neg_ne_zero.mpr
        (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd) h5)
  · refine ⟨onc_addG41 (onc_tPt41 3) h ?_, ?_⟩
    · simp only [eG41, tPt41]; intro h'; apply h5'; linear_combination h'
    · rw [trT3_41]
      exact Int.neg_ne_zero.mpr
        (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd) h5')

/-! ## Weighted homogeneity -/

theorem hom_dbl41 (μ : ℤ) (s : Tr800) : Eqv800 (dbl41 s) (dbl41 (scale800 μ s)) := by
  constructor <;> simp only [dbl41, scale800] <;> ring

theorem hom_addG41 (s : Tr800) (μ : ℤ) (t : Tr800) :
    Eqv800 (addG41 s t) (addG41 s (scale800 μ t)) := by
  constructor <;> simp only [addG41, nG41, eG41, yG41, scale800] <;> ring

theorem eqv_dbl41 {t t' : Tr800} (h : Eqv800 t t') (hb : t.b ≠ 0) (hd : t.d ≠ 0)
    (hd' : t'.d ≠ 0) : Eqv800 (dbl41 t) (dbl41 t') := by
  refine eqv_map800 dbl41 hom_dbl41 h ?_
  simp only [dbl41, scale800]
  exact Int.mul_ne_zero (Int.mul_ne_zero (by decide) (Int.mul_ne_zero (pow_ne_zero800 hd' 3) hb))
    (Int.mul_ne_zero hd' hd)

theorem eqv_addG41 (s : Tr800) {t t' : Tr800} (h : Eqv800 t t') (hE : eG41 s t ≠ 0)
    (hd' : t'.d ≠ 0) : Eqv800 (addG41 s t) (addG41 s t') := by
  refine eqv_map800 (addG41 s) (hom_addG41 s) h ?_
  have key : (addG41 s (scale800 t'.d t)).d = t'.d ^ 2 * eG41 s t := by
    simp only [addG41, eG41, scale800]; ring
  rw [key]
  exact Int.mul_ne_zero (pow_ne_zero800 hd' 2) hE

theorem eG_eqv41 (s : Tr800) {t t' : Tr800} (h : Eqv800 t t') (hE : eG41 s t ≠ 0)
    (hd' : t'.d ≠ 0) : eG41 s t' ≠ 0 := by
  intro h0
  apply Int.mul_ne_zero hE (pow_ne_zero800 hd' 2)
  have e := h.1
  unfold eG41 at h0 ⊢
  linear_combination s.d ^ 2 * e + t.d ^ 2 * h0

/-! ## The line identity -/

/-- **The line identity at `e = 0`.** -/
theorem line0_41 {s t : Tr800} (hS : OnC41 s) (hT : OnC41 t) :
    nG41 s t * t.a * s.a = (t.b * s.d * (-s.a) - s.b * t.d * (-t.a)) ^ 2 := by
  obtain ⟨al, be, de⟩ := s
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hs, -⟩ := hS
  obtain ⟨ht, -⟩ := hT
  simp only at hs ht ⊢
  simp only [nG41]
  linear_combination (-al ^ 2 * de ^ 2) * ht + (-a ^ 2 * d ^ 2) * hs

/-- **The line identity at `e = 41`.** -/
theorem line41_41 {s t : Tr800} (hS : OnC41 s) (hT : OnC41 t) :
    (nG41 s t - 41 * eG41 s t ^ 2) * (t.a - 41 * t.d ^ 2) * (s.a - 41 * s.d ^ 2) =
      (t.b * s.d * (41 * s.d ^ 2 - s.a) - s.b * t.d * (41 * t.d ^ 2 - t.a)) ^ 2 := by
  obtain ⟨al, be, de⟩ := s
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hs, -⟩ := hS
  obtain ⟨ht, -⟩ := hT
  simp only at hs ht ⊢
  simp only [nG41, eG41]
  linear_combination (-al ^ 2 * de ^ 2 + 82 * al * de ^ 4 - 1681 * de ^ 6) * ht + (-a ^ 2 * d ^ 2 + 82 * a * d ^ 4 - 1681 * d ^ 6) * hs

/-- **Squares in the sum.** -/
theorem sq_sum41 {s t : Tr800} (hS : OnC41 s) (hT : OnC41 t) {m ρ g n σ : ℤ}
    (hm : t.a = m ^ 2) (hρ : s.a = ρ ^ 2) (hm0 : m ≠ 0) (hρ0 : ρ ≠ 0)
    (hn : t.a - 41 * t.d ^ 2 = g * n ^ 2) (hσ : s.a - 41 * s.d ^ 2 = g * σ ^ 2)
    (h0 : g * n * σ ≠ 0) :
    (∃ r, (addG41 s t).a = r ^ 2) ∧ (∃ r, (addG41 s t).a - 41 * (addG41 s t).d ^ 2 = r ^ 2) := by
  constructor
  · have l := line0_41 hS hT
    rw [hm, hρ] at l
    exact isq800 (Int.mul_ne_zero hm0 hρ0) (N := t.b * s.d * -ρ ^ 2 - s.b * t.d * -m ^ 2)
      (by simp only [addG41]; linear_combination l)
  · have l := line41_41 hS hT
    rw [hn, hσ] at l
    exact isq800 h0 (N := t.b * s.d * (41 * s.d ^ 2 - s.a) - s.b * t.d * (41 * t.d ^ 2 - t.a))
      (by simp only [addG41]; linear_combination l)

/-! ## `x(2(R + T)) = x(2R)`, associativity in `x` -/

/-- **`x(2(R + Tₖ)) = x(2R)`.** -/
theorem mob41 (t : Tr800) {k : ℕ} (hk : k < 4) : XE800 (dbl41 (trT41 k t)) (dbl41 t) := by
  rcases lt4_41 hk with rfl | rfl | rfl | rfl
  · exact rfl
  all_goals (unfold XE800; simp only [dbl41, trT41, addG41, nG41, eG41, yG41, tPt41]; ring)

theorem assoc41_11 (t : Tr800) :
    XE800 (addS41 1 (trT41 1 t)) (addG41 (spPt41 1 1) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_12 (t : Tr800) :
    XE800 (addS41 2 (trT41 1 t)) (addG41 (spPt41 1 2) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_13 (t : Tr800) :
    XE800 (addS41 3 (trT41 1 t)) (addG41 (spPt41 1 3) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_21 (t : Tr800) :
    XE800 (addS41 1 (trT41 2 t)) (addG41 (spPt41 2 1) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_22 (t : Tr800) :
    XE800 (addS41 2 (trT41 2 t)) (addG41 (spPt41 2 2) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_23 (t : Tr800) :
    XE800 (addS41 3 (trT41 2 t)) (addG41 (spPt41 2 3) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_31 (t : Tr800) :
    XE800 (addS41 1 (trT41 3 t)) (addG41 (spPt41 3 1) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_32 (t : Tr800) :
    XE800 (addS41 2 (trT41 3 t)) (addG41 (spPt41 3 2) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring
theorem assoc41_33 (t : Tr800) :
    XE800 (addS41 3 (trT41 3 t)) (addG41 (spPt41 3 3) t) := by
  unfold XE800; simp only [addS41, sPt41, trT41, addG41, nG41, eG41, yG41, tPt41, spPt41]; ring

/-- **`x((R + Tₖ) + S_c) = x(R + (Tₖ + S_c))`.** -/
theorem assoc41 (t : Tr800) {k c : ℕ} (hk : k < 4) (hc : c < 4) (hc0 : c ≠ 0) :
    XE800 (addS41 c (trT41 k t)) (addG41 (spPt41 k c) t) := by
  rcases lt4_41 hk with rfl | rfl | rfl | rfl <;> rcases lt4_41 hc with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hc0
    | exact rfl
    | exact assoc41_11 t | exact assoc41_12 t | exact assoc41_13 t
    | exact assoc41_21 t | exact assoc41_22 t | exact assoc41_23 t
    | exact assoc41_31 t | exact assoc41_32 t | exact assoc41_33 t

theorem eGrel41_11 (t : Tr800) :
    eG41 (sPt41 1) (trT41 1 t) = (-1) * eG41 (spPt41 1 1) t * t.a := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_12 (t : Tr800) :
    eG41 (sPt41 2) (trT41 1 t) = (-1681) * eG41 (spPt41 1 2) t * t.a := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_13 (t : Tr800) :
    eG41 (sPt41 3) (trT41 1 t) = (-1681) * eG41 (spPt41 1 3) t * t.a := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_21 (t : Tr800) :
    eG41 (sPt41 1) (trT41 2 t) = (-2) * eG41 (spPt41 2 1) t * (t.a - 41 * t.d ^ 2) := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_22 (t : Tr800) :
    eG41 (sPt41 2) (trT41 2 t) = (-82) * eG41 (spPt41 2 2) t * (t.a - 41 * t.d ^ 2) := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_23 (t : Tr800) :
    eG41 (sPt41 3) (trT41 2 t) = (-41) * eG41 (spPt41 2 3) t * (t.a - 41 * t.d ^ 2) := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_31 (t : Tr800) :
    eG41 (sPt41 1) (trT41 3 t) = (-2) * eG41 (spPt41 3 1) t * (t.a + 41 * t.d ^ 2) := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_32 (t : Tr800) :
    eG41 (sPt41 2) (trT41 3 t) = (-82) * eG41 (spPt41 3 2) t * (t.a + 41 * t.d ^ 2) := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring
theorem eGrel41_33 (t : Tr800) :
    eG41 (sPt41 3) (trT41 3 t) = (-41) * eG41 (spPt41 3 3) t * (t.a + 41 * t.d ^ 2) := by
  simp only [eG41, sPt41, trT41, addG41, nG41, tPt41, spPt41]; ring

/-- **`x(R) = x(Tₖ + S_c)` forces `x(R + Tₖ) = x(S_c)`.** -/
theorem eGrel41 (t : Tr800) {k c : ℕ} (hk : k < 4) (hc : c < 4) (hc0 : c ≠ 0)
    (h : eG41 (spPt41 k c) t = 0) : eG41 (sPt41 c) (trT41 k t) = 0 := by
  rcases lt4_41 hk with rfl | rfl | rfl | rfl <;> rcases lt4_41 hc with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hc0
    | exact h
    | (rw [eGrel41_11]; rw [h]; ring) | (rw [eGrel41_12]; rw [h]; ring)
    | (rw [eGrel41_13]; rw [h]; ring) | (rw [eGrel41_21]; rw [h]; ring)
    | (rw [eGrel41_22]; rw [h]; ring) | (rw [eGrel41_23]; rw [h]; ring)
    | (rw [eGrel41_31]; rw [h]; ring) | (rw [eGrel41_32]; rw [h]; ring)
    | (rw [eGrel41_33]; rw [h]; ring)

/-! ## Halving -/

/-- **Halving**: `a = r₁²`, `a − 41d² = r₂²`, `b ≠ 0` ⇒ `(a, b, d) = 2R'`. -/
theorem halve41 {Q : Tr800} (hQ : OnC41 Q) {r1 r2 : ℤ} (h1 : Q.a = r1 ^ 2)
    (h2 : Q.a - 41 * Q.d ^ 2 = r2 ^ 2) (hb : Q.b ≠ 0) :
    ∃ R, OnC41 R ∧ R.b ≠ 0 ∧ Eqv800 (dbl41 R) Q := by
  obtain ⟨A, B, D⟩ := Q
  obtain ⟨hc, hD⟩ := hQ
  simp only at h1 h2 hb hc hD
  have e : B ^ 2 = (r1 * r2) ^ 2 * (A + 41 * D ^ 2) := by
    linear_combination hc + (A + 41 * D ^ 2) * (A - 41 * D ^ 2) * h1 +
      (A + 41 * D ^ 2) * r1 ^ 2 * h2
  obtain ⟨r3, hr3⟩ : r1 * r2 ∣ B := dvd_of_sq_dvd800 ⟨A + 41 * D ^ 2, e⟩
  have h12 : r1 * r2 ≠ 0 := by intro h0; apply hb; rw [hr3, h0, Int.zero_mul]
  have h3 : r3 ^ 2 = r1 ^ 2 + 41 * D ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 h12 2)
    rw [hr3] at e
    linear_combination e + (r1 * r2) ^ 2 * h1
  have h2' : r2 ^ 2 = r1 ^ 2 - 41 * D ^ 2 := by linear_combination -h2 + h1
  have hD2 := sq_pos800 hD
  have n12 : r1 + r2 ≠ 0 := by
    intro h0
    have : r2 = -r1 := by linear_combination h0
    rw [this] at h2'
    have : 41 * D ^ 2 = 0 := by linear_combination h2'
    omega
  have n13 : r1 + r3 ≠ 0 := by
    intro h0
    have : r3 = -r1 := by linear_combination h0
    rw [this] at h3
    have : 41 * D ^ 2 = 0 := by linear_combination -h3
    omega
  have n23 : r2 + r3 ≠ 0 := by
    intro h0
    have : r3 = -r2 := by linear_combination h0
    rw [this] at h3
    have : 82 * D ^ 2 = 0 := by linear_combination h2' - h3
    omega
  refine ⟨⟨(r1 + r2) * (r1 + r3), (r1 + r2) * (r1 + r3) * (r2 + r3), D⟩, ⟨?_, hD⟩, ?_, ?_⟩
  · simp only
    linear_combination (-r1 ^ 4 + r1 ^ 3 * r2 - r1 ^ 3 * r3 + r1 ^ 2 * r2 ^ 2 + 3 * r1 ^ 2 * r2 * r3 - 41 * r1 ^ 2 * D ^ 2 + 2 * r1 ^ 2 * r3 ^ 2 + 2 * r1 * r2 ^ 2 * r3 + 3 * r1 * r2 * r3 ^ 2 - 82 * r1 * D ^ 2 * r3 + 3 * r1 * r3 ^ 3 + r2 ^ 2 * r3 ^ 2 + r2 * r3 ^ 3 - 41 * D ^ 2 * r3 ^ 2 + r3 ^ 4) * h2' + (2 * r1 ^ 4 + 2 * r1 ^ 3 * r2 + 4 * r1 ^ 3 * r3 + 4 * r1 ^ 2 * r2 * r3 - 82 * r1 ^ 2 * D ^ 2 + 2 * r1 ^ 2 * r3 ^ 2 - 41 * r1 * r2 * D ^ 2 + 2 * r1 * r2 * r3 ^ 2 - 123 * r1 * D ^ 2 * r3 - 41 * r2 * D ^ 2 * r3 - 41 * D ^ 2 * r3 ^ 2) * h3
  · exact Int.mul_ne_zero (Int.mul_ne_zero n12 n13) n23
  · rw [h1, hr3]
    constructor <;> simp only [dbl41]
    · linear_combination (-r1 ^ 6 * D ^ 2 - 4 * r1 ^ 5 * r2 * D ^ 2 - 4 * r1 ^ 5 * D ^ 2 * r3 - 3 * r1 ^ 4 * r2 ^ 2 * D ^ 2 - 8 * r1 ^ 4 * r2 * D ^ 2 * r3 + 123 * r1 ^ 4 * D ^ 4 - 2 * r1 ^ 4 * D ^ 2 * r3 ^ 2 - 4 * r1 ^ 3 * r2 ^ 2 * D ^ 2 * r3 + 164 * r1 ^ 3 * D ^ 4 * r3 + 4 * r1 ^ 3 * D ^ 2 * r3 ^ 3 + 2 * r1 ^ 2 * r2 ^ 2 * D ^ 2 * r3 ^ 2 + 8 * r1 ^ 2 * r2 * D ^ 2 * r3 ^ 3 + 3362 * r1 ^ 2 * D ^ 6 - 82 * r1 ^ 2 * D ^ 4 * r3 ^ 2 + 3 * r1 ^ 2 * D ^ 2 * r3 ^ 4 + 4 * r1 * r2 ^ 2 * D ^ 2 * r3 ^ 3 + 4 * r1 * r2 * D ^ 2 * r3 ^ 4 + 6724 * r1 * D ^ 6 * r3 - 164 * r1 * D ^ 4 * r3 ^ 3 + r2 ^ 2 * D ^ 2 * r3 ^ 4 + 3362 * D ^ 6 * r3 ^ 2 - 41 * D ^ 4 * r3 ^ 4) * h2' + (-164 * r1 ^ 4 * D ^ 4 - 164 * r1 ^ 3 * r2 * D ^ 4 - 328 * r1 ^ 3 * D ^ 4 * r3 - 328 * r1 ^ 2 * r2 * D ^ 4 * r3 + 5043 * r1 ^ 2 * D ^ 6 - 164 * r1 ^ 2 * D ^ 4 * r3 ^ 2 - 164 * r1 * r2 * D ^ 4 * r3 ^ 2 + 6724 * r1 * D ^ 6 * r3 - 68921 * D ^ 8 + 1681 * D ^ 6 * r3 ^ 2) * h3
    · linear_combination (35 * r1 ^ 10 * D ^ 3 + 50 * r1 ^ 9 * r2 * D ^ 3 + 242 * r1 ^ 9 * D ^ 3 * r3 + 68 * r1 ^ 8 * r2 ^ 2 * D ^ 3 + 308 * r1 ^ 8 * r2 * D ^ 3 * r3 - 2501 * r1 ^ 8 * D ^ 5 + 641 * r1 ^ 8 * D ^ 3 * r3 ^ 2 + 50 * r1 ^ 7 * r2 ^ 3 * D ^ 3 + 332 * r1 ^ 7 * r2 ^ 2 * D ^ 3 * r3 - 1230 * r1 ^ 7 * r2 * D ^ 5 + 698 * r1 ^ 7 * r2 * D ^ 3 * r3 ^ 2 - 9430 * r1 ^ 7 * D ^ 5 * r3 + 736 * r1 ^ 7 * D ^ 3 * r3 ^ 3 + r1 ^ 6 * r2 ^ 4 * D ^ 3 + 160 * r1 ^ 6 * r2 ^ 3 * D ^ 3 * r3 + 287 * r1 ^ 6 * r2 ^ 2 * D ^ 5 + 524 * r1 ^ 6 * r2 ^ 2 * D ^ 3 * r3 ^ 2 - 2132 * r1 ^ 6 * r2 * D ^ 5 * r3 + 588 * r1 ^ 6 * r2 * D ^ 3 * r3 ^ 3 - 110946 * r1 ^ 6 * D ^ 7 - 6519 * r1 ^ 6 * D ^ 5 * r3 ^ 2 + 93 * r1 ^ 6 * D ^ 3 * r3 ^ 4 - 20 * r1 ^ 5 * r2 ^ 5 * D ^ 3 - 70 * r1 ^ 5 * r2 ^ 4 * D ^ 3 * r3 + 820 * r1 ^ 5 * r2 ^ 3 * D ^ 5 + 22 * r1 ^ 5 * r2 ^ 3 * D ^ 3 * r3 ^ 2 + 4182 * r1 ^ 5 * r2 ^ 2 * D ^ 5 * r3 + 60 * r1 ^ 5 * r2 ^ 2 * D ^ 3 * r3 ^ 3 - 94136 * r1 ^ 5 * r2 * D ^ 7 + 8282 * r1 ^ 5 * r2 * D ^ 5 * r3 ^ 2 - 242 * r1 ^ 5 * r2 * D ^ 3 * r3 ^ 4 - 595074 * r1 ^ 5 * D ^ 7 * r3 + 21320 * r1 ^ 5 * D ^ 5 * r3 ^ 3 - 678 * r1 ^ 5 * D ^ 3 * r3 ^ 5 - 8 * r1 ^ 4 * r2 ^ 6 * D ^ 3 - 108 * r1 ^ 4 * r2 ^ 5 * D ^ 3 * r3 + 328 * r1 ^ 4 * r2 ^ 4 * D ^ 5 - 317 * r1 ^ 4 * r2 ^ 4 * D ^ 3 * r3 ^ 2 + 4428 * r1 ^ 4 * r2 ^ 3 * D ^ 5 * r3 - 516 * r1 ^ 4 * r2 ^ 3 * D ^ 3 * r3 ^ 3 - 42025 * r1 ^ 4 * r2 ^ 2 * D ^ 7 + 14965 * r1 ^ 4 * r2 ^ 2 * D ^ 5 * r3 ^ 2 - 748 * r1 ^ 4 * r2 ^ 2 * D ^ 3 * r3 ^ 4 - 437060 * r1 ^ 4 * r2 * D ^ 7 * r3 + 30340 * r1 ^ 4 * r2 * D ^ 5 * r3 ^ 3 - 876 * r1 ^ 4 * r2 * D ^ 3 * r3 ^ 5 + 1723025 * r1 ^ 4 * D ^ 9 - 1309499 * r1 ^ 4 * D ^ 7 * r3 ^ 2 + 49733 * r1 ^ 4 * D ^ 5 * r3 ^ 4 - 745 * r1 ^ 4 * D ^ 3 * r3 ^ 6 - 32 * r1 ^ 3 * r2 ^ 6 * D ^ 3 * r3 - 224 * r1 ^ 3 * r2 ^ 5 * D ^ 3 * r3 ^ 2 + 1312 * r1 ^ 3 * r2 ^ 4 * D ^ 5 * r3 - 548 * r1 ^ 3 * r2 ^ 4 * D ^ 3 * r3 ^ 3 - 6724 * r1 ^ 3 * r2 ^ 3 * D ^ 7 + 9184 * r1 ^ 3 * r2 ^ 3 * D ^ 5 * r3 ^ 2 - 850 * r1 ^ 3 * r2 ^ 3 * D ^ 3 * r3 ^ 4 - 161376 * r1 ^ 3 * r2 ^ 2 * D ^ 7 * r3 + 23780 * r1 ^ 3 * r2 ^ 2 * D ^ 5 * r3 ^ 3 - 924 * r1 ^ 3 * r2 ^ 2 * D ^ 3 * r3 ^ 5 + 275684 * r1 ^ 3 * r2 * D ^ 9 - 786708 * r1 ^ 3 * r2 * D ^ 7 * r3 ^ 2 + 39278 * r1 ^ 3 * r2 * D ^ 5 * r3 ^ 4 - 698 * r1 ^ 3 * r2 * D ^ 3 * r3 ^ 6 + 6616416 * r1 ^ 3 * D ^ 9 * r3 - 1512900 * r1 ^ 3 * D ^ 7 * r3 ^ 3 + 45346 * r1 ^ 3 * D ^ 5 * r3 ^ 5 - 332 * r1 ^ 3 * D ^ 3 * r3 ^ 7 - 48 * r1 ^ 2 * r2 ^ 6 * D ^ 3 * r3 ^ 2 - 224 * r1 ^ 2 * r2 ^ 5 * D ^ 3 * r3 ^ 3 + 1968 * r1 ^ 2 * r2 ^ 4 * D ^ 5 * r3 ^ 2 - 457 * r1 ^ 2 * r2 ^ 4 * D ^ 3 * r3 ^ 4 - 20172 * r1 ^ 2 * r2 ^ 3 * D ^ 7 * r3 + 9184 * r1 ^ 2 * r2 ^ 3 * D ^ 5 * r3 ^ 3 - 584 * r1 ^ 2 * r2 ^ 3 * D ^ 3 * r3 ^ 5 - 231978 * r1 ^ 2 * r2 ^ 2 * D ^ 7 * r3 ^ 2 + 19065 * r1 ^ 2 * r2 ^ 2 * D ^ 5 * r3 ^ 4 - 476 * r1 ^ 2 * r2 ^ 2 * D ^ 3 * r3 ^ 6 + 827052 * r1 ^ 2 * r2 * D ^ 9 * r3 - 679124 * r1 ^ 2 * r2 * D ^ 7 * r3 ^ 3 + 24764 * r1 ^ 2 * r2 * D ^ 5 * r3 ^ 5 - 244 * r1 ^ 2 * r2 * D ^ 3 * r3 ^ 7 - 2825761 * r1 ^ 2 * D ^ 11 + 9511098 * r1 ^ 2 * D ^ 9 * r3 ^ 2 - 968256 * r1 ^ 2 * D ^ 7 * r3 ^ 4 + 20623 * r1 ^ 2 * D ^ 5 * r3 ^ 6 - 56 * r1 ^ 2 * D ^ 3 * r3 ^ 8 - 32 * r1 * r2 ^ 6 * D ^ 3 * r3 ^ 3 - 108 * r1 * r2 ^ 5 * D ^ 3 * r3 ^ 4 + 1312 * r1 * r2 ^ 4 * D ^ 5 * r3 ^ 3 - 182 * r1 * r2 ^ 4 * D ^ 3 * r3 ^ 5 - 20172 * r1 * r2 ^ 3 * D ^ 7 * r3 ^ 2 + 4428 * r1 * r2 ^ 3 * D ^ 5 * r3 ^ 4 - 182 * r1 * r2 ^ 3 * D ^ 3 * r3 ^ 6 - 147928 * r1 * r2 ^ 2 * D ^ 7 * r3 ^ 3 + 7462 * r1 * r2 ^ 2 * D ^ 5 * r3 ^ 5 - 108 * r1 * r2 ^ 2 * D ^ 3 * r3 ^ 7 + 827052 * r1 * r2 * D ^ 9 * r3 ^ 2 - 275684 * r1 * r2 * D ^ 7 * r3 ^ 4 + 7462 * r1 * r2 * D ^ 5 * r3 ^ 6 - 32 * r1 * r2 * D ^ 3 * r3 ^ 8 - 5651522 * r1 * D ^ 11 * r3 + 6065048 * r1 * D ^ 9 * r3 ^ 3 - 326114 * r1 * D ^ 7 * r3 ^ 5 + 4428 * r1 * D ^ 5 * r3 ^ 7 - 8 * r2 ^ 6 * D ^ 3 * r3 ^ 4 - 20 * r2 ^ 5 * D ^ 3 * r3 ^ 5 + 328 * r2 ^ 4 * D ^ 5 * r3 ^ 4 - 27 * r2 ^ 4 * D ^ 3 * r3 ^ 6 - 6724 * r2 ^ 3 * D ^ 7 * r3 ^ 3 + 820 * r2 ^ 3 * D ^ 5 * r3 ^ 5 - 20 * r2 ^ 3 * D ^ 3 * r3 ^ 7 - 35301 * r2 ^ 2 * D ^ 7 * r3 ^ 4 + 1107 * r2 ^ 2 * D ^ 5 * r3 ^ 6 - 8 * r2 ^ 2 * D ^ 3 * r3 ^ 8 + 275684 * r2 * D ^ 9 * r3 ^ 3 - 40344 * r2 * D ^ 7 * r3 ^ 5 + 820 * r2 * D ^ 5 * r3 ^ 7 - 2825761 * D ^ 11 * r3 ^ 2 + 1447341 * D ^ 9 * r3 ^ 4 - 45387 * D ^ 7 * r3 ^ 6 + 328 * D ^ 5 * r3 ^ 8) * h2' + (-32 * r1 ^ 10 * D ^ 3 - 32 * r1 ^ 9 * r2 * D ^ 3 - 224 * r1 ^ 9 * D ^ 3 * r3 - 224 * r1 ^ 8 * r2 * D ^ 3 * r3 + 5248 * r1 ^ 8 * D ^ 5 - 640 * r1 ^ 8 * D ^ 3 * r3 ^ 2 + 4592 * r1 ^ 7 * r2 * D ^ 5 - 640 * r1 ^ 7 * r2 * D ^ 3 * r3 ^ 2 + 28536 * r1 ^ 7 * D ^ 5 * r3 - 960 * r1 ^ 7 * D ^ 3 * r3 ^ 3 + 23944 * r1 ^ 6 * r2 * D ^ 5 * r3 - 960 * r1 ^ 6 * r2 * D ^ 3 * r3 ^ 3 - 198358 * r1 ^ 6 * D ^ 7 + 64288 * r1 ^ 6 * D ^ 5 * r3 ^ 2 - 800 * r1 ^ 6 * D ^ 3 * r3 ^ 4 - 110946 * r1 ^ 5 * r2 * D ^ 7 + 51168 * r1 ^ 5 * r2 * D ^ 5 * r3 ^ 2 - 800 * r1 ^ 5 * r2 * D ^ 3 * r3 ^ 4 - 927912 * r1 ^ 5 * D ^ 7 * r3 + 76752 * r1 ^ 5 * D ^ 5 * r3 ^ 3 - 352 * r1 ^ 5 * D ^ 3 * r3 ^ 5 - 484128 * r1 ^ 4 * r2 * D ^ 7 * r3 + 57072 * r1 ^ 4 * r2 * D ^ 5 * r3 ^ 3 - 352 * r1 ^ 4 * r2 * D ^ 3 * r3 ^ 5 + 1860867 * r1 ^ 4 * D ^ 9 - 1734792 * r1 ^ 4 * D ^ 7 * r3 ^ 2 + 51168 * r1 ^ 4 * D ^ 5 * r3 ^ 4 - 64 * r1 ^ 4 * D ^ 3 * r3 ^ 6 + 413526 * r1 ^ 3 * r2 * D ^ 9 - 820328 * r1 ^ 3 * r2 * D ^ 7 * r3 ^ 2 + 34768 * r1 ^ 3 * r2 * D ^ 5 * r3 ^ 4 - 64 * r1 ^ 3 * r2 * D ^ 3 * r3 ^ 6 + 7029942 * r1 ^ 3 * D ^ 9 * r3 - 1633932 * r1 ^ 3 * D ^ 7 * r3 ^ 3 + 18040 * r1 ^ 3 * D ^ 5 * r3 ^ 5 + 1102736 * r1 ^ 2 * r2 * D ^ 9 * r3 - 665676 * r1 ^ 2 * r2 * D ^ 7 * r3 ^ 3 + 10824 * r1 ^ 2 * r2 * D ^ 5 * r3 ^ 5 + 9786782 * r1 ^ 2 * D ^ 9 * r3 ^ 2 - 796794 * r1 ^ 2 * D ^ 7 * r3 ^ 4 + 2624 * r1 ^ 2 * D ^ 5 * r3 ^ 6 + 964894 * r1 * r2 * D ^ 9 * r3 ^ 2 - 252150 * r1 * r2 * D ^ 7 * r3 ^ 4 + 1312 * r1 * r2 * D ^ 5 * r3 ^ 6 - 5651522 * r1 * D ^ 11 * r3 + 5927206 * r1 * D ^ 9 * r3 ^ 3 - 181548 * r1 * D ^ 7 * r3 ^ 5 + 275684 * r2 * D ^ 9 * r3 ^ 3 - 33620 * r2 * D ^ 7 * r3 ^ 5 - 115856201 * D ^ 13 - 5651522 * D ^ 11 * r3 ^ 2 + 1309499 * D ^ 9 * r3 ^ 4 - 13448 * D ^ 7 * r3 ^ 6) * h3

end TDLean.Millennium.BSD.CF41
