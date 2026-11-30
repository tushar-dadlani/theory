import TDLean.Millennium.BSD800DescentCF2

/-!
# `y² = x³ − 25x`: the group law on integer triples, choice-free

The formulas of the group law as explicit integer maps on weighted triples `(a, b, d)`
(`x = a/d²`, `y = b/d³`), and the polynomial identities behind the descent:

* `dbl800` (`R ↦ 2R`), `trT800 k` (`R ↦ R + Tₖ` for the 2-torsion points `T₁ = (0, 0)`,
  `T₂ = (5, 0)`, `T₃ = (−5, 0)`; `trT800 0 = id`), `addS1_800` (`R ↦ R + S₁`, `S₁ = (25/4, 75/8)`),
  and `nG800 α β δ`, `eG800 α δ` (`x(R + S) = nG/eG²` for `S = (α/δ², β/δ³)`);
* `onc_*`: the formulas map the curve to itself;
* `eqv_dbl800`, `eqv_addS1_800`: they respect `Eqv800` (weighted homogeneity);
* **`mob800`**: `x(2(R + T)) = x(2R)` (a ring identity);
* **`assoc800`**: `x((R + Tₖ) + S₁) = x(R + Sₖ)` with `Sₖ = Tₖ + S₁ ∈ {P, S₂, S₃}`
  (`sPt800 k`, a ring identity);
* **`halve800`**: if `a = r₁²` and `a − 5d² = r₂²` (and `b ≠ 0`), then `(a, b, d)` is the double of
  the explicit triple `((r₁ + r₂)(r₁ + r₃), (r₁ + r₂)(r₁ + r₃)(r₂ + r₃), d)`, `r₃ = b/(r₁r₂)`;
* **`half_data800`**: for `R₀ = (m², 5mnw, d)` with `m² − 5d² = 5n²`, `w² = n² + 2d²`, the point
  `R₀ + S₁` has `a = (5(3md − 10nw))²` and `a − 5d² = (5(15nd − 2mw))²` (the line identity).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF800

/-- Numerator of `x(R + S)`, `S = (α/δ², β/δ³)`. -/
def nG800 (α β δ : ℤ) (t : Tr800) : ℤ :=
  (t.a * α - 25 * t.d ^ 2 * δ ^ 2) * (t.a * δ ^ 2 + α * t.d ^ 2) - 2 * t.b * β * t.d * δ

/-- `x(R + S) = nG/eG²`. -/
def eG800 (α δ : ℤ) (t : Tr800) : ℤ := t.a * δ ^ 2 - α * t.d ^ 2

/-- Doubling. -/
def dbl800 (t : Tr800) : Tr800 :=
  ⟨(t.a ^ 2 + 25 * t.d ^ 4) ^ 2,
    -((3 * t.a ^ 2 - 25 * t.d ^ 4) * ((t.a ^ 2 + 25 * t.d ^ 4) ^ 2 - 4 * t.a * t.b ^ 2) + 8 * t.b ^ 4),
    2 * t.b * t.d⟩

/-- Translation by `T₁, T₂, T₃` (and the identity for `k = 0`). -/
def trT800 : ℕ → Tr800 → Tr800
  | 1, t => ⟨nG800 0 0 1 t, 25 * t.a * t.b * t.d, eG800 0 1 t⟩
  | 2, t => ⟨nG800 5 0 1 t, -50 * t.b * t.d * (t.a - 5 * t.d ^ 2), eG800 5 1 t⟩
  | 3, t => ⟨nG800 (-5) 0 1 t, -50 * t.b * t.d * (t.a + 5 * t.d ^ 2), eG800 (-5) 1 t⟩
  | _, t => t

/-- Addition of `S₁ = (25/4, 75/8)`. -/
def addS1_800 (t : Tr800) : Tr800 :=
  ⟨nG800 25 75 2 t,
    600 * t.a ^ 3 + 11250 * t.a ^ 2 * t.d ^ 2 - 5900 * t.a * t.b * t.d - 45000 * t.a * t.d ^ 4 +
      14375 * t.b * t.d ^ 3 - 93750 * t.d ^ 6,
    eG800 25 2 t⟩

/-- `S₁, P = S₁ + T₁, S₂ = S₁ + T₂, S₃ = S₁ + T₃`. -/
def sPt800 : ℕ → Tr800
  | 1 => ⟨-4, 6, 1⟩
  | 2 => ⟨45, -300, 1⟩
  | 3 => ⟨-5, -100, 3⟩
  | _ => ⟨25, 75, 2⟩

/-- The point `(nG/eG², ·)` of `R + S` (only its `x`-coordinate is used). -/
def xS800 (s t : Tr800) : Tr800 := ⟨nG800 s.a s.b s.d t, 0, eG800 s.a s.d t⟩

theorem lt4_800 {k : ℕ} (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

/-! ## The formulas preserve the curve -/

theorem a_ne_of_b800 {t : Tr800} (h : OnC800 t) (hb : t.b ≠ 0) :
    t.a ≠ 0 ∧ t.a - 5 * t.d ^ 2 ≠ 0 ∧ t.a + 5 * t.d ^ 2 ≠ 0 := by
  have e : t.b ^ 2 = t.a * ((t.a - 5 * t.d ^ 2) * (t.a + 5 * t.d ^ 2)) := by rw [h.1]; ring
  have hb2 := pow_ne_zero800 hb 2
  refine ⟨fun h0 => hb2 (by rw [e, h0]; ring), fun h0 => hb2 (by rw [e, h0]; ring),
    fun h0 => hb2 (by rw [e, h0]; ring)⟩

theorem onc_dbl800 {t : Tr800} (h : OnC800 t) (hb : t.b ≠ 0) : OnC800 (dbl800 t) := by
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hb', hd⟩ := h
  simp only at hb hb' hd
  refine ⟨?_, ?_⟩
  · simp only [dbl800]
    linear_combination (-8 * a ^ 9 - 800 * a ^ 7 * d ^ 4 + 64 * a ^ 6 * b ^ 2 - 30000 * a ^ 5 * d ^ 8 + 3200 * a ^ 4 * b ^ 2 * d ^ 4 - 128 * a ^ 3 * b ^ 4 - 500000 * a ^ 3 * d ^ 12 + 40000 * a ^ 2 * b ^ 2 * d ^ 8 - 3125000 * a * d ^ 16 + 64 * b ^ 6) * hb'
  · simp only [dbl800]
    exact Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd

theorem onc_tr800 {t : Tr800} (h : OnC800 t) (hb : t.b ≠ 0) {k : ℕ} (hk : k < 4) :
    OnC800 (trT800 k t) ∧ (trT800 k t).b ≠ 0 := by
  obtain ⟨h0, h5, h5'⟩ := a_ne_of_b800 h hb
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hb', hd⟩ := h
  simp only at hb hb' hd h0 h5 h5'
  rcases lt4_800 hk with rfl | rfl | rfl | rfl
  · exact ⟨⟨hb', hd⟩, hb⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [trT800, nG800, eG800]
    · linear_combination (625 * a ^ 2 * d ^ 2) * hb'
    · exact fun h' => h0 (by linear_combination h')
    · exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) h0) hb) hd
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [trT800, nG800, eG800]
    · linear_combination (2500 * a ^ 2 * d ^ 2 - 25000 * a * d ^ 4 + 62500 * d ^ 6) * hb'
    · exact fun h' => h5 (by linear_combination h')
    · exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd) h5
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [trT800, nG800, eG800]
    · linear_combination (2500 * a ^ 2 * d ^ 2 + 25000 * a * d ^ 4 + 62500 * d ^ 6) * hb'
    · exact fun h' => h5' (by linear_combination h')
    · exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd) h5'

theorem onc_addS1_800 {t : Tr800} (h : OnC800 t) (hE : eG800 25 2 t ≠ 0) :
    OnC800 (addS1_800 t) := by
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hb, hd⟩ := h
  simp only at hb hd
  refine ⟨?_, hE⟩
  simp only [addS1_800, nG800, eG800]
  linear_combination (7810000 * a ^ 2 * d ^ 2 - 230375000 * a * d ^ 4 + 27000000 * b * d ^ 3 + 881640625 * d ^ 6) * hb

/-! ## Weighted homogeneity -/

theorem hom_dbl800 (μ : ℤ) (s : Tr800) : Eqv800 (dbl800 s) (dbl800 (scale800 μ s)) := by
  constructor <;> simp only [dbl800, scale800] <;> ring

theorem hom_addS1_800 (μ : ℤ) (s : Tr800) : Eqv800 (addS1_800 s) (addS1_800 (scale800 μ s)) := by
  constructor <;> simp only [addS1_800, nG800, eG800, scale800] <;> ring

theorem eqv_dbl800 {t t' : Tr800} (h : Eqv800 t t') (hb : t.b ≠ 0) (hd : t.d ≠ 0)
    (hd' : t'.d ≠ 0) : Eqv800 (dbl800 t) (dbl800 t') := by
  refine eqv_map800 dbl800 hom_dbl800 h ?_
  simp only [dbl800, scale800]
  exact Int.mul_ne_zero (Int.mul_ne_zero (by decide) (Int.mul_ne_zero (pow_ne_zero800 hd' 3) hb))
    (Int.mul_ne_zero hd' hd)

theorem eqv_addS1_800 {t t' : Tr800} (h : Eqv800 t t') (hE : eG800 25 2 t ≠ 0)
    (hd' : t'.d ≠ 0) : Eqv800 (addS1_800 t) (addS1_800 t') := by
  refine eqv_map800 addS1_800 hom_addS1_800 h ?_
  have key : (addS1_800 (scale800 t'.d t)).d = t'.d ^ 2 * eG800 25 2 t := by
    simp only [addS1_800, eG800, scale800]; ring
  rw [key]
  exact Int.mul_ne_zero (pow_ne_zero800 hd' 2) hE

/-! ## `x(2(R + T)) = x(2R)` and associativity in `x` -/

/-- **`x(2(R + Tₖ)) = x(2R)`.** -/
theorem mob800 (t : Tr800) {k : ℕ} (hk : k < 4) : XE800 (dbl800 (trT800 k t)) (dbl800 t) := by
  rcases lt4_800 hk with rfl | rfl | rfl | rfl
  · exact rfl
  all_goals (unfold XE800; simp only [dbl800, trT800, nG800, eG800]; ring)

/-- **`x((R + Tₖ) + S₁) = x(R + Sₖ)`**, `Sₖ = Tₖ + S₁`. -/
theorem assoc800 (t : Tr800) {k : ℕ} (hk : k < 4) :
    XE800 (addS1_800 (trT800 k t)) (xS800 (sPt800 k) t) := by
  rcases lt4_800 hk with rfl | rfl | rfl | rfl
  all_goals (unfold XE800; simp only [addS1_800, trT800, xS800, sPt800, nG800, eG800]; try ring)

/-! ## Halving -/

/-- **Halving**: `a = r₁²`, `a − 5d² = r₂²`, `b ≠ 0` ⇒ `(a, b, d) = 2R'`. -/
theorem halve800 {Q : Tr800} (hQ : OnC800 Q) {r1 r2 : ℤ} (h1 : Q.a = r1 ^ 2)
    (h2 : Q.a - 5 * Q.d ^ 2 = r2 ^ 2) (hb : Q.b ≠ 0) :
    ∃ R, OnC800 R ∧ R.b ≠ 0 ∧ Eqv800 (dbl800 R) Q := by
  obtain ⟨A, B, D⟩ := Q
  obtain ⟨hc, hD⟩ := hQ
  simp only at h1 h2 hb hc hD
  have e : B ^ 2 = (r1 * r2) ^ 2 * (A + 5 * D ^ 2) := by
    linear_combination hc + (A + 5 * D ^ 2) * (A - 5 * D ^ 2) * h1 + (A + 5 * D ^ 2) * r1 ^ 2 * h2
  obtain ⟨r3, hr3⟩ : r1 * r2 ∣ B := dvd_of_sq_dvd800 ⟨A + 5 * D ^ 2, e⟩
  have h12 : r1 * r2 ≠ 0 := by intro h0; apply hb; rw [hr3, h0, Int.zero_mul]
  have h3 : r3 ^ 2 = r1 ^ 2 + 5 * D ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 h12 2)
    rw [hr3] at e
    linear_combination e + (r1 * r2) ^ 2 * h1
  have h2' : r2 ^ 2 = r1 ^ 2 - 5 * D ^ 2 := by linear_combination -h2 + h1
  have hD2 := sq_pos800 hD
  have n12 : r1 + r2 ≠ 0 := by
    intro h0
    have : r2 = -r1 := by linear_combination h0
    rw [this] at h2'
    have : 5 * D ^ 2 = 0 := by linear_combination h2'
    omega
  have n13 : r1 + r3 ≠ 0 := by
    intro h0
    have : r3 = -r1 := by linear_combination h0
    rw [this] at h3
    have : 5 * D ^ 2 = 0 := by linear_combination -h3
    omega
  have n23 : r2 + r3 ≠ 0 := by
    intro h0
    have : r3 = -r2 := by linear_combination h0
    rw [this] at h3
    have : 10 * D ^ 2 = 0 := by linear_combination h2' - h3
    omega
  refine ⟨⟨(r1 + r2) * (r1 + r3), (r1 + r2) * (r1 + r3) * (r2 + r3), D⟩, ⟨?_, hD⟩, ?_, ?_⟩
  · simp only
    linear_combination (r1 ^ 3 * r2 - r1 ^ 3 * r3 + r1 ^ 2 * r2 ^ 2 + 3 * r1 ^ 2 * r2 * r3 + r1 ^ 2 * r3 ^ 2 - 5 * r1 ^ 2 * D ^ 2 + 2 * r1 * r2 ^ 2 * r3 + 3 * r1 * r2 * r3 ^ 2 + 3 * r1 * r3 ^ 3 - 10 * r1 * r3 * D ^ 2 + r2 ^ 2 * r3 ^ 2 + r2 * r3 ^ 3 + r3 ^ 4 - 25 * D ^ 4) * h2' + (r1 ^ 4 + 2 * r1 ^ 3 * r2 + 4 * r1 ^ 3 * r3 + r1 ^ 2 * r2 ^ 2 + 4 * r1 ^ 2 * r2 * r3 + 2 * r1 ^ 2 * r3 ^ 2 + 2 * r1 * r2 * r3 ^ 2 - 5 * r1 * r2 * D ^ 2 - 15 * r1 * r3 * D ^ 2 - 5 * r2 ^ 2 * D ^ 2 - 5 * r2 * r3 * D ^ 2 - 5 * r3 ^ 2 * D ^ 2 - 25 * D ^ 4) * h3
  · exact Int.mul_ne_zero (Int.mul_ne_zero n12 n13) n23
  · rw [h1, hr3]
    constructor <;> simp only [dbl800]
    · linear_combination (r1 ^ 6 * D ^ 2 - 4 * r1 ^ 5 * r2 * D ^ 2 - 3 * r1 ^ 4 * r2 ^ 2 * D ^ 2 - 8 * r1 ^ 4 * r2 * r3 * D ^ 2 - 3 * r1 ^ 4 * r3 ^ 2 * D ^ 2 + 15 * r1 ^ 4 * D ^ 4 - 4 * r1 ^ 3 * r2 ^ 2 * r3 * D ^ 2 + 20 * r1 ^ 3 * r3 * D ^ 4 + 2 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * D ^ 2 + 8 * r1 ^ 2 * r2 * r3 ^ 3 * D ^ 2 + 2 * r1 ^ 2 * r3 ^ 4 * D ^ 2 + 4 * r1 * r2 ^ 2 * r3 ^ 3 * D ^ 2 + 4 * r1 * r2 * r3 ^ 4 * D ^ 2 + r2 ^ 2 * r3 ^ 4 * D ^ 2 + 25 * r3 ^ 2 * D ^ 6) * h2' + (-2 * r1 ^ 6 * D ^ 2 - 4 * r1 ^ 5 * r3 * D ^ 2 + 2 * r1 ^ 4 * r2 ^ 2 * D ^ 2 - r1 ^ 4 * r3 ^ 2 * D ^ 2 + 4 * r1 ^ 3 * r2 ^ 2 * r3 * D ^ 2 - 20 * r1 ^ 3 * r2 * D ^ 4 + r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * D ^ 2 - 10 * r1 ^ 2 * r2 ^ 2 * D ^ 4 - 40 * r1 ^ 2 * r2 * r3 * D ^ 4 - 10 * r1 ^ 2 * r3 ^ 2 * D ^ 4 + 25 * r1 ^ 2 * D ^ 6 - 20 * r1 * r2 ^ 2 * r3 * D ^ 4 - 20 * r1 * r2 * r3 ^ 2 * D ^ 4 - 5 * r2 ^ 2 * r3 ^ 2 * D ^ 4 - 125 * D ^ 8) * h3
    · linear_combination (102 * r1 ^ 10 * D ^ 3 - 36 * r1 ^ 9 * r2 * D ^ 3 + 120 * r1 ^ 9 * r3 * D ^ 3 - 257 * r1 ^ 8 * r2 ^ 2 * D ^ 3 - 228 * r1 ^ 8 * r2 * r3 * D ^ 3 - 201 * r1 ^ 8 * r3 ^ 2 * D ^ 3 + 1560 * r1 ^ 8 * D ^ 5 - 174 * r1 ^ 7 * r2 ^ 3 * D ^ 3 - 216 * r1 ^ 7 * r2 ^ 2 * r3 * D ^ 3 - 66 * r1 ^ 7 * r2 * r3 ^ 2 * D ^ 3 + 970 * r1 ^ 7 * r2 * D ^ 5 - 66 * r1 ^ 7 * r3 ^ 3 * D ^ 3 + 1750 * r1 ^ 7 * r3 * D ^ 5 - 47 * r1 ^ 6 * r2 ^ 4 * D ^ 3 - 64 * r1 ^ 6 * r2 ^ 3 * r3 * D ^ 3 + 392 * r1 ^ 6 * r2 ^ 2 * r3 ^ 2 * D ^ 3 + 275 * r1 ^ 6 * r2 ^ 2 * D ^ 5 + 540 * r1 ^ 6 * r2 * r3 ^ 3 * D ^ 3 + 860 * r1 ^ 6 * r2 * r3 * D ^ 5 + 392 * r1 ^ 6 * r3 ^ 4 * D ^ 3 + 4650 * r1 ^ 6 * D ^ 7 - 20 * r1 ^ 5 * r2 ^ 5 * D ^ 3 - 102 * r1 ^ 5 * r2 ^ 4 * r3 * D ^ 3 + 138 * r1 ^ 5 * r2 ^ 3 * r3 ^ 2 * D ^ 3 + 100 * r1 ^ 5 * r2 ^ 3 * D ^ 5 + 426 * r1 ^ 5 * r2 ^ 2 * r3 ^ 3 * D ^ 3 + 670 * r1 ^ 5 * r2 ^ 2 * r3 * D ^ 5 + 426 * r1 ^ 5 * r2 * r3 ^ 4 * D ^ 3 + 3150 * r1 ^ 5 * r2 * D ^ 7 + 138 * r1 ^ 5 * r3 ^ 5 * D ^ 3 - 3450 * r1 ^ 5 * r3 * D ^ 7 - 8 * r1 ^ 4 * r2 ^ 6 * D ^ 3 - 108 * r1 ^ 4 * r2 ^ 5 * r3 * D ^ 3 - 277 * r1 ^ 4 * r2 ^ 4 * r3 ^ 2 * D ^ 3 + 40 * r1 ^ 4 * r2 ^ 4 * D ^ 5 - 312 * r1 ^ 4 * r2 ^ 3 * r3 ^ 3 * D ^ 3 + 540 * r1 ^ 4 * r2 ^ 3 * r3 * D ^ 5 - 318 * r1 ^ 4 * r2 ^ 2 * r3 ^ 4 * D ^ 3 + 7700 * r1 ^ 4 * r2 ^ 2 * D ^ 7 - 312 * r1 ^ 4 * r2 * r3 ^ 5 * D ^ 3 + 7300 * r1 ^ 4 * r2 * r3 * D ^ 7 - 277 * r1 ^ 4 * r3 ^ 6 * D ^ 3 + 1400 * r1 ^ 4 * r3 ^ 2 * D ^ 7 - 44500 * r1 ^ 4 * D ^ 9 - 32 * r1 ^ 3 * r2 ^ 6 * r3 * D ^ 3 - 224 * r1 ^ 3 * r2 ^ 5 * r3 ^ 2 * D ^ 3 - 516 * r1 ^ 3 * r2 ^ 4 * r3 ^ 3 * D ^ 3 + 160 * r1 ^ 3 * r2 ^ 4 * r3 * D ^ 5 - 742 * r1 ^ 3 * r2 ^ 3 * r3 ^ 4 * D ^ 3 + 5500 * r1 ^ 3 * r2 ^ 3 * D ^ 7 - 742 * r1 ^ 3 * r2 ^ 2 * r3 ^ 5 * D ^ 3 + 11300 * r1 ^ 3 * r2 ^ 2 * r3 * D ^ 7 - 516 * r1 ^ 3 * r2 * r3 ^ 6 * D ^ 3 + 12750 * r1 ^ 3 * r2 * r3 ^ 2 * D ^ 7 - 27500 * r1 ^ 3 * r2 * D ^ 9 - 224 * r1 ^ 3 * r3 ^ 7 * D ^ 3 + 12750 * r1 ^ 3 * r3 ^ 3 * D ^ 7 - 60500 * r1 ^ 3 * r3 * D ^ 9 - 48 * r1 ^ 2 * r2 ^ 6 * r3 ^ 2 * D ^ 3 - 224 * r1 ^ 2 * r2 ^ 5 * r3 ^ 3 * D ^ 3 - 449 * r1 ^ 2 * r2 ^ 4 * r3 ^ 4 * D ^ 3 + 1200 * r1 ^ 2 * r2 ^ 4 * D ^ 7 - 564 * r1 ^ 2 * r2 ^ 3 * r3 ^ 5 * D ^ 3 + 5300 * r1 ^ 2 * r2 ^ 3 * r3 * D ^ 7 - 449 * r1 ^ 2 * r2 ^ 2 * r3 ^ 6 * D ^ 3 + 8975 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * D ^ 7 - 6000 * r1 ^ 2 * r2 ^ 2 * D ^ 9 - 224 * r1 ^ 2 * r2 * r3 ^ 7 * D ^ 3 + 9700 * r1 ^ 2 * r2 * r3 ^ 3 * D ^ 7 - 26500 * r1 ^ 2 * r2 * r3 * D ^ 9 - 48 * r1 ^ 2 * r3 ^ 8 * D ^ 3 + 8975 * r1 ^ 2 * r3 ^ 4 * D ^ 7 - 200000 * r1 ^ 2 * D ^ 11 - 32 * r1 * r2 ^ 6 * r3 ^ 3 * D ^ 3 - 108 * r1 * r2 ^ 5 * r3 ^ 4 * D ^ 3 - 182 * r1 * r2 ^ 4 * r3 ^ 5 * D ^ 3 + 800 * r1 * r2 ^ 4 * r3 * D ^ 7 - 182 * r1 * r2 ^ 3 * r3 ^ 6 * D ^ 3 + 2400 * r1 * r2 ^ 3 * r3 ^ 2 * D ^ 7 - 108 * r1 * r2 ^ 2 * r3 ^ 7 * D ^ 3 + 3150 * r1 * r2 ^ 2 * r3 ^ 3 * D ^ 7 - 4000 * r1 * r2 ^ 2 * r3 * D ^ 9 - 32 * r1 * r2 * r3 ^ 8 * D ^ 3 + 3150 * r1 * r2 * r3 ^ 4 * D ^ 7 - 60000 * r1 * r2 * D ^ 11 + 2400 * r1 * r3 ^ 5 * D ^ 7 - 60000 * r1 * r3 * D ^ 11 - 8 * r2 ^ 6 * r3 ^ 4 * D ^ 3 - 20 * r2 ^ 5 * r3 ^ 5 * D ^ 3 - 27 * r2 ^ 4 * r3 ^ 6 * D ^ 3 + 200 * r2 ^ 4 * r3 ^ 2 * D ^ 7 - 20 * r2 ^ 3 * r3 ^ 7 * D ^ 3 + 400 * r2 ^ 3 * r3 ^ 3 * D ^ 7 - 8 * r2 ^ 2 * r3 ^ 8 * D ^ 3 + 350 * r2 ^ 2 * r3 ^ 4 * D ^ 7 - 5000 * r2 ^ 2 * D ^ 11 + 400 * r2 * r3 ^ 5 * D ^ 7 - 10000 * r2 * r3 * D ^ 11 + 200 * r3 ^ 6 * D ^ 7 - 9375 * r3 ^ 2 * D ^ 11 + 25000 * D ^ 13) * h2' + (-99 * r1 ^ 10 * D ^ 3 + 54 * r1 ^ 9 * r2 * D ^ 3 - 102 * r1 ^ 9 * r3 * D ^ 3 + 392 * r1 ^ 8 * r2 ^ 2 * D ^ 3 + 312 * r1 ^ 8 * r2 * r3 * D ^ 3 + 135 * r1 ^ 8 * r3 ^ 2 * D ^ 3 - 555 * r1 ^ 8 * D ^ 5 + 138 * r1 ^ 7 * r2 ^ 3 * D ^ 3 + 426 * r1 ^ 7 * r2 ^ 2 * r3 * D ^ 3 + 210 * r1 ^ 7 * r2 * r3 ^ 2 * D ^ 3 - 1420 * r1 ^ 7 * r2 * D ^ 5 - 36 * r1 ^ 7 * r3 ^ 3 * D ^ 3 - 640 * r1 ^ 7 * r3 * D ^ 5 - 277 * r1 ^ 6 * r2 ^ 4 * D ^ 3 - 312 * r1 ^ 6 * r2 ^ 3 * r3 * D ^ 3 - 318 * r1 ^ 6 * r2 ^ 2 * r3 ^ 2 * D ^ 3 - 1960 * r1 ^ 6 * r2 ^ 2 * D ^ 5 - 376 * r1 ^ 6 * r2 * r3 ^ 3 * D ^ 3 - 3560 * r1 ^ 6 * r2 * r3 * D ^ 5 - 324 * r1 ^ 6 * r3 ^ 4 * D ^ 3 - 2235 * r1 ^ 6 * r3 ^ 2 * D ^ 5 + 6050 * r1 ^ 6 * D ^ 7 - 224 * r1 ^ 5 * r2 ^ 5 * D ^ 3 - 516 * r1 ^ 5 * r2 ^ 4 * r3 * D ^ 3 - 742 * r1 ^ 5 * r2 ^ 3 * r3 ^ 2 * D ^ 3 - 690 * r1 ^ 5 * r2 ^ 3 * D ^ 5 - 742 * r1 ^ 5 * r2 ^ 2 * r3 ^ 3 * D ^ 3 - 2130 * r1 ^ 5 * r2 ^ 2 * r3 * D ^ 5 - 618 * r1 ^ 5 * r2 * r3 ^ 4 * D ^ 3 - 2800 * r1 ^ 5 * r2 * r3 ^ 2 * D ^ 5 + 9300 * r1 ^ 5 * r2 * D ^ 7 - 244 * r1 ^ 5 * r3 ^ 5 * D ^ 3 - 790 * r1 ^ 5 * r3 ^ 3 * D ^ 5 + 15900 * r1 ^ 5 * r3 * D ^ 7 - 48 * r1 ^ 4 * r2 ^ 6 * D ^ 3 - 224 * r1 ^ 4 * r2 ^ 5 * r3 * D ^ 3 - 449 * r1 ^ 4 * r2 ^ 4 * r3 ^ 2 * D ^ 3 + 1385 * r1 ^ 4 * r2 ^ 4 * D ^ 5 - 564 * r1 ^ 4 * r2 ^ 3 * r3 ^ 3 * D ^ 3 + 1560 * r1 ^ 4 * r2 ^ 3 * r3 * D ^ 5 - 449 * r1 ^ 4 * r2 ^ 2 * r3 ^ 4 * D ^ 3 + 1590 * r1 ^ 4 * r2 ^ 2 * r3 ^ 2 * D ^ 5 + 8975 * r1 ^ 4 * r2 ^ 2 * D ^ 7 - 332 * r1 ^ 4 * r2 * r3 ^ 5 * D ^ 3 + 1020 * r1 ^ 4 * r2 * r3 ^ 3 * D ^ 5 + 17000 * r1 ^ 4 * r2 * r3 * D ^ 7 - 56 * r1 ^ 4 * r3 ^ 6 * D ^ 3 + 1345 * r1 ^ 4 * r3 ^ 4 * D ^ 5 + 16675 * r1 ^ 4 * r3 ^ 2 * D ^ 7 + 37500 * r1 ^ 4 * D ^ 9 - 32 * r1 ^ 3 * r2 ^ 6 * r3 * D ^ 3 - 108 * r1 ^ 3 * r2 ^ 5 * r3 ^ 2 * D ^ 3 + 1120 * r1 ^ 3 * r2 ^ 5 * D ^ 5 - 182 * r1 ^ 3 * r2 ^ 4 * r3 ^ 3 * D ^ 3 + 2580 * r1 ^ 3 * r2 ^ 4 * r3 * D ^ 5 - 182 * r1 ^ 3 * r2 ^ 3 * r3 ^ 4 * D ^ 3 + 3710 * r1 ^ 3 * r2 ^ 3 * r3 ^ 2 * D ^ 5 + 2400 * r1 ^ 3 * r2 ^ 3 * D ^ 7 - 108 * r1 ^ 3 * r2 ^ 2 * r3 ^ 5 * D ^ 3 + 3710 * r1 ^ 3 * r2 ^ 2 * r3 ^ 3 * D ^ 5 + 3150 * r1 ^ 3 * r2 ^ 2 * r3 * D ^ 7 - 64 * r1 ^ 3 * r2 * r3 ^ 6 * D ^ 3 + 2420 * r1 ^ 3 * r2 * r3 ^ 4 * D ^ 5 + 14450 * r1 ^ 3 * r2 * r3 ^ 2 * D ^ 7 - 3250 * r1 ^ 3 * r2 * D ^ 9 + 1120 * r1 ^ 3 * r3 ^ 5 * D ^ 5 + 7900 * r1 ^ 3 * r3 ^ 3 * D ^ 7 - 36250 * r1 ^ 3 * r3 * D ^ 9 - 8 * r1 ^ 2 * r2 ^ 6 * r3 ^ 2 * D ^ 3 + 240 * r1 ^ 2 * r2 ^ 6 * D ^ 5 - 20 * r1 ^ 2 * r2 ^ 5 * r3 ^ 3 * D ^ 3 + 1120 * r1 ^ 2 * r2 ^ 5 * r3 * D ^ 5 - 27 * r1 ^ 2 * r2 ^ 4 * r3 ^ 4 * D ^ 3 + 2245 * r1 ^ 2 * r2 ^ 4 * r3 ^ 2 * D ^ 5 + 200 * r1 ^ 2 * r2 ^ 4 * D ^ 7 - 20 * r1 ^ 2 * r2 ^ 3 * r3 ^ 5 * D ^ 3 + 2820 * r1 ^ 2 * r2 ^ 3 * r3 ^ 3 * D ^ 5 + 400 * r1 ^ 2 * r2 ^ 3 * r3 * D ^ 7 - 8 * r1 ^ 2 * r2 ^ 2 * r3 ^ 6 * D ^ 3 + 2245 * r1 ^ 2 * r2 ^ 2 * r3 ^ 4 * D ^ 5 + 350 * r1 ^ 2 * r2 ^ 2 * r3 ^ 2 * D ^ 7 - 44875 * r1 ^ 2 * r2 ^ 2 * D ^ 9 + 1120 * r1 ^ 2 * r2 * r3 ^ 5 * D ^ 5 + 5700 * r1 ^ 2 * r2 * r3 ^ 3 * D ^ 7 - 22000 * r1 ^ 2 * r2 * r3 * D ^ 9 + 240 * r1 ^ 2 * r3 ^ 6 * D ^ 5 + 1400 * r1 ^ 2 * r3 ^ 4 * D ^ 7 - 38875 * r1 ^ 2 * r3 ^ 2 * D ^ 9 - 209375 * r1 ^ 2 * D ^ 11 + 160 * r1 * r2 ^ 6 * r3 * D ^ 5 + 540 * r1 * r2 ^ 5 * r3 ^ 2 * D ^ 5 + 910 * r1 * r2 ^ 4 * r3 ^ 3 * D ^ 5 + 910 * r1 * r2 ^ 3 * r3 ^ 4 * D ^ 5 - 12000 * r1 * r2 ^ 3 * D ^ 9 + 540 * r1 * r2 ^ 2 * r3 ^ 5 * D ^ 5 - 15750 * r1 * r2 ^ 2 * r3 * D ^ 9 + 160 * r1 * r2 * r3 ^ 6 * D ^ 5 + 800 * r1 * r2 * r3 ^ 4 * D ^ 7 - 11750 * r1 * r2 * r3 ^ 2 * D ^ 9 - 60000 * r1 * r2 * D ^ 11 - 12000 * r1 * r3 ^ 3 * D ^ 9 - 60000 * r1 * r3 * D ^ 11 + 40 * r2 ^ 6 * r3 ^ 2 * D ^ 5 + 100 * r2 ^ 5 * r3 ^ 3 * D ^ 5 + 135 * r2 ^ 4 * r3 ^ 4 * D ^ 5 - 1000 * r2 ^ 4 * D ^ 9 + 100 * r2 ^ 3 * r3 ^ 5 * D ^ 5 - 2000 * r2 ^ 3 * r3 * D ^ 9 + 40 * r2 ^ 2 * r3 ^ 6 * D ^ 5 - 1750 * r2 ^ 2 * r3 ^ 2 * D ^ 9 - 2000 * r2 * r3 ^ 3 * D ^ 9 - 10000 * r2 * r3 * D ^ 11 - 1000 * r3 ^ 4 * D ^ 9 - 5000 * r3 ^ 2 * D ^ 11 + 21875 * D ^ 13) * h3

/-- **The halving data of `R₀ + S₁`** (the line identity, specialised). -/
theorem half_data800 {m n w d : ℤ} (hm : m ^ 2 = 5 * n ^ 2 + 5 * d ^ 2)
    (hw : w ^ 2 = n ^ 2 + 2 * d ^ 2) :
    (addS1_800 ⟨m ^ 2, 5 * m * n * w, d⟩).a = (5 * (3 * m * d - 10 * n * w)) ^ 2 ∧
      (addS1_800 ⟨m ^ 2, 5 * m * n * w, d⟩).a - 5 * (addS1_800 ⟨m ^ 2, 5 * m * n * w, d⟩).d ^ 2 =
        (5 * (15 * n * d - 2 * m * w)) ^ 2 := by
  simp only [addS1_800, nG800, eG800]
  constructor
  · linear_combination (100 * m ^ 2 + 500 * n ^ 2 + 500 * d ^ 2) * hm + (-2500 * n ^ 2) * hw
  · linear_combination (20 * m ^ 2 + 100 * n ^ 2 - 100 * w ^ 2 + 1325 * d ^ 2) * hm + (-500 * n ^ 2 - 500 * d ^ 2) * hw

end TDLean.Millennium.BSD.CF800
