import TDLean.Audit.BridgeBSDp5Curve
import TDLean.Millennium.BSDp5Desc3

/-!
# `E_p`: points as integer triples, naive heights, finiteness (classical)

A rational point `(x, y)` of `y² = x³ − p²x` is `x = a/d²`, `y = b/d³` for a *reduced* triple
(`RedP p t`: `b² = a³ − p²ad⁴`, `d > 0`, `gcd(a, d) = 1`) (`exists_red`). We fix one such triple
`tr R` per point and set `H R = max(|a|, d²)`.

* `add_trip`, `dbl_trip`: the triple of `R + S`, `2R` has the `x`-coordinate of the integer
  formulas `xSP`, `xDP` of `Millennium/BSDp5Desc3`;
* **`finite_H_le`**: finitely many points of height `≤ B`.

Classical.
-/

namespace TDLean.Audit.BridgeBSDp5

open WeierstrassCurve WeierstrassCurve.Affine
open TDLean.Millennium.BSD.CF800 (Tr800 Eqv800 XE800 ht800 eG800)
open TDLean.Millennium.BSD.CFp5
open TDLean.Audit.BridgeBSDpRank (Ep)

variable {p : ℕ}

/-- `t` represents `(x, y)`: `x = a/d²`, `y = b/d³`. -/
def OnT (t : Tr800) (x y : ℚ) : Prop := x = t.a / (t.d : ℚ) ^ 2 ∧ y = t.b / (t.d : ℚ) ^ 3

theorem onCp_of {t : Tr800} {x y : ℚ} (hd : t.d ≠ 0) (h : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x)
    (ht : OnT t x y) : OnCp p t := by
  refine ⟨?_, hd⟩
  have hd' : (t.d : ℚ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨hx, hy⟩ := ht
  rw [hx, hy] at h
  field_simp at h
  exact_mod_cast (by linear_combination h :
    (t.b : ℚ) ^ 2 = (t.a : ℚ) ^ 3 - ((p : ℤ) : ℚ) ^ 2 * t.a * (t.d : ℚ) ^ 4)

theorem onT_of_eqv {t t' : Tr800} (e : Eqv800 t' t) (hd : t.d ≠ 0) (hd' : t'.d ≠ 0) {x y : ℚ}
    (ht : OnT t x y) : OnT t' x y := by
  obtain ⟨e1, e2⟩ := e
  have hq : (t.d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hq' : (t'.d : ℚ) ≠ 0 := by exact_mod_cast hd'
  have e1' : (t'.a : ℚ) * (t.d : ℚ) ^ 2 = t.a * (t'.d : ℚ) ^ 2 := by exact_mod_cast e1
  have e2' : (t'.b : ℚ) * (t.d : ℚ) ^ 3 = t.b * (t'.d : ℚ) ^ 3 := by exact_mod_cast e2
  obtain ⟨hx, hy⟩ := ht
  constructor
  · rw [hx, div_eq_div_iff (pow_ne_zero 2 hq) (pow_ne_zero 2 hq')]; linear_combination -e1'
  · rw [hy, div_eq_div_iff (pow_ne_zero 3 hq) (pow_ne_zero 3 hq')]; linear_combination -e2'

/-- **Every rational point has a reduced triple.** -/
theorem exists_red {x y : ℚ} (h : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) :
    ∃ t, RedP p t ∧ OnT t x y := by
  set n := x.num; set m := (x.den : ℤ); set u := y.num; set v := (y.den : ℤ)
  have hm : (m : ℚ) ≠ 0 := by simp [m]
  have hv : (v : ℚ) ≠ 0 := by simp [v]
  have hx : x = n / m := (Rat.num_div_den x).symm
  have hy : y = u / v := (Rat.num_div_den y).symm
  let t0 : Tr800 := ⟨n * m * v ^ 2, u * m ^ 3 * v ^ 2, m * v⟩
  have hd0 : t0.d ≠ 0 := by
    simp only [t0]; exact mul_ne_zero (by exact_mod_cast hm) (by exact_mod_cast hv)
  have ht0 : OnT t0 x y := by
    simp only [OnT, t0]; push_cast
    constructor
    · rw [hx]; field_simp
    · rw [hy]; field_simp
  obtain ⟨t, ht, e⟩ := normP (onCp_of hd0 h ht0)
  exact ⟨t, ht, onT_of_eqv e hd0 ht.1.2 ht0⟩

theorem onT_x_ne {t s : Tr800} {x₁ y₁ x₂ y₂ : ℚ} (ht : OnT t x₁ y₁) (hs : OnT s x₂ y₂)
    (htd : t.d ≠ 0) (hsd : s.d ≠ 0) (hx : x₁ ≠ x₂) : eG800 s.a s.d t ≠ 0 := by
  intro h0
  apply hx
  have h0' : (t.a : ℚ) * (s.d : ℚ) ^ 2 - s.a * (t.d : ℚ) ^ 2 = 0 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) h0
    simpa [eG800] using this
  have q1 : (t.d : ℚ) ≠ 0 := by exact_mod_cast htd
  have q2 : (s.d : ℚ) ≠ 0 := by exact_mod_cast hsd
  rw [ht.1, hs.1, div_eq_div_iff (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)]
  linear_combination h0'

/-- **The `x`-coordinate of `R + S` in triples.** -/
theorem add_trip {t s t2 : Tr800} {x₁ y₁ x₂ y₂ x₃ : ℚ} (ht : OnT t x₁ y₁) (hs : OnT s x₂ y₂)
    (htd : t.d ≠ 0) (hsd : s.d ≠ 0) (hx : x₁ ≠ x₂)
    (h3 : x₃ = ((x₁ * x₂ - (p : ℚ) ^ 2) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2)
    (ht2 : x₃ = t2.a / (t2.d : ℚ) ^ 2) (ht2d : t2.d ≠ 0) :
    XE800 t2 (xSP p s t) ∧ eG800 s.a s.d t ≠ 0 := by
  have hE := onT_x_ne ht hs htd hsd hx
  refine ⟨?_, hE⟩
  have q1 : (t.d : ℚ) ≠ 0 := by exact_mod_cast htd
  have q2 : (s.d : ℚ) ≠ 0 := by exact_mod_cast hsd
  have q3 : (t2.d : ℚ) ≠ 0 := by exact_mod_cast ht2d
  have qE : ((t.a : ℚ) * (s.d : ℚ) ^ 2 - s.a * (t.d : ℚ) ^ 2) ≠ 0 := by
    have : ((eG800 s.a s.d t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hE
    simpa [eG800] using this
  have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  unfold XE800 xSP nGP eG800
  simp only
  rw [ht.1, ht.2, hs.1, hs.2] at h3
  rw [ht2] at h3
  have key : (t2.a : ℚ) * ((t.a : ℚ) * (s.d : ℚ) ^ 2 - s.a * (t.d : ℚ) ^ 2) ^ 2 =
      (((t.a : ℚ) * s.a - ((p : ℤ) : ℚ) ^ 2 * (t.d : ℚ) ^ 2 * (s.d : ℚ) ^ 2) *
        ((t.a : ℚ) * (s.d : ℚ) ^ 2 + s.a * (t.d : ℚ) ^ 2) -
        2 * t.b * s.b * t.d * s.d) * (t2.d : ℚ) ^ 2 := by
    push_cast
    have hx'' : (t.a : ℚ) / (t.d : ℚ) ^ 2 - s.a / (s.d : ℚ) ^ 2 ≠ 0 := by
      rw [ht.1, hs.1] at hx'; exact hx'
    rw [div_eq_div_iff (pow_ne_zero 2 q3) (pow_ne_zero 2 hx'')] at h3
    field_simp at h3
    linear_combination h3
  exact_mod_cast key

/-- **The `x`-coordinate of `2R` in triples.** -/
theorem dbl_trip {t t2 : Tr800} {x y x₃ : ℚ} (ht : OnT t x y) (htd : t.d ≠ 0) (hy : y ≠ 0)
    (h3 : x₃ = (x ^ 2 + (p : ℚ) ^ 2) ^ 2 / (4 * y ^ 2))
    (ht2 : x₃ = t2.a / (t2.d : ℚ) ^ 2) (ht2d : t2.d ≠ 0) : XE800 t2 (xDP p t) := by
  have q1 : (t.d : ℚ) ≠ 0 := by exact_mod_cast htd
  have q3 : (t2.d : ℚ) ≠ 0 := by exact_mod_cast ht2d
  have qb : (t.b : ℚ) ≠ 0 := by
    intro h0; apply hy; rw [ht.2, h0, zero_div]
  unfold XE800 xDP
  simp only
  rw [ht.1, ht.2, ht2] at h3
  have key : (t2.a : ℚ) * (2 * t.b * t.d) ^ 2 =
      ((t.a : ℚ) ^ 2 + ((p : ℤ) : ℚ) ^ 2 * (t.d : ℚ) ^ 4) ^ 2 * (t2.d : ℚ) ^ 2 := by
    push_cast
    field_simp at h3
    linear_combination h3
  exact_mod_cast key

/-! ## A chosen triple and the height of a point -/

theorem pt_eqn {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x := eqn_of_ns h

/-- A chosen reduced triple of a point (`⟨0, 0, 1⟩` at `0`). -/
noncomputable def tr : Pt p → Tr800
  | 0 => ⟨0, 0, 1⟩
  | @Point.some _ _ _ x y h => Classical.choose (exists_red (pt_eqn h))

theorem tr_spec {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) :
    RedP p (tr (Point.some x y h)) ∧ OnT (tr (Point.some x y h)) x y :=
  Classical.choose_spec (exists_red (pt_eqn h))

/-- The naive height `max(|a|, d²)` of the chosen triple. -/
noncomputable def H (R : Pt p) : ℕ := ht800 (tr R)

/-- **Finitely many points of bounded height.** -/
theorem finite_H_le (B : ℕ) : {R : Pt p | H R ≤ B}.Finite := by
  classical
  let f : Pt p → Option (ℤ × ℤ × ℤ) := fun R => match R with
    | 0 => none
    | Point.some _ _ _ => some ((tr R).a, (tr R).b, (tr R).d)
  have hinj : Set.InjOn f {R : Pt p | H R ≤ B} := by
    intro R _ S _ hRS
    match R, S, hRS with
    | 0, 0, _ => rfl
    | 0, Point.some _ _ _, h => exact absurd h (by simp [f])
    | Point.some _ _ _, 0, h => exact absurd h (by simp [f])
    | @Point.some _ _ _ x y h, @Point.some _ _ _ x' y' h', e =>
      simp only [f, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨ea, eb, ed⟩ := e
      obtain ⟨-, hx, hy⟩ := tr_spec h
      obtain ⟨-, hx', hy'⟩ := tr_spec h'
      exact some_eq h h' (by rw [hx, hx', ea, ed]) (by rw [hy, hy', eb, ed])
  refine Set.Finite.of_finite_image ?_ hinj
  let C : ℕ := (1 + p ^ 2) * B ^ 3
  have hfin : (insert none (Option.some '' (Set.Icc (-(B : ℤ)) B ×ˢ Set.Icc (-(C : ℤ)) C ×ˢ
      Set.Icc (-(B : ℤ)) B)) : Set (Option (ℤ × ℤ × ℤ))).Finite :=
    ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))).image _
      |>.insert none
  refine hfin.subset ?_
  rintro _ ⟨R, hR, rfl⟩
  match R, hR with
  | 0, _ => exact Set.mem_insert _ _
  | @Point.some _ _ _ x y h, hR =>
    refine Set.mem_insert_of_mem _ ⟨_, ?_, rfl⟩
    obtain ⟨⟨⟨hb, -⟩, hdpos, -⟩, -⟩ := tr_spec h
    simp only [Set.mem_setOf_eq, H, ht800] at hR
    set t := tr (Point.some x y h)
    have ha : t.a.natAbs ≤ B := le_trans (le_max_left _ _) hR
    have hd2 : t.d.natAbs ^ 2 ≤ B := le_trans (le_max_right _ _) hR
    have hd : t.d.natAbs ≤ B := le_trans (Nat.le_self_pow (by norm_num) _) hd2
    have ha' : |t.a| ≤ B := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha
    have hd' : |t.d| ≤ B := by rw [Int.abs_eq_natAbs]; exact_mod_cast hd
    have hd2' : t.d ^ 2 ≤ B := by
      rw [← Int.natAbs_sq]; exact_mod_cast hd2
    have hb' : |t.b| ≤ C := by
      have hb2 : |t.b| ≤ t.b ^ 2 := by
        rcases eq_or_ne t.b 0 with h0 | h0
        · rw [h0]; simp
        · rw [← sq_abs]; nlinarith [abs_pos.mpr h0]
      have hA := abs_le.mp ha'
      have hB0 : (0 : ℤ) ≤ B := by positivity
      have hdd : 0 ≤ t.d ^ 2 := sq_nonneg _
      have h1 : t.a ^ 3 ≤ (B : ℤ) ^ 3 := by
        have := pow_le_pow_left₀ (abs_nonneg t.a) ha' 3
        exact le_trans (le_abs_self _) (by rw [abs_pow]; exact this)
      have h2 : -((p : ℤ) ^ 2 * t.a * t.d ^ 4) ≤ (p : ℤ) ^ 2 * B ^ 3 := by
        have e4 : t.d ^ 4 = t.d ^ 2 * t.d ^ 2 := by ring
        have hd4 : t.d ^ 4 ≤ (B : ℤ) ^ 2 := by
          rw [e4, sq (B : ℤ)]; exact mul_le_mul hd2' hd2' hdd hB0
        have hp2 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := sq_nonneg _
        have : -(t.a * t.d ^ 4) ≤ B * B ^ 2 := by
          have hd40 : 0 ≤ t.d ^ 4 := by positivity
          nlinarith
        nlinarith
      simp only [C]; push_cast
      nlinarith
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp ha', abs_le.mp hb', abs_le.mp hd'⟩

end TDLean.Audit.BridgeBSDp5
