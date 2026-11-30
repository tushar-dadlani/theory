import TDLean.Millennium.BSD800Curve
import TDLean.Millennium.BSD800DescentCF5

/-!
# `y² = x³ − 25x`: the descent step, classical translation layer

`Good R :⇔ ∃ n, 2R = nP` for `P = (−4, 6)`. All the number theory of the descent is choice-free
over `ℤ` (`BSD800DescentCF1`–`CF5`, on integer triples `(a, b, d)`, `x = a/d²`, `y = b/d³`); this
file only translates between triples and mathlib's points `E800.toAffine.Point`:

* `ptT t`: the point of a triple on the curve; `pt_eqv`, `pt_tr`, `pt_addS1`, `pt_dbl`: the triple
  formulas `Eqv800`, `trT800`, `addS1_800`, `dbl800` compute `x` of the same point, `R + Tₖ`,
  `R + S₁`, `2R` (so the points agree up to sign, `PM`, which is all the descent needs);
* `exists_red`: every affine point is `ptT t` for a reduced triple, with `ht x = ht800 t`;
* **`good_red`**: every reduced triple gives a good point (strong induction on `ht800`, with
  `CF800.small800` below `158` and `CF800.step800` above);
* `good_small`, `good_step`: the two cases.
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Millennium.BSD.E8

open WeierstrassCurve WeierstrassCurve.Affine
open CF800 (Tr800 OnC800 Red800 Eqv800 ht800 trT800 addS1_800 dbl800 eG800 HalfOf800)

/-! ## Good points -/

/-- `2R ∈ ℤP`. -/
def Good (R : Pt) : Prop := ∃ n : ℤ, R + R = n • P

theorem good_zero : Good 0 := ⟨0, by simp⟩

theorem good_of_tors {R : Pt} (h : R + R = 0) : Good R := ⟨0, by simp [h]⟩

theorem good_neg {R : Pt} (h : Good R) : Good (-R) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by rw [neg_smul, ← hn]; abel⟩

theorem add_tors_twice {R T : Pt} (hT : T + T = 0) : (R + T) + (R + T) = R + R := by
  rw [add_add_add_comm, hT, add_zero]

theorem good_add_tors {R T : Pt} (hT : T + T = 0) (h : Good R) : Good (R + T) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [add_tors_twice hT, hn]⟩

theorem S1_eq : S1 = P + T1 := by
  rw [← S1_T1, add_assoc, T1_T1, add_zero]

theorem S1_S1 : S1 + S1 = P + P := by rw [S1_eq, add_tors_twice T1_T1]

theorem good_P : Good P := ⟨2, (two_zsmul P).symm⟩
theorem good_S1 : Good S1 := by rw [S1_eq]; exact good_add_tors T1_T1 good_P
theorem good_S2 : Good S2 := by rw [← S1_T2]; exact good_add_tors T2_T2 good_S1
theorem good_S3 : Good S3 := by rw [← S1_T3]; exact good_add_tors T3_T3 good_S1

/-- `2X = 2Y + m·P` and `Y` good ⇒ `X` good. -/
theorem good_of_dbl {X Y : Pt} {m : ℤ} (h : X + X = Y + Y + m • P) (hY : Good Y) : Good X := by
  obtain ⟨n, hn⟩ := hY
  exact ⟨n + m, by rw [h, hn, add_zsmul]⟩

theorem good_two {X : Pt} (h : Good X) : Good (X + X) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + n, by rw [hn, add_zsmul]⟩

theorem good_of_tors_add {X T : Pt} (hT : T + T = 0) (h : Good (X + T)) : Good X := by
  have := good_add_tors hT h
  rwa [add_assoc, hT, add_zero] at this

/-- `R = ±S`. -/
def PM (R S : Pt) : Prop := R = S ∨ R = -S

theorem pm_symm {R S : Pt} (h : PM R S) : PM S R := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

theorem pm_trans {R S U : Pt} (h1 : PM R S) (h2 : PM S U) : PM R U := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

theorem pm_dbl {R S : Pt} (h : PM R S) : PM (R + R) (S + S) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_add _ _).symm

theorem good_pm {R S : Pt} (h : PM R S) (hS : Good S) : Good R := by
  rcases h with rfl | rfl
  · exact hS
  · exact good_neg hS

theorem neg_some' {x y : ℚ} (h : E800.toAffine.Nonsingular x y) :
    ∃ h', -(Point.some x y h) = Point.some x (-y) h' := by
  rw [Point.neg_some]
  exact some_congr _ rfl (by simp [negY, E800])

/-- A point is determined by `x` up to sign. -/
theorem pm_of_x {x y x₀ y₀ : ℚ} (h : E800.toAffine.Nonsingular x y)
    (h₀ : E800.toAffine.Nonsingular x₀ y₀) (hx : x = x₀) :
    PM (Point.some x y h) (Point.some x₀ y₀ h₀) := by
  have e := eqn_of_ns h
  have : y ^ 2 = y₀ ^ 2 := by rw [e, eqn_of_ns h₀, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with hy | hy
  · exact Or.inl (some_eq _ _ hx hy)
  · right
    obtain ⟨h', e'⟩ := neg_some' h₀
    rw [e']; exact some_eq _ _ hx hy

theorem y0_tors {x : ℚ} (h : E800.toAffine.Nonsingular x 0) : Good (Point.some x 0 h) :=
  good_of_tors (tors_of_y0 h)

/-! ## Triples as points -/

/-- `x = a/d²`. -/
def xT (t : Tr800) : ℚ := (t.a : ℚ) / (t.d : ℚ) ^ 2

/-- `y = b/d³`. -/
def yT (t : Tr800) : ℚ := (t.b : ℚ) / (t.d : ℚ) ^ 3

theorem onc_q {t : Tr800} (h : OnC800 t) : yT t ^ 2 = xT t ^ 3 - 25 * xT t := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hc : (t.b : ℚ) ^ 2 = (t.a : ℚ) ^ 3 - 25 * t.a * (t.d : ℚ) ^ 4 := by exact_mod_cast h.1
  simp only [xT, yT]
  field_simp
  linear_combination hc

/-- The point of a triple on the curve. -/
noncomputable def ptT (t : Tr800) (h : OnC800 t) : Pt := Point.some (xT t) (yT t) (ns (onc_q h))

theorem pm_x {x y : ℚ} (h' : E800.toAffine.Nonsingular x y) {t : Tr800} (h : OnC800 t)
    (hx : x = xT t) : PM (Point.some x y h') (ptT t h) := pm_of_x _ _ hx

theorem pt_eqv {t t' : Tr800} (h : OnC800 t) (h' : OnC800 t') (e : Eqv800 t t') :
    PM (ptT t h) (ptT t' h') := by
  apply pm_x
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hd' : (t'.d : ℚ) ≠ 0 := by exact_mod_cast h'.2
  have e1 : (t.a : ℚ) * (t'.d : ℚ) ^ 2 = (t'.a : ℚ) * (t.d : ℚ) ^ 2 := by exact_mod_cast e.1
  simp only [xT]
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd')]
  exact e1

theorem pt_y0 {t : Tr800} (h : OnC800 t) (hb : t.b = 0) : Good (ptT t h) := by
  apply good_of_tors
  apply (two_tors_iff _).mpr
  simp only [yT, hb, Int.cast_zero, zero_div]

/-- The 2-torsion point `Tₖ` (`T₀ = 0`). -/
noncomputable def Tk : ℕ → Pt
  | 1 => T1
  | 2 => T2
  | 3 => T3
  | _ => 0

theorem Tk_tors {k : ℕ} : Tk k + Tk k = 0 := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · rcases CF800.lt4_800 hk with rfl | rfl | rfl | rfl
    · simp [Tk]
    · exact T1_T1
    · exact T2_T2
    · exact T3_T3
  · have : Tk k = 0 := by
      match k, hk with
      | k + 4, _ => rfl
    rw [this, add_zero]

theorem xeq {u : Tr800} {X : ℚ} (hd : u.d ≠ 0) (h : X * (u.d : ℚ) ^ 2 = u.a) : X = xT u := by
  have hd' : (u.d : ℚ) ≠ 0 := by exact_mod_cast hd
  simp only [xT]; rw [eq_div_iff (pow_ne_zero 2 hd')]; exact h

theorem xT_mul {t : Tr800} (h : OnC800 t) : (t.a : ℚ) = xT t * (t.d : ℚ) ^ 2 := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  simp only [xT]; field_simp

theorem yT_mul {t : Tr800} (h : OnC800 t) : (t.b : ℚ) = yT t * (t.d : ℚ) ^ 3 := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  simp only [yT]; field_simp

/-- **`trT800 k` is translation by `Tₖ`.** -/
theorem pt_tr {t : Tr800} (h : OnC800 t) (hb : t.b ≠ 0) {k : ℕ} (hk : k < 4) :
    PM (ptT t h + Tk k) (ptT (trT800 k t) (CF800.onc_tr800 h hb hk).1) := by
  obtain ⟨ha0, ha5, ha5'⟩ := CF800.a_ne_of_b800 h hb
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have ha : (t.a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hx0 : xT t ≠ 0 := by simp only [xT]; exact div_ne_zero ha (pow_ne_zero 2 hd)
  have hxa := xT_mul h
  rcases CF800.lt4_800 hk with rfl | rfl | rfl | rfl
  · rw [show Tk 0 = 0 from rfl, add_zero]; exact Or.inl rfl
  · obtain ⟨y', h', e'⟩ := addT1 (ns (onc_q h)) hx0
    rw [show Tk 1 = T1 from rfl]
    simp only [ptT]; rw [e']
    refine pm_of_x _ _ (xeq (CF800.onc_tr800 h hb (k := 1) (by decide)).1.2 ?_)
    have u1 : (trT800 1 t).a = -25 * t.a * t.d ^ 2 := by simp only [trT800, CF800.nG800]; ring
    have u2 : (trT800 1 t).d = t.a := by simp only [trT800, CF800.eG800]; ring
    rw [u1, u2]; push_cast; rw [hxa]
    generalize xT t = x at hx0 ⊢
    field_simp
    try ring
  · have hx5 : xT t ≠ 5 := by
      intro h0; apply ha5; have : (t.a : ℚ) = 5 * (t.d : ℚ) ^ 2 := by rw [hxa, h0]
      have : ((t.a - 5 * t.d ^ 2 : ℤ) : ℚ) = 0 := by push_cast; linear_combination this
      exact_mod_cast this
    have hx5' : xT t - 5 ≠ 0 := sub_ne_zero.mpr hx5
    obtain ⟨y', h', e'⟩ := addT2 (ns (onc_q h)) hx5
    rw [show Tk 2 = T2 from rfl]
    simp only [ptT]; rw [e']
    refine pm_of_x _ _ (xeq (CF800.onc_tr800 h hb (k := 2) (by decide)).1.2 ?_)
    have u1 : (trT800 2 t).a = 5 * (t.a - 5 * t.d ^ 2) * (t.a + 5 * t.d ^ 2) := by
      simp only [trT800, CF800.nG800]; ring
    have u2 : (trT800 2 t).d = t.a - 5 * t.d ^ 2 := by simp only [trT800, CF800.eG800]; ring
    rw [u1, u2]; push_cast; rw [hxa]
    generalize xT t = x at hx5' ⊢
    field_simp
    try ring
  · have hx5 : xT t ≠ -5 := by
      intro h0; apply ha5'; have : (t.a : ℚ) = -5 * (t.d : ℚ) ^ 2 := by rw [hxa, h0]
      have : ((t.a + 5 * t.d ^ 2 : ℤ) : ℚ) = 0 := by push_cast; linear_combination this
      exact_mod_cast this
    have hx5' : xT t + 5 ≠ 0 := by intro h0; apply hx5; linear_combination h0
    obtain ⟨y', h', e'⟩ := addT3 (ns (onc_q h)) hx5
    rw [show Tk 3 = T3 from rfl]
    simp only [ptT]; rw [e']
    refine pm_of_x _ _ (xeq (CF800.onc_tr800 h hb (k := 3) (by decide)).1.2 ?_)
    have u1 : (trT800 3 t).a = -5 * (t.a + 5 * t.d ^ 2) * (t.a - 5 * t.d ^ 2) := by
      simp only [trT800, CF800.nG800]; ring
    have u2 : (trT800 3 t).d = t.a + 5 * t.d ^ 2 := by simp only [trT800, CF800.eG800]; ring
    rw [u1, u2]; push_cast; rw [hxa]
    generalize xT t = x at hx5' ⊢
    field_simp
    try ring

/-- **`addS1_800` is addition of `S₁`.** -/
theorem pt_addS1 {t : Tr800} (h : OnC800 t) (hE : eG800 25 2 t ≠ 0) :
    PM (ptT t h + S1) (ptT (addS1_800 t) (CF800.onc_addS1_800 h hE)) := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hxa := xT_mul h
  have hyb := yT_mul h
  have hx : xT t ≠ 25 / 4 := by
    intro h0; apply hE
    have : (t.a : ℚ) * 4 - 25 * (t.d : ℚ) ^ 2 = 0 := by rw [hxa, h0]; ring
    have : ((t.a * 2 ^ 2 - 25 * t.d ^ 2 : ℤ) : ℚ) = 0 := by push_cast; linear_combination this
    exact_mod_cast this
  have hx' : xT t - 25 / 4 ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨y₃, h₃, e₃⟩ := add_x (ns (onc_q h)) (ns (x := 25 / 4) (y := 75 / 8) (by norm_num)) hx
  simp only [ptT, S1, mk]; rw [e₃]
  refine pm_of_x _ _ (xeq hE ?_)
  simp only [addS1_800, CF800.nG800, CF800.eG800]
  push_cast; rw [hxa, hyb]
  generalize xT t = x at hx' ⊢
  generalize yT t = y
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hx')]
  ring

/-- **`dbl800` is doubling.** -/
theorem pt_dbl {t : Tr800} (h : OnC800 t) (hb : t.b ≠ 0) :
    PM (ptT t h + ptT t h) (ptT (dbl800 t) (CF800.onc_dbl800 h hb)) := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hb' : (t.b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hy : yT t ≠ 0 := by simp only [yT]; exact div_ne_zero hb' (pow_ne_zero 3 hd)
  have hxa := xT_mul h
  have hyb := yT_mul h
  obtain ⟨y₃, h₃, e₃⟩ := dbl_x (ns (onc_q h)) hy
  simp only [ptT]; rw [e₃]
  refine pm_of_x _ _ (xeq (CF800.onc_dbl800 h hb).2 ?_)
  rw [← onc_q h]
  simp only [dbl800]
  push_cast; rw [hxa, hyb]
  generalize xT t = x
  generalize yT t = y at hy ⊢
  field_simp
  ring

/-! ## Every point is a reduced triple -/

theorem exists_red {x y : ℚ} (h : E800.toAffine.Nonsingular x y) :
    ∃ (t : Tr800) (ht : Red800 t), Point.some x y h = ptT t ht.1 := by
  have e := eqn_of_ns h
  set T : Tr800 := ⟨x.num * x.den * y.den ^ 2, y.num * x.den ^ 3 * y.den ^ 2, x.den * y.den⟩
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hT : OnC800 T := by
    refine ⟨?_, by simp only [T]; exact_mod_cast mul_ne_zero x.den_nz y.den_nz⟩
    have : ((T.b : ℤ) : ℚ) ^ 2 = ((T.a : ℤ) : ℚ) ^ 3 - 25 * (T.a : ℚ) * ((T.d : ℤ) : ℚ) ^ 4 := by
      simp only [T]; push_cast
      rw [hx, hy] at e
      field_simp at e
      linear_combination (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 4 * e
    exact_mod_cast this
  obtain ⟨t, ht, et⟩ := CF800.norm800 hT
  refine ⟨t, ht, ?_⟩
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast ht.1.2
  have hD : ((T.d : ℤ) : ℚ) ≠ 0 := by simp only [T]; push_cast; exact mul_ne_zero hxd hyd
  have e1 : (t.a : ℚ) * ((T.d : ℤ) : ℚ) ^ 2 = ((T.a : ℤ) : ℚ) * (t.d : ℚ) ^ 2 := by
    exact_mod_cast et.1
  have e2 : (t.b : ℚ) * ((T.d : ℤ) : ℚ) ^ 3 = ((T.b : ℤ) : ℚ) * (t.d : ℚ) ^ 3 := by
    exact_mod_cast et.2
  simp only [T] at e1 e2 hD
  push_cast at e1 e2 hD
  apply some_eq
  · simp only [xT]
    rw [hx, div_eq_div_iff hxd (pow_ne_zero 2 hd)]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hyd) hxd)
    linear_combination -e1
  · simp only [yT]
    rw [hy, div_eq_div_iff hyd (pow_ne_zero 3 hd)]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hxd) (pow_ne_zero 2 hyd))
    linear_combination -e2

/-! ## Heights -/

/-- `ht x = max(|num x|, den x)`. -/
def ht (x : ℚ) : ℕ := max x.num.natAbs x.den

theorem ht_red {t : Tr800} (h : Red800 t) : ht (xT t) = ht800 t := by
  have hd : 0 < t.d ^ 2 := CF800.sq_pos800 h.1.2
  have hc : Nat.Coprime t.a.natAbs (t.d ^ 2).natAbs :=
    CF800.gcd_of_cop800 (CF800.cop_pow800 h.2.2 2)
  have hx : xT t = ((t.a : ℤ) : ℚ) / ((t.d ^ 2 : ℤ) : ℚ) := by simp only [xT]; push_cast; rfl
  have h1 := Rat.num_div_eq_of_coprime hd hc
  have h2 := Rat.den_div_eq_of_coprime hd hc
  rw [← hx] at h1 h2
  have h3 : (xT t).den = t.d.natAbs ^ 2 := by
    have : ((t.d.natAbs ^ 2 : ℕ) : ℤ) = t.d ^ 2 := by rw [Int.natCast_pow]; exact Int.natAbs_sq t.d
    exact_mod_cast h2.trans this.symm
  unfold ht ht800
  rw [h1, h3]

/-! ## The descent -/

/-- The four non-torsion points of height `≤ 157` are good. -/
theorem good_small {t : Tr800} (h : Red800 t) (hH : ht800 t ≤ 157) : Good (ptT t h.1) := by
  by_cases hb : t.b = 0
  · exact pt_y0 h.1 hb
  rcases CF800.small800 h hH hb with ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine good_pm (pm_symm (pm_x (ns (x := -4) (y := 6) (by norm_num)) h.1 ?_)) good_P
    simp only [xT, ha, hd]; norm_num
  · refine good_pm (pm_symm (pm_x (ns (x := 25 / 4) (y := 75 / 8) (by norm_num)) h.1 ?_)) good_S1
    simp only [xT, ha, hd]; norm_num
  · refine good_pm (pm_symm (pm_x (ns (x := 45) (y := -300) (by norm_num)) h.1 ?_)) good_S2
    simp only [xT, ha, hd]; norm_num
  · refine good_pm (pm_symm (pm_x (ns (x := -5 / 9) (y := -100 / 27) (by norm_num)) h.1 ?_))
      good_S3
    simp only [xT, ha, hd]; norm_num

/-- A `HalfOf800` certificate gives `Q = ±2R''`. -/
theorem pm_half {Q R'' : Tr800} (hQ : OnC800 Q) (h'' : Red800 R'') (hh : HalfOf800 Q R'') :
    PM (ptT Q hQ) (ptT R'' h''.1 + ptT R'' h''.1) := by
  obtain ⟨R', R3, k, hk, hR', hb', e', h3, hb3, e3, e''⟩ := hh
  have p1 := pt_eqv (CF800.onc_dbl800 hR' hb') hQ e'
  have p2 := pt_dbl hR' hb'
  have p3 := pt_eqv h3.1 hR' e3
  have p4 := pt_eqv h''.1 (CF800.onc_tr800 h3.1 hb3 hk).1 e''
  have p5 := pt_tr h3.1 hb3 hk
  -- `2R'' = ±2(R₃ + T) = ±2R₃ = ±2R' = ±Q`
  have q1 : PM (ptT R'' h''.1 + ptT R'' h''.1) (ptT R3 h3.1 + ptT R3 h3.1) := by
    have := pm_dbl (pm_trans p4 (pm_symm p5))
    rwa [add_tors_twice Tk_tors] at this
  have q2 := pm_trans q1 (pm_dbl p3)
  exact pm_symm (pm_trans q2 (pm_trans p2 p1))

/-- **The descent step** (`ht ≥ 158`, all smaller reduced triples good). -/
theorem good_step {t : Tr800} (h : Red800 t) (hH : 158 ≤ ht800 t)
    (ih : ∀ t' (h' : Red800 t'), ht800 t' < ht800 t → Good (ptT t' h'.1)) :
    Good (ptT t h.1) := by
  by_cases hb : t.b = 0
  · exact pt_y0 h.1 hb
  obtain ⟨k, hk, R0, h0, hb0, e0, hc⟩ := CF800.step800 h hb hH
  set R := ptT t h.1
  -- `R + Tₖ = ±R₀`
  have pR0 : PM (R + Tk k) (ptT R0 h0.1) :=
    pm_trans (pt_tr h.1 hb hk) (pm_symm (pt_eqv h0.1 (CF800.onc_tr800 h.1 hb hk).1 e0))
  -- `Good (R + Tₖ) ⇒ Good R`
  have back : Good (R + Tk k) → Good R := good_of_tors_add Tk_tors
  rcases hc with ⟨R'', h'', -, hlt, hh⟩ | hE | ⟨hE, hbQ⟩ | ⟨hE, R'', h'', -, hlt, hh⟩
  · apply back
    exact good_pm (pm_trans pR0 (pm_half h0.1 h'' hh)) (good_two (ih R'' h'' hlt))
  · -- `x(R₀) = 25/4`: `R₀ = ±S₁`
    apply back
    refine good_pm pR0 (good_pm (pm_x (ns (x := 25 / 4) (y := 75 / 8) (by norm_num)) h0.1 ?_
      |> pm_symm) good_S1)
    have hd : (R0.d : ℚ) ≠ 0 := by exact_mod_cast h0.1.2
    have : ((CF800.eG800 25 2 R0 : ℤ) : ℚ) = 0 := by exact_mod_cast hE
    simp only [CF800.eG800] at this; push_cast at this
    simp only [xT]; field_simp; linear_combination -this
  · -- `R₀ + S₁` is 2-torsion
    apply back
    have g : Good (ptT R0 h0.1 + S1) :=
      good_pm (pt_addS1 h0.1 hE) (pt_y0 (CF800.onc_addS1_800 h0.1 hE) hbQ)
    have g' : Good (ptT R0 h0.1) := by
      obtain ⟨n, hn⟩ := g
      refine ⟨n - 2, ?_⟩
      have : ptT R0 h0.1 + ptT R0 h0.1 = (ptT R0 h0.1 + S1) + (ptT R0 h0.1 + S1) - (S1 + S1) := by
        abel
      rw [this, hn, S1_S1, sub_zsmul, two_zsmul]; try abel
    exact good_pm pR0 g'
  · -- `R₀ + S₁ = ±2R''`
    apply back
    have pQ := pm_trans (pt_addS1 h0.1 hE) (pm_half (CF800.onc_addS1_800 h0.1 hE) h'' hh)
    obtain ⟨n, hn⟩ := ih R'' h'' hlt
    have g' : Good (ptT R0 h0.1) := by
      have e2 : (ptT R0 h0.1 + S1) + (ptT R0 h0.1 + S1) = n • P + n • P ∨
          (ptT R0 h0.1 + S1) + (ptT R0 h0.1 + S1) = -(n • P + n • P) := by
        rcases pm_dbl pQ with e | e <;> rw [e]
        · left; rw [add_add_add_comm, hn]
        · right; rw [add_add_add_comm, hn]
      have : ptT R0 h0.1 + ptT R0 h0.1 =
          (ptT R0 h0.1 + S1) + (ptT R0 h0.1 + S1) - (P + P) := by
        rw [← S1_S1]; abel
      rcases e2 with e2 | e2
      · exact ⟨n + n - 2, by rw [this, e2, sub_zsmul, add_zsmul, two_zsmul]; try abel⟩
      · exact ⟨-(n + n) - 2, by
          rw [this, e2, sub_zsmul, neg_zsmul, add_zsmul, two_zsmul]; try abel⟩
    exact good_pm pR0 g'

/-- **Every reduced triple is a good point.** -/
theorem good_red : ∀ (n : ℕ) (t : Tr800) (h : Red800 t), ht800 t = n → Good (ptT t h.1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t h hn
    rcases Nat.lt_or_ge (ht800 t) 158 with hs | hs
    · exact good_small h (by omega)
    · exact good_step h hs fun t' h' hlt => ih _ (hn ▸ hlt) t' h' rfl

end TDLean.Millennium.BSD.E8
