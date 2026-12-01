import TDLean.Millennium.BSD41Curve
import TDLean.Millennium.BSD41DescentCF6
import Mathlib.Tactic.Abel

/-!
# `y² = x³ − 1681x`: the descent, classical translation layer

`Good R :⇔ ∃ m n, 2R = mP₁ + nP₂` for `P₁ = (−9, 120)`, `P₂ = (841, 24360)`. All the number
theory of the descent is choice-free over `ℤ` (`BSD41DescentCF1`–`CF6`, `BSD41Descent`, on integer
triples `(a, b, d)`, `x = a/d²`, `y = b/d³`); this file only translates between triples and
mathlib's points `E41.toAffine.Point`:

* `ptT t`: the point of a triple on the curve; `pt_xe`, `pt_eqv`, `pt_addG`, `pt_dbl`: the triple
  relations and formulas `XE800`, `Eqv800`, `addG41`, `dbl41` compute `x` of the same point,
  `R + S`, `2R` (so the points agree up to sign, `PM`, which is all the descent needs); `pt_tr`,
  `pt_addS`: translation by `Tₖ` and addition of `S_c ∈ {P₂, S_A, S_C}`; `ptT_neg`: negation;
* `SA_pm`, `SC_pm`: `S_A = ±(P₁ + T₁)`, `S_C = ±((P₁ − P₂) + T₁)` (from the integer identities
  `CF41.sA_xe41`, `CF41.sC_xe41`);
* `good_small`: the eight small points are good (`CF41.small_cls41`: `±S_c` after a translate);
* `exists_red`: every affine point is `ptT t` for a reduced triple;
* **`good_desc`**: a descent certificate `CF41.Desc41 t` makes `ptT t` good (induction on the
  certificate);
* **`E41_good`**: every rational point is good (`CF41.desc41`).
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Millennium.BSD.Q41

open WeierstrassCurve WeierstrassCurve.Affine
open CF800 (Tr800 Eqv800 XE800)
open CF41 (OnC41 Red41 addG41 dbl41 trT41 tPt41 sPt41 addS41 nG41 eG41 HalfOf41 Desc41 SmallX41)

/-! ## Good points -/

/-- `2R ∈ ℤP₁ + ℤP₂`. -/
def Good (R : Pt) : Prop := ∃ m n : ℤ, R + R = m • P1 + n • P2

theorem good_zero : Good 0 := ⟨0, 0, by simp⟩

theorem good_of_tors {R : Pt} (h : R + R = 0) : Good R := ⟨0, 0, by simp [h]⟩

theorem good_neg {R : Pt} (h : Good R) : Good (-R) := by
  obtain ⟨m, n, hn⟩ := h
  exact ⟨-m, -n, by rw [neg_smul, neg_smul, ← neg_add, ← neg_add, hn]⟩

theorem add_tors_twice {R T : Pt} (hT : T + T = 0) : (R + T) + (R + T) = R + R := by
  rw [add_add_add_comm, hT, add_zero]

theorem good_add_tors {R T : Pt} (hT : T + T = 0) (h : Good R) : Good (R + T) := by
  obtain ⟨m, n, hn⟩ := h
  exact ⟨m, n, by rw [add_tors_twice hT, hn]⟩

theorem good_of_tors_add {X T : Pt} (hT : T + T = 0) (h : Good (X + T)) : Good X := by
  have := good_add_tors hT h
  rwa [add_assoc, hT, add_zero] at this

theorem good_pm {R S : Pt} (h : PM R S) (hS : Good S) : Good R := by
  rcases h with rfl | rfl
  · exact hS
  · exact good_neg hS

theorem good_two {X : Pt} (h : Good X) : Good (X + X) := by
  obtain ⟨m, n, hn⟩ := h
  exact ⟨m + m, n + n, by rw [hn, add_zsmul, add_zsmul]; abel⟩

/-- `Good S`, `Good (X + S)` ⇒ `Good X`. -/
theorem good_of_add {X S : Pt} (hS : Good S) (h : Good (X + S)) : Good X := by
  obtain ⟨m, n, hn⟩ := h
  obtain ⟨m', n', hn'⟩ := hS
  refine ⟨m - m', n - n', ?_⟩
  have : X + X = (X + S) + (X + S) - (S + S) := by abel
  rw [this, hn, hn', sub_zsmul, sub_zsmul]; abel

theorem good_P1 : Good P1 := ⟨2, 0, by rw [two_zsmul, zero_zsmul, add_zero]⟩
theorem good_P2 : Good P2 := ⟨0, 2, by rw [two_zsmul, zero_zsmul, zero_add]⟩

theorem y0_tors {x : ℚ} (h : E41.toAffine.Nonsingular x 0) : Good (Point.some x 0 h) :=
  good_of_tors (tors_of_y0 h)

/-! ## Triples as points -/

/-- `x = a/d²`. -/
def xT (t : Tr800) : ℚ := (t.a : ℚ) / (t.d : ℚ) ^ 2

/-- `y = b/d³`. -/
def yT (t : Tr800) : ℚ := (t.b : ℚ) / (t.d : ℚ) ^ 3

theorem onc_q {t : Tr800} (h : OnC41 t) : yT t ^ 2 = xT t ^ 3 - 1681 * xT t := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hc : (t.b : ℚ) ^ 2 = (t.a : ℚ) ^ 3 - 1681 * t.a * (t.d : ℚ) ^ 4 := by exact_mod_cast h.1
  simp only [xT, yT]
  field_simp
  linear_combination hc

/-- The point of a triple on the curve. -/
noncomputable def ptT (t : Tr800) (h : OnC41 t) : Pt := Point.some (xT t) (yT t) (ns (onc_q h))

theorem pm_x {x y : ℚ} (h' : E41.toAffine.Nonsingular x y) {t : Tr800} (h : OnC41 t)
    (hx : x = xT t) : PM (Point.some x y h') (ptT t h) := pm_of_x _ _ hx

theorem pt_xe {t t' : Tr800} (h : OnC41 t) (h' : OnC41 t') (e : XE800 t t') :
    PM (ptT t h) (ptT t' h') := by
  apply pm_x
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hd' : (t'.d : ℚ) ≠ 0 := by exact_mod_cast h'.2
  have e1 : (t.a : ℚ) * (t'.d : ℚ) ^ 2 = (t'.a : ℚ) * (t.d : ℚ) ^ 2 := by exact_mod_cast e
  simp only [xT]
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd')]
  exact e1

theorem pt_eqv {t t' : Tr800} (h : OnC41 t) (h' : OnC41 t') (e : Eqv800 t t') :
    PM (ptT t h) (ptT t' h') := pt_xe h h' e.1

/-- Points of the same `x` give `x`-equivalent triples. -/
theorem xe_of_pm {t t' : Tr800} (h : OnC41 t) (h' : OnC41 t') (e : PM (ptT t h) (ptT t' h')) :
    XE800 t t' := by
  have hx : xT t = xT t' := by
    rcases e with e | e
    · simp only [ptT, Point.some.injEq] at e; exact e.1
    · obtain ⟨h'', e''⟩ := neg_some' (ns (onc_q h'))
      simp only [ptT] at e; rw [e''] at e
      simp only [Point.some.injEq] at e; exact e.1
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hd' : (t'.d : ℚ) ≠ 0 := by exact_mod_cast h'.2
  simp only [xT] at hx
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd')] at hx
  unfold XE800; exact_mod_cast hx

/-- `negT41` is negation. -/
theorem ptT_neg {t : Tr800} (h : OnC41 t) (h' : OnC41 (CF41.negT41 t)) :
    ptT (CF41.negT41 t) h' = -ptT t h := by
  obtain ⟨h'', e''⟩ := neg_some' (ns (onc_q h))
  simp only [ptT]; rw [e'']
  apply some_eq
  · simp only [xT, CF41.negT41]
  · simp only [yT, CF41.negT41]; push_cast; ring

theorem pt_y0 {t : Tr800} (h : OnC41 t) (hb : t.b = 0) : Good (ptT t h) := by
  apply good_of_tors
  apply (two_tors_iff _).mpr
  simp only [yT, hb, Int.cast_zero, zero_div]

theorem xeq {u : Tr800} {X : ℚ} (hd : u.d ≠ 0) (h : X * (u.d : ℚ) ^ 2 = u.a) : X = xT u := by
  have hd' : (u.d : ℚ) ≠ 0 := by exact_mod_cast hd
  simp only [xT]; rw [eq_div_iff (pow_ne_zero 2 hd')]; exact h

theorem xT_mul {t : Tr800} (h : OnC41 t) : (t.a : ℚ) = xT t * (t.d : ℚ) ^ 2 := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  simp only [xT]; field_simp

theorem yT_mul {t : Tr800} (h : OnC41 t) : (t.b : ℚ) = yT t * (t.d : ℚ) ^ 3 := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  simp only [yT]; field_simp

/-- **`addG41 s` is addition of `ptT s`.** -/
theorem pt_addG {s t : Tr800} (hs : OnC41 s) (h : OnC41 t) (hE : eG41 s t ≠ 0) :
    PM (ptT t h + ptT s hs) (ptT (addG41 s t) (CF41.onc_addG41 hs h hE)) := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hds : (s.d : ℚ) ≠ 0 := by exact_mod_cast hs.2
  have hxa := xT_mul h
  have hyb := yT_mul h
  have hxs := xT_mul hs
  have hys := yT_mul hs
  have hE' : ((eG41 s t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hE
  have hEq : ((eG41 s t : ℤ) : ℚ) = (t.d : ℚ) ^ 2 * (s.d : ℚ) ^ 2 * (xT t - xT s) := by
    simp only [eG41]; push_cast; rw [hxa, hxs]; ring
  have hx : xT t ≠ xT s := by
    intro h0; apply hE'; rw [hEq, h0, sub_self, mul_zero]
  have hx' : xT t - xT s ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨y₃, h₃, e₃⟩ := add_x (ns (onc_q h)) (ns (onc_q hs)) hx
  simp only [ptT]; rw [e₃]
  refine pm_of_x _ _ (xeq hE ?_)
  show _ * ((eG41 s t : ℤ) : ℚ) ^ 2 = ((nG41 s t : ℤ) : ℚ)
  rw [hEq]
  simp only [nG41]
  push_cast; rw [hxa, hyb, hxs, hys]
  generalize xT t = x at hx' ⊢
  generalize xT s = x' at hx' ⊢
  generalize yT t = y
  generalize yT s = y'
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hx')]
  ring

/-- **`dbl41` is doubling.** -/
theorem pt_dbl {t : Tr800} (h : OnC41 t) (hb : t.b ≠ 0) :
    PM (ptT t h + ptT t h) (ptT (dbl41 t) (CF41.onc_dbl41 h hb)) := by
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast h.2
  have hb' : (t.b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hy : yT t ≠ 0 := by simp only [yT]; exact div_ne_zero hb' (pow_ne_zero 3 hd)
  have hxa := xT_mul h
  have hyb := yT_mul h
  obtain ⟨y₃, h₃, e₃⟩ := dbl_x (ns (onc_q h)) hy
  simp only [ptT]; rw [e₃]
  refine pm_of_x _ _ (xeq (CF41.onc_dbl41 h hb).2 ?_)
  rw [← onc_q h]
  simp only [dbl41]
  push_cast; rw [hxa, hyb]
  generalize xT t = x
  generalize yT t = y at hy ⊢
  field_simp
  ring

/-! ## The torsion points and `S_c` as triples -/

/-- The 2-torsion point `Tₖ` (`T₀ = 0`). -/
noncomputable def Tk : ℕ → Pt
  | 1 => T1
  | 2 => T2
  | 3 => T3
  | _ => 0

theorem Tk_tors {k : ℕ} : Tk k + Tk k = 0 := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · rcases CF41.lt4_41 hk with rfl | rfl | rfl | rfl
    · simp [Tk]
    · exact T1_T1
    · exact T2_T2
    · exact T3_T3
  · have : Tk k = 0 := by
      match k, hk with
      | k + 4, _ => rfl
    rw [this, add_zero]

/-- `S₁ = P₂`, `S₂ = S_A`, `S₃ = S_C`. -/
noncomputable def Sc : ℕ → Pt
  | 1 => P2
  | 2 => SA
  | _ => SC

theorem ptT_tPt {k : ℕ} (hk : k < 4) (hk0 : k ≠ 0) : ptT (tPt41 k) (CF41.onc_tPt41 k) = Tk k := by
  rcases CF41.lt4_41 hk with rfl | rfl | rfl | rfl
  · exact absurd rfl hk0
  all_goals (simp only [ptT, Tk, T1, T2, T3, mk]; apply some_eq <;>
    simp only [xT, yT, tPt41] <;> norm_num)

theorem ptT_sPt {c : ℕ} (hc : c < 4) (hc0 : c ≠ 0) :
    ptT (sPt41 c) (CF41.onc_sPt41 c) = Sc c := by
  rcases CF41.lt4_41 hc with rfl | rfl | rfl | rfl
  · exact absurd rfl hc0
  all_goals (simp only [ptT, Sc, P2, SA, SC, mk]; apply some_eq <;>
    simp only [xT, yT, sPt41] <;> norm_num)

/-- **`trT41 k` is translation by `Tₖ`.** -/
theorem pt_tr {t : Tr800} (h : OnC41 t) (hb : t.b ≠ 0) {k : ℕ} (hk : k < 4) :
    PM (ptT t h + Tk k) (ptT (trT41 k t) (CF41.onc_tr41 h hb hk).1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show Tk 0 = 0 from rfl, add_zero]; exact Or.inl rfl
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h0, h5, h5'⟩ := CF41.a_ne_of_b41 h hb
  have hE : eG41 (tPt41 (k' + 1)) t ≠ 0 := by
    rcases CF41.lt4_41 hk with h' | h' | h' | h'
    · omega
    all_goals (rw [h']; simp only [eG41, tPt41]; intro h''; first
      | exact h0 (by linear_combination h'')
      | exact h5 (by linear_combination h'')
      | exact h5' (by linear_combination h''))
  have := pt_addG (CF41.onc_tPt41 (k' + 1)) h hE
  rw [ptT_tPt hk (by omega)] at this
  exact this

/-- **`addS41 c` is addition of `S_c`.** -/
theorem pt_addS {t : Tr800} (h : OnC41 t) {c : ℕ} (hc : c < 4) (hc0 : c ≠ 0)
    (hE : eG41 (sPt41 c) t ≠ 0) :
    PM (ptT t h + Sc c) (ptT (addS41 c t) (CF41.onc_addG41 (CF41.onc_sPt41 c) h hE)) := by
  have := pt_addG (CF41.onc_sPt41 c) h hE
  rw [ptT_sPt hc hc0] at this
  exact this

/-! ## `S_A`, `S_C` -/

theorem ptT_P1 : ptT CF41.P1t41 CF41.gens41.1.1.1 = P1 := by
  simp only [ptT, P1, mk]; apply some_eq <;> simp only [xT, yT, CF41.P1t41] <;> norm_num

theorem ptT_P2 : ptT CF41.P2t41 CF41.gens41.2.1.1.1 = P2 := by
  simp only [ptT, P2, mk]; apply some_eq <;> simp only [xT, yT, CF41.P2t41] <;> norm_num

theorem pm_add_tors {A B T : Pt} (h : PM A B) (hT : T + T = 0) : PM (A + T) (B + T) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; rw [neg_add, ← eq_neg_of_add_eq_zero_left hT]

/-- `P₁ + P₂ = ±(P12t41)`. -/
theorem pm_P12 : PM (P1 + P2) (ptT CF41.P12t41 CF41.gens41.2.2.2.1.1) := by
  have := pt_addG CF41.gens41.2.1.1.1 CF41.gens41.1.1.1 CF41.gens41.2.2.1.2.1
  rwa [ptT_P1, ptT_P2] at this

/-- `P₁ − P₂ = ±(P1m2t41)`. -/
theorem pm_P1m2 : PM (P1 + -P2) (ptT CF41.P1m2t41 CF41.gens41.2.2.2.2.1) := by
  have := pt_addG CF41.gens41.2.2.1.1 CF41.gens41.1.1.1 CF41.gens41.2.2.1.2.2
  rwa [ptT_P1, ptT_neg CF41.gens41.2.1.1.1, ptT_P2] at this

theorem SA_pm : PM SA (P1 + T1) := by
  have p1 := pt_tr CF41.gens41.1.1.1 CF41.gens41.1.2 (k := 1) (by decide)
  rw [ptT_P1] at p1
  have p2 := pt_xe (CF41.onc_sPt41 2) (CF41.onc_tr41 CF41.gens41.1.1.1 CF41.gens41.1.2
    (k := 1) (by decide)).1 CF41.sA_xe41
  rw [ptT_sPt (by decide) (by decide)] at p2
  exact pm_trans p2 (pm_symm p1)

theorem SC_pm : PM SC ((P1 + -P2) + T1) := by
  have p1 := pt_tr CF41.gens41.2.2.2.2.1 CF41.gens41.2.2.2.2.2 (k := 1) (by decide)
  have p0 := pm_add_tors pm_P1m2 (T := Tk 1) Tk_tors
  have p2 := pt_xe (CF41.onc_sPt41 3) (CF41.onc_tr41 CF41.gens41.2.2.2.2.1
    CF41.gens41.2.2.2.2.2 (k := 1) (by decide)).1 CF41.sC_xe41
  rw [ptT_sPt (by decide) (by decide)] at p2
  exact pm_trans p2 (pm_symm (pm_trans p0 p1))

theorem good_SA : Good SA := good_pm SA_pm (good_add_tors T1_T1 good_P1)
theorem good_SC : Good SC := by
  refine good_pm SC_pm (good_add_tors T1_T1 ⟨2, -2, ?_⟩)
  rw [two_zsmul, neg_zsmul, two_zsmul]; abel

theorem good_Sc (c : ℕ) : Good (Sc c) := by
  unfold Sc; split
  · exact good_P2
  · exact good_SA
  · exact good_SC

/-! ## Every point is a reduced triple -/

theorem exists_red {x y : ℚ} (h : E41.toAffine.Nonsingular x y) :
    ∃ (t : Tr800) (ht : Red41 t), Point.some x y h = ptT t ht.1 := by
  have e := eqn_of_ns h
  set T : Tr800 := ⟨x.num * x.den * y.den ^ 2, y.num * x.den ^ 3 * y.den ^ 2, x.den * y.den⟩
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hT : OnC41 T := by
    refine ⟨?_, by simp only [T]; exact_mod_cast mul_ne_zero x.den_nz y.den_nz⟩
    have : ((T.b : ℤ) : ℚ) ^ 2 = ((T.a : ℤ) : ℚ) ^ 3 - 1681 * (T.a : ℚ) * ((T.d : ℤ) : ℚ) ^ 4 := by
      simp only [T]; push_cast
      rw [hx, hy] at e
      field_simp at e
      linear_combination (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 4 * e
    exact_mod_cast this
  obtain ⟨t, ht, et⟩ := CF41.norm41 hT
  refine ⟨t, ht, ?_⟩
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast ht.1.2
  have e1 : (t.a : ℚ) * ((T.d : ℤ) : ℚ) ^ 2 = ((T.a : ℤ) : ℚ) * (t.d : ℚ) ^ 2 := by
    exact_mod_cast et.1
  have e2 : (t.b : ℚ) * ((T.d : ℤ) : ℚ) ^ 3 = ((T.b : ℤ) : ℚ) * (t.d : ℚ) ^ 3 := by
    exact_mod_cast et.2
  simp only [T] at e1 e2
  push_cast at e1 e2
  apply some_eq
  · simp only [xT]
    rw [hx, div_eq_div_iff hxd (pow_ne_zero 2 hd)]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hyd) hxd)
    linear_combination -e1
  · simp only [yT]
    rw [hy, div_eq_div_iff hyd (pow_ne_zero 3 hd)]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hxd) (pow_ne_zero 2 hyd))
    linear_combination -e2

/-! ## The descent -/

/-- `R + T = ±S` with `S` good ⇒ `R` good. -/
theorem good_via {R T S : Pt} (hT : T + T = 0) (h : PM (R + T) S) (hS : Good S) : Good R :=
  good_of_tors_add hT (good_pm h hS)

/-- **The eight small points are good** (`CF41.small_cls41`). -/
theorem good_small {t : Tr800} (h : OnC41 t) (hs : SmallX41 t.a t.d) : Good (ptT t h) := by
  by_cases hb : t.b = 0
  · exact pt_y0 h hb
  obtain ⟨k, c, hk, hc, hc0, e⟩ := CF41.small_cls41 hs
  refine good_of_tors_add Tk_tors (good_pm (pm_trans (pt_tr h hb hk)
    (pt_xe (CF41.onc_tr41 h hb hk).1 (CF41.onc_sPt41 c) e)) ?_)
  rw [ptT_sPt hc hc0]; exact good_Sc c

/-- A `HalfOf41` certificate gives `Q = ±2R''`. -/
theorem pm_half {Q R'' : Tr800} (hQ : OnC41 Q) (h'' : Red41 R'') (hh : HalfOf41 Q R'') :
    PM (ptT Q hQ) (ptT R'' h''.1 + ptT R'' h''.1) := by
  obtain ⟨R', R3, k, hk, hR', hb', e', h3, hb3, e3, e''⟩ := hh
  have p1 := pt_eqv (CF41.onc_dbl41 hR' hb') hQ e'
  have p2 := pt_dbl hR' hb'
  have p3 := pt_eqv h3.1 hR' e3
  have p4 := pt_eqv h''.1 (CF41.onc_tr41 h3.1 hb3 hk).1 e''
  have p5 := pt_tr h3.1 hb3 hk
  have q1 : PM (ptT R'' h''.1 + ptT R'' h''.1) (ptT R3 h3.1 + ptT R3 h3.1) := by
    have := pm_dbl (pm_trans p4 (pm_symm p5))
    rwa [add_tors_twice Tk_tors] at this
  have q2 := pm_trans q1 (pm_dbl p3)
  exact pm_symm (pm_trans q2 (pm_trans p2 p1))

/-- `R₀ ≅ R + Tₖ` and `R₀` good ⇒ `R` good. -/
theorem good_back {t R0 : Tr800} (h : OnC41 t) (hb : t.b ≠ 0) {k : ℕ} (hk : k < 4)
    (h0 : Red41 R0) (e0 : Eqv800 R0 (trT41 k t)) (g : Good (ptT R0 h0.1)) : Good (ptT t h) :=
  good_of_tors_add Tk_tors (good_pm (pm_trans (pt_tr h hb hk)
    (pm_symm (pt_eqv h0.1 (CF41.onc_tr41 h hb hk).1 e0))) g)

/-- **A descent certificate makes the point good.** -/
theorem good_desc : ∀ t : Tr800, Desc41 t → ∀ h : OnC41 t, Good (ptT t h) := by
  intro t hd
  induction hd with
  | tors hb => exact fun h => pt_y0 h hb
  | small _ hs => exact fun h => good_small h hs
  | @half t R0 R'' k hk h0 e0 h'' _ hh _ ih =>
    intro h
    by_cases hb : t.b = 0
    · exact pt_y0 h hb
    exact good_back h hb hk h0 e0 (good_pm (pm_half h0.1 h'' hh) (good_two (ih h''.1)))
  | @onS t R0 k c hk hc hc0 h0 e0 hE =>
    intro h
    by_cases hb : t.b = 0
    · exact pt_y0 h hb
    refine good_back h hb hk h0 e0 (good_pm ?_ (good_Sc c))
    rw [← ptT_sPt hc hc0]
    exact pt_xe h0.1 (CF41.onc_sPt41 c) (by unfold eG41 at hE; unfold XE800; linear_combination hE)
  | @torsS t R0 k c hk hc hc0 h0 e0 hE hbQ =>
    intro h
    by_cases hb : t.b = 0
    · exact pt_y0 h hb
    refine good_back h hb hk h0 e0 (good_of_add (good_Sc c) ?_)
    exact good_pm (pt_addS h0.1 hc hc0 hE) (pt_y0 _ hbQ)
  | @halfS t R0 R'' k c hk hc hc0 h0 e0 hE h'' _ hh _ ih =>
    intro h
    by_cases hb : t.b = 0
    · exact pt_y0 h hb
    refine good_back h hb hk h0 e0 (good_of_add (good_Sc c) ?_)
    exact good_pm (pm_trans (pt_addS h0.1 hc hc0 hE)
      (pm_half (CF41.onc_addG41 (CF41.onc_sPt41 c) h0.1 hE) h'' hh)) (good_two (ih h''.1))

/-- **Every rational point is good: `2R ∈ ℤP₁ + ℤP₂`.** -/
theorem E41_good (R : Pt) : Good R := by
  rcases R with _ | ⟨x, y, h⟩
  · exact good_zero
  · obtain ⟨t, ht, e⟩ := exists_red h
    rw [e]; exact good_desc t (CF41.desc41 t ht) ht.1

end TDLean.Millennium.BSD.Q41
