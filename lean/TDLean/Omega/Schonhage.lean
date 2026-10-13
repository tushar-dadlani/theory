/-
  TDLean.Omega.Schonhage -- Schönhage's construction: ω < 2.55.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  Schönhage (1981): the direct sum of an outer product ⟨k,1,n⟩ (z_ij = x_i·y_j) and an
  inner product ⟨1,(k−1)(n−1),1⟩ (w = Σ u_q·v_q) has an approximate algorithm with
  kn + 1 products -- although each summand alone needs kn and (k−1)(n−1):
    p_ij = (x_i + ε U_ij)(y_j + ε V_ij)   for i ≤ k, j ≤ n,
  where U carries the u's (last row chosen so every column of U sums to 0) and V carries
  the v's (last column chosen so every row of V sums to 0). Then
    ε² · p_ij           = ε² z_ij + O(ε³),
    Σ p_ij − (Σx)(Σy)   = ε² · w            (the ε cross terms cancel by the zero sums).
  With k = n = 4 and the asymptotic sum inequality (`asymp_sum`):
    16^(ω/3) + 9^(ω/3) ≤ 17,   hence   ω < 2.55   (`omega_lt_schonhage`).

  Machinery: `QuadDS`, approximate direct-sum algorithms with coefficients of degree ≤ 2
  in ε given as integer arrays; a kernel-decidable check `quadB` over the active
  block-diagonal entries, and its soundness `quadB_sound` (via `coeff_mul_mul_fin`).
-/
import TDLean.Omega.AsymSumGeneral
import TDLean.Omega.Bini

namespace TDLean.Omega

open Finset Function Polynomial

/-! ## Quadratic-coefficient direct-sum algorithms -/

/-- The polynomial `a₀ + a₁ ε + a₂ ε²`. -/
noncomputable def quad {K : Type*} [CommRing K] (a₀ a₁ a₂ : K) : K[X] :=
  C a₀ + C a₁ * X + C a₂ * X ^ 2

/-- Its coefficients, as a lookup. -/
def qc (a₀ a₁ a₂ : ℤ) (d : ℕ) : ℤ :=
  if d = 0 then a₀ else if d = 1 then a₁ else if d = 2 then a₂ else 0

theorem coeff_quad {K : Type*} [CommRing K] (a₀ a₁ a₂ : ℤ) (d : ℕ) :
    (quad (a₀ : K) a₁ a₂).coeff d = (qc a₀ a₁ a₂ d : K) := by
  simp only [quad, qc, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases d with _ | _ | _ | d <;> simp

/-- A direct-sum algorithm on 2 copies of padded formats, coefficients of degree ≤ 2. -/
structure QuadDS (nb mb pb r : ℕ) where
  U : Fin 3 → Fin r → Fin 2 × Fin nb → Fin 2 × Fin mb → ℤ
  V : Fin 3 → Fin r → Fin 2 × Fin mb → Fin 2 × Fin pb → ℤ
  W : Fin 3 → Fin r → Fin 2 × Fin nb → Fin 2 × Fin pb → ℤ

namespace QuadDS

variable {nb mb pb r : ℕ}

noncomputable def toAlg (K : Type*) [CommRing K] (D : QuadDS nb mb pb r) :
    Alg K[X] (Fin 2 × Fin nb) (Fin 2 × Fin mb) (Fin 2 × Fin pb) (Fin r) :=
  ⟨fun t i j => quad (D.U 0 t i j : K) (D.U 1 t i j) (D.U 2 t i j),
   fun t j l => quad (D.V 0 t j l : K) (D.V 1 t j l) (D.V 2 t j l),
   fun t a b => quad (D.W 0 t a b : K) (D.W 1 t a b) (D.W 2 t a b)⟩

/-- The ε^e coefficient of the Brent sum, over ℤ (the formula of `coeff_mul_mul_fin`). -/
def s (D : QuadDS nb mb pb r) (e : ℕ) (i : Fin 2 × Fin nb) (j j' : Fin 2 × Fin mb)
    (l : Fin 2 × Fin pb) (a : Fin 2 × Fin nb) (b : Fin 2 × Fin pb) : ℤ :=
  ∑ t, ∑ x : Fin (e + 1), ∑ y : Fin (e + 1),
    qc (D.U 0 t i j) (D.U 1 t i j) (D.U 2 t i j) x *
      (if (x : ℕ) ≤ y then qc (D.V 0 t j' l) (D.V 1 t j' l) (D.V 2 t j' l) (y - x) else 0) *
      qc (D.W 0 t a b) (D.W 1 t a b) (D.W 2 t a b) (e - y)

/-- The same coefficient as plain list folds over ℕ, which the kernel evaluates quickly. -/
def sL (D : QuadDS nb mb pb r) (e : ℕ) (i : Fin 2 × Fin nb) (j j' : Fin 2 × Fin mb)
    (l : Fin 2 × Fin pb) (a : Fin 2 × Fin nb) (b : Fin 2 × Fin pb) : ℤ :=
  ((List.finRange r).map fun t => ((List.range (e + 1)).map fun x : ℕ =>
    ((List.range (e + 1)).map fun y : ℕ =>
      qc (D.U 0 t i j) (D.U 1 t i j) (D.U 2 t i j) x *
        (if x ≤ y then qc (D.V 0 t j' l) (D.V 1 t j' l) (D.V 2 t j' l) (y - x) else 0) *
        qc (D.W 0 t a b) (D.W 1 t a b) (D.W 2 t a b) (e - y)).sum).sum).sum

theorem s_eq_sL (D : QuadDS nb mb pb r) (e : ℕ) (i : Fin 2 × Fin nb) (j j' : Fin 2 × Fin mb)
    (l : Fin 2 × Fin pb) (a : Fin 2 × Fin nb) (b : Fin 2 × Fin pb) :
    D.s e i j j' l a b = D.sL e i j j' l a b := by
  simp only [s, sL, Fin.sum_univ_def, ← List.map_coe_finRange_eq_range, List.map_map,
    Function.comp_def]

theorem coeff_bsum (K : Type*) [CommRing K] (D : QuadDS nb mb pb r) (e : ℕ)
    (i : Fin 2 × Fin nb) (j j' : Fin 2 × Fin mb) (l : Fin 2 × Fin pb)
    (a : Fin 2 × Fin nb) (b : Fin 2 × Fin pb) :
    ((D.toAlg K).bsum i j j' l a b).coeff e = (D.s e i j j' l a b : K) := by
  simp only [Alg.bsum, toAlg, finset_sum_coeff, coeff_mul_mul_fin, coeff_quad, s,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Executable check over the active block-diagonal entries: the ε⁰ and ε¹ coefficients
    vanish and the ε² coefficient is the Kronecker delta. -/
def quadB (D : QuadDS nb mb pb r) (n m p : Fin 2 → ℕ) : Bool :=
  (List.finRange 2).all fun c1 => (List.finRange nb).all fun i => (List.finRange mb).all fun j =>
  !(decide ((i : ℕ) < n c1 ∧ (j : ℕ) < m c1)) ||
  (List.finRange 2).all fun c2 => (List.finRange mb).all fun j' => (List.finRange pb).all fun l =>
  !(decide ((j' : ℕ) < m c2 ∧ (l : ℕ) < p c2)) ||
  (List.finRange 2).all fun c3 => (List.finRange nb).all fun a => (List.finRange pb).all fun b =>
  !(decide ((a : ℕ) < n c3 ∧ (b : ℕ) < p c3)) ||
    (decide (D.sL 0 (c1, i) (c1, j) (c2, j') (c2, l) (c3, a) (c3, b) = 0) &&
     decide (D.sL 1 (c1, i) (c1, j) (c2, j') (c2, l) (c3, a) (c3, b) = 0) &&
     decide (D.sL 2 (c1, i) (c1, j) (c2, j') (c2, l) (c3, a) (c3, b) =
       if ((c1, j) = (c2, j') ∧ (c1, i) = (c3, a) ∧ (c2, l) = (c3, b)) then 1 else 0))

/-- **Soundness.** A passing check is an approximate direct-sum algorithm of error degree 2
    over every commutative ring, with copy c active on its n c × m c × p c corner. -/
theorem quadB_sound (K : Type*) [CommRing K] {D : QuadDS nb mb pb r} {n m p : Fin 2 → ℕ}
    (h : D.quadB n m p = true) :
    (D.toAlg K).ApproxValidM 2 (fun c x => (x : ℕ) < n c) (fun c x => (x : ℕ) < m c)
      (fun c x => (x : ℕ) < p c) := by
  rintro ⟨c1, i⟩ ⟨c1', j⟩ ⟨c2, j'⟩ ⟨c2', l⟩ ⟨c3, a⟩ ⟨c3', b⟩ h1 h2 h3 m1 m2 m3 m4 m5 m6
  simp only at h1 h2 h3 m1 m2 m3 m4 m5 m6
  subst h1 h2 h3
  simp only [quadB, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := (((h c1 i j).resolve_left (not_not.mpr ⟨m1, m2⟩)) c2 j' l).resolve_left
    (not_not.mpr ⟨m3, m4⟩) c3 a b |>.resolve_left (not_not.mpr ⟨m5, m6⟩)
  obtain ⟨⟨h0, h1⟩, h2⟩ := hc
  set P := (D.toAlg K).bsum (c1, i) (c1, j) (c2, j') (c2, l) (c3, a) (c3, b)
  set δ : K[X] := if (c1, j) = (c2, j') ∧ (c1, i) = (c3, a) ∧ (c2, l) = (c3, b) then 1 else 0
  -- P − X²δ has vanishing coefficients below ε³, so X³ divides it.
  have hdvd : X ^ 3 ∣ P - X ^ 2 * δ := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, coeff_bsum, coeff_X_pow_mul', s_eq_sL]
    interval_cases d
    · simp [h0]
    · simp [h1]
    · simp only [le_refl, if_true, Nat.sub_self, h2, δ]
      split_ifs <;> simp
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨q, by rw [sub_eq_iff_eq_add] at hq; rw [hq]; ring⟩

end QuadDS

/-! ## Schönhage's algorithm for k = n = 4 -/

/-- Products t < 16 are (i, j) = (t / 4, t % 4); product 16 is (Σx)(Σy). Inner-product
    variables are indexed q = 3i' + j' for i', j' < 3. Copy 0 = outer product ⟨4,1,4⟩,
    copy 1 = inner product ⟨1,9,1⟩. -/
def schonhage : QuadDS 4 9 4 17 where
  U d t x y :=
    if d = 0 then
      -- x_i: A entry ((0, i), (0, 0))
      if x.1 = 0 ∧ y = (0, 0) ∧ ((t : ℕ) = 16 ∨ (x.2 : ℕ) = (t : ℕ) / 4) then 1 else 0
    else if d = 1 then
      -- ε · U_ij on u_q: A entry ((1, 0), (1, q))
      if (t : ℕ) < 16 ∧ x = (1, 0) ∧ y.1 = 1 ∧ (t : ℕ) % 4 < 3 ∧ (y.2 : ℕ) % 3 = (t : ℕ) % 4 ∧
          (y.2 : ℕ) < 9 then
        if (t : ℕ) / 4 < 3 then (if (y.2 : ℕ) / 3 = (t : ℕ) / 4 then 1 else 0) else -1
      else 0
    else 0
  V d t x y :=
    if d = 0 then
      -- y_j: B entry ((0, 0), (0, j))
      if x = (0, 0) ∧ y.1 = 0 ∧ ((t : ℕ) = 16 ∨ (y.2 : ℕ) = (t : ℕ) % 4) then 1 else 0
    else if d = 1 then
      -- ε · V_ij on v_q: B entry ((1, q), (1, 0))
      if (t : ℕ) < 16 ∧ y = (1, 0) ∧ x.1 = 1 ∧ (t : ℕ) / 4 < 3 ∧ (x.2 : ℕ) / 3 = (t : ℕ) / 4 ∧
          (x.2 : ℕ) < 9 then
        if (t : ℕ) % 4 < 3 then (if (x.2 : ℕ) % 3 = (t : ℕ) % 4 then 1 else 0) else -1
      else 0
    else 0
  W d t x y :=
    if d = 0 then
      -- w: C entry ((1, 0), (1, 0)): +1 from every p_ij, −1 from the extra product
      if x = (1, 0) ∧ y = (1, 0) then (if (t : ℕ) < 16 then 1 else -1) else 0
    else if d = 2 then
      -- ε² · p_ij → z_ij: C entry ((0, i), (0, j))
      if (t : ℕ) < 16 ∧ x.1 = 0 ∧ y.1 = 0 ∧ (x.2 : ℕ) = (t : ℕ) / 4 ∧ (y.2 : ℕ) = (t : ℕ) % 4
      then 1 else 0
    else 0

theorem schonhage_check :
    schonhage.quadB ![4, 1] ![1, 9] ![4, 1] = true := by decide +kernel

/-- **16^(ω/3) + 9^(ω/3) ≤ 17**, over every field. -/
theorem schonhage_ineq {K : Type*} [Field K] :
    (16 : ℝ) ^ (omega K / 3) + (9 : ℝ) ^ (omega K / 3) ≤ 17 := by
  have h := asymp_sum (K := K) (s := 2) ![4, 1] ![1, 9] ![4, 1] (nb := 4) (mb := 9) (pb := 4)
    (by decide) (by decide) (by decide) (by norm_num)
    (schonhage.quadB_sound K schonhage_check)
  norm_num [Fin.sum_univ_two] at h
  exact h

/-- **Schönhage (1981): ω < 2.55**, over every field. -/
theorem omega_lt_schonhage {K : Type*} [Field K] : omega K < 2.55 := by
  by_contra hc
  push_neg at hc
  have hx : (0.85 : ℝ) ≤ omega K / 3 := by linarith
  -- 16^0.85 = 2^(17/5) > 10.55 and 9^0.85 = 3^(17/10) > 6.46
  have h16 : (10.55 : ℝ) < (16 : ℝ) ^ (0.85 : ℝ) := by
    have e : (16 : ℝ) ^ (0.85 : ℝ) = (2 : ℝ) ^ ((17 : ℝ) / 5) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e]
    by_contra hc'
    push_neg at hc'
    have := pow_le_pow_left₀ (by positivity) hc' 5
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    norm_num at this
  have h9 : (6.46 : ℝ) < (9 : ℝ) ^ (0.85 : ℝ) := by
    have e : (9 : ℝ) ^ (0.85 : ℝ) = (3 : ℝ) ^ ((17 : ℝ) / 10) := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e]
    by_contra hc'
    push_neg at hc'
    have := pow_le_pow_left₀ (by positivity) hc' 10
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    norm_num at this
  have m16 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hx
  have m9 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9) hx
  have := schonhage_ineq (K := K)
  linarith

end TDLean.Omega
