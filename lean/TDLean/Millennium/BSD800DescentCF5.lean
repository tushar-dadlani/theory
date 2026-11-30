import TDLean.Millennium.BSD800DescentCF4
import TDLean.Millennium.BSD800Descent

/-!
# `y² = x³ − 25x`: the descent step on integer triples, choice-free

For a reduced triple `R` (`Red800`) with `y ≠ 0`:

* **`step800`** (`ht(R) ≥ 158`): there are `k < 4` and a reduced `R₀ ≅ R + Tₖ` (`trT800 k R`) such
  that either `R₀ = 2R'` with `R''` (a 2-torsion translate of `R'`, `HalfOf800`) of smaller
  height, or `x(R₀) = x(S₁)`, or `R₀ + S₁` (`addS1_800`) is 2-torsion, or `R₀ + S₁ = 2R'` with
  `R''` of smaller height. Ingredients: `uclass800` picks `Tₖ` with `x(R + Tₖ)` a square,
  `vclass800` splits `x − 5` into a square or five times one, `halve800`/`half_data800` halve,
  `tstar800` moves the half to `5 ∤ a`, and the heights `ht_xS800`, `dbl_low800` (through
  `mob800`, `assoc800`) give `ht(R'')⁴ ≤ 4 · 6220 ht(R)²`;
* **`small800`** (`ht(R) ≤ 157`): `(a, d) ∈ {(−4, 1), (25, 2), (45, 1), (−5, 3)}` (the kernel
  enumeration `small_pos`, `small_neg`), i.e. `x ∈ {−4, 25/4, 45, −5/9}`;
* **`grow800`**: doubling a reduced point with `5 ∤ a`, `y ≠ 0`, `ht ≥ 4` keeps these properties
  and raises the height; from `P = (−4, 6)` (`P800_red`) this gives the height chain of `2ᵏP`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF800

/-- `R''` is reduced and `2R'' = Q`: `R'' ≅ R''' + Tₖ`, `R''' ≅ R'`, `2R' ≅ Q`. -/
def HalfOf800 (Q R'' : Tr800) : Prop :=
  ∃ R' R3 : Tr800, ∃ k : ℕ, k < 4 ∧ OnC800 R' ∧ R'.b ≠ 0 ∧ Eqv800 (dbl800 R') Q ∧
    Red800 R3 ∧ R3.b ≠ 0 ∧ Eqv800 R3 R' ∧ Eqv800 R'' (trT800 k R3)

/-- The 2-torsion points as triples (`T₀ := T₁` as a placeholder). -/
def tPt800 : ℕ → Tr800
  | 2 => ⟨5, 0, 1⟩
  | 3 => ⟨-5, 0, 1⟩
  | _ => ⟨0, 0, 1⟩

theorem b_ne_of_eqv800 {t t' : Tr800} (h : Eqv800 t t') (hb : t'.b ≠ 0) (hd : t.d ≠ 0) :
    t.b ≠ 0 := by
  intro h0
  have := h.2
  rw [h0, Int.zero_mul] at this
  exact Int.mul_ne_zero hb (pow_ne_zero800 hd 3) this.symm

theorem eG_eqv800 {t t' : Tr800} (h : Eqv800 t t') (hE : eG800 25 2 t ≠ 0) (hd' : t'.d ≠ 0) : eG800 25 2 t' ≠ 0 := by
  intro h0
  apply Int.mul_ne_zero hE (pow_ne_zero800 hd' 2)
  have e := h.1
  unfold eG800 at h0 ⊢
  linear_combination 4 * e + t.d ^ 2 * h0

/-! ## Moving the half to `5 ∤ a` -/

/-- **`T*`**: some 2-torsion translate of a half has `5 ∤ a`. -/
theorem tstar800 {R' : Tr800} (h : OnC800 R') (hb : R'.b ≠ 0) :
    ∃ R3 R'' : Tr800, ∃ k : ℕ, k < 4 ∧ Red800 R3 ∧ R3.b ≠ 0 ∧ Eqv800 R3 R' ∧ Red800 R'' ∧
      R''.b ≠ 0 ∧ Eqv800 R'' (trT800 k R3) ∧ ¬ (5 : ℤ) ∣ R''.a := by
  obtain ⟨R3, h3, e3⟩ := norm800 h
  have hb3 : R3.b ≠ 0 := b_ne_of_eqv800 e3 hb h3.1.2
  by_cases h5 : (5 : ℤ) ∣ R3.a
  swap
  · exact ⟨R3, R3, 0, by decide, h3, hb3, e3, h3, hb3, eqv_refl800 _, h5⟩
  have fin : ∀ k, k < 4 → (∀ t, Red800 t → Eqv800 t (trT800 k R3) → ¬ (5 : ℤ) ∣ t.a) →
      ∃ R3 R'' : Tr800, ∃ k : ℕ, k < 4 ∧ Red800 R3 ∧ R3.b ≠ 0 ∧ Eqv800 R3 R' ∧ Red800 R'' ∧
        R''.b ≠ 0 ∧ Eqv800 R'' (trT800 k R3) ∧ ¬ (5 : ℤ) ∣ R''.a := by
    intro k hk hk5
    obtain ⟨hon, hbT⟩ := onc_tr800 h3.1 hb3 hk
    obtain ⟨R'', h'', e''⟩ := norm800 hon
    exact ⟨R3, R'', k, hk, h3, hb3, e3, h'', b_ne_of_eqv800 e'' hbT h''.1.2, e'', hk5 R'' h'' e''⟩
  obtain ⟨ha0, ha5, ha5'⟩ := a_ne_of_b800 h3.1 hb3
  obtain ⟨p1, hp1⟩ := h5
  have h5d := not5_d800 h3.2.2 ⟨p1, hp1⟩
  have h5d2 : ¬ (5 : ℤ) ∣ 2 * R3.d ^ 2 := by
    intro h'
    rcases five_dvd_mul800 h' with h' | h'
    · exact absurd h' (by intro ⟨c, hc⟩; omega)
    · exact h5d (five_dvd_sq800 h')
  rcases five800 h3 hp1 with h1 | h1 | h1
  · obtain ⟨p2, hp2⟩ := h1
    apply fin 1 (by decide)
    intro t ht e h5t
    have e1 := e.1
    simp only [trT800, nG800, eG800] at e1
    rw [hp1, hp2] at e1
    have hp20 : p2 ≠ 0 := by intro h0; apply ha0; rw [hp1, hp2, h0]; ring
    have e2 : t.a * p2 = (-(R3.d ^ 2)) * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (625 : ℤ) ≠ 0) hp20)
      linear_combination e1
    have hd := red_dvd800 ht e2
    apply h5d; apply five_dvd_sq800
    exact Int.dvd_neg.mp (Int.dvd_trans h5t hd)
  · obtain ⟨e1', he⟩ := h1
    have hp : p1 = R3.d ^ 2 + 5 * e1' := by linear_combination he
    subst hp
    apply fin 2 (by decide)
    intro t ht e h5t
    have e1 := e.1
    simp only [trT800, nG800, eG800] at e1
    rw [hp1] at e1
    have he0 : e1' ≠ 0 := by intro h0; apply ha5; rw [hp1, h0]; ring
    have e2 : t.a * e1' = (2 * R3.d ^ 2 + 5 * e1') * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (625 : ℤ) ≠ 0) he0)
      linear_combination e1
    have hd := red_dvd800 ht e2
    obtain ⟨c, hc⟩ := Int.dvd_trans h5t hd
    exact h5d2 ⟨c - e1', by linear_combination hc⟩
  · obtain ⟨e1', he⟩ := h1
    have hp : p1 = 5 * e1' - R3.d ^ 2 := by linear_combination he
    subst hp
    apply fin 3 (by decide)
    intro t ht e h5t
    have e1 := e.1
    simp only [trT800, nG800, eG800] at e1
    rw [hp1] at e1
    have he0 : e1' ≠ 0 := by intro h0; apply ha5'; rw [hp1, h0]; ring
    have e2 : t.a * e1' = (2 * R3.d ^ 2 - 5 * e1') * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (625 : ℤ) ≠ 0) he0)
      linear_combination e1
    have hd := red_dvd800 ht e2
    obtain ⟨c, hc⟩ := Int.dvd_trans h5t hd
    exact h5d2 ⟨c + e1', by linear_combination hc⟩

theorem half_to800 {Q R' : Tr800} (hR' : OnC800 R') (hb' : R'.b ≠ 0) (e : Eqv800 (dbl800 R') Q) :
    ∃ R'', Red800 R'' ∧ R''.b ≠ 0 ∧ ¬ (5 : ℤ) ∣ R''.a ∧ HalfOf800 Q R'' := by
  obtain ⟨R3, R'', k, hk, h3, hb3, e3, h'', hb'', e'', h5⟩ := tstar800 hR' hb'
  exact ⟨R'', h'', hb'', h5, R', R3, k, hk, hR', hb', e, h3, hb3, e3, e''⟩

theorem dbl_d800 {t : Tr800} (hb : t.b ≠ 0) (hd : t.d ≠ 0) : (dbl800 t).d ≠ 0 := by
  simp only [dbl800]; exact Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd

/-- `x(2R'') = x(Q)` along a `HalfOf800` certificate. -/
theorem chain800 {Q R'' : Tr800} (hh : HalfOf800 Q R'') (h'' : Red800 R'') (hb'' : R''.b ≠ 0) :
    ∃ t2, Red800 t2 ∧ XE800 t2 (dbl800 R'') ∧ XE800 t2 Q := by
  obtain ⟨R', R3, k, hk, hR', hb', e', h3, hb3, e3, e''⟩ := hh
  obtain ⟨t2, h2, e2⟩ := norm800 (onc_dbl800 h''.1 hb'')
  refine ⟨t2, h2, xe_of_eqv800 e2, ?_⟩
  obtain ⟨honT, hbT⟩ := onc_tr800 h3.1 hb3 hk
  have s1 : Eqv800 (dbl800 R'') (dbl800 (trT800 k R3)) := eqv_dbl800 e'' hb'' h''.1.2 honT.2
  have s3 : Eqv800 (dbl800 R3) (dbl800 R') := eqv_dbl800 e3 hb3 h3.1.2 hR'.2
  have x1 := xe_trans800 (xe_of_eqv800 e2) (xe_of_eqv800 s1) (dbl_d800 hb'' h''.1.2)
  have x2 := xe_trans800 x1 (mob800 R3 hk) (dbl_d800 hbT honT.2)
  have x3 := xe_trans800 x2 (xe_of_eqv800 s3) (dbl_d800 hb3 h3.1.2)
  exact xe_trans800 x3 (xe_of_eqv800 e') (dbl_d800 hb' hR'.2)

theorem le6220_800 (H : ℕ) : H ≤ 6220 * H ^ 2 := by
  have := Nat.le_mul_self H
  rw [pow_two]
  generalize H * H = M at this ⊢
  omega

/-! ## The descent step -/

/-- **The descent step**, `ht(R) ≥ 158`. -/
theorem step800 {R : Tr800} (hR : Red800 R) (hb : R.b ≠ 0) (hH : 158 ≤ ht800 R) :
    ∃ k, k < 4 ∧ ∃ R0, Red800 R0 ∧ R0.b ≠ 0 ∧ Eqv800 R0 (trT800 k R) ∧
      ((∃ R'', Red800 R'' ∧ R''.b ≠ 0 ∧ ht800 R'' < ht800 R ∧ HalfOf800 R0 R'') ∨
       eG800 25 2 R0 = 0 ∨
       (eG800 25 2 R0 ≠ 0 ∧ (addS1_800 R0).b = 0) ∨
       (eG800 25 2 R0 ≠ 0 ∧ ∃ R'', Red800 R'' ∧ R''.b ≠ 0 ∧ ht800 R'' < ht800 R ∧
          HalfOf800 (addS1_800 R0) R'')) := by
  have hRa := a_ne_of_b800 hR.1 hb
  -- 1. a translate with square `x`
  obtain ⟨k, hk, s, hs⟩ : ∃ k, k < 4 ∧ ∃ s, (trT800 k R).a = s ^ 2 := by
    obtain ⟨n, hn | hn | hn | hn⟩ := uclass800 hR
    · exact ⟨0, by decide, n, hn⟩
    · exact ⟨1, by decide, 5 * R.d * n, by simp only [trT800, nG800]; rw [hn]; ring⟩
    · have hn0 : n ≠ 0 := by intro h0; apply hRa.1; rw [hn, h0]; ring
      obtain ⟨s, hs⟩ := isq800 hn0 (X := (trT800 2 R).a) (N := R.b) (by
        simp only [trT800, nG800]; rw [hR.1.1, hn]; ring)
      exact ⟨2, by decide, s, hs⟩
    · have hn0 : n ≠ 0 := by intro h0; apply hRa.1; rw [hn, h0]; ring
      obtain ⟨s, hs⟩ := isq800 hn0 (X := (trT800 3 R).a) (N := R.b) (by
        simp only [trT800, nG800]; rw [hR.1.1, hn]; ring)
      exact ⟨3, by decide, s, hs⟩
  obtain ⟨honT, hbT⟩ := onc_tr800 hR.1 hb hk
  obtain ⟨R0, h0, e0⟩ := norm800 honT
  have hb0 : R0.b ≠ 0 := b_ne_of_eqv800 e0 hbT h0.1.2
  refine ⟨k, hk, R0, h0, hb0, e0, ?_⟩
  have hR0a := a_ne_of_b800 h0.1 hb0
  -- 2. `a₀ = m²`, `m⁴ − 25d₀⁴ = k₀²`
  obtain ⟨m, hm⟩ := red_sq800 honT.2 (xe_of_eqv800 e0) hs
  have hcm : Cop800 m R0.d :=
    cop_symm800 (cop_left_mul800 (cop_of_eq800 (cop_symm800 h0.2.2) (by rw [hm]; ring :
      R0.a = m * m)))
  have hm0 : m ≠ 0 := by intro h0'; apply hR0a.1; rw [hm, h0']; ring
  have hb0' : R0.b ^ 2 = m ^ 2 * (m ^ 4 - 25 * R0.d ^ 4) := by rw [h0.1.1, hm]; ring
  obtain ⟨k0, hk0⟩ : m ∣ R0.b := dvd_of_sq_dvd800 ⟨_, hb0'⟩
  have hkk : m ^ 4 - 25 * R0.d ^ 4 = k0 ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hm0 2)
    rw [hk0] at hb0'; linear_combination -hb0'
  have hk00 : k0 ≠ 0 := by intro h0'; apply hb0; rw [hk0, h0', Int.mul_zero]
  have hH45 : 45 < ht800 R := by omega
  obtain ⟨n, hn | hn⟩ := vclass800 hcm h0.1.2 hkk hk00
  · -- (i) `x₀ − 5` is a square: `R₀ = 2R'`
    obtain ⟨R', hR', hb', e'⟩ := halve800 h0.1 hm (by rw [hm]; exact hn) hb0
    obtain ⟨R'', h'', hb'', h5'', hh⟩ := half_to800 hR' hb' e'
    obtain ⟨t2, h2, e2, e2Q⟩ := chain800 hh h'' hb''
    have x := xe_trans800 e2Q (xe_of_eqv800 e0) h0.1.2
    have hbd : ht800 t2 ≤ 6220 * ht800 R ^ 2 := by
      rcases lt4_800 hk with rfl | rfl | rfl | rfl
      · exact Nat.le_trans (ht_xe_self800 hR h2 x) (le6220_800 _)
      · exact ht_xS800 (s := tPt800 1) hR h2 x honT.2 (by decide) (by decide)
      · exact ht_xS800 (s := tPt800 2) hR h2 x honT.2 (by decide) (by decide)
      · exact ht_xS800 (s := tPt800 3) hR h2 x honT.2 (by decide) (by decide)
    exact Or.inl ⟨R'', h'', hb'', drop800 hH (dbl_low800 h'' hb'' h5'' h2 e2).1 hbd, hh⟩
  · -- (ii) `x₀ − 5` is five times a square: `R₀ + S₁ = 2R'`
    by_cases hE : eG800 25 2 R0 = 0
    · exact Or.inr (Or.inl hE)
    have honQ := onc_addS1_800 h0.1 hE
    by_cases hbQ : (addS1_800 R0).b = 0
    · exact Or.inr (Or.inr (Or.inl ⟨hE, hbQ⟩))
    refine Or.inr (Or.inr (Or.inr ⟨hE, ?_⟩))
    have hmsq : m ^ 2 = 5 * n ^ 2 + 5 * R0.d ^ 2 := by linear_combination hn
    obtain ⟨w, hw⟩ : 5 * n ∣ k0 := dvd_of_sq_dvd800 ⟨n ^ 2 + 2 * R0.d ^ 2, by
      rw [← hkk]; linear_combination (m ^ 2 + 5 * n ^ 2 + 5 * R0.d ^ 2) * hmsq⟩
    have hn0 : n ≠ 0 := by
      intro h0'; apply hR0a.2.1; rw [hm]; rw [h0'] at hmsq; linear_combination hmsq
    have hw2 : w ^ 2 = n ^ 2 + 2 * R0.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 (Int.mul_ne_zero (by decide : (5 : ℤ) ≠ 0) hn0) 2)
      rw [hw] at hkk
      linear_combination -hkk + (m ^ 2 + 5 * n ^ 2 + 5 * R0.d ^ 2) * hmsq
    have hR0eq : R0 = ⟨m ^ 2, 5 * m * n * w, R0.d⟩ := by
      obtain ⟨a0, b0, d0⟩ := R0
      simp only at hm hk0 ⊢
      rw [hm, hk0, hw, show m * (5 * n * w) = 5 * m * n * w by ring]
    obtain ⟨hq1, hq2⟩ := half_data800 (d := R0.d) hmsq hw2
    rw [← hR0eq] at hq1 hq2
    obtain ⟨R', hR', hb', e'⟩ := halve800 honQ hq1 hq2 hbQ
    obtain ⟨R'', h'', hb'', h5'', hh⟩ := half_to800 hR' hb' e'
    obtain ⟨t2, h2, e2, e2Q⟩ := chain800 hh h'' hb''
    have hdT : (addS1_800 (trT800 k R)).d ≠ 0 := eG_eqv800 e0 hE honT.2
    have s1 : Eqv800 (addS1_800 R0) (addS1_800 (trT800 k R)) := eqv_addS1_800 e0 hE honT.2
    have x1 := xe_trans800 e2Q (xe_of_eqv800 s1) hE
    have x2 := xe_trans800 x1 (assoc800 R hk) hdT
    have hbd : ht800 t2 ≤ 6220 * ht800 R ^ 2 := by
      rcases lt4_800 hk with rfl | rfl | rfl | rfl
      · exact ht_xS800 hR h2 x2 (eG_ne800 hR hH45 (by decide) (by decide) (by decide))
          (by decide) (by decide)
      · exact ht_xS800 hR h2 x2 (eG_ne800 hR hH45 (by decide) (by decide) (by decide))
          (by decide) (by decide)
      · exact ht_xS800 hR h2 x2 (eG_ne800 hR hH45 (by decide) (by decide) (by decide))
          (by decide) (by decide)
      · exact ht_xS800 hR h2 x2 (eG_ne800 hR hH45 (by decide) (by decide) (by decide))
          (by decide) (by decide)
    exact ⟨R'', h'', hb'', drop800 hH (dbl_low800 h'' hb'' h5'' h2 e2).1 hbd, hh⟩

/-! ## Small points -/

theorem natAbs_cast_sq800 (x : ℤ) : x * x = ((x.natAbs * x.natAbs : ℕ) : ℤ) := by
  rw [Int.natCast_mul, ← pow_two, ← pow_two, Int.natAbs_sq]

/-- **Points of height `≤ 157`** with `y ≠ 0`: `x ∈ {−4, 25/4, 45, −5/9}`. -/
theorem small800 {t : Tr800} (h : Red800 t) (hH : ht800 t ≤ 157) (hb : t.b ≠ 0) :
    (t.a = -4 ∧ t.d = 1) ∨ (t.a = 25 ∧ t.d = 2) ∨ (t.a = 45 ∧ t.d = 1) ∨
      (t.a = -5 ∧ t.d = 3) := by
  obtain ⟨ha0, ha5, ha5'⟩ := a_ne_of_b800 h.1 hb
  obtain ⟨⟨hc, -⟩, hd0, hcop⟩ := h
  have hg := gcd_of_cop800 hcop
  unfold ht800 at hH
  obtain ⟨a, b, d⟩ := t
  simp only at *
  have hdd : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (Int.le_of_lt hd0)
  generalize d.natAbs = D at hdd hH hg
  subst hdd
  have hD1 : 1 ≤ D := by omega
  have hD12 : D ≤ 12 := by
    rcases Nat.lt_or_ge D 13 with h' | h'
    · omega
    · exfalso; have := Nat.pow_le_pow_left h' 2; omega
  have hA : a.natAbs ≤ 157 := by omega
  have hd4 : ((D : ℤ)) ^ 4 = ((D ^ 4 : ℕ) : ℤ) := by rw [Int.natCast_pow]
  have hbb : b ^ 2 = ((b.natAbs * b.natAbs : ℕ) : ℤ) := by rw [pow_two]; exact natAbs_cast_sq800 b
  rcases Int.lt_or_gt_of_ne ha0 with hneg | hpos
  · have ha : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
    generalize a.natAbs = A at ha hA hg
    have ha' : a = -(A : ℤ) := by omega
    subst ha'
    have hle : A * A ≤ 25 * D ^ 4 := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
      have := sq_nonneg800 b
      rw [hc] at this
      rcases Int.lt_or_le (25 * (D : ℤ) ^ 4) ((A : ℤ) * A) with h' | h'
      · exfalso
        have hA0 : (0 : ℤ) < A := by omega
        have := Int.mul_pos hA0 (by omega : (0 : ℤ) < (A : ℤ) * A - 25 * (D : ℤ) ^ 4)
        have e : (-(A : ℤ)) ^ 3 - 25 * -(A : ℤ) * (D : ℤ) ^ 4 =
            -((A : ℤ) * ((A : ℤ) * A - 25 * (D : ℤ) ^ 4)) := by ring
        omega
      · exact h'
    have hk : A * (25 * D ^ 4 - A * A) = b.natAbs * b.natAbs := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_mul, Int.natCast_sub hle, ← hbb, hc, Int.natCast_mul, Int.natCast_mul,
        Int.natCast_pow]
      ring
    have hg' := small_neg hA hD1 hD12 hg hle hk
    simp only [goodN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg'
    rcases hg' with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> subst h1 <;> subst h2
    · exact absurd rfl ha0
    · exfalso; apply ha5'; decide
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · have ha : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    generalize a.natAbs = A at ha hA hg
    subst ha
    have hle : 25 * D ^ 4 ≤ A * A := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
      have := sq_nonneg800 b
      rw [hc] at this
      rcases Int.lt_or_le ((A : ℤ) * A) (25 * (D : ℤ) ^ 4) with h' | h'
      · exfalso
        have := Int.mul_pos hpos (by omega : (0 : ℤ) < 25 * (D : ℤ) ^ 4 - (A : ℤ) * A)
        have e : (A : ℤ) ^ 3 - 25 * (A : ℤ) * (D : ℤ) ^ 4 =
            -((A : ℤ) * (25 * (D : ℤ) ^ 4 - (A : ℤ) * A)) := by ring
        omega
      · exact h'
    have hk : A * (A * A - 25 * D ^ 4) = b.natAbs * b.natAbs := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_mul, Int.natCast_sub hle, ← hbb, hc, Int.natCast_mul, Int.natCast_mul,
        Int.natCast_pow]
      ring
    have hg' := small_pos hA hD1 hD12 hg hle hk
    simp only [goodP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg'
    rcases hg' with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> subst h1 <;> subst h2
    · exact absurd rfl ha0
    · exfalso; apply ha5; decide
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-! ## The height chain of `2ᵏP` -/

/-- `P = (−4, 6)`. -/
def P800 : Tr800 := ⟨-4, 6, 1⟩

theorem P800_red : Red800 P800 ∧ P800.b ≠ 0 ∧ ¬ (5 : ℤ) ∣ P800.a ∧ ht800 P800 = 4 :=
  ⟨⟨⟨by decide, by decide⟩, by decide, ⟨0, 1, by decide⟩⟩, by decide,
    by intro ⟨c, hc⟩; simp only [P800] at hc; omega, by decide⟩

/-- **Doubling raises the height** (`5 ∤ a`, `y ≠ 0`, `ht ≥ 4`), and keeps `5 ∤ a`, `y ≠ 0`. -/
theorem grow800 {t : Tr800} (h : Red800 t) (hb : t.b ≠ 0) (h5 : ¬ (5 : ℤ) ∣ t.a)
    (h4 : 4 ≤ ht800 t) :
    ∃ t', Red800 t' ∧ t'.b ≠ 0 ∧ ¬ (5 : ℤ) ∣ t'.a ∧ ht800 t + 1 ≤ ht800 t' ∧
      Eqv800 t' (dbl800 t) := by
  obtain ⟨t', h', e'⟩ := norm800 (onc_dbl800 h.1 hb)
  obtain ⟨hl, h5'⟩ := dbl_low800 h hb h5 h' (xe_of_eqv800 e')
  have hg : 16 * ht800 t ≤ ht800 t' := by
    have a1 : 64 ≤ ht800 t ^ 3 := Nat.pow_le_pow_left h4 3
    have a2 : ht800 t * 64 ≤ ht800 t * ht800 t ^ 3 := Nat.mul_le_mul_left _ a1
    have a3 : ht800 t ^ 4 = ht800 t * ht800 t ^ 3 := by ring
    omega
  have hb' : t'.b ≠ 0 := by
    intro h0
    have := b0_small800 h' h0
    omega
  exact ⟨t', h', hb', h5', by omega, e'⟩

end TDLean.Millennium.BSD.CF800
