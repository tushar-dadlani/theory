import TDLean.Millennium.BSD41DescentCF3
import TDLean.Millennium.BSD41Descent

/-!
# `y² = x³ − 1681x`: the descent step on integer triples, choice-free

For a reduced triple `R` (`Red41`) with `y ≠ 0`:

* **`step41`** (`ht41 R ≥ 29541`): there are `k < 4` and a reduced `R₀ ≅ R + Tₖ` (`trT41 k R`,
  chosen by `uclass41` so that `x(R₀)` is a square) such that either `R₀ = 2R'` with `R''`
  (a 2-torsion translate of `R'`, `HalfOf41`) of smaller height, or, for the `c ∈ {1, 2, 3}`
  picked by the class of `x(R₀) − 41` (`vclass41`), `x(R₀) = x(S_c)`, or `R₀ + S_c` is
  2-torsion, or `R₀ + S_c = 2R'` with `R''` of smaller height. Ingredients: `sq_sum41` (line
  identity) and `halve41` halve, `tstar41` moves the half to `41 ∤ a`, and the heights
  `ht_sp41`, `dbl_low41` (through `mob41`, `assoc41`, `eGrel41`) give
  `ht(R'')⁴ ≤ 4 · 218160180 · ht(R)²`;
* **`small41`** (`ht41 R ≤ 29540`): `x ∈ {841, 1681/9, 1025/16, 18081/400, −9, −656/25,
  −64/25, −16400/441}` (the kernel enumeration `small_pos41`, `small_neg41`).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF41

open CF800 (Cop800 Tr800 Eqv800 XE800 cop_symm800 cop_left_mul800 cop_of_eq800 pow_ne_zero800
  isq800 dvd_of_sq_dvd800 sq_pos800 sq_nonneg800 eqv_refl800 eqv_symm800 xe_of_eqv800
  xe_trans800 gcd_of_cop800)

/-- `R''` is reduced and `2R'' = Q`: `R'' ≅ R''' + Tₖ`, `R''' ≅ R'`, `2R' ≅ Q`. -/
def HalfOf41 (Q R'' : Tr800) : Prop :=
  ∃ R' R3 : Tr800, ∃ k : ℕ, k < 4 ∧ OnC41 R' ∧ R'.b ≠ 0 ∧ Eqv800 (dbl41 R') Q ∧
    Red41 R3 ∧ R3.b ≠ 0 ∧ Eqv800 R3 R' ∧ Eqv800 R'' (trT41 k R3)

theorem b_ne_of_eqv41 {t t' : Tr800} (h : Eqv800 t t') (hb : t'.b ≠ 0) (hd : t.d ≠ 0) :
    t.b ≠ 0 := by
  intro h0
  have := h.2
  rw [h0, Int.zero_mul] at this
  exact Int.mul_ne_zero hb (pow_ne_zero800 hd 3) this.symm

theorem not41_d {a d : ℤ} (h : Cop800 a d) (h41 : (41 : ℤ) ∣ a) : ¬ (41 : ℤ) ∣ d := by
  intro hd
  obtain ⟨u, v, h⟩ := h
  obtain ⟨a1, rfl⟩ := h41
  obtain ⟨d1, rfl⟩ := hd
  have : 41 * (u * a1 + v * d1) = 1 := by linear_combination h
  omega

/-! ## Moving the half to `41 ∤ a` -/

/-- **`T*`**: some 2-torsion translate of a half has `41 ∤ a`. -/
theorem tstar41 {R' : Tr800} (h : OnC41 R') (hb : R'.b ≠ 0) :
    ∃ R3 R'' : Tr800, ∃ k : ℕ, k < 4 ∧ Red41 R3 ∧ R3.b ≠ 0 ∧ Eqv800 R3 R' ∧ Red41 R'' ∧
      R''.b ≠ 0 ∧ Eqv800 R'' (trT41 k R3) ∧ ¬ (41 : ℤ) ∣ R''.a := by
  obtain ⟨R3, h3, e3⟩ := norm41 h
  have hb3 : R3.b ≠ 0 := b_ne_of_eqv41 e3 hb h3.1.2
  by_cases h5 : (41 : ℤ) ∣ R3.a
  swap
  · exact ⟨R3, R3, 0, by decide, h3, hb3, e3, h3, hb3, eqv_refl800 _, h5⟩
  have fin : ∀ k, k < 4 → (∀ t, Red41 t → Eqv800 t (trT41 k R3) → ¬ (41 : ℤ) ∣ t.a) →
      ∃ R3 R'' : Tr800, ∃ k : ℕ, k < 4 ∧ Red41 R3 ∧ R3.b ≠ 0 ∧ Eqv800 R3 R' ∧ Red41 R'' ∧
        R''.b ≠ 0 ∧ Eqv800 R'' (trT41 k R3) ∧ ¬ (41 : ℤ) ∣ R''.a := by
    intro k hk hk5
    obtain ⟨hon, hbT⟩ := onc_tr41 h3.1 hb3 hk
    obtain ⟨R'', h'', e''⟩ := norm41 hon
    exact ⟨R3, R'', k, hk, h3, hb3, e3, h'', b_ne_of_eqv41 e'' hbT h''.1.2, e'', hk5 R'' h'' e''⟩
  obtain ⟨ha0, ha5, ha5'⟩ := a_ne_of_b41 h3.1 hb3
  obtain ⟨p1, hp1⟩ := h5
  have h5d := not41_d h3.2.2 ⟨p1, hp1⟩
  have h5d2 : ¬ (41 : ℤ) ∣ 2 * R3.d ^ 2 := by
    intro h'
    rcases dvd_mul41 h' with h' | h'
    · obtain ⟨c, hc⟩ := h'; omega
    · exact h5d (dvd_sq41 h')
  rcases f41 h3 hp1 with h1 | h1 | h1
  · obtain ⟨p2, hp2⟩ := h1
    apply fin 1 (by decide)
    intro t ht e h5t
    have e1 := e.1
    rw [trT1_41] at e1
    simp only at e1
    rw [hp1, hp2] at e1
    have hp20 : p2 ≠ 0 := by intro h0; apply ha0; rw [hp1, hp2, h0]; ring
    have e2 : t.a * p2 = (-(R3.d ^ 2)) * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (2825761 : ℤ) ≠ 0) hp20)
      linear_combination e1
    have hd := red_dvd41 ht e2
    apply h5d; apply dvd_sq41
    exact Int.dvd_neg.mp (Int.dvd_trans h5t hd)
  · obtain ⟨e1', he⟩ := h1
    have hp : p1 = R3.d ^ 2 + 41 * e1' := by linear_combination he
    subst hp
    apply fin 2 (by decide)
    intro t ht e h5t
    have e1 := e.1
    rw [trT2_41] at e1
    simp only at e1
    rw [hp1] at e1
    have he0 : e1' ≠ 0 := by intro h0; apply ha5; rw [hp1, h0]; ring
    have e2 : t.a * e1' = (2 * R3.d ^ 2 + 41 * e1') * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (2825761 : ℤ) ≠ 0) he0)
      linear_combination e1
    have hd := red_dvd41 ht e2
    obtain ⟨c, hc⟩ := Int.dvd_trans h5t hd
    exact h5d2 ⟨c - e1', by linear_combination hc⟩
  · obtain ⟨e1', he⟩ := h1
    have hp : p1 = 41 * e1' - R3.d ^ 2 := by linear_combination he
    subst hp
    apply fin 3 (by decide)
    intro t ht e h5t
    have e1 := e.1
    rw [trT3_41] at e1
    simp only at e1
    rw [hp1] at e1
    have he0 : e1' ≠ 0 := by intro h0; apply ha5'; rw [hp1, h0]; ring
    have e2 : t.a * e1' = (2 * R3.d ^ 2 - 41 * e1') * t.d ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (2825761 : ℤ) ≠ 0) he0)
      linear_combination e1
    have hd := red_dvd41 ht e2
    obtain ⟨c, hc⟩ := Int.dvd_trans h5t hd
    exact h5d2 ⟨c + e1', by linear_combination hc⟩

theorem half_to41 {Q R' : Tr800} (hR' : OnC41 R') (hb' : R'.b ≠ 0) (e : Eqv800 (dbl41 R') Q) :
    ∃ R'', Red41 R'' ∧ R''.b ≠ 0 ∧ ¬ (41 : ℤ) ∣ R''.a ∧ HalfOf41 Q R'' := by
  obtain ⟨R3, R'', k, hk, h3, hb3, e3, h'', hb'', e'', h5⟩ := tstar41 hR' hb'
  exact ⟨R'', h'', hb'', h5, R', R3, k, hk, hR', hb', e, h3, hb3, e3, e''⟩

theorem dbl_d41 {t : Tr800} (hb : t.b ≠ 0) (hd : t.d ≠ 0) : (dbl41 t).d ≠ 0 := by
  simp only [dbl41]; exact Int.mul_ne_zero (Int.mul_ne_zero (by decide) hb) hd

/-- `x(2R'') = x(Q)` along a `HalfOf41` certificate. -/
theorem chain41 {Q R'' : Tr800} (hh : HalfOf41 Q R'') (h'' : Red41 R'') (hb'' : R''.b ≠ 0) :
    ∃ t2, Red41 t2 ∧ XE800 t2 (dbl41 R'') ∧ XE800 t2 Q := by
  obtain ⟨R', R3, k, hk, hR', hb', e', h3, hb3, e3, e''⟩ := hh
  obtain ⟨t2, h2, e2⟩ := norm41 (onc_dbl41 h''.1 hb'')
  refine ⟨t2, h2, xe_of_eqv800 e2, ?_⟩
  obtain ⟨honT, hbT⟩ := onc_tr41 h3.1 hb3 hk
  have s1 : Eqv800 (dbl41 R'') (dbl41 (trT41 k R3)) := eqv_dbl41 e'' hb'' h''.1.2 honT.2
  have s3 : Eqv800 (dbl41 R3) (dbl41 R') := eqv_dbl41 e3 hb3 h3.1.2 hR'.2
  have x1 := xe_trans800 (xe_of_eqv800 e2) (xe_of_eqv800 s1) (dbl_d41 hb'' h''.1.2)
  have x2 := xe_trans800 x1 (mob41 R3 hk) (dbl_d41 hbT honT.2)
  have x3 := xe_trans800 x2 (xe_of_eqv800 s3) (dbl_d41 hb3 h3.1.2)
  exact xe_trans800 x3 (xe_of_eqv800 e') (dbl_d41 hb' hR'.2)

theorem le_K41 (H : ℕ) : H ≤ 218160180 * H ^ 2 := by
  have := Nat.le_mul_self H
  rw [pow_two]
  generalize H * H = M at this ⊢
  omega

/-! ## The descent step -/

/-- The square classes of `S₁, S₂, S₃`: `α = ρ²`, `α − 41δ² = g σ²`, `g = 2, 82, 41`. -/
theorem sPt_cls41 : (sPt41 1).a = 29 ^ 2 ∧ (sPt41 1).a - 41 * (sPt41 1).d ^ 2 = 2 * 20 ^ 2 ∧
    (sPt41 2).a = 41 ^ 2 ∧ (sPt41 2).a - 41 * (sPt41 2).d ^ 2 = 82 * 4 ^ 2 ∧
    (sPt41 3).a = 205 ^ 2 ∧ (sPt41 3).a - 41 * (sPt41 3).d ^ 2 = 41 * 31 ^ 2 := by decide

/-- The outcome of the descent step for `R₀` and `c ≠ 0`. -/
def OutS41 (R R0 : Tr800) (c : ℕ) : Prop :=
  eG41 (sPt41 c) R0 = 0 ∨ (eG41 (sPt41 c) R0 ≠ 0 ∧ (addS41 c R0).b = 0) ∨
    (eG41 (sPt41 c) R0 ≠ 0 ∧ ∃ R'', Red41 R'' ∧ R''.b ≠ 0 ∧ ht41 R'' < ht41 R ∧
      HalfOf41 (addS41 c R0) R'')

/-- **The descent step**, `ht41 R ≥ 29541`. -/
theorem step41 {R : Tr800} (hR : Red41 R) (hb : R.b ≠ 0) (hH : 29541 ≤ ht41 R) :
    ∃ k, k < 4 ∧ ∃ R0, Red41 R0 ∧ R0.b ≠ 0 ∧ Eqv800 R0 (trT41 k R) ∧
      ((∃ R'', Red41 R'' ∧ R''.b ≠ 0 ∧ ht41 R'' < ht41 R ∧ HalfOf41 R0 R'') ∨
        ∃ c, c < 4 ∧ c ≠ 0 ∧ OutS41 R R0 c) := by
  have hRa := a_ne_of_b41 hR.1 hb
  -- 1. a translate with square `x`
  obtain ⟨k, hk, s, hs⟩ : ∃ k, k < 4 ∧ ∃ s, (trT41 k R).a = s ^ 2 := by
    obtain ⟨n, hn | hn | hn | hn⟩ := uclass41 hR hRa.1
    · exact ⟨0, by decide, n, hn⟩
    · exact ⟨1, by decide, 41 * R.d * n, by rw [trT1_41]; simp only; rw [hn]; ring⟩
    · have hn0 : n ≠ 0 := by intro h0; apply hRa.1; rw [hn, h0]; ring
      obtain ⟨s, hs⟩ := isq800 hn0 (X := (trT41 2 R).a) (N := R.b) (by
        rw [trT2_41]; simp only; rw [hR.1.1, hn]; ring)
      exact ⟨2, by decide, s, hs⟩
    · have hn0 : n ≠ 0 := by intro h0; apply hRa.1; rw [hn, h0]; ring
      obtain ⟨s, hs⟩ := isq800 hn0 (X := (trT41 3 R).a) (N := R.b) (by
        rw [trT3_41]; simp only; rw [hR.1.1, hn]; ring)
      exact ⟨3, by decide, s, hs⟩
  obtain ⟨honT, hbT⟩ := onc_tr41 hR.1 hb hk
  obtain ⟨R0, h0, e0⟩ := norm41 honT
  have hb0 : R0.b ≠ 0 := b_ne_of_eqv41 e0 hbT h0.1.2
  refine ⟨k, hk, R0, h0, hb0, e0, ?_⟩
  have hR0a := a_ne_of_b41 h0.1 hb0
  -- 2. `a₀ = m²`, `m⁴ − 1681d₀⁴ = k₀²`
  obtain ⟨m, hm⟩ := red_sq41 honT.2 (xe_of_eqv800 e0) hs
  have hcm : Cop800 m R0.d :=
    cop_symm800 (cop_left_mul800 (cop_of_eq800 (cop_symm800 h0.2.2) (by rw [hm]; ring :
      R0.a = m * m)))
  have hm0 : m ≠ 0 := by intro h0'; apply hR0a.1; rw [hm, h0']; ring
  have hb0' : R0.b ^ 2 = m ^ 2 * (m ^ 4 - 1681 * R0.d ^ 4) := by rw [h0.1.1, hm]; ring
  obtain ⟨k0, hk0⟩ : m ∣ R0.b := dvd_of_sq_dvd800 ⟨_, hb0'⟩
  have hkk : m ^ 4 - 1681 * R0.d ^ 4 = k0 ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hm0 2)
    rw [hk0] at hb0'; linear_combination -hb0'
  have hk00 : k0 ≠ 0 := by intro h0'; apply hb0; rw [hk0, h0', Int.mul_zero]
  -- the height of `x(R₀ + S)` for the sixteen translates
  have hgen : ∀ c, c < 4 → c ≠ 0 → eG41 (sPt41 c) R0 ≠ 0 →
      (∃ r, (addS41 c R0).a = r ^ 2) → (∃ r, (addS41 c R0).a - 41 * (addS41 c R0).d ^ 2 = r ^ 2) →
      OutS41 R R0 c := by
    intro c hc hc0 hE ⟨r1, hr1⟩ ⟨r2, hr2⟩
    have honQ := onc_addG41 (onc_sPt41 c) h0.1 hE
    by_cases hbQ : (addS41 c R0).b = 0
    · exact Or.inr (Or.inl ⟨hE, hbQ⟩)
    refine Or.inr (Or.inr ⟨hE, ?_⟩)
    obtain ⟨R', hR', hb', e'⟩ := halve41 honQ hr1 hr2 hbQ
    obtain ⟨R'', h'', hb'', h5'', hh⟩ := half_to41 hR' hb' e'
    obtain ⟨t2, h2, e2, e2Q⟩ := chain41 hh h'' hb''
    have hdT : (addS41 c (trT41 k R)).d ≠ 0 := eG_eqv41 (sPt41 c) e0 hE honT.2
    have s1 : Eqv800 (addS41 c R0) (addS41 c (trT41 k R)) := eqv_addG41 (sPt41 c) e0 hE honT.2
    have x1 := xe_trans800 e2Q (xe_of_eqv800 s1) hE
    have x2 := xe_trans800 x1 (assoc41 R hk hc hc0) hdT
    have hE' : eG41 (spPt41 k c) R ≠ 0 := fun h0' =>
      eG_eqv41 (sPt41 c) e0 hE honT.2 (eGrel41 R hk hc hc0 h0')
    have hbd := ht_sp41 hR h2 hk hc x2 hE'
    exact ⟨R'', h'', hb'', drop41 hH (dbl_low41 h'' hb'' h5'' h2 e2).1 hbd, hh⟩
  have hX0 : R0.a - 41 * R0.d ^ 2 ≠ 0 := hR0a.2.1
  obtain ⟨n, hn | hn | hn | hn⟩ := vclass41 hcm hkk hk00
  · -- (i) `x₀ − 41` is a square: `R₀ = 2R'`
    left
    obtain ⟨R', hR', hb', e'⟩ := halve41 h0.1 hm (by rw [hm]; exact hn) hb0
    obtain ⟨R'', h'', hb'', h5'', hh⟩ := half_to41 hR' hb' e'
    obtain ⟨t2, h2, e2, e2Q⟩ := chain41 hh h'' hb''
    have x := xe_trans800 e2Q (xe_of_eqv800 e0) h0.1.2
    have hbd : ht41 t2 ≤ 218160180 * ht41 R ^ 2 := by
      rcases lt4_41 hk with rfl | rfl | rfl | rfl
      · exact Nat.le_trans (ht_xe_self41 hR h2 x) (le_K41 _)
      · exact ht_sp41 (k := 1) (c := 0) hR h2 (by decide) (by decide) x
          (by simp only [spPt41, tPt41, eG41]; intro h'; apply hRa.1; linear_combination h')
      · exact ht_sp41 (k := 2) (c := 0) hR h2 (by decide) (by decide) x
          (by simp only [spPt41, tPt41, eG41]; intro h'; apply hRa.2.1; linear_combination h')
      · exact ht_sp41 (k := 3) (c := 0) hR h2 (by decide) (by decide) x
          (by simp only [spPt41, tPt41, eG41]; intro h'; apply hRa.2.2; linear_combination h')
    exact ⟨R'', h'', hb'', drop41 hH (dbl_low41 h'' hb'' h5'' h2 e2).1 hbd, hh⟩
  all_goals right
  all_goals
    have hcase : ∀ c, c < 4 → c ≠ 0 → ∀ g ρ σ : ℤ, (sPt41 c).a = ρ ^ 2 →
        (sPt41 c).a - 41 * (sPt41 c).d ^ 2 = g * σ ^ 2 → ρ ≠ 0 → g ≠ 0 → σ ≠ 0 →
        R0.a - 41 * R0.d ^ 2 = g * n ^ 2 → OutS41 R R0 c := by
      intro c hc hc0 g ρ σ hρ hσ hρ0 hg0 hσ0 hgn
      by_cases hE : eG41 (sPt41 c) R0 = 0
      · exact Or.inl hE
      have hn0 : n ≠ 0 := by intro h'; apply hX0; rw [hgn, h']; ring
      obtain ⟨q1, q2⟩ := sq_sum41 (onc_sPt41 c) h0.1 hm hρ hm0 hρ0 hgn hσ
        (Int.mul_ne_zero (Int.mul_ne_zero hg0 hn0) hσ0)
      exact hgen c hc hc0 hE q1 q2
    have hcl := sPt_cls41
  · exact ⟨1, by decide, by decide, hcase 1 (by decide) (by decide) 2 29 20 hcl.1 hcl.2.1
      (by decide) (by decide) (by decide) (by rw [hm]; exact hn)⟩
  · exact ⟨3, by decide, by decide, hcase 3 (by decide) (by decide) 41 205 31 hcl.2.2.2.2.1
      hcl.2.2.2.2.2 (by decide) (by decide) (by decide) (by rw [hm]; exact hn)⟩
  · exact ⟨2, by decide, by decide, hcase 2 (by decide) (by decide) 82 41 4 hcl.2.2.1
      hcl.2.2.2.1 (by decide) (by decide) (by decide) (by rw [hm]; exact hn)⟩

end TDLean.Millennium.BSD.CF41
