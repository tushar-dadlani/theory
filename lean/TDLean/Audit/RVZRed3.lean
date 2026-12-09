/-
  TDLean.Audit.RVZRed3 -- **route T, (H) ⇒ (R) ⇒ (T), piece 3: the reduction for an abstract weight**
  (Classical, Audit only).

  For `p ≡ 1 (mod 3)`, `Q = 3p`, a weight `λ : ℤ[ω] → ℤ[ω]` periodic mod `Q` with `λ(uz) = ū λ(z)` for the
  six units, `λ = 0` off the classes prime to `3` (`kP z = 6`), and a function `χ` on `(ℤ/p)²` (even, `0` at
  `0`, `Σ χ = 0`) with `conj λ(p + 3y) = χ(y)` (the primary classes are `x = p + 3y`):

    `Σ_{a,b<Q} Re_ω λ(a + bω) · Re E₁*((a + bω)/Q) = Re( 3ω/(ω̄ − ω) · ℘'(1/3) · Σ_{c,d<p} χ(c,d)/(℘(y/p) − ℘(1/3)) )`

  (`Re_ω` = the `ZW` coordinate `.re`, as in `BSDRVZH2.hecke_trick_cube_aN`). Proof:
  * `re_formula`: `x · (ω̄ − ω) = ω̄ v − ω v̄` for `v = x + yω`;
  * `sum_vE`: `Σ λ E = 0` (reindex by `ω`: the sum gets multiplied by `ω̄² = ω`);
  * `sum_cvE`: `Σ λ̄ E = 6 Σ_{x ≡ 1 (3)} λ̄ E` (`λ̄ E` is unit-invariant; each class prime to `3` has exactly
    one primary associate) `= 6 Σ_{y} χ(y) E(1/3 + y/p)` (`sq2_prim`);
  * `sum_chiE`: ζ-addition, `Σ χ = 0` and oddness (`E`, `℘'` odd, `℘` even, `χ` even) leave
    `Σ χ(y) E(1/3 + y/p) = -½ ℘'(1/3) Σ χ(y)/(℘(y/p) − ℘(1/3))`.
-/
import TDLean.Audit.RVZRed2
import TDLean.Millennium.BSDSTable

open ComplexConjugate Finset

noncomputable section

namespace RVZRed

open PeriodPair TDLean.Millennium.BSD.SX

set_option linter.unusedSectionVars false

/-! ## `ℤ[ω] → ℂ` -/

/-- `a + bω ↦ a + b omegaHex`. -/
def toCW (z : ZW) : ℂ := zC z.re z.im

theorem toCW_mul (z w : ZW) : toCW (z * w) = toCW z * toCW w := by
  unfold toCW zC
  rw [ZW.re_mul, ZW.im_mul]
  push_cast
  linear_combination (-(z.im : ℂ) * w.im) * omegaHex_sq

theorem toCW_cjW (z : ZW) : toCW (cjW z) = conj (toCW z) := by
  unfold toCW zC cjW
  simp only [map_add, map_mul, map_intCast, conj_omegaHex]
  push_cast; ring

theorem toCW_zero : toCW 0 = 0 := by simp [toCW, zC, ZW.re_zero, ZW.im_zero]

theorem toCW_one : toCW 1 = 1 := by simp [toCW, zC, ZW.re_one, ZW.im_one]

theorem toCW_mk (a b : ℤ) : toCW ⟨a, b⟩ = zC a b := rfl

theorem toCW_mul_conj (z : ZW) : toCW z * conj (toCW z) = nW z := by
  rw [← toCW_cjW, ← toCW_mul, mul_cjW]
  simp [toCW, zC, ZW.re_intCast, ZW.im_intCast]

theorem toCW_uW_norm {j : ℕ} (hj : j < 6) : toCW (uW j) * conj (toCW (uW j)) = 1 := by
  rw [toCW_mul_conj, uW_norm j hj]; simp

theorem conj_omega_sq : conj omegaHex ^ 2 = omegaHex := by
  rw [conj_omegaHex]; linear_combination omegaHex_sq

theorem omega_ne_one : omegaHex ≠ 1 := fun h => by
  have := congrArg Complex.re h
  simp [omegaHex] at this
  norm_num at this

theorem conj_omega_sub_ne : conj omegaHex - omegaHex ≠ 0 := by
  have e : conj omegaHex - omegaHex = -((Real.sqrt 3 : ℂ) * Complex.I) := by rw [← omegaHex_sub_conj]; ring
  rw [e, neg_ne_zero]
  have : (Real.sqrt 3 : ℂ) ≠ 0 := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    exact_mod_cast this
  exact mul_ne_zero this Complex.I_ne_zero

/-- `x (ω̄ − ω) = ω̄ v − ω v̄` for `v = x + yω`. -/
theorem re_formula (z : ZW) :
    ((z.re : ℤ) : ℂ) * (conj omegaHex - omegaHex) = conj omegaHex * toCW z - omegaHex * conj (toCW z) := by
  unfold toCW zC
  simp only [map_add, map_mul, map_intCast]
  ring

/-- **`E1h(u z) = ū E1h(z)`** for the six units. -/
theorem E1h_mul_unit {j : ℕ} (hj : j < 6) (z : ℂ) : E1h (toCW (uW j) * z) = conj (toCW (uW j)) * E1h z := by
  have hw := E1h_mul_omega
  have hn := E1h_neg
  have sq := omegaHex_sq
  have cw := conj_omegaHex
  interval_cases j
  · simp [uW, toCW, zC]
  · have e : toCW (uW 1) * z = -(omegaHex * (omegaHex * z)) := by
      simp only [uW, toCW, zC]; push_cast; linear_combination z * sq
    rw [e, hn, hw, hw]
    simp only [uW, toCW, zC, map_add, map_mul, map_intCast, map_one, cw]; push_cast
    linear_combination (-(E1h z)) * sq
  · simp only [uW, toCW, zC]; push_cast
    rw [show ((0 : ℂ) + 1 * omegaHex) * z = omegaHex * z by ring, hw]
    simp
  · have e : toCW (uW 3) * z = -z := by simp only [uW, toCW, zC]; push_cast; ring
    rw [e, hn]; simp [uW, toCW, zC]
  · have e : toCW (uW 4) * z = omegaHex * (omegaHex * z) := by
      simp only [uW, toCW, zC]; push_cast; linear_combination (-z) * sq
    rw [e, hw, hw]
    simp only [uW, toCW, zC, map_add, map_mul, map_intCast, map_one, map_neg, cw]; push_cast
    linear_combination (E1h z) * sq
  · have e : toCW (uW 5) * z = -(omegaHex * z) := by simp only [uW, toCW, zC]; push_cast; ring
    rw [e, hn, hw]
    simp only [uW, toCW, zC, map_add, map_mul, map_intCast, map_one, map_neg, cw]; push_cast
    ring

/-! ## Periodicity -/

theorem zC_emod_div (N : ℕ) (hN : 0 < N) (c d : ℤ) :
    zC (c % N) (d % N) / N = zC c d / N + zC (-(c / N)) (-(d / N)) := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [zC]
  rw [Int.emod_def, Int.emod_def]
  push_cast
  field_simp
  ring

theorem E1h_emod {N : ℕ} (hN : 0 < N) {c d : ℤ} (hcd : ¬ ((N : ℤ) ∣ c ∧ (N : ℤ) ∣ d)) :
    E1h (zC (c % N) (d % N) / N) = E1h (zC c d / N) := by
  rw [zC_emod_div N hN]
  exact E1h_add_mem (fun h => hcd (hex_div_mem hN h)) (hex_int_mem _ _)

theorem wp_emod {N : ℕ} (hN : 0 < N) (c d : ℤ) :
    hexPair.weierstrassP (zC (c % N) (d % N) / N) = hexPair.weierstrassP (zC c d / N) := by
  rw [zC_emod_div N hN]
  exact hexPair.weierstrassP_add_coe _ ⟨_, hex_int_mem _ _⟩

theorem dwp_emod {N : ℕ} (hN : 0 < N) (c d : ℤ) :
    hexPair.derivWeierstrassP (zC (c % N) (d % N) / N) = hexPair.derivWeierstrassP (zC c d / N) := by
  rw [zC_emod_div N hN]
  exact hexPair.derivWeierstrassP_add_coe _ ⟨_, hex_int_mem _ _⟩

theorem kP_of_three {z : ZW} (h : (3 : ℤ) ∣ z.re ∧ (3 : ℤ) ∣ z.im) : kP z = 6 := by
  unfold kP r3
  rw [Int.emod_eq_zero_of_dvd h.1, Int.emod_eq_zero_of_dvd h.2]
  decide

/-- The hypotheses on the weight. -/
structure WeightH (Q : ℕ) (lam : ZW → ZW) : Prop where
  per : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩
  unit : ∀ j, j < 6 → ∀ z, lam (uW j * z) = cjW (uW j) * lam z
  kP6 : ∀ z, kP z = 6 → lam z = 0

theorem per_lamE {Q : ℕ} (hQ : 0 < Q) (h3 : (3 : ℤ) ∣ Q) {lam : ZW → ZW} (H : WeightH Q lam)
    (F : ZW → ℂ) (hF : F 0 = 0) : Per2 Q (fun a b => F (lam ⟨a, b⟩) * E1h (zC a b / Q)) := fun a b => by
  have e := H.per ⟨a, b⟩
  simp only at e ⊢
  rw [← e]
  by_cases hl : lam ⟨a, b⟩ = 0
  · rw [hl, hF, zero_mul, zero_mul]
  · have hk : kP ⟨a, b⟩ ≠ 6 := fun h => hl (H.kP6 _ h)
    rw [E1h_emod hQ (fun h => hk (kP_of_three ⟨Int.dvd_trans h3 h.1, Int.dvd_trans h3 h.2⟩))]

/-! ## Step B: `Σ λ E = 0` -/

theorem sq2_ext {N : ℕ} {f g : ℤ → ℤ → ℂ} (h : ∀ a b : ℤ, f a b = g a b) : sq2 N f = sq2 N g := by
  unfold sq2; simp only [h]

theorem sum_vE {n : ℕ} (h3 : (3 : ℤ) ∣ ((n + 1 : ℕ) : ℤ)) {lam : ZW → ZW} (H : WeightH (n + 1) lam) :
    sq2 (n + 1) (fun a b => toCW (lam ⟨a, b⟩) * E1h (zC a b / (n + 1 : ℕ))) = 0 := by
  set S := sq2 (n + 1) (fun a b => toCW (lam ⟨a, b⟩) * E1h (zC a b / (n + 1 : ℕ))) with hS
  have hper := per_lamE (Q := n + 1) (Nat.succ_pos n) h3 H toCW toCW_zero
  have key := sq2_mulW n _ hper (uW 2) (uW 4) 0
    (by rw [show (uW 4 * uW 2).re = 1 by decide]; simp) (by rw [show (uW 4 * uW 2).im = 0 by decide]; simp)
  have e : ∀ a b : ℤ, toCW (lam ⟨(uW 2 * ⟨a, b⟩ + 0).re, (uW 2 * ⟨a, b⟩ + 0).im⟩) *
      E1h (zC (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im / (n + 1 : ℕ)) =
      omegaHex * (toCW (lam ⟨a, b⟩) * E1h (zC a b / (n + 1 : ℕ))) := fun a b => by
    have hx : (⟨(uW 2 * ⟨a, b⟩ + 0).re, (uW 2 * ⟨a, b⟩ + 0).im⟩ : ZW) = uW 2 * ⟨a, b⟩ := by rw [add_zero]
    have hz : zC (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = toCW (uW 2) * zC a b := by
      rw [add_zero]; show toCW (uW 2 * ⟨a, b⟩) = _; rw [toCW_mul]; rfl
    have h2 : toCW (uW 2) = omegaHex := by simp [uW, toCW, zC]
    rw [hx, hz, mul_div_assoc, E1h_mul_unit (by norm_num), H.unit 2 (by norm_num), toCW_mul, toCW_cjW, h2]
    linear_combination (toCW (lam ⟨a, b⟩) * E1h (zC a b / (n + 1 : ℕ))) * conj_omega_sq
  rw [sq2_ext e] at key
  have hlin : sq2 (n + 1) (fun a b => omegaHex * (toCW (lam ⟨a, b⟩) * E1h (zC a b / (n + 1 : ℕ)))) =
      omegaHex * S := by
    rw [hS]; unfold sq2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
  rw [hlin] at key
  have : (omegaHex - 1) * S = 0 := by linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) omega_ne_one
  · exact h

/-! ## Step C: `Σ λ̄ E = 6 Σ_{primary} λ̄ E` -/

theorem sq2_sum {N : ℕ} (s : Finset ℕ) (f : ℕ → ℤ → ℤ → ℂ) :
    sq2 N (fun a b => ∑ j ∈ s, f j a b) = ∑ j ∈ s, sq2 N (f j) := by
  unfold sq2
  calc ∑ a ∈ range N, ∑ b ∈ range N, ∑ j ∈ s, f j a b = ∑ a ∈ range N, ∑ j ∈ s, ∑ b ∈ range N, f j a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j ∈ s, ∑ a ∈ range N, ∑ b ∈ range N, f j a b := Finset.sum_comm

theorem sq2_mulW' {N : ℕ} (hN : 0 < N) (h : ℤ → ℤ → ℂ) (hper : Per2 N h) (c c' t : ZW)
    (hre : (((c' * c).re : ℤ) : ZMod N) = 1) (him : (((c' * c).im : ℤ) : ZMod N) = 0) :
    sq2 N (fun a b => h (c * ⟨a, b⟩ + t).re (c * ⟨a, b⟩ + t).im) = sq2 N h := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact sq2_mulW n h hper c c' t hre him

theorem sum_vE' {N : ℕ} (hN : 0 < N) (h3 : (3 : ℤ) ∣ (N : ℤ)) {lam : ZW → ZW} (H : WeightH N lam) :
    sq2 N (fun a b => toCW (lam ⟨a, b⟩) * E1h (zC a b / N)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact sum_vE h3 H

theorem mul_mod3 {Q : ℕ} (h3 : (3 : ℤ) ∣ (Q : ℤ)) (c : ZW) (a b : ℤ) :
    ((c * ⟨a % Q, b % Q⟩).re % 3 = (c * ⟨a, b⟩).re % 3) ∧ ((c * ⟨a % Q, b % Q⟩).im % 3 = (c * ⟨a, b⟩).im % 3) := by
  have ha : a % (Q : ℤ) ≡ a [ZMOD 3] := (Int.mod_modEq a Q).of_dvd h3
  have hb : b % (Q : ℤ) ≡ b [ZMOD 3] := (Int.mod_modEq b Q).of_dvd h3
  simp only [ZW.re_mul, ZW.im_mul]
  exact ⟨((ha.mul_left _).sub (hb.mul_left _) : Int.ModEq 3 _ _),
    (((hb.mul_left _).add (ha.mul_left _)).sub (hb.mul_left _) : Int.ModEq 3 _ _)⟩

/-- `λ̄ E` is invariant under the units. -/
theorem cvE_unit {Q : ℕ} {lam : ZW → ZW} (H : WeightH Q lam) {j : ℕ} (hj : j < 6) (x : ZW) :
    conj (toCW (lam (uW j * x))) * E1h (toCW (uW j * x) / Q) = conj (toCW (lam x)) * E1h (toCW x / Q) := by
  rw [H.unit j hj, toCW_mul, toCW_mul, toCW_cjW, mul_div_assoc, E1h_mul_unit hj, map_mul, Complex.conj_conj]
  linear_combination (conj (toCW (lam x)) * E1h (toCW x / Q)) * toCW_uW_norm hj

theorem kP_le6 (z : ZW) : kP z ≤ 6 := kTab_le _ (r3_lt _) _ (r3_lt _)

/-- Each class prime to `3` has exactly one primary associate. -/
theorem ind_sum {Q : ℕ} {lam : ZW → ZW} (H : WeightH Q lam) (x : ZW) (hl : lam x ≠ 0) :
    ∑ j ∈ range 6, (if (uW j * x).re % 3 = 1 ∧ (uW j * x).im % 3 = 0 then (1 : ℂ) else 0) = 1 := by
  have h6 : kP x < 6 := by
    have := kP_le6 x
    rcases Nat.lt_or_ge (kP x) 6 with h | h
    · exact h
    · exact absurd (H.kP6 x (by omega)) hl
  rw [Finset.sum_congr rfl (g := fun j => if j = kP x then (1 : ℂ) else 0) fun j hj => by
    have hj' := Finset.mem_range.1 hj
    beta_reduce
    by_cases e : j = kP x
    · subst e
      rw [if_pos (show (uW (kP x) * x).re % 3 = 1 ∧ (uW (kP x) * x).im % 3 = 0 from kP_spec h6), if_pos rfl]
    · rw [if_neg e, if_neg (fun (h : (uW j * x).re % 3 = 1 ∧ (uW j * x).im % 3 = 0) =>
        e (kP_unique hj' h).symm)]]
  rw [Finset.sum_ite_eq']
  simp [h6]

theorem sum_cvE {N : ℕ} (hN : 0 < N) (h3 : (3 : ℤ) ∣ (N : ℤ)) {lam : ZW → ZW} (H : WeightH N lam) :
    sq2 N (fun a b => conj (toCW (lam ⟨a, b⟩)) * E1h (zC a b / N)) =
      6 * sq2 N (fun a b => if a % 3 = 1 ∧ b % 3 = 0 then conj (toCW (lam ⟨a, b⟩)) * E1h (zC a b / N) else 0) := by
  set G : ℤ → ℤ → ℂ := fun a b => conj (toCW (lam ⟨a, b⟩)) * E1h (zC a b / N) with hG
  have hGper : Per2 N G := per_lamE hN h3 H (fun z => conj (toCW z)) (by simp [toCW_zero])
  have pt : ∀ a b : ℤ, G a b = ∑ j ∈ range 6,
      (if (uW j * ⟨a, b⟩).re % 3 = 1 ∧ (uW j * ⟨a, b⟩).im % 3 = 0 then G a b else 0) := fun a b => by
    by_cases hl : lam ⟨a, b⟩ = 0
    · have : G a b = 0 := by simp [hG, hl, toCW_zero]
      rw [this]; simp
    · rw [Finset.sum_congr rfl (g := fun j => (if (uW j * ⟨a, b⟩).re % 3 = 1 ∧ (uW j * ⟨a, b⟩).im % 3 = 0
          then (1 : ℂ) else 0) * G a b) fun j _ => by
          beta_reduce
          by_cases hc : (uW j * ⟨a, b⟩).re % 3 = 1 ∧ (uW j * ⟨a, b⟩).im % 3 = 0
          · rw [if_pos hc, if_pos hc, one_mul]
          · rw [if_neg hc, if_neg hc, zero_mul], ← Finset.sum_mul, ind_sum H _ hl, one_mul]
  rw [sq2_ext pt, sq2_sum]
  have slice : ∀ j ∈ range 6, sq2 N (fun a b => if (uW j * ⟨a, b⟩).re % 3 = 1 ∧ (uW j * ⟨a, b⟩).im % 3 = 0
      then G a b else 0) = sq2 N (fun a b => if a % 3 = 1 ∧ b % 3 = 0 then G a b else 0) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    have hper : Per2 N (fun a b => if (uW j * ⟨a, b⟩).re % 3 = 1 ∧ (uW j * ⟨a, b⟩).im % 3 = 0
        then G a b else 0) := fun a b => by
      simp only
      rw [← hGper a b, (mul_mod3 h3 (uW j) a b).1, (mul_mod3 h3 (uW j) a b).2]
    have hinv : uW j * uW ((6 - j) % 6) = 1 := by interval_cases j <;> decide
    have key := sq2_mulW' hN _ hper (uW ((6 - j) % 6)) (uW j) 0 (by rw [hinv, ZW.re_one]; simp)
      (by rw [hinv, ZW.im_one]; simp)
    rw [← key]
    have hc : ∀ a b : ℤ, G (uW ((6 - j) % 6) * ⟨a, b⟩ + 0).re (uW ((6 - j) % 6) * ⟨a, b⟩ + 0).im = G a b :=
      fun a b => by
        simp only [hG, add_zero]
        exact cvE_unit (Q := N) H (j := (6 - j) % 6) (by omega) ⟨a, b⟩
    refine sq2_ext fun a b => ?_
    have e2 : uW j * (uW ((6 - j) % 6) * ⟨a, b⟩) = ⟨a, b⟩ := by rw [← mul_assoc, hinv, one_mul]
    rw [hc a b, add_zero, show (⟨(uW ((6 - j) % 6) * ⟨a, b⟩).re, (uW ((6 - j) % 6) * ⟨a, b⟩).im⟩ : ZW) =
      uW ((6 - j) % 6) * ⟨a, b⟩ from rfl, e2]
  rw [Finset.sum_congr rfl slice, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]

end RVZRed
